module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Marena Richter, "Optimal
   Metric Distortion for Learning-Augmented Matching on the Line", arXiv:2607.09038,
   https://arxiv.org/abs/2607.09038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.SocialChoice.Ranking
public import Papers.arxiv_2607_09038.Defs

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Indexes
import Mathlib.Tactic.Linarith

/-!
# Order Recovery and Outlier Geometry

Formalization of the order-recovery and outlier-geometry results from Section 3.1
(`sec:order-match`) and Appendix C (`app:order-match`, lines 788–920) of Hastings and Richter,
*Optimal Metric Distortion for Learning-Augmented Matching on the Line* (`arXiv:2607.09038`).

## Main definitions

* `leftPartitionSet`, `midPartitionSet`, `rightPartitionSet`: the ordinal partition `(L, M, R)` of
  `B_in` relative to the two extreme anchors.
* `recoverItemOrder`: the ordinal item-ordering algorithm for `B_in`.
* `recoverWeakAgentOrder`: the weak agent ordering `π_A` as a
  `Cslib.GameTheory.SocialChoice.WeakRanking`.

## Main results

* `extremeItems_eq_pair`: `B_ext = {b_ℓ, b_r}` for every consistent line metric.
* `outlier_geometry`: every outlier lies outside `[b_ℓ, b_r]` and to one side of all of `B_in`
  (`lem:outlier-geometry`).
* `inlier_partition`: `L`, `M`, `R` partition `B_in` into `(< b_ℓ)`, `[b_ℓ, b_r]`, and `(> b_r)`
  (`claim:partition`).
* `sorted_items_order`: `π_L ++ π_M ++ π_R` is the true left-to-right order of `B_in`
  (`claim:sorted-items`).
* `recoverItemOrder_spec`: item order recovery up to reversal (`lem:weak-item-order`).
* `recoverWeakAgentOrder_spec`: weak agent ordering whose equivalence classes are top-choice blocks
  and whose strict order agrees with the true line order (`prop:weak-agent-order`).
-/

public section

namespace Papers.arxiv_2607_09038

open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.GameTheory.SocialChoice (WeakRanking)

/-! ### Extreme items `B_ext = {b_ℓ, b_r}` and outlier geometry -/

section ExtremeItems

variable {n : ℕ}

/-- For any consistent line metric, no strictly interior item of `B_+` can be ranked last in `B_+`,
and the extreme items are exactly `{b_ℓ, b_r}`. -/
theorem extremeItems_eq_pair {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) :
    extremeItems σ = {leftExtreme d σ hn, rightExtreme d σ hn} := by
  let bL := leftExtreme d σ hn
  let bR := rightExtreme d σ hn
  have hbL : bL ∈ topChoiceSet σ := leftExtreme_mem d σ hn
  have hbR : bR ∈ topChoiceSet σ := rightExtreme_mem d σ hn
  have hsub : extremeItems σ ⊆ {bL, bR} := by
    intro e he
    rcases mem_extremeItems_iff.mp he with ⟨a, rfl⟩
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    let b := botItem σ a (topChoiceSet σ) ⟨topChoice σ a, topChoice_mem_topChoiceSet σ a⟩
    have hmem : b ∈ topChoiceSet σ := botItem_mem σ a _
    have hL_lt : d.itemPos bL < d.itemPos b :=
      lt_of_le_of_ne (leftExtreme_le d σ hn hmem) (fun h ↦ hnot.1 (d.itemPos_injective h).symm)
    have hR_lt : d.itemPos b < d.itemPos bR :=
      lt_of_le_of_ne (le_rightExtreme d σ hn hmem) (fun h ↦ hnot.2 (d.itemPos_injective h))
    rcases le_total (d.agentPos a) (d.itemPos b) with hab | hba
    · have hdist : d.dist a b < d.dist a bR := by
        simp only [LineMetric.dist_eq_abs_sub]
        rw [abs_of_nonpos (sub_nonpos.mpr hab),
          abs_of_nonpos (sub_nonpos.mpr (hab.trans hR_lt.le))]
        linarith
      exact prefers_asymm (hd.prefers_of_dist_lt hdist)
        (prefers_botItem σ a _ hbR (Ne.symm hnot.2))
    · have hdist : d.dist a b < d.dist a bL := by
        simp only [LineMetric.dist_eq_abs_sub]
        rw [abs_of_nonneg (sub_nonneg.mpr hba),
          abs_of_nonneg (sub_nonneg.mpr (hL_lt.le.trans hba))]
        linarith
      exact prefers_asymm (hd.prefers_of_dist_lt hdist)
        (prefers_botItem σ a _ hbL (Ne.symm hnot.1))
  apply Finset.Subset.antisymm hsub
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  by_cases hEq : bL = bR
  · have hsingle : topChoiceSet σ = {bL} := by
      apply Finset.Subset.antisymm
      · intro b hb
        simp only [Finset.mem_singleton]
        apply d.itemPos_injective
        have h1 := leftExtreme_le d σ hn hb
        have h2 := le_rightExtreme d σ hn hb
        have h3 : d.itemPos bL = d.itemPos bR := congrArg d.itemPos hEq
        linarith
      · exact Finset.singleton_subset_iff.mpr hbL
    have he' : e = bL := by rcases he with rfl | rfl <;> simp [hEq]
    subst he'
    refine mem_extremeItems_iff.mpr ⟨⟨0, hn⟩, ?_⟩
    have hmem := botItem_mem σ ⟨0, hn⟩ ⟨topChoice σ ⟨0, hn⟩, topChoice_mem_topChoiceSet σ ⟨0, hn⟩⟩
    simpa [hsingle] using hmem
  · rcases he with rfl | rfl
    · rcases mem_topChoiceSet_iff.mp hbR with ⟨aR, haR⟩
      have hbot_mem : botItem σ aR (topChoiceSet σ)
          ⟨topChoice σ aR, topChoice_mem_topChoiceSet σ aR⟩ ∈ ({bL, bR} : Finset (Fin n)) :=
        hsub (mem_extremeItems_iff.mpr ⟨aR, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbot_mem
      rcases hbot_mem with hbotL | hbotR
      · exact mem_extremeItems_iff.mpr ⟨aR, hbotL⟩
      · exfalso
        have h1 : Prefers σ aR bR bL := by
          have haR' : topChoice σ aR = bR := haR
          rw [← haR']
          exact topChoice_prefers σ aR (by rw [haR']; exact hEq)
        have h2 : Prefers σ aR bL bR :=
          hbotR ▸ prefers_botItem σ aR _ hbL (by rw [hbotR]; exact hEq)
        exact prefers_asymm h1 h2
    · rcases mem_topChoiceSet_iff.mp hbL with ⟨aL, haL⟩
      have hbot_mem : botItem σ aL (topChoiceSet σ)
          ⟨topChoice σ aL, topChoice_mem_topChoiceSet σ aL⟩ ∈ ({bL, bR} : Finset (Fin n)) :=
        hsub (mem_extremeItems_iff.mpr ⟨aL, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbot_mem
      rcases hbot_mem with hbotL | hbotR
      · exfalso
        have h1 : Prefers σ aL bL bR := by
          have haL' : topChoice σ aL = bL := haL
          rw [← haL']
          exact topChoice_prefers σ aL (by rw [haL']; exact Ne.symm hEq)
        have h2 : Prefers σ aL bR bL :=
          hbotL ▸ prefers_botItem σ aL _ hbR (by rw [hbotL]; exact Ne.symm hEq)
        exact prefers_asymm h1 h2
      · exact mem_extremeItems_iff.mpr ⟨aL, hbotR⟩

/-- Characterization of `B_in` in terms of `b_ℓ` and `b_r` under a consistent line metric. -/
theorem mem_inlierSet_iff_extremes {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) {b : Fin n} :
    b ∈ inlierSet σ ↔
      ∃ a : Fin n, WeaklyPrefers σ a b (leftExtreme d σ hn) ∨
        WeaklyPrefers σ a b (rightExtreme d σ hn) := by
  rw [mem_inlierSet_iff, extremeItems_eq_pair hd hn]
  simp

/-- Characterization of `B_out` in terms of `b_ℓ` and `b_r` under a consistent line metric. -/
theorem mem_outlierSet_iff_extremes {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) {b : Fin n} :
    b ∈ outlierSet σ ↔
      ∀ a : Fin n, Prefers σ a (leftExtreme d σ hn) b ∧ Prefers σ a (rightExtreme d σ hn) b := by
  rw [mem_outlierSet_iff, mem_inlierSet_iff_extremes hd hn]
  push Not
  simp only [not_weaklyPrefers_iff]

/-- If `b_ℓ = b_r`, then `B_in = {b_ℓ}`. -/
theorem inlierSet_eq_singleton_of_leftExtreme_eq_rightExtreme {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) (hn : 0 < n) (hEq : leftExtreme d σ hn = rightExtreme d σ hn) :
    inlierSet σ = {leftExtreme d σ hn} := by
  apply Finset.Subset.antisymm
  · intro b hb
    simp only [Finset.mem_singleton]
    rcases (mem_inlierSet_iff_extremes hd hn).mp hb with ⟨a, h | h⟩
    · have htop : topChoice σ a = leftExtreme d σ hn := by
        apply d.itemPos_injective
        have h1 := leftExtreme_le d σ hn (topChoice_mem_topChoiceSet σ a)
        have h2 := le_rightExtreme d σ hn (topChoice_mem_topChoiceSet σ a)
        have h3 : d.itemPos (leftExtreme d σ hn) = d.itemPos (rightExtreme d σ hn) :=
          congrArg d.itemPos hEq
        linarith
      by_contra hne
      have h1 : Prefers σ a (leftExtreme d σ hn) b := by
        rw [← htop]; exact topChoice_prefers σ a (by rw [htop]; exact hne)
      exact prefers_asymm h1 (prefers_of_weaklyPrefers_of_ne h hne)
    · rw [← hEq] at h
      have htop : topChoice σ a = leftExtreme d σ hn := by
        apply d.itemPos_injective
        have h1 := leftExtreme_le d σ hn (topChoice_mem_topChoiceSet σ a)
        have h2 := le_rightExtreme d σ hn (topChoice_mem_topChoiceSet σ a)
        have h3 : d.itemPos (leftExtreme d σ hn) = d.itemPos (rightExtreme d σ hn) :=
          congrArg d.itemPos hEq
        linarith
      by_contra hne
      have h1 : Prefers σ a (leftExtreme d σ hn) b := by
        rw [← htop]; exact topChoice_prefers σ a (by rw [htop]; exact hne)
      exact prefers_asymm h1 (prefers_of_weaklyPrefers_of_ne h hne)
  · rw [Finset.singleton_subset_iff]
    exact topChoiceSet_subset_inlierSet σ (leftExtreme_mem d σ hn)

/-- **Lemma (`lem:outlier-geometry`, Outlier geometry)**:
Every outlier `b_out ∈ B_out` lies strictly outside `[b_ℓ, b_r]`. Moreover, if `b_out < b_ℓ` then
`b_out ≤ b` for all `b ∈ B_in`, and if `b_r < b_out` then `b ≤ b_out` for all `b ∈ B_in`. -/
theorem outlier_geometry {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ) (hn : 0 < n)
    {bout : Fin n} (hbout : bout ∈ outlierSet σ) :
    (d.itemPos bout < d.itemPos (leftExtreme d σ hn) ∨
        d.itemPos (rightExtreme d σ hn) < d.itemPos bout) ∧
      (d.itemPos bout < d.itemPos (leftExtreme d σ hn) →
        ∀ b ∈ inlierSet σ, d.itemPos bout ≤ d.itemPos b) ∧
      (d.itemPos (rightExtreme d σ hn) < d.itemPos bout →
        ∀ b ∈ inlierSet σ, d.itemPos b ≤ d.itemPos bout) := by
  let bL := leftExtreme d σ hn
  let bR := rightExtreme d σ hn
  have hout := (mem_outlierSet_iff_extremes hd hn).mp hbout
  have hout_not_in : bout ∉ inlierSet σ := (mem_outlierSet_iff).mp hbout
  have hneL : bout ≠ bL := fun h ↦
    hout_not_in (h ▸ topChoiceSet_subset_inlierSet σ (leftExtreme_mem d σ hn))
  have hneR : bout ≠ bR := fun h ↦
    hout_not_in (h ▸ topChoiceSet_subset_inlierSet σ (rightExtreme_mem d σ hn))
  refine ⟨?_, ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    have h1 : d.itemPos bL < d.itemPos bout :=
      lt_of_le_of_ne hnot.1 (fun h ↦ hneL (d.itemPos_injective h).symm)
    have h2 : d.itemPos bout < d.itemPos bR :=
      lt_of_le_of_ne hnot.2 (fun h ↦ hneR (d.itemPos_injective h))
    let a : Fin n := ⟨0, hn⟩
    rcases le_total (d.agentPos a) (d.itemPos bout) with hab | hba
    · have hdist : d.dist a bout < d.dist a bR := by
        simp only [LineMetric.dist_eq_abs_sub]
        rw [abs_of_nonpos (sub_nonpos.mpr hab),
          abs_of_nonpos (sub_nonpos.mpr (hab.trans h2.le))]
        linarith
      exact prefers_asymm (hd.prefers_of_dist_lt hdist) (hout a).2
    · have hdist : d.dist a bout < d.dist a bL := by
        simp only [LineMetric.dist_eq_abs_sub]
        rw [abs_of_nonneg (sub_nonneg.mpr hba),
          abs_of_nonneg (sub_nonneg.mpr (h1.le.trans hba))]
        linarith
      exact prefers_asymm (hd.prefers_of_dist_lt hdist) (hout a).1
  · intro hlt b hb
    by_contra hnot
    push Not at hnot
    have hLR : d.itemPos bL ≤ d.itemPos bR := leftExtreme_le_rightExtreme d σ hn
    rcases (mem_inlierSet_iff_extremes hd hn).mp hb with ⟨a, hc | hc⟩
    · rcases lt_or_ge (d.itemPos bout) (d.agentPos a) with hba | hab
      · have hdist : d.dist a bout < d.dist a b := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonneg (sub_nonneg.mpr hba.le),
            abs_of_nonneg (sub_nonneg.mpr (hnot.le.trans hba.le))]
          linarith
        have hb_ne : b ≠ bL := fun h ↦ by subst h; linarith
        have hpref : Prefers σ a bout bL :=
          prefers_trans (hd.prefers_of_dist_lt hdist) (prefers_of_weaklyPrefers_of_ne hc hb_ne)
        exact prefers_asymm hpref (hout a).1
      · have hdist : d.dist a bout < d.dist a bL := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonpos (sub_nonpos.mpr hab),
            abs_of_nonpos (sub_nonpos.mpr (hab.trans hlt.le))]
          linarith
        exact prefers_asymm (hd.prefers_of_dist_lt hdist) (hout a).1
    · rcases lt_or_ge (d.itemPos bout) (d.agentPos a) with hba | hab
      · have hdist : d.dist a bout < d.dist a b := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonneg (sub_nonneg.mpr hba.le),
            abs_of_nonneg (sub_nonneg.mpr (hnot.le.trans hba.le))]
          linarith
        have hb_ne : b ≠ bR := fun h ↦ by subst h; linarith
        have hpref : Prefers σ a bout bR :=
          prefers_trans (hd.prefers_of_dist_lt hdist) (prefers_of_weaklyPrefers_of_ne hc hb_ne)
        exact prefers_asymm hpref (hout a).2
      · have hdist : d.dist a bout < d.dist a bL := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonpos (sub_nonpos.mpr hab),
            abs_of_nonpos (sub_nonpos.mpr (hab.trans hlt.le))]
          linarith
        exact prefers_asymm (hd.prefers_of_dist_lt hdist) (hout a).1
  · intro hgt b hb
    by_contra hnot
    push Not at hnot
    have hLR : d.itemPos bL ≤ d.itemPos bR := leftExtreme_le_rightExtreme d σ hn
    rcases (mem_inlierSet_iff_extremes hd hn).mp hb with ⟨a, hc | hc⟩
    · rcases lt_or_ge (d.agentPos a) (d.itemPos bout) with hab | hba
      · have hdist : d.dist a bout < d.dist a b := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonpos (sub_nonpos.mpr hab.le),
            abs_of_nonpos (sub_nonpos.mpr (hab.le.trans hnot.le))]
          linarith
        have hb_ne : b ≠ bL := fun h ↦ by subst h; linarith
        have hpref : Prefers σ a bout bL :=
          prefers_trans (hd.prefers_of_dist_lt hdist) (prefers_of_weaklyPrefers_of_ne hc hb_ne)
        exact prefers_asymm hpref (hout a).1
      · have hdist : d.dist a bout < d.dist a bR := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonneg (sub_nonneg.mpr hba),
            abs_of_nonneg (sub_nonneg.mpr (hgt.le.trans hba))]
          linarith
        exact prefers_asymm (hd.prefers_of_dist_lt hdist) (hout a).2
    · rcases lt_or_ge (d.agentPos a) (d.itemPos bout) with hab | hba
      · have hdist : d.dist a bout < d.dist a b := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonpos (sub_nonpos.mpr hab.le),
            abs_of_nonpos (sub_nonpos.mpr (hab.le.trans hnot.le))]
          linarith
        have hb_ne : b ≠ bR := fun h ↦ by subst h; linarith
        have hpref : Prefers σ a bout bR :=
          prefers_trans (hd.prefers_of_dist_lt hdist) (prefers_of_weaklyPrefers_of_ne hc hb_ne)
        exact prefers_asymm hpref (hout a).2
      · have hdist : d.dist a bout < d.dist a bR := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonneg (sub_nonneg.mpr hba),
            abs_of_nonneg (sub_nonneg.mpr (hgt.le.trans hba))]
          linarith
        exact prefers_asymm (hd.prefers_of_dist_lt hdist) (hout a).2

end ExtremeItems

/-! ### Partition `(L, M, R)` and sorting of `B_in` (`claim:partition`, `claim:sorted-items`) -/

section ItemOrder

variable {n : ℕ}

/-- The set `L = {b ∈ B_in : ∀ a, b ≺_a b₁}` of inliers ranked strictly below anchor `b₁` by every
agent. -/
def leftPartitionSet (σ : Profile n) (b₁ : Fin n) : Finset (Fin n) :=
  (inlierSet σ).filter fun b ↦ ∀ a : Fin n, Prefers σ a b₁ b

/-- The set `R = {b ∈ B_in : ∀ a, b ≺_a b₂}` of inliers ranked strictly below anchor `b₂` by every
agent. -/
def rightPartitionSet (σ : Profile n) (b₂ : Fin n) : Finset (Fin n) :=
  (inlierSet σ).filter fun b ↦ ∀ a : Fin n, Prefers σ a b₂ b

/-- The middle set `M = B_in \ (L ∪ R)`. -/
def midPartitionSet (σ : Profile n) (b₁ b₂ : Fin n) : Finset (Fin n) :=
  inlierSet σ \ (leftPartitionSet σ b₁ ∪ rightPartitionSet σ b₂)

theorem mem_leftPartitionSet_iff {σ : Profile n} {b₁ b : Fin n} :
    b ∈ leftPartitionSet σ b₁ ↔ b ∈ inlierSet σ ∧ ∀ a : Fin n, Prefers σ a b₁ b := by
  simp [leftPartitionSet]

theorem mem_rightPartitionSet_iff {σ : Profile n} {b₂ b : Fin n} :
    b ∈ rightPartitionSet σ b₂ ↔ b ∈ inlierSet σ ∧ ∀ a : Fin n, Prefers σ a b₂ b := by
  simp [rightPartitionSet]

theorem mem_midPartitionSet_iff {σ : Profile n} {b₁ b₂ b : Fin n} :
    b ∈ midPartitionSet σ b₁ b₂ ↔
      b ∈ inlierSet σ ∧ b ∉ leftPartitionSet σ b₁ ∧ b ∉ rightPartitionSet σ b₂ := by
  simp [midPartitionSet]

/-- **Claim (`claim:partition`)**:
When `b_ℓ < b_r`, the sets `L`, `M`, and `R` partition `B_in` into the items lying strictly left
of `b_ℓ`, in `[b_ℓ, b_r]`, and strictly right of `b_r`, respectively. -/
theorem inlier_partition {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ) (hn : 0 < n)
    (hLR : d.itemPos (leftExtreme d σ hn) < d.itemPos (rightExtreme d σ hn)) :
    let bL := leftExtreme d σ hn
    let bR := rightExtreme d σ hn
    (∀ b, b ∈ leftPartitionSet σ bL ↔ b ∈ inlierSet σ ∧ d.itemPos b < d.itemPos bL) ∧
    (∀ b, b ∈ midPartitionSet σ bL bR ↔
      b ∈ inlierSet σ ∧ d.itemPos bL ≤ d.itemPos b ∧ d.itemPos b ≤ d.itemPos bR) ∧
    (∀ b, b ∈ rightPartitionSet σ bR ↔ b ∈ inlierSet σ ∧ d.itemPos bR < d.itemPos b) ∧
    Disjoint (leftPartitionSet σ bL) (rightPartitionSet σ bR) := by
  intro bL bR
  obtain ⟨aL, haL⟩ := mem_topChoiceSet_iff.mp (leftExtreme_mem d σ hn)
  obtain ⟨aR, haR⟩ := mem_topChoiceSet_iff.mp (rightExtreme_mem d σ hn)
  have haL' : topChoice σ aL = bL := haL
  have haR' : topChoice σ aR = bR := haR
  have hL_of_lt : ∀ b ∈ inlierSet σ, d.itemPos b < d.itemPos bL →
      b ∈ leftPartitionSet σ bL ∧ b ∉ rightPartitionSet σ bR := by
    intro b hb hlt
    have hLmem : b ∈ leftPartitionSet σ bL := by
      simp only [leftPartitionSet, Finset.mem_filter]
      refine ⟨hb, fun a ↦ ?_⟩
      by_contra hnot
      have hwb : WeaklyPrefers σ a b bL := (not_prefers_iff σ a bL b).mp hnot
      have hne : b ≠ bL := fun h ↦ by subst h; exact lt_irrefl _ hlt
      have hpb : Prefers σ a b bL := prefers_of_weaklyPrefers_of_ne hwb hne
      have hdab : d.dist a b ≤ d.dist a bL := hd a b bL hpb
      have ha_lt_bL : d.agentPos a < d.itemPos bL := by
        simp only [LineMetric.dist_eq_abs_sub] at hdab
        rcases le_total (d.agentPos a) (d.itemPos b) with h1 | h1
        · linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hdab
          rcases le_total (d.agentPos a) (d.itemPos bL) with h2 | h2
          · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hdab; linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hdab; linarith
      let c := topChoice σ a
      have hc_ge : d.itemPos bL ≤ d.itemPos c :=
        leftExtreme_le d σ hn (topChoice_mem_topChoiceSet σ a)
      by_cases hcL : c = bL
      · have hcL' : topChoice σ a = bL := hcL
        have h1 : Prefers σ a bL b := by
          rw [← hcL']; exact topChoice_prefers σ a (by rw [hcL']; exact hne)
        exact prefers_asymm hpb h1
      · have hL_lt_c : d.itemPos bL < d.itemPos c :=
          lt_of_le_of_ne hc_ge (fun h ↦ hcL (d.itemPos_injective h).symm)
        have hdist : d.dist a bL < d.dist a c := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonpos (sub_nonpos.mpr ha_lt_bL.le),
            abs_of_nonpos (sub_nonpos.mpr (ha_lt_bL.le.trans hL_lt_c.le))]
          linarith
        exact prefers_asymm (hd.prefers_of_dist_lt hdist) (topChoice_prefers σ a (Ne.symm hcL))
    have hRnot : b ∉ rightPartitionSet σ bR := by
      simp only [rightPartitionSet, Finset.mem_filter, not_and, not_forall]
      intro _
      rcases (mem_inlierSet_iff_extremes hd hn).mp hb with ⟨a, h1 | h2⟩
      · exfalso
        have hpref := (Finset.mem_filter.mp hLmem).2 a
        exact prefers_asymm hpref (prefers_of_weaklyPrefers_of_ne h1 (fun h ↦ by subst h; linarith))
      · exact ⟨a, (not_prefers_iff σ a bR b).mpr h2⟩
    exact ⟨hLmem, hRnot⟩
  have hR_of_gt : ∀ b ∈ inlierSet σ, d.itemPos bR < d.itemPos b →
      b ∈ rightPartitionSet σ bR ∧ b ∉ leftPartitionSet σ bL := by
    intro b hb hgt
    have hRmem : b ∈ rightPartitionSet σ bR := by
      simp only [rightPartitionSet, Finset.mem_filter]
      refine ⟨hb, fun a ↦ ?_⟩
      by_contra hnot
      have hwb : WeaklyPrefers σ a b bR := (not_prefers_iff σ a bR b).mp hnot
      have hne : b ≠ bR := fun h ↦ by subst h; exact lt_irrefl _ hgt
      have hpb : Prefers σ a b bR := prefers_of_weaklyPrefers_of_ne hwb hne
      have hdab : d.dist a b ≤ d.dist a bR := hd a b bR hpb
      have hbR_lt_a : d.itemPos bR < d.agentPos a := by
        simp only [LineMetric.dist_eq_abs_sub] at hdab
        rcases le_total (d.itemPos b) (d.agentPos a) with h1 | h1
        · linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hdab
          rcases le_total (d.itemPos bR) (d.agentPos a) with h2 | h2
          · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hdab; linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hdab; linarith
      let c := topChoice σ a
      have hc_le : d.itemPos c ≤ d.itemPos bR :=
        le_rightExtreme d σ hn (topChoice_mem_topChoiceSet σ a)
      by_cases hcR : c = bR
      · have hcR' : topChoice σ a = bR := hcR
        have h1 : Prefers σ a bR b := by
          rw [← hcR']; exact topChoice_prefers σ a (by rw [hcR']; exact hne)
        exact prefers_asymm hpb h1
      · have hc_lt_R : d.itemPos c < d.itemPos bR :=
          lt_of_le_of_ne hc_le (fun h ↦ hcR (d.itemPos_injective h))
        have hdist : d.dist a bR < d.dist a c := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonneg (sub_nonneg.mpr hbR_lt_a.le),
            abs_of_nonneg (sub_nonneg.mpr (hc_lt_R.le.trans hbR_lt_a.le))]
          linarith
        exact prefers_asymm (hd.prefers_of_dist_lt hdist) (topChoice_prefers σ a (Ne.symm hcR))
    have hLnot : b ∉ leftPartitionSet σ bL := by
      simp only [leftPartitionSet, Finset.mem_filter, not_and, not_forall]
      intro _
      rcases (mem_inlierSet_iff_extremes hd hn).mp hb with ⟨a, h1 | h2⟩
      · exact ⟨a, (not_prefers_iff σ a bL b).mpr h1⟩
      · exfalso
        have hpref := (Finset.mem_filter.mp hRmem).2 a
        exact prefers_asymm hpref (prefers_of_weaklyPrefers_of_ne h2 (fun h ↦ by subst h; linarith))
    exact ⟨hRmem, hLnot⟩
  have hM_of_mid : ∀ b ∈ inlierSet σ, d.itemPos bL ≤ d.itemPos b → d.itemPos b ≤ d.itemPos bR →
      b ∉ leftPartitionSet σ bL ∧ b ∉ rightPartitionSet σ bR := by
    intro b _ h1 h2
    have hnotL : b ∉ leftPartitionSet σ bL := by
      simp only [leftPartitionSet, Finset.mem_filter, not_and, not_forall]
      intro _
      by_cases hbL : b = bL
      · exact ⟨aL, by rw [hbL]; exact prefers_irrefl σ aL bL⟩
      · by_cases hbR : b = bR
        · refine ⟨aR, ?_⟩
          rw [hbR]
          have htop : Prefers σ aR bR bL := by
            rw [← haR']
            exact topChoice_prefers σ aR (by rw [haR']; exact fun h ↦ hbL (hbR.trans h.symm))
          exact prefers_asymm htop
        · have hL_lt : d.itemPos bL < d.itemPos b :=
            lt_of_le_of_ne h1 (fun h ↦ hbL (d.itemPos_injective h).symm)
          have h_lt_R : d.itemPos b < d.itemPos bR :=
            lt_of_le_of_ne h2 (fun h ↦ hbR (d.itemPos_injective h))
          have hdaR : d.dist aR bR ≤ d.dist aR b := by
            rw [← haR']; exact hd.topChoice_dist_le aR b
          have hb_lt_aR : d.itemPos b < d.agentPos aR := by
            simp only [LineMetric.dist_eq_abs_sub] at hdaR
            rcases le_total (d.itemPos bR) (d.agentPos aR) with h3 | h3
            · linarith
            · rw [abs_of_nonpos (sub_nonpos.mpr h3)] at hdaR
              rcases le_total (d.itemPos b) (d.agentPos aR) with h4 | h4
              · rw [abs_of_nonneg (sub_nonneg.mpr h4)] at hdaR; linarith
              · rw [abs_of_nonpos (sub_nonpos.mpr h4)] at hdaR; linarith
          have hdist : d.dist aR b < d.dist aR bL := by
            simp only [LineMetric.dist_eq_abs_sub]
            rw [abs_of_nonneg (sub_nonneg.mpr hb_lt_aR.le),
              abs_of_nonneg (sub_nonneg.mpr (hL_lt.le.trans hb_lt_aR.le))]
            linarith
          exact ⟨aR, prefers_asymm (hd.prefers_of_dist_lt hdist)⟩
    have hnotR : b ∉ rightPartitionSet σ bR := by
      simp only [rightPartitionSet, Finset.mem_filter, not_and, not_forall]
      intro _
      by_cases hbR : b = bR
      · exact ⟨aR, by rw [hbR]; exact prefers_irrefl σ aR bR⟩
      · by_cases hbL : b = bL
        · refine ⟨aL, ?_⟩
          rw [hbL]
          have htop : Prefers σ aL bL bR := by
            rw [← haL']
            exact topChoice_prefers σ aL (by rw [haL']; exact fun h ↦ hbR (hbL.trans h.symm))
          exact prefers_asymm htop
        · have hL_lt : d.itemPos bL < d.itemPos b :=
            lt_of_le_of_ne h1 (fun h ↦ hbL (d.itemPos_injective h).symm)
          have h_lt_R : d.itemPos b < d.itemPos bR :=
            lt_of_le_of_ne h2 (fun h ↦ hbR (d.itemPos_injective h))
          have hdaL : d.dist aL bL ≤ d.dist aL b := by
            rw [← haL']; exact hd.topChoice_dist_le aL b
          have haL_lt_b : d.agentPos aL < d.itemPos b := by
            simp only [LineMetric.dist_eq_abs_sub] at hdaL
            rcases le_total (d.agentPos aL) (d.itemPos bL) with h3 | h3
            · linarith
            · rw [abs_of_nonneg (sub_nonneg.mpr h3)] at hdaL
              rcases le_total (d.agentPos aL) (d.itemPos b) with h4 | h4
              · rw [abs_of_nonpos (sub_nonpos.mpr h4)] at hdaL; linarith
              · rw [abs_of_nonneg (sub_nonneg.mpr h4)] at hdaL; linarith
          have hdist : d.dist aL b < d.dist aL bR := by
            simp only [LineMetric.dist_eq_abs_sub]
            rw [abs_of_nonpos (sub_nonpos.mpr haL_lt_b.le),
              abs_of_nonpos (sub_nonpos.mpr (haL_lt_b.le.trans h_lt_R.le))]
            linarith
          exact ⟨aL, prefers_asymm (hd.prefers_of_dist_lt hdist)⟩
    exact ⟨hnotL, hnotR⟩
  have hL_iff : ∀ b, b ∈ leftPartitionSet σ bL ↔ b ∈ inlierSet σ ∧ d.itemPos b < d.itemPos bL := by
    intro b
    constructor
    · intro hbL
      have hbin : b ∈ inlierSet σ := (Finset.mem_filter.mp hbL).1
      refine ⟨hbin, ?_⟩
      by_contra hnot
      push Not at hnot
      rcases le_or_gt (d.itemPos b) (d.itemPos bR) with hle | hgt
      · exact (hM_of_mid b hbin hnot hle).1 hbL
      · exact (hR_of_gt b hbin hgt).2 hbL
    · rintro ⟨hbin, hlt⟩
      exact (hL_of_lt b hbin hlt).1
  have hR_iff : ∀ b, b ∈ rightPartitionSet σ bR ↔ b ∈ inlierSet σ ∧ d.itemPos bR < d.itemPos b := by
    intro b
    constructor
    · intro hbR
      have hbin : b ∈ inlierSet σ := (Finset.mem_filter.mp hbR).1
      refine ⟨hbin, ?_⟩
      by_contra hnot
      push Not at hnot
      rcases lt_or_ge (d.itemPos b) (d.itemPos bL) with hlt | hge
      · exact (hL_of_lt b hbin hlt).2 hbR
      · exact (hM_of_mid b hbin hge hnot).2 hbR
    · rintro ⟨hbin, hgt⟩
      exact (hR_of_gt b hbin hgt).1
  have hM_iff : ∀ b, b ∈ midPartitionSet σ bL bR ↔
      b ∈ inlierSet σ ∧ d.itemPos bL ≤ d.itemPos b ∧ d.itemPos b ≤ d.itemPos bR := by
    intro b
    simp only [midPartitionSet, Finset.mem_sdiff, Finset.mem_union, hL_iff, hR_iff, not_or]
    constructor
    · rintro ⟨hbin, h1, h2⟩
      exact ⟨hbin, not_lt.mp fun h ↦ h1 ⟨hbin, h⟩, not_lt.mp fun h ↦ h2 ⟨hbin, h⟩⟩
    · rintro ⟨hbin, h1, h2⟩
      exact ⟨hbin, fun h ↦ not_lt.mpr h1 h.2, fun h ↦ not_lt.mpr h2 h.2⟩
  have hdisj : Disjoint (leftPartitionSet σ bL) (rightPartitionSet σ bR) := by
    rw [Finset.disjoint_left]
    intro b hbL hbR
    have h1 := (hL_iff b).mp hbL
    have h2 := (hR_iff b).mp hbR
    linarith
  exact ⟨hL_iff, hM_iff, hR_iff, hdisj⟩

/-- Agent `a`'s preference list as a `List (Fin n)` ordered from most preferred to least
preferred. -/
def prefList (σ : Profile n) (a : Fin n) : List (Fin n) :=
  (List.finRange n).map (σ a)

theorem prefList_nodup (σ : Profile n) (a : Fin n) : (prefList σ a).Nodup :=
  (List.nodup_finRange n).map (σ a).injective

theorem mem_prefList (σ : Profile n) (a b : Fin n) : b ∈ prefList σ a := by
  simp only [prefList, List.mem_map, List.mem_finRange, true_and]
  exact ⟨(σ a).symm b, by simp⟩

theorem prefList_pairwise (σ : Profile n) (a : Fin n) :
    (prefList σ a).Pairwise (Prefers σ a) := by
  rw [prefList, List.pairwise_map]
  exact (List.pairwise_lt_finRange n).imp fun {_ _} hij ↦ (prefers_apply_iff σ a _ _).mpr hij

theorem prefList_head?_eq (σ : Profile n) (a : Fin n) :
    (prefList σ a).head? = some (topChoice σ a) := by
  cases n with
  | zero => exact absurd a.isLt (Nat.not_lt_zero _)
  | succ m =>
    simp only [prefList, List.finRange_succ, List.map_cons, List.head?_cons, Option.some.injEq]
    apply (σ a).symm.injective
    simp [topChoice_rank]

/-- Item ordering `π_L ++ π_M ++ π_R` constructed from anchors `b₁, b₂` and agents `a₁, a₂` whose
top choices are `b₁, b₂`. -/
def orderedInliersFrom (σ : Profile n) (b₁ b₂ a₁ a₂ : Fin n) : List (Fin n) :=
  if b₁ = b₂ then [b₁]
  else
    ((prefList σ a₂).filter (fun b ↦ decide (b ∈ leftPartitionSet σ b₁))).reverse ++
      (prefList σ a₁).filter (fun b ↦ decide (b ∈ midPartitionSet σ b₁ b₂)) ++
      (prefList σ a₁).filter (fun b ↦ decide (b ∈ rightPartitionSet σ b₂))

/-- **Claim (`claim:sorted-items`)**:
When `b₁ = b_ℓ`, `b₂ = b_r`, `top_{a₁}(B) = b_ℓ`, and `top_{a₂}(B) = b_r`, the list
`orderedInliersFrom σ b₁ b₂ a₁ a₂` is duplicate-free, contains exactly `B_in`, and is strictly
ordered from left to right on the line. -/
theorem sorted_items_order {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ) (hn : 0 < n)
    {a₁ a₂ : Fin n}
    (ha₁ : topChoice σ a₁ = leftExtreme d σ hn)
    (ha₂ : topChoice σ a₂ = rightExtreme d σ hn) :
    let π := orderedInliersFrom σ (leftExtreme d σ hn) (rightExtreme d σ hn) a₁ a₂
    π.Nodup ∧ (∀ b, b ∈ π ↔ b ∈ inlierSet σ) ∧
      π.Pairwise (fun x y ↦ d.itemPos x < d.itemPos y) := by
  intro π
  let bL := leftExtreme d σ hn
  let bR := rightExtreme d σ hn
  have ha₁' : topChoice σ a₁ = bL := ha₁
  have ha₂' : topChoice σ a₂ = bR := ha₂
  by_cases hEq : bL = bR
  · have hπ : π = [bL] := by simp [π, orderedInliersFrom, bL, bR, hEq]
    rw [hπ, inlierSet_eq_singleton_of_leftExtreme_eq_rightExtreme hd hn hEq]
    simp [bL]
  · have hLR : d.itemPos bL < d.itemPos bR :=
      lt_of_le_of_ne (leftExtreme_le_rightExtreme d σ hn) (fun h ↦ hEq (d.itemPos_injective h))
    let πL := ((prefList σ a₂).filter (fun b ↦ decide (b ∈ leftPartitionSet σ bL))).reverse
    let πM := (prefList σ a₁).filter (fun b ↦ decide (b ∈ midPartitionSet σ bL bR))
    let πR := (prefList σ a₁).filter (fun b ↦ decide (b ∈ rightPartitionSet σ bR))
    have hπ : π = πL ++ πM ++ πR := by
      simp [π, orderedInliersFrom, bL, bR, hEq, πL, πM, πR]
    obtain ⟨hL_iff, hM_iff, hR_iff, _⟩ := inlier_partition hd hn hLR
    have hmemL : ∀ b, b ∈ πL ↔ b ∈ leftPartitionSet σ bL := fun b ↦ by
      simp [πL, mem_prefList]
    have hmemM : ∀ b, b ∈ πM ↔ b ∈ midPartitionSet σ bL bR := fun b ↦ by
      simp [πM, mem_prefList]
    have hmemR : ∀ b, b ∈ πR ↔ b ∈ rightPartitionSet σ bR := fun b ↦ by
      simp [πR, mem_prefList]
    have ha₁_order : ∀ x y : Fin n, d.itemPos bL ≤ d.itemPos x → d.itemPos x < d.itemPos y →
        Prefers σ a₁ x y := by
      intro x y hx hxy
      by_cases hxL : x = bL
      · have hyL : y ≠ bL := fun h ↦ by subst hxL; subst h; exact lt_irrefl _ hxy
        rw [hxL, ← ha₁']
        exact topChoice_prefers σ a₁ (by rw [ha₁']; exact hyL)
      · have hL_lt_x : d.itemPos bL < d.itemPos x :=
          lt_of_le_of_ne hx (fun h ↦ hxL (d.itemPos_injective h).symm)
        have ha₁_lt_x : d.agentPos a₁ < d.itemPos x := by
          by_contra hnot
          push Not at hnot
          have hdist : d.dist a₁ x < d.dist a₁ bL := by
            simp only [LineMetric.dist_eq_abs_sub]
            rw [abs_of_nonneg (sub_nonneg.mpr hnot),
              abs_of_nonneg (sub_nonneg.mpr (hL_lt_x.le.trans hnot))]
            linarith
          have htop : Prefers σ a₁ bL x := by
            rw [← ha₁']; exact topChoice_prefers σ a₁ (by rw [ha₁']; exact hxL)
          exact prefers_asymm (hd.prefers_of_dist_lt hdist) htop
        have hdist : d.dist a₁ x < d.dist a₁ y := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonpos (sub_nonpos.mpr ha₁_lt_x.le),
            abs_of_nonpos (sub_nonpos.mpr (ha₁_lt_x.le.trans hxy.le))]
          linarith
        exact hd.prefers_of_dist_lt hdist
    have ha₂_order : ∀ x y : Fin n, d.itemPos x < d.itemPos y → d.itemPos y < d.itemPos bL →
        Prefers σ a₂ y x := by
      intro x y hxy hyL
      have hyR : d.itemPos y < d.itemPos bR := lt_trans hyL hLR
      have hy_lt_a₂ : d.itemPos y < d.agentPos a₂ := by
        by_contra hnot
        push Not at hnot
        have hdist : d.dist a₂ y < d.dist a₂ bR := by
          simp only [LineMetric.dist_eq_abs_sub]
          rw [abs_of_nonpos (sub_nonpos.mpr hnot),
            abs_of_nonpos (sub_nonpos.mpr (hnot.trans hyR.le))]
          linarith
        have hy_ne : y ≠ bR := fun h ↦ by subst h; exact lt_irrefl _ hyR
        have htop : Prefers σ a₂ bR y := by
          rw [← ha₂']; exact topChoice_prefers σ a₂ (by rw [ha₂']; exact hy_ne)
        exact prefers_asymm (hd.prefers_of_dist_lt hdist) htop
      have hdist : d.dist a₂ y < d.dist a₂ x := by
        simp only [LineMetric.dist_eq_abs_sub]
        rw [abs_of_nonneg (sub_nonneg.mpr hy_lt_a₂.le),
          abs_of_nonneg (sub_nonneg.mpr (hxy.le.trans hy_lt_a₂.le))]
        linarith
      exact hd.prefers_of_dist_lt hdist
    have hpwL : πL.Pairwise (fun x y ↦ d.itemPos x < d.itemPos y) := by
      rw [List.pairwise_reverse]
      have hpw := (prefList_pairwise σ a₂).filter (fun b ↦ decide (b ∈ leftPartitionSet σ bL))
      refine List.Pairwise.imp_of_mem ?_ hpw
      intro x y hx hy hpref
      have hxL := (hL_iff x).mp (by simpa [mem_prefList] using hx)
      have hyL := (hL_iff y).mp (by simpa [mem_prefList] using hy)
      have hne : d.itemPos x ≠ d.itemPos y := fun h ↦
        prefers_irrefl σ a₂ x ((d.itemPos_injective h) ▸ hpref)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exfalso; exact prefers_asymm hpref (ha₂_order x y hlt hyL.2)
      · exact hgt
    have hpwM : πM.Pairwise (fun x y ↦ d.itemPos x < d.itemPos y) := by
      have hpw := (prefList_pairwise σ a₁).filter (fun b ↦ decide (b ∈ midPartitionSet σ bL bR))
      refine List.Pairwise.imp_of_mem ?_ hpw
      intro x y hx hy hpref
      have hxM := (hM_iff x).mp ((hmemM x).mp hx)
      have hyM := (hM_iff y).mp ((hmemM y).mp hy)
      have hne : d.itemPos x ≠ d.itemPos y := fun h ↦
        prefers_irrefl σ a₁ x ((d.itemPos_injective h) ▸ hpref)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exfalso; exact prefers_asymm hpref (ha₁_order y x hyM.2.1 hgt)
    have hpwR : πR.Pairwise (fun x y ↦ d.itemPos x < d.itemPos y) := by
      have hpw := (prefList_pairwise σ a₁).filter (fun b ↦ decide (b ∈ rightPartitionSet σ bR))
      refine List.Pairwise.imp_of_mem ?_ hpw
      intro x y hx hy hpref
      have hxR := (hR_iff x).mp ((hmemR x).mp hx)
      have hyR := (hR_iff y).mp ((hmemR y).mp hy)
      have hne : d.itemPos x ≠ d.itemPos y := fun h ↦
        prefers_irrefl σ a₁ x ((d.itemPos_injective h) ▸ hpref)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exfalso; exact prefers_asymm hpref (ha₁_order y x (hLR.le.trans hyR.2.le) hgt)
    have hpw : π.Pairwise (fun x y ↦ d.itemPos x < d.itemPos y) := by
      rw [hπ, List.pairwise_append]
      refine ⟨?_, hpwR, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hpwL, hpwM, fun x hx y hy ↦ ?_⟩
        have hx' := (hL_iff x).mp ((hmemL x).mp hx)
        have hy' := (hM_iff y).mp ((hmemM y).mp hy)
        linarith
      · intro x hx y hy
        have hy' := (hR_iff y).mp ((hmemR y).mp hy)
        rcases List.mem_append.mp hx with hxL | hxM
        · have hx' := (hL_iff x).mp ((hmemL x).mp hxL)
          linarith
        · have hx' := (hM_iff x).mp ((hmemM x).mp hxM)
          linarith
    have hnodup : π.Nodup :=
      List.Pairwise.imp (S := (· ≠ ·)) (fun {x y} h hEq' ↦ lt_irrefl _ (hEq' ▸ h)) hpw
    have hmem : ∀ b, b ∈ π ↔ b ∈ inlierSet σ := by
      intro b
      rw [hπ, List.mem_append, List.mem_append, hmemL, hmemM, hmemR]
      rw [hL_iff b, hM_iff b, hR_iff b]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hbin
        rcases lt_or_ge (d.itemPos b) (d.itemPos bL) with hlt | hge
        · exact Or.inl (Or.inl ⟨hbin, hlt⟩)
        · rcases le_or_gt (d.itemPos b) (d.itemPos bR) with hle | hgt
          · exact Or.inl (Or.inr ⟨hbin, hge, hle⟩)
          · exact Or.inr ⟨hbin, hgt⟩
    exact ⟨hnodup, hmem, hpw⟩

/-- Deterministic list of bottom-in-`B_+` items across all agents. -/
def extItemsList (σ : Profile n) : List (Fin n) :=
  (List.finRange n).map fun a ↦
    botItem σ a (topChoiceSet σ) ⟨topChoice σ a, topChoice_mem_topChoiceSet σ a⟩

/-- First extreme anchor selected deterministically from `σ`. -/
def extremeAnchor1 (σ : Profile n) (hn : 0 < n) : Fin n :=
  (extItemsList σ).headD ⟨0, hn⟩

/-- Second extreme anchor selected deterministically from `σ` (equals `extremeAnchor1` if
`|B_ext| = 1`). -/
def extremeAnchor2 (σ : Profile n) (hn : 0 < n) : Fin n :=
  let b₁ := extremeAnchor1 σ hn
  ((extItemsList σ).filter fun x ↦ x != b₁).headD b₁

/-- Deterministic item-order recovery algorithm on input `σ : Profile n` (`lem:weak-item-order`). -/
def recoverItemOrder (σ : Profile n) (hn : 0 < n) : List (Fin n) :=
  let b₁ := extremeAnchor1 σ hn
  let b₂ := extremeAnchor2 σ hn
  let a₁ := ((List.finRange n).find? fun a ↦ topChoice σ a == b₁).getD ⟨0, hn⟩
  let a₂ := ((List.finRange n).find? fun a ↦ topChoice σ a == b₂).getD ⟨0, hn⟩
  orderedInliersFrom σ b₁ b₂ a₁ a₂

theorem mem_extItemsList_iff (σ : Profile n) (e : Fin n) :
    e ∈ extItemsList σ ↔ e ∈ extremeItems σ := by
  simp [extItemsList, mem_extremeItems_iff]

theorem extItemsList_length (σ : Profile n) : (extItemsList σ).length = n := by
  simp [extItemsList]

theorem extItemsList_map_val (σ : Profile n) :
    (extItemsList σ).map Fin.val =
      (List.finRange n).map fun a ↦
        (botItem σ a (topChoiceSet σ) ⟨topChoice σ a, topChoice_mem_topChoiceSet σ a⟩).val := by
  simp [extItemsList]

theorem extremeAnchor1_eq_headD (σ : Profile n) (hn : 0 < n) :
    extremeAnchor1 σ hn = (extItemsList σ).headD ⟨0, hn⟩ := by rfl

theorem extremeAnchor2_eq_headD (σ : Profile n) (hn : 0 < n) :
    extremeAnchor2 σ hn =
      ((extItemsList σ).filter fun x ↦ x != extremeAnchor1 σ hn).headD (extremeAnchor1 σ hn) := by
  rfl

theorem recoverItemOrder_eq_singleton (σ : Profile n) (hn : 0 < n)
    (hEq : extremeAnchor1 σ hn = extremeAnchor2 σ hn) :
    recoverItemOrder σ hn = [extremeAnchor1 σ hn] := by
  simp [recoverItemOrder, orderedInliersFrom, hEq]

theorem recoverItemOrder_eq_append (σ : Profile n) (hn : 0 < n)
    (hNe : extremeAnchor1 σ hn ≠ extremeAnchor2 σ hn) :
    let b₁ := extremeAnchor1 σ hn
    let b₂ := extremeAnchor2 σ hn
    let a₁ := ((List.finRange n).find? fun a ↦ topChoice σ a == b₁).getD ⟨0, hn⟩
    let a₂ := ((List.finRange n).find? fun a ↦ topChoice σ a == b₂).getD ⟨0, hn⟩
    recoverItemOrder σ hn =
      ((prefList σ a₂).filter (fun b ↦ decide (b ∈ leftPartitionSet σ b₁))).reverse ++
        (prefList σ a₁).filter (fun b ↦ decide (b ∈ midPartitionSet σ b₁ b₂)) ++
        (prefList σ a₁).filter (fun b ↦ decide (b ∈ rightPartitionSet σ b₂)) := by
  simp [recoverItemOrder, orderedInliersFrom, hNe]

/-- **Lemma (`lem:weak-item-order`, correctness)**:
On any profile `σ` with a consistent line metric `d`, `recoverItemOrder σ hn` recovers the exact
left-to-right ordering of `B_in`, or its reversal. -/
theorem recoverItemOrder_spec {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) :
    let π := recoverItemOrder σ hn
    π.Nodup ∧ (∀ b, b ∈ π ↔ b ∈ inlierSet σ) ∧
      (π.Pairwise (fun x y ↦ d.itemPos x < d.itemPos y) ∨
        π.Pairwise (fun x y ↦ d.itemPos y < d.itemPos x)) := by
  intro π
  let b₁ := extremeAnchor1 σ hn
  let b₂ := extremeAnchor2 σ hn
  let bL := leftExtreme d σ hn
  let bR := rightExtreme d σ hn
  have hExt : extremeItems σ = {bL, bR} := extremeItems_eq_pair hd hn
  have hne_ext : extItemsList σ ≠ [] := by
    intro h
    have : (extItemsList σ).length = n := by simp [extItemsList]
    rw [h] at this; simp at this; omega
  have hb₁_mem : b₁ ∈ extremeItems σ := by
    rw [← mem_extItemsList_iff]
    cases hlist : extItemsList σ with
    | nil => exact absurd hlist hne_ext
    | cons x xs => simp [b₁, extremeAnchor1, hlist]
  have hb₁_pair : b₁ = bL ∨ b₁ = bR := by
    simpa [hExt] using hb₁_mem
  have hb₁₂ : (b₁ = bL ∧ b₂ = bR) ∨ (b₁ = bR ∧ b₂ = bL) := by
    by_cases hEq : bL = bR
    · have hb₁_eq : b₁ = bL := by rcases hb₁_pair with h | h <;> simp [h, hEq]
      have hfilt : (extItemsList σ).filter (fun x ↦ x != b₁) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hx' : x ∈ ({bL, bR} : Finset (Fin n)) := hExt ▸ (mem_extItemsList_iff σ x).mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        have : x = b₁ := by rcases hx' with rfl | rfl <;> simp [hb₁_eq, hEq]
        simp [this]
      have hb₂_eq : b₂ = b₁ := by simp [b₂, extremeAnchor2, b₁, hfilt]
      exact Or.inl ⟨hb₁_eq, by simp [hb₂_eq, hb₁_eq, hEq]⟩
    · rcases hb₁_pair with hb₁L | hb₁R
      · left
        refine ⟨hb₁L, ?_⟩
        have hbR_in : bR ∈ (extItemsList σ).filter (fun x ↦ x != b₁) := by
          rw [List.mem_filter]
          refine ⟨(mem_extItemsList_iff σ bR).mpr (by simp [hExt]), ?_⟩
          simp [hb₁L, Ne.symm hEq]
        cases hfilt : (extItemsList σ).filter (fun x ↦ x != b₁) with
        | nil => rw [hfilt] at hbR_in; cases hbR_in
        | cons x xs =>
          have hx_in : x ∈ (extItemsList σ).filter (fun y ↦ y != b₁) := by simp [hfilt]
          rw [List.mem_filter] at hx_in
          have hx_pair : x = bL ∨ x = bR := by
            simpa [hExt] using (mem_extItemsList_iff σ x).mp hx_in.1
          have hx_ne : x ≠ bL := by simpa [hb₁L] using hx_in.2
          have hx_eq : x = bR := hx_pair.resolve_left hx_ne
          simp [b₂, extremeAnchor2, b₁, hfilt, hx_eq]
      · right
        refine ⟨hb₁R, ?_⟩
        have hbL_in : bL ∈ (extItemsList σ).filter (fun x ↦ x != b₁) := by
          rw [List.mem_filter]
          refine ⟨(mem_extItemsList_iff σ bL).mpr (by simp [hExt]), ?_⟩
          simp [hb₁R, hEq]
        cases hfilt : (extItemsList σ).filter (fun x ↦ x != b₁) with
        | nil => rw [hfilt] at hbL_in; cases hbL_in
        | cons x xs =>
          have hx_in : x ∈ (extItemsList σ).filter (fun y ↦ y != b₁) := by simp [hfilt]
          rw [List.mem_filter] at hx_in
          have hx_pair : x = bL ∨ x = bR := by
            simpa [hExt] using (mem_extItemsList_iff σ x).mp hx_in.1
          have hx_ne : x ≠ bR := by simpa [hb₁R] using hx_in.2
          have hx_eq : x = bL := hx_pair.resolve_right hx_ne
          simp [b₂, extremeAnchor2, b₁, hfilt, hx_eq]
  have hfind_top : ∀ b ∈ topChoiceSet σ,
      topChoice σ (((List.finRange n).find? fun a ↦ topChoice σ a == b).getD ⟨0, hn⟩) = b := by
    intro b hb
    rcases mem_topChoiceSet_iff.mp hb with ⟨a, ha⟩
    cases hfind : (List.finRange n).find? (fun a ↦ topChoice σ a == b) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind a (List.mem_finRange a)
      simp [ha] at hnone
    | some a' =>
      have hpred := List.find?_some hfind
      simpa using hpred
  let a₁ := ((List.finRange n).find? fun a ↦ topChoice σ a == b₁).getD ⟨0, hn⟩
  let a₂ := ((List.finRange n).find? fun a ↦ topChoice σ a == b₂).getD ⟨0, hn⟩
  rcases hb₁₂ with ⟨hb₁L, hb₂R⟩ | ⟨hb₁R, hb₂L⟩
  · have ha₁ : topChoice σ a₁ = bL := by
      have h := hfind_top b₁ (hb₁L ▸ leftExtreme_mem d σ hn)
      exact h.trans hb₁L
    have ha₂ : topChoice σ a₂ = bR := by
      have h := hfind_top b₂ (hb₂R ▸ rightExtreme_mem d σ hn)
      exact h.trans hb₂R
    have hspec := sorted_items_order hd hn ha₁ ha₂
    have hπeq : π = orderedInliersFrom σ bL bR a₁ a₂ := by
      change orderedInliersFrom σ b₁ b₂ a₁ a₂ = orderedInliersFrom σ bL bR a₁ a₂
      rw [hb₁L, hb₂R]
    rw [hπeq]
    exact ⟨hspec.1, hspec.2.1, Or.inl hspec.2.2⟩
  · have hd' : d.reflect.Consistent σ := LineMetric.consistent_reflect_iff.mpr hd
    have hL' : leftExtreme d.reflect σ hn = bR := leftExtreme_reflect d σ hn
    have hR' : rightExtreme d.reflect σ hn = bL := rightExtreme_reflect d σ hn
    have ha₁ : topChoice σ a₁ = leftExtreme d.reflect σ hn := by
      have h := hfind_top b₁ (hb₁R ▸ rightExtreme_mem d σ hn)
      exact h.trans (hb₁R.trans hL'.symm)
    have ha₂ : topChoice σ a₂ = rightExtreme d.reflect σ hn := by
      have h := hfind_top b₂ (hb₂L ▸ leftExtreme_mem d σ hn)
      exact h.trans (hb₂L.trans hR'.symm)
    have hspec := sorted_items_order hd' hn ha₁ ha₂
    have hπeq : π = orderedInliersFrom σ (leftExtreme d.reflect σ hn)
        (rightExtreme d.reflect σ hn) a₁ a₂ := by
      change orderedInliersFrom σ b₁ b₂ a₁ a₂ = _
      rw [hb₁R, hb₂L, hL', hR']
    rw [hπeq]
    refine ⟨hspec.1, hspec.2.1, Or.inr ?_⟩
    exact hspec.2.2.imp fun {x y} h ↦ by simpa [LineMetric.reflect_itemPos] using h

end ItemOrder

/-! ### Weak agent ordering (`prop:weak-agent-order`) -/

section WeakAgentOrder

variable {n : ℕ}

/-- The weak ordering `π_A` of agents obtained by ordering agents according to the position of
their top-choice item in `π_B` (`prop:weak-agent-order`). -/
def recoverWeakAgentOrder (σ : Profile n) (πB : List (Fin n)) : WeakRanking (Fin n) where
  AtLeast a₁ a₂ := πB.idxOf (topChoice σ a₁) ≤ πB.idxOf (topChoice σ a₂)
  total _ _ := le_total _ _
  trans _ _ _ h₁ h₂ := le_trans h₁ h₂

@[simp] theorem recoverWeakAgentOrder_atLeast_iff (σ : Profile n) (πB : List (Fin n))
    (a₁ a₂ : Fin n) :
    (recoverWeakAgentOrder σ πB).AtLeast a₁ a₂ ↔
      πB.idxOf (topChoice σ a₁) ≤ πB.idxOf (topChoice σ a₂) := by rfl

theorem recoverWeakAgentOrder_prefers_iff (σ : Profile n) (πB : List (Fin n)) (a₁ a₂ : Fin n) :
    (recoverWeakAgentOrder σ πB).Prefers a₁ a₂ ↔
      πB.idxOf (topChoice σ a₁) < πB.idxOf (topChoice σ a₂) := by
  simp [WeakRanking.Prefers, recoverWeakAgentOrder]

/-- **Lemma (`prop:weak-agent-order`, correctness)**:
When `π_B` is oriented consistently with the true left-to-right ordering of `B_in`, the weak order
`π_A = recoverWeakAgentOrder σ π_B` satisfies:
1. Two agents lie in the same equivalence class of `π_A` iff they share the same top-choice item.
2. If `a₁` strictly precedes `a₂` in `π_A`, then `a₁ < a₂` in the true left-to-right line order. -/
theorem recoverWeakAgentOrder_spec {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    {πB : List (Fin n)} (hmem : ∀ b, b ∈ πB ↔ b ∈ inlierSet σ)
    (hsorted : πB.Pairwise (fun x y ↦ d.itemPos x < d.itemPos y)) :
    let πA := recoverWeakAgentOrder σ πB
    (∀ a₁ a₂ : Fin n, (πA.AtLeast a₁ a₂ ∧ πA.AtLeast a₂ a₁) ↔ topChoice σ a₁ = topChoice σ a₂) ∧
    (∀ a₁ a₂ : Fin n, πA.Prefers a₁ a₂ → d.agentPos a₁ < d.agentPos a₂) := by
  intro πA
  have htop_mem : ∀ a : Fin n, topChoice σ a ∈ πB := fun a ↦
    (hmem _).mpr (topChoiceSet_subset_inlierSet σ (topChoice_mem_topChoiceSet σ a))
  have hidx_lt : ∀ x ∈ πB, ∀ y ∈ πB, πB.idxOf x < πB.idxOf y → d.itemPos x < d.itemPos y := by
    intro x hx y hy hlt
    have hx_len : πB.idxOf x < πB.length := List.idxOf_lt_length_of_mem hx
    have hy_len : πB.idxOf y < πB.length := List.idxOf_lt_length_of_mem hy
    have hrel := List.pairwise_iff_getElem.mp hsorted (πB.idxOf x) (πB.idxOf y) hx_len hy_len hlt
    simpa [List.getElem_idxOf] using hrel
  refine ⟨?_, ?_⟩
  · intro a₁ a₂
    simp only [πA, recoverWeakAgentOrder_atLeast_iff, ← le_antisymm_iff]
    constructor
    · intro hEq
      have h1 := List.idxOf_lt_length_of_mem (htop_mem a₁)
      have h2 := List.idxOf_lt_length_of_mem (htop_mem a₂)
      have hget : πB[πB.idxOf (topChoice σ a₁)]'h1 = πB[πB.idxOf (topChoice σ a₂)]'h2 := by
        simp [hEq]
      simpa [List.getElem_idxOf] using hget
    · intro hEq; rw [hEq]
  · intro a₁ a₂ hpref
    rw [recoverWeakAgentOrder_prefers_iff] at hpref
    have ht_lt : d.itemPos (topChoice σ a₁) < d.itemPos (topChoice σ a₂) :=
      hidx_lt _ (htop_mem a₁) _ (htop_mem a₂) hpref
    have hne : a₁ ≠ a₂ := fun h ↦ by subst h; exact lt_irrefl _ ht_lt
    have hd1 : d.dist a₁ (topChoice σ a₁) ≤ d.dist a₁ (topChoice σ a₂) :=
      hd.topChoice_dist_le a₁ (topChoice σ a₂)
    have hd2 : d.dist a₂ (topChoice σ a₂) ≤ d.dist a₂ (topChoice σ a₁) :=
      hd.topChoice_dist_le a₂ (topChoice σ a₁)
    have hmid1 : 2 * d.agentPos a₁ ≤
        d.itemPos (topChoice σ a₁) + d.itemPos (topChoice σ a₂) := by
      simp only [LineMetric.dist_eq_abs_sub] at hd1
      rcases le_total (d.agentPos a₁) (d.itemPos (topChoice σ a₁)) with h1 | h1
      · linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hd1
        rcases le_total (d.agentPos a₁) (d.itemPos (topChoice σ a₂)) with h2 | h2
        · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hd1; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hd1; linarith
    have hmid2 : d.itemPos (topChoice σ a₁) + d.itemPos (topChoice σ a₂) ≤
        2 * d.agentPos a₂ := by
      simp only [LineMetric.dist_eq_abs_sub] at hd2
      rcases le_total (d.itemPos (topChoice σ a₂)) (d.agentPos a₂) with h1 | h1
      · linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hd2
        rcases le_total (d.itemPos (topChoice σ a₁)) (d.agentPos a₂) with h2 | h2
        · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hd2; linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hd2; linarith
    exact lt_of_le_of_ne (by linarith) (fun h ↦ hne (d.agentPos_injective h))

end WeakAgentOrder

end Papers.arxiv_2607_09038
