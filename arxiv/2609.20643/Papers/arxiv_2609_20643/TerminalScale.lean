module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Intrinsic Ball Geometry and Global Terminal Scale

This module formalizes Section 2.3 of `arXiv:2609.20643`:

- Intrinsic ball geometry and exact turning measure evaluation on intrinsic balls (for both
  compact arcs and closed simple convex curves).
- Existence, uniqueness, monotonicity, and uniform bounds for the global terminal tangential
  scale $r_R(\xi)$ and angular cutoff $\rho_R(\xi)$.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

namespace ConvexPlanarCurve

variable (Γ : ConvexPlanarCurve)

/-! ### 1. Intrinsic Ball Geometry and Turning Measure -/

/-- Exact formula for `Γ.paramDist` on `[0, L]` when `Γ` is closed. -/
lemma paramDist_eq_min_of_closed (hc : Γ.isClosed = true) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 Γ.length) (ht : t ∈ Set.Icc 0 Γ.length) :
    Γ.paramDist t s = min |s - t| (Γ.length - |s - t|) := by
  rw [paramDist_def]
  simp only [hc, ↓reduceIte]
  have hLpos : 0 < Γ.length := Γ.length_pos
  have habs_le : |s - t| ≤ Γ.length := by
    rw [abs_le]
    exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  rcases le_or_gt |s - t| (Γ.length / 2) with hle | hgt
  · have hmin : min |s - t| (Γ.length - |s - t|) = |s - t| := min_eq_left (by linarith)
    rw [hmin]
    have hts : |t - s| ≤ |Γ.length| / 2 := by
      rw [abs_sub_comm, abs_of_pos hLpos]; exact hle
    rw [(AddCircle.norm_coe_eq_abs_iff (p := Γ.length) hLpos.ne').mpr hts, abs_sub_comm]
  · have hmin : min |s - t| (Γ.length - |s - t|) = Γ.length - |s - t| :=
      min_eq_right (by linarith)
    rw [hmin]
    rcases le_total t s with hts | hst
    · have habs : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hts)
      have hcast : ((t - s : ℝ) : AddCircle Γ.length) =
          ((t - s + Γ.length : ℝ) : AddCircle Γ.length) := by
        rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      rw [hcast, habs]
      have hbd : |t - s + Γ.length| ≤ |Γ.length| / 2 := by
        rw [abs_of_pos hLpos, abs_of_nonneg (by linarith [hs.2, ht.1])]
        linarith
      rw [(AddCircle.norm_coe_eq_abs_iff (p := Γ.length) hLpos.ne').mpr hbd,
        abs_of_nonneg (by linarith [hs.2, ht.1])]
      ring
    · have habs : |s - t| = t - s := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      have hcast : ((t - s : ℝ) : AddCircle Γ.length) =
          ((t - s - Γ.length : ℝ) : AddCircle Γ.length) := by
        have h1 : t - s = (t - s - Γ.length) + Γ.length := by ring
        conv_lhs => rw [h1]
        rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      rw [hcast, habs]
      have hbd : |t - s - Γ.length| ≤ |Γ.length| / 2 := by
        rw [abs_of_pos hLpos, abs_of_nonpos (by linarith [hs.1, ht.2])]
        linarith
      rw [(AddCircle.norm_coe_eq_abs_iff (p := Γ.length) hLpos.ne').mpr hbd,
        abs_of_nonpos (by linarith [hs.1, ht.2])]
      ring

/-- Strict monotonicity of `Γ.angle` on `Γ.paramDomain`. -/
lemma strictMonoOn_angle : StrictMonoOn Γ.angle Γ.paramDomain := by
  rw [paramDomain_def]
  exact Γ.strictMono_angle

/-- For a non-closed arc, the parameter ball `paramBall t r` is `[0, L] ∩ (t - r, t + r)`. -/
lemma paramBall_eq_of_not_closed (hc : !Γ.isClosed) (t r : ℝ) :
    Γ.paramBall t r = Set.Icc 0 Γ.length ∩ Set.Ioo (t - r) (t + r) := by
  have hcf : Γ.isClosed = false := by simpa using hc
  ext s
  simp only [paramBall_def, paramDist_def, hcf, Bool.false_eq_true, ↓reduceIte,
    Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hs, hlt⟩
    rw [abs_sub_lt_iff] at hlt
    exact ⟨hs, by linarith, by linarith⟩
  · rintro ⟨hs, h1, h2⟩
    refine ⟨hs, ?_⟩
    rw [abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩

/-- Explicit interval decomposition of `paramBall t r` for a closed curve when `0 < r ≤ L / 2`. -/
lemma paramBall_eq_of_closed_cases (hc : Γ.isClosed = true) {t r : ℝ}
    (ht : t ∈ Set.Icc 0 Γ.length) (hr0 : 0 < r) (hrL : 2 * r ≤ Γ.length) :
    (0 ≤ t - r ∧ t + r ≤ Γ.length → Γ.paramBall t r = Set.Ioo (t - r) (t + r)) ∧
    (t - r < 0 → Γ.paramBall t r = Set.Ico 0 (t + r) ∪ Set.Ioc (t - r + Γ.length) Γ.length) ∧
    (Γ.length < t + r →
      Γ.paramBall t r = Set.Ico 0 (t + r - Γ.length) ∪ Set.Ioc (t - r) Γ.length) := by
  have hmem : ∀ s, s ∈ Γ.paramBall t r ↔
      s ∈ Set.Icc 0 Γ.length ∧ (|s - t| < r ∨ Γ.length - |s - t| < r) := by
    intro s
    simp only [paramBall_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hs, hlt⟩
      rw [Γ.paramDist_eq_min_of_closed hc hs ht, min_lt_iff] at hlt
      exact ⟨hs, hlt⟩
    · rintro ⟨hs, hlt⟩
      refine ⟨hs, ?_⟩
      rw [Γ.paramDist_eq_min_of_closed hc hs ht, min_lt_iff]
      exact hlt
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    ext s
    rw [hmem]
    simp only [Set.mem_Ioo, Set.mem_Icc]
    constructor
    · rintro ⟨hs, hlt | hlt⟩
      · rw [abs_sub_lt_iff] at hlt; exact ⟨by linarith, by linarith⟩
      · rcases le_total s t with hst | hts
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hlt
          linarith [hs.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hlt
          linarith [hs.2]
    · rintro ⟨hs1, hs2⟩
      refine ⟨⟨by linarith, by linarith⟩, Or.inl ?_⟩
      rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
  · intro hlt0
    ext s
    rw [hmem]
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨hs, h1 | h2⟩
      · rw [abs_sub_lt_iff] at h1
        exact Or.inl ⟨hs.1, by linarith⟩
      · rcases le_total s t with hst | hts
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h2
          linarith [hs.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hts)] at h2
          exact Or.inr ⟨by linarith, hs.2⟩
    · rintro (⟨hs1, hs2⟩ | ⟨hs1, hs2⟩)
      · refine ⟨⟨hs1, by linarith [ht.1]⟩, Or.inl ?_⟩
        rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
      · refine ⟨⟨by linarith [ht.1], hs2⟩, Or.inr ?_⟩
        have hst : t ≤ s := by linarith
        rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        linarith
  · intro hgtL
    ext s
    rw [hmem]
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨hs, h1 | h2⟩
      · rw [abs_sub_lt_iff] at h1
        exact Or.inr ⟨by linarith, hs.2⟩
      · rcases le_total s t with hst | hts
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h2
          exact Or.inl ⟨hs.1, by linarith⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr hts)] at h2
          linarith [hs.2]
    · rintro (⟨hs1, hs2⟩ | ⟨hs1, hs2⟩)
      · refine ⟨⟨hs1, by linarith [ht.2]⟩, Or.inr ?_⟩
        have hst : s ≤ t := by linarith
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
        linarith
      · refine ⟨⟨by linarith [ht.2], hs2⟩, Or.inl ?_⟩
        rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- Auxiliary turning measure evaluation on half-open intervals `[a, b)` and `(a, b]`. -/
lemma paramTurningMeasure_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Γ.length) :
    Γ.paramTurningMeasure (Set.Ico a b) = ENNReal.ofReal (Γ.angle b - Γ.angle a) := by
  have h1 : Γ.paramTurningMeasure (Set.Ioo a b) ≤ Γ.paramTurningMeasure (Set.Ico a b) :=
    measure_mono Set.Ioo_subset_Ico_self
  have h2 : Γ.paramTurningMeasure (Set.Ico a b) ≤ Γ.paramTurningMeasure (Set.Icc a b) :=
    measure_mono Set.Ico_subset_Icc_self
  rw [Γ.paramTurningMeasure_Ioo ha hab hb] at h1
  rw [Γ.paramTurningMeasure_Icc ha hab hb] at h2
  exact le_antisymm h2 h1

/-- Auxiliary turning measure evaluation on half-open intervals `(a, b]`. -/
lemma paramTurningMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Γ.length) :
    Γ.paramTurningMeasure (Set.Ioc a b) = ENNReal.ofReal (Γ.angle b - Γ.angle a) := by
  have h1 : Γ.paramTurningMeasure (Set.Ioo a b) ≤ Γ.paramTurningMeasure (Set.Ioc a b) :=
    measure_mono Set.Ioo_subset_Ioc_self
  have h2 : Γ.paramTurningMeasure (Set.Ioc a b) ≤ Γ.paramTurningMeasure (Set.Icc a b) :=
    measure_mono Set.Ioc_subset_Icc_self
  rw [Γ.paramTurningMeasure_Ioo ha hab hb] at h1
  rw [Γ.paramTurningMeasure_Icc ha hab hb] at h2
  exact le_antisymm h2 h1

/-- Exact turning measure of `Γ.paramBall t r` for `t ∈ [0, L]` and `0 < r ≤ 4 * r_*`,
handling both compact arcs (truncated at endpoints) and closed curves (wrapping modulo `L`). -/
lemma paramTurningMeasure_paramBall_eq_angle_diff {t r : ℝ}
    (ht : t ∈ Set.Icc 0 Γ.length) (hr0 : 0 < r) (hr4 : r ≤ 4 * Γ.structuralRadius) :
    Γ.paramTurningMeasure (Γ.paramBall t r) =
      if Γ.isClosed then
        ENNReal.ofReal (Γ.angle (t + r) - Γ.angle (t - r))
      else
        ENNReal.ofReal (Γ.angle (min Γ.length (t + r)) - Γ.angle (max 0 (t - r))) := by
  have hrL : 2 * r ≤ Γ.length := by linarith [Γ.eight_mul_structuralRadius_le]
  by_cases hc : Γ.isClosed = true
  · simp only [hc, ↓reduceIte]
    have hcases := Γ.paramBall_eq_of_closed_cases hc ht hr0 hrL
    have hdom_all : ∀ u, u ∈ Γ.paramDomain := by simp [paramDomain_def, hc]
    by_cases h1 : t - r < 0
    · rw [hcases.2.1 h1]
      have hdisj : Disjoint (Set.Ico 0 (t + r)) (Set.Ioc (t - r + Γ.length) Γ.length) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.2, hx2.1]
      rw [measure_union hdisj measurableSet_Ioc,
        Γ.paramTurningMeasure_Ico le_rfl (by linarith [ht.1]) (by linarith),
        Γ.paramTurningMeasure_Ioc (by linarith [ht.1]) (by linarith) le_rfl]
      have hnn1 : 0 ≤ Γ.angle (t + r) - Γ.angle 0 :=
        sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn (hdom_all 0) (hdom_all (t + r))
          (by linarith [ht.1]))
      have hnn2 : 0 ≤ Γ.angle Γ.length - Γ.angle (t - r + Γ.length) :=
        sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn (hdom_all _) (hdom_all _) (by linarith))
      rw [← ENNReal.ofReal_add hnn1 hnn2]
      congr 1
      have hper0 := Γ.periodic_angle hc 0
      rw [zero_add] at hper0
      have hper1 := Γ.periodic_angle hc (t - r)
      linarith
    · push Not at h1
      by_cases h2 : Γ.length < t + r
      · rw [hcases.2.2 h2]
        have hdisj : Disjoint (Set.Ico 0 (t + r - Γ.length)) (Set.Ioc (t - r) Γ.length) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          linarith [hx1.2, hx2.1]
        rw [measure_union hdisj measurableSet_Ioc,
          Γ.paramTurningMeasure_Ico le_rfl (by linarith) (by linarith [ht.2]),
          Γ.paramTurningMeasure_Ioc h1 (by linarith [ht.2]) le_rfl]
        have hnn1 : 0 ≤ Γ.angle (t + r - Γ.length) - Γ.angle 0 :=
          sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn (hdom_all _) (hdom_all _) (by linarith))
        have hnn2 : 0 ≤ Γ.angle Γ.length - Γ.angle (t - r) :=
          sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn (hdom_all _) (hdom_all _)
            (by linarith [ht.2]))
        rw [← ENNReal.ofReal_add hnn1 hnn2]
        congr 1
        have hper0 := Γ.periodic_angle hc 0
        rw [zero_add] at hper0
        have hper1 := Γ.periodic_angle hc (t + r - Γ.length)
        have hsub : t + r - Γ.length + Γ.length = t + r := by ring
        rw [hsub] at hper1
        linarith
      · push Not at h2
        rw [hcases.1 ⟨h1, h2⟩, Γ.paramTurningMeasure_Ioo h1 (by linarith) h2]
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have hball : Γ.paramBall t r = Set.Icc 0 Γ.length ∩ Set.Ioo (t - r) (t + r) :=
      Γ.paramBall_eq_of_not_closed (by simp [hcf]) t r
    set a := max 0 (t - r)
    set b := min Γ.length (t + r)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hbL : b ≤ Γ.length := min_le_left _ _
    have hab : a ≤ b := by
      simp only [a, b, max_le_iff, le_min_iff]
      exact ⟨⟨Γ.length_pos.le, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    have hsub1 : Set.Ioo a b ⊆ Γ.paramBall t r := by
      rw [hball]
      intro s hs
      have hs1 : 0 < s := lt_of_le_of_lt ha0 hs.1
      have hs2 : s < Γ.length := lt_of_lt_of_le hs.2 hbL
      have hs3 : t - r < s := lt_of_le_of_lt (le_max_right _ _) hs.1
      have hs4 : s < t + r := lt_of_lt_of_le hs.2 (min_le_right _ _)
      exact ⟨⟨hs1.le, hs2.le⟩, ⟨hs3, hs4⟩⟩
    have hsub2 : Γ.paramBall t r ⊆ Set.Icc a b := by
      rw [hball]
      rintro s ⟨⟨hs1, hs2⟩, ⟨hs3, hs4⟩⟩
      exact ⟨max_le hs1 hs3.le, le_min hs2 hs4.le⟩
    have hle1 := measure_mono (μ := Γ.paramTurningMeasure) hsub1
    have hle2 := measure_mono (μ := Γ.paramTurningMeasure) hsub2
    rw [Γ.paramTurningMeasure_Ioo ha0 hab hbL] at hle1
    rw [Γ.paramTurningMeasure_Icc ha0 hab hbL] at hle2
    exact le_antisymm hle2 hle1

/-- Every intrinsic ball of positive radius around a point of `Γ` has strictly positive turning
measure. -/
lemma turningMeasure_intrinsicBall_pos_of_pos {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ Γ.carrier) {r : ℝ} (hr : 0 < r) :
    0 < Γ.turningMeasure (Γ.intrinsicBall ξ r) := by
  set t := Γ.paramOf ξ
  have ht : t ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hξ
  rw [← Γ.pos_paramOf hξ, Γ.turningMeasure_intrinsicBall_pos ht]
  set r' := min r (4 * Γ.structuralRadius)
  have hr'0 : 0 < r' := lt_min hr (by linarith [Γ.structuralRadius_pos])
  have hr'le : r' ≤ r := min_le_left _ _
  have hr'4 : r' ≤ 4 * Γ.structuralRadius := min_le_right _ _
  have hmono : Γ.paramTurningMeasure (Γ.paramBall t r') ≤
      Γ.paramTurningMeasure (Γ.paramBall t r) :=
    measure_mono (Γ.paramBall_mono hr'le)
  refine lt_of_lt_of_le ?_ hmono
  rw [Γ.paramTurningMeasure_paramBall_eq_angle_diff ht hr'0 hr'4]
  split_ifs with hc
  · rw [ENNReal.ofReal_pos]
    have hdom : ∀ u, u ∈ Γ.paramDomain := by simp [paramDomain_def, hc]
    exact sub_pos.mpr (Γ.strictMonoOn_angle (hdom _) (hdom _) (by linarith))
  · rw [ENNReal.ofReal_pos]
    have ha_mem : max 0 (t - r') ∈ Γ.paramDomain :=
      Γ.Icc_subset_paramDomain ⟨le_max_left _ _, max_le Γ.length_pos.le (by linarith [ht.2])⟩
    have hb_mem : min Γ.length (t + r') ∈ Γ.paramDomain :=
      Γ.Icc_subset_paramDomain ⟨le_min Γ.length_pos.le (by linarith [ht.1]), min_le_left _ _⟩
    have hlt : max 0 (t - r') < min Γ.length (t + r') := by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨Γ.length_pos, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    exact sub_pos.mpr (Γ.strictMonoOn_angle ha_mem hb_mem hlt)

/-- Length bounds for `Γ.paramBall t r` when `t ∈ [0, L]` and `0 < r ≤ Γ.structuralRadius`:
its Lebesgue measure lies in `[r, 2 r]`. -/
lemma paramBall_length_bounds {t r : ℝ} (ht : t ∈ Set.Icc 0 Γ.length)
    (hr0 : 0 < r) (hr : r ≤ Γ.structuralRadius) :
    r ≤ (volume (Γ.paramBall t r)).toReal ∧ (volume (Γ.paramBall t r)).toReal ≤ 2 * r := by
  have hrL : 2 * r ≤ Γ.length := by linarith [Γ.eight_mul_structuralRadius_le]
  by_cases hc : Γ.isClosed = true
  · have hcases := Γ.paramBall_eq_of_closed_cases hc ht hr0 hrL
    have hvol : volume (Γ.paramBall t r) = ENNReal.ofReal (2 * r) := by
      by_cases h1 : t - r < 0
      · rw [hcases.2.1 h1]
        have hdisj : Disjoint (Set.Ico 0 (t + r)) (Set.Ioc (t - r + Γ.length) Γ.length) := by
          rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
        rw [measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
          ← ENNReal.ofReal_add (by linarith [ht.1]) (by linarith)]
        congr 1; ring
      · push Not at h1
        by_cases h2 : Γ.length < t + r
        · rw [hcases.2.2 h2]
          have hdisj : Disjoint (Set.Ico 0 (t + r - Γ.length)) (Set.Ioc (t - r) Γ.length) := by
            rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
          rw [measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
            ← ENNReal.ofReal_add (by linarith) (by linarith [ht.2])]
          congr 1; ring
        · push Not at h2
          rw [hcases.1 ⟨h1, h2⟩, Real.volume_Ioo]
          congr 1; ring
    rw [hvol, ENNReal.toReal_ofReal (by linarith)]
    exact ⟨by linarith, le_rfl⟩
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    have hball := Γ.paramBall_eq_of_not_closed (by simp [hcf]) t r
    set a := max 0 (t - r)
    set b := min Γ.length (t + r)
    have hsub1 : Set.Ioo a b ⊆ Γ.paramBall t r := by
      rw [hball]; intro s hs
      exact ⟨⟨(lt_of_le_of_lt (le_max_left _ _) hs.1).le,
        (lt_of_lt_of_le hs.2 (min_le_left _ _)).le⟩,
        ⟨lt_of_le_of_lt (le_max_right _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩⟩
    have hsub2 : Γ.paramBall t r ⊆ Set.Icc a b := by
      rw [hball]; rintro s ⟨⟨hs1, hs2⟩, ⟨hs3, hs4⟩⟩
      exact ⟨max_le hs1 hs3.le, le_min hs2 hs4.le⟩
    have hvol : volume (Γ.paramBall t r) = ENNReal.ofReal (b - a) := by
      have h1 := measure_mono (μ := volume) hsub1
      have h2 := measure_mono (μ := volume) hsub2
      rw [Real.volume_Ioo] at h1
      rw [Real.volume_Icc] at h2
      exact le_antisymm h2 h1
    have hba_le : b - a ≤ 2 * r := by
      have hb : b ≤ t + r := min_le_right _ _
      have ha : t - r ≤ a := le_max_right _ _
      linarith
    have hba_ge : r ≤ b - a := by
      rcases le_or_gt (t - r) 0 with h1 | h1
      · have ha : a = 0 := max_eq_left h1
        have hb : b = t + r := min_eq_right (by linarith)
        rw [ha, hb]; linarith [ht.1]
      · have ha : a = t - r := max_eq_right h1.le
        rcases le_or_gt (t + r) Γ.length with h2 | h2
        · have hb : b = t + r := min_eq_right h2
          rw [ha, hb]; linarith
        · have hb : b = Γ.length := min_eq_left h2.le
          rw [ha, hb]; linarith [ht.2]
    rw [hvol, ENNReal.toReal_ofReal (by linarith)]
    exact ⟨hba_ge, hba_le⟩

/-- One-sided subarc inside `Γ.paramBall t r`: for `t ∈ [0, L]` and `0 < r ≤ Γ.structuralRadius`,
either `[t - r, t] ⊆ Γ.paramDomain` (with `(t - r, t] ⊆ [0, L]` for arcs) or `[t, t + r] ⊆
Γ.paramDomain`. -/
lemma exists_oneSided_subarc_of_paramBall {t r : ℝ} (ht : t ∈ Set.Icc 0 Γ.length)
    (hr0 : 0 < r) (hr : r ≤ Γ.structuralRadius) :
    (Set.Icc (t - r) t ⊆ Γ.paramDomain ∧
      (∀ s ∈ Set.Ioc (t - r) t, Γ.pos s ∈ Γ.intrinsicBall (Γ.pos t) r)) ∨
    (Set.Icc t (t + r) ⊆ Γ.paramDomain ∧
      (∀ s ∈ Set.Ico t (t + r), Γ.pos s ∈ Γ.intrinsicBall (Γ.pos t) r)) := by
  have hrL : 2 * r ≤ Γ.length := by linarith [Γ.eight_mul_structuralRadius_le]
  by_cases hc : Γ.isClosed = true
  · right
    refine ⟨by simp [paramDomain_def, hc], ?_⟩
    intro s hs
    have hs_mem : Γ.pos s ∈ Γ.carrier := by
      rw [carrier_def]
      by_cases hsL : s ≤ Γ.length
      · exact ⟨s, ⟨by linarith [hs.1, ht.1], hsL⟩, rfl⟩
      · push Not at hsL
        refine ⟨s - Γ.length, ⟨by linarith, by linarith [hs.2, ht.2]⟩, ?_⟩
        have hper := Γ.periodic_pos hc (s - Γ.length)
        simpa [sub_add_cancel] using hper.symm
    rw [intrinsicBall_def, Set.mem_ofPred_eq]
    refine ⟨hs_mem, ?_⟩
    by_cases hsL : s ≤ Γ.length
    · rw [Γ.intrinsicDist_pos ht ⟨by linarith [hs.1, ht.1], hsL⟩]
      exact (Γ.paramDist_le_abs t s).trans_lt (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
    · push Not at hsL
      have hpos : Γ.pos s = Γ.pos (s - Γ.length) := by
        simpa [sub_add_cancel] using Γ.periodic_pos hc (s - Γ.length)
      rw [hpos, Γ.intrinsicDist_pos ht ⟨by linarith, by linarith [hs.2, ht.2]⟩]
      have hper_d := Γ.paramDist_add_length_right hc t (s - Γ.length)
      rw [sub_add_cancel] at hper_d
      rw [← hper_d]
      exact (Γ.paramDist_le_abs t s).trans_lt (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    rcases le_or_gt (t + r) Γ.length with hright | hleft
    · right
      refine ⟨?_, ?_⟩
      · intro s hs
        simp only [paramDomain_def, hcf, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
        exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩
      · intro s hs
        have hsI : s ∈ Set.Icc 0 Γ.length := ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩
        rw [intrinsicBall_def, Set.mem_ofPred_eq]
        refine ⟨by rw [carrier_def]; exact ⟨s, hsI, rfl⟩, ?_⟩
        rw [Γ.intrinsicDist_pos ht hsI]
        exact (Γ.paramDist_le_abs t s).trans_lt (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
    · left
      have htr0 : 0 ≤ t - r := by linarith
      refine ⟨?_, ?_⟩
      · intro s hs
        simp only [paramDomain_def, hcf, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
        exact ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
      · intro s hs
        have hsI : s ∈ Set.Icc 0 Γ.length := ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
        rw [intrinsicBall_def, Set.mem_ofPred_eq]
        refine ⟨by rw [carrier_def]; exact ⟨s, hsI, rfl⟩, ?_⟩
        rw [Γ.intrinsicDist_pos ht hsI]
        exact (Γ.paramDist_le_abs t s).trans_lt (by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1])

/-! ### 2. Terminal Product, Threshold, Scale, and Cutoff Properties -/

/-- Exact real-valued formula for `Γ.turningMeasure (Γ.intrinsicBall (Γ.pos t) r).toReal` on
`0 ≤ r ≤ 4 * Γ.structuralRadius`. -/
lemma turningMeasure_intrinsicBall_toReal_eq {t r : ℝ} (ht : t ∈ Set.Icc 0 Γ.length)
    (hr0 : 0 ≤ r) (hr4 : r ≤ 4 * Γ.structuralRadius) :
    (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos t) r)).toReal =
      if Γ.isClosed then
        Γ.angle (t + r) - Γ.angle (t - r)
      else
        Γ.angle (min Γ.length (t + r)) - Γ.angle (max 0 (t - r)) := by
  rw [Γ.turningMeasure_intrinsicBall_pos ht]
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · have hemp : Γ.paramBall t 0 = ∅ := by
      ext s
      simp only [paramBall_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro _
      exact Γ.paramDist_nonneg t s
    rw [hemp, measure_empty, ENNReal.toReal_zero]
    split_ifs
    · simp
    · rw [add_zero, sub_zero, min_eq_right ht.2, max_eq_right ht.1, sub_self]
  · rw [Γ.paramTurningMeasure_paramBall_eq_angle_diff ht hrpos hr4]
    split_ifs with hc
    · have hdom : ∀ u, u ∈ Γ.paramDomain := by simp [paramDomain_def, hc]
      exact ENNReal.toReal_ofReal (sub_nonneg.mpr
        (Γ.strictMonoOn_angle.monotoneOn (hdom _) (hdom _) (by linarith)))
    · have ha : max 0 (t - r) ∈ Γ.paramDomain :=
        Γ.Icc_subset_paramDomain ⟨le_max_left _ _, max_le Γ.length_pos.le (by linarith [ht.2])⟩
      have hb : min Γ.length (t + r) ∈ Γ.paramDomain :=
        Γ.Icc_subset_paramDomain ⟨le_min Γ.length_pos.le (by linarith [ht.1]), min_le_left _ _⟩
      have hab : max 0 (t - r) ≤ min Γ.length (t + r) := by
        simp only [max_le_iff, le_min_iff]
        exact ⟨⟨Γ.length_pos.le, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
      exact ENNReal.toReal_ofReal (sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn ha hb hab))

@[simp]
lemma terminalProd_zero (ξ : EuclideanSpace ℝ (Fin 2)) : Γ.terminalProd ξ 0 = 0 := by
  rw [terminalProd_def, zero_mul]

/-- `r ↦ Γ.terminalProd ξ r` is continuous on `[0, 4 * Γ.structuralRadius]`. -/
lemma continuousOn_terminalProd {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    ContinuousOn (fun r ↦ Γ.terminalProd ξ r) (Set.Icc 0 (4 * Γ.structuralRadius)) := by
  set t := Γ.paramOf ξ
  have ht : t ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hξ
  have hcongr : Set.EqOn (fun r ↦ Γ.terminalProd ξ r)
      (fun r ↦ r * if Γ.isClosed then Γ.angle (t + r) - Γ.angle (t - r)
        else Γ.angle (min Γ.length (t + r)) - Γ.angle (max 0 (t - r)))
      (Set.Icc 0 (4 * Γ.structuralRadius)) := by
    intro r hr
    dsimp only
    rw [terminalProd_def, ← Γ.pos_paramOf hξ,
      Γ.turningMeasure_intrinsicBall_toReal_eq ht hr.1 hr.2]
  refine ContinuousOn.congr ?_ hcongr
  split_ifs with hc
  · have hcont : Continuous Γ.angle := by
      have hdom : Γ.paramDomain = Set.univ := by simp [paramDomain_def, hc]
      rw [← continuousOn_univ, ← hdom]
      exact Γ.continuousOn_angle
    exact (continuous_id.mul
      ((hcont.comp (continuous_const.add continuous_id)).sub
        (hcont.comp (continuous_const.sub continuous_id)))).continuousOn
  · have hcont : ContinuousOn Γ.angle (Set.Icc 0 Γ.length) :=
      Γ.continuousOn_angle.mono Γ.Icc_subset_paramDomain
    have h1 : ContinuousOn (fun r ↦ Γ.angle (min Γ.length (t + r)))
        (Set.Icc 0 (4 * Γ.structuralRadius)) := by
      refine hcont.comp
        ((continuous_const.min (continuous_const.add continuous_id)).continuousOn) ?_
      intro r hr
      exact ⟨le_min Γ.length_pos.le (by linarith [ht.1, hr.1]), min_le_left _ _⟩
    have h2 : ContinuousOn (fun r ↦ Γ.angle (max 0 (t - r)))
        (Set.Icc 0 (4 * Γ.structuralRadius)) := by
      refine hcont.comp
        ((continuous_const.max (continuous_const.sub continuous_id)).continuousOn) ?_
      intro r hr
      exact ⟨le_max_left _ _, max_le Γ.length_pos.le (by linarith [ht.2, hr.1])⟩
    exact continuousOn_id.mul (h1.sub h2)

/-- `r ↦ Γ.terminalProd ξ r` is strictly increasing on `[0, 4 * Γ.structuralRadius]`. -/
lemma strictMonoOn_terminalProd {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    StrictMonoOn (fun r ↦ Γ.terminalProd ξ r) (Set.Icc 0 (4 * Γ.structuralRadius)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr2pos : 0 < r₂ := lt_of_le_of_lt hr₁.1 hlt
  have hpos2 : 0 < (Γ.turningMeasure (Γ.intrinsicBall ξ r₂)).toReal :=
    ENNReal.toReal_pos (Γ.turningMeasure_intrinsicBall_pos_of_pos hξ hr2pos).ne'
      (Γ.turningMeasure_ne_top _)
  have hmono : (Γ.turningMeasure (Γ.intrinsicBall ξ r₁)).toReal ≤
      (Γ.turningMeasure (Γ.intrinsicBall ξ r₂)).toReal :=
    ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) (measure_mono (Γ.intrinsicBall_mono hlt.le))
  dsimp only
  rw [terminalProd_def, terminalProd_def]
  calc r₁ * (Γ.turningMeasure (Γ.intrinsicBall ξ r₁)).toReal
      ≤ r₁ * (Γ.turningMeasure (Γ.intrinsicBall ξ r₂)).toReal :=
        mul_le_mul_of_nonneg_left hmono hr₁.1
    _ < r₂ * (Γ.turningMeasure (Γ.intrinsicBall ξ r₂)).toReal :=
        mul_lt_mul_of_pos_right hlt hpos2

/-- Continuity of `t ↦ Γ.terminalProd (Γ.pos t) r` on `[0, L]` for any fixed `0 ≤ r ≤ 4 r_*`. -/
lemma continuousOn_terminalProd_pos {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 4 * Γ.structuralRadius) :
    ContinuousOn (fun t ↦ Γ.terminalProd (Γ.pos t) r) (Set.Icc 0 Γ.length) := by
  have hcongr : Set.EqOn (fun t ↦ Γ.terminalProd (Γ.pos t) r)
      (fun t ↦ r * if Γ.isClosed then Γ.angle (t + r) - Γ.angle (t - r)
        else Γ.angle (min Γ.length (t + r)) - Γ.angle (max 0 (t - r)))
      (Set.Icc 0 Γ.length) := by
    intro t ht
    dsimp only
    rw [terminalProd_def, Γ.turningMeasure_intrinsicBall_toReal_eq ht hr0 hr4]
  refine ContinuousOn.congr ?_ hcongr
  split_ifs with hc
  · have hcont : Continuous Γ.angle := by
      have hdom : Γ.paramDomain = Set.univ := by simp [paramDomain_def, hc]
      rw [← continuousOn_univ, ← hdom]
      exact Γ.continuousOn_angle
    exact (continuous_const.mul
      ((hcont.comp (continuous_id.add continuous_const)).sub
        (hcont.comp (continuous_id.sub continuous_const)))).continuousOn
  · have hcont : ContinuousOn Γ.angle (Set.Icc 0 Γ.length) :=
      Γ.continuousOn_angle.mono Γ.Icc_subset_paramDomain
    have h1 : ContinuousOn (fun t ↦ Γ.angle (min Γ.length (t + r))) (Set.Icc 0 Γ.length) := by
      refine hcont.comp
        ((continuous_const.min (continuous_id.add continuous_const)).continuousOn) ?_
      intro t ht
      exact ⟨le_min Γ.length_pos.le (by linarith [ht.1]), min_le_left _ _⟩
    have h2 : ContinuousOn (fun t ↦ Γ.angle (max 0 (t - r))) (Set.Icc 0 Γ.length) := by
      refine hcont.comp
        ((continuous_const.max (continuous_id.sub continuous_const)).continuousOn) ?_
      intro t ht
      exact ⟨le_max_left _ _, max_le Γ.length_pos.le (by linarith [ht.2])⟩
    exact continuousOn_const.mul (h1.sub h2)

/-- Uniform positive lower bound on `ξ ↦ Γ.terminalProd ξ r` for any fixed `0 < r ≤ 4 r_*`. -/
lemma exists_pos_le_terminalProd {r : ℝ} (hr0 : 0 < r) (hr4 : r ≤ 4 * Γ.structuralRadius) :
    ∃ m > 0, ∀ ξ ∈ Γ.carrier, m ≤ Γ.terminalProd ξ r := by
  have hne : (Set.Icc (0 : ℝ) Γ.length).Nonempty := ⟨0, le_rfl, Γ.length_pos.le⟩
  obtain ⟨t₀, ht₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne (Γ.continuousOn_terminalProd_pos hr0.le hr4)
  have hmpos : 0 < Γ.terminalProd (Γ.pos t₀) r := by
    rw [terminalProd_def]
    have hmem0 : Γ.pos t₀ ∈ Γ.carrier := by rw [carrier_def]; exact ⟨t₀, ht₀, rfl⟩
    exact mul_pos hr0 (ENNReal.toReal_pos
      (Γ.turningMeasure_intrinsicBall_pos_of_pos hmem0 hr0).ne'
      (Γ.turningMeasure_ne_top _))
  refine ⟨Γ.terminalProd (Γ.pos t₀) r, hmpos, ?_⟩
  intro ξ hξ
  rw [carrier_def] at hξ
  rcases hξ with ⟨t, ht, rfl⟩
  exact hmin ht

/-- Strict positivity of `Γ.minTerminalProd`. -/
lemma minTerminalProd_pos : 0 < Γ.minTerminalProd := by
  obtain ⟨m, hmpos, hm⟩ := Γ.exists_pos_le_terminalProd Γ.structuralRadius_pos
    (by linarith [Γ.structuralRadius_pos])
  rw [minTerminalProd_def]
  have h0mem : Γ.pos 0 ∈ Γ.carrier := by
    rw [carrier_def]; exact ⟨0, ⟨le_rfl, Γ.length_pos.le⟩, rfl⟩
  have hne : ((fun ξ ↦ Γ.terminalProd ξ Γ.structuralRadius) '' Γ.carrier).Nonempty :=
    ⟨Γ.terminalProd (Γ.pos 0) Γ.structuralRadius, ⟨Γ.pos 0, h0mem, rfl⟩⟩
  refine lt_of_lt_of_le hmpos (le_csInf hne ?_)
  rintro _ ⟨ξ, hξ, rfl⟩
  exact hm ξ hξ

/-- Lower bound `Γ.minTerminalProd ≤ Γ.terminalProd ξ Γ.structuralRadius` on `Γ.carrier`. -/
lemma minTerminalProd_le {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    Γ.minTerminalProd ≤ Γ.terminalProd ξ Γ.structuralRadius := by
  rw [minTerminalProd_def]
  have hbdd : BddBelow ((fun η ↦ Γ.terminalProd η Γ.structuralRadius) '' Γ.carrier) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨η, _, rfl⟩
    dsimp only
    rw [terminalProd_def]
    exact mul_nonneg Γ.structuralRadius_pos.le ENNReal.toReal_nonneg
  exact csInf_le hbdd ⟨ξ, hξ, rfl⟩

/-- For `R ≥ Γ.terminalThreshold`, `Γ.terminalProd ξ (Γ.terminalScale R ξ) = R⁻¹`, and
`0 < Γ.terminalScale R ξ ≤ Γ.structuralRadius`. -/
lemma terminalScale_spec_of_ge {R : ℝ} (hR : Γ.terminalThreshold ≤ R)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    0 < Γ.terminalScale R ξ ∧ Γ.terminalScale R ξ ≤ Γ.structuralRadius ∧
      Γ.terminalProd ξ (Γ.terminalScale R ξ) = R⁻¹ := by
  have hRpos : 0 < R := lt_of_lt_of_le (by linarith [Γ.one_le_terminalThreshold]) hR
  have hmax : max R Γ.terminalThreshold = R := max_eq_left hR
  have hinv_le : R⁻¹ ≤ Γ.terminalProd ξ Γ.structuralRadius := by
    have h1 : Γ.minTerminalProd⁻¹ ≤ R := by
      calc Γ.minTerminalProd⁻¹ ≤ Γ.terminalThreshold := by
            rw [terminalThreshold_def]; exact le_max_right _ _
        _ ≤ R := hR
    have h2 : R⁻¹ ≤ Γ.minTerminalProd := by
      have h3 := (inv_le_comm₀ hRpos Γ.minTerminalProd_pos).mpr h1
      simpa using h3
    exact h2.trans (Γ.minTerminalProd_le hξ)
  have hcont : ContinuousOn (fun r ↦ Γ.terminalProd ξ r) (Set.Icc 0 Γ.structuralRadius) :=
    (Γ.continuousOn_terminalProd hξ).mono (Set.Icc_subset_Icc_right
      (by linarith [Γ.structuralRadius_pos]))
  have hmem_img : R⁻¹ ∈ (fun r ↦ Γ.terminalProd ξ r) '' Set.Icc 0 Γ.structuralRadius := by
    apply intermediate_value_Icc Γ.structuralRadius_pos.le hcont
    exact ⟨by rw [Γ.terminalProd_zero]; exact inv_nonneg.mpr hRpos.le, hinv_le⟩
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := hmem_img
  dsimp only at hr₀_eq
  have hstrict : StrictMonoOn (fun r ↦ Γ.terminalProd ξ r) (Set.Icc 0 Γ.structuralRadius) :=
    (Γ.strictMonoOn_terminalProd hξ).mono (Set.Icc_subset_Icc_right
      (by linarith [Γ.structuralRadius_pos]))
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_mem.1 with h0 | hpos
    · rw [← h0, Γ.terminalProd_zero] at hr₀_eq
      exact absurd hr₀_eq.symm (inv_pos.mpr hRpos).ne'
    · exact hpos
  have hscale_eq : Γ.terminalScale R ξ = r₀ := by
    rw [terminalScale_def, hmax]
    apply le_antisymm
    · refine csSup_le ⟨r₀, hr₀_mem, hr₀_eq.le⟩ ?_
      rintro r ⟨hr_mem, hr_le⟩
      by_contra hgt
      push Not at hgt
      have hlt := hstrict hr₀_mem hr_mem hgt
      dsimp only at hlt
      linarith
    · refine le_csSup ⟨Γ.structuralRadius, fun _ hr ↦ hr.1.2⟩ ⟨hr₀_mem, hr₀_eq.le⟩
  rw [hscale_eq]
  exact ⟨hr₀_pos, hr₀_mem.2, hr₀_eq⟩

/-- For `1 ≤ R ≤ Γ.terminalThreshold`, `terminalScale R` freezes at `terminalThreshold`. -/
lemma terminalScale_eq_of_le_threshold {R : ℝ} (hR : R ≤ Γ.terminalThreshold)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.terminalScale R ξ = Γ.terminalScale Γ.terminalThreshold ξ := by
  rw [terminalScale_def, terminalScale_def, max_eq_right hR, max_self]

/-- Strict positivity of `Γ.terminalScale R ξ` for all `R` and `ξ ∈ Γ.carrier`. -/
lemma terminalScale_pos (R : ℝ) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    0 < Γ.terminalScale R ξ := by
  rcases le_total Γ.terminalThreshold R with hge | hle
  · exact (Γ.terminalScale_spec_of_ge hge hξ).1
  · rw [Γ.terminalScale_eq_of_le_threshold hle]
    exact (Γ.terminalScale_spec_of_ge le_rfl hξ).1

/-- Upper bound `Γ.terminalScale R ξ ≤ Γ.structuralRadius` for all `R` and `ξ ∈ Γ.carrier`. -/
lemma terminalScale_le_structuralRadius (R : ℝ) {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ Γ.carrier) :
    Γ.terminalScale R ξ ≤ Γ.structuralRadius := by
  rcases le_total Γ.terminalThreshold R with hge | hle
  · exact (Γ.terminalScale_spec_of_ge hge hξ).2.1
  · rw [Γ.terminalScale_eq_of_le_threshold hle]
    exact (Γ.terminalScale_spec_of_ge le_rfl hξ).2.1

/-- Exact terminal equation `Γ.terminalProd ξ (Γ.terminalScale R ξ) = R⁻¹` for `R ≥ R_*`. -/
lemma terminalProd_terminalScale_eq {R : ℝ} (hR : Γ.terminalThreshold ≤ R)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    Γ.terminalProd ξ (Γ.terminalScale R ξ) = R⁻¹ :=
  (Γ.terminalScale_spec_of_ge hR hξ).2.2

/-- Uniqueness characterization of `Γ.terminalScale R ξ` for `R ≥ R_*`. -/
lemma terminalScale_eq_iff {R : ℝ} (hR : Γ.terminalThreshold ≤ R)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier)
    {r : ℝ} (hr : r ∈ Set.Icc 0 Γ.structuralRadius) :
    Γ.terminalScale R ξ = r ↔ Γ.terminalProd ξ r = R⁻¹ := by
  constructor
  · rintro rfl; exact Γ.terminalProd_terminalScale_eq hR hξ
  · intro heq
    have hstrict : StrictMonoOn (fun s ↦ Γ.terminalProd ξ s) (Set.Icc 0 Γ.structuralRadius) :=
      (Γ.strictMonoOn_terminalProd hξ).mono (Set.Icc_subset_Icc_right
        (by linarith [Γ.structuralRadius_pos]))
    have hmem : Γ.terminalScale R ξ ∈ Set.Icc 0 Γ.structuralRadius :=
      ⟨(Γ.terminalScale_pos R hξ).le, Γ.terminalScale_le_structuralRadius R hξ⟩
    exact hstrict.injOn hmem hr (by rw [Γ.terminalProd_terminalScale_eq hR hξ, heq])

/-- Uniform two-sided terminal product comparability (Equation `eq:terminal-general`): for all
`R ≥ 1` and `ξ ∈ Γ.carrier`,
`(Γ.terminalThreshold)⁻¹ * R⁻¹ ≤ Γ.terminalProd ξ (Γ.terminalScale R ξ) ≤ R⁻¹`. -/
lemma terminalProd_terminalScale_asymp {R : ℝ} (hR : 1 ≤ R)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    Γ.terminalThreshold⁻¹ * R⁻¹ ≤ Γ.terminalProd ξ (Γ.terminalScale R ξ) ∧
      Γ.terminalProd ξ (Γ.terminalScale R ξ) ≤ R⁻¹ := by
  have hRpos : 0 < R := by linarith
  have hTge1 : 1 ≤ Γ.terminalThreshold := Γ.one_le_terminalThreshold
  have hTpos : 0 < Γ.terminalThreshold := by linarith
  rcases le_total Γ.terminalThreshold R with hge | hle
  · rw [Γ.terminalProd_terminalScale_eq hge hξ]
    refine ⟨?_, le_rfl⟩
    have h1 : Γ.terminalThreshold⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hTge1
    nlinarith [inv_pos.mpr hRpos]
  · rw [Γ.terminalScale_eq_of_le_threshold hle, Γ.terminalProd_terminalScale_eq le_rfl hξ]
    refine ⟨?_, ?_⟩
    · have h1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
      nlinarith [inv_pos.mpr hTpos]
    · exact inv_anti₀ hRpos hle

/-- Strict positivity of `Γ.terminalCutoff R ξ` for `R > 0` and `ξ ∈ Γ.carrier`. -/
lemma terminalCutoff_pos {R : ℝ} (hR : 0 < R) {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ Γ.carrier) :
    0 < Γ.terminalCutoff R ξ := by
  rw [terminalCutoff_def]
  exact div_pos (inv_pos.mpr hR) (Γ.terminalScale_pos R hξ)

/-- For `R ≥ Γ.terminalThreshold`, `terminalCutoff R ξ` equals the turning measure of the
terminal ball. -/
lemma terminalCutoff_eq_turning_of_ge_threshold {R : ℝ} (hR : Γ.terminalThreshold ≤ R)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    Γ.terminalCutoff R ξ =
      (Γ.turningMeasure (Γ.intrinsicBall ξ (Γ.terminalScale R ξ))).toReal := by
  have hrpos : 0 < Γ.terminalScale R ξ := Γ.terminalScale_pos R hξ
  have heq := Γ.terminalProd_terminalScale_eq hR hξ
  rw [terminalProd_def] at heq
  rw [terminalCutoff_def, ← heq, mul_div_cancel_left₀ _ hrpos.ne']

/-- `R ↦ Γ.terminalScale R ξ` is antitone (nonincreasing) on `ℝ`. -/
lemma terminalScale_antitone {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier)
    {R₁ R₂ : ℝ} (h12 : R₁ ≤ R₂) :
    Γ.terminalScale R₂ ξ ≤ Γ.terminalScale R₁ ξ := by
  have hpos1 : 0 < max R₁ Γ.terminalThreshold := by
    linarith [Γ.one_le_terminalThreshold, le_max_right R₁ Γ.terminalThreshold]
  have hmax_le : max R₁ Γ.terminalThreshold ≤ max R₂ Γ.terminalThreshold :=
    max_le_max_right _ h12
  have hinv : (max R₂ Γ.terminalThreshold)⁻¹ ≤ (max R₁ Γ.terminalThreshold)⁻¹ :=
    inv_anti₀ hpos1 hmax_le
  have hstrict : StrictMonoOn (fun s ↦ Γ.terminalProd ξ s) (Set.Icc 0 Γ.structuralRadius) :=
    (Γ.strictMonoOn_terminalProd hξ).mono (Set.Icc_subset_Icc_right
      (by linarith [Γ.structuralRadius_pos]))
  have hm1 : Γ.terminalScale R₁ ξ ∈ Set.Icc 0 Γ.structuralRadius :=
    ⟨(Γ.terminalScale_pos R₁ hξ).le, Γ.terminalScale_le_structuralRadius R₁ hξ⟩
  have hm2 : Γ.terminalScale R₂ ξ ∈ Set.Icc 0 Γ.structuralRadius :=
    ⟨(Γ.terminalScale_pos R₂ hξ).le, Γ.terminalScale_le_structuralRadius R₂ hξ⟩
  have hp : ∀ R, Γ.terminalProd ξ (Γ.terminalScale R ξ) = (max R Γ.terminalThreshold)⁻¹ := by
    intro R
    rcases le_total Γ.terminalThreshold R with hge | hle
    · rw [max_eq_left hge, Γ.terminalProd_terminalScale_eq hge hξ]
    · rw [max_eq_right hle, Γ.terminalScale_eq_of_le_threshold hle,
        Γ.terminalProd_terminalScale_eq le_rfl hξ]
  by_contra hgt
  push Not at hgt
  have hlt := hstrict hm1 hm2 hgt
  dsimp only at hlt
  rw [hp R₁, hp R₂] at hlt
  linarith

/-- `R ↦ Γ.terminalCutoff R ξ` is antitone (nonincreasing) on `[1, ∞)`. -/
lemma terminalCutoff_antitone {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier)
    {R₁ R₂ : ℝ} (h1 : 1 ≤ R₁) (h12 : R₁ ≤ R₂) :
    Γ.terminalCutoff R₂ ξ ≤ Γ.terminalCutoff R₁ ξ := by
  rcases le_total Γ.terminalThreshold R₁ with hge1 | hle1
  · have hge2 : Γ.terminalThreshold ≤ R₂ := hge1.trans h12
    rw [Γ.terminalCutoff_eq_turning_of_ge_threshold hge1 hξ,
      Γ.terminalCutoff_eq_turning_of_ge_threshold hge2 hξ]
    exact ENNReal.toReal_mono (Γ.turningMeasure_ne_top _)
      (measure_mono (Γ.intrinsicBall_mono (Γ.terminalScale_antitone hξ h12)))
  · rcases le_total Γ.terminalThreshold R₂ with hge2 | hle2
    · have hstep1 : Γ.terminalCutoff R₂ ξ ≤ Γ.terminalCutoff Γ.terminalThreshold ξ := by
        rw [Γ.terminalCutoff_eq_turning_of_ge_threshold hge2 hξ,
          Γ.terminalCutoff_eq_turning_of_ge_threshold le_rfl hξ]
        exact ENNReal.toReal_mono (Γ.turningMeasure_ne_top _)
          (measure_mono (Γ.intrinsicBall_mono (Γ.terminalScale_antitone hξ hge2)))
      have hstep2 : Γ.terminalCutoff Γ.terminalThreshold ξ ≤ Γ.terminalCutoff R₁ ξ := by
        rw [terminalCutoff_def, terminalCutoff_def, Γ.terminalScale_eq_of_le_threshold hle1]
        exact div_le_div_of_nonneg_right (inv_anti₀ (by linarith) hle1)
          (Γ.terminalScale_pos _ hξ).le
      exact hstep1.trans hstep2
    · rw [terminalCutoff_def, terminalCutoff_def, Γ.terminalScale_eq_of_le_threshold hle1,
        Γ.terminalScale_eq_of_le_threshold hle2]
      exact div_le_div_of_nonneg_right (inv_anti₀ (by linarith) h12)
        (Γ.terminalScale_pos _ hξ).le

/-- Uniform lower bound `Γ.terminalScale R ξ ≥ (max R Γ.terminalThreshold * μ_κ(Γ))⁻¹`. -/
lemma terminalScale_ge_inv_mul (R : ℝ) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    (max R Γ.terminalThreshold * (Γ.turningMeasure Set.univ).toReal)⁻¹ ≤
      Γ.terminalScale R ξ := by
  have hMpos : 0 < (Γ.turningMeasure Set.univ).toReal := by
    have hlt := Γ.turningMeasure_intrinsicBall_pos_of_pos hξ Γ.structuralRadius_pos
    have hle : Γ.turningMeasure (Γ.intrinsicBall ξ Γ.structuralRadius) ≤
        Γ.turningMeasure Set.univ := measure_mono (Set.subset_univ _)
    exact ENNReal.toReal_pos (lt_of_lt_of_le hlt hle).ne' (Γ.turningMeasure_ne_top _)
  have hmaxpos : 0 < max R Γ.terminalThreshold :=
    lt_of_lt_of_le (by linarith [Γ.one_le_terminalThreshold]) (le_max_right R _)
  have hprod : Γ.terminalProd ξ (Γ.terminalScale R ξ) = (max R Γ.terminalThreshold)⁻¹ := by
    rcases le_total Γ.terminalThreshold R with hge | hle
    · rw [max_eq_left hge, Γ.terminalProd_terminalScale_eq hge hξ]
    · rw [max_eq_right hle, Γ.terminalScale_eq_of_le_threshold hle,
        Γ.terminalProd_terminalScale_eq le_rfl hξ]
  have hmu_le : (Γ.turningMeasure (Γ.intrinsicBall ξ (Γ.terminalScale R ξ))).toReal ≤
      (Γ.turningMeasure Set.univ).toReal :=
    ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) (measure_mono (Set.subset_univ _))
  rw [terminalProd_def] at hprod
  have h1 : (max R Γ.terminalThreshold)⁻¹ ≤
      Γ.terminalScale R ξ * (Γ.turningMeasure Set.univ).toReal := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hmu_le (Γ.terminalScale_pos R hξ).le
  rw [mul_comm, mul_inv, inv_mul_eq_div]
  exact (div_le_iff₀ hMpos).mpr h1

/-- Lower bound `R⁻¹ / Γ.structuralRadius ≤ Γ.terminalCutoff R ξ` for `R > 0`. -/
lemma terminalCutoff_ge {R : ℝ} (hR : 0 < R) {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ Γ.carrier) :
    R⁻¹ / Γ.structuralRadius ≤ Γ.terminalCutoff R ξ := by
  rw [terminalCutoff_def]
  exact div_le_div_of_nonneg_left (inv_nonneg.mpr hR.le) (Γ.terminalScale_pos R hξ)
    (Γ.terminalScale_le_structuralRadius R hξ)


end ConvexPlanarCurve

end Papers.arxiv_2609_20643
