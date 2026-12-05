module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuity of the Threshold-Crossing Hitting-Time Map

Formalization of the threshold-crossing path space and continuity of the induced hitting-time map
on `C([0, T]; ℝ^K)` equipped with the uniform Euclidean norm `‖A‖_T = sup_{t ∈ [0, T]} ‖A_t‖_2`
and codomain `[0, T]^K ⊆ ℝ^K` equipped with the supremum norm `‖x‖_∞ = max_k |x_k|`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Canonical normed-space characterizations**:
  `norm_continuousMap_euclidean_eq_sSup`, `abs_coord_sub_le_norm`, `norm_pi_eq_sup'_abs`.
- **Coordinate extension and threshold-crossing spaces**:
  `coordExtend`, `continuous_coordExtend`, `thresholdCrossingSet`,
  `relaxedThresholdCrossingSet`, `thresholdCrossingSet_subset_relaxed`.
- **Hitting-time map and regime trichotomy**:
  `hittingTimeCoord`, `hittingTimeMap`, `hittingTimeCoord_mem_Icc`, `hittingTimeMap_mem_box`,
  `hittingTimeCoord_eq_of_unique`, `hittingTimeCoord_eq_zero_of_forall_ne`,
  `hittingTimeCoord_eq_right_of_mem_relaxed_of_eq_zero`,
  `coord_pos_of_lt_right_of_mem_relaxed_of_eq_zero`,
  `coord_lt_of_mem_relaxed_of_init_lt`, `hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_lt`,
  `existsUnique_crossing_of_mem_relaxed_of_init_gt`,
  `hittingTimeCoord_mem_Ioo_of_mem_relaxed_of_init_gt`,
  `coord_hittingTimeCoord_of_mem_relaxed_of_init_gt`,
  `coord_lt_of_pos_of_mem_relaxed_of_init_eq`,
  `hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_eq`,
  `coord_gt_of_lt_hittingTimeCoord`, `coord_lt_of_hittingTimeCoord_lt`,
  `relaxedThresholdCrossingSet_trichotomy`.
- **Continuity of the hitting-time map**:
  `continuousOn_hittingTimeCoord_relaxed`, `continuousOn_hittingTimeMap_relaxed`,
  `continuousOn_hittingTimeMap`, `continuous_hittingTimeMap_restrict`,
  `continuousOn_hittingTimeMap_subtype`.
- **Non-vacuity witnesses and hypothesis sharpness**:
  `linearTerminalZeroPath`, `linearTerminalZeroPath_mem_thresholdCrossingSet`,
  `benchmarkThreeRegimePath`, `benchmarkThreeRegimePath_mem_thresholdCrossingSet`,
  `hittingTimeMap_benchmarkThreeRegimePath`, `unguardedThresholdCrossingSet`,
  `tangentParabolaPath`, `tangentParabolaPath_mem_unguardedThresholdCrossingSet`,
  `not_continuousWithinAt_hittingTimeMap_unguarded`,
  `not_continuousOn_hittingTimeMap_unguarded`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Section 2.3 (`\label{lemma:jump_time_continuity}`, lines 450–474) and Appendix
  (`\label{sec:appendix_jump_time_continuity}`, lines 1082–1096):
  `thresholdCrossingSet`, `hittingTimeCoord`, `hittingTimeMap`, `continuousOn_hittingTimeMap`,
  and sharpness of the negative-derivative hypothesis at crossing points
  (`not_continuousOn_hittingTimeMap_unguarded`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_22946

/-! ### Canonical Normed Carriers -/

section NormedCarriers

/-- On `C([0, T], EuclideanSpace ℝ (Fin K))` with `0 ≤ T`, the uniform norm equals the supremum of
the pointwise Euclidean norms `‖A t‖` over `t ∈ [0, T]`. -/
theorem norm_continuousMap_euclidean_eq_sSup {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) :
    ‖A‖ = sSup ((fun t ↦ ‖A t‖) '' Set.univ) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := Set.left_mem_Icc.mpr hT
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, h0⟩⟩
  have hne : ((fun t ↦ ‖A t‖) '' (Set.univ : Set (Set.Icc (0 : ℝ) T))).Nonempty :=
    ⟨‖A ⟨0, h0⟩‖, ⟨0, h0⟩, Set.mem_univ _, rfl⟩
  have hbdd : BddAbove ((fun t ↦ ‖A t‖) '' (Set.univ : Set (Set.Icc (0 : ℝ) T))) := by
    refine ⟨‖A‖, ?_⟩
    rintro _ ⟨t, -, rfl⟩
    exact A.norm_coe_le_norm t
  apply le_antisymm
  · exact (ContinuousMap.norm_le_of_nonempty A).mpr fun t ↦
      le_csSup hbdd (Set.mem_image_of_mem _ (Set.mem_univ t))
  · exact csSup_le hne (by rintro _ ⟨t, -, rfl⟩; exact A.norm_coe_le_norm t)

/-- Every coordinate difference `|(A t)_k - (B t)_k|` on `[0, T]` is bounded above by the uniform
Euclidean norm `‖A - B‖` on `C([0, T], EuclideanSpace ℝ (Fin K))`. -/
theorem abs_coord_sub_le_norm {K : ℕ} {T : ℝ}
    (A B : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K)))
    (t : Set.Icc (0 : ℝ) T) (k : Fin K) :
    |(A t).ofLp k - (B t).ofLp k| ≤ ‖A - B‖ := by
  have hcoord : ‖((A - B) t).ofLp k‖ ≤ ‖(A - B) t‖ := PiLp.norm_apply_le ((A - B) t) k
  have hsup : ‖(A - B) t‖ ≤ ‖A - B‖ := (A - B).norm_coe_le_norm t
  have hle : |((A - B) t).ofLp k| ≤ ‖A - B‖ := by
    simpa only [Real.norm_eq_abs] using hcoord.trans hsup
  have heq : ((A - B) t).ofLp k = (A t).ofLp k - (B t).ofLp k := rfl
  rwa [heq] at hle

/-- For `K ≠ 0`, the canonical norm on `Fin K → ℝ` equals the maximum absolute coordinate
`max_k |x k|`. -/
theorem norm_pi_eq_sup'_abs {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    ‖x‖ = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |x k|) := by
  apply le_antisymm
  · have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |x k|) :=
      le_trans (abs_nonneg (x 0)) (Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ 0))
    refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun k ↦ ?_
    simpa only [Real.norm_eq_abs] using Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ k)
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x k

end NormedCarriers

/-! ### Coordinate Extension and Threshold-Crossing Spaces -/

section ThresholdCrossingSpaces

/-- Extension of the `k`-th Euclidean coordinate of `A ∈ C([0, T], EuclideanSpace ℝ (Fin K))` to a
continuous function `ℝ → ℝ` via clamping projection onto `[0, T]`. -/
noncomputable def coordExtend {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K) : ℝ → ℝ :=
  fun t ↦ (Set.IccExtend hT A t).ofLp k

theorem coordExtend_def {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K) :
    coordExtend hT A k = fun t ↦ (Set.IccExtend hT A t).ofLp k := by
  rfl

theorem coordExtend_apply {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K) (t : ℝ) :
    coordExtend hT A k t = (Set.IccExtend hT A t).ofLp k := by
  rfl

@[simp, grind =]
theorem coordExtend_of_mem {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    coordExtend hT A k t = (A ⟨t, ht⟩).ofLp k := by
  simp only [coordExtend, Set.IccExtend_of_mem hT A ht]

/-- Evaluating `coordExtend hT A k` at `t : Set.Icc 0 T` recovers `(A t).ofLp k`. -/
theorem coordExtend_coe {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K)
    (t : Set.Icc (0 : ℝ) T) :
    coordExtend hT A k t = (A t).ofLp k := by
  simp only [coordExtend_of_mem hT A k t.2, Subtype.eta]

/-- The clamped coordinate extension `coordExtend hT A k : ℝ → ℝ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_coordExtend {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K) :
    Continuous (coordExtend hT A k) := by
  exact (PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).comp A.continuous.Icc_extend'

/-- The threshold-crossing path space `𝒮 ⊆ C([0, T], EuclideanSpace ℝ (Fin K))` consisting of
absolutely continuous paths vanishing at terminal time `T`, crossing each threshold `c k` at most
once on `[0, T]`, and having strictly negative derivative within `[0, T]` whenever `A_t^k = c k`. -/
def thresholdCrossingSet {K : ℕ} (T : ℝ) (c : Fin K → ℝ) :
    Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K)) :=
  {A | ∃ hT : 0 ≤ T,
    (∀ k, AbsolutelyContinuousOnInterval (coordExtend hT A k) 0 T) ∧
    (∀ k, (A ⟨T, Set.right_mem_Icc.mpr hT⟩).ofLp k = 0) ∧
    (∀ k, ({t : Set.Icc (0 : ℝ) T | (A t).ofLp k = c k}).encard ≤ 1) ∧
    (∀ k (t : Set.Icc (0 : ℝ) T),
      (A t).ofLp k = c k →
        ∃ d < 0, HasDerivWithinAt (coordExtend hT A k) d (Set.Icc 0 T) t.1)}

theorem thresholdCrossingSet_def {K : ℕ} (T : ℝ) (c : Fin K → ℝ) :
    thresholdCrossingSet T c =
      {A | ∃ hT : 0 ≤ T,
        (∀ k, AbsolutelyContinuousOnInterval (coordExtend hT A k) 0 T) ∧
        (∀ k, (A ⟨T, Set.right_mem_Icc.mpr hT⟩).ofLp k = 0) ∧
        (∀ k, ({t : Set.Icc (0 : ℝ) T | (A t).ofLp k = c k}).encard ≤ 1) ∧
        (∀ k (t : Set.Icc (0 : ℝ) T),
          (A t).ofLp k = c k →
            ∃ d < 0, HasDerivWithinAt (coordExtend hT A k) d (Set.Icc 0 T) t.1)} := by
  rfl

@[simp, grind =]
theorem mem_thresholdCrossingSet_iff {K : ℕ} {T : ℝ} {c : Fin K → ℝ}
    {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))} :
    A ∈ thresholdCrossingSet T c ↔
      ∃ hT : 0 ≤ T,
        (∀ k, AbsolutelyContinuousOnInterval (coordExtend hT A k) 0 T) ∧
        (∀ k, (A ⟨T, Set.right_mem_Icc.mpr hT⟩).ofLp k = 0) ∧
        (∀ k, ({t : Set.Icc (0 : ℝ) T | (A t).ofLp k = c k}).encard ≤ 1) ∧
        (∀ k (t : Set.Icc (0 : ℝ) T),
          (A t).ofLp k = c k →
            ∃ d < 0, HasDerivWithinAt (coordExtend hT A k) d (Set.Icc 0 T) t.1) := by
  rfl

/-- Relaxed threshold-crossing path space requiring the negative-derivative condition only at
strictly positive crossing times `0 < t.1`. -/
def relaxedThresholdCrossingSet {K : ℕ} (T : ℝ) (c : Fin K → ℝ) :
    Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K)) :=
  {A | ∃ hT : 0 ≤ T,
    (∀ k, AbsolutelyContinuousOnInterval (coordExtend hT A k) 0 T) ∧
    (∀ k, (A ⟨T, Set.right_mem_Icc.mpr hT⟩).ofLp k = 0) ∧
    (∀ k, ({t : Set.Icc (0 : ℝ) T | (A t).ofLp k = c k}).encard ≤ 1) ∧
    (∀ k (t : Set.Icc (0 : ℝ) T),
      0 < t.1 → (A t).ofLp k = c k →
        ∃ d < 0, HasDerivWithinAt (coordExtend hT A k) d (Set.Icc 0 T) t.1)}

theorem relaxedThresholdCrossingSet_def {K : ℕ} (T : ℝ) (c : Fin K → ℝ) :
    relaxedThresholdCrossingSet T c =
      {A | ∃ hT : 0 ≤ T,
        (∀ k, AbsolutelyContinuousOnInterval (coordExtend hT A k) 0 T) ∧
        (∀ k, (A ⟨T, Set.right_mem_Icc.mpr hT⟩).ofLp k = 0) ∧
        (∀ k, ({t : Set.Icc (0 : ℝ) T | (A t).ofLp k = c k}).encard ≤ 1) ∧
        (∀ k (t : Set.Icc (0 : ℝ) T),
          0 < t.1 → (A t).ofLp k = c k →
            ∃ d < 0, HasDerivWithinAt (coordExtend hT A k) d (Set.Icc 0 T) t.1)} := by
  rfl

@[simp, grind =]
theorem mem_relaxedThresholdCrossingSet_iff {K : ℕ} {T : ℝ} {c : Fin K → ℝ}
    {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))} :
    A ∈ relaxedThresholdCrossingSet T c ↔
      ∃ hT : 0 ≤ T,
        (∀ k, AbsolutelyContinuousOnInterval (coordExtend hT A k) 0 T) ∧
        (∀ k, (A ⟨T, Set.right_mem_Icc.mpr hT⟩).ofLp k = 0) ∧
        (∀ k, ({t : Set.Icc (0 : ℝ) T | (A t).ofLp k = c k}).encard ≤ 1) ∧
        (∀ k (t : Set.Icc (0 : ℝ) T),
          0 < t.1 → (A t).ofLp k = c k →
            ∃ d < 0, HasDerivWithinAt (coordExtend hT A k) d (Set.Icc 0 T) t.1) := by
  rfl

/-- Every element of `thresholdCrossingSet T c` belongs to `relaxedThresholdCrossingSet T c`. -/
theorem thresholdCrossingSet_subset_relaxed {K : ℕ} (T : ℝ) (c : Fin K → ℝ) :
    thresholdCrossingSet T c ⊆ relaxedThresholdCrossingSet T c := by
  rintro A ⟨hT, hac, hterm, henc, hderiv⟩
  exact ⟨hT, hac, hterm, henc, fun k t _ hroot ↦ hderiv k t hroot⟩

end ThresholdCrossingSpaces

/-! ### Hitting-Time Map and Crossing Trichotomy -/

section HittingTimeMap

/-- The `k`-th hitting time `t̃_k(A)` of threshold `c k`: equal to the unique `t ∈ [0, T]` solving
`(A t)_k = c k` when such a unique crossing exists, and `0` otherwise. -/
noncomputable def hittingTimeCoord {K : ℕ} (T : ℝ) (c : Fin K → ℝ)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K) : ℝ := by
  classical
  exact if h : ∃! t : Set.Icc (0 : ℝ) T, (A t).ofLp k = c k then (h.choose : ℝ) else 0

theorem hittingTimeCoord_def {K : ℕ} (T : ℝ) (c : Fin K → ℝ)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K) :
    hittingTimeCoord T c A k =
      by
        classical
        exact if h : ∃! t : Set.Icc (0 : ℝ) T, (A t).ofLp k = c k then (h.choose : ℝ) else 0 := by
  rfl

/-- The vector hitting-time map `t̃ : C([0, T], EuclideanSpace ℝ (Fin K)) → (Fin K → ℝ)`. -/
noncomputable def hittingTimeMap {K : ℕ} (T : ℝ) (c : Fin K → ℝ)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) : Fin K → ℝ :=
  fun k ↦ hittingTimeCoord T c A k

theorem hittingTimeMap_def {K : ℕ} (T : ℝ) (c : Fin K → ℝ)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) :
    hittingTimeMap T c A = fun k ↦ hittingTimeCoord T c A k := by
  rfl

@[simp, grind =]
theorem hittingTimeMap_apply {K : ℕ} (T : ℝ) (c : Fin K → ℝ)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K) :
    hittingTimeMap T c A k = hittingTimeCoord T c A k := by
  rfl

/-- For `0 ≤ T`, every coordinate `hittingTimeCoord T c A k` lies in `[0, T]`. -/
theorem hittingTimeCoord_mem_Icc {K : ℕ} {T : ℝ} (hT : 0 ≤ T) (c : Fin K → ℝ)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K) :
    hittingTimeCoord T c A k ∈ Set.Icc (0 : ℝ) T := by
  classical
  rw [hittingTimeCoord_def]
  split_ifs with h
  · exact h.choose.2
  · exact Set.left_mem_Icc.mpr hT

/-- For `0 ≤ T`, the hitting-time vector `hittingTimeMap T c A` lies in `[0, T]^K`. -/
theorem hittingTimeMap_mem_box {K : ℕ} {T : ℝ} (hT : 0 ≤ T) (c : Fin K → ℝ)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) :
    ∀ k, hittingTimeMap T c A k ∈ Set.Icc (0 : ℝ) T := by
  exact fun k ↦ hittingTimeCoord_mem_Icc hT c A k

/-- When `t ∈ [0, T]` is the unique solution of `(A t)_k = c k`, `hittingTimeCoord` evaluates to
`t.1`. -/
theorem hittingTimeCoord_eq_of_unique {K : ℕ} {T : ℝ} {c : Fin K → ℝ}
    {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))} {k : Fin K}
    {t : Set.Icc (0 : ℝ) T} (ht : (A t).ofLp k = c k)
    (huniq : ∀ s : Set.Icc (0 : ℝ) T, (A s).ofLp k = c k → s = t) :
    hittingTimeCoord T c A k = t.1 := by
  classical
  rw [hittingTimeCoord_def]
  split_ifs with hex
  · exact congrArg Subtype.val (huniq hex.choose hex.choose_spec.1)
  · exact False.elim (hex ⟨t, ht, huniq⟩)

/-- When `(A t)_k ≠ c k` for all `t ∈ [0, T]`, `hittingTimeCoord` evaluates to `0`. -/
theorem hittingTimeCoord_eq_zero_of_forall_ne {K : ℕ} {T : ℝ} {c : Fin K → ℝ}
    {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))} {k : Fin K}
    (hne : ∀ t : Set.Icc (0 : ℝ) T, (A t).ofLp k ≠ c k) :
    hittingTimeCoord T c A k = 0 := by
  classical
  rw [hittingTimeCoord_def]
  split_ifs with hex
  · exact False.elim (hne hex.choose hex.choose_spec.1)
  · rfl

/-- Intermediate value helper producing a root `u ∈ [a, b]` of `(A u)_k = y` when `y` lies between
`(A a)_k` and `(A b)_k` (either order). -/
private lemma exists_coord_eq_mem_Icc_of_le {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))) (k : Fin K)
    {a b : Set.Icc (0 : ℝ) T} (hab : a.1 ≤ b.1) {y : ℝ}
    (hy : y ∈ Set.Icc ((A a).ofLp k) ((A b).ofLp k) ∨
      y ∈ Set.Icc ((A b).ofLp k) ((A a).ofLp k)) :
    ∃ u : Set.Icc (0 : ℝ) T, a.1 ≤ u.1 ∧ u.1 ≤ b.1 ∧ (A u).ofLp k = y := by
  have hcont : ContinuousOn (coordExtend hT A k) (Set.Icc a.1 b.1) :=
    (continuous_coordExtend hT A k).continuousOn
  rcases hy with hy1 | hy2
  · have hy' : y ∈ Set.Icc (coordExtend hT A k a.1) (coordExtend hT A k b.1) := by
      simpa only [coordExtend_coe] using hy1
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hab hcont hy'
    have hu_Icc : u ∈ Set.Icc (0 : ℝ) T := ⟨a.2.1.trans hu_mem.1, hu_mem.2.trans b.2.2⟩
    refine ⟨⟨u, hu_Icc⟩, hu_mem.1, hu_mem.2, ?_⟩
    simpa only [coordExtend_of_mem hT A k hu_Icc] using hu_eq
  · have hy' : y ∈ Set.Icc (coordExtend hT A k b.1) (coordExtend hT A k a.1) := by
      simpa only [coordExtend_coe] using hy2
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hab hcont hy'
    have hu_Icc : u ∈ Set.Icc (0 : ℝ) T := ⟨a.2.1.trans hu_mem.1, hu_mem.2.trans b.2.2⟩
    refine ⟨⟨u, hu_Icc⟩, hu_mem.1, hu_mem.2, ?_⟩
    simpa only [coordExtend_of_mem hT A k hu_Icc] using hu_eq

/-- If `f` has a strictly negative derivative within `[0, T]` at `t > 0`, then `f` takes values
strictly larger than `f t` at points in `(0, t)` arbitrarily close to `t`. -/
private lemma exists_left_gt_of_hasDerivWithinAt_neg {T : ℝ} {f : ℝ → ℝ} {t d : ℝ}
    (ht0 : 0 < t) (htT : t ≤ T) (hd : d < 0)
    (hderiv : HasDerivWithinAt f d (Set.Icc (0 : ℝ) T) t) :
    ∃ s : Set.Icc (0 : ℝ) T, 0 < s.1 ∧ s.1 < t ∧ f t < f s.1 := by
  have hev : ∀ᶠ z in nhdsWithin t (Set.Icc (0 : ℝ) T \ {t}), slope f t z < 0 :=
    hderiv.limsup_slope_le hd
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hslope⟩ := hev
  set s₀ : ℝ := max (t / 2) (t - η / 2)
  have hs0_pos : 0 < s₀ := lt_of_lt_of_le (half_pos ht0) (le_max_left _ _)
  have hs0_lt : s₀ < t := max_lt (half_lt_self ht0) (by linarith)
  have hs0_mem : s₀ ∈ Set.Icc (0 : ℝ) T := ⟨hs0_pos.le, hs0_lt.le.trans htT⟩
  have hs0_diff : s₀ ∈ Set.Icc (0 : ℝ) T \ {t} := ⟨hs0_mem, ne_of_lt hs0_lt⟩
  have hs0_dist : dist s₀ t < η := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs0_lt)]
    have hge : t - η / 2 ≤ s₀ := le_max_right _ _
    linarith
  have hsl : slope f t s₀ < 0 := hslope hs0_dist hs0_diff
  rw [slope_def_field] at hsl
  have hdenom : s₀ - t < 0 := sub_neg.mpr hs0_lt
  have hnum : 0 < f s₀ - f t := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ (f s₀ - f t) / (s₀ - t) := div_nonneg_of_nonpos hle hdenom.le
    linarith
  exact ⟨⟨s₀, hs0_mem⟩, hs0_pos, hs0_lt, sub_pos.mp hnum⟩

/-- When `0 < T`, `A ∈ relaxedThresholdCrossingSet T c`, and `c k = 0`, the right endpoint `T` is
the unique root of `(A t)_k = c k` on `[0, T]`, so `hittingTimeCoord T c A k = T`. -/
theorem hittingTimeCoord_eq_right_of_mem_relaxed_of_eq_zero {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K} (hck : c k = 0) :
    hittingTimeCoord T c A k = T := by
  obtain ⟨hT0, -, hterm, henc, -⟩ := mem_relaxedThresholdCrossingSet_iff.mp hA
  let tT : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.mpr hT.le⟩
  have hroot : (A tT).ofLp k = c k := by
    have h1 := hterm k
    have h2 : (⟨T, Set.right_mem_Icc.mpr hT0⟩ : Set.Icc (0 : ℝ) T) = tT := rfl
    rw [← h2, h1, hck]
  refine hittingTimeCoord_eq_of_unique hroot fun s hs ↦ ?_
  exact (Set.encard_le_one_iff.mp (henc k)) s tT hs hroot

/-- When `0 < T`, `A ∈ relaxedThresholdCrossingSet T c`, and `c k = 0`, `(A s)_k > 0` for every
`s ∈ [0, T)`. -/
theorem coord_pos_of_lt_right_of_mem_relaxed_of_eq_zero {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K} (hck : c k = 0)
    {s : Set.Icc (0 : ℝ) T} (hs : s.1 < T) :
    0 < (A s).ofLp k := by
  obtain ⟨hT0, -, hterm, henc, hderiv⟩ := mem_relaxedThresholdCrossingSet_iff.mp hA
  let tT : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.mpr hT0⟩
  have hrootT : (A tT).ofLp k = c k := by rw [hterm k, hck]
  have huniq : ∀ u : Set.Icc (0 : ℝ) T, (A u).ofLp k = c k → u = tT :=
    fun u hu ↦ (Set.encard_le_one_iff.mp (henc k)) u tT hu hrootT
  obtain ⟨d, hd, hdT⟩ := hderiv k tT hT hrootT
  obtain ⟨r, -, hrT, hfr⟩ := exists_left_gt_of_hasDerivWithinAt_neg hT le_rfl hd hdT
  have hr_pos : 0 < (A r).ofLp k := by
    rw [coordExtend_of_mem hT0 A k (Set.right_mem_Icc.mpr hT0), coordExtend_coe, hterm k] at hfr
    exact hfr
  by_contra hle
  push Not at hle
  rcases le_or_gt s.1 r.1 with hsr | hrs
  · obtain ⟨u, -, hur, hu0⟩ := exists_coord_eq_mem_Icc_of_le hT0 A k hsr
      (Or.inl ⟨hle, hr_pos.le⟩)
    have huT : u = tT := huniq u (hu0.trans hck.symm)
    have : u.1 < T := lt_of_le_of_lt hur hrT
    rw [huT] at this
    exact lt_irrefl T this
  · obtain ⟨u, -, hus, hu0⟩ := exists_coord_eq_mem_Icc_of_le hT0 A k hrs.le
      (Or.inr ⟨hle, hr_pos.le⟩)
    have huT : u = tT := huniq u (hu0.trans hck.symm)
    have : u.1 < T := lt_of_le_of_lt hus hs
    rw [huT] at this
    exact lt_irrefl T this

/-- Regime 1 (`A_0^k < c k`): for `A ∈ relaxedThresholdCrossingSet T c`, the `k`-th coordinate stays
strictly below `c k` throughout `[0, T]`. -/
theorem coord_lt_of_mem_relaxed_of_init_lt {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K}
    (hinit : (A ⟨0, Set.left_mem_Icc.mpr hT.le⟩).ofLp k < c k) :
    ∀ t : Set.Icc (0 : ℝ) T, (A t).ofLp k < c k := by
  obtain ⟨hT0, -, -, henc, hderiv⟩ := mem_relaxedThresholdCrossingSet_iff.mp hA
  let t0 : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT0⟩
  intro t
  by_contra hge
  push Not at hge
  obtain ⟨tstar, -, -, hroot⟩ := exists_coord_eq_mem_Icc_of_le hT0 A k t.2.1
    (Or.inl ⟨hinit.le, hge⟩)
  have htstar_pos : 0 < tstar.1 := by
    rcases eq_or_lt_of_le tstar.2.1 with h0 | hpos
    · exfalso
      have heq : tstar = t0 := Subtype.ext h0.symm
      rw [heq] at hroot
      exact ne_of_lt hinit hroot
    · exact hpos
  obtain ⟨d, hd, hdt⟩ := hderiv k tstar htstar_pos hroot
  obtain ⟨s, -, hst, hfs⟩ := exists_left_gt_of_hasDerivWithinAt_neg htstar_pos tstar.2.2 hd hdt
  have hs_gt : c k < (A s).ofLp k := by
    rw [coordExtend_coe, coordExtend_coe, hroot] at hfs
    exact hfs
  obtain ⟨u, -, hus, huroot⟩ := exists_coord_eq_mem_Icc_of_le hT0 A k s.2.1
    (Or.inl ⟨hinit.le, hs_gt.le⟩)
  have hut : u = tstar := (Set.encard_le_one_iff.mp (henc k)) u tstar huroot hroot
  have hlt : u.1 < tstar.1 := lt_of_le_of_lt hus hst
  rw [hut] at hlt
  exact lt_irrefl _ hlt

/-- Regime 1 (`A_0^k < c k`): `hittingTimeCoord T c A k = 0`. -/
theorem hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_lt {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K}
    (hinit : (A ⟨0, Set.left_mem_Icc.mpr hT.le⟩).ofLp k < c k) :
    hittingTimeCoord T c A k = 0 :=
  hittingTimeCoord_eq_zero_of_forall_ne fun t ↦
    ne_of_lt (coord_lt_of_mem_relaxed_of_init_lt hT hA hinit t)

/-- Regime 2 (`c k < A_0^k` with `0 < c k`): there exists a unique crossing time `t ∈ [0, T]` with
`(A t)_k = c k`. -/
theorem existsUnique_crossing_of_mem_relaxed_of_init_gt {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K} (hck : 0 < c k)
    (hinit : c k < (A ⟨0, Set.left_mem_Icc.mpr hT.le⟩).ofLp k) :
    ∃! t : Set.Icc (0 : ℝ) T, (A t).ofLp k = c k := by
  obtain ⟨hT0, -, hterm, henc, -⟩ := mem_relaxedThresholdCrossingSet_iff.mp hA
  let tT : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.mpr hT0⟩
  have hterm_lt : (A tT).ofLp k < c k := by
    rw [hterm k]
    exact hck
  obtain ⟨u, -, -, hroot⟩ := exists_coord_eq_mem_Icc_of_le hT0 A k hT0
    (Or.inr ⟨hterm_lt.le, hinit.le⟩)
  exact ⟨u, hroot, fun s hs ↦ (Set.encard_le_one_iff.mp (henc k)) s u hs hroot⟩

/-- Regime 2 (`c k < A_0^k` with `0 < c k`): `A` attains `c k` at `hittingTimeCoord T c A k`. -/
theorem coord_hittingTimeCoord_of_mem_relaxed_of_init_gt {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K} (hck : 0 < c k)
    (hinit : c k < (A ⟨0, Set.left_mem_Icc.mpr hT.le⟩).ofLp k) :
    (A ⟨hittingTimeCoord T c A k, hittingTimeCoord_mem_Icc hT.le c A k⟩).ofLp k = c k := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_crossing_of_mem_relaxed_of_init_gt hT hA hck hinit
  have heq : hittingTimeCoord T c A k = u.1 := hittingTimeCoord_eq_of_unique hu huniq
  have hsub : (⟨hittingTimeCoord T c A k, hittingTimeCoord_mem_Icc hT.le c A k⟩ :
      Set.Icc (0 : ℝ) T) = u := Subtype.ext heq
  rw [hsub, hu]

/-- Regime 2 (`c k < A_0^k` with `0 < c k`): `hittingTimeCoord T c A k` lies strictly inside the
open interval `(0, T)`. -/
theorem hittingTimeCoord_mem_Ioo_of_mem_relaxed_of_init_gt {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K} (hck : 0 < c k)
    (hinit : c k < (A ⟨0, Set.left_mem_Icc.mpr hT.le⟩).ofLp k) :
    hittingTimeCoord T c A k ∈ Set.Ioo (0 : ℝ) T := by
  obtain ⟨hT0, -, hterm, -, -⟩ := mem_relaxedThresholdCrossingSet_iff.mp hA
  have hmem := hittingTimeCoord_mem_Icc hT.le c A k
  have hval := coord_hittingTimeCoord_of_mem_relaxed_of_init_gt hT hA hck hinit
  constructor
  · rcases eq_or_lt_of_le hmem.1 with h0 | hpos
    · exfalso
      have hsub : (⟨hittingTimeCoord T c A k, hmem⟩ : Set.Icc (0 : ℝ) T) =
          ⟨0, Set.left_mem_Icc.mpr hT.le⟩ := Subtype.ext h0.symm
      rw [hsub] at hval
      exact ne_of_gt hinit hval
    · exact hpos
  · rcases eq_or_lt_of_le hmem.2 with hTeq | hltT
    · exfalso
      have hsub : (⟨hittingTimeCoord T c A k, hmem⟩ : Set.Icc (0 : ℝ) T) =
          ⟨T, Set.right_mem_Icc.mpr hT0⟩ := Subtype.ext hTeq
      rw [hsub, hterm k] at hval
      exact ne_of_gt hck hval.symm
    · exact hltT

/-- Regime 3 (`A_0^k = c k` with `0 < c k`): `0` is the unique root, so `(A s)_k < c k` for every
`s ∈ (0, T]`. -/
theorem coord_lt_of_pos_of_mem_relaxed_of_init_eq {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K} (hck : 0 < c k)
    (hinit : (A ⟨0, Set.left_mem_Icc.mpr hT.le⟩).ofLp k = c k) :
    ∀ s : Set.Icc (0 : ℝ) T, 0 < s.1 → (A s).ofLp k < c k := by
  obtain ⟨hT0, -, hterm, henc, -⟩ := mem_relaxedThresholdCrossingSet_iff.mp hA
  let t0 : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
  let tT : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.mpr hT0⟩
  have hterm_lt : (A tT).ofLp k < c k := by
    rw [hterm k]
    exact hck
  intro s hs
  by_contra hge
  push Not at hge
  obtain ⟨u, hus, -, huroot⟩ := exists_coord_eq_mem_Icc_of_le hT0 A k s.2.2
    (Or.inr ⟨hterm_lt.le, hge⟩)
  have hu0 : u = t0 := (Set.encard_le_one_iff.mp (henc k)) u t0 huroot hinit
  have hupos : 0 < u.1 := lt_of_lt_of_le hs hus
  rw [hu0] at hupos
  exact lt_irrefl (0 : ℝ) hupos

/-- Regime 3 (`A_0^k = c k` with `0 < c k`): `hittingTimeCoord T c A k = 0`. -/
theorem hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_eq {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K}
    (hinit : (A ⟨0, Set.left_mem_Icc.mpr hT.le⟩).ofLp k = c k) :
    hittingTimeCoord T c A k = 0 := by
  obtain ⟨-, -, -, henc, -⟩ := mem_relaxedThresholdCrossingSet_iff.mp hA
  let t0 : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
  exact hittingTimeCoord_eq_of_unique (t := t0) hinit fun s hs ↦
    (Set.encard_le_one_iff.mp (henc k)) s t0 hs hinit

/-- Across all regimes (`0 < T`, `0 ≤ c k`), for any `A ∈ relaxedThresholdCrossingSet T c` and any
`s ∈ [0, T]` strictly before `hittingTimeCoord T c A k`, `(A s)_k` is strictly above `c k`. -/
theorem coord_gt_of_lt_hittingTimeCoord {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K} (hck : 0 ≤ c k)
    {s : Set.Icc (0 : ℝ) T} (hs : s.1 < hittingTimeCoord T c A k) :
    c k < (A s).ofLp k := by
  rcases eq_or_lt_of_le hck with hck0 | hck_pos
  · rw [hittingTimeCoord_eq_right_of_mem_relaxed_of_eq_zero hT hA hck0.symm] at hs
    rw [← hck0]
    exact coord_pos_of_lt_right_of_mem_relaxed_of_eq_zero hT hA hck0.symm hs
  · let t0 : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
    rcases lt_trichotomy ((A t0).ofLp k) (c k) with hlt | heq | hgt
    · rw [hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_lt hT hA hlt] at hs
      exact False.elim (lt_irrefl (0 : ℝ) (lt_of_le_of_lt s.2.1 hs))
    · rw [hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_eq hT hA heq] at hs
      exact False.elim (lt_irrefl (0 : ℝ) (lt_of_le_of_lt s.2.1 hs))
    · obtain ⟨hT0, -, -, henc, -⟩ := mem_relaxedThresholdCrossingSet_iff.mp hA
      let tk : Set.Icc (0 : ℝ) T := ⟨hittingTimeCoord T c A k, hittingTimeCoord_mem_Icc hT.le c A k⟩
      have htk : (A tk).ofLp k = c k := coord_hittingTimeCoord_of_mem_relaxed_of_init_gt hT hA
        hck_pos hgt
      by_contra hle
      push Not at hle
      obtain ⟨u, -, hus, huroot⟩ := exists_coord_eq_mem_Icc_of_le hT0 A k s.2.1
        (Or.inr ⟨hle, hgt.le⟩)
      have hutk : u = tk := (Set.encard_le_one_iff.mp (henc k)) u tk huroot htk
      have hult : u.1 < tk.1 := lt_of_le_of_lt hus hs
      rw [hutk] at hult
      exact lt_irrefl _ hult

/-- Across all regimes (`0 < T`, `0 ≤ c k`), for any `A ∈ relaxedThresholdCrossingSet T c` and any
`s ∈ [0, T]` strictly after `hittingTimeCoord T c A k`, `(A s)_k` is strictly below `c k`. -/
theorem coord_lt_of_hittingTimeCoord_lt {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K} (hck : 0 ≤ c k)
    {s : Set.Icc (0 : ℝ) T} (hs : hittingTimeCoord T c A k < s.1) :
    (A s).ofLp k < c k := by
  rcases eq_or_lt_of_le hck with hck0 | hck_pos
  · rw [hittingTimeCoord_eq_right_of_mem_relaxed_of_eq_zero hT hA hck0.symm] at hs
    exact False.elim (lt_irrefl T (lt_of_lt_of_le hs s.2.2))
  · let t0 : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
    rcases lt_trichotomy ((A t0).ofLp k) (c k) with hlt | heq | hgt
    · exact coord_lt_of_mem_relaxed_of_init_lt hT hA hlt s
    · rw [hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_eq hT hA heq] at hs
      exact coord_lt_of_pos_of_mem_relaxed_of_init_eq hT hA hck_pos heq s hs
    · obtain ⟨hT0, -, hterm, henc, -⟩ := mem_relaxedThresholdCrossingSet_iff.mp hA
      let tk : Set.Icc (0 : ℝ) T := ⟨hittingTimeCoord T c A k, hittingTimeCoord_mem_Icc hT.le c A k⟩
      let tT : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.mpr hT0⟩
      have htk : (A tk).ofLp k = c k := coord_hittingTimeCoord_of_mem_relaxed_of_init_gt hT hA
        hck_pos hgt
      have hterm_lt : (A tT).ofLp k < c k := by
        rw [hterm k]
        exact hck_pos
      by_contra hge
      push Not at hge
      obtain ⟨u, hsu, -, huroot⟩ := exists_coord_eq_mem_Icc_of_le hT0 A k s.2.2
        (Or.inr ⟨hterm_lt.le, hge⟩)
      have hutk : u = tk := (Set.encard_le_one_iff.mp (henc k)) u tk huroot htk
      have hugt : tk.1 < u.1 := lt_of_lt_of_le hs hsu
      rw [hutk] at hugt
      exact lt_irrefl _ hugt

/-- Complete initial-value trichotomy for `A ∈ relaxedThresholdCrossingSet T c` when `0 < T` and
`0 < c k`:
1. `A_0^k < c k`: `(A t)_k < c k` on all of `[0, T]` and `hittingTimeCoord T c A k = 0`;
2. `A_0^k = c k`: `0` is the unique root, `(A s)_k < c k` on `(0, T]`, and
   `hittingTimeCoord T c A k = 0`;
3. `c k < A_0^k`: `hittingTimeCoord T c A k ∈ (0, T)` is the unique crossing time, with
   `(A s)_k > c k` before and `(A s)_k < c k` after. -/
theorem relaxedThresholdCrossingSet_trichotomy {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))}
    (hA : A ∈ relaxedThresholdCrossingSet T c) {k : Fin K} (hck : 0 < c k) :
    (((A ⟨0, Set.left_mem_Icc.mpr hT.le⟩).ofLp k < c k ∧
        (∀ t : Set.Icc (0 : ℝ) T, (A t).ofLp k < c k) ∧
        hittingTimeCoord T c A k = 0) ∨
      ((A ⟨0, Set.left_mem_Icc.mpr hT.le⟩).ofLp k = c k ∧
        (∃! t : Set.Icc (0 : ℝ) T, (A t).ofLp k = c k) ∧
        (∀ s : Set.Icc (0 : ℝ) T, 0 < s.1 → (A s).ofLp k < c k) ∧
        hittingTimeCoord T c A k = 0)) ∨
    (c k < (A ⟨0, Set.left_mem_Icc.mpr hT.le⟩).ofLp k ∧
      (∃! t : Set.Icc (0 : ℝ) T, (A t).ofLp k = c k) ∧
      hittingTimeCoord T c A k ∈ Set.Ioo (0 : ℝ) T ∧
      (∀ s : Set.Icc (0 : ℝ) T, s.1 < hittingTimeCoord T c A k → c k < (A s).ofLp k) ∧
      (∀ s : Set.Icc (0 : ℝ) T, hittingTimeCoord T c A k < s.1 → (A s).ofLp k < c k)) := by
  let t0 : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
  rcases lt_trichotomy ((A t0).ofLp k) (c k) with hlt | heq | hgt
  · exact Or.inl (Or.inl ⟨hlt, coord_lt_of_mem_relaxed_of_init_lt hT hA hlt,
      hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_lt hT hA hlt⟩)
  · obtain ⟨-, -, -, henc, -⟩ := mem_relaxedThresholdCrossingSet_iff.mp hA
    have hex : ∃! t : Set.Icc (0 : ℝ) T, (A t).ofLp k = c k :=
      ⟨t0, heq, fun s hs ↦ (Set.encard_le_one_iff.mp (henc k)) s t0 hs heq⟩
    exact Or.inl (Or.inr ⟨heq, hex, coord_lt_of_pos_of_mem_relaxed_of_init_eq hT hA hck heq,
      hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_eq hT hA heq⟩)
  · exact Or.inr ⟨hgt, existsUnique_crossing_of_mem_relaxed_of_init_gt hT hA hck hgt,
      hittingTimeCoord_mem_Ioo_of_mem_relaxed_of_init_gt hT hA hck hgt,
      fun s hs ↦ coord_gt_of_lt_hittingTimeCoord hT hA hck.le hs,
      fun s hs ↦ coord_lt_of_hittingTimeCoord_lt hT hA hck.le hs⟩

end HittingTimeMap

/-! ### Continuity of the Hitting-Time Map -/

section Continuity

/-- Each coordinate `hittingTimeCoord T c · k` is continuous on `relaxedThresholdCrossingSet T c`
for `0 < T` and `0 ≤ c k`. -/
theorem continuousOn_hittingTimeCoord_relaxed {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k) (k : Fin K) :
    ContinuousOn (fun A ↦ hittingTimeCoord T c A k) (relaxedThresholdCrossingSet T c) := by
  rw [Metric.continuousOn_iff]
  intro A hA ε hε
  have hck : 0 ≤ c k := hc k
  rcases eq_or_lt_of_le hck with hck0 | hck_pos
  · refine ⟨1, zero_lt_one, fun B hB _ ↦ ?_⟩
    rw [hittingTimeCoord_eq_right_of_mem_relaxed_of_eq_zero hT hB hck0.symm,
      hittingTimeCoord_eq_right_of_mem_relaxed_of_eq_zero hT hA hck0.symm, dist_self]
    exact hε
  · let t0 : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
    rcases lt_trichotomy ((A t0).ofLp k) (c k) with hinit_lt | hinit_eq | hinit_gt
    · -- Case 1: `A_0^k < c k`
      have hall : ∀ t : Set.Icc (0 : ℝ) T, 0 < c k - (A t).ofLp k :=
        fun t ↦ sub_pos.mpr (coord_lt_of_mem_relaxed_of_init_lt hT hA hinit_lt t)
      have hne : (Set.univ : Set (Set.Icc (0 : ℝ) T)).Nonempty := ⟨t0, Set.mem_univ _⟩
      have hcont : ContinuousOn (fun t : Set.Icc (0 : ℝ) T ↦ c k - (A t).ofLp k) Set.univ :=
        (continuous_const.sub
          ((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).comp A.continuous)).continuousOn
      obtain ⟨tmin, -, htmin⟩ := isCompact_univ.exists_isMinOn hne hcont
      set dk : ℝ := c k - (A tmin).ofLp k
      have hdk : 0 < dk := hall tmin
      refine ⟨dk / 2, half_pos hdk, fun B _ hdist ↦ ?_⟩
      rw [dist_eq_norm] at hdist
      have hB_lt : ∀ t : Set.Icc (0 : ℝ) T, (B t).ofLp k < c k := by
        intro t
        have hmin_t : dk ≤ c k - (A t).ofLp k := htmin (Set.mem_univ t)
        have hdiff : |(B t).ofLp k - (A t).ofLp k| ≤ ‖B - A‖ := abs_coord_sub_le_norm B A t k
        have hbound : (B t).ofLp k - (A t).ofLp k ≤ ‖B - A‖ := (le_abs_self _).trans hdiff
        linarith
      rw [hittingTimeCoord_eq_zero_of_forall_ne (fun t ↦ ne_of_lt (hB_lt t)),
        hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_lt hT hA hinit_lt, dist_self]
      exact hε
    · -- Case 3: `A_0^k = c k`
      set η : ℝ := min (ε / 2) (T / 2)
      have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hT)
      have hη_lt_ε : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hη_le_T : η ≤ T := (min_le_right _ _).trans (half_lt_self hT).le
      let Sη : Set (Set.Icc (0 : ℝ) T) := {t | η ≤ t.1}
      have hSη_closed : IsClosed Sη := isClosed_le continuous_const continuous_subtype_val
      have hSη_compact : IsCompact Sη := hSη_closed.isCompact
      have hSη_ne : Sη.Nonempty := ⟨⟨η, hη_pos.le, hη_le_T⟩, show η ≤ η from le_rfl⟩
      have hcont : ContinuousOn (fun t : Set.Icc (0 : ℝ) T ↦ c k - (A t).ofLp k) Sη :=
        (continuous_const.sub
          ((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).comp A.continuous)).continuousOn
      obtain ⟨tmin, htmin_mem, htmin⟩ := hSη_compact.exists_isMinOn hSη_ne hcont
      set mk : ℝ := c k - (A tmin).ofLp k
      have hmk : 0 < mk := sub_pos.mpr
        (coord_lt_of_pos_of_mem_relaxed_of_init_eq hT hA hck_pos hinit_eq tmin
          (lt_of_lt_of_le hη_pos htmin_mem))
      refine ⟨mk / 2, half_pos hmk, fun B _ hdist ↦ ?_⟩
      rw [dist_eq_norm] at hdist
      have hB_tail : ∀ t : Set.Icc (0 : ℝ) T, η ≤ t.1 → (B t).ofLp k < c k := by
        intro t ht
        have hmin_t : mk ≤ c k - (A t).ofLp k := htmin ht
        have hdiff : |(B t).ofLp k - (A t).ofLp k| ≤ ‖B - A‖ := abs_coord_sub_le_norm B A t k
        have hbound : (B t).ofLp k - (A t).ofLp k ≤ ‖B - A‖ := (le_abs_self _).trans hdiff
        linarith
      have hA0 : hittingTimeCoord T c A k = 0 :=
        hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_eq hT hA hinit_eq
      have hB_bound : hittingTimeCoord T c B k < ε := by
        classical
        rw [hittingTimeCoord_def]
        split_ifs with hex
        · by_contra hge
          push Not at hge
          have hη_le : η ≤ (hex.choose : ℝ) := hη_lt_ε.le.trans hge
          exact ne_of_lt (hB_tail hex.choose hη_le) hex.choose_spec.1
        · exact hε
      have hB_nonneg : 0 ≤ hittingTimeCoord T c B k := (hittingTimeCoord_mem_Icc hT.le c B k).1
      rw [hA0, Real.dist_eq, sub_zero, abs_of_nonneg hB_nonneg]
      exact hB_bound
    · -- Case 2: `c k < A_0^k`
      have htk_Ioo : hittingTimeCoord T c A k ∈ Set.Ioo (0 : ℝ) T :=
        hittingTimeCoord_mem_Ioo_of_mem_relaxed_of_init_gt hT hA hck_pos hinit_gt
      set tk : ℝ := hittingTimeCoord T c A k
      set l : ℝ := max 0 (tk - ε)
      set r : ℝ := min T (tk + ε)
      have hl_mem : l ∈ Set.Icc (0 : ℝ) T :=
        ⟨le_max_left _ _, max_le hT.le (by linarith [htk_Ioo.2])⟩
      have hr_mem : r ∈ Set.Icc (0 : ℝ) T :=
        ⟨le_min hT.le (by linarith [htk_Ioo.1]), min_le_left _ _⟩
      have hl_lt_tk : l < tk := max_lt htk_Ioo.1 (by linarith)
      have htk_lt_r : tk < r := lt_min htk_Ioo.2 (by linarith)
      let tl : Set.Icc (0 : ℝ) T := ⟨l, hl_mem⟩
      let tr : Set.Icc (0 : ℝ) T := ⟨r, hr_mem⟩
      have hAl : c k < (A tl).ofLp k :=
        coord_gt_of_lt_hittingTimeCoord hT hA hck_pos.le hl_lt_tk
      have hAr : (A tr).ofLp k < c k :=
        coord_lt_of_hittingTimeCoord_lt hT hA hck_pos.le htk_lt_r
      set mk : ℝ := min ((A tl).ofLp k - c k) (c k - (A tr).ofLp k)
      have hmk : 0 < mk := lt_min (sub_pos.mpr hAl) (sub_pos.mpr hAr)
      refine ⟨mk / 2, half_pos hmk, fun B hB hdist ↦ ?_⟩
      rw [dist_eq_norm] at hdist
      have hBl : c k < (B tl).ofLp k := by
        have hm1 : mk ≤ (A tl).ofLp k - c k := min_le_left _ _
        have hdiff : |(A tl).ofLp k - (B tl).ofLp k| ≤ ‖A - B‖ := abs_coord_sub_le_norm A B tl k
        have hsymm : ‖A - B‖ = ‖B - A‖ := norm_sub_rev A B
        have hbound : (A tl).ofLp k - (B tl).ofLp k ≤ ‖B - A‖ :=
          (le_abs_self _).trans (hsymm ▸ hdiff)
        linarith
      have hBr : (B tr).ofLp k < c k := by
        have hm2 : mk ≤ c k - (A tr).ofLp k := min_le_right _ _
        have hdiff : |(B tr).ofLp k - (A tr).ofLp k| ≤ ‖B - A‖ := abs_coord_sub_le_norm B A tr k
        have hbound : (B tr).ofLp k - (A tr).ofLp k ≤ ‖B - A‖ := (le_abs_self _).trans hdiff
        linarith
      have hlr : tl.1 ≤ tr.1 := (hl_lt_tk.trans htk_lt_r).le
      obtain ⟨s, hsl, hsr, hsroot⟩ := exists_coord_eq_mem_Icc_of_le hT.le B k hlr
        (Or.inr ⟨hBr.le, hBl.le⟩)
      obtain ⟨-, -, -, hencB, -⟩ := hB
      have hBs_eq : hittingTimeCoord T c B k = s.1 :=
        hittingTimeCoord_eq_of_unique hsroot fun u hu ↦
          (Set.encard_le_one_iff.mp (hencB k)) u s hu hsroot
      have hsl_strict : l < s.1 := by
        rcases eq_or_lt_of_le hsl with heq | hlt
        · exfalso
          have hsub : s = tl := Subtype.ext heq.symm
          rw [hsub] at hsroot
          exact ne_of_gt hBl hsroot
        · exact hlt
      have hsr_strict : s.1 < r := by
        rcases eq_or_lt_of_le hsr with heq | hlt
        · exfalso
          have hsub : s = tr := Subtype.ext heq
          rw [hsub] at hsroot
          exact ne_of_lt hBr hsroot
        · exact hlt
      have hlow : tk - ε < s.1 := lt_of_le_of_lt (le_max_right 0 (tk - ε)) hsl_strict
      have hhigh : s.1 < tk + ε := lt_of_lt_of_le hsr_strict (min_le_right T (tk + ε))
      rw [hBs_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩

/-- For `0 < T` and `c ∈ [0, ∞)^K`, the hitting-time map `hittingTimeMap T c` is continuous on
`relaxedThresholdCrossingSet T c` from the uniform Euclidean norm on `C([0, T], ℝ^K)` to the
supremum norm on `Fin K → ℝ`. -/
theorem continuousOn_hittingTimeMap_relaxed {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ContinuousOn (hittingTimeMap T c) (relaxedThresholdCrossingSet T c) := by
  exact continuousOn_pi.mpr fun k ↦ continuousOn_hittingTimeCoord_relaxed hT hc k

/-- For `0 < T` and `c ∈ [0, ∞)^K`, the hitting-time map `hittingTimeMap T c` is continuous on the
threshold-crossing space `thresholdCrossingSet T c`. -/
theorem continuousOn_hittingTimeMap {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ContinuousOn (hittingTimeMap T c) (thresholdCrossingSet T c) := by
  exact (continuousOn_hittingTimeMap_relaxed hT hc).mono (thresholdCrossingSet_subset_relaxed T c)

/-- Continuity of the restricted map `thresholdCrossingSet T c → [0, T]^K`. -/
theorem continuous_hittingTimeMap_restrict {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k) :
    Continuous
      (fun A : thresholdCrossingSet T c ↦
        (⟨hittingTimeMap T c A.1, hittingTimeMap_mem_box hT.le c A.1⟩ :
          {x : Fin K → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) T})) := by
  exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn_hittingTimeMap hT hc)).subtype_mk
    fun A ↦ hittingTimeMap_mem_box hT.le c A.1

/-- Subtype-codomain form of hitting-time continuity into `[0, T]^K`. -/
theorem continuousOn_hittingTimeMap_subtype {K : ℕ} {T : ℝ} (hT : 0 < T)
    {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ContinuousOn
      (fun A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K)) ↦
        (⟨hittingTimeMap T c A, hittingTimeMap_mem_box hT.le c A⟩ :
          {x : Fin K → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) T}))
      (thresholdCrossingSet T c) := by
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_hittingTimeMap_restrict hT hc)

end Continuity

/-! ### Non-Vacuity Benchmarks and Sharpness of the Negative-Derivative Condition -/

section BenchmarksAndSharpness

/-- Linear path `t ↦ (m_k (T - t))_{k ∈ Fin K}` on `[0, T]` vanishing at terminal time `T`. -/
noncomputable def linearTerminalZeroPath {K : ℕ} (T : ℝ) (m : Fin K → ℝ) :
    C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K)) where
  toFun t := WithLp.toLp 2 (fun k ↦ m k * (T - t.1))
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
    exact continuous_const.mul (continuous_const.sub continuous_subtype_val)

@[simp, grind =]
theorem linearTerminalZeroPath_apply {K : ℕ} (T : ℝ) (m : Fin K → ℝ)
    (t : Set.Icc (0 : ℝ) T) (k : Fin K) :
    (linearTerminalZeroPath T m t).ofLp k = m k * (T - t.1) := by
  rfl

/-- Helper proving that clamping a `C^1` function on `[0, T]` yields an absolutely continuous
function on `0..T`. -/
private lemma absolutelyContinuousOnInterval_of_contDiff_eqOn {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (heq : Set.EqOn g f (Set.Icc (0 : ℝ) T)) :
    AbsolutelyContinuousOnInterval f 0 T := by
  have hac_g : AbsolutelyContinuousOnInterval g 0 T :=
    (hg.contDiffOn (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval
  refine hac_g.congr ?_
  rwa [Set.uIcc_of_le hT]

/-- Every positive-slope linear path `t ↦ m_k (T - t)` (`m_k > 0`) belongs to
`thresholdCrossingSet T c` for any threshold vector `c : Fin K → ℝ`. -/
theorem linearTerminalZeroPath_mem_thresholdCrossingSet {K : ℕ} {T : ℝ} (hT : 0 < T)
    {m : Fin K → ℝ} (hm : ∀ k, 0 < m k) (c : Fin K → ℝ) :
    linearTerminalZeroPath T m ∈ thresholdCrossingSet T c := by
  refine ⟨hT.le, ?_, ?_, ?_, ?_⟩
  · intro k
    have hcd : ContDiff ℝ 1 (fun t : ℝ ↦ m k * (T - t)) :=
      ContDiff.mul contDiff_const (ContDiff.sub contDiff_const contDiff_id)
    refine absolutelyContinuousOnInterval_of_contDiff_eqOn hT.le hcd ?_
    intro t ht
    simp only [coordExtend_of_mem hT.le _ _ ht, linearTerminalZeroPath_apply]
  · intro k
    simp
  · intro k
    refine Set.encard_le_one_iff.mpr fun a b ha hb ↦ Subtype.ext ?_
    simp only [Set.mem_ofPred_eq, linearTerminalZeroPath_apply] at ha hb
    have heq : m k * (T - a.1) = m k * (T - b.1) := ha.trans hb.symm
    have hsub := mul_left_cancel₀ (ne_of_gt (hm k)) heq
    linarith
  · intro k t _
    refine ⟨-m k, neg_lt_zero.mpr (hm k), ?_⟩
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ T - s) (-1) (Set.Icc (0 : ℝ) T) t.1 := by
      have hraw := (hasDerivWithinAt_const t.1 (Set.Icc (0 : ℝ) T) T).sub
        (hasDerivWithinAt_id t.1 (Set.Icc (0 : ℝ) T))
      rw [zero_sub] at hraw
      exact hraw.congr (fun _ _ ↦ rfl) rfl
    have hderiv_lin : HasDerivWithinAt (fun s : ℝ ↦ m k * (T - s)) (-m k)
        (Set.Icc (0 : ℝ) T) t.1 := by
      have hmul := h1.const_mul (m k)
      rw [mul_neg_one] at hmul
      exact hmul
    refine hderiv_lin.congr (fun s hs ↦ ?_) ?_
    · simp only [coordExtend_of_mem hT.le _ _ hs, linearTerminalZeroPath_apply]
    · simp only [coordExtend_coe, linearTerminalZeroPath_apply]

/-- Concrete 3-group benchmark path on `[0, 1]` exhibiting all three threshold-crossing regimes
against `c = (1, 1, 1)` simultaneously:
- Group `0`: `A_0^0 = 1/2 < 1` (never reaches threshold),
- Group `1`: `A_0^1 = 1` (starts on threshold at `t = 0`),
- Group `2`: `A_0^2 = 2 > 1` (interior crossing at `t = 1/2`). -/
noncomputable def benchmarkThreeRegimePath :
    C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 3)) :=
  linearTerminalZeroPath 1 ![1 / 2, 1, 2]

/-- `benchmarkThreeRegimePath` belongs to `thresholdCrossingSet 1 (fun _ ↦ 1)`. -/
theorem benchmarkThreeRegimePath_mem_thresholdCrossingSet :
    benchmarkThreeRegimePath ∈ thresholdCrossingSet 1 (fun _ : Fin 3 ↦ (1 : ℝ)) := by
  refine linearTerminalZeroPath_mem_thresholdCrossingSet zero_lt_one ?_ _
  intro k
  fin_cases k <;> norm_num

/-- Explicit evaluation of `hittingTimeMap` on `benchmarkThreeRegimePath` across all three regimes:
`(0, 0, 1/2)`. -/
theorem hittingTimeMap_benchmarkThreeRegimePath :
    hittingTimeMap 1 (fun _ : Fin 3 ↦ (1 : ℝ)) benchmarkThreeRegimePath = ![0, 0, 1 / 2] := by
  have hmem : benchmarkThreeRegimePath ∈ relaxedThresholdCrossingSet 1 (fun _ : Fin 3 ↦ (1 : ℝ)) :=
    thresholdCrossingSet_subset_relaxed _ _ benchmarkThreeRegimePath_mem_thresholdCrossingSet
  ext k
  fin_cases k
  · simp only [hittingTimeMap_apply]
    refine hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_lt zero_lt_one hmem ?_
    norm_num [benchmarkThreeRegimePath]
  · simp only [hittingTimeMap_apply]
    refine hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_eq zero_lt_one hmem ?_
    norm_num [benchmarkThreeRegimePath]
  · simp only [hittingTimeMap_apply]
    let tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have hroot : (benchmarkThreeRegimePath tHalf).ofLp 2 = 1 := by
      norm_num [benchmarkThreeRegimePath, tHalf]
    obtain ⟨-, -, -, henc, -⟩ := mem_relaxedThresholdCrossingSet_iff.mp hmem
    change hittingTimeCoord 1 (fun _ : Fin 3 ↦ (1 : ℝ)) benchmarkThreeRegimePath 2 = 1 / 2
    exact hittingTimeCoord_eq_of_unique (c := fun _ : Fin 3 ↦ (1 : ℝ)) hroot fun s hs ↦
      (Set.encard_le_one_iff.mp (henc 2)) s tHalf hs hroot

/-- Path set obtained by dropping the negative-derivative condition from `thresholdCrossingSet`:
retaining absolute continuity on `[0, T]`, terminal vanishing `A_T^k = 0`, and at-most-one
threshold meeting `#{t ∈ [0, T] : A_t^k = c k} ≤ 1`. -/
def unguardedThresholdCrossingSet {K : ℕ} (T : ℝ) (c : Fin K → ℝ) :
    Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K)) :=
  {A | ∃ hT : 0 ≤ T,
    (∀ k, AbsolutelyContinuousOnInterval (coordExtend hT A k) 0 T) ∧
    (∀ k, (A ⟨T, Set.right_mem_Icc.mpr hT⟩).ofLp k = 0) ∧
    (∀ k, ({t : Set.Icc (0 : ℝ) T | (A t).ofLp k = c k}).encard ≤ 1)}

theorem unguardedThresholdCrossingSet_def {K : ℕ} (T : ℝ) (c : Fin K → ℝ) :
    unguardedThresholdCrossingSet T c =
      {A | ∃ hT : 0 ≤ T,
        (∀ k, AbsolutelyContinuousOnInterval (coordExtend hT A k) 0 T) ∧
        (∀ k, (A ⟨T, Set.right_mem_Icc.mpr hT⟩).ofLp k = 0) ∧
        (∀ k, ({t : Set.Icc (0 : ℝ) T | (A t).ofLp k = c k}).encard ≤ 1)} := by
  rfl

@[simp, grind =]
theorem mem_unguardedThresholdCrossingSet_iff {K : ℕ} {T : ℝ} {c : Fin K → ℝ}
    {A : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin K))} :
    A ∈ unguardedThresholdCrossingSet T c ↔
      ∃ hT : 0 ≤ T,
        (∀ k, AbsolutelyContinuousOnInterval (coordExtend hT A k) 0 T) ∧
        (∀ k, (A ⟨T, Set.right_mem_Icc.mpr hT⟩).ofLp k = 0) ∧
        (∀ k, ({t : Set.Icc (0 : ℝ) T | (A t).ofLp k = c k}).encard ≤ 1) := by
  rfl

/-- Scaled parabolic arch `t ↦ a * 4 * t * (1 - t)` on `[0, 1]`. -/
private noncomputable def scaledParabolaPath (a : ℝ) :
    C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) where
  toFun t := WithLp.toLp 2 (fun _ ↦ a * (4 * t.1 * (1 - t.1)))
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ ?_)
    exact continuous_const.mul
      ((continuous_const.mul continuous_subtype_val).mul
        (continuous_const.sub continuous_subtype_val))

@[simp]
private lemma scaledParabolaPath_apply (a : ℝ) (t : Set.Icc (0 : ℝ) 1) (k : Fin 1) :
    (scaledParabolaPath a t).ofLp k = a * (4 * t.1 * (1 - t.1)) :=
  rfl

/-- Smooth curve `t ↦ 4 t (1 - t)` on `[0, 1]`, starting below `c = 1` at `A_0 = 0`, vanishing at
`T = 1`, and meeting `c = 1` tangentially from below at the unique point `t = 1/2`. -/
noncomputable def tangentParabolaPath :
    C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
  scaledParabolaPath 1

@[simp]
theorem tangentParabolaPath_apply (t : Set.Icc (0 : ℝ) 1) (k : Fin 1) :
    (tangentParabolaPath t).ofLp k = 4 * t.1 * (1 - t.1) := by
  simp only [tangentParabolaPath, scaledParabolaPath_apply, one_mul]

private lemma scaledParabolaPath_ac (a : ℝ) :
    AbsolutelyContinuousOnInterval (coordExtend zero_le_one (scaledParabolaPath a) 0) 0 1 := by
  have hcd : ContDiff ℝ 1 (fun t : ℝ ↦ a * (4 * t * (1 - t))) :=
    ContDiff.mul contDiff_const
      (ContDiff.mul (ContDiff.mul contDiff_const contDiff_id)
        (ContDiff.sub contDiff_const contDiff_id))
  refine absolutelyContinuousOnInterval_of_contDiff_eqOn zero_le_one hcd ?_
  intro t ht
  simp only [coordExtend_of_mem zero_le_one _ _ ht, scaledParabolaPath_apply]

/-- `tangentParabolaPath` satisfies absolute continuity, `A_1 = 0`, and `encard ≤ 1` for `c = 1`. -/
theorem tangentParabolaPath_mem_unguardedThresholdCrossingSet :
    tangentParabolaPath ∈ unguardedThresholdCrossingSet 1 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  refine ⟨zero_le_one, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    exact scaledParabolaPath_ac 1
  · intro k
    fin_cases k
    simp
  · intro k
    fin_cases k
    refine Set.encard_le_one_iff.mpr fun s u hs hu ↦ Subtype.ext ?_
    simp only [Set.mem_ofPred_eq, tangentParabolaPath_apply] at hs hu
    have hs_sq : (2 * s.1 - 1) ^ 2 = 0 := by linarith
    have hu_sq : (2 * u.1 - 1) ^ 2 = 0 := by linarith
    have hs_val : 2 * s.1 - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp hs_sq
    have hu_val : 2 * u.1 - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp hu_sq
    linarith

/-- Dropping the negative-derivative hypothesis destroys continuity of `hittingTimeMap` at
`tangentParabolaPath`: perturbations `(1 - η) * 4 t (1 - t)` converge uniformly to
`tangentParabolaPath` inside `unguardedThresholdCrossingSet`, yet their hitting time jumps from
`1/2` to `0`. -/
theorem not_continuousWithinAt_hittingTimeMap_unguarded :
    ¬ ContinuousWithinAt (hittingTimeMap 1 (fun _ : Fin 1 ↦ (1 : ℝ)))
      (unguardedThresholdCrossingSet 1 (fun _ : Fin 1 ↦ (1 : ℝ))) tangentParabolaPath := by
  intro hcont
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont (1 / 4) (by norm_num)
  set η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hη_lt_one : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let B := scaledParabolaPath (1 - η)
  have hB_lt_one : ∀ t : Set.Icc (0 : ℝ) 1, (B t).ofLp 0 < 1 := by
    intro t
    have harch_le : 4 * t.1 * (1 - t.1) ≤ 1 := by
      have hsq : 0 ≤ (2 * t.1 - 1) ^ 2 := sq_nonneg _
      linarith
    have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt_one
    have hle : (1 - η) * (4 * t.1 * (1 - t.1)) ≤ 1 - η :=
      mul_le_of_le_one_right h1η_pos.le harch_le
    rw [scaledParabolaPath_apply]
    linarith
  have hB_mem : B ∈ unguardedThresholdCrossingSet 1 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    refine ⟨zero_le_one, ?_, ?_, ?_⟩
    · intro k; fin_cases k; exact scaledParabolaPath_ac (1 - η)
    · intro k; fin_cases k; simp [B]
    · intro k; fin_cases k
      refine Set.encard_le_one_iff.mpr fun s _ hs _ ↦ ?_
      exact False.elim (ne_of_lt (hB_lt_one s) hs)
  have hdist_BA : dist B tangentParabolaPath < δ := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ hη_pos.le).mpr fun t ↦ ?_) hη_lt_δ
    have harch_le : |4 * t.1 * (1 - t.1)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) t.2.1) (sub_nonneg.mpr t.2.2))]
      have hsq : 0 ≤ (2 * t.1 - 1) ^ 2 := sq_nonneg _
      linarith
    have hsub_coord : ((B - tangentParabolaPath) t).ofLp 0 = -η * (4 * t.1 * (1 - t.1)) := by
      have heq : ((B - tangentParabolaPath) t).ofLp 0 =
          (B t).ofLp 0 - (tangentParabolaPath t).ofLp 0 := rfl
      rw [heq, scaledParabolaPath_apply, tangentParabolaPath_apply]
      ring
    have hpt : ‖(B - tangentParabolaPath) t‖ = |-η * (4 * t.1 * (1 - t.1))| := by
      rw [PiLp.norm_eq_sum (by norm_num)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        ENNReal.toReal_ofNat, Real.norm_eq_abs, hsub_coord]
      rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg _)]
    rw [hpt, abs_mul, abs_neg, abs_of_pos hη_pos]
    exact mul_le_of_le_one_right hη_pos.le harch_le
  have hout := hclose hB_mem hdist_BA
  have hB_hit : hittingTimeCoord 1 (fun _ : Fin 1 ↦ (1 : ℝ)) B 0 = 0 :=
    hittingTimeCoord_eq_zero_of_forall_ne fun t ↦ ne_of_lt (hB_lt_one t)
  have hA_hit : hittingTimeCoord 1 (fun _ : Fin 1 ↦ (1 : ℝ)) tangentParabolaPath 0 = 1 / 2 := by
    let tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have hroot : (tangentParabolaPath tHalf).ofLp 0 = 1 := by
      norm_num [tHalf]
    obtain ⟨-, -, -, henc⟩ := tangentParabolaPath_mem_unguardedThresholdCrossingSet
    exact hittingTimeCoord_eq_of_unique hroot fun s hs ↦
      (Set.encard_le_one_iff.mp (henc 0)) s tHalf hs hroot
  have hgap : (1 / 2 : ℝ) ≤
      dist (hittingTimeMap 1 (fun _ : Fin 1 ↦ (1 : ℝ)) B)
        (hittingTimeMap 1 (fun _ : Fin 1 ↦ (1 : ℝ)) tangentParabolaPath) := by
    have h0 : dist (hittingTimeMap 1 (fun _ : Fin 1 ↦ (1 : ℝ)) B 0)
        (hittingTimeMap 1 (fun _ : Fin 1 ↦ (1 : ℝ)) tangentParabolaPath 0) ≤
        dist (hittingTimeMap 1 (fun _ : Fin 1 ↦ (1 : ℝ)) B)
          (hittingTimeMap 1 (fun _ : Fin 1 ↦ (1 : ℝ)) tangentParabolaPath) :=
      dist_le_pi_dist _ _ 0
    have heval : dist (hittingTimeMap 1 (fun _ : Fin 1 ↦ (1 : ℝ)) B 0)
        (hittingTimeMap 1 (fun _ : Fin 1 ↦ (1 : ℝ)) tangentParabolaPath 0) = 1 / 2 := by
      simp only [hittingTimeMap_apply, hB_hit, hA_hit, Real.dist_eq]
      norm_num
    linarith
  linarith

/-- Consequently, `hittingTimeMap` fails to be continuous on `unguardedThresholdCrossingSet`. -/
theorem not_continuousOn_hittingTimeMap_unguarded :
    ¬ ContinuousOn (hittingTimeMap 1 (fun _ : Fin 1 ↦ (1 : ℝ)))
      (unguardedThresholdCrossingSet 1 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  exact fun h ↦ not_continuousWithinAt_hittingTimeMap_unguarded
    (h tangentParabolaPath tangentParabolaPath_mem_unguardedThresholdCrossingSet)

end BenchmarksAndSharpness

end Papers.arxiv_2604_22946
