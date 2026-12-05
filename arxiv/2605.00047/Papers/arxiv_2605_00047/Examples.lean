module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Jiménez-Fernández, Jesús
   Rodríguez-López, Aurora Sánchez-Martín-Orozco, Enrique A. Sánchez-Pérez, "A revised and
   extended version of McShane-Whitney extensions for fuzzy Lipschitz maps", arXiv:2605.00047
   (v1), https://arxiv.org/abs/2605.00047, DOI: https://doi.org/10.1016/j.fss.2025.109731.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00047.McShaneWhitneyExtension
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic

/-!
# Explicit McShane–Whitney Extension Formulas (Examples 7 and 8)

This module formalizes Examples 7 and 8 of `arXiv:2605.00047v1` (*A revised and
extended version of McShane-Whitney extensions for fuzzy Lipschitz maps*, *Fuzzy Sets and Systems*
529 (2026) 109731):

1. **Truncated metric fuzzy metric space (Example 7)**: $(X, M_k, \ast_{\mathrm{L}})$ given by
   $M_k(x, y, t) = 1 - \min\{d(x, y), k\} / h(t)$ for $t > 0$, together with the left-continuous
   Euclidean fuzzy metric space $(\mathbb{R}, N_E, \ast_{\mathrm{L}})$ given by
   $N_E(x, y, t) = 1 - \min\{|x - y|, 1\} / 2$, its right adjoint $\phi_E^*$, and the explicit
   McShane–Whitney convex-combination family
   $f_{\alpha(t)}(x, t) = \alpha(t) f^M(x, t) + (1 - \alpha(t)) f^W(x, t)$ with $Q(t) = K(t)/h(t)$.
2. **Stationary exponential fuzzy metric space (Example 8)**: $(X, M, \cdot)$ given by
   $M(x, y, t) = e^{-d(x, y)}$ for $t > 0$ under the product t-norm, the induced metric
   $1 - e^{-d(x, y)}$, and the explicit McShane–Whitney extension family.

## Main declarations

- `truncatedMetricFun`, `truncatedMetricSpace`
- `truncatedEuclidSpace`, `truncatedEuclidPhi`
- `isLeftContEuclideanFuzzyMetricSpace_truncatedEuclidSpace`
- `rightAdjoint_truncatedEuclidPhi_of_lt`, `rightAdjoint_truncatedEuclidPhi_of_ge`
- `isMetricStepAt_truncatedMetric`
- `example1_mcShaneWhitneyCombo_isFuzzyLipschitzWith`
- `expStationaryFun`, `expStationarySpace`
- `isMetricStepAt_expStationary`
- `example2_mcShaneWhitneyCombo_isFuzzyLipschitzWith`

## Source correspondence

- `arXiv:2605.00047`
  (`A_revised_and_extended_version_of_McShane-Whitney_extensions_for_fuzzy_Lipschitz_maps.tex`,
  lines 250–341: Examples 7 and 8).
-/

@[expose] public section

open scoped unitInterval ENNReal NNReal
open PaperLib FuzzyMetric

namespace Papers.arxiv_2605_00047

/-! ### Truncated Metric Fuzzy Metric Space and `(ℝ, N_E, *L)` (Example 7) -/

section Example1

variable {X : Type*} [MetricSpace X]

/-- Underlying function `M_k(x, y, t) = 1 - min(d(x, y), k) / h(t)` for `t > 0` (and `0` for
`t ≤ 0`) of the truncated metric fuzzy metric space (Example 7). -/
noncomputable def truncatedMetricFun (k : ℝ) (h : ℝ → ℝ) (x y : X) (t : ℝ) : unitInterval :=
  if ht : 0 < t ∧ 0 < k ∧ k < h t then
    ⟨1 - min (dist x y) k / h t, by
      rcases ht with ⟨_, hk, hh⟩
      have hmin0 : 0 ≤ min (dist x y) k := le_min dist_nonneg hk.le
      have hmink : min (dist x y) k ≤ k := min_le_right _ _
      have hht : 0 < h t := hk.trans hh
      have hdiv0 : 0 ≤ min (dist x y) k / h t := div_nonneg hmin0 hht.le
      have hdiv1 : min (dist x y) k / h t ≤ 1 := (div_le_one hht).mpr (hmink.trans hh.le)
      exact ⟨by linarith, by linarith⟩⟩
  else 0

@[simp]
lemma truncatedMetricFun_of_pos {k : ℝ} {h : ℝ → ℝ} (hk : 0 < k)
    (hh : ∀ t : ℝ, 0 < t → k < h t) (x y : X) {t : ℝ} (ht : 0 < t) :
    (truncatedMetricFun k h x y t : ℝ) = 1 - min (dist x y) k / h t := by
  have hcond : 0 < t ∧ 0 < k ∧ k < h t := ⟨ht, hk, hh t ht⟩
  simp [truncatedMetricFun, hcond]

private lemma min_dist_triangle (k : ℝ) (hk : 0 < k) (x y z : X) :
    min (dist x z) k ≤ min (dist x y) k + min (dist y z) k := by
  rcases le_total k (dist x y) with hxy | hxy
  · have h1 : min (dist x y) k = k := min_eq_right hxy
    have h2 : 0 ≤ min (dist y z) k := le_min dist_nonneg hk.le
    have h3 : min (dist x z) k ≤ k := min_le_right _ _
    linarith
  · rcases le_total k (dist y z) with hyz | hyz
    · have h1 : 0 ≤ min (dist x y) k := le_min dist_nonneg hk.le
      have h2 : min (dist y z) k = k := min_eq_right hyz
      have h3 : min (dist x z) k ≤ k := min_le_right _ _
      linarith
    · have h1 : min (dist x y) k = dist x y := min_eq_left hxy
      have h2 : min (dist y z) k = dist y z := min_eq_left hyz
      have h3 : min (dist x z) k ≤ dist x z := min_le_left _ _
      have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
      linarith

/-- `(X, M_k, *L)` is a fuzzy metric space under the Łukasiewicz t-norm whenever `k > 0` and
`h : (0, ∞) → (k, ∞)` is increasing and continuous (Gregori–Morillas–Sapena 2010, Example 6). -/
theorem isFuzzyMetricSpace_truncatedMetricFun {k : ℝ} {h : ℝ → ℝ} (hk : 0 < k)
    (hh : ∀ t : ℝ, 0 < t → k < h t) (hh_mono : MonotoneOn h (Set.Ioi 0))
    (hh_cont : ContinuousOn h (Set.Ioi 0)) :
    IsFuzzyMetricSpace (truncatedMetricFun (X := X) k h) TNorm.lukasiewicz := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ⟨fun h1 ↦ ?_, fun hxy t ht ↦ ?_⟩, fun x y t ↦ ?_,
    fun x y z t s ht hs ↦ ?_, fun x y ↦ ?_⟩
  · simp [truncatedMetricFun]
  · have heq1 := congrArg Subtype.val (h1 1 zero_lt_one)
    rw [truncatedMetricFun_of_pos hk hh x y zero_lt_one] at heq1
    have h1r : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1r] at heq1
    have hht : 0 < h 1 := hk.trans (hh 1 zero_lt_one)
    have hdiv : min (dist x y) k / h 1 = 0 := by linarith
    have hmin : min (dist x y) k = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hht.ne'
    rcases min_eq_iff.mp hmin with ⟨hd, _⟩ | ⟨hk0, _⟩
    · exact dist_eq_zero.mp hd
    · exact absurd hk0 hk.ne'
  · subst hxy
    apply Subtype.ext
    rw [truncatedMetricFun_of_pos hk hh x x ht]
    simp [dist_self, hk.le]
  · ext
    by_cases ht : 0 < t
    · simp [truncatedMetricFun_of_pos hk hh, ht, dist_comm]
    · have hnot : ¬(0 < t ∧ 0 < k ∧ k < h t) := fun h' ↦ ht h'.1
      simp [truncatedMetricFun, hnot]
  · rw [← Subtype.coe_le_coe]
    have hts : 0 < t + s := add_pos ht hs
    rw [TNorm.coe_lukasiewicz, max_le_iff]
    refine ⟨unitInterval.nonneg _, ?_⟩
    rw [truncatedMetricFun_of_pos hk hh x y ht, truncatedMetricFun_of_pos hk hh y z hs,
      truncatedMetricFun_of_pos hk hh x z hts]
    have hht : 0 < h t := hk.trans (hh t ht)
    have hhs : 0 < h s := hk.trans (hh s hs)
    have hhts : 0 < h (t + s) := hk.trans (hh (t + s) hts)
    have hle1 : h t ≤ h (t + s) := hh_mono ht hts (by linarith)
    have hle2 : h s ≤ h (t + s) := hh_mono hs hts (by linarith)
    have hmin_nonneg1 : 0 ≤ min (dist x y) k := le_min dist_nonneg hk.le
    have hmin_nonneg2 : 0 ≤ min (dist y z) k := le_min dist_nonneg hk.le
    have hdiv1 : min (dist x y) k / h (t + s) ≤ min (dist x y) k / h t :=
      div_le_div_of_nonneg_left hmin_nonneg1 hht hle1
    have hdiv2 : min (dist y z) k / h (t + s) ≤ min (dist y z) k / h s :=
      div_le_div_of_nonneg_left hmin_nonneg2 hhs hle2
    have htri := min_dist_triangle k hk x y z
    have hdiv3 : min (dist x z) k / h (t + s) ≤
        (min (dist x y) k + min (dist y z) k) / h (t + s) :=
      div_le_div_of_nonneg_right htri hhts.le
    have hadd_div : (min (dist x y) k + min (dist y z) k) / h (t + s) =
        min (dist x y) k / h (t + s) + min (dist y z) k / h (t + s) := add_div _ _ _
    linarith
  · have hcont : ContinuousOn (fun t : ℝ ↦ 1 - min (dist x y) k / h t) (Set.Ioi 0) :=
      continuousOn_const.sub
        (continuousOn_const.div hh_cont fun t ht ↦ (hk.trans (hh t ht)).ne')
    refine hcont.congr fun t ht ↦ ?_
    exact truncatedMetricFun_of_pos hk hh x y ht

/-- The truncated metric fuzzy metric space `(X, M_k, *L)` as a `FuzzyMetricSpace X`. -/
noncomputable def truncatedMetricSpace (k : ℝ) (h : ℝ → ℝ) (hk : 0 < k)
    (hh : ∀ t : ℝ, 0 < t → k < h t) (hh_mono : MonotoneOn h (Set.Ioi 0))
    (hh_cont : ContinuousOn h (Set.Ioi 0)) : FuzzyMetricSpace X :=
  FuzzyMetricSpace.ofIsFuzzyMetricSpace (truncatedMetricFun k h) TNorm.lukasiewicz
    (isFuzzyMetricSpace_truncatedMetricFun hk hh hh_mono hh_cont) TNorm.isContinuous_lukasiewicz

/-- The fuzzy metric space `(ℝ, N_E, *L)` with `N_E(x, y, t) = 1 - min(|x - y|, 1) / 2` for `t > 0`
(Example 7). -/
noncomputable def truncatedEuclidSpace : FuzzyMetricSpace ℝ :=
  truncatedMetricSpace (X := ℝ) 1 (fun _ ↦ 2) zero_lt_one (fun _ _ ↦ by norm_num)
    (fun _ _ _ _ _ ↦ le_rfl) continuousOn_const

@[simp]
lemma truncatedEuclidSpace_apply_of_pos (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    (truncatedEuclidSpace x y t : ℝ) = 1 - min |x - y| 1 / 2 := by
  simp only [truncatedEuclidSpace, truncatedMetricSpace,
    FuzzyMetricSpace.ofIsFuzzyMetricSpace_apply]
  rw [truncatedMetricFun_of_pos zero_lt_one (fun _ _ ↦ by norm_num) x y ht, Real.dist_eq]

/-- The radial function `φ_E(x) = min(x, 1) / 2` extended to `[0, ∞]` by `φ_E(∞) = 1 / 2`. -/
noncomputable def truncatedEuclidPhi (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (min x.toReal 1 / 2)

@[simp]
lemma truncatedEuclidPhi_top : truncatedEuclidPhi ⊤ = ENNReal.ofReal (1 / 2) := by
  simp [truncatedEuclidPhi]

@[simp]
lemma truncatedEuclidPhi_ofReal {r : ℝ} (hr : 0 ≤ r) :
    truncatedEuclidPhi (ENNReal.ofReal r) = ENNReal.ofReal (min r 1 / 2) := by
  simp [truncatedEuclidPhi, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- `(ℝ, N_E, *L)` is a left-continuous Euclidean fuzzy metric space with `φ_E(x) = min(x, 1) / 2`
and `g(t) = 1`. -/
theorem isLeftContEuclideanFuzzyMetricSpace_truncatedEuclidSpace :
    IsLeftContEuclideanFuzzyMetricSpace truncatedEuclidSpace truncatedEuclidPhi (fun _ ↦ 1) := by
  refine ⟨fun a b hab ↦ ?_, fun x hx ↦ ?_, fun r ↦ ?_, fun _ _ ↦ zero_lt_one, fun x y t ht ↦ ?_⟩
  · by_cases hb : b = ⊤
    · subst hb
      by_cases ha : a = ⊤
      · simp [ha]
      · simp only [truncatedEuclidPhi, ha, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right a.toReal 1])
    · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
      simp only [truncatedEuclidPhi, ha, hb, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      have hto : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb hab
      linarith [min_le_min_right (1 : ℝ) hto]
  · have hne : x ≠ 0 := hx.ne'
    by_cases htop : x = ⊤
    · subst htop
      refine le_antisymm ?_ ?_
      · refine sSup_le ?_
        rintro _ ⟨r, hr, rfl⟩
        by_cases hrtop : r = ⊤
        · exact absurd hrtop hr.ne
        · simp only [truncatedEuclidPhi, hrtop, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right r.toReal 1])
      · have h1_lt : (1 : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
        have h1_val : truncatedEuclidPhi 1 = ENNReal.ofReal (1 / 2) := by
          have h1_ne : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
          simp [truncatedEuclidPhi, h1_ne]
        rw [truncatedEuclidPhi_top, ← h1_val]
        exact le_sSup ⟨1, h1_lt, rfl⟩
    · lift x to ℝ≥0 using htop
      have hx_pos : (0 : ℝ) < x := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hx)
      refine le_antisymm ?_ ?_
      · refine sSup_le ?_
        rintro _ ⟨r, hr, rfl⟩
        have hr_ne : r ≠ ⊤ := ne_top_of_lt hr
        simp only [truncatedEuclidPhi, hr_ne, ENNReal.coe_ne_top, ↓reduceIte,
          ENNReal.coe_toReal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hto : r.toReal ≤ (x : ℝ) := by
          simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hr.le
        linarith [min_le_min_right (1 : ℝ) hto]
      · let u : ℕ → ℝ := fun n ↦ (x : ℝ) * (1 - 1 / ((n : ℝ) + 2))
        have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by
          have hpos : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
            have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr hn2
            linarith
          exact mul_nonneg hx_pos.le hpos
        have hu_lt : ∀ n : ℕ, u n < (x : ℝ) := fun n ↦ by
          have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith
        have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (min r 1 / 2)) :=
          ENNReal.continuous_ofReal.comp
            ((continuous_id.min continuous_const).div_const 2)
        have hu_tend : Filter.Tendsto u Filter.atTop (nhds (x : ℝ)) := by
          have hinv0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hinv :
              Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
            have hcomp := hinv0.comp (Filter.tendsto_add_atTop_nat 1)
            refine hcomp.congr fun n ↦ ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring
          have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2))
              Filter.atTop (nhds ((1 : ℝ) - 0)) :=
            tendsto_const_nhds.sub hinv
          rw [sub_zero] at hsub
          simpa [u] using Filter.Tendsto.const_mul (x : ℝ) hsub
        have hlim := hcont.continuousAt.tendsto.comp hu_tend
        have heq : truncatedEuclidPhi (x : ℝ≥0∞) = ENNReal.ofReal (min (x : ℝ) 1 / 2) := by
          simp [truncatedEuclidPhi]
        rw [heq]
        refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds
          (Filter.Eventually.of_forall fun n ↦ ?_)
        let r' : ℝ≥0 := ⟨u n, hu_nonneg n⟩
        have hr'_lt : (r' : ℝ≥0∞) < (x : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (hu_lt n)
        have hce_r' : truncatedEuclidPhi (r' : ℝ≥0∞) = ENNReal.ofReal (min (u n) 1 / 2) := by
          simp [truncatedEuclidPhi]
          rfl
        dsimp only [Function.comp_apply]
        rw [← hce_r']
        exact le_sSup ⟨(r' : ℝ≥0∞), hr'_lt, rfl⟩
  · simp [truncatedEuclidPhi, ENNReal.coe_ne_top]
  · rw [truncatedEuclidSpace_apply_of_pos x y ht, truncatedEuclidPhi_ofReal (abs_nonneg _)]
    have hnonneg : 0 ≤ min |x - y| 1 / 2 := by positivity
    rw [ENNReal.toReal_ofReal hnonneg]
    ring

/-- Explicit formula for `φ_E^*(y)` when `y < 1 / 2`: `φ_E^*(y) = 2 * y` (Example 7). -/
theorem rightAdjoint_truncatedEuclidPhi_of_lt {y : ℝ≥0∞} (hy : y < ENNReal.ofReal (1 / 2)) :
    rightAdjoint truncatedEuclidPhi y = ENNReal.ofReal (2 * y.toReal) := by
  have hy_top : y ≠ ⊤ := ne_top_of_lt hy
  have hy_real : y.toReal < 1 / 2 := by
    have h := (ENNReal.toReal_lt_toReal hy_top ENNReal.ofReal_ne_top).mpr hy
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hy_nonneg : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  rw [rightAdjoint_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro z hz
    rw [Set.mem_ofPred_eq] at hz
    have hz_top : z ≠ ⊤ := by
      intro htop
      subst htop
      rw [truncatedEuclidPhi_top] at hz
      exact not_lt.mpr hz hy
    simp only [truncatedEuclidPhi, hz_top, ↓reduceIte] at hz
    have hle_real : min z.toReal 1 / 2 ≤ y.toReal := by
      have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hy_top).mpr hz
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hz_lt1 : z.toReal < 1 := by
      by_contra hge
      push Not at hge
      rw [min_eq_right hge] at hle_real
      linarith
    rw [min_eq_left hz_lt1.le] at hle_real
    have hz_le2y : z.toReal ≤ 2 * y.toReal := by linarith
    calc
      z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal hz_top).symm
      _ ≤ ENNReal.ofReal (2 * y.toReal) := ENNReal.ofReal_le_ofReal hz_le2y
  · refine le_sSup ?_
    rw [Set.mem_ofPred_eq, truncatedEuclidPhi_ofReal (by linarith)]
    have h2y_lt1 : 2 * y.toReal < 1 := by linarith
    rw [min_eq_left h2y_lt1.le]
    have hdiv : 2 * y.toReal / 2 = y.toReal := by ring
    rw [hdiv, ENNReal.ofReal_toReal hy_top]

/-- Explicit formula for `φ_E^*(y)` when `1 / 2 ≤ y`: `φ_E^*(y) = +∞` (Example 7). -/
theorem rightAdjoint_truncatedEuclidPhi_of_ge {y : ℝ≥0∞} (hy : ENNReal.ofReal (1 / 2) ≤ y) :
    rightAdjoint truncatedEuclidPhi y = ⊤ := by
  rw [rightAdjoint_def]
  refine top_le_iff.mp (le_sSup ?_)
  rw [Set.mem_ofPred_eq, truncatedEuclidPhi_top]
  exact hy

/-- In Example 7, when `0 < K(t) < 1 / 2` and `h(t) > k > 0`, the step radius equals
`2 * (K(t) / h(t)) * min(d(x, y), k)`. -/
lemma stepRadius_truncatedMetric {k : ℝ} {h : ℝ → ℝ} (hk : 0 < k)
    (hh : ∀ t : ℝ, 0 < t → k < h t) (hh_mono : MonotoneOn h (Set.Ioi 0))
    (hh_cont : ContinuousOn h (Set.Ioi 0)) {K : ℝ → ℝ}
    (hK : ∀ t : ℝ, 0 < t → 0 < K t ∧ K t < 1 / 2) (x y : X) {t : ℝ} (ht : 0 < t) :
    stepRadius (truncatedMetricSpace k h hk hh hh_mono hh_cont) truncatedEuclidPhi
      (fun _ ↦ 1) K x y t = 2 * (K t / h t) * min (dist x y) k := by
  rw [stepRadius_def]
  have hM : ((truncatedMetricSpace k h hk hh hh_mono hh_cont) x y t : ℝ) =
      1 - min (dist x y) k / h t := by
    simp only [truncatedMetricSpace, FuzzyMetricSpace.ofIsFuzzyMetricSpace_apply]
    exact truncatedMetricFun_of_pos hk hh x y ht
  rw [hM]
  have hsub : 1 - (1 - min (dist x y) k / h t) = min (dist x y) k / h t := by ring
  rw [hsub, div_one]
  rcases hK t ht with ⟨hK0, hKhalf⟩
  have hht : 0 < h t := hk.trans (hh t ht)
  have hmin0 : 0 ≤ min (dist x y) k := le_min dist_nonneg hk.le
  have hmink : min (dist x y) k ≤ k := min_le_right _ _
  have hfrac_le1 : min (dist x y) k / h t ≤ 1 := (div_le_one hht).mpr (hmink.trans (hh t ht).le)
  have harg_nonneg : 0 ≤ K t * (min (dist x y) k / h t) :=
    mul_nonneg hK0.le (div_nonneg hmin0 hht.le)
  have harg_lt : K t * (min (dist x y) k / h t) < 1 / 2 := by
    calc
      K t * (min (dist x y) k / h t) ≤ K t * 1 :=
        mul_le_mul_of_nonneg_left hfrac_le1 hK0.le
      _ = K t := mul_one _
      _ < 1 / 2 := hKhalf
  have harg_enn : ENNReal.ofReal (K t * (min (dist x y) k / h t)) < ENNReal.ofReal (1 / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr harg_lt
  rw [rightAdjoint_truncatedEuclidPhi_of_lt harg_enn,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal harg_nonneg]
  ring

/-- In Example 7, `stepRadius` is a genuine metric on `X` at every `t > 0` when `0 < K(t) < 1/2`. -/
theorem isMetricStepAt_truncatedMetric {k : ℝ} {h : ℝ → ℝ} (hk : 0 < k)
    (hh : ∀ t : ℝ, 0 < t → k < h t) (hh_mono : MonotoneOn h (Set.Ioi 0))
    (hh_cont : ContinuousOn h (Set.Ioi 0)) {K : ℝ → ℝ}
    (hK : ∀ t : ℝ, 0 < t → 0 < K t ∧ K t < 1 / 2) {t : ℝ} (ht : 0 < t) :
    IsMetricStepAt (truncatedMetricSpace (X := X) k h hk hh hh_mono hh_cont) truncatedEuclidPhi
      (fun _ ↦ 1) K t := by
  rcases hK t ht with ⟨hK0, hKhalf⟩
  have hht : 0 < h t := hk.trans (hh t ht)
  have hQ_pos : 0 < 2 * (K t / h t) := by positivity
  refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩
  · have hM : ((truncatedMetricSpace k h hk hh hh_mono hh_cont) x y t : ℝ) =
        1 - min (dist x y) k / h t := by
      simp only [truncatedMetricSpace, FuzzyMetricSpace.ofIsFuzzyMetricSpace_apply]
      exact truncatedMetricFun_of_pos hk hh x y ht
    rw [hM]
    have hsub : 1 - (1 - min (dist x y) k / h t) = min (dist x y) k / h t := by ring
    rw [hsub, div_one]
    have hmin0 : 0 ≤ min (dist x y) k := le_min dist_nonneg hk.le
    have hmink : min (dist x y) k ≤ k := min_le_right _ _
    have hfrac_le1 : min (dist x y) k / h t ≤ 1 := (div_le_one hht).mpr (hmink.trans (hh t ht).le)
    have harg_lt : K t * (min (dist x y) k / h t) < 1 / 2 := by
      calc
        K t * (min (dist x y) k / h t) ≤ K t * 1 :=
          mul_le_mul_of_nonneg_left hfrac_le1 hK0.le
        _ = K t := mul_one _
        _ < 1 / 2 := hKhalf
    have harg_enn : ENNReal.ofReal (K t * (min (dist x y) k / h t)) < ENNReal.ofReal (1 / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr harg_lt
    rw [rightAdjoint_truncatedEuclidPhi_of_lt harg_enn]
    exact ENNReal.ofReal_ne_top
  · rw [stepRadius_truncatedMetric hk hh hh_mono hh_cont hK x z ht,
      stepRadius_truncatedMetric hk hh hh_mono hh_cont hK x y ht,
      stepRadius_truncatedMetric hk hh hh_mono hh_cont hK y z ht]
    have htri := min_dist_triangle k hk x y z
    nlinarith
  · rw [stepRadius_truncatedMetric hk hh hh_mono hh_cont hK x y ht]
    constructor
    · intro h0
      have hmin : min (dist x y) k = 0 := (mul_eq_zero.mp h0).resolve_left hQ_pos.ne'
      rcases min_eq_iff.mp hmin with ⟨hd, _⟩ | ⟨hk0, _⟩
      · exact dist_eq_zero.mp hd
      · exact absurd hk0 hk.ne'
    · rintro rfl
      simp [dist_self, hk.le]

/-- **Example 7**: for `Q(t) = K(t) / h(t)` with `0 < K(t) < 1 / 2`,
the convex-combination family
`f_{α(t)}(x, t) = α(t) sup_{s ∈ S} {f(s, t) - 2 Q(t) min(d(s, x), k)} +`
`(1 - α(t)) inf_{s ∈ S} {f(s, t) + 2 Q(t) min(d(s, x), k)}`
extends `f` on `S × (0, ∞)` and is fuzzy Lipschitz on `X × (0, ∞)` with dilation `K(t)`. -/
theorem example1_mcShaneWhitneyCombo_isFuzzyLipschitzWith {k : ℝ} {h : ℝ → ℝ} (hk : 0 < k)
    (hh : ∀ t : ℝ, 0 < t → k < h t) (hh_mono : MonotoneOn h (Set.Ioi 0))
    (hh_cont : ContinuousOn h (Set.Ioi 0)) {S : Set X} (hS : S.Nonempty)
    {f : S → ℝ → ℝ} {K : ℝ → ℝ} (hK : ∀ t : ℝ, 0 < t → 0 < K t ∧ K t < 1 / 2)
    (hf : IsFuzzyLipschitzWith (truncatedMetricSpace k h hk hh hh_mono hh_cont)
      truncatedEuclidSpace S f K) {α : ℝ → ℝ} (hα : ∀ t : ℝ, 0 < t → α t ∈ Set.Icc (0 : ℝ) 1) :
    let Q : ℝ → ℝ := fun t ↦ K t / h t
    let fExt : X → ℝ → ℝ := fun x t ↦
      α t * (⨆ s : S, (f s t - 2 * Q t * min (dist s.1 x) k)) +
        (1 - α t) * (⨅ s : S, (f s t + 2 * Q t * min (dist s.1 x) k))
    (∀ x : S, ∀ t : ℝ, 0 < t → fExt x.1 t = f x t) ∧
      IsFuzzyLipschitzWith (truncatedMetricSpace k h hk hh hh_mono hh_cont)
        truncatedEuclidSpace Set.univ (fun x : Set.univ ↦ fExt x.1) K := by
  intro Q fExt
  have hN := isLeftContEuclideanFuzzyMetricSpace_truncatedEuclidSpace
  have hρ : ∀ t : ℝ, 0 < t →
      IsPseudoMetricStepAt (truncatedMetricSpace k h hk hh hh_mono hh_cont)
        truncatedEuclidPhi (fun _ ↦ 1) K t :=
    fun t ht ↦
      (isMetricStepAt_truncatedMetric (X := X) hk hh hh_mono hh_cont hK ht).isPseudoMetricStepAt
  have heq_combo : ∀ x : X, ∀ t : ℝ, 0 < t →
      fExt x t = mcShaneWhitneyCombo (truncatedMetricSpace k h hk hh hh_mono hh_cont)
        truncatedEuclidPhi (fun _ ↦ 1) K S f α x t := by
    intro x t ht
    rw [mcShaneWhitneyCombo_def, mcShaneExt_def, whitneyExt_def]
    dsimp only [fExt, Q]
    congr 1
    · congr 1
      refine iSup_congr fun s ↦ ?_
      rw [stepRadius_truncatedMetric hk hh hh_mono hh_cont hK x s.1 ht, dist_comm]
    · congr 1
      refine iInf_congr fun s ↦ ?_
      rw [stepRadius_truncatedMetric hk hh hh_mono hh_cont hK x s.1 ht, dist_comm]
  refine ⟨fun x t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [heq_combo x.1 t ht]
    exact mcShaneWhitneyCombo_apply_of_mem hN α ht (hf t ht).2 (hρ t ht) x
  · refine ⟨(hf t ht).1, fun x y ↦ ?_⟩
    dsimp only
    rw [heq_combo x.1 t ht, heq_combo y.1 t ht]
    exact (mcShaneWhitneyCombo_isFuzzyLipschitzWith hN hS hα hf hρ t ht).2 x y

end Example1

/-! ### Stationary Exponential Fuzzy Metric Space `(X, e^{-d}, ·)` (Example 8) -/

section Example2

variable {X : Type*} [MetricSpace X]

/-- Underlying function `M(x, y, t) = exp(-d(x, y))` for `t > 0` (and `0` for `t ≤ 0`) of the
stationary exponential fuzzy metric space (Example 8). -/
noncomputable def expStationaryFun (x y : X) (t : ℝ) : unitInterval :=
  if 0 < t then
    ⟨Real.exp (-dist x y), Real.exp_nonneg _,
      Real.exp_le_one_iff.mpr (by linarith [dist_nonneg (x := x) (y := y)])⟩
  else 0

@[simp]
lemma expStationaryFun_of_pos (x y : X) {t : ℝ} (ht : 0 < t) :
    (expStationaryFun x y t : ℝ) = Real.exp (-dist x y) := by
  simp [expStationaryFun, ht]

/-- `(X, e^{-d}, ·)` is a stationary fuzzy metric space under the product t-norm. -/
theorem isFuzzyMetricSpace_expStationaryFun :
    IsFuzzyMetricSpace (expStationaryFun (X := X)) TNorm.product := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ⟨fun h1 ↦ ?_, fun hxy t ht ↦ ?_⟩, fun x y t ↦ ?_,
    fun x y z t s ht hs ↦ ?_, fun x y ↦ ?_⟩
  · simp [expStationaryFun]
  · have heq1 := congrArg Subtype.val (h1 1 zero_lt_one)
    rw [expStationaryFun_of_pos x y zero_lt_one] at heq1
    have h1r : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1r, Real.exp_eq_one_iff] at heq1
    have hd : dist x y = 0 := by linarith
    exact dist_eq_zero.mp hd
  · subst hxy
    apply Subtype.ext
    rw [expStationaryFun_of_pos x x ht]
    simp [dist_self]
  · ext
    by_cases ht : 0 < t
    · simp [expStationaryFun_of_pos, ht, dist_comm]
    · simp [expStationaryFun, ht]
  · rw [← Subtype.coe_le_coe]
    have hts : 0 < t + s := add_pos ht hs
    rw [TNorm.coe_product, expStationaryFun_of_pos x y ht, expStationaryFun_of_pos y z hs,
      expStationaryFun_of_pos x z hts, ← Real.exp_add, Real.exp_le_exp]
    have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
    linarith
  · refine (continuousOn_const (c := Real.exp (-dist x y))).congr fun t (ht : 0 < t) ↦ ?_
    exact expStationaryFun_of_pos x y ht

/-- The stationary exponential fuzzy metric space `(X, e^{-d}, ·)` as a `FuzzyMetricSpace X`. -/
noncomputable def expStationarySpace : FuzzyMetricSpace X :=
  FuzzyMetricSpace.ofIsFuzzyMetricSpace expStationaryFun TNorm.product
    isFuzzyMetricSpace_expStationaryFun TNorm.isContinuous_product

/-- Triangle inequality for the induced metric `1 - exp(-d(x, y))`
(Gregori–Morillas–Sapena 2010, Proposition 5). -/
lemma oneSubExp_triangle (x y z : X) :
    1 - Real.exp (-dist x z) ≤ (1 - Real.exp (-dist x y)) + (1 - Real.exp (-dist y z)) := by
  have hu : Real.exp (-dist x y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [dist_nonneg (x := x) (y := y)])
  have hv : Real.exp (-dist y z) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [dist_nonneg (x := y) (y := z)])
  have hprod : 0 ≤ (1 - Real.exp (-dist x y)) * (1 - Real.exp (-dist y z)) :=
    mul_nonneg (by linarith) (by linarith)
  have hexp : Real.exp (-dist x y) * Real.exp (-dist y z) ≤ Real.exp (-dist x z) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [dist_triangle x y z]
  nlinarith

/-- In Example 8, when `0 < K(t) < 1 / 2`, the step radius equals
`2 * K(t) * (1 - exp(-d(x, y)))`. -/
lemma stepRadius_expStationary {K : ℝ → ℝ} (hK : ∀ t : ℝ, 0 < t → 0 < K t ∧ K t < 1 / 2)
    (x y : X) {t : ℝ} (ht : 0 < t) :
    stepRadius expStationarySpace truncatedEuclidPhi (fun _ ↦ 1) K x y t =
      2 * K t * (1 - Real.exp (-dist x y)) := by
  rw [stepRadius_def]
  have hM : (expStationarySpace x y t : ℝ) = Real.exp (-dist x y) := by
    simp only [expStationarySpace, FuzzyMetricSpace.ofIsFuzzyMetricSpace_apply]
    exact expStationaryFun_of_pos x y ht
  rw [hM, div_one]
  rcases hK t ht with ⟨hK0, hKhalf⟩
  have hexp_pos : 0 < Real.exp (-dist x y) := Real.exp_pos _
  have hexp_le1 : Real.exp (-dist x y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [dist_nonneg (x := x) (y := y)])
  have harg_nonneg : 0 ≤ K t * (1 - Real.exp (-dist x y)) :=
    mul_nonneg hK0.le (by linarith)
  have harg_lt : K t * (1 - Real.exp (-dist x y)) < 1 / 2 := by
    nlinarith
  have harg_enn : ENNReal.ofReal (K t * (1 - Real.exp (-dist x y))) < ENNReal.ofReal (1 / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr harg_lt
  rw [rightAdjoint_truncatedEuclidPhi_of_lt harg_enn,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal harg_nonneg]
  ring

/-- In Example 8, `stepRadius` is a genuine metric on `X` at every `t > 0` when `0 < K(t) < 1/2`. -/
theorem isMetricStepAt_expStationary {K : ℝ → ℝ} (hK : ∀ t : ℝ, 0 < t → 0 < K t ∧ K t < 1 / 2)
    {t : ℝ} (ht : 0 < t) :
    IsMetricStepAt (expStationarySpace (X := X)) truncatedEuclidPhi (fun _ ↦ 1) K t := by
  rcases hK t ht with ⟨hK0, hKhalf⟩
  have h2K_pos : 0 < 2 * K t := by positivity
  refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩
  · have hM : (expStationarySpace x y t : ℝ) = Real.exp (-dist x y) := by
      simp only [expStationarySpace, FuzzyMetricSpace.ofIsFuzzyMetricSpace_apply]
      exact expStationaryFun_of_pos x y ht
    rw [hM, div_one]
    have hexp_pos : 0 < Real.exp (-dist x y) := Real.exp_pos _
    have hexp_le1 : Real.exp (-dist x y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [dist_nonneg (x := x) (y := y)])
    have harg_lt : K t * (1 - Real.exp (-dist x y)) < 1 / 2 := by nlinarith
    have harg_enn : ENNReal.ofReal (K t * (1 - Real.exp (-dist x y))) < ENNReal.ofReal (1 / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr harg_lt
    rw [rightAdjoint_truncatedEuclidPhi_of_lt harg_enn]
    exact ENNReal.ofReal_ne_top
  · rw [stepRadius_expStationary hK x z ht, stepRadius_expStationary hK x y ht,
      stepRadius_expStationary hK y z ht]
    have htri := oneSubExp_triangle x y z
    nlinarith
  · rw [stepRadius_expStationary hK x y ht]
    constructor
    · intro h0
      have hsub : 1 - Real.exp (-dist x y) = 0 := (mul_eq_zero.mp h0).resolve_left h2K_pos.ne'
      have hexp : Real.exp (-dist x y) = 1 := by linarith
      rw [Real.exp_eq_one_iff] at hexp
      have hd : dist x y = 0 := by linarith
      exact dist_eq_zero.mp hd
    · rintro rfl
      simp [dist_self]

/-- **Example 8**: for `0 < K(t) < 1 / 2`, the convex-combination
family
`f_{α(t)}(x, t) = α(t) sup_{s ∈ S} {f(s, t) - 2 K(t) (1 - e^{-d(s, x)})} +`
`(1 - α(t)) inf_{s ∈ S} {f(s, t) + 2 K(t) (1 - e^{-d(s, x)})}`
extends `f` on `S × (0, ∞)` and is fuzzy Lipschitz on `X × (0, ∞)` with dilation `K(t)`. -/
theorem example2_mcShaneWhitneyCombo_isFuzzyLipschitzWith {S : Set X} (hS : S.Nonempty)
    {f : S → ℝ → ℝ} {K : ℝ → ℝ} (hK : ∀ t : ℝ, 0 < t → 0 < K t ∧ K t < 1 / 2)
    (hf : IsFuzzyLipschitzWith expStationarySpace truncatedEuclidSpace S f K) {α : ℝ → ℝ}
    (hα : ∀ t : ℝ, 0 < t → α t ∈ Set.Icc (0 : ℝ) 1) :
    let fExt : X → ℝ → ℝ := fun x t ↦
      α t * (⨆ s : S, (f s t - 2 * K t * (1 - Real.exp (-dist s.1 x)))) +
        (1 - α t) * (⨅ s : S, (f s t + 2 * K t * (1 - Real.exp (-dist s.1 x))))
    (∀ x : S, ∀ t : ℝ, 0 < t → fExt x.1 t = f x t) ∧
      IsFuzzyLipschitzWith expStationarySpace truncatedEuclidSpace Set.univ
        (fun x : Set.univ ↦ fExt x.1) K := by
  intro fExt
  have hN := isLeftContEuclideanFuzzyMetricSpace_truncatedEuclidSpace
  have hρ : ∀ t : ℝ, 0 < t →
      IsPseudoMetricStepAt (expStationarySpace (X := X)) truncatedEuclidPhi (fun _ ↦ 1) K t :=
    fun t ht ↦ (isMetricStepAt_expStationary hK ht).isPseudoMetricStepAt
  have heq_combo : ∀ x : X, ∀ t : ℝ, 0 < t →
      fExt x t = mcShaneWhitneyCombo expStationarySpace truncatedEuclidPhi
        (fun _ ↦ 1) K S f α x t := by
    intro x t ht
    rw [mcShaneWhitneyCombo_def, mcShaneExt_def, whitneyExt_def]
    dsimp only [fExt]
    congr 1
    · congr 1
      refine iSup_congr fun s ↦ ?_
      rw [stepRadius_expStationary hK x s.1 ht, dist_comm]
    · congr 1
      refine iInf_congr fun s ↦ ?_
      rw [stepRadius_expStationary hK x s.1 ht, dist_comm]
  refine ⟨fun x t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [heq_combo x.1 t ht]
    exact mcShaneWhitneyCombo_apply_of_mem hN α ht (hf t ht).2 (hρ t ht) x
  · refine ⟨(hf t ht).1, fun x y ↦ ?_⟩
    dsimp only
    rw [heq_combo x.1 t ht, heq_combo y.1 t ht]
    exact (mcShaneWhitneyCombo_isFuzzyLipschitzWith hN hS hα hf hρ t ht).2 x y

end Example2

end Papers.arxiv_2605_00047
