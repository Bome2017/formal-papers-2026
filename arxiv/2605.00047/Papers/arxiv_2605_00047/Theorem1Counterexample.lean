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

public import Papers.arxiv_2605_00047.EuclideanFuzzyMetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Counterexample to Unguarded Theorem 1

This module constructs an explicit counterexample (`counterexample_theorem_1`) demonstrating that
the unguarded statement of Theorem 1 in `arXiv:2605.00047v1` does not hold
without subadditivity or chain-domination on `S`:

1. Ambient fuzzy metric space `ceFuzzySpace` on `[0, 1]` with Łukasiewicz t-norm and
   $M(x, y, t) = 1 - |x - y| / 2$ for $t > 0$.
2. Target left-continuous Euclidean fuzzy metric space `ceTargetSpace` on `ℝ` with Łukasiewicz
   t-norm, $\phi(r) = \frac{1}{2}\sqrt{\min(r, 1)}$ on $[0, \infty)$, $\phi(\infty) = \frac{1}{2}$,
   and $g(t) = \frac{1}{2}$.
3. Boundary map `ceMap` on $S = \{0, 1\} \subseteq [0, 1]$ with $f(0, t) = 0$ and
   $f(1, t) = \frac{1}{4}$, which is fuzzy Lipschitz with $K(t) = \frac{1}{4}$ and satisfies
   $\frac{K(t)}{g(t)}(1 - M(x, y, t)) < \phi(\infty)$ everywhere on $[0, 1]$, yet admits no
   fuzzy Lipschitz extension to $[0, 1] \times (0, \infty)$ for any positive dilation function.

## Main declarations

- `Papers.arxiv_2605_00047.ceFuzzySpace`
- `Papers.arxiv_2605_00047.ceTargetSpace`
- `Papers.arxiv_2605_00047.cePhi`
- `Papers.arxiv_2605_00047.ceSub`
- `Papers.arxiv_2605_00047.ceMap`
- `Papers.arxiv_2605_00047.counterexample_theorem_1`

## Source correspondence

- `arXiv:2605.00047`
  `A_revised_and_extended_version_of_McShane-Whitney_extensions_for_fuzzy_Lipschitz_maps.tex`
  (`arXiv:2605.00047v1`):
  - Theorem (`\label{mainth}`, lines 175–227): `counterexample_theorem_1` witnesses the
    necessity of subadditivity / chain-domination in Theorem `\label{mainth}`.

## Formalization Notes

- Theorem (`\label{mainth}`, lines 175–183): `counterexample_theorem_1` shows that a fuzzy
  Lipschitz map into a left-continuous Euclidean fuzzy metric space satisfying
  $\frac{K(t)}{g(t)}(1 - M(x, y, t)) < \phi(+\infty)$ on all of $X \times X \times (0, +\infty)$
  can fail to admit any fuzzy Lipschitz extension to $X \times (0, +\infty)$ when
  $\rho_t = \phi^*\!\left(\frac{K(t)}{g(t)}(1 - M(\cdot, \cdot, t))\right)$ is not subadditive.
-/

@[expose] public section

namespace Papers.arxiv_2605_00047

open scoped ENNReal NNReal
open PaperLib FuzzyMetric

section Counterexample

/-- Ambient compact interval `[0, 1] ⊆ ℝ` for the counterexample to unguarded Theorem 1. -/
abbrev UnitIcc := Set.Icc (0 : ℝ) 1

/-- Stationary fuzzy metric `M(x, y, t) = 1 - |x - y| / 2` (for `t > 0`) on `[0, 1]`. -/
noncomputable def ceFuzzyFun (x y : UnitIcc) (t : ℝ) : unitInterval :=
  if 0 < t then
    ⟨1 - |x.1 - y.1| / 2, by
      have h0 : 0 ≤ |x.1 - y.1| := abs_nonneg _
      have h1 : |x.1 - y.1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
      constructor <;> linarith⟩
  else 0

/-- `ceFuzzyFun` forms a George–Veeramani fuzzy metric space under `TNorm.lukasiewicz`. -/
theorem isFuzzyMetricSpace_ceFuzzyFun :
    IsFuzzyMetricSpace ceFuzzyFun TNorm.lukasiewicz := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩, fun x y t ↦ ?_,
    fun x y z t s ht hs ↦ ?_, fun x y ↦ ?_⟩
  · simp [ceFuzzyFun]
  · have h1 := congrArg Subtype.val (h 1 zero_lt_one)
    simp only [ceFuzzyFun, zero_lt_one, ↓reduceIte] at h1
    change 1 - |x.1 - y.1| / 2 = 1 at h1
    have habs : |x.1 - y.1| = 0 := by linarith
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp habs))
  · subst h
    apply Subtype.ext
    simp [ceFuzzyFun, ht]
  · by_cases ht : 0 < t
    · apply Subtype.ext
      simp [ceFuzzyFun, ht, abs_sub_comm]
    · simp [ceFuzzyFun, ht]
  · rw [← Subtype.coe_le_coe]
    simp only [ceFuzzyFun, ht, hs, add_pos ht hs, ↓reduceIte, TNorm.coe_lukasiewicz]
    have htri : |x.1 - z.1| ≤ |x.1 - y.1| + |y.1 - z.1| := abs_sub_le _ _ _
    have h1 : |x.1 - z.1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [x.2.1, x.2.2, z.2.1, z.2.2]
    exact max_le (by linarith) (by linarith)
  · refine (continuousOn_const (c := (1 - |x.1 - y.1| / 2 : ℝ))).congr
      fun t (ht : 0 < t) ↦ ?_
    simp [ceFuzzyFun, ht]

/-- Bundled fuzzy metric space on `[0, 1]` for the counterexample to Theorem 1. -/
noncomputable def ceFuzzySpace : FuzzyMetricSpace UnitIcc :=
  FuzzyMetricSpace.ofIsFuzzyMetricSpace ceFuzzyFun TNorm.lukasiewicz
    isFuzzyMetricSpace_ceFuzzyFun TNorm.isContinuous_lukasiewicz

/-- Target fuzzy metric `N(u, v, t) = 1 - sqrt(min(|u - v|, 1)) / 4` (for `t > 0`) on `ℝ`. -/
noncomputable def ceTargetFun (u v : ℝ) (t : ℝ) : unitInterval :=
  if 0 < t then
    ⟨1 - Real.sqrt (min |u - v| 1) / 4, by
      have h0 : 0 ≤ Real.sqrt (min |u - v| 1) := Real.sqrt_nonneg _
      have hle1 : min |u - v| 1 ≤ 1 := min_le_right |u - v| 1
      have h1 : Real.sqrt (min |u - v| 1) ≤ 1 := (Real.sqrt_le_sqrt hle1).trans_eq Real.sqrt_one
      constructor <;> linarith⟩
  else 0

private lemma sqrt_min_sub_triangle (u v w : ℝ) :
    Real.sqrt (min |u - w| 1) ≤ Real.sqrt (min |u - v| 1) + Real.sqrt (min |v - w| 1) := by
  have hmin : min |u - w| 1 ≤ min |u - v| 1 + min |v - w| 1 := by
    have htri : |u - w| ≤ |u - v| + |v - w| := abs_sub_le _ _ _
    have h0a : 0 ≤ min |u - v| 1 := le_min (abs_nonneg _) zero_le_one
    have h0b : 0 ≤ min |v - w| 1 := le_min (abs_nonneg _) zero_le_one
    rcases le_total |u - v| 1 with ha | ha <;> rcases le_total |v - w| 1 with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
      exact (min_le_left _ _).trans htri
    · rw [min_eq_right hb]
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right ha]
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right ha, min_eq_right hb]
      exact (min_le_right _ _).trans (by norm_num)
  have hsq : Real.sqrt (min |u - w| 1) ^ 2 ≤
      (Real.sqrt (min |u - v| 1) + Real.sqrt (min |v - w| 1)) ^ 2 := by
    rw [Real.sq_sqrt (le_min (abs_nonneg _) zero_le_one), add_sq,
      Real.sq_sqrt (le_min (abs_nonneg _) zero_le_one),
      Real.sq_sqrt (le_min (abs_nonneg _) zero_le_one)]
    have hprod : 0 ≤ 2 * Real.sqrt (min |u - v| 1) * Real.sqrt (min |v - w| 1) := by
      positivity
    linarith
  nlinarith [Real.sqrt_nonneg (min |u - w| 1),
    Real.sqrt_nonneg (min |u - v| 1), Real.sqrt_nonneg (min |v - w| 1)]

/-- `ceTargetFun` forms a George–Veeramani fuzzy metric space under `TNorm.lukasiewicz`. -/
theorem isFuzzyMetricSpace_ceTargetFun :
    IsFuzzyMetricSpace ceTargetFun TNorm.lukasiewicz := by
  refine ⟨fun u v ↦ ?_, fun u v ↦ ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩, fun u v t ↦ ?_,
    fun u v w t s ht hs ↦ ?_, fun u v ↦ ?_⟩
  · simp [ceTargetFun]
  · have h1 := congrArg Subtype.val (h 1 zero_lt_one)
    simp only [ceTargetFun, zero_lt_one, ↓reduceIte] at h1
    change 1 - Real.sqrt (min |u - v| 1) / 4 = 1 at h1
    have hsqrt : Real.sqrt (min |u - v| 1) = 0 := by linarith
    have hmin0 : min |u - v| 1 = 0 :=
      (Real.sqrt_eq_zero (le_min (abs_nonneg _) zero_le_one)).mp hsqrt
    have habs0 : |u - v| = 0 := by
      rcases min_eq_iff.mp hmin0 with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact h0
      · norm_num at h0
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  · subst h
    apply Subtype.ext
    simp [ceTargetFun, ht]
  · by_cases ht : 0 < t
    · apply Subtype.ext
      simp [ceTargetFun, ht, abs_sub_comm]
    · simp [ceTargetFun, ht]
  · rw [← Subtype.coe_le_coe]
    simp only [ceTargetFun, ht, hs, add_pos ht hs, ↓reduceIte, TNorm.coe_lukasiewicz]
    have htri := sqrt_min_sub_triangle u v w
    have hle1 : min |u - w| 1 ≤ 1 := min_le_right |u - w| 1
    have h1 : Real.sqrt (min |u - w| 1) ≤ 1 := (Real.sqrt_le_sqrt hle1).trans_eq Real.sqrt_one
    exact max_le (by linarith) (by linarith)
  · refine (continuousOn_const (c := (1 - Real.sqrt (min |u - v| 1) / 4 : ℝ))).congr
      fun t (ht : 0 < t) ↦ ?_
    simp [ceTargetFun, ht]

/-- Bundled target fuzzy metric space on `ℝ` for the counterexample to Theorem 1. -/
noncomputable def ceTargetSpace : FuzzyMetricSpace ℝ :=
  FuzzyMetricSpace.ofIsFuzzyMetricSpace ceTargetFun TNorm.lukasiewicz
    isFuzzyMetricSpace_ceTargetFun TNorm.isContinuous_lukasiewicz

/-- Left-continuous profile `φ_ce(r) = sqrt(min(r, 1)) / 2` on `[0, ∞)` with `φ_ce(∞) = 1 / 2`. -/
noncomputable def cePhi (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (Real.sqrt (min x.toReal 1) / 2)

/-- `(ceTargetSpace, cePhi, fun _ ↦ 1 / 2)` is a left-continuous Euclidean fuzzy metric space. -/
theorem isLeftContEuclideanFuzzyMetricSpace_ceTargetSpace :
    IsLeftContEuclideanFuzzyMetricSpace ceTargetSpace cePhi (fun _ ↦ 1 / 2) := by
  refine ⟨fun x y hxy ↦ ?_, fun x hx ↦ ?_, fun r ↦ ?_, fun _ _ ↦ by norm_num, fun u v t ht ↦ ?_⟩
  · dsimp only [cePhi]
    by_cases hx : x = ⊤
    · subst hx
      rw [top_le_iff.mp hxy]
    · by_cases hy : y = ⊤
      · simp only [hx, hy, ↓reduceIte]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle1 : min x.toReal 1 ≤ 1 := min_le_right x.toReal 1
        have h1 : Real.sqrt (min x.toReal 1) ≤ 1 := (Real.sqrt_le_sqrt hle1).trans_eq Real.sqrt_one
        linarith
      · simp only [hx, hy, ↓reduceIte]
        refine ENNReal.ofReal_le_ofReal ?_
        have htr : x.toReal ≤ y.toReal := ENNReal.toReal_mono hy hxy
        have hsq : Real.sqrt (min x.toReal 1) ≤ Real.sqrt (min y.toReal 1) :=
          Real.sqrt_le_sqrt (min_le_min_right 1 htr)
        linarith
  · refine le_antisymm (sSup_le fun _ ⟨z, hz, hze⟩ ↦ hze ▸ ?_) ?_
    · have hz_top : z ≠ ⊤ := hz.ne_top
      dsimp only [cePhi]
      simp only [hz_top, ↓reduceIte]
      by_cases hx_top : x = ⊤
      · simp only [hx_top, ↓reduceIte]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle1 : min z.toReal 1 ≤ 1 := min_le_right z.toReal 1
        have h1 : Real.sqrt (min z.toReal 1) ≤ 1 := (Real.sqrt_le_sqrt hle1).trans_eq Real.sqrt_one
        linarith
      · simp only [hx_top, ↓reduceIte]
        refine ENNReal.ofReal_le_ofReal ?_
        have htr : z.toReal ≤ x.toReal := ENNReal.toReal_mono hx_top hz.le
        exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (min_le_min_right 1 htr)) zero_le_two
    · by_cases hx_top : x = ⊤
      · subst hx_top
        have hmem : cePhi 1 ∈ cePhi '' Set.Iio ⊤ := ⟨1, ENNReal.coe_lt_top, rfl⟩
        have h1 : cePhi 1 = cePhi ⊤ := by simp [cePhi]
        exact h1 ▸ le_sSup hmem
      · lift x to ℝ≥0 using hx_top
        have hx_pos : (0 : ℝ) < x := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hx)
        let u : ℕ → ℝ := fun n ↦ (x : ℝ) * (1 - 1 / ((n : ℝ) + 2))
        have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by
          have h1 : 1 / ((n : ℝ) + 2) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact mul_nonneg x.2 (sub_nonneg.mpr h1)
        have hu_lt : ∀ n : ℕ, u n < (x : ℝ) := fun n ↦ by
          have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith
        have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (Real.sqrt (min r 1) / 2)) :=
          ENNReal.continuous_ofReal.comp
            ((Real.continuous_sqrt.comp (continuous_id.min continuous_const)).div_const 2)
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
        have heq : cePhi (x : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (min (x : ℝ) 1) / 2) := by
          simp [cePhi]
        rw [heq]
        refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds
          (Filter.Eventually.of_forall fun n ↦ ?_)
        let r' : ℝ≥0 := ⟨u n, hu_nonneg n⟩
        have hr'_lt : (r' : ℝ≥0∞) < (x : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (hu_lt n)
        have hce_r' : cePhi (r' : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (min (u n) 1) / 2) := by
          simp [cePhi]
          rfl
        dsimp only [Function.comp_apply]
        rw [← hce_r']
        exact le_sSup ⟨(r' : ℝ≥0∞), hr'_lt, rfl⟩
  · simp [cePhi]
  · simp only [ceTargetSpace, FuzzyMetricSpace.ofIsFuzzyMetricSpace_apply, ceTargetFun, ht,
      ↓reduceIte, cePhi, ENNReal.ofReal_ne_top]
    have hnonneg : 0 ≤ Real.sqrt (min (ENNReal.ofReal |u - v|).toReal 1) / 2 := by positivity
    rw [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofReal (abs_nonneg _)]
    ring

/-- Two-point subset `S = {0, 1} ⊆ [0, 1]`. -/
def ceSub : Set UnitIcc :=
  {⟨0, ⟨le_rfl, zero_le_one⟩⟩, ⟨1, ⟨zero_le_one, le_rfl⟩⟩}

/-- Boundary map `f(0, t) = 0`, `f(1, t) = 1 / 4` on `{0, 1} × (0, ∞)`. -/
noncomputable def ceMap (x : ceSub) (_t : ℝ) : ℝ :=
  if x.1.1 = 0 then 0 else 1 / 4

/-- `ceMap` is fuzzy Lipschitz on `ceSub × (0, ∞)` with dilation `K(t) = 1 / 4`. -/
theorem ceMap_isFuzzyLipschitzWith :
    IsFuzzyLipschitzWith ceFuzzySpace ceTargetSpace ceSub ceMap (fun _ ↦ 1 / 4) := by
  intro t ht
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  simp only [ceTargetSpace, ceFuzzySpace, FuzzyMetricSpace.ofIsFuzzyMetricSpace_apply,
    ceTargetFun, ceFuzzyFun, ht, ↓reduceIte]
  have hx := x.2
  have hy := y.2
  simp only [ceSub, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
  · simp [ceMap, hx0, hy0]
  · have hx' : x.1.1 = 0 := congrArg Subtype.val hx0
    have hy' : y.1.1 = 1 := congrArg Subtype.val hy1
    simp only [ceMap, hx', hy', ↓reduceIte, one_ne_zero]
    norm_num [show min |(0 : ℝ) - 1 / 4| 1 = 1 / 4 by norm_num,
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · have hx' : x.1.1 = 1 := congrArg Subtype.val hx1
    have hy' : y.1.1 = 0 := congrArg Subtype.val hy0
    simp only [ceMap, hx', hy', ↓reduceIte, one_ne_zero]
    norm_num [show min |(1 / 4 : ℝ) - 0| 1 = 1 / 4 by norm_num,
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · simp [ceMap, hx1, hy1]

/-- The strict bound `(K(t) / g(t)) * (1 - M(x, y, t)) < φ_ce(∞)` holds for all `x, y ∈ [0, 1]`
and `t > 0`. -/
theorem ceMap_strict_lt_phi_top :
    ∀ t : ℝ, 0 < t → ∀ x y : UnitIcc,
      ENNReal.ofReal ((1 / 4) / (1 / 2 : ℝ) * (1 - (ceFuzzySpace x y t : ℝ))) < cePhi ⊤ := by
  intro t ht x y
  simp only [ceFuzzySpace, FuzzyMetricSpace.ofIsFuzzyMetricSpace_apply, ceFuzzyFun, ht,
    ↓reduceIte, cePhi]
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
  have h1 : |x.1 - y.1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  linarith

/-- **Counterexample to unguarded Theorem 1**: `ceMap` is fuzzy Lipschitz on
`ceSub` with `K(t) = 1 / 4` and satisfies `(K(t) / g(t)) * (1 - M(x, y, t)) < φ_ce(∞)`
everywhere on `[0, 1]`, yet admits no fuzzy Lipschitz extension to `[0, 1] × (0, ∞)` (for any
positive dilation function). -/
theorem counterexample_theorem_1 :
    ¬ ∃ fExt : UnitIcc → ℝ → ℝ,
      (∀ x : ceSub, ∀ t : ℝ, 0 < t → fExt x.1 t = ceMap x t) ∧
      IsFuzzyLipschitz ceFuzzySpace ceTargetSpace Set.univ (fun x t ↦ fExt x.1 t) := by
  rintro ⟨fExt, hext, hlip⟩
  obtain ⟨K', hK'_pos, hK'⟩ := hlip 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * K' + 1) (16 * K' ^ 2 + 1))
  have hn_pos : (0 : ℝ) < n := by
    linarith [le_max_left (2 * K' + 1) (16 * K' ^ 2 + 1)]
  have hn_gt1 : 2 * K' + 1 < n := (le_max_left _ _).trans_lt hn
  have hn_gt2 : 16 * K' ^ 2 + 1 < n := (le_max_right _ _).trans_lt hn
  let pt : ℕ → UnitIcc := fun i ↦
    ⟨min ((i : ℝ) / n) 1, ⟨le_min (div_nonneg (Nat.cast_nonneg i) hn_pos.le) zero_le_one,
      min_le_right _ _⟩⟩
  have hstep : ∀ i : ℕ, i < n →
      |fExt (pt i) 1 - fExt (pt (i + 1)) 1| ≤ 4 * K' ^ 2 / (n : ℝ) ^ 2 := by
    intro i hi
    have hi_le : (i : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hi.le)
    have hi1_le : ((i + 1 : ℕ) : ℝ) / n ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hi))
    have hpt_diff : |(pt i).1 - (pt (i + 1)).1| = 1 / (n : ℝ) := by
      have h0 : (pt i).1 = (i : ℝ) / n := min_eq_left hi_le
      have h1 : (pt (i + 1)).1 = ((i + 1 : ℕ) : ℝ) / n := min_eq_left hi1_le
      rw [h0, h1, Nat.cast_add, Nat.cast_one]
      have hsub : (i : ℝ) / n - ((i : ℝ) + 1) / n = - (1 / (n : ℝ)) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (div_nonneg zero_le_one hn_pos.le)]
    have hlip_i := hK' ⟨pt i, trivial⟩ ⟨pt (i + 1), trivial⟩
    simp only [ceTargetSpace, ceFuzzySpace, FuzzyMetricSpace.ofIsFuzzyMetricSpace_apply,
      ceTargetFun, ceFuzzyFun, zero_lt_one, ↓reduceIte, hpt_diff] at hlip_i
    have hsqrt_le : Real.sqrt (min |fExt (pt i) 1 - fExt (pt (i + 1)) 1| 1) ≤ 2 * K' / n := by
      have hdiv : Real.sqrt (min |fExt (pt i) 1 - fExt (pt (i + 1)) 1| 1) / 4 ≤
          K' * (1 / (n : ℝ) / 2) := by linarith
      linarith [show 4 * (K' * (1 / (n : ℝ) / 2)) = 2 * K' / n by ring]
    have hlt1 : Real.sqrt (min |fExt (pt i) 1 - fExt (pt (i + 1)) 1| 1) < 1 := by
      refine hsqrt_le.trans_lt ?_
      rw [div_lt_one hn_pos]
      linarith
    have hdiff_lt1 : |fExt (pt i) 1 - fExt (pt (i + 1)) 1| < 1 := by
      by_contra! hge
      have hmin1 : min |fExt (pt i) 1 - fExt (pt (i + 1)) 1| 1 = 1 := min_eq_right hge
      rw [hmin1, Real.sqrt_one] at hlt1
      exact lt_irrefl 1 hlt1
    have hmin_eq : min |fExt (pt i) 1 - fExt (pt (i + 1)) 1| 1 =
        |fExt (pt i) 1 - fExt (pt (i + 1)) 1| := min_eq_left hdiff_lt1.le
    rw [hmin_eq] at hsqrt_le
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (abs_nonneg _)] at hsq
    calc
      |fExt (pt i) 1 - fExt (pt (i + 1)) 1| ≤ (2 * K' / (n : ℝ)) ^ 2 := hsq
      _ = 4 * K' ^ 2 / (n : ℝ) ^ 2 := by ring
  have htele : ∀ m : ℕ, m ≤ n →
      |fExt (pt 0) 1 - fExt (pt m) 1| ≤ (m : ℝ) * (4 * K' ^ 2 / (n : ℝ) ^ 2) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := hm
      have htri : |fExt (pt 0) 1 - fExt (pt (m + 1)) 1| ≤
          |fExt (pt 0) 1 - fExt (pt m) 1| + |fExt (pt m) 1 - fExt (pt (m + 1)) 1| :=
        abs_sub_le _ _ _
      have h1 := ih hm_lt.le
      have h2 := hstep m hm_lt
      push_cast
      linarith
  have h0_eq : pt 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
    ext; simp [pt]
  have hn_eq : pt n = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
    ext
    simp only [pt, div_self hn_pos.ne', min_self]
  have hf0 : fExt (pt 0) 1 = 0 := by
    rw [h0_eq, hext ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, Or.inl rfl⟩ 1 zero_lt_one]
    simp [ceMap]
  have hfn : fExt (pt n) 1 = 1 / 4 := by
    rw [hn_eq, hext ⟨⟨1, ⟨zero_le_one, le_rfl⟩⟩, Or.inr rfl⟩ 1 zero_lt_one]
    simp [ceMap]
  have hbound := htele n le_rfl
  rw [hf0, hfn] at hbound
  norm_num at hbound
  have hfinal : (n : ℝ) * (4 * K' ^ 2 / (n : ℝ) ^ 2) = 4 * K' ^ 2 / n := by
    field_simp [hn_pos.ne']
  rw [hfinal, le_div_iff₀ hn_pos] at hbound
  linarith

end Counterexample

end Papers.arxiv_2605_00047
