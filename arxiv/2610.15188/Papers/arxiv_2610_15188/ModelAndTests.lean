module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashun Jin, Zheng Tracy Ke, Jingming Wang,
   "Applications of Royen's Gaussian Correlation Inequality in high-dimensional testing",
   arXiv:2610.15188, https://arxiv.org/abs/2610.15188. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianComparison.Slepian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Rare/Weak Gaussian Testing Model, Test Statistics, and Symmetric Convex Rejection Complements

This module sets up the statistical model, test statistics, null cumulative distribution
functions, threshold calibrations, variance normalizations, and symmetric convex sets from
Sections 1--3 of Jin, Ke, and Wang, *Applications of Royen's Gaussian Correlation Inequality
in high-dimensional testing* (`arXiv:2610.15188`).

## Main declarations

- `Papers.arxiv_2610_15188.rareWeakSparsity`,
  `Papers.arxiv_2610_15188.rareWeakAmplitude`,
  `Papers.arxiv_2610_15188.rareWeakCoordLaw`,
  `Papers.arxiv_2610_15188.rareWeakDetectionBoundary`,
  `Papers.arxiv_2610_15188.rareWeakMomentBoundary`:
  rare/weak calibration and asymptotic detection boundaries.
- `Papers.arxiv_2610_15188.twoSidedMaxStat`,
  `Papers.arxiv_2610_15188.oneSidedMaxStat`,
  `Papers.arxiv_2610_15188.sumStat`,
  `Papers.arxiv_2610_15188.quadStat`,
  `Papers.arxiv_2610_15188.hybridReject`,
  `Papers.arxiv_2610_15188.hybridRejectLe`:
  two-sided max, one-sided max, linear sum, quadratic moment, and hybrid test statistics.
- `Papers.arxiv_2610_15188.twoSidedMaxCdf`,
  `Papers.arxiv_2610_15188.oneSidedMaxCdf`,
  `Papers.arxiv_2610_15188.twoSidedThreshold`,
  `Papers.arxiv_2610_15188.hybridVarSum`,
  `Papers.arxiv_2610_15188.hybridVarQuad`:
  null CDFs, two-sided quantile threshold, and hybrid variance normalizations.
- `Papers.arxiv_2610_15188.twoSidedSlabSet`,
  `Papers.arxiv_2610_15188.sumSlabSet`,
  `Papers.arxiv_2610_15188.quadBallSet`:
  measurable, closed, convex, origin-symmetric acceptance regions and boundary-nullity lemmas.

## Source correspondence

- `GCI_arXiv.tex` (`arXiv:2610.15188`), Sections 1--3:
  - Equations (`\ref{model1c}`)--(`\ref{model1d}`): `rareWeakSparsity`, `rareWeakAmplitude`,
    `rareWeakCoordLaw`, `isProbabilityMeasure_rareWeakCoordLaw`, `rareWeakDetectionBoundary`,
    `rareWeakMomentBoundary`.
  - Equations (`\ref{max-test}`)--(`\ref{moment-test}`) and Section 1 one-sided/hybrid tests:
    `twoSidedMaxStat`, `oneSidedMaxStat`, `sumStat`, `quadStat`, `hybridReject`,
    `hybridRejectLe`.
  - Section 2 (`\ref{MTT1}`)--(`\ref{Definetn}`): `twoSidedMaxCdf`, `twoSidedMaxCdf_one_eq_pow`,
    `twoSidedThreshold`, `gaussianReal_abs_le_twoSidedThreshold`, `twoSidedThreshold_unique`.
  - Section 2 hybrid test (`A`, `B`, `C`, `\ref{hybrid-threshold}`): `twoSidedSlabSet`,
    `sumSlabSet`, `quadBallSet`, `hybridVarSum`, `hybridVarQuad`, `one_le_hybridVarQuad`.
  - Section 2 one-sided test (`F_n^*(x; \Sigma)`): `oneSidedMaxCdf`, `oneSidedMaxCdf_one_eq_pow`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_15188

/-! ### 1. Rare/Weak Model and Detection Boundaries -/

section RareWeakModel

/-- Rare/weak sparsity calibration `n ^ (-β)`. -/
def rareWeakSparsity (β : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-β)

/-- Definitional unfolding of `rareWeakSparsity`. -/
theorem rareWeakSparsity_def (β : ℝ) (n : ℕ) :
    rareWeakSparsity β n = (n : ℝ) ^ (-β) :=
  rfl

/-- `rareWeakSparsity` is always nonnegative. -/
theorem rareWeakSparsity_nonneg (β : ℝ) (n : ℕ) : 0 ≤ rareWeakSparsity β n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- `rareWeakSparsity` is positive for `1 ≤ n`. -/
theorem rareWeakSparsity_pos (β : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < rareWeakSparsity β n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

/-- `rareWeakSparsity` is at most `1` for `1 ≤ n` and `0 ≤ β`. -/
theorem rareWeakSparsity_le_one {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    rareWeakSparsity β n ≤ 1 := by
  rw [rareWeakSparsity_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr hβ)

/-- `rareWeakSparsity` is strictly less than `1` for `2 ≤ n` and `0 < β`. -/
theorem rareWeakSparsity_lt_one {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n) :
    rareWeakSparsity β n < 1 := by
  rw [rareWeakSparsity_def]
  exact Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (by omega : 1 < n)) (neg_lt_zero.mpr hβ)

/-- Rare/weak amplitude calibration: `n ^ r` when `β < 1 / 2` and `√(2 * r * log n)` otherwise. -/
def rareWeakAmplitude (β r : ℝ) (n : ℕ) : ℝ :=
  if β < 1 / 2 then (n : ℝ) ^ r else Real.sqrt (2 * r * Real.log n)

/-- Definitional unfolding of `rareWeakAmplitude`. -/
theorem rareWeakAmplitude_def (β r : ℝ) (n : ℕ) :
    rareWeakAmplitude β r n =
      if β < 1 / 2 then (n : ℝ) ^ r else Real.sqrt (2 * r * Real.log n) :=
  rfl

/-- `rareWeakAmplitude` in the dense regime `β < 1 / 2`. -/
theorem rareWeakAmplitude_of_lt {β : ℝ} (hβ : β < 1 / 2) (r : ℝ) (n : ℕ) :
    rareWeakAmplitude β r n = (n : ℝ) ^ r :=
  ite_eq_left hβ

/-- `rareWeakAmplitude` in the sparse regime `1 / 2 ≤ β`. -/
theorem rareWeakAmplitude_of_ge {β : ℝ} (hβ : 1 / 2 ≤ β) (r : ℝ) (n : ℕ) :
    rareWeakAmplitude β r n = Real.sqrt (2 * r * Real.log n) :=
  ite_eq_right (not_lt.mpr hβ)

/-- `rareWeakAmplitude` is always nonnegative. -/
theorem rareWeakAmplitude_nonneg (β r : ℝ) (n : ℕ) : 0 ≤ rareWeakAmplitude β r n := by
  rw [rareWeakAmplitude_def]
  split_ifs
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · exact Real.sqrt_nonneg _

/-- `rareWeakAmplitude` is positive for `2 ≤ n` and `0 < r`. -/
theorem rareWeakAmplitude_pos (β : ℝ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    0 < rareWeakAmplitude β r n := by
  rw [rareWeakAmplitude_def]
  split_ifs
  · exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  · have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact Real.sqrt_pos.mpr (by positivity)

/-- Three-point mixture law of each coordinate mean in the rare/weak model. -/
def rareWeakCoordLaw (a ε τ : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 - a) * ε) • Measure.dirac τ +
    ENNReal.ofReal (a * ε) • Measure.dirac (-τ) +
    ENNReal.ofReal (1 - ε) • Measure.dirac 0

/-- Definitional unfolding of `rareWeakCoordLaw`. -/
theorem rareWeakCoordLaw_def (a ε τ : ℝ) :
    rareWeakCoordLaw a ε τ =
      ENNReal.ofReal ((1 - a) * ε) • Measure.dirac τ +
        ENNReal.ofReal (a * ε) • Measure.dirac (-τ) +
        ENNReal.ofReal (1 - ε) • Measure.dirac 0 :=
  rfl

/-- Evaluation of `rareWeakCoordLaw` on an arbitrary set `s : Set ℝ`. -/
@[simp, grind =]
theorem rareWeakCoordLaw_apply (a ε τ : ℝ) (s : Set ℝ) :
    rareWeakCoordLaw a ε τ s =
      ENNReal.ofReal ((1 - a) * ε) * s.indicator 1 τ +
        ENNReal.ofReal (a * ε) * s.indicator 1 (-τ) +
        ENNReal.ofReal (1 - ε) * s.indicator 1 0 := by
  simp [rareWeakCoordLaw_def, Measure.dirac_apply]

/-- For `a ∈ [0, 1]` and `ε ∈ [0, 1]`, `rareWeakCoordLaw a ε τ` is a probability measure. -/
theorem isProbabilityMeasure_rareWeakCoordLaw {a ε : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hε : ε ∈ Set.Icc 0 1) (τ : ℝ) :
    IsProbabilityMeasure (rareWeakCoordLaw a ε τ) := by
  refine ⟨?_⟩
  have h1 : 0 ≤ (1 - a) * ε := mul_nonneg (sub_nonneg.mpr ha.2) hε.1
  have h2 : 0 ≤ a * ε := mul_nonneg ha.1 hε.1
  have h3 : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  rw [rareWeakCoordLaw_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]
  have hsum : (1 - a) * ε + a * ε + (1 - ε) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- In the sparse regime `1 / 2 < β < 1`, the Ingster--Donoho--Jin detection boundary. -/
def rareWeakDetectionBoundary (β : ℝ) : ℝ :=
  if β ≤ 3 / 4 then β - 1 / 2 else (1 - Real.sqrt (1 - β)) ^ 2

/-- Definitional unfolding of `rareWeakDetectionBoundary`. -/
theorem rareWeakDetectionBoundary_def (β : ℝ) :
    rareWeakDetectionBoundary β =
      if β ≤ 3 / 4 then β - 1 / 2 else (1 - Real.sqrt (1 - β)) ^ 2 :=
  rfl

/-- `rareWeakDetectionBoundary` when `β ≤ 3 / 4`. -/
theorem rareWeakDetectionBoundary_of_le {β : ℝ} (hβ : β ≤ 3 / 4) :
    rareWeakDetectionBoundary β = β - 1 / 2 :=
  ite_eq_left hβ

/-- `rareWeakDetectionBoundary` when `3 / 4 < β`. -/
theorem rareWeakDetectionBoundary_of_gt {β : ℝ} (hβ : 3 / 4 < β) :
    rareWeakDetectionBoundary β = (1 - Real.sqrt (1 - β)) ^ 2 :=
  ite_eq_right (not_le.mpr hβ)

/-- `rareWeakDetectionBoundary` is strictly positive for `1 / 2 < β < 1`. -/
theorem rareWeakDetectionBoundary_pos {β : ℝ} (hβ0 : 1 / 2 < β) (hβ1 : β < 1) :
    0 < rareWeakDetectionBoundary β := by
  rw [rareWeakDetectionBoundary_def]
  split_ifs
  · linarith
  · have hlt : Real.sqrt (1 - β) < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
    exact sq_pos_of_pos (sub_pos.mpr hlt)

/-- Moment-based detection boundary `ρ*_a(β)` in the dense regime. -/
def rareWeakMomentBoundary (a β : ℝ) : ℝ :=
  if a = 1 / 2 then (β - 1 / 2) / 2 else β - 1 / 2

/-- Definitional unfolding of `rareWeakMomentBoundary`. -/
theorem rareWeakMomentBoundary_def (a β : ℝ) :
    rareWeakMomentBoundary a β = if a = 1 / 2 then (β - 1 / 2) / 2 else β - 1 / 2 :=
  rfl

/-- `rareWeakMomentBoundary` in the symmetric mixture case `a = 1 / 2`. -/
theorem rareWeakMomentBoundary_half (β : ℝ) :
    rareWeakMomentBoundary (1 / 2) β = (β - 1 / 2) / 2 :=
  ite_eq_left rfl

/-- `rareWeakMomentBoundary` in the asymmetric case `a ≠ 1 / 2`. -/
theorem rareWeakMomentBoundary_of_ne {a : ℝ} (ha : a ≠ 1 / 2) (β : ℝ) :
    rareWeakMomentBoundary a β = β - 1 / 2 :=
  ite_eq_right ha

end RareWeakModel

/-! ### 2. Test Statistics and Hybrid Rejection Rules -/

section TestStatistics

/-- Two-sided max-type test statistic `max_i |x_i|`, defined via `⨆ i, |x i|` (`0` when `n = 0`). -/
def twoSidedMaxStat {n : ℕ} (x : Fin n → ℝ) : ℝ := ⨆ i : Fin n, |x i|

/-- Definitional unfolding of `twoSidedMaxStat`. -/
theorem twoSidedMaxStat_def {n : ℕ} (x : Fin n → ℝ) :
    twoSidedMaxStat x = ⨆ i : Fin n, |x i| :=
  rfl

/-- For `n = 0`, `twoSidedMaxStat` vanishes. -/
@[simp]
theorem twoSidedMaxStat_zero (x : Fin 0 → ℝ) : twoSidedMaxStat x = 0 := by
  rw [twoSidedMaxStat_def, iSup, Set.range_eq_empty, Real.sSup_empty]

/-- For `1 ≤ n`, `twoSidedMaxStat` equals `Finset.univ.sup'` of `|x i|`. -/
theorem twoSidedMaxStat_eq_sup' {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    twoSidedMaxStat x =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦ |x i|) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [twoSidedMaxStat_def]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦
      le_ciSup (f := fun j ↦ |x j|) (Set.finite_range _).bddAbove i

/-- `twoSidedMaxStat` is always nonnegative. -/
theorem twoSidedMaxStat_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ twoSidedMaxStat x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [twoSidedMaxStat_eq_sup' hn]
    exact (abs_nonneg (x ⟨0, hn⟩)).trans (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ _))

/-- Each coordinate's absolute value is bounded above by `twoSidedMaxStat`. -/
theorem le_twoSidedMaxStat {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ twoSidedMaxStat x := by
  have : Nonempty (Fin n) := ⟨i⟩
  rw [twoSidedMaxStat_def]
  exact le_ciSup (f := fun j ↦ |x j|) (Set.finite_range _).bddAbove i

/-- For `1 ≤ n`, `twoSidedMaxStat x ≤ t` iff every coordinate satisfies `|x i| ≤ t`. -/
theorem twoSidedMaxStat_le_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    twoSidedMaxStat x ≤ t ↔ ∀ i : Fin n, |x i| ≤ t := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [twoSidedMaxStat_def]
  exact ciSup_le_iff (f := fun j ↦ |x j|) (Set.finite_range _).bddAbove

/-- For `0 ≤ t`, `twoSidedMaxStat x ≤ t` iff every coordinate satisfies `|x i| ≤ t` (any `n`). -/
theorem twoSidedMaxStat_le_iff_of_nonneg {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    twoSidedMaxStat x ≤ t ↔ ∀ i : Fin n, |x i| ≤ t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ht]
  · exact twoSidedMaxStat_le_iff hn x t

/-- For `1 ≤ n`, `t < twoSidedMaxStat x` iff some coordinate satisfies `t < |x i|`. -/
theorem lt_twoSidedMaxStat_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    t < twoSidedMaxStat x ↔ ∃ i : Fin n, t < |x i| := by
  simpa only [not_le, not_forall] using (twoSidedMaxStat_le_iff hn x t).not

/-- For `0 ≤ t`, `t < twoSidedMaxStat x` iff some coordinate satisfies `t < |x i|` (any `n`). -/
theorem lt_twoSidedMaxStat_iff_of_nonneg {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t < twoSidedMaxStat x ↔ ∃ i : Fin n, t < |x i| := by
  simpa only [not_le, not_forall] using (twoSidedMaxStat_le_iff_of_nonneg x ht).not

/-- For `1 ≤ n`, `twoSidedMaxStat x` is attained at some coordinate `i`. -/
theorem exists_eq_twoSidedMaxStat {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∃ i : Fin n, twoSidedMaxStat x = |x i| := by
  rw [twoSidedMaxStat_eq_sup' hn]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun i ↦ |x i|)
  exact ⟨i, hi⟩

/-- `twoSidedMaxStat` is invariant under negation. -/
@[simp]
theorem twoSidedMaxStat_neg {n : ℕ} (x : Fin n → ℝ) :
    twoSidedMaxStat (-x) = twoSidedMaxStat x := by
  simp [twoSidedMaxStat_def]

/-- Scaling homogeneity of `twoSidedMaxStat`. -/
theorem twoSidedMaxStat_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    twoSidedMaxStat (c • x) = |c| * twoSidedMaxStat x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine le_antisymm ?_ ?_
    · rw [twoSidedMaxStat_le_iff hn]
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (le_twoSidedMaxStat x i) (abs_nonneg c)
    · obtain ⟨i, hi⟩ := exists_eq_twoSidedMaxStat hn x
      rw [hi]
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using le_twoSidedMaxStat (c • x) i

/-- Subadditivity of `twoSidedMaxStat`. -/
theorem twoSidedMaxStat_add_le {n : ℕ} (x y : Fin n → ℝ) :
    twoSidedMaxStat (x + y) ≤ twoSidedMaxStat x + twoSidedMaxStat y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [twoSidedMaxStat_le_iff hn]
    intro i
    exact (abs_add_le (x i) (y i)).trans
      (add_le_add (le_twoSidedMaxStat x i) (le_twoSidedMaxStat y i))

/-- `twoSidedMaxStat` is continuous. -/
@[fun_prop]
theorem continuous_twoSidedMaxStat {n : ℕ} : Continuous (twoSidedMaxStat (n := n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [show twoSidedMaxStat (n := 0) = fun _ ↦ 0 from funext twoSidedMaxStat_zero] using
      continuous_const
  · let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
    have heq : (twoSidedMaxStat (n := n)) = fun x ↦
        Finset.univ.sup' hne (fun i ↦ |x i|) := funext (twoSidedMaxStat_eq_sup' hn)
    rw [heq]
    exact Continuous.finset_sup'_apply hne fun i _ ↦ (continuous_apply i).abs

/-- `twoSidedMaxStat` is measurable. -/
@[fun_prop]
theorem measurable_twoSidedMaxStat {n : ℕ} : Measurable (twoSidedMaxStat (n := n)) :=
  continuous_twoSidedMaxStat.measurable

/-- One-sided max-type test statistic `max_i x_i`, defined via `⨆ i, x i` (`0` when `n = 0`). -/
def oneSidedMaxStat {n : ℕ} (x : Fin n → ℝ) : ℝ := ⨆ i : Fin n, x i

/-- Definitional unfolding of `oneSidedMaxStat`. -/
theorem oneSidedMaxStat_def {n : ℕ} (x : Fin n → ℝ) :
    oneSidedMaxStat x = ⨆ i : Fin n, x i :=
  rfl

/-- For `n = 0`, `oneSidedMaxStat` vanishes. -/
@[simp]
theorem oneSidedMaxStat_zero (x : Fin 0 → ℝ) : oneSidedMaxStat x = 0 := by
  rw [oneSidedMaxStat_def, iSup, Set.range_eq_empty, Real.sSup_empty]

/-- For `1 ≤ n`, `oneSidedMaxStat` equals `Finset.univ.sup'` of `x i`. -/
theorem oneSidedMaxStat_eq_sup' {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    oneSidedMaxStat x =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [oneSidedMaxStat_def]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ Finset.le_sup' x (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ le_ciSup (f := x) (Set.finite_range _).bddAbove i

/-- Each coordinate is bounded above by `oneSidedMaxStat`. -/
theorem le_oneSidedMaxStat {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    x i ≤ oneSidedMaxStat x := by
  have : Nonempty (Fin n) := ⟨i⟩
  rw [oneSidedMaxStat_def]
  exact le_ciSup (f := x) (Set.finite_range _).bddAbove i

/-- For `1 ≤ n`, `oneSidedMaxStat x ≤ t` iff every coordinate satisfies `x i ≤ t`. -/
theorem oneSidedMaxStat_le_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    oneSidedMaxStat x ≤ t ↔ ∀ i : Fin n, x i ≤ t := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [oneSidedMaxStat_def]
  exact ciSup_le_iff (f := x) (Set.finite_range _).bddAbove

/-- For `1 ≤ n`, `t < oneSidedMaxStat x` iff some coordinate satisfies `t < x i`. -/
theorem lt_oneSidedMaxStat_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    t < oneSidedMaxStat x ↔ ∃ i : Fin n, t < x i := by
  simpa only [not_le, not_forall] using (oneSidedMaxStat_le_iff hn x t).not

/-- For `1 ≤ n`, `oneSidedMaxStat x` is attained at some coordinate `i`. -/
theorem exists_eq_oneSidedMaxStat {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∃ i : Fin n, oneSidedMaxStat x = x i := by
  rw [oneSidedMaxStat_eq_sup' hn]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x
  exact ⟨i, hi⟩

/-- `oneSidedMaxStat` is bounded above by `twoSidedMaxStat`. -/
theorem oneSidedMaxStat_le_twoSidedMaxStat {n : ℕ} (x : Fin n → ℝ) :
    oneSidedMaxStat x ≤ twoSidedMaxStat x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [oneSidedMaxStat_le_iff hn]
    intro i
    exact (le_abs_self (x i)).trans (le_twoSidedMaxStat x i)

/-- `oneSidedMaxStat` is continuous. -/
@[fun_prop]
theorem continuous_oneSidedMaxStat {n : ℕ} : Continuous (oneSidedMaxStat (n := n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [show oneSidedMaxStat (n := 0) = fun _ ↦ 0 from funext oneSidedMaxStat_zero] using
      continuous_const
  · let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
    have heq : (oneSidedMaxStat (n := n)) = fun x ↦ Finset.univ.sup' hne x :=
      funext (oneSidedMaxStat_eq_sup' hn)
    rw [heq]
    exact Continuous.finset_sup'_apply hne fun i _ ↦ continuous_apply i

/-- `oneSidedMaxStat` is measurable. -/
@[fun_prop]
theorem measurable_oneSidedMaxStat {n : ℕ} : Measurable (oneSidedMaxStat (n := n)) :=
  continuous_oneSidedMaxStat.measurable

/-- Linear sum statistic `n ^ (-1 / 2) * |∑ i, x i|`. -/
def sumStat (n : ℕ) (x : Fin n → ℝ) : ℝ := (Real.sqrt n)⁻¹ * |∑ i : Fin n, x i|

/-- Definitional unfolding of `sumStat`. -/
theorem sumStat_def (n : ℕ) (x : Fin n → ℝ) :
    sumStat n x = (Real.sqrt n)⁻¹ * |∑ i : Fin n, x i| :=
  rfl

/-- For `n = 0`, `sumStat` vanishes. -/
@[simp]
theorem sumStat_zero (x : Fin 0 → ℝ) : sumStat 0 x = 0 := by
  simp [sumStat_def]

/-- `sumStat` is always nonnegative. -/
theorem sumStat_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ sumStat n x :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _)

/-- `sumStat` is invariant under negation. -/
@[simp]
theorem sumStat_neg (n : ℕ) (x : Fin n → ℝ) : sumStat n (-x) = sumStat n x := by
  simp [sumStat_def, Finset.sum_neg_distrib]

/-- Scaling homogeneity of `sumStat`. -/
theorem sumStat_smul (n : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    sumStat n (c • x) = |c| * sumStat n x := by
  simp only [sumStat_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, abs_mul]
  ring

/-- Subadditivity of `sumStat`. -/
theorem sumStat_add_le (n : ℕ) (x y : Fin n → ℝ) :
    sumStat n (x + y) ≤ sumStat n x + sumStat n y := by
  simp only [sumStat_def, Pi.add_apply, Finset.sum_add_distrib, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- For `1 ≤ n`, `sumStat n x ≤ t` iff `|∑ i, x i| ≤ √n * t`. -/
theorem sumStat_le_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    sumStat n x ≤ t ↔ |∑ i : Fin n, x i| ≤ Real.sqrt n * t := by
  have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [sumStat_def, inv_mul_le_iff₀ hpos]

/-- For `1 ≤ n`, `t < sumStat n x` iff `√n * t < |∑ i, x i|`. -/
theorem lt_sumStat_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    t < sumStat n x ↔ Real.sqrt n * t < |∑ i : Fin n, x i| := by
  have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [sumStat_def, lt_inv_mul_iff₀ hpos]

/-- `sumStat` is continuous. -/
@[fun_prop]
theorem continuous_sumStat (n : ℕ) : Continuous (sumStat n) := by
  rw [show sumStat n = fun x ↦ (Real.sqrt n)⁻¹ * |∑ i : Fin n, x i| from rfl]
  fun_prop

/-- `sumStat` is measurable. -/
@[fun_prop]
theorem measurable_sumStat (n : ℕ) : Measurable (sumStat n) :=
  (continuous_sumStat n).measurable

/-- Quadratic moment statistic `(2 * n) ^ (-1 / 2) * ((∑ i, x i ^ 2) - n)`. -/
def quadStat (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (Real.sqrt (2 * n))⁻¹ * ((∑ i : Fin n, x i ^ 2) - n)

/-- Definitional unfolding of `quadStat`. -/
theorem quadStat_def (n : ℕ) (x : Fin n → ℝ) :
    quadStat n x = (Real.sqrt (2 * n))⁻¹ * ((∑ i : Fin n, x i ^ 2) - n) :=
  rfl

/-- For `n = 0`, `quadStat` vanishes. -/
@[simp]
theorem quadStat_zero (x : Fin 0 → ℝ) : quadStat 0 x = 0 := by
  simp [quadStat_def]

/-- `quadStat` is invariant under negation. -/
@[simp]
theorem quadStat_neg (n : ℕ) (x : Fin n → ℝ) : quadStat n (-x) = quadStat n x := by
  simp [quadStat_def]

/-- For `1 ≤ n`, `quadStat n x ≤ t` iff `∑ i, x i ^ 2 ≤ √(2 * n) * t + n`. -/
theorem quadStat_le_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    quadStat n x ≤ t ↔ ∑ i : Fin n, x i ^ 2 ≤ Real.sqrt (2 * n) * t + n := by
  have hpos : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.mpr (by positivity)
  rw [quadStat_def, inv_mul_le_iff₀ hpos, sub_le_iff_le_add]

/-- For `1 ≤ n`, `t < quadStat n x` iff `√(2 * n) * t + n < ∑ i, x i ^ 2`. -/
theorem lt_quadStat_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    t < quadStat n x ↔ Real.sqrt (2 * n) * t + n < ∑ i : Fin n, x i ^ 2 := by
  have hpos : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.mpr (by positivity)
  rw [quadStat_def, lt_inv_mul_iff₀ hpos, lt_sub_iff_add_lt]

/-- On `EuclideanSpace ℝ (Fin n)`, `quadStat` expresses as `(√(2 * n))⁻¹ * (‖z‖ ^ 2 - n)`. -/
theorem quadStat_eq_of_euclidean (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    quadStat n z.ofLp = (Real.sqrt (2 * n))⁻¹ * (‖z‖ ^ 2 - n) := by
  rw [quadStat_def, EuclideanSpace.real_norm_sq_eq]

/-- `quadStat` is continuous. -/
@[fun_prop]
theorem continuous_quadStat (n : ℕ) : Continuous (quadStat n) := by
  rw [show quadStat n = fun x ↦ (Real.sqrt (2 * n))⁻¹ * ((∑ i : Fin n, x i ^ 2) - n) from rfl]
  fun_prop

/-- `quadStat` is measurable. -/
@[fun_prop]
theorem measurable_quadStat (n : ℕ) : Measurable (quadStat n) :=
  (continuous_quadStat n).measurable

/-- Strict rejection predicate for the hybrid test: `t₁ < T_n ∨ t₂ < S_n ∨ t₃ < Q_n`. -/
def hybridReject (n : ℕ) (t₁ t₂ t₃ : ℝ) (x : Fin n → ℝ) : Prop :=
  t₁ < twoSidedMaxStat x ∨ t₂ < sumStat n x ∨ t₃ < quadStat n x

/-- Definitional unfolding of `hybridReject`. -/
theorem hybridReject_def (n : ℕ) (t₁ t₂ t₃ : ℝ) (x : Fin n → ℝ) :
    hybridReject n t₁ t₂ t₃ x =
      (t₁ < twoSidedMaxStat x ∨ t₂ < sumStat n x ∨ t₃ < quadStat n x) :=
  rfl

/-- Characterization of `hybridReject`. -/
@[simp, grind =]
theorem hybridReject_iff (n : ℕ) (t₁ t₂ t₃ : ℝ) (x : Fin n → ℝ) :
    hybridReject n t₁ t₂ t₃ x ↔
      t₁ < twoSidedMaxStat x ∨ t₂ < sumStat n x ∨ t₃ < quadStat n x :=
  Iff.rfl

/-- Non-strict rejection predicate for the hybrid test: `t₁ ≤ T_n ∨ t₂ ≤ S_n ∨ t₃ ≤ Q_n`. -/
def hybridRejectLe (n : ℕ) (t₁ t₂ t₃ : ℝ) (x : Fin n → ℝ) : Prop :=
  t₁ ≤ twoSidedMaxStat x ∨ t₂ ≤ sumStat n x ∨ t₃ ≤ quadStat n x

/-- Definitional unfolding of `hybridRejectLe`. -/
theorem hybridRejectLe_def (n : ℕ) (t₁ t₂ t₃ : ℝ) (x : Fin n → ℝ) :
    hybridRejectLe n t₁ t₂ t₃ x =
      (t₁ ≤ twoSidedMaxStat x ∨ t₂ ≤ sumStat n x ∨ t₃ ≤ quadStat n x) :=
  rfl

/-- Characterization of `hybridRejectLe`. -/
@[simp, grind =]
theorem hybridRejectLe_iff (n : ℕ) (t₁ t₂ t₃ : ℝ) (x : Fin n → ℝ) :
    hybridRejectLe n t₁ t₂ t₃ x ↔
      t₁ ≤ twoSidedMaxStat x ∨ t₂ ≤ sumStat n x ∨ t₃ ≤ quadStat n x :=
  Iff.rfl

/-- Complement of `hybridReject`: all three statistics remain at or below their thresholds. -/
theorem not_hybridReject_iff (n : ℕ) (t₁ t₂ t₃ : ℝ) (x : Fin n → ℝ) :
    ¬ hybridReject n t₁ t₂ t₃ x ↔
      twoSidedMaxStat x ≤ t₁ ∧ sumStat n x ≤ t₂ ∧ quadStat n x ≤ t₃ := by
  simp [hybridReject_iff, not_or, not_lt]

/-- Complement of `hybridRejectLe`: all three statistics remain strictly below their thresholds. -/
theorem not_hybridRejectLe_iff (n : ℕ) (t₁ t₂ t₃ : ℝ) (x : Fin n → ℝ) :
    ¬ hybridRejectLe n t₁ t₂ t₃ x ↔
      twoSidedMaxStat x < t₁ ∧ sumStat n x < t₂ ∧ quadStat n x < t₃ := by
  simp [hybridRejectLe_iff, not_or, not_le]

/-- Strict hybrid rejection implies non-strict hybrid rejection. -/
theorem hybridReject_imp_hybridRejectLe {n : ℕ} {t₁ t₂ t₃ : ℝ} {x : Fin n → ℝ}
    (h : hybridReject n t₁ t₂ t₃ x) : hybridRejectLe n t₁ t₂ t₃ x := by
  rcases h with h₁ | h₂ | h₃
  · exact Or.inl h₁.le
  · exact Or.inr (Or.inl h₂.le)
  · exact Or.inr (Or.inr h₃.le)

end TestStatistics

/-! ### 3. Null CDFs, Two-Sided Threshold, and Hybrid Normalizations -/

section NullCdfsAndThresholds

/-- Null CDF `F_n(x; S)` of the two-sided max statistic `twoSidedMaxStat`. -/
def twoSidedMaxCdf (n : ℕ) (x : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (multivariateGaussian 0 S).real {z | twoSidedMaxStat z.ofLp ≤ x}

/-- Definitional unfolding of `twoSidedMaxCdf`. -/
theorem twoSidedMaxCdf_def (n : ℕ) (x : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    twoSidedMaxCdf n x S = (multivariateGaussian 0 S).real {z | twoSidedMaxStat z.ofLp ≤ x} :=
  rfl

/-- `twoSidedMaxCdf` is nonnegative. -/
theorem twoSidedMaxCdf_nonneg (n : ℕ) (x : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ twoSidedMaxCdf n x S :=
  measureReal_nonneg

/-- `twoSidedMaxCdf` is at most `1`. -/
theorem twoSidedMaxCdf_le_one (n : ℕ) (x : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    twoSidedMaxCdf n x S ≤ 1 :=
  measureReal_le_one

/-- `twoSidedMaxCdf` is monotone in the threshold `x`. -/
theorem twoSidedMaxCdf_mono (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Monotone fun x ↦ twoSidedMaxCdf n x S := fun _ _ hxy ↦
  measureReal_mono fun _ hz ↦ hz.trans hxy

/-- For `x < 0`, `twoSidedMaxCdf` vanishes identically. -/
theorem twoSidedMaxCdf_eq_zero_of_lt (n : ℕ) {x : ℝ} (hx : x < 0)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    twoSidedMaxCdf n x S = 0 := by
  have hempty : {z : EuclideanSpace ℝ (Fin n) | twoSidedMaxStat z.ofLp ≤ x} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le (twoSidedMaxStat_nonneg z.ofLp)
  rw [twoSidedMaxCdf_def, hempty, measureReal_empty]

/-- Under `S = 1` and `1 ≤ n`, `twoSidedMaxCdf` vanishes for `x ≤ 0`. -/
theorem twoSidedMaxCdf_eq_zero_of_nonpos_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≤ 0) :
    twoSidedMaxCdf n x 1 = 0 := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact twoSidedMaxCdf_eq_zero_of_lt n hlt 1
  · let i₀ : Fin n := ⟨0, hn⟩
    have hsub : {z : EuclideanSpace ℝ (Fin n) | twoSidedMaxStat z.ofLp ≤ 0} ⊆
        {z : EuclideanSpace ℝ (Fin n) | z i₀ = 0} := fun z hz ↦ by
      have hle := (twoSidedMaxStat_le_iff hn z.ofLp 0).mp hz i₀
      exact abs_nonpos_iff.mp hle
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
      (Matrix.PosSemidef.one) (i := i₀)
    have hzero : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)
        {z | z i₀ = 0} = 0 := by
      have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i₀) ⁻¹' {0} =
          {z : EuclideanSpace ℝ (Fin n) | z i₀ = 0} := rfl
      rw [← hpre, hmp.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet]
      have h0 : (0 : EuclideanSpace ℝ (Fin n)) i₀ = 0 := rfl
      have h1 : ((1 : Matrix (Fin n) (Fin n) ℝ) i₀ i₀).toNNReal = 1 := by simp
      rw [h0, h1]
      exact (nullSingletonClass_gaussianReal (μ := 0) one_ne_zero).measure_singleton 0
    have hmeas0 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)
        {z | twoSidedMaxStat z.ofLp ≤ 0} = 0 :=
      measure_mono_null hsub hzero
    rw [twoSidedMaxCdf_def, measureReal_def, hmeas0, ENNReal.toReal_zero]

/-- Closed-form power representation of `twoSidedMaxCdf` under `S = 1` for `1 ≤ n`. -/
theorem twoSidedMaxCdf_one_eq_pow {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    twoSidedMaxCdf n x 1 =
      if x ≤ 0 then 0 else ((gaussianReal 0 1).real (Set.Icc (-x) x)) ^ n := by
  split_ifs with hx
  · exact twoSidedMaxCdf_eq_zero_of_nonpos_one hn hx
  · have hxpos : 0 < x := not_le.mp hx
    have hpi : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) =
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
      simpa using TauCeti.Probability.multivariateGaussian_one_eq_map_pi
        (0 : EuclideanSpace ℝ (Fin n))
    have hA_meas :
        MeasurableSet {z : EuclideanSpace ℝ (Fin n) | twoSidedMaxStat z.ofLp ≤ x} :=
      (isClosed_le (continuous_twoSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))
        continuous_const).measurableSet
    have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
        {z : EuclideanSpace ℝ (Fin n) | twoSidedMaxStat z.ofLp ≤ x} =
        Set.univ.pi fun _ : Fin n ↦ Set.Icc (-x) x := by
      ext g
      simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi, mem_Icc,
        twoSidedMaxStat_le_iff hn g x, abs_le]
    rw [twoSidedMaxCdf_def, measureReal_def, hpi,
      Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hA_meas, hpre, Measure.pi_pi,
      Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow]
    rfl

/-- Null CDF `F_n^*(x; S)` of the one-sided max statistic `oneSidedMaxStat`. -/
def oneSidedMaxCdf (n : ℕ) (x : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (multivariateGaussian 0 S).real {z | oneSidedMaxStat z.ofLp ≤ x}

/-- Definitional unfolding of `oneSidedMaxCdf`. -/
theorem oneSidedMaxCdf_def (n : ℕ) (x : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    oneSidedMaxCdf n x S = (multivariateGaussian 0 S).real {z | oneSidedMaxStat z.ofLp ≤ x} :=
  rfl

/-- `oneSidedMaxCdf` is nonnegative. -/
theorem oneSidedMaxCdf_nonneg (n : ℕ) (x : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ oneSidedMaxCdf n x S :=
  measureReal_nonneg

/-- `oneSidedMaxCdf` is at most `1`. -/
theorem oneSidedMaxCdf_le_one (n : ℕ) (x : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    oneSidedMaxCdf n x S ≤ 1 :=
  measureReal_le_one

/-- `oneSidedMaxCdf` is monotone in the threshold `x`. -/
theorem oneSidedMaxCdf_mono (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Monotone fun x ↦ oneSidedMaxCdf n x S := fun _ _ hxy ↦
  measureReal_mono fun _ hz ↦ hz.trans hxy

/-- Closed-form power representation of `oneSidedMaxCdf` under `S = 1` for `1 ≤ n`. -/
theorem oneSidedMaxCdf_one_eq_pow {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    oneSidedMaxCdf n x 1 = ((gaussianReal 0 1).real (Set.Iic x)) ^ n := by
  have hpi : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    simpa using TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin n))
  have hA_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | oneSidedMaxStat z.ofLp ≤ x} :=
    (isClosed_le (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      {z : EuclideanSpace ℝ (Fin n) | oneSidedMaxStat z.ofLp ≤ x} =
      Set.univ.pi fun _ : Fin n ↦ Set.Iic x := by
    ext g
    simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi, mem_Iic,
      oneSidedMaxStat_le_iff hn g x]
  rw [oneSidedMaxCdf_def, measureReal_def, hpi,
    Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hA_meas, hpre, Measure.pi_pi,
    Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow]
  rfl

/-- Standard Gaussian CDF power representation of `oneSidedMaxCdf` under `S = 1` for `1 ≤ n`. -/
theorem oneSidedMaxCdf_one_eq_cdf_pow {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    oneSidedMaxCdf n x 1 = (cdf (gaussianReal 0 1) x) ^ n := by
  rw [oneSidedMaxCdf_one_eq_pow hn, cdf_eq_real]

/-- Critical threshold `t_n` solving `P(|z| ≤ t_n) = (1 - α) ^ (1 / n)` for `z ~ N(0, 1)`. -/
def twoSidedThreshold (n : ℕ) (α : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile ((1 + (1 - α) ^ (1 / (n : ℝ))) / 2)

/-- Definitional unfolding of `twoSidedThreshold`. -/
theorem twoSidedThreshold_def (n : ℕ) (α : ℝ) :
    twoSidedThreshold n α = (gaussianReal 0 1).quantile ((1 + (1 - α) ^ (1 / (n : ℝ))) / 2) :=
  rfl

private lemma rpow_inv_nat_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (1 - α) ^ (1 / (n : ℝ)) ∈ Set.Ioo 0 1 := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_lt : 1 - α < 1 := sub_lt_self 1 hα0
  have hexp_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  exact ⟨Real.rpow_pos_of_pos h1α_pos _, Real.rpow_lt_one h1α_pos.le h1α_lt hexp_pos⟩

private lemma twoSidedLevel_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (1 + (1 - α) ^ (1 / (n : ℝ))) / 2 ∈ Set.Ioo 0 1 := by
  have hr := rpow_inv_nat_mem_Ioo hn hα0 hα1
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- For `1 ≤ n` and `0 < α < 1`, `twoSidedThreshold n α` is strictly positive. -/
theorem twoSidedThreshold_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < twoSidedThreshold n α := by
  have hu := twoSidedLevel_mem_Ioo hn hα0 hα1
  have hr := rpow_inv_nat_mem_Ioo hn hα0 hα1
  rw [twoSidedThreshold_def, TauCeti.Probability.quantile_gaussianReal_zero_one hu]
  have heq : 2 * ((1 + (1 - α) ^ (1 / (n : ℝ))) / 2) - 1 = (1 - α) ^ (1 / (n : ℝ)) := by ring
  rw [heq]
  exact mul_pos (Real.sqrt_pos.mpr two_pos) (Real.erfInv_pos_iff.mpr hr)

/-- Standard Gaussian slab calibration identity `P(|z| ≤ t_n) = (1 - α) ^ (1 / n)`. -/
theorem gaussianReal_abs_le_twoSidedThreshold {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (gaussianReal 0 1).real {z | |z| ≤ twoSidedThreshold n α} = (1 - α) ^ (1 / (n : ℝ)) := by
  have hpos : 0 < twoSidedThreshold n α := twoSidedThreshold_pos hn hα0 hα1
  have hu := twoSidedLevel_mem_Ioo hn hα0 hα1
  have hset : {z : ℝ | |z| ≤ twoSidedThreshold n α} =
      Set.Icc (-twoSidedThreshold n α) (twoSidedThreshold n α) := by
    ext z; simp [abs_le]
  rw [hset, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (by linarith) Ioo_subset_Icc_self Subset.rfl]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [twoSidedThreshold_def, Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hu.1 hu.2]
  ring

/-- Uniqueness of `twoSidedThreshold n α` as solution to `P(|z| ≤ t) = (1 - α) ^ (1 / n)`. -/
theorem twoSidedThreshold_unique {n : ℕ} (hn : 1 ≤ n) {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (ht : (gaussianReal 0 1).real {z | |z| ≤ t} = (1 - α) ^ (1 / (n : ℝ))) :
    t = twoSidedThreshold n α := by
  have hr := rpow_inv_nat_mem_Ioo hn hα0 hα1
  have ht_nonneg : 0 ≤ t := by
    by_contra hlt
    have hempty : {z : ℝ | |z| ≤ t} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact (not_le.mp hlt).trans_le (abs_nonneg z)
    rw [hempty, measureReal_empty] at ht
    linarith [hr.1]
  have hset : {z : ℝ | |z| ≤ t} = Set.Icc (-t) t := by ext z; simp [abs_le]
  rw [hset, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (by linarith) Ioo_subset_Icc_self Subset.rfl] at ht
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at ht
  have hcdf : cdf (gaussianReal 0 1) t = (1 + (1 - α) ^ (1 / (n : ℝ))) / 2 := by linarith
  have hu := twoSidedLevel_mem_Ioo hn hα0 hα1
  have hstrict : StrictMonoOn (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1) ⁻¹' Set.Ioo 0 1) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _
  exact (Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1) hstrict hcdf hu).symm

/-- At `S = 1`, `twoSidedMaxCdf n (twoSidedThreshold n α) 1 = 1 - α`. -/
theorem twoSidedMaxCdf_twoSidedThreshold_one {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    twoSidedMaxCdf n (twoSidedThreshold n α) 1 = 1 - α := by
  have hpos : 0 < twoSidedThreshold n α := twoSidedThreshold_pos hn hα0 hα1
  rw [twoSidedMaxCdf_one_eq_pow hn, ite_eq_right (not_le.mpr hpos)]
  have hslab : (gaussianReal 0 1).real (Set.Icc (-twoSidedThreshold n α) (twoSidedThreshold n α)) =
      (1 - α) ^ (1 / (n : ℝ)) := by
    convert gaussianReal_abs_le_twoSidedThreshold hn hα0 hα1 using 2
    ext z; simp [abs_le]
  rw [hslab, ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hα1.le)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div_mul_cancel hn0, Real.rpow_one]

/-- Hybrid variance normalization `a_n = n⁻¹ * (1 ⬝ᵥ (S *ᵥ 1))` for `sumStat`. -/
def hybridVarSum (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (1 ⬝ᵥ (S *ᵥ 1))

/-- Definitional unfolding of `hybridVarSum`. -/
theorem hybridVarSum_def (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    hybridVarSum n S = (n : ℝ)⁻¹ * (1 ⬝ᵥ (S *ᵥ 1)) :=
  rfl

/-- Explicit double-sum formula for `hybridVarSum`. -/
theorem hybridVarSum_eq_sum (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    hybridVarSum n S = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, S i j := by
  simp [hybridVarSum_def, dotProduct, Matrix.mulVec]

/-- For a positive semidefinite matrix `S`, `hybridVarSum n S` is nonnegative. -/
theorem hybridVarSum_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    0 ≤ hybridVarSum n S := by
  rw [hybridVarSum_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (by simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg 1)

/-- For a correlation matrix `S`, `hybridVarSum n S` is nonnegative. -/
theorem hybridVarSum_nonneg_of_isCorrelationMatrix {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) : 0 ≤ hybridVarSum n S :=
  hybridVarSum_nonneg hS.posSemidef

/-- At `S = 1` and `1 ≤ n`, `hybridVarSum n 1 = 1`. -/
theorem hybridVarSum_one {n : ℕ} (hn : 1 ≤ n) : hybridVarSum n 1 = 1 := by
  simp only [hybridVarSum_def, Matrix.one_mulVec, dotProduct, Pi.one_apply, mul_one,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- For a correlation matrix `S`, `hybridVarSum n S ≤ n`. -/
theorem hybridVarSum_le_n {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) : hybridVarSum n S ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hybridVarSum_def]
  · rw [hybridVarSum_eq_sum]
    have hsum : ∑ i : Fin n, ∑ j : Fin n, S i j ≤ (n : ℝ) * n := by
      calc ∑ i : Fin n, ∑ j : Fin n, S i j
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            exact (le_abs_self (S i j)).trans (hS.abs_le_one i j)
        _ = (n : ℝ) * n := by simp
    have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, S i j
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * n) := mul_le_mul_of_nonneg_left hsum hinv
      _ = n := by
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

/-- The sum `∑ i, z i` of a centered multivariate Gaussian has law `N(0, 1 ⬝ᵥ (S *ᵥ 1))`. -/
theorem map_sum_multivariateGaussian {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, z i) =
      gaussianReal 0 (1 ⬝ᵥ (S *ᵥ 1)).toNNReal := by
  let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1)
  have hinner : (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪q, z⟫) =
      fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, z i := by
    ext z; simp [q, PiLp.inner_apply]
  have hquad : ⟪q, S.toEuclideanLin q⟫ = 1 ⬝ᵥ (S *ᵥ 1) := by
    simp only [q, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hq0 : ⟪q, (0 : EuclideanSpace ℝ (Fin n))⟫ = 0 := inner_zero_right q
  have h := TauCeti.Probability.map_inner_multivariateGaussian 0 q hS
  rwa [hinner, hquad, hq0] at h

/-- The normalized sum `(√n)⁻¹ * ∑ i, z i` has law `N(0, hybridVarSum n S)`. -/
theorem map_normalizedSum_multivariateGaussian {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, z i) =
      gaussianReal 0 (hybridVarSum n S).toNNReal := by
  have hcomp : (fun z : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, z i) =
      (fun y : ℝ ↦ 0 + (Real.sqrt n)⁻¹ * y) ∘
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, z i) := by
    ext z; simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_sum_multivariateGaussian hS,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp only [mul_zero, zero_add]
  congr 1
  apply NNReal.coe_injective
  have h1S1 : 0 ≤ 1 ⬝ᵥ (S *ᵥ 1) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg 1
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ h1S1,
    Real.coe_toNNReal _ (hybridVarSum_nonneg hS), inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    hybridVarSum_def]

/-- Hybrid variance normalization `b_n = n⁻¹ * tr(S * S)` for `quadStat`. -/
def hybridVarQuad (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (S * S).trace

/-- Definitional unfolding of `hybridVarQuad`. -/
theorem hybridVarQuad_def (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    hybridVarQuad n S = (n : ℝ)⁻¹ * (S * S).trace :=
  rfl

/-- For a symmetric matrix `S`, `hybridVarQuad n S` equals `n⁻¹ * ∑ i, ∑ j, (S i j) ^ 2`. -/
theorem hybridVarQuad_eq_sum_sq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    hybridVarQuad n S = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2 := by
  rw [hybridVarQuad_def, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hS.apply i j, sq]

/-- For a symmetric matrix `S`, `hybridVarQuad n S` is nonnegative. -/
theorem hybridVarQuad_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    0 ≤ hybridVarQuad n S := by
  rw [hybridVarQuad_eq_sum_sq hS]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `1 ≤ n` and any correlation matrix `S`, `1 ≤ hybridVarQuad n S`. -/
theorem one_le_hybridVarQuad {n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) : 1 ≤ hybridVarQuad n S := by
  rw [hybridVarQuad_eq_sum_sq hS.isSymm]
  have hrow (i : Fin n) : (1 : ℝ) ≤ ∑ j : Fin n, (S i j) ^ 2 := by
    have hdiag : (S i i) ^ 2 = 1 := by rw [hS.diag_eq_one i, one_pow]
    rw [← hdiag]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (S i j)) (Finset.mem_univ i)
  have hsum : (n : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2 := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
  have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc (1 : ℝ) = (n : ℝ)⁻¹ * n := (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))).symm
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum hinv

/-- For `1 ≤ n` and any correlation matrix `S`, `0 < hybridVarQuad n S`. -/
theorem hybridVarQuad_pos {n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) : 0 < hybridVarQuad n S :=
  zero_lt_one.trans_le (one_le_hybridVarQuad hn hS)

/-- At `S = 1` and `1 ≤ n`, `hybridVarQuad n 1 = 1`. -/
theorem hybridVarQuad_one {n : ℕ} (hn : 1 ≤ n) : hybridVarQuad n 1 = 1 := by
  rw [hybridVarQuad_def, mul_one, Matrix.trace_one, Fintype.card_fin]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

end NullCdfsAndThresholds

/-! ### 4. Symmetric Convex Sets and Null-Boundary Lemmas -/

section ConvexSymmetricSets

/-- Two-sided max acceptance slab `{z : EuclideanSpace ℝ (Fin n) | twoSidedMaxStat z.ofLp ≤ t}`. -/
def twoSidedSlabSet (n : ℕ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | twoSidedMaxStat z.ofLp ≤ t}

/-- Definitional unfolding of `twoSidedSlabSet`. -/
theorem twoSidedSlabSet_def (n : ℕ) (t : ℝ) :
    twoSidedSlabSet n t = {z : EuclideanSpace ℝ (Fin n) | twoSidedMaxStat z.ofLp ≤ t} :=
  rfl

/-- Membership characterization for `twoSidedSlabSet`. -/
@[simp, grind =]
theorem mem_twoSidedSlabSet_iff (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ twoSidedSlabSet n t ↔ twoSidedMaxStat z.ofLp ≤ t :=
  Iff.rfl

/-- `twoSidedSlabSet n t` is closed. -/
theorem isClosed_twoSidedSlabSet (n : ℕ) (t : ℝ) : IsClosed (twoSidedSlabSet n t) :=
  isClosed_le (continuous_twoSidedMaxStat.comp (PiLp.continuous_ofLp 2 _)) continuous_const

/-- `twoSidedSlabSet n t` is measurable. -/
theorem measurableSet_twoSidedSlabSet (n : ℕ) (t : ℝ) : MeasurableSet (twoSidedSlabSet n t) :=
  (isClosed_twoSidedSlabSet n t).measurableSet

/-- `twoSidedSlabSet n t` is convex for every `n` and `t`. -/
theorem convex_twoSidedSlabSet (n : ℕ) (t : ℝ) : Convex ℝ (twoSidedSlabSet n t) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_twoSidedSlabSet_iff, WithLp.ofLp_add, WithLp.ofLp_smul] at hx hy ⊢
  calc twoSidedMaxStat (a • x.ofLp + b • y.ofLp)
      ≤ twoSidedMaxStat (a • x.ofLp) + twoSidedMaxStat (b • y.ofLp) :=
        twoSidedMaxStat_add_le _ _
    _ = |a| * twoSidedMaxStat x.ofLp + |b| * twoSidedMaxStat y.ofLp := by
        rw [twoSidedMaxStat_smul, twoSidedMaxStat_smul]
    _ = a * twoSidedMaxStat x.ofLp + b * twoSidedMaxStat y.ofLp := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * t + b * t :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = t := by rw [← add_mul, hab, one_mul]

/-- `twoSidedSlabSet n t` is origin-symmetric. -/
theorem neg_mem_twoSidedSlabSet {n : ℕ} {t : ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ twoSidedSlabSet n t) : -z ∈ twoSidedSlabSet n t := by
  simpa [mem_twoSidedSlabSet_iff] using hz

/-- Linear sum acceptance slab `{z : EuclideanSpace ℝ (Fin n) | sumStat n z.ofLp ≤ t}`. -/
def sumSlabSet (n : ℕ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | sumStat n z.ofLp ≤ t}

/-- Definitional unfolding of `sumSlabSet`. -/
theorem sumSlabSet_def (n : ℕ) (t : ℝ) :
    sumSlabSet n t = {z : EuclideanSpace ℝ (Fin n) | sumStat n z.ofLp ≤ t} :=
  rfl

/-- Membership characterization for `sumSlabSet`. -/
@[simp, grind =]
theorem mem_sumSlabSet_iff (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ sumSlabSet n t ↔ sumStat n z.ofLp ≤ t :=
  Iff.rfl

/-- `sumSlabSet n t` is closed. -/
theorem isClosed_sumSlabSet (n : ℕ) (t : ℝ) : IsClosed (sumSlabSet n t) :=
  isClosed_le ((continuous_sumStat n).comp (PiLp.continuous_ofLp 2 _)) continuous_const

/-- `sumSlabSet n t` is measurable. -/
theorem measurableSet_sumSlabSet (n : ℕ) (t : ℝ) : MeasurableSet (sumSlabSet n t) :=
  (isClosed_sumSlabSet n t).measurableSet

/-- `sumSlabSet n t` is convex for every `n` and `t`. -/
theorem convex_sumSlabSet (n : ℕ) (t : ℝ) : Convex ℝ (sumSlabSet n t) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_sumSlabSet_iff, WithLp.ofLp_add, WithLp.ofLp_smul] at hx hy ⊢
  calc sumStat n (a • x.ofLp + b • y.ofLp)
      ≤ sumStat n (a • x.ofLp) + sumStat n (b • y.ofLp) := sumStat_add_le n _ _
    _ = |a| * sumStat n x.ofLp + |b| * sumStat n y.ofLp := by
        rw [sumStat_smul, sumStat_smul]
    _ = a * sumStat n x.ofLp + b * sumStat n y.ofLp := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * t + b * t :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = t := by rw [← add_mul, hab, one_mul]

/-- `sumSlabSet n t` is origin-symmetric. -/
theorem neg_mem_sumSlabSet {n : ℕ} {t : ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ sumSlabSet n t) : -z ∈ sumSlabSet n t := by
  simpa [mem_sumSlabSet_iff] using hz

/-- Quadratic acceptance ball `{z : EuclideanSpace ℝ (Fin n) | quadStat n z.ofLp ≤ t}`. -/
def quadBallSet (n : ℕ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | quadStat n z.ofLp ≤ t}

/-- Definitional unfolding of `quadBallSet`. -/
theorem quadBallSet_def (n : ℕ) (t : ℝ) :
    quadBallSet n t = {z : EuclideanSpace ℝ (Fin n) | quadStat n z.ofLp ≤ t} :=
  rfl

/-- Membership characterization for `quadBallSet`. -/
@[simp, grind =]
theorem mem_quadBallSet_iff (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ quadBallSet n t ↔ quadStat n z.ofLp ≤ t :=
  Iff.rfl

/-- `quadBallSet n t` is closed. -/
theorem isClosed_quadBallSet (n : ℕ) (t : ℝ) : IsClosed (quadBallSet n t) :=
  isClosed_le ((continuous_quadStat n).comp (PiLp.continuous_ofLp 2 _)) continuous_const

/-- `quadBallSet n t` is measurable. -/
theorem measurableSet_quadBallSet (n : ℕ) (t : ℝ) : MeasurableSet (quadBallSet n t) :=
  (isClosed_quadBallSet n t).measurableSet

/-- `quadBallSet n t` is convex for every `n` and `t`. -/
theorem convex_quadBallSet (n : ℕ) (t : ℝ) : Convex ℝ (quadBallSet n t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases ht : 0 ≤ t
    · convert convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0))
      ext z; simp [ht]
    · convert convex_empty (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0))
      ext z; simp [ht]
  · set C : ℝ := Real.sqrt (2 * n) * t + n
    by_cases hC : C < 0
    · convert convex_empty (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      ext z
      simp only [mem_quadBallSet_iff, mem_empty_iff_false, iff_false, not_le]
      rw [← not_le, quadStat_le_iff hn, ← EuclideanSpace.real_norm_sq_eq]
      exact not_le_of_gt (hC.trans_le (sq_nonneg ‖z‖))
    · have hC0 : 0 ≤ C := not_lt.mp hC
      convert convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt C)
      ext z
      simp only [mem_quadBallSet_iff, Metric.mem_closedBall, dist_zero_right]
      rw [quadStat_le_iff hn]
      change ∑ i : Fin n, z i ^ 2 ≤ C ↔ ‖z‖ ≤ Real.sqrt C
      rw [← EuclideanSpace.real_norm_sq_eq, Real.le_sqrt (norm_nonneg z) hC0]

/-- `quadBallSet n t` is origin-symmetric. -/
theorem neg_mem_quadBallSet {n : ℕ} {t : ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ quadBallSet n t) : -z ∈ quadBallSet n t := by
  simpa [mem_quadBallSet_iff] using hz

/-- The non-rejection event of `hybridReject` is the intersection of the three convex symmetric
acceptance sets `twoSidedSlabSet`, `sumSlabSet`, and `quadBallSet`. -/
theorem not_hybridReject_eq_inter (n : ℕ) (t₁ t₂ t₃ : ℝ) :
    {z : EuclideanSpace ℝ (Fin n) | ¬ hybridReject n t₁ t₂ t₃ z.ofLp} =
      twoSidedSlabSet n t₁ ∩ sumSlabSet n t₂ ∩ quadBallSet n t₃ := by
  ext z
  simp only [mem_ofPred_eq, not_hybridReject_iff, mem_inter_iff, mem_twoSidedSlabSet_iff,
    mem_sumSlabSet_iff, mem_quadBallSet_iff]
  tauto

end ConvexSymmetricSets

section NullBoundaryLemmas

private lemma multivariateGaussian_coord_eq_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) (i : Fin n) (c : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | z i = c} = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
    hS.posSemidef (i := i)
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) ⁻¹' {c} =
      {z : EuclideanSpace ℝ (Fin n) | z i = c} := rfl
  rw [← hpre, hmp.measure_preimage (measurableSet_singleton c).nullMeasurableSet]
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) i = 0 := rfl
  have h1 : (S i i).toNNReal = 1 := by simp [hS.diag_eq_one i]
  rw [h0, h1]
  exact (nullSingletonClass_gaussianReal (μ := 0) one_ne_zero).measure_singleton c

/-- Under any correlation matrix `S` with `1 ≤ n`, the level set `{twoSidedMaxStat z.ofLp = t}`
has `multivariateGaussian 0 S`-measure zero. -/
theorem multivariateGaussian_twoSidedMaxStat_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
      {z | twoSidedMaxStat z.ofLp = t} = 0 := by
  have hsub : {z : EuclideanSpace ℝ (Fin n) | twoSidedMaxStat z.ofLp = t} ⊆
      ⋃ i : Fin n, ({z : EuclideanSpace ℝ (Fin n) | z i = t} ∪
        {z : EuclideanSpace ℝ (Fin n) | z i = -t}) := by
    intro z hz
    obtain ⟨i, hi⟩ := exists_eq_twoSidedMaxStat hn z.ofLp
    have habs : |z i| = t := hi.symm.trans hz
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rcases abs_eq (habs ▸ abs_nonneg (z i)) |>.mp habs with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr hneg
  exact measure_mono_null hsub <| measure_iUnion_null fun i ↦
    measure_union_null (multivariateGaussian_coord_eq_zero hS i t)
      (multivariateGaussian_coord_eq_zero hS i (-t))

private lemma measure_lt_eq_le_of_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} {t : ℝ} (hmeas : MeasurableSet {z | f z = t})
    (hnull : μ {z | f z = t} = 0) :
    μ {z | f z < t} = μ {z | f z ≤ t} := by
  have hdisj : Disjoint {z | f z < t} {z | f z = t} :=
    Set.disjoint_left.mpr fun _ hlt heq ↦ (hlt.ne heq).elim
  have hunion : {z | f z ≤ t} = {z | f z < t} ∪ {z | f z = t} := by
    ext z; simp [le_iff_lt_or_eq]
  rw [hunion, measure_union hdisj hmeas, hnull, add_zero]

private lemma measure_ge_eq_gt_of_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} {t : ℝ} (hmeas : MeasurableSet {z | f z = t})
    (hnull : μ {z | f z = t} = 0) :
    μ {z | t ≤ f z} = μ {z | t < f z} := by
  have hdisj : Disjoint {z | t < f z} {z | f z = t} :=
    Set.disjoint_left.mpr fun _ hlt heq ↦ (hlt.ne' heq).elim
  have hunion : {z | t ≤ f z} = {z | t < f z} ∪ {z | f z = t} := by
    ext z; simp [le_iff_lt_or_eq, eq_comm]
  rw [hunion, measure_union hdisj hmeas, hnull, add_zero]

/-- Under any correlation matrix `S` with `1 ≤ n`, `{twoSidedMaxStat z.ofLp < t}` and
`{twoSidedMaxStat z.ofLp ≤ t}` have the same `multivariateGaussian 0 S`-measure. -/
theorem multivariateGaussian_twoSidedMaxStat_lt_eq_le {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | twoSidedMaxStat z.ofLp < t} =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | twoSidedMaxStat z.ofLp ≤ t} :=
  measure_lt_eq_le_of_eq_zero _
    (isClosed_eq (continuous_twoSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
    (multivariateGaussian_twoSidedMaxStat_eq_zero hn hS t)

/-- Under any correlation matrix `S` with `1 ≤ n`, `{t ≤ twoSidedMaxStat z.ofLp}` and
`{t < twoSidedMaxStat z.ofLp}` have the same `multivariateGaussian 0 S`-measure. -/
theorem multivariateGaussian_twoSidedMaxStat_ge_eq_gt {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | t ≤ twoSidedMaxStat z.ofLp} =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | t < twoSidedMaxStat z.ofLp} :=
  measure_ge_eq_gt_of_eq_zero _
    (isClosed_eq (continuous_twoSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
    (multivariateGaussian_twoSidedMaxStat_eq_zero hn hS t)

/-- Real-valued version of `multivariateGaussian_twoSidedMaxStat_lt_eq_le`. -/
theorem multivariateGaussian_real_twoSidedMaxStat_lt_eq_le {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (t : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {z | twoSidedMaxStat z.ofLp < t} =
      twoSidedMaxCdf n t S := by
  rw [measureReal_def, multivariateGaussian_twoSidedMaxStat_lt_eq_le hn hS t]
  rfl

/-- Rejection probability of the strict two-sided max test in terms of `twoSidedMaxCdf`. -/
theorem multivariateGaussian_real_lt_twoSidedMaxStat (n : ℕ) (x : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {z | x < twoSidedMaxStat z.ofLp} =
      1 - twoSidedMaxCdf n x S := by
  have hcompl : {z : EuclideanSpace ℝ (Fin n) | x < twoSidedMaxStat z.ofLp} =
      (twoSidedSlabSet n x)ᶜ := by
    ext z; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_twoSidedSlabSet n x),
    twoSidedMaxCdf_def, twoSidedSlabSet_def]

/-- Under any correlation matrix `S` with `1 ≤ n`, the level set `{oneSidedMaxStat z.ofLp = t}`
has `multivariateGaussian 0 S`-measure zero. -/
theorem multivariateGaussian_oneSidedMaxStat_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
      {z | oneSidedMaxStat z.ofLp = t} = 0 := by
  have hsub : {z : EuclideanSpace ℝ (Fin n) | oneSidedMaxStat z.ofLp = t} ⊆
      ⋃ i : Fin n, {z : EuclideanSpace ℝ (Fin n) | z i = t} := by
    intro z hz
    obtain ⟨i, hi⟩ := exists_eq_oneSidedMaxStat hn z.ofLp
    exact Set.mem_iUnion.mpr ⟨i, hi.symm.trans hz⟩
  exact measure_mono_null hsub <| measure_iUnion_null fun i ↦
    multivariateGaussian_coord_eq_zero hS i t

/-- Under any correlation matrix `S` with `1 ≤ n`, `{oneSidedMaxStat z.ofLp < t}` and
`{oneSidedMaxStat z.ofLp ≤ t}` have the same `multivariateGaussian 0 S`-measure. -/
theorem multivariateGaussian_oneSidedMaxStat_lt_eq_le {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | oneSidedMaxStat z.ofLp < t} =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | oneSidedMaxStat z.ofLp ≤ t} :=
  measure_lt_eq_le_of_eq_zero _
    (isClosed_eq (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
    (multivariateGaussian_oneSidedMaxStat_eq_zero hn hS t)

/-- Under any correlation matrix `S` with `1 ≤ n`, `{t ≤ oneSidedMaxStat z.ofLp}` and
`{t < oneSidedMaxStat z.ofLp}` have the same `multivariateGaussian 0 S`-measure. -/
theorem multivariateGaussian_oneSidedMaxStat_ge_eq_gt {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | t ≤ oneSidedMaxStat z.ofLp} =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | t < oneSidedMaxStat z.ofLp} :=
  measure_ge_eq_gt_of_eq_zero _
    (isClosed_eq (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
    (multivariateGaussian_oneSidedMaxStat_eq_zero hn hS t)

/-- Real-valued version of `multivariateGaussian_oneSidedMaxStat_lt_eq_le`. -/
theorem multivariateGaussian_real_oneSidedMaxStat_lt_eq_le {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (t : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {z | oneSidedMaxStat z.ofLp < t} =
      oneSidedMaxCdf n t S := by
  rw [measureReal_def, multivariateGaussian_oneSidedMaxStat_lt_eq_le hn hS t]
  rfl

/-- Rejection probability of the strict one-sided max test in terms of `oneSidedMaxCdf`. -/
theorem multivariateGaussian_real_lt_oneSidedMaxStat (n : ℕ) (x : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {z | x < oneSidedMaxStat z.ofLp} =
      1 - oneSidedMaxCdf n x S := by
  have hcompl : {z : EuclideanSpace ℝ (Fin n) | x < oneSidedMaxStat z.ofLp} =
      {z : EuclideanSpace ℝ (Fin n) | oneSidedMaxStat z.ofLp ≤ x}ᶜ := by
    ext z; simp [not_le]
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | oneSidedMaxStat z.ofLp ≤ x} :=
    (isClosed_le (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
  rw [hcompl, probReal_compl_eq_one_sub hmeas, oneSidedMaxCdf_def]

/-- Under `S.PosSemidef` with `1 ⬝ᵥ (S *ᵥ 1) ≠ 0`, the level set `{sumStat n z.ofLp = t}` has
`multivariateGaussian 0 S`-measure zero. -/
theorem multivariateGaussian_sumStat_eq_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hsum : 1 ⬝ᵥ (S *ᵥ 1) ≠ 0) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | sumStat n z.ofLp = t} = 0 := by
  have hn : 1 ≤ n := by
    by_contra hlt
    have h0 : n = 0 := by omega
    subst h0
    simp at hsum
  by_cases ht : t < 0
  · have hempty : {z : EuclideanSpace ℝ (Fin n) | sumStat n z.ofLp = t} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact (ht.trans_le (sumStat_nonneg n z.ofLp)).ne'
    rw [hempty, measure_empty]
  · have ht0 : 0 ≤ t := not_lt.mp ht
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have h1S1_nonneg : 0 ≤ 1 ⬝ᵥ (S *ᵥ 1) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg 1
    have h1S1_pos : 0 < 1 ⬝ᵥ (S *ᵥ 1) := lt_of_le_of_ne h1S1_nonneg hsum.symm
    have hv : (1 ⬝ᵥ (S *ᵥ 1)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr h1S1_pos).ne'
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ∑ i : Fin n, z i
    have hmap := map_sum_multivariateGaussian hS
    have hpre : {z : EuclideanSpace ℝ (Fin n) | sumStat n z.ofLp = t} =
        f ⁻¹' ({Real.sqrt n * t} ∪ {-(Real.sqrt n * t)}) := by
      ext z
      simp only [mem_ofPred_eq, sumStat_def, mem_preimage, mem_union, mem_singleton_iff, f]
      rw [inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne']
      exact abs_eq (mul_nonneg hsqrt_pos.le ht0)
    have hmeas_sum : Measurable f := by fun_prop
    rw [hpre, ← Measure.map_apply hmeas_sum
      ((measurableSet_singleton _).union (measurableSet_singleton _)), hmap]
    exact measure_union_null
      ((nullSingletonClass_gaussianReal (μ := 0) hv).measure_singleton _)
      ((nullSingletonClass_gaussianReal (μ := 0) hv).measure_singleton _)

/-- Correlation-matrix specialization of `multivariateGaussian_sumStat_eq_zero`. -/
theorem multivariateGaussian_sumStat_eq_zero_of_isCorrelationMatrix {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (hsum : 1 ⬝ᵥ (S *ᵥ 1) ≠ 0)
    (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | sumStat n z.ofLp = t} = 0 :=
  multivariateGaussian_sumStat_eq_zero hS.posSemidef hsum t

/-- Under `S.PosSemidef` with `1 ⬝ᵥ (S *ᵥ 1) ≠ 0`, `{sumStat n z.ofLp < t}` and
`{sumStat n z.ofLp ≤ t}` have the same `multivariateGaussian 0 S`-measure. -/
theorem multivariateGaussian_sumStat_lt_eq_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hsum : 1 ⬝ᵥ (S *ᵥ 1) ≠ 0) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | sumStat n z.ofLp < t} =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | sumStat n z.ofLp ≤ t} :=
  measure_lt_eq_le_of_eq_zero _
    (isClosed_eq ((continuous_sumStat n).comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
    (multivariateGaussian_sumStat_eq_zero hS hsum t)

/-- Under `S.PosSemidef` with `1 ⬝ᵥ (S *ᵥ 1) ≠ 0`, `{t ≤ sumStat n z.ofLp}` and
`{t < sumStat n z.ofLp}` have the same `multivariateGaussian 0 S`-measure. -/
theorem multivariateGaussian_sumStat_ge_eq_gt {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hsum : 1 ⬝ᵥ (S *ᵥ 1) ≠ 0) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | t ≤ sumStat n z.ofLp} =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | t < sumStat n z.ofLp} :=
  measure_ge_eq_gt_of_eq_zero _
    (isClosed_eq ((continuous_sumStat n).comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
    (multivariateGaussian_sumStat_eq_zero hS hsum t)

/-- Real-valued version of `multivariateGaussian_sumStat_lt_eq_le`. -/
theorem multivariateGaussian_real_sumStat_lt_eq_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hsum : 1 ⬝ᵥ (S *ᵥ 1) ≠ 0) (t : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real {z | sumStat n z.ofLp < t} =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real {z | sumStat n z.ofLp ≤ t} := by
  rw [measureReal_def, measureReal_def, multivariateGaussian_sumStat_lt_eq_le hS hsum t]

end NullBoundaryLemmas

end Papers.arxiv_2610_15188
