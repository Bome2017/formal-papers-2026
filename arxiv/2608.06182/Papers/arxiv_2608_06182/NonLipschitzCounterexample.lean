module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Non-Lipschitz Stochastic Realizations Counterexample for Same-Sample SEG

This module formalizes the one-dimensional counterexample showing that uniform (samplewise)
Lipschitz continuity of the stochastic realizations cannot be dropped from the convergence theory of
Same-Sample Stochastic Extragradient (S-SEG), even on a compact interval with a monotone
`1`-Lipschitz mean operator, unbiased sampling, and uniformly bounded variance.

1. **Concrete 1D stochastic VIP (`a ≥ 2`, `X = Set.Icc (0 : ℝ) a`)**:
   - Sample realizations `nonLipSampleOp : Fin 2 → ℝ → ℝ` with jump discontinuities at `1`, and
     mean operator `nonLipMeanOp x = min x 1`.
   - Compactness and convexity of `Set.Icc (0 : ℝ) a`, monotonicity and `1`-Lipschitzness of
     `nonLipMeanOp`, unbiasedness under the uniform measure on `Fin 2`, bounded variance `≤ a ^ 2`,
     uniqueness of the Minty and Stampacchia variational inequality solution `x⋆ = 0`, failure of
     Lipschitz continuity for both sample realizations, and exact closed form
     `max 0 (min z a)` for `GameTheory.hilbertProjection` onto `Set.Icc (0 : ℝ) a`.
2. **Trapping invariant and almost-sure ergodic lower bound**:
   - S-SEG iterates `nonLipSSEGIter` and extrapolated iterates `nonLipSSEGExtrap` via
     `GameTheory.hilbertProjection`.
   - Closedness, positive Lebesgue measure, and exclusion of `0` for `Y = Set.Icc (1 : ℝ) a`.
   - Inductively proved trapping invariant `nonLipSSEGIter ... k ∈ Set.Icc 1 a`, pointwise
     indicator lower bound on `nonLipSSEGExtrap`, and almost-sure ergodic lower bound
     `1 / 2 ≤ liminf` via `TauCeti.Probability.strong_law_ae_infinitePi`.

## Main declarations

- `Papers.arxiv_2608_06182.nonLipSampleOp`,
  `Papers.arxiv_2608_06182.nonLipSampleOp_def`,
  `Papers.arxiv_2608_06182.nonLipSampleOp_apply_zero`,
  `Papers.arxiv_2608_06182.nonLipSampleOp_apply_one`
- `Papers.arxiv_2608_06182.nonLipMeanOp`,
  `Papers.arxiv_2608_06182.nonLipMeanOp_def`,
  `Papers.arxiv_2608_06182.nonLipMeanOp_apply`,
  `Papers.arxiv_2608_06182.nonLipMeanOp_eq_avg`,
  `Papers.arxiv_2608_06182.nonLipMeanOp_eq_integral_uniformOn`
- `Papers.arxiv_2608_06182.isCompact_nonLipDomain`,
  `Papers.arxiv_2608_06182.convex_nonLipDomain`,
  `Papers.arxiv_2608_06182.nonLipDomain_nonempty`,
  `Papers.arxiv_2608_06182.isMonotoneOperatorOn_nonLipMeanOp`,
  `Papers.arxiv_2608_06182.lipschitz_nonLipMeanOp`,
  `Papers.arxiv_2608_06182.not_lipschitz_nonLipSampleOp`,
  `Papers.arxiv_2608_06182.not_lipschitz_real_nonLipSampleOp`,
  `Papers.arxiv_2608_06182.nonLipSampleOp_variance_le`,
  `Papers.arxiv_2608_06182.nonLipSampleOp_integral_variance_le`,
  `Papers.arxiv_2608_06182.nonLip_unique_minty_sol`,
  `Papers.arxiv_2608_06182.nonLip_unique_vi_sol`,
  `Papers.arxiv_2608_06182.hilbertProjection_Icc_eq`
- `Papers.arxiv_2608_06182.nonLipSSEGIter`,
  `Papers.arxiv_2608_06182.nonLipSSEGIter_zero`,
  `Papers.arxiv_2608_06182.nonLipSSEGIter_succ`,
  `Papers.arxiv_2608_06182.nonLipSSEGExtrap`,
  `Papers.arxiv_2608_06182.nonLipSSEGExtrap_def`,
  `Papers.arxiv_2608_06182.nonLipSSEGExtrap_apply`,
  `Papers.arxiv_2608_06182.nonLipFiltration`,
  `Papers.arxiv_2608_06182.nonLipFiltration_def`,
  `Papers.arxiv_2608_06182.nonLipFiltration_apply`,
  `Papers.arxiv_2608_06182.nonLipSSEGIter_stronglyMeasurable`,
  `Papers.arxiv_2608_06182.nonLipSampleOp_condExp_eq`,
  `Papers.arxiv_2608_06182.nonLipSampleOp_condExp_variance_le`
- `Papers.arxiv_2608_06182.isClosed_trapSet`,
  `Papers.arxiv_2608_06182.volume_trapSet_pos`,
  `Papers.arxiv_2608_06182.zero_notMem_trapSet`,
  `Papers.arxiv_2608_06182.nonLipSSEGIter_mem_trapSet`,
  `Papers.arxiv_2608_06182.nonLipSSEGExtrap_ge_indicator`
- `Papers.arxiv_2608_06182.nonLip_positive_measure_of_two_le`,
  `Papers.arxiv_2608_06182.same_sample_nonlipschitz_realizations_positive_measure`

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):

- `\label{section:S-SEG-uniform-Lipschitzness-necessity}` and
  `\label{proposition:same-sample-nonlipschitz-realizations-positive-measure}` (lines 871–944):
  all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2608_06182

section ConcreteVIP

/-- Stochastic sample operators `F(·; ξ₁)` (`i = 0`) and `F(·; ξ₂)` (`i = 1`) on `ℝ`, each
having a jump discontinuity at `x = 1`. -/
noncomputable def nonLipSampleOp : Fin 2 → ℝ → ℝ
  | 0 => fun x ↦ if x < 1 then 2 * x else -1
  | 1 => fun x ↦ if x < 1 then 0 else 3

/-- Definitional characterization of `nonLipSampleOp`. -/
lemma nonLipSampleOp_def (i : Fin 2) (x : ℝ) :
    nonLipSampleOp i x =
      if i = 0 then (if x < 1 then 2 * x else -1)
      else (if x < 1 then 0 else 3) := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl

/-- Evaluation of `nonLipSampleOp` at sample index `0`. -/
@[simp, grind =]
lemma nonLipSampleOp_apply_zero (x : ℝ) :
    nonLipSampleOp 0 x = if x < 1 then 2 * x else -1 :=
  rfl

/-- Evaluation of `nonLipSampleOp` at sample index `1`. -/
@[simp, grind =]
lemma nonLipSampleOp_apply_one (x : ℝ) :
    nonLipSampleOp 1 x = if x < 1 then 0 else 3 :=
  rfl

/-- Mean operator `F(x) = min x 1` obtained by averaging `nonLipSampleOp 0` and
`nonLipSampleOp 1`. -/
def nonLipMeanOp (x : ℝ) : ℝ :=
  min x 1

/-- Definitional unfolding of `nonLipMeanOp`. -/
lemma nonLipMeanOp_def : nonLipMeanOp = fun x : ℝ ↦ min x 1 :=
  rfl

/-- Evaluation of `nonLipMeanOp` at `x : ℝ`. -/
@[simp, grind =]
lemma nonLipMeanOp_apply (x : ℝ) : nonLipMeanOp x = min x 1 :=
  rfl

/-- The mean operator `nonLipMeanOp` equals `(nonLipSampleOp 0 x + nonLipSampleOp 1 x) / 2` for
every `x : ℝ`. -/
theorem nonLipMeanOp_eq_avg (x : ℝ) :
    nonLipMeanOp x = (nonLipSampleOp 0 x + nonLipSampleOp 1 x) / 2 := by
  by_cases hx : x < 1
  · simp [hx, min_eq_left hx.le]
  · have hx1 : 1 ≤ x := not_lt.mp hx
    simp [hx, min_eq_right hx1]
    norm_num

private lemma uniformOn_fin2_real_singleton (i : Fin 2) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))).real {i} = 1 / 2 := by
  rw [measureReal_def, ProbabilityTheory.uniformOn_univ]
  simp

/-- Under the uniform probability measure on `Fin 2`, `nonLipSampleOp · x` is an unbiased
estimator of `nonLipMeanOp x` for every `x : ℝ`. -/
theorem nonLipMeanOp_eq_integral_uniformOn (x : ℝ) :
    ∫ i : Fin 2, nonLipSampleOp i x ∂(ProbabilityTheory.uniformOn Set.univ) = nonLipMeanOp x := by
  let Q : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ
  have hint : Integrable (fun i : Fin 2 ↦ nonLipSampleOp i x) Q := Integrable.of_finite
  rw [integral_fintype hint, Fin.sum_univ_two, uniformOn_fin2_real_singleton 0,
    uniformOn_fin2_real_singleton 1, smul_eq_mul, smul_eq_mul, nonLipMeanOp_eq_avg]
  ring

/-- The closed interval `Set.Icc (0 : ℝ) a` is compact. -/
theorem isCompact_nonLipDomain (a : ℝ) : IsCompact (Set.Icc (0 : ℝ) a) :=
  isCompact_Icc

/-- The closed interval `Set.Icc (0 : ℝ) a` is convex over `ℝ`. -/
theorem convex_nonLipDomain (a : ℝ) : Convex ℝ (Set.Icc (0 : ℝ) a) :=
  convex_Icc 0 a

/-- The closed interval `Set.Icc (0 : ℝ) a` is nonempty whenever `0 ≤ a`. -/
theorem nonLipDomain_nonempty {a : ℝ} (ha : 0 ≤ a) : (Set.Icc (0 : ℝ) a).Nonempty :=
  ⟨0, Set.left_mem_Icc.mpr ha⟩

/-- The mean operator `nonLipMeanOp` is monotone on `Set.Icc (0 : ℝ) a`. -/
theorem isMonotoneOperatorOn_nonLipMeanOp (a : ℝ) :
    GameTheory.IsMonotoneOperatorOn (Set.Icc (0 : ℝ) a) nonLipMeanOp := by
  intro x _ y _
  simp only [nonLipMeanOp_apply, RCLike.inner_apply, conj_trivial]
  rcases le_total x y with hxy | hyx
  · have hmin : min x 1 ≤ min y 1 := min_le_min_right 1 hxy
    have hneg : (x - y) * (min x 1 - min y 1) = (y - x) * (min y 1 - min x 1) := by ring
    rw [hneg]
    exact mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hmin)
  · have hmin : min y 1 ≤ min x 1 := min_le_min_right 1 hyx
    exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hmin)

/-- The mean operator `nonLipMeanOp` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitz_nonLipMeanOp : LipschitzWith 1 nonLipMeanOp := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, nonLipMeanOp_apply]
  rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
  · rw [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]
    exact abs_nonneg _

/-- Neither sample realization `nonLipSampleOp 0` nor `nonLipSampleOp 1` is Lipschitz continuous
on `Set.Icc (0 : ℝ) a` whenever `2 ≤ a`. -/
theorem not_lipschitz_nonLipSampleOp {a : ℝ} (ha : 2 ≤ a) (i : Fin 2) :
    ¬ ∃ L : NNReal, LipschitzOnWith L (nonLipSampleOp i) (Set.Icc 0 a) := by
  rintro ⟨L, hL⟩
  have hden : (0 : ℝ) < (L : ℝ) + 2 := by positivity
  let x : ℝ := 1 - 1 / ((L : ℝ) + 2)
  have hx_lt_one : x < 1 := by
    dsimp only [x]
    linarith [div_pos one_pos hden]
  have hx_pos : 0 < x := by
    have hle : 1 / ((L : ℝ) + 2) < 1 := (div_lt_one hden).mpr (by linarith [L.coe_nonneg])
    dsimp only [x]
    linarith
  have hx_mem : x ∈ Set.Icc (0 : ℝ) a := ⟨hx_pos.le, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) a := ⟨zero_le_one, by linarith⟩
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hL) x hx_mem 1 h1_mem
  rw [Real.dist_eq, Real.dist_eq] at hdist
  have hmul : (L : ℝ) * |x - 1| < 1 := by
    have hsub : x - 1 = -(1 / ((L : ℝ) + 2)) := by dsimp only [x]; ring
    rw [hsub, abs_neg, abs_of_pos (div_pos one_pos hden), ← mul_div_assoc, mul_one]
    exact (div_lt_one hden).mpr (by linarith)
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hx_val : nonLipSampleOp 0 x = 2 * x := by simp [hx_lt_one]
    have h1_val : nonLipSampleOp 0 1 = -1 := by simp
    rw [hx_val, h1_val] at hdist
    have hge1 : 1 ≤ 2 * x - -1 := by
      have hdiv_le : 2 / ((L : ℝ) + 2) ≤ 1 :=
        (div_le_one hden).mpr (by linarith [L.coe_nonneg])
      dsimp only [x]
      linarith
    have hge_abs : 1 ≤ |2 * x - -1| := hge1.trans (le_abs_self _)
    linarith
  · have hx_val : nonLipSampleOp 1 x = 0 := by simp [hx_lt_one]
    have h1_val : nonLipSampleOp 1 1 = 3 := by simp
    rw [hx_val, h1_val] at hdist
    norm_num at hdist
    linarith

/-- Neither sample realization `nonLipSampleOp i` satisfies a real Lipschitz bound on
`Set.Icc (0 : ℝ) a` whenever `2 ≤ a`. -/
theorem not_lipschitz_real_nonLipSampleOp {a : ℝ} (ha : 2 ≤ a) (i : Fin 2) :
    ¬ ∃ L : ℝ, 0 < L ∧ ∀ x ∈ Set.Icc (0 : ℝ) a, ∀ y ∈ Set.Icc (0 : ℝ) a,
      ‖nonLipSampleOp i x - nonLipSampleOp i y‖ ≤ L * ‖x - y‖ := by
  rintro ⟨L, hLpos, hL⟩
  let L' : NNReal := ⟨L, hLpos.le⟩
  have hL'_coe : (L' : ℝ) = L := rfl
  refine not_lipschitz_nonLipSampleOp ha i ⟨L', ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul, hL'_coe]
  intro x hx y hy
  simpa only [Real.dist_eq, Real.norm_eq_abs] using hL x hx y hy

/-- Uniform pointwise variance bound: for `2 ≤ a` and `x ∈ Set.Icc (0 : ℝ) a`, the squared
deviation `‖nonLipMeanOp x - nonLipSampleOp i x‖ ^ 2` is at most `a ^ 2` for each `i : Fin 2`. -/
theorem nonLipSampleOp_variance_le {a : ℝ} (ha : 2 ≤ a) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) a) (i : Fin 2) :
    ‖nonLipMeanOp x - nonLipSampleOp i x‖ ^ 2 ≤ a ^ 2 := by
  rw [Real.norm_eq_abs, sq_abs]
  have hx0 : 0 ≤ x := hx.1
  by_cases hlt : x < 1
  · have hmean : nonLipMeanOp x = x := min_eq_left hlt.le
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have hs : nonLipSampleOp 0 x = 2 * x := by simp [hlt]
      rw [hmean, hs]
      have hneg : (x - 2 * x) ^ 2 = x ^ 2 := by ring
      rw [hneg]
      exact pow_le_pow_left₀ hx0 (by linarith) 2
    · have hs : nonLipSampleOp 1 x = 0 := by simp [hlt]
      rw [hmean, hs, sub_zero]
      exact pow_le_pow_left₀ hx0 (by linarith) 2
  · have hx1 : 1 ≤ x := not_lt.mp hlt
    have hmean : nonLipMeanOp x = 1 := min_eq_right hx1
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have hs : nonLipSampleOp 0 x = -1 := by simp [hlt]
      rw [hmean, hs]
      norm_num
      nlinarith
    · have hs : nonLipSampleOp 1 x = 3 := by simp [hlt]
      rw [hmean, hs]
      norm_num
      nlinarith

/-- Integral variance bound under the uniform probability measure on `Fin 2`: for `2 ≤ a` and
`x ∈ Set.Icc (0 : ℝ) a`, the expected squared deviation is at most `a ^ 2`. -/
theorem nonLipSampleOp_integral_variance_le {a : ℝ} (ha : 2 ≤ a) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) a) :
    ∫ i : Fin 2, ‖nonLipMeanOp x - nonLipSampleOp i x‖ ^ 2
        ∂(ProbabilityTheory.uniformOn Set.univ) ≤ a ^ 2 := by
  let Q : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ
  have hint : Integrable (fun i : Fin 2 ↦ ‖nonLipMeanOp x - nonLipSampleOp i x‖ ^ 2) Q :=
    Integrable.of_finite
  rw [integral_fintype hint, Fin.sum_univ_two, uniformOn_fin2_real_singleton 0,
    uniformOn_fin2_real_singleton 1, smul_eq_mul, smul_eq_mul]
  linarith [nonLipSampleOp_variance_le ha hx 0, nonLipSampleOp_variance_le ha hx 1]

/-- Uniqueness of the Minty variational inequality solution on `Set.Icc (0 : ℝ) a` for `0 ≤ a`:
`x = 0` is the unique point `x ∈ Set.Icc (0 : ℝ) a` satisfying
`∀ u ∈ Set.Icc (0 : ℝ) a, inner ℝ (nonLipMeanOp u) (x - u) ≤ 0`. -/
theorem nonLip_unique_minty_sol {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    (x ∈ Set.Icc (0 : ℝ) a ∧
      ∀ u ∈ Set.Icc (0 : ℝ) a, inner ℝ (nonLipMeanOp u) (x - u) ≤ 0) ↔ x = 0 := by
  refine ⟨fun ⟨hx, hminty⟩ ↦ ?_, ?_⟩
  · by_contra hx0
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hu_mem : x / 2 ∈ Set.Icc (0 : ℝ) a := ⟨by linarith, by linarith [hx.2]⟩
    have htest := hminty (x / 2) hu_mem
    simp only [nonLipMeanOp_apply, RCLike.inner_apply, conj_trivial] at htest
    have hmin_pos : 0 < min (x / 2) 1 := lt_min (by linarith) zero_lt_one
    have hprod_pos : 0 < (x - x / 2) * min (x / 2) 1 := mul_pos (by linarith) hmin_pos
    linarith
  · rintro rfl
    refine ⟨Set.left_mem_Icc.mpr ha, fun u hu ↦ ?_⟩
    simp only [nonLipMeanOp_apply, zero_sub, RCLike.inner_apply, conj_trivial]
    have hmin_nonneg : 0 ≤ min u 1 := le_min hu.1 zero_le_one
    nlinarith [hu.1]

/-- Uniqueness of the Stampacchia variational inequality solution on `Set.Icc (0 : ℝ) a` for
`0 ≤ a`, via Minty's lemma (`GameTheory.isVariationalInequalitySol_iff_minty`). -/
theorem nonLip_unique_vi_sol {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    GameTheory.IsVariationalInequalitySol (Set.Icc (0 : ℝ) a) nonLipMeanOp x ↔ x = 0 := by
  have hcont : ContinuousOn nonLipMeanOp (Set.Icc (0 : ℝ) a) :=
    lipschitz_nonLipMeanOp.continuous.continuousOn
  rw [GameTheory.isVariationalInequalitySol_iff_minty (convex_nonLipDomain a)
    (isMonotoneOperatorOn_nonLipMeanOp a) hcont, ← nonLip_unique_minty_sol ha x]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  have hsub : x - u = -(u - x) := by abel
  rw [hsub, inner_neg_right, neg_nonpos]

/-- Closed-form formula for the Hilbert metric projection onto a nonempty closed interval
`Set.Icc (0 : ℝ) a`: `hilbertProjection (Set.Icc 0 a) hne hcomp hconv z = max 0 (min z a)`. -/
theorem hilbertProjection_Icc_eq {a : ℝ} (hne : (Set.Icc (0 : ℝ) a).Nonempty)
    (hcomp : IsComplete (Set.Icc (0 : ℝ) a)) (hconv : Convex ℝ (Set.Icc (0 : ℝ) a)) (z : ℝ) :
    GameTheory.hilbertProjection (Set.Icc (0 : ℝ) a) hne hcomp hconv z = max 0 (min z a) := by
  have ha : 0 ≤ a := by
    obtain ⟨w, hw0, hwa⟩ := hne
    exact hw0.trans hwa
  symm
  rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
  refine ⟨⟨le_max_left _ _, max_le ha (min_le_right _ _)⟩, fun y hy ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rcases lt_or_ge z 0 with hz0 | hz0
  · have hmin : min z a = z := min_eq_left (hz0.le.trans ha)
    have hmax : max 0 z = 0 := max_eq_left hz0.le
    rw [hmin, hmax, sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hy.1 hz0.le
  · rcases le_or_gt z a with hza | hza
    · have hmin : min z a = z := min_eq_left hza
      have hmax : max 0 z = z := max_eq_right hz0
      rw [hmin, hmax, sub_self, mul_zero]
    · have hmin : min z a = a := min_eq_right hza.le
      have hmax : max 0 a = a := max_eq_right ha
      rw [hmin, hmax]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr hza.le)

end ConcreteVIP

section TrappingAndLowerBound

/-- Same-sample stochastic extragradient (S-SEG) iterate sequence `x_k` on `Set.Icc (0 : ℝ) a`
driven by sample sequence `ω : ℕ → Fin 2` and step-size sequences `γ, γHat : ℕ → ℝ`. -/
noncomputable def nonLipSSEGIter (a : ℝ) (ha : 0 ≤ a) (γ γHat : ℕ → ℝ) (x₀ : ℝ)
    (ω : ℕ → Fin 2) : ℕ → ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := nonLipSSEGIter a ha γ γHat x₀ ω k
    let xHat := GameTheory.hilbertProjection (Set.Icc (0 : ℝ) a)
      (nonLipDomain_nonempty ha) isClosed_Icc.isComplete (convex_Icc 0 a)
      (xk - γHat k * nonLipSampleOp (ω k) xk)
    GameTheory.hilbertProjection (Set.Icc (0 : ℝ) a)
      (nonLipDomain_nonempty ha) isClosed_Icc.isComplete (convex_Icc 0 a)
      (xk - γ k * nonLipSampleOp (ω k) xHat)

/-- Extrapolated S-SEG iterate `x̂_k` on `Set.Icc (0 : ℝ) a` at iteration `k`. -/
noncomputable def nonLipSSEGExtrap (a : ℝ) (ha : 0 ≤ a) (γ γHat : ℕ → ℝ) (x₀ : ℝ)
    (ω : ℕ → Fin 2) (k : ℕ) : ℝ :=
  let xk := nonLipSSEGIter a ha γ γHat x₀ ω k
  GameTheory.hilbertProjection (Set.Icc (0 : ℝ) a)
    (nonLipDomain_nonempty ha) isClosed_Icc.isComplete (convex_Icc 0 a)
    (xk - γHat k * nonLipSampleOp (ω k) xk)

/-- Initial iterate of `nonLipSSEGIter`. -/
@[simp, grind =]
lemma nonLipSSEGIter_zero (a : ℝ) (ha : 0 ≤ a) (γ γHat : ℕ → ℝ) (x₀ : ℝ) (ω : ℕ → Fin 2) :
    nonLipSSEGIter a ha γ γHat x₀ ω 0 = x₀ :=
  rfl

/-- Definitional unfolding of `nonLipSSEGExtrap`. -/
lemma nonLipSSEGExtrap_def (a : ℝ) (ha : 0 ≤ a) (γ γHat : ℕ → ℝ) (x₀ : ℝ) (ω : ℕ → Fin 2) :
    nonLipSSEGExtrap a ha γ γHat x₀ ω = fun k ↦
      GameTheory.hilbertProjection (Set.Icc (0 : ℝ) a)
        (nonLipDomain_nonempty ha) isClosed_Icc.isComplete (convex_Icc 0 a)
        (nonLipSSEGIter a ha γ γHat x₀ ω k -
          γHat k * nonLipSampleOp (ω k) (nonLipSSEGIter a ha γ γHat x₀ ω k)) :=
  rfl

/-- Evaluation of `nonLipSSEGExtrap` at step `k`. -/
@[simp, grind =]
lemma nonLipSSEGExtrap_apply (a : ℝ) (ha : 0 ≤ a) (γ γHat : ℕ → ℝ) (x₀ : ℝ) (ω : ℕ → Fin 2)
    (k : ℕ) :
    nonLipSSEGExtrap a ha γ γHat x₀ ω k =
      GameTheory.hilbertProjection (Set.Icc (0 : ℝ) a)
        (nonLipDomain_nonempty ha) isClosed_Icc.isComplete (convex_Icc 0 a)
        (nonLipSSEGIter a ha γ γHat x₀ ω k -
          γHat k * nonLipSampleOp (ω k) (nonLipSSEGIter a ha γ γHat x₀ ω k)) :=
  rfl

/-- Recursive step equation for `nonLipSSEGIter` at `k + 1` in terms of `nonLipSSEGExtrap`. -/
@[simp, grind =]
lemma nonLipSSEGIter_succ (a : ℝ) (ha : 0 ≤ a) (γ γHat : ℕ → ℝ) (x₀ : ℝ) (ω : ℕ → Fin 2)
    (k : ℕ) :
    nonLipSSEGIter a ha γ γHat x₀ ω (k + 1) =
      GameTheory.hilbertProjection (Set.Icc (0 : ℝ) a)
        (nonLipDomain_nonempty ha) isClosed_Icc.isComplete (convex_Icc 0 a)
        (nonLipSSEGIter a ha γ γHat x₀ ω k -
          γ k * nonLipSampleOp (ω k) (nonLipSSEGExtrap a ha γ γHat x₀ ω k)) :=
  rfl

/-- The trapping set `Set.Icc (1 : ℝ) a` is closed in `ℝ`. -/
theorem isClosed_trapSet (a : ℝ) : IsClosed (Set.Icc (1 : ℝ) a) :=
  isClosed_Icc

/-- The trapping set `Set.Icc (1 : ℝ) a` has strictly positive Lebesgue measure for `1 < a`. -/
theorem volume_trapSet_pos {a : ℝ} (ha : 1 < a) :
    0 < MeasureTheory.volume (Set.Icc (1 : ℝ) a) := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)

/-- The unique solution `0` does not lie in the trapping set `Set.Icc (1 : ℝ) a`. -/
theorem zero_notMem_trapSet (a : ℝ) : (0 : ℝ) ∉ Set.Icc (1 : ℝ) a := by
  simp

private lemma nonLipSSEGExtrap_mem_domain {a : ℝ} (ha : 0 ≤ a) (γ γHat : ℕ → ℝ) (x₀ : ℝ)
    (ω : ℕ → Fin 2) (k : ℕ) :
    nonLipSSEGExtrap a ha γ γHat x₀ ω k ∈ Set.Icc (0 : ℝ) a :=
  GameTheory.hilbertProjection_mem (Set.Icc (0 : ℝ) a)
    (nonLipDomain_nonempty ha) isClosed_Icc.isComplete (convex_Icc 0 a) _

private lemma nonLipSSEGExtrap_mem_trapSet_of_mem_of_zero {a : ℝ} (ha : 1 ≤ a) {γHat : ℝ}
    (hγHat : 0 ≤ γHat) {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) a) :
    GameTheory.hilbertProjection (Set.Icc (0 : ℝ) a)
        (nonLipDomain_nonempty (zero_le_one.trans ha)) isClosed_Icc.isComplete (convex_Icc 0 a)
        (x - γHat * nonLipSampleOp 0 x) ∈ Set.Icc (1 : ℝ) a := by
  rw [hilbertProjection_Icc_eq]
  have hx_nlt : ¬ (x < 1) := not_lt.mpr hx.1
  have hval : nonLipSampleOp 0 x = -1 := by simp [hx_nlt]
  rw [hval]
  have hge1 : 1 ≤ min (x - γHat * -1) a := le_min (by linarith [hx.1]) ha
  exact ⟨le_max_of_le_right hge1, max_le (zero_le_one.trans ha) (min_le_right _ _)⟩

/-- Trapping invariant on `Y = Set.Icc (1 : ℝ) a`: if `1 ≤ a`, `0 ≤ γ k ≤ γHat k` for all `k`,
and `x₀ ∈ Set.Icc (1 : ℝ) a`, then every S-SEG iterate remains in `Set.Icc (1 : ℝ) a`. -/
theorem nonLipSSEGIter_mem_trapSet {a : ℝ} (ha : 1 ≤ a) {γ γHat : ℕ → ℝ}
    (hγ : ∀ k, 0 ≤ γ k) (hγ_le : ∀ k, γ k ≤ γHat k) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (1 : ℝ) a) (ω : ℕ → Fin 2) (k : ℕ) :
    nonLipSSEGIter a (zero_le_one.trans ha) γ γHat x₀ ω k ∈ Set.Icc (1 : ℝ) a := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    have ha0 : 0 ≤ a := zero_le_one.trans ha
    rw [nonLipSSEGIter_succ, hilbertProjection_Icc_eq]
    set xk := nonLipSSEGIter a ha0 γ γHat x₀ ω k
    set xHat := nonLipSSEGExtrap a ha0 γ γHat x₀ ω k
    have hxk_nlt : ¬ (xk < 1) := not_lt.mpr ih.1
    have hγHat_nonneg : 0 ≤ γHat k := (hγ k).trans (hγ_le k)
    rcases (by omega : ω k = 0 ∨ ω k = 1) with hω | hω
    · have hxHat_mem : xHat ∈ Set.Icc (1 : ℝ) a := by
        dsimp only [xHat, nonLipSSEGExtrap_apply, xk]
        rw [hω]
        exact nonLipSSEGExtrap_mem_trapSet_of_mem_of_zero ha hγHat_nonneg ih
      have hxHat_nlt : ¬ (xHat < 1) := not_lt.mpr hxHat_mem.1
      have hval : nonLipSampleOp (ω k) xHat = -1 := by simp [hω, hxHat_nlt]
      rw [hval]
      have hge1 : 1 ≤ min (xk - γ k * -1) a := le_min (by linarith [ih.1, hγ k]) ha
      exact ⟨le_max_of_le_right hge1, max_le ha0 (min_le_right _ _)⟩
    · have hxk_val : nonLipSampleOp (ω k) xk = 3 := by simp [hω, hxk_nlt]
      have hxHat_eq : xHat = max 0 (min (xk - γHat k * 3) a) := by
        dsimp only [xHat, nonLipSSEGExtrap_apply, xk]
        rw [hilbertProjection_Icc_eq, hxk_val]
      rcases le_or_gt 1 xHat with hxHat_ge | hxHat_lt
      · have hmin_ge1 : 1 ≤ min (xk - γHat k * 3) a := by
          rw [hxHat_eq] at hxHat_ge
          rcases le_max_iff.mp hxHat_ge with h01 | hmin
          · linarith
          · exact hmin
        have hsub_ge1 : 1 ≤ xk - γHat k * 3 := hmin_ge1.trans (min_le_left _ _)
        have hxHat_nlt : ¬ (xHat < 1) := not_lt.mpr hxHat_ge
        have hval : nonLipSampleOp (ω k) xHat = 3 := by simp [hω, hxHat_nlt]
        rw [hval]
        have hstep_ge1 : 1 ≤ xk - γ k * 3 := by linarith [hγ_le k]
        have hstep_le_a : xk - γ k * 3 ≤ a := by linarith [ih.2, hγ k]
        have hmin_eq : min (xk - γ k * 3) a = xk - γ k * 3 := min_eq_left hstep_le_a
        rw [hmin_eq]
        exact ⟨le_max_of_le_right hstep_ge1, max_le ha0 hstep_le_a⟩
      · have hval : nonLipSampleOp (ω k) xHat = 0 := by simp [hω, hxHat_lt]
        rw [hval, mul_zero, sub_zero, min_eq_left ih.2,
          max_eq_right (zero_le_one.trans ih.1)]
        exact ih

/-- Pointwise indicator lower bound on the extrapolated S-SEG iterates: whenever `1 ≤ a`,
`0 ≤ γ k ≤ γHat k`, and `x₀ ∈ Set.Icc (1 : ℝ) a`, the `k`-th extrapolated iterate `x̂_k` satisfies
`1 ≤ x̂_k` when `ω k = 0` and `0 ≤ x̂_k` in general. -/
theorem nonLipSSEGExtrap_ge_indicator {a : ℝ} (ha : 1 ≤ a) {γ γHat : ℕ → ℝ}
    (hγ : ∀ k, 0 ≤ γ k) (hγ_le : ∀ k, γ k ≤ γHat k) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (1 : ℝ) a) (ω : ℕ → Fin 2) (k : ℕ) :
    (if ω k = 0 then (1 : ℝ) else 0) ≤
      nonLipSSEGExtrap a (zero_le_one.trans ha) γ γHat x₀ ω k := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  by_cases hω : ω k = 0
  · simp only [hω, ↓reduceIte, nonLipSSEGExtrap_apply]
    have hxk := nonLipSSEGIter_mem_trapSet ha hγ hγ_le hx₀ ω k
    exact nonLipSSEGExtrap_mem_trapSet_of_mem_of_zero ha ((hγ k).trans (hγ_le k)) hxk |>.1
  · simp only [hω, ↓reduceIte]
    exact (nonLipSSEGExtrap_mem_domain ha0 γ γHat x₀ ω k).1

/-- General-`a` (`a ≥ 2`) trapping counterexample: for any positive step-size sequences `γ, γHat`
with `γ k ≤ γHat k`, the concrete 1D stochastic VIP on `X = Set.Icc (0 : ℝ) a` satisfies mean
monotonicity, `1`-Lipschitzness of the mean operator, unbiasedness under uniform `Fin 2` sampling,
bounded variance `≤ a ^ 2`, unique solution `x⋆ = 0`, non-Lipschitzness of both sample operators,
and on the closed positive-measure trapping set `Y = Set.Icc (1 : ℝ) a` avoiding `0`, every
initialization `x₀ ∈ Y` keeps all S-SEG iterates inside `Y` and yields an almost-sure `liminf`
ergodic average lower bound of `1 / 2`. -/
theorem nonLip_positive_measure_of_two_le
    {a : ℝ} (ha : 2 ≤ a) {γ γHat : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (hγ_le : ∀ k, γ k ≤ γHat k) :
    let Q : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ
    let μ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ ↦ Q
    IsCompact (Set.Icc (0 : ℝ) a) ∧
      Convex ℝ (Set.Icc (0 : ℝ) a) ∧
      GameTheory.IsMonotoneOperatorOn (Set.Icc (0 : ℝ) a) nonLipMeanOp ∧
      LipschitzWith 1 nonLipMeanOp ∧
      (∀ x : ℝ, ∫ i : Fin 2, nonLipSampleOp i x ∂Q = nonLipMeanOp x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) a, ∀ i : Fin 2,
        ‖nonLipMeanOp x - nonLipSampleOp i x‖ ^ 2 ≤ a ^ 2) ∧
      (∀ x : ℝ, (x ∈ Set.Icc (0 : ℝ) a ∧
        ∀ u ∈ Set.Icc (0 : ℝ) a, inner ℝ (nonLipMeanOp u) (x - u) ≤ 0) ↔ x = 0) ∧
      (∀ i : Fin 2, ¬ ∃ L : NNReal, LipschitzOnWith L (nonLipSampleOp i) (Set.Icc 0 a)) ∧
      IsClosed (Set.Icc (1 : ℝ) a) ∧
      Set.Icc (1 : ℝ) a ⊆ Set.Icc (0 : ℝ) a ∧
      0 < MeasureTheory.volume (Set.Icc (1 : ℝ) a) ∧
      (0 : ℝ) ∉ Set.Icc (1 : ℝ) a ∧
      ∀ x₀ ∈ Set.Icc (1 : ℝ) a,
        (∀ ω k, nonLipSSEGIter a (by linarith) γ γHat x₀ ω k ∈ Set.Icc (1 : ℝ) a) ∧
        (∀ᵐ ω ∂μ,
          Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
            (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ *
              ∑ k ∈ Finset.range (N + 1),
                nonLipSSEGExtrap a (by linarith) γ γHat x₀ ω k) ∧
          (1 / 2 : ℝ) ≤ Filter.liminf
            (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ *
              ∑ k ∈ Finset.range (N + 1),
                nonLipSSEGExtrap a (by linarith) γ γHat x₀ ω k)
            Filter.atTop) := by
  intro Q μ
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  have hγ0 : ∀ k, 0 ≤ γ k := fun k ↦ (hγ k).le
  refine ⟨isCompact_nonLipDomain a, convex_nonLipDomain a,
    isMonotoneOperatorOn_nonLipMeanOp a, lipschitz_nonLipMeanOp,
    nonLipMeanOp_eq_integral_uniformOn, fun _ hx i ↦ nonLipSampleOp_variance_le ha hx i,
    nonLip_unique_minty_sol ha0, not_lipschitz_nonLipSampleOp ha, isClosed_trapSet a,
    Set.Icc_subset_Icc_left zero_le_one, volume_trapSet_pos (by linarith),
    zero_notMem_trapSet a, fun x₀ hx₀ ↦ ⟨nonLipSSEGIter_mem_trapSet ha1 hγ0 hγ_le hx₀, ?_⟩⟩
  let ind : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 0
  have hint_ind : Integrable ind Q := Integrable.of_finite
  have hmean_ind : ∫ i : Fin 2, ind i ∂Q = (1 / 2 : ℝ) := by
    rw [integral_fintype hint_ind, Fin.sum_univ_two, uniformOn_fin2_real_singleton 0]
    simp [ind]
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi Q hint_ind
  rw [hmean_ind] at hslln
  filter_upwards [hslln] with ω hω
  let avg : ℕ → ℝ := fun N ↦
    ((N : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1), nonLipSSEGExtrap a ha0 γ γHat x₀ ω k
  let indAvg : ℕ → ℝ := fun N ↦
    ((N : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1), ind (ω k)
  have havg_nonneg : ∀ N, 0 ≤ avg N := fun N ↦
    mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun k _ ↦ (nonLipSSEGExtrap_mem_domain ha0 γ γHat x₀ ω k).1)
  have havg_le_a : ∀ N, avg N ≤ a := by
    intro N
    have hsum : ∑ k ∈ Finset.range (N + 1), nonLipSSEGExtrap a ha0 γ γHat x₀ ω k ≤
        ((N : ℝ) + 1) * a := by
      calc ∑ k ∈ Finset.range (N + 1), nonLipSSEGExtrap a ha0 γ γHat x₀ ω k
          ≤ ∑ _ ∈ Finset.range (N + 1), a :=
            Finset.sum_le_sum fun k _ ↦ (nonLipSSEGExtrap_mem_domain ha0 γ γHat x₀ ω k).2
        _ = ((N : ℝ) + 1) * a := by simp [nsmul_eq_mul]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    calc avg N = ((N : ℝ) + 1)⁻¹ *
          ∑ k ∈ Finset.range (N + 1), nonLipSSEGExtrap a ha0 γ γHat x₀ ω k := rfl
      _ ≤ ((N : ℝ) + 1)⁻¹ * (((N : ℝ) + 1) * a) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = a := inv_mul_cancel_left₀ hpos.ne' a
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop avg :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall havg_nonneg)⟩
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop avg :=
    ⟨a, Filter.eventually_map.mpr (Filter.Eventually.of_forall havg_le_a)⟩
  refine ⟨hbdd_ge, ?_⟩
  have hind_tendsto : Filter.Tendsto indAvg Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    have hshift : Filter.Tendsto (fun N : ℕ ↦ N + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_add_atTop_nat 1
    have hcomp := hω.comp hshift
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, smul_eq_mul] using hcomp
  have hle_avg : ∀ N, indAvg N ≤ avg N := fun N ↦
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ nonLipSSEGExtrap_ge_indicator ha1 hγ0 hγ_le hx₀ ω k)
      (inv_nonneg.mpr (by positivity))
  have hlim_ind : Filter.liminf indAvg Filter.atTop = (1 / 2 : ℝ) := hind_tendsto.liminf_eq
  calc (1 / 2 : ℝ) = Filter.liminf indAvg Filter.atTop := hlim_ind.symm
    _ ≤ Filter.liminf avg Filter.atTop :=
      Filter.liminf_le_liminf (Filter.Eventually.of_forall hle_avg)
        hind_tendsto.isBoundedUnder_ge hbdd_le.isCoboundedUnder_ge

/-- For any positive step-size sequences `γ, γHat : ℕ → ℝ` satisfying `γ k ≤ γHat k` for all
`k`, the concrete 1D stochastic VIP on `X = Set.Icc (0 : ℝ) 2` satisfies monotonicity and
`1`-Lipschitzness of the mean operator `nonLipMeanOp`, unbiasedness under uniform sampling on
`Fin 2`, bounded variance `≤ 2 ^ 2`, unique Minty solution `x⋆ = 0`, non-Lipschitzness of both
stochastic sample realizations, and on the closed positive-measure subset `Y = Set.Icc (1 : ℝ) 2`
(`0 ∉ Y`), every initialization `x₀ ∈ Y` traps all S-SEG iterates in `Y` and guarantees
`(1 / 2 : ℝ) ≤ liminf` of the averaged extrapolated iterates almost surely. -/
theorem same_sample_nonlipschitz_realizations_positive_measure
    {γ γHat : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (hγ_le : ∀ k, γ k ≤ γHat k) :
    let Q : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ
    let μ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ ↦ Q
    IsCompact (Set.Icc (0 : ℝ) 2) ∧
      Convex ℝ (Set.Icc (0 : ℝ) 2) ∧
      GameTheory.IsMonotoneOperatorOn (Set.Icc (0 : ℝ) 2) nonLipMeanOp ∧
      LipschitzWith 1 nonLipMeanOp ∧
      (∀ x : ℝ, ∫ i : Fin 2, nonLipSampleOp i x ∂Q = nonLipMeanOp x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ i : Fin 2,
        ‖nonLipMeanOp x - nonLipSampleOp i x‖ ^ 2 ≤ (2 : ℝ) ^ 2) ∧
      (∀ x : ℝ, (x ∈ Set.Icc (0 : ℝ) 2 ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 2, inner ℝ (nonLipMeanOp u) (x - u) ≤ 0) ↔ x = 0) ∧
      (∀ i : Fin 2, ¬ ∃ L : NNReal, LipschitzOnWith L (nonLipSampleOp i) (Set.Icc 0 2)) ∧
      IsClosed (Set.Icc (1 : ℝ) 2) ∧
      Set.Icc (1 : ℝ) 2 ⊆ Set.Icc (0 : ℝ) 2 ∧
      0 < MeasureTheory.volume (Set.Icc (1 : ℝ) 2) ∧
      (0 : ℝ) ∉ Set.Icc (1 : ℝ) 2 ∧
      ∀ x₀ ∈ Set.Icc (1 : ℝ) 2,
        (∀ ω k, nonLipSSEGIter 2 (by norm_num) γ γHat x₀ ω k ∈ Set.Icc (1 : ℝ) 2) ∧
        (∀ᵐ ω ∂μ,
          Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
            (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ *
              ∑ k ∈ Finset.range (N + 1),
                nonLipSSEGExtrap 2 (by norm_num) γ γHat x₀ ω k) ∧
          (1 / 2 : ℝ) ≤ Filter.liminf
            (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ *
              ∑ k ∈ Finset.range (N + 1),
                nonLipSSEGExtrap 2 (by norm_num) γ γHat x₀ ω k)
            Filter.atTop) :=
  nonLip_positive_measure_of_two_le (a := 2) le_rfl hγ hγ_le

end TrappingAndLowerBound

section FiltrationAndCondExp

/-- Natural history filtration `ℱ_k = σ(ω₀, …, ω_{k-1})` on the sample path space `ℕ → Fin 2`. -/
def nonLipFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin 2)) where
  seq k := MeasurableSpace.comap (Set.Iio k).domRestrict MeasurableSpace.pi
  mono' i j hij := by
    dsimp only
    have hsub : Set.Iio i ⊆ Set.Iio j := fun _ h ↦ lt_of_lt_of_le h hij
    have hcomp : (Set.Iio i).domRestrict (π := fun _ : ℕ ↦ Fin 2) =
        (fun f x ↦ f ⟨x.1, hsub x.2⟩) ∘ (Set.Iio j).domRestrict := by
      ext ω x
      rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_eval fun x ↦ measurable_pi_apply _).comap_le
  le' k := (Set.measurable_restrict (Set.Iio k)).comap_le

/-- Definitional unfolding of the sequence underlying `nonLipFiltration`. -/
lemma nonLipFiltration_def :
    (nonLipFiltration : ℕ → MeasurableSpace (ℕ → Fin 2)) =
      fun k ↦ MeasurableSpace.comap (Set.Iio k).domRestrict MeasurableSpace.pi :=
  rfl

/-- Definitional evaluation of `nonLipFiltration` at step `k`. -/
@[simp, grind =]
lemma nonLipFiltration_apply (k : ℕ) :
    nonLipFiltration k = MeasurableSpace.comap (Set.Iio k).domRestrict MeasurableSpace.pi :=
  rfl

private lemma measurable_coord_nonLipFiltration_succ (k : ℕ) :
    Measurable[nonLipFiltration (k + 1)] (fun ω : ℕ → Fin 2 ↦ ω k) := by
  have hcomp : (fun ω : ℕ → Fin 2 ↦ ω k) =
      (fun f : ↥(Set.Iio (k + 1)) → Fin 2 ↦ f ⟨k, Nat.lt_succ_self k⟩) ∘
        (Set.Iio (k + 1)).domRestrict := rfl
  rw [nonLipFiltration_apply, hcomp]
  have hdom : Measurable[MeasurableSpace.comap (Set.Iio (k + 1)).domRestrict MeasurableSpace.pi]
      ((Set.Iio (k + 1)).domRestrict (π := fun _ : ℕ ↦ Fin 2)) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply _).comp hdom

private lemma measurable_nonLipSampleOp_fixed (i : Fin 2) :
    Measurable (nonLipSampleOp i) := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ measurable_const
    exact measurable_const.mul measurable_id
  · exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const

private lemma measurable_nonLipSampleOp_pair :
    Measurable (fun p : Fin 2 × ℝ ↦ nonLipSampleOp p.1 p.2) := by
  have heq : (fun p : Fin 2 × ℝ ↦ nonLipSampleOp p.1 p.2) =
      fun p ↦ if p.1 = 0 then nonLipSampleOp 0 p.2 else nonLipSampleOp 1 p.2 := by
    ext p
    rcases (by omega : p.1 = 0 ∨ p.1 = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((measurable_nonLipSampleOp_fixed 0).comp measurable_snd)
    ((measurable_nonLipSampleOp_fixed 1).comp measurable_snd)

private lemma measurable_nonLipProj {a : ℝ} (ha : 0 ≤ a) :
    Measurable (GameTheory.hilbertProjection (Set.Icc (0 : ℝ) a)
      (nonLipDomain_nonempty ha) isClosed_Icc.isComplete (convex_Icc 0 a)) :=
  (GameTheory.continuous_hilbertProjection (Set.Icc (0 : ℝ) a)
    (nonLipDomain_nonempty ha) isClosed_Icc.isComplete (convex_Icc 0 a)).measurable

/-- Each S-SEG iterate `ω ↦ nonLipSSEGIter a ha γ γHat x₀ ω k` is strongly measurable with
respect to `nonLipFiltration k` (it depends only on `ω 0, …, ω (k - 1)`). -/
theorem nonLipSSEGIter_stronglyMeasurable {a : ℝ} (ha : 0 ≤ a) (γ γHat : ℕ → ℝ) (x₀ : ℝ)
    (k : ℕ) :
    StronglyMeasurable[nonLipFiltration k]
      (fun ω : ℕ → Fin 2 ↦ nonLipSSEGIter a ha γ γHat x₀ ω k) := by
  suffices h : Measurable[nonLipFiltration k]
      (fun ω : ℕ → Fin 2 ↦ nonLipSSEGIter a ha γ γHat x₀ ω k) from
    h.stronglyMeasurable
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hxk : Measurable[nonLipFiltration (k + 1)]
        (fun ω ↦ nonLipSSEGIter a ha γ γHat x₀ ω k) :=
      ih.mono (nonLipFiltration.mono (Nat.le_succ k)) le_rfl
    have hωk : Measurable[nonLipFiltration (k + 1)] (fun ω : ℕ → Fin 2 ↦ ω k) :=
      measurable_coord_nonLipFiltration_succ k
    have hFk : Measurable[nonLipFiltration (k + 1)]
        (fun ω ↦ nonLipSampleOp (ω k) (nonLipSSEGIter a ha γ γHat x₀ ω k)) :=
      measurable_nonLipSampleOp_pair.comp (hωk.prodMk hxk)
    have hxHat : Measurable[nonLipFiltration (k + 1)]
        (fun ω ↦ nonLipSSEGExtrap a ha γ γHat x₀ ω k) := by
      have hsub : Measurable[nonLipFiltration (k + 1)]
          (fun ω ↦ nonLipSSEGIter a ha γ γHat x₀ ω k -
            γHat k * nonLipSampleOp (ω k) (nonLipSSEGIter a ha γ γHat x₀ ω k)) :=
        hxk.sub (hFk.const_mul (γHat k))
      simpa only [Function.comp_def, nonLipSSEGExtrap_apply] using
        (measurable_nonLipProj ha).comp hsub
    have hFxHat : Measurable[nonLipFiltration (k + 1)]
        (fun ω ↦ nonLipSampleOp (ω k) (nonLipSSEGExtrap a ha γ γHat x₀ ω k)) :=
      measurable_nonLipSampleOp_pair.comp (hωk.prodMk hxHat)
    have hsub2 : Measurable[nonLipFiltration (k + 1)]
        (fun ω ↦ nonLipSSEGIter a ha γ γHat x₀ ω k -
          γ k * nonLipSampleOp (ω k) (nonLipSSEGExtrap a ha γ γHat x₀ ω k)) :=
      hxk.sub (hFxHat.const_mul (γ k))
    simpa only [Function.comp_def, nonLipSSEGIter_succ] using
      (measurable_nonLipProj ha).comp hsub2

private lemma nonLipSSEGIter_mem_domain {a : ℝ} (ha : 0 ≤ a) (γ γHat : ℕ → ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) a) (ω : ℕ → Fin 2) (k : ℕ) :
    nonLipSSEGIter a ha γ γHat x₀ ω k ∈ Set.Icc (0 : ℝ) a := by
  cases k with
  | zero => exact hx₀
  | succ k =>
    rw [nonLipSSEGIter_succ]
    exact GameTheory.hilbertProjection_mem (Set.Icc (0 : ℝ) a)
      (nonLipDomain_nonempty ha) isClosed_Icc.isComplete (convex_Icc 0 a) _

private lemma norm_nonLipSampleOp_le {a : ℝ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) a) (i : Fin 2) :
    ‖nonLipSampleOp i x‖ ≤ max (2 * a) 3 := by
  rw [Real.norm_eq_abs]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · by_cases hlt : x < 1
    · have h0 : nonLipSampleOp 0 x = 2 * x := by simp [hlt]
      rw [h0, abs_of_nonneg (mul_nonneg (by norm_num) hx.1)]
      exact le_trans (by linarith [hx.2]) (le_max_left (2 * a) 3)
    · have h0 : nonLipSampleOp 0 x = -1 := by simp [hlt]
      rw [h0]
      exact le_trans (by norm_num) (le_max_right (2 * a) 3)
  · by_cases hlt : x < 1
    · have h1 : nonLipSampleOp 1 x = 0 := by simp [hlt]
      rw [h1]
      exact le_trans (by norm_num) (le_max_right (2 * a) 3)
    · have h1 : nonLipSampleOp 1 x = 3 := by simp [hlt]
      rw [h1]
      exact le_trans (by norm_num) (le_max_right (2 * a) 3)

private lemma indep_coord_nonLipFiltration (k : ℕ) :
    let Q : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ
    let μ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ ↦ Q
    Indep (MeasurableSpace.comap (fun ω : ℕ → Fin 2 ↦ ω k) inferInstance)
      (nonLipFiltration k) μ := by
  intro Q μ
  have hdisj : Disjoint ({k} : Set ℕ) (Set.Iio k) :=
    Set.disjoint_singleton_left.mpr (lt_irrefl k)
  have hind : IndepFun (fun ω : ℕ → Fin 2 ↦ ({k} : Set ℕ).domRestrict ω)
      (fun ω : ℕ → Fin 2 ↦ (Set.Iio k).domRestrict ω) μ :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ ↦ Q) hdisj
  have hcoord : IndepFun (fun ω : ℕ → Fin 2 ↦ ω k)
      (fun ω : ℕ → Fin 2 ↦ (Set.Iio k).domRestrict ω) μ := by
    have hcomp : (fun ω : ℕ → Fin 2 ↦ ω k) =
        (fun f : ↥({k} : Set ℕ) → Fin 2 ↦ f ⟨k, rfl⟩) ∘ ({k} : Set ℕ).domRestrict := rfl
    rw [hcomp]
    exact hind.comp (measurable_pi_apply _) measurable_id
  simpa only [IndepFun_iff_Indep, nonLipFiltration_apply] using hcoord

/-- Conditional unbiasedness with respect to the natural history filtration `nonLipFiltration`:
for any `x₀ ∈ Set.Icc (0 : ℝ) a`, the conditional expectation of `nonLipSampleOp (ω k) (x_k ω)`
given `nonLipFiltration k` equals `nonLipMeanOp (x_k ω)` almost surely under the i.i.d. uniform
process measure. -/
theorem nonLipSampleOp_condExp_eq {a : ℝ} (ha : 0 ≤ a) (γ γHat : ℕ → ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) a) (k : ℕ) :
    let Q : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ
    let μ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ ↦ Q
    μ[fun ω ↦ nonLipSampleOp (ω k) (nonLipSSEGIter a ha γ γHat x₀ ω k) | nonLipFiltration k]
      =ᵐ[μ] fun ω ↦ nonLipMeanOp (nonLipSSEGIter a ha γ γHat x₀ ω k) := by
  intro Q μ
  have heval_mp : MeasurePreserving (fun ω : ℕ → Fin 2 ↦ ω k) μ Q :=
    measurePreserving_eval_infinitePi (fun _ ↦ Q) k
  let ind0 : (ℕ → Fin 2) → ℝ := fun ω ↦ if ω k = 0 then 1 else 0
  let ind1 : (ℕ → Fin 2) → ℝ := fun ω ↦ if ω k = 1 then 1 else 0
  have hint_ind0_eq : ∫ ω, ind0 ω ∂μ = (1 / 2 : ℝ) := by
    have hmap := integral_map (measurable_pi_apply k).aemeasurable
      (f := fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
      (measurable_of_finite _).aestronglyMeasurable (μ := μ)
    rw [heval_mp.map_eq] at hmap
    rw [← hmap, integral_fintype Integrable.of_finite, Fin.sum_univ_two,
      uniformOn_fin2_real_singleton 0]
    simp
  have hint_ind1_eq : ∫ ω, ind1 ω ∂μ = (1 / 2 : ℝ) := by
    have hmap := integral_map (measurable_pi_apply k).aemeasurable
      (f := fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)
      (measurable_of_finite _).aestronglyMeasurable (μ := μ)
    rw [heval_mp.map_eq] at hmap
    rw [← hmap, integral_fintype Integrable.of_finite, Fin.sum_univ_two,
      uniformOn_fin2_real_singleton 1]
    simp
  let m₁ : MeasurableSpace (ℕ → Fin 2) :=
    MeasurableSpace.comap (fun ω : ℕ → Fin 2 ↦ ω k) inferInstance
  have hm₁ : m₁ ≤ MeasurableSpace.pi := (measurable_pi_apply k).comap_le
  have hm₀ : nonLipFiltration k ≤ MeasurableSpace.pi := nonLipFiltration.le k
  have hind : Indep m₁ (nonLipFiltration k) μ := indep_coord_nonLipFiltration k
  let xk : (ℕ → Fin 2) → ℝ := fun ω ↦ nonLipSSEGIter a ha γ γHat x₀ ω k
  have hxk_sm : StronglyMeasurable[nonLipFiltration k] xk :=
    nonLipSSEGIter_stronglyMeasurable ha γ γHat x₀ k
  have hcoord_m1 : Measurable[m₁] (fun ω : ℕ → Fin 2 ↦ ω k) := Measurable.of_comap_le le_rfl
  have hind0_m1 : StronglyMeasurable[m₁] ind0 :=
    ((measurable_const.ite (measurableSet_singleton 0) measurable_const).comp
      hcoord_m1).stronglyMeasurable
  have hind1_m1 : StronglyMeasurable[m₁] ind1 :=
    ((measurable_const.ite (measurableSet_singleton 1) measurable_const).comp
      hcoord_m1).stronglyMeasurable
  have hind0_int : Integrable ind0 μ :=
    Integrable.of_bound (hind0_m1.mono hm₁).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [ind0]; split_ifs <;> norm_num)
  have hind1_int : Integrable ind1 μ :=
    Integrable.of_bound (hind1_m1.mono hm₁).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [ind1]; split_ifs <;> norm_num)
  have hf0_sm : StronglyMeasurable[nonLipFiltration k] (fun ω ↦ nonLipSampleOp 0 (xk ω)) :=
    (measurable_nonLipSampleOp_fixed 0).stronglyMeasurable.comp_measurable hxk_sm.measurable
  have hf1_sm : StronglyMeasurable[nonLipFiltration k] (fun ω ↦ nonLipSampleOp 1 (xk ω)) :=
    (measurable_nonLipSampleOp_fixed 1).stronglyMeasurable.comp_measurable hxk_sm.measurable
  have hf0_bd : ∀ᵐ ω ∂μ, ‖nonLipSampleOp 0 (xk ω)‖ ≤ max (2 * a) 3 :=
    Filter.Eventually.of_forall fun ω ↦
      norm_nonLipSampleOp_le (nonLipSSEGIter_mem_domain ha γ γHat hx₀ ω k) 0
  have hf1_bd : ∀ᵐ ω ∂μ, ‖nonLipSampleOp 1 (xk ω)‖ ≤ max (2 * a) 3 :=
    Filter.Eventually.of_forall fun ω ↦
      norm_nonLipSampleOp_le (nonLipSSEGIter_mem_domain ha γ γHat hx₀ ω k) 1
  have hprod0_int : Integrable (fun ω ↦ nonLipSampleOp 0 (xk ω) * ind0 ω) μ :=
    hind0_int.bdd_mul (hf0_sm.mono hm₀).aestronglyMeasurable hf0_bd
  have hprod1_int : Integrable (fun ω ↦ nonLipSampleOp 1 (xk ω) * ind1 ω) μ :=
    hind1_int.bdd_mul (hf1_sm.mono hm₀).aestronglyMeasurable hf1_bd
  have hsplit : (fun ω ↦ nonLipSampleOp (ω k) (xk ω)) =
      (fun ω ↦ nonLipSampleOp 0 (xk ω) * ind0 ω) +
        (fun ω ↦ nonLipSampleOp 1 (xk ω) * ind1 ω) := by
    ext ω
    dsimp only [Pi.add_apply, ind0, ind1]
    rcases (by omega : ω k = 0 ∨ ω k = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hpull0 := condExp_stronglyMeasurable_mul_of_bound hm₀ hf0_sm hind0_int (max (2 * a) 3) hf0_bd
  have hpull1 := condExp_stronglyMeasurable_mul_of_bound hm₀ hf1_sm hind1_int (max (2 * a) 3) hf1_bd
  have hce0 : μ[ind0 | nonLipFiltration k] =ᵐ[μ] fun _ ↦ (1 / 2 : ℝ) := by
    simpa only [hint_ind0_eq] using condExp_indep_eq hm₁ hm₀ hind0_m1 hind
  have hce1 : μ[ind1 | nonLipFiltration k] =ᵐ[μ] fun _ ↦ (1 / 2 : ℝ) := by
    simpa only [hint_ind1_eq] using condExp_indep_eq hm₁ hm₀ hind1_m1 hind
  have hadd := condExp_add hprod0_int hprod1_int (nonLipFiltration k)
  rw [hsplit]
  filter_upwards [hadd, hpull0, hpull1, hce0, hce1] with ω hω_add hω_p0 hω_p1 hω_c0 hω_c1
  have hω_p0' : μ[fun ω' ↦ nonLipSampleOp 0 (xk ω') * ind0 ω' | nonLipFiltration k] ω =
      nonLipSampleOp 0 (xk ω) * μ[ind0 | nonLipFiltration k] ω := hω_p0
  have hω_p1' : μ[fun ω' ↦ nonLipSampleOp 1 (xk ω') * ind1 ω' | nonLipFiltration k] ω =
      nonLipSampleOp 1 (xk ω) * μ[ind1 | nonLipFiltration k] ω := hω_p1
  rw [hω_add, Pi.add_apply, hω_p0', hω_p1', hω_c0, hω_c1, nonLipMeanOp_eq_avg]
  ring

/-- Conditional variance bound with respect to `nonLipFiltration`: for `2 ≤ a` and
`x₀ ∈ Set.Icc (0 : ℝ) a`, the conditional expected squared deviation given `nonLipFiltration k` is
at most `a ^ 2` almost surely. -/
theorem nonLipSampleOp_condExp_variance_le {a : ℝ} (ha : 2 ≤ a) (γ γHat : ℕ → ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) a) (k : ℕ) :
    let Q : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ
    let μ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ ↦ Q
    μ[fun ω ↦ ‖nonLipMeanOp (nonLipSSEGIter a (by linarith) γ γHat x₀ ω k) -
        nonLipSampleOp (ω k) (nonLipSSEGIter a (by linarith) γ γHat x₀ ω k)‖ ^ 2 |
        nonLipFiltration k] ≤ᵐ[μ] fun _ ↦ a ^ 2 := by
  intro Q μ
  have ha0 : 0 ≤ a := by linarith
  let xk : (ℕ → Fin 2) → ℝ := fun ω ↦ nonLipSSEGIter a ha0 γ γHat x₀ ω k
  have hm₀ : nonLipFiltration k ≤ MeasurableSpace.pi := nonLipFiltration.le k
  have hxk_m : Measurable xk := (nonLipSSEGIter_stronglyMeasurable ha0 γ γHat x₀ k).measurable.mono
    hm₀ le_rfl
  have hvar_m : Measurable (fun ω ↦ ‖nonLipMeanOp (xk ω) - nonLipSampleOp (ω k) (xk ω)‖ ^ 2) := by
    have hmean_m : Measurable (fun ω ↦ nonLipMeanOp (xk ω)) :=
      lipschitz_nonLipMeanOp.continuous.measurable.comp hxk_m
    have hsamp_m : Measurable (fun ω ↦ nonLipSampleOp (ω k) (xk ω)) :=
      measurable_nonLipSampleOp_pair.comp ((measurable_pi_apply k).prodMk hxk_m)
    exact ((hmean_m.sub hsamp_m).norm).pow_const 2
  have hpt : ∀ ω, ‖nonLipMeanOp (xk ω) - nonLipSampleOp (ω k) (xk ω)‖ ^ 2 ≤ a ^ 2 := fun ω ↦
    nonLipSampleOp_variance_le ha (nonLipSSEGIter_mem_domain ha0 γ γHat hx₀ ω k) (ω k)
  have hvar_int : Integrable (fun ω ↦ ‖nonLipMeanOp (xk ω) - nonLipSampleOp (ω k) (xk ω)‖ ^ 2)
      μ := by
    refine Integrable.of_bound hvar_m.aestronglyMeasurable (a ^ 2) (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt ω
  have hmono := condExp_mono (m := nonLipFiltration k) hvar_int (integrable_const (a ^ 2))
    (Filter.Eventually.of_forall hpt)
  have hconst : μ[fun _ : ℕ → Fin 2 ↦ a ^ 2 | nonLipFiltration k] = fun _ ↦ a ^ 2 :=
    condExp_const hm₀ (a ^ 2)
  exact hmono.trans (Filter.Eventually.of_forall fun ω ↦ le_of_eq (congrFun hconst ω))

end FiltrationAndCondExp

end Papers.arxiv_2608_06182
