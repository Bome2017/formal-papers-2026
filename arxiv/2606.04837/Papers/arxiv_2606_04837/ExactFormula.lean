module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Deelan Cunden, Noemi Cuppone,
   Giovanni Gramegna, Pierpaolo Vivo, "Maximal Minimal Spacing for Random Points",
   arXiv:2606.04837, https://arxiv.org/abs/2606.04837, DOI:
   https://doi.org/10.1007/s10955-026-03680-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04837.Defs
public import Papers.arxiv_2606_04837.ResetWalk
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Analysis.Analytic.OfScalars

/-!
# First-Passage PGF, Distribution-Free Exact Formula, and Cauchy Integral

Formalizes the first-passage PGF `p_s(z)`, the distribution-free exact formula (`thm:main`),
the telescopic representation and entire-analyticity criterion (`lem:telescopic`), and the
Cauchy integral formulas (`eq:P`) for `S^* \ge s` and `S^* < s` from Sections 3.1 and 6 of
`MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`).

## Main declarations

* `firstPassageProb`, `tauPgf`, `tauPgfReal`, `tauPowerSeries`: first-passage PMF, complex and
  real PGFs, and formal power series, plus `TauCeti.Probability.pgf` bridge and unit-disk
  analyticity (`tauPgfReal_eq_pgf_firstPassageNat`, `hasFPowerSeriesOnBall_tauPgf_unit`).
* `coeff_pow_tauPowerSeries_eq`, `maxMinSpacing_ge_eq_sum_coeff`,
  `maxMinSpacing_ge_eq_coeff_powerSeries`: distribution-free exact formula (`thm:main`).
* `firstPassageProb_eq_sub`, `tauPgf_eq_telescopic`, `prob_walkPos_lt_le_binomial_sum`,
  `prob_walkPos_lt_superexp_decay`, `analyticOnNhd_tauPgf`, `differentiable_tauPgf`:
  telescopic formula (`lem:telescopic`) and entire analyticity under `0 < T 0` a.e.
* `maxMinSpacing_ge_eq_circleIntegral`, `maxMinSpacing_lt_eq_neg_circleIntegral`:
  Cauchy integral representations inside and outside the unit circle (`eq:P`).

## Source correspondence

`MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`):
* `\label{eq:pgf_tau^s}` (L429–436): `firstPassageProb`, `tauPgf`, `tauPgfReal`, `tauPowerSeries`,
  `hasSum_tauPgf_of_norm_le_one`, `tauPgfReal_eq_pgf_firstPassageNat`,
  `hasFPowerSeriesOnBall_tauPgf_unit`.
* `\label{thm:main}`, `\label{eq:main}` (L440–448, L1018–1043): `coeff_pow_tauPowerSeries_eq`,
  `maxMinSpacing_ge_eq_sum_coeff`, `maxMinSpacing_ge_eq_coeff_mul_mk_one`,
  `maxMinSpacing_ge_eq_coeff_powerSeries`.
* `\label{lem:telescopic}`, `\label{eq:pgf-telescopic}` (L453–468, L1045–1150):
  `firstPassageProb_eq_sub`, `tauPgf_eq_telescopic`, `prob_walkPos_lt_le_binomial_sum`,
  `prob_walkPos_lt_superexp_decay`, `summable_tauPgf_of_ae_pos`, `tauPgf_eq_telescopic_of_ae_pos`,
  `hasFPowerSeriesOnBall_tauPgf_of_ae_pos`, `analyticOnNhd_tauPgf`, `differentiable_tauPgf`,
  `iteratedDeriv_tauPgf_zero`, `analyticOnNhd_tauPgfReal`, `differentiable_tauPgfReal`,
  `contDiff_tauPgfReal`.
* `\label{eq:P}` (L492–499, L1156–1162, L1278–1298): `maxMinSpacing_ge_eq_circleIntegral`,
  `maxMinSpacing_lt_eq_neg_circleIntegral`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Complex Metric Function
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2606_04837

private theorem ae_forall_nonneg_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω) :
    ∀ᵐ ω ∂P, ∀ n, 0 ≤ T n ω := by
  refine ae_all_iff.mpr fun n ↦ ?_
  rw [ae_iff]
  have hlt0 : P {ω | T 0 ω < 0} = 0 := by simpa [ae_iff, not_le] using hnn
  have hlt_n : P {ω | T n ω < 0} = 0 :=
    ((hid n).measure_mem_eq measurableSet_Iio).trans hlt0
  simpa [not_le] using hlt_n

private theorem ae_pos_iff_ae_nonneg_and_measure_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} :
    (∀ᵐ ω ∂P, 0 < X ω) ↔ (∀ᵐ ω ∂P, 0 ≤ X ω) ∧ P {ω | X ω = 0} = 0 := by
  refine ⟨fun h ↦ ⟨h.mono fun _ hω ↦ hω.le,
      measure_mono_null (fun _ (hx : X _ = 0) ↦ not_lt.mpr hx.le) (ae_iff.mp h)⟩, ?_⟩
  rintro ⟨hnn, hz⟩
  have hne : ∀ᵐ ω ∂P, X ω ≠ 0 := ae_iff.mpr (by simpa [Set.compl_ofPred] using hz)
  filter_upwards [hnn, hne] with ω h1 h2
  exact lt_of_le_of_ne h1 h2.symm

/-! ### First-passage probability distribution and PGF (`eq:pgf_tau^s`) -/

/-- First-passage time probability mass `\mathbb{P}(\tau_1(s) = k)` for increments `T`. -/
noncomputable def firstPassageProb {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (P : Measure Ω) (s : ℝ) (k : ℕ) : ℝ :=
  P.real {ω | crossingTime (walkPos fun j ↦ T j ω) s 1 = (k : ℕ∞)}

theorem firstPassageProb_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s : ℝ) (k : ℕ) :
    firstPassageProb T P s k =
      P.real {ω | crossingTime (walkPos fun j ↦ T j ω) s 1 = (k : ℕ∞)} := (rfl)

@[simp]
theorem firstPassageProb_zero {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s : ℝ) : firstPassageProb T P s 0 = 0 := by
  have hempty : {ω | crossingTime (walkPos fun j ↦ T j ω) s 1 = ((0 : ℕ) : ℕ∞)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_zero, Set.mem_empty_iff_false, iff_false]
    intro h; have hle := le_crossingTime (walkPos fun j ↦ T j ω) s 1; rw [h] at hle
    exact absurd hle (by decide)
  rw [firstPassageProb_def, hempty, measureReal_empty]

/-- Nonnegativity of `firstPassageProb`. -/
theorem firstPassageProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s : ℝ) (k : ℕ) : 0 ≤ firstPassageProb T P s k := measureReal_nonneg

/-- Upper bound `firstPassageProb T P s k ≤ 1` under a probability measure. -/
theorem firstPassageProb_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ℕ → Ω → ℝ) (s : ℝ) (k : ℕ) :
    firstPassageProb T P s k ≤ 1 := measureReal_le_one

/-- For `1 ≤ k`, `firstPassageProb T P s k` agrees with the point mass of `firstPassageNat`. -/
theorem firstPassageProb_eq_firstPassageNat {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (P : Measure Ω) (s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    firstPassageProb T P s k = P.real {ω | firstPassageNat (walkPos fun j ↦ T j ω) s = k} := by
  rw [firstPassageProb_def]; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, firstPassageNat_def]
  cases crossingTime (walkPos fun j ↦ T j ω) s 1 with
  | top => exact iff_of_false (by simp) fun h ↦ by simp at h; omega
  | coe n => simp

/-- Under a.s. finiteness of `\tau_1(s)`, `firstPassageProb` matches `firstPassageNat`. -/
theorem firstPassageProb_eq_firstPassageNat_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : ℕ → Ω → ℝ) (s : ℝ) (hae : ∀ᵐ ω ∂P, crossingTime (walkPos fun j ↦ T j ω) s 1 ≠ ⊤)
    (k : ℕ) :
    firstPassageProb T P s k = P.real {ω | firstPassageNat (walkPos fun j ↦ T j ω) s = k} := by
  rw [firstPassageProb_def]; refine measureReal_congr (eventuallyEqSet_iff.mpr ?_)
  filter_upwards [hae] with ω hω
  rw [firstPassageNat_def, ← ENat.natCast_inj, ENat.natCast_toNat hω]

private lemma firstPassageSet_meas_disj {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (s : ℝ) :
    (∀ k : ℕ, MeasurableSet {ω | crossingTime (walkPos fun j ↦ T j ω) s 1 = (k : ℕ∞)}) ∧
      Pairwise (Disjoint on fun k : ℕ ↦
        {ω | crossingTime (walkPos fun j ↦ T j ω) s 1 = (k : ℕ∞)}) :=
  ⟨fun k ↦ measurable_crossingTime (measurable_walkPos hT) s 1 (measurableSet_singleton (k : ℕ∞)),
   fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (ENat.natCast_inj.mp (hm.symm.trans hn))⟩

/-- Under any finite measure, the first-passage point masses are summable. -/
theorem summable_firstPassageProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (s : ℝ) :
    Summable (firstPassageProb T P s) := by
  obtain ⟨hm, hd⟩ := firstPassageSet_meas_disj hT s
  refine ENNReal.summable_toReal ?_
  rw [← measure_iUnion hd hm]; exact measure_ne_top P _

/-- Under non-explosion, the first-passage probabilities `firstPassageProb T P s` have sum `1`. -/
theorem hasSum_firstPassageProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) :
    HasSum (firstPassageProb T P s) 1 := by
  have := hindep.isProbabilityMeasure
  obtain ⟨hm, hd⟩ := firstPassageSet_meas_disj hT s
  have hUnion :
      (⋃ k : ℕ, {ω | crossingTime (walkPos fun j ↦ T j ω) s 1 = (k : ℕ∞)}) =ᵐ[P] Set.univ := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_crossingTime_lt_top hindep hid hnn hzero s 1] with ω hω
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hω
    exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨k, hk.symm⟩⟩
  have hsum_enn :
      (∑' k : ℕ, P {ω | crossingTime (walkPos fun j ↦ T j ω) s 1 = (k : ℕ∞)}) = 1 := by
    rw [← measure_iUnion hd hm, measure_congr hUnion, measure_univ]
  refine (summable_firstPassageProb hT (P := P) s).hasSum_iff.mpr ?_
  simp only [firstPassageProb_def, measureReal_def]
  rw [← ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top P _, hsum_enn, ENNReal.toReal_one]

/-- Under non-explosion, `∑' k, firstPassageProb T P s k = 1`. -/
theorem tsum_firstPassageProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) :
    ∑' k : ℕ, firstPassageProb T P s k = 1 :=
  (hasSum_firstPassageProb hT hindep hid hnn hzero s).tsum_eq

/-- Complex PGF `p_s(z) = \sum_{k \ge 0} \mathbb{P}(\tau_1(s)=k) z^k` of `\tau_1(s)`. -/
noncomputable def tauPgf {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (firstPassageProb T P s k : ℂ) * z ^ k

theorem tauPgf_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω) (s : ℝ)
    (z : ℂ) : tauPgf T P s z = ∑' k : ℕ, (firstPassageProb T P s k : ℂ) * z ^ k := (rfl)

@[simp]
theorem tauPgf_zero {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω) (s : ℝ) :
    tauPgf T P s 0 = 0 := by
  have h0 (k : ℕ) : (firstPassageProb T P s k : ℂ) * (0 : ℂ) ^ k = 0 := by cases k <;> simp
  simp [tauPgf_def, h0]

/-- Real PGF `p_s(r) = \sum_{k \ge 0} \mathbb{P}(\tau_1(s)=k) r^k` of `\tau_1(s)`. -/
noncomputable def tauPgfReal {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) : ℝ :=
  ∑' k : ℕ, firstPassageProb T P s k * r ^ k

theorem tauPgfReal_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω) (s r : ℝ) :
    tauPgfReal T P s r = ∑' k : ℕ, firstPassageProb T P s k * r ^ k := (rfl)

@[simp]
theorem tauPgfReal_zero {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s : ℝ) : tauPgfReal T P s 0 = 0 := by
  have h0 (k : ℕ) : firstPassageProb T P s k * (0 : ℝ) ^ k = 0 := by cases k <;> simp
  simp [tauPgfReal_def, h0]

/-- Coercing `tauPgfReal` to `ℂ` agrees with `tauPgf` on real arguments. -/
theorem tauPgf_ofReal_eq_tauPgfReal {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (P : Measure Ω) (s r : ℝ) : tauPgf T P s (r : ℂ) = (tauPgfReal T P s r : ℂ) := by
  rw [tauPgf_def, tauPgfReal_def, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by push_cast; rfl

/-- Formal power series `p_s \in \mathbb{R}⟦X⟧` with coefficients `\mathbb{P}(\tau_1(s) = k)`. -/
noncomputable def tauPowerSeries {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (firstPassageProb T P s)

theorem tauPowerSeries_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s : ℝ) : tauPowerSeries T P s = PowerSeries.mk (firstPassageProb T P s) := (rfl)

@[simp]
theorem coeff_tauPowerSeries {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s : ℝ) (n : ℕ) : PowerSeries.coeff n (tauPowerSeries T P s) = firstPassageProb T P s n :=
  PowerSeries.coeff_mk n (firstPassageProb T P s)

/-- The constant term of `tauPowerSeries` vanishes. -/
theorem tauPowerSeries_coeff_zero {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (P : Measure Ω) (s : ℝ) : PowerSeries.coeff 0 (tauPowerSeries T P s) = 0 := by simp

/-- Absolute summability of the complex PGF series on the closed unit disk `‖z‖ ≤ 1`. -/
theorem summable_norm_tauPgf_of_norm_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (s : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : Summable fun k : ℕ ↦ ‖(firstPassageProb T P s k : ℂ) * z ^ k‖ := by
  refine (summable_firstPassageProb hT (P := P) s).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (firstPassageProb_nonneg T P s k), norm_pow]
  exact mul_le_of_le_one_right (firstPassageProb_nonneg T P s k) (pow_le_one₀ (norm_nonneg z) hz)

/-- The complex PGF series converges to `tauPgf T P s z` for all `‖z‖ ≤ 1`. -/
theorem hasSum_tauPgf_of_norm_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (s : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ (firstPassageProb T P s k : ℂ) * z ^ k) (tauPgf T P s z) :=
  (summable_norm_tauPgf_of_norm_le_one hT s hz).of_norm.hasSum

/-- On `[-1, 1]`, `tauPgfReal` is given by a convergent series. -/
theorem hasSum_tauPgfReal_of_abs_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (s : ℝ) {r : ℝ}
    (hr : |r| ≤ 1) :
    HasSum (fun k : ℕ ↦ firstPassageProb T P s k * r ^ k) (tauPgfReal T P s r) := by
  refine ((summable_firstPassageProb hT (P := P) s).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_).of_norm.hasSum
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (firstPassageProb_nonneg T P s k), abs_pow]
  exact mul_le_of_le_one_right (firstPassageProb_nonneg T P s k) (pow_le_one₀ (abs_nonneg r) hr)

/-- Under non-explosion, `tauPgf T P s 1 = 1`. -/
theorem tauPgf_one_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) : tauPgf T P s 1 = 1 := by
  have hcast := (hasSum_firstPassageProb hT hindep hid hnn hzero s).map
    Complex.ofRealCLM Complex.continuous_ofReal
  simpa [tauPgf_def] using hcast.tsum_eq

/-- Under non-explosion, `tauPgfReal T P s 1 = 1`. -/
theorem tauPgfReal_one_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) : tauPgfReal T P s 1 = 1 := by
  simpa [tauPgfReal_def] using tsum_firstPassageProb hT hindep hid hnn hzero s

/-- On `[-1, 1]`, `tauPgfReal` agrees with `TauCeti.Probability.pgf` of `firstPassageNat`. -/
theorem tauPgfReal_eq_pgf_firstPassageNat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    tauPgfReal T P s r =
      TauCeti.Probability.pgf (fun ω ↦ firstPassageNat (walkPos fun j ↦ T j ω) s) P r := by
  have := hindep.isProbabilityMeasure
  let X : Ω → ℕ := fun ω ↦ firstPassageNat (walkPos fun j ↦ T j ω) s
  have hX : Measurable X := measurable_firstPassageNat (measurable_walkPos hT) s
  have hae := ae_crossingTime_lt_top hindep hid hnn hzero s 1
  rw [← TauCeti.Probability.pgf_map hX.aemeasurable r, TauCeti.Probability.pgf_eq_tsum (P.map X) hr,
    tauPgfReal_def]
  refine tsum_congr fun k ↦ ?_
  rw [measureReal_def, Measure.map_apply hX (measurableSet_singleton k), Set.preimage_singleton,
    ← measureReal_def]
  exact congrArg (· * r ^ k) (firstPassageProb_eq_firstPassageNat_of_ae T s hae k)

/-- `tauPgf` has a power-series expansion on the open unit ball `ball 0 1`. -/
theorem hasFPowerSeriesOnBall_tauPgf_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (s : ℝ) :
    HasFPowerSeriesOnBall (tauPgf T P s)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (firstPassageProb T P s k : ℂ)) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun k ↦ (firstPassageProb T P s k : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ p.le_radius_of_summable_norm (r := r) ?_
    refine (summable_firstPassageProb hT (P := P) s).of_nonneg_of_le (fun _ ↦ by positivity)
      fun k ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      Real.norm_of_nonneg (firstPassageProb_nonneg T P s k)]
    exact mul_le_of_le_one_right (firstPassageProb_nonneg T P s k)
      (pow_le_one₀ r.2 (by exact_mod_cast hr.le))
  refine ⟨hrad, one_pos, fun {z} hz ↦ ?_⟩
  rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one] at hz
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    hasSum_tauPgf_of_norm_le_one hT s hz.le

/-! ### Distribution-free exact formula (`thm:main`, `eq:main`) -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}

/-- The `n`-th coefficient of `tauPowerSeries ^ M` equals `\mathbb{P}(\tau_M(s) = n)`. -/
theorem coeff_pow_tauPowerSeries_eq (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) (M n : ℕ) :
    PowerSeries.coeff n (tauPowerSeries T P s ^ M) =
      P.real {ω | crossingTime (walkPos fun j ↦ T j ω) s M = (n : ℕ∞)} := by
  have := hindep.isProbabilityMeasure
  let L : ℕ → Ω → ℕ := fun j ω ↦ cycleLengthNat (walkPos fun i ↦ T i ω) s j
  have hL_meas (j : ℕ) : Measurable (L j) := measurable_cycleLengthNat (measurable_walkPos hT) s j
  have hL_indep : iIndepFun L P := iIndepFun_cycleLengthNat hT hindep hid hnn hzero s
  have hae_tau1 := ae_crossingTime_lt_top hindep hid hnn hzero s 1
  have hL_prob (m r : ℕ) : P.real {ω | L m ω = r} = firstPassageProb T P s r := by
    rw [firstPassageProb_eq_firstPassageNat_of_ae T s hae_tau1 r]
    exact congrArg ENNReal.toReal
      ((identDistrib_cycleLengthNat_firstPassageNat hT hindep hid hnn hzero s m).measure_mem_eq
        (measurableSet_singleton r))
  have hsum_prob (k n : ℕ) :
      P.real {ω | crossingTime (walkPos fun j ↦ T j ω) s k = (n : ℕ∞)} =
        P.real {ω | ∑ j ∈ Finset.range k, L j ω = n} := by
    refine measureReal_congr (eventuallyEqSet_iff.mpr ?_)
    filter_upwards [ae_crossingTime_lt_top hindep hid hnn hzero s k] with ω hω
    have hsum := crossingTimeNat_eq_sum_cycleLengthNat hω
    rw [crossingTimeNat_def] at hsum
    change crossingTime (walkPos fun j ↦ T j ω) s k = (n : ℕ∞) ↔
      ∑ j ∈ Finset.range k, L j ω = n
    rw [← hsum, ← ENat.natCast_inj, ENat.natCast_toNat hω]
  rw [hsum_prob M n]
  induction M generalizing n with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one, Finset.range_zero, Finset.sum_empty]
    by_cases hn : n = 0 <;> simp [hn, Ne.symm]
  | succ M ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hset : {ω | ∑ j ∈ Finset.range (M + 1), L j ω = n} =
        ⋃ p ∈ Finset.antidiagonal n,
          ({ω | ∑ j ∈ Finset.range M, L j ω = p.1} ∩ {ω | L M ω = p.2}) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Finset.mem_antidiagonal, Finset.sum_range_succ]
      exact ⟨fun h ↦ ⟨(_, _), h, rfl, rfl⟩,
        fun ⟨_, hab, h1, h2⟩ ↦ by rw [h1, h2]; exact hab⟩
    have hdisj : (↑(Finset.antidiagonal n) : Set (ℕ × ℕ)).PairwiseDisjoint
        fun p ↦ {ω | ∑ j ∈ Finset.range M, L j ω = p.1} ∩ {ω | L M ω = p.2} :=
      fun _ _ _ _ hpq ↦ disjoint_left.mpr fun _ ⟨hp1, hp2⟩ ⟨hq1, hq2⟩ ↦
        hpq (Prod.ext (hp1.symm.trans hq1) (hp2.symm.trans hq2))
    have hm (p : ℕ × ℕ) (_ : p ∈ Finset.antidiagonal n) :
        MeasurableSet ({ω | ∑ j ∈ Finset.range M, L j ω = p.1} ∩ {ω | L M ω = p.2}) :=
      ((Finset.measurable_sum _ fun j _ ↦ hL_meas j) (measurableSet_singleton p.1)).inter
        (hL_meas M (measurableSet_singleton p.2))
    rw [hset, measureReal_biUnion_finset hdisj hm (fun _ _ ↦ measure_ne_top P _)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hinter := (hL_indep.indepFun_sum_range_succ hL_meas M).measure_inter_preimage_eq_mul
      {p.1} {p.2} (measurableSet_singleton p.1) (measurableSet_singleton p.2)
    have hreal_inter :
        P.real ({ω | ∑ j ∈ Finset.range M, L j ω = p.1} ∩ {ω | L M ω = p.2}) =
          P.real {ω | ∑ j ∈ Finset.range M, L j ω = p.1} * P.real {ω | L M ω = p.2} := by
      have h1 : {ω | ∑ j ∈ Finset.range M, L j ω = p.1} =
          (∑ j ∈ Finset.range M, L j) ⁻¹' {p.1} := by ext; simp
      have h2 : {ω | L M ω = p.2} = L M ⁻¹' {p.2} := rfl
      rw [h1, h2]
      simpa only [measureReal_def, ← ENNReal.toReal_mul] using congrArg ENNReal.toReal hinter
    rw [hreal_inter, ih p.1, hL_prob M p.2, coeff_tauPowerSeries]

/-- `thm:main` (coefficient sum form): for `1 ≤ M ≤ N`, `\mathbb{P}(S^* \ge s)` equals the sum
of the coefficients of `p_s(z)^M` from `M` to `N`. -/
theorem maxMinSpacing_ge_eq_sum_coeff (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (s : ℝ) :
    P.real {ω | s ≤ maxMinSpacing M N (walkPos fun j ↦ T j ω)} =
      ∑ n ∈ Finset.Icc M N, PowerSeries.coeff n (tauPowerSeries T P s ^ M) := by
  have := hindep.isProbabilityMeasure
  have hae : {ω | s ≤ maxMinSpacing M N (walkPos fun j ↦ T j ω)} =ᵐ[P]
      {ω | crossingTime (walkPos fun j ↦ T j ω) s M ≤ (N : ℕ∞)} := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_forall_nonneg_of_identDistrib hid hnn] with ω hω
    exact maxMinSpacing_ge_iff_crossingTime_le hM hMN (monotone_walkPos hω) s
  rw [measureReal_congr hae, measureReal_crossingTime_le_eq_sum (measurable_walkPos hT) s M N]
  exact Finset.sum_congr rfl fun n _ ↦
    (coeff_pow_tauPowerSeries_eq hT hindep hid hnn hzero s M n).symm

/-- `thm:main` (geometric-series factor form): `\mathbb{P}(S^* \ge s)` equals the `N`-th
coefficient of `tauPowerSeries T P s ^ M * PowerSeries.mk fun _ ↦ 1`. -/
theorem maxMinSpacing_ge_eq_coeff_mul_mk_one (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (s : ℝ) :
    P.real {ω | s ≤ maxMinSpacing M N (walkPos fun j ↦ T j ω)} =
      PowerSeries.coeff N (tauPowerSeries T P s ^ M * PowerSeries.mk fun _ ↦ (1 : ℝ)) := by
  rw [maxMinSpacing_ge_eq_sum_coeff hT hindep hid hnn hzero hM hMN s, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (tauPowerSeries T P s ^ M) *
        PowerSeries.coeff l (PowerSeries.mk fun _ ↦ (1 : ℝ)))]
  simp only [PowerSeries.coeff_mk, mul_one]
  refine Finset.sum_subset (s₁ := Finset.Icc M N) (s₂ := Finset.range (N + 1))
    (f := fun n ↦ PowerSeries.coeff n (tauPowerSeries T P s ^ M))
    (fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2))
    fun n hn hnot ↦ ?_
  rw [Finset.mem_range] at hn; rw [Finset.mem_Icc, not_and] at hnot
  have hlt : n < M := by omega
  rw [coeff_pow_tauPowerSeries_eq hT hindep hid hnn hzero s M n]
  have hempty : {ω | crossingTime (walkPos fun j ↦ T j ω) s M = (n : ℕ∞)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro heq; have hle := le_crossingTime (walkPos fun j ↦ T j ω) s M
    rw [heq, ENat.natCast_le_natCast] at hle; omega
  rw [hempty, measureReal_empty]

private theorem one_sub_X_inv :
    (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = PowerSeries.mk fun _ ↦ (1 : ℝ) :=
  ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
    (PowerSeries.mk_one_mul_one_sub_eq_one ℝ)).symm

/-- `thm:main`: for `1 ≤ M ≤ N`,
`\mathbb{P}(S^* \ge s) = [z^N] p_s(z)^M / (1 - z)` in `PowerSeries ℝ`. -/
theorem maxMinSpacing_ge_eq_coeff_powerSeries (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω) (hzero : P {ω | T 0 ω = 0} < 1) {M N : ℕ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (s : ℝ) :
    P.real {ω | s ≤ maxMinSpacing M N (walkPos fun j ↦ T j ω)} =
      PowerSeries.coeff N
        (tauPowerSeries T P s ^ M * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹) := by
  rw [one_sub_X_inv]
  exact maxMinSpacing_ge_eq_coeff_mul_mk_one hT hindep hid hnn hzero hM hMN s

end

/-! ### Telescopic formula and entire analyticity (`lem:telescopic`) -/

/-- `lem:telescopic`: for `s > 0` and `k ≥ 1`,
`\mathbb{P}(\tau_1(s) = k) = \mathbb{P}(P_{k-1} < s) - \mathbb{P}(P_k < s)`. -/
theorem firstPassageProb_eq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    firstPassageProb T P s k =
      P.real {ω | walkPos (fun j ↦ T j ω) (k - 1) < s} -
        P.real {ω | walkPos (fun j ↦ T j ω) k < s} := by
  have hae := ae_forall_nonneg_of_identDistrib hid hnn
  let A : Set Ω := {ω | walkPos (fun j ↦ T j ω) (k - 1) < s}
  let B : Set Ω := {ω | walkPos (fun j ↦ T j ω) k < s}
  have hset : {ω | crossingTime (walkPos fun j ↦ T j ω) s 1 = (k : ℕ∞)} =ᵐ[P] A \ (A ∩ B) := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hae] with ω hω
    rw [crossingTime_one, nextCrossing_eq_coe_iff]
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, walkPos_zero, sub_zero,
      not_and, not_lt, A, B]
    refine ⟨fun ⟨_, hsk, hlt⟩ ↦ ?_, fun ⟨hprev, hnot⟩ ↦ ?_⟩
    · refine ⟨?_, fun _ ↦ hsk⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | _
      · simpa using hs
      · exact hlt (k - 1) (by omega) (by omega)
    · exact ⟨hk, hnot hprev, fun j hj0 hjk ↦ lt_of_le_of_lt (monotone_walkPos hω (by omega)) hprev⟩
  have hinter : (A ∩ B : Set Ω) =ᵐ[P] B := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hae] with ω hω
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt (monotone_walkPos hω (Nat.sub_le k 1)) h, h⟩⟩
  have hmA : MeasurableSet A := measurableSet_lt (measurable_walkPos hT (k - 1)) measurable_const
  have hmB : MeasurableSet B := measurableSet_lt (measurable_walkPos hT k) measurable_const
  rw [firstPassageProb_def, measureReal_congr hset,
    measureReal_sdiff Set.inter_subset_left (hmA.inter hmB), measureReal_congr hinter]

private theorem tauPgf_eq_telescopic_of_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hsum : Summable fun k : ℕ ↦
      (P.real {ω | walkPos (fun j ↦ T j ω) (k + 1) < s} : ℂ) * z ^ (k + 1)) :
    Summable (fun k : ℕ ↦ (firstPassageProb T P s k : ℂ) * z ^ k) ∧
      tauPgf T P s z = z - (1 - z) *
        ∑' k : ℕ, (P.real {ω | walkPos (fun j ↦ T j ω) (k + 1) < s} : ℂ) * z ^ (k + 1) := by
  let q : ℕ → ℂ := fun k ↦ (P.real {ω | walkPos (fun j ↦ T j ω) k < s} : ℂ)
  have hq0 : q 0 = 1 := by simp [q, walkPos_zero, hs]
  have hq_sum : Summable fun k : ℕ ↦ q (k + 1) * z ^ (k + 1) := hsum
  have hsum_shift : Summable fun k : ℕ ↦ q k * z ^ (k + 1) := by
    rw [← summable_nat_add_iff 1]; exact (hq_sum.mul_left z).congr fun k ↦ by ring
  have hterm (k : ℕ) :
      (firstPassageProb T P s (k + 1) : ℂ) * z ^ (k + 1) = (q k - q (k + 1)) * z ^ (k + 1) := by
    rw [firstPassageProb_eq_sub hT hid hnn hs (Nat.succ_pos k), Nat.succ_sub_one]; simp [q]
  have hsum_all : Summable fun k : ℕ ↦ (firstPassageProb T P s k : ℂ) * z ^ k :=
    (summable_nat_add_iff 1).mp <|
      ((hsum_shift.sub hq_sum).congr fun k ↦ by simp only [sub_mul]).congr fun k ↦ (hterm k).symm
  refine ⟨hsum_all, ?_⟩
  rw [tauPgf_def, hsum_all.tsum_eq_zero_add]
  simp only [firstPassageProb_zero, Complex.ofReal_zero, zero_mul, zero_add]
  have h1 : (∑' k : ℕ, (firstPassageProb T P s (k + 1) : ℂ) * z ^ (k + 1)) =
      (∑' k : ℕ, q k * z ^ (k + 1)) - ∑' k : ℕ, q (k + 1) * z ^ (k + 1) := by
    rw [← hsum_shift.tsum_sub hq_sum]; exact tsum_congr fun k ↦ by rw [hterm k, sub_mul]
  have h2 : (∑' k : ℕ, q k * z ^ (k + 1)) = z + z * ∑' k : ℕ, q (k + 1) * z ^ (k + 1) := by
    rw [hsum_shift.tsum_eq_zero_add, zero_add, pow_one, hq0, one_mul, ← hq_sum.tsum_mul_left]
    exact congrArg (z + ·) (tsum_congr fun k ↦ by ring)
  rw [h1, h2]; dsimp only [q]; ring

/-- `lem:telescopic` on the open unit disk `‖z‖ < 1`. -/
theorem tauPgf_eq_telescopic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    tauPgf T P s z = z - (1 - z) *
      ∑' k : ℕ, (P.real {ω | walkPos (fun j ↦ T j ω) (k + 1) < s} : ℂ) * z ^ (k + 1) := by
  have hsum : Summable fun k : ℕ ↦
      (P.real {ω | walkPos (fun j ↦ T j ω) (k + 1) < s} : ℂ) * z ^ (k + 1) := by
    refine ((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective
      Nat.succ_injective |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) _) measureReal_le_one
  exact (tauPgf_eq_telescopic_of_summable hT hid hnn hs hsum).2

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}

/-- Binomial tail upper bound for `\mathbb{P}(P_k < s)`. -/
theorem prob_walkPos_lt_le_binomial_sum (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    {s a : ℝ} (ha : 0 < a) (k : ℕ) :
    P.real {ω | walkPos (fun j ↦ T j ω) k < s} ≤
      ∑ j ∈ Finset.range (Nat.floor (s / a) + 1),
        (k.choose j : ℝ) * (1 - P.real {ω | T 0 ω ≤ a}) ^ j *
          P.real {ω | T 0 ω ≤ a} ^ (k - j) := by
  have := hindep.isProbabilityMeasure
  classical
  let m : ℕ := Nat.floor (s / a)
  let q : ℝ := P.real {ω | T 0 ω ≤ a}
  let A (ω : Ω) : Finset ℕ := (Finset.range k).filter fun j ↦ a < T j ω
  let E (S : Finset ℕ) : Set Ω := {ω | A ω = S}
  have hsub_ae : ({ω | walkPos (fun j ↦ T j ω) k < s} : Set Ω) ≤ᵐ[P] {ω | (A ω).card ≤ m} := by
    filter_upwards [ae_forall_nonneg_of_identDistrib hid hnn] with ω hω hlt
    by_contra hnot
    have hs_lt : s < ((m + 1 : ℕ) : ℝ) * a := by
      exact_mod_cast (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (s / a))
    have hsum_le : ((m + 1 : ℕ) : ℝ) * a ≤ walkPos (fun j ↦ T j ω) k := calc
      ((m + 1 : ℕ) : ℝ) * a ≤ ((A ω).card : ℝ) * a := by gcongr; exact Nat.lt_of_not_le hnot
      _ = ∑ _j ∈ A ω, a := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ A ω, T j ω := Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2.le
      _ ≤ walkPos (fun j ↦ T j ω) k := by
        rw [walkPos_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hω j
    linarith
  have hslice_eq (S : Finset ℕ) (hSk : S ⊆ Finset.range k) :
      E S = ⋂ i ∈ Finset.range k, T i ⁻¹' (if i ∈ S then Set.Ioi a else Set.Iic a) := by
    ext ω; simp only [E, A, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_range,
      Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
    · split_ifs with hiS
      · exact ((h i).mpr hiS).2
      · exact not_lt.mp fun hgt ↦ hiS ((h i).mp ⟨hi, hgt⟩)
    · refine ⟨fun ⟨hi, hai⟩ ↦ by_contra fun hiS ↦ ?_, fun hiS ↦ ?_⟩
      · have hhi := h i hi; simp only [hiS, ↓reduceIte, Set.mem_Iic] at hhi; linarith
      · have hi := Finset.mem_range.mp (hSk hiS)
        have hhi := h i hi; simp only [hiS, ↓reduceIte, Set.mem_Ioi] at hhi; exact ⟨hi, hhi⟩
  have hm_E {S : Finset ℕ} (hSk : S ⊆ Finset.range k) : MeasurableSet (E S) := by
    rw [hslice_eq S hSk]
    exact Finset.measurableSet_biInter _ fun i _ ↦
      (hT i) (by split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Iic])
  have hfiber (S : Finset ℕ) (hSk : S ⊆ Finset.range k) :
      P.real (E S) = (1 - q) ^ S.card * q ^ (k - S.card) := by
    rw [hslice_eq S hSk, measureReal_def, hindep.measure_inter_preimage_eq_mul (Finset.range k)
      fun i _ ↦ by split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Iic],
      ENNReal.toReal_prod]
    have hq_compl : P.real {ω | a < T 0 ω} = 1 - q := by
      have hset : {ω | a < T 0 ω} = (T 0 ⁻¹' Set.Iic a)ᶜ := by ext ω; simp [not_le]
      rw [hset, measureReal_compl ((hT 0) measurableSet_Iic), probReal_univ]; rfl
    have hterm (i : ℕ) : (P (T i ⁻¹' (if i ∈ S then Set.Ioi a else Set.Iic a))).toReal =
        if i ∈ S then 1 - q else q := by
      split_ifs
      · rw [(hid i).measure_mem_eq measurableSet_Ioi]; exact hq_compl
      · exact congrArg ENNReal.toReal ((hid i).measure_mem_eq measurableSet_Iic)
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const]
    have hinter_eq : (Finset.range k).filter (· ∈ S) = S := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_range.mp (hSk h), h⟩⟩
    have hsdiff_card : ((Finset.range k).filter (· ∉ S)).card = k - S.card := by
      rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hSk, Finset.card_range]
    rw [hinter_eq, hsdiff_card]
  have hlevel (j : ℕ) : {ω | (A ω).card = j} = ⋃ S ∈ (Finset.range k).powersetCard j, E S := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, E]
    exact ⟨fun h ↦ ⟨A ω, ⟨Finset.filter_subset _ _, h⟩, rfl⟩, fun ⟨S, ⟨_, hS⟩, hE⟩ ↦ hE ▸ hS⟩
  have hlevel_meas (j : ℕ) : MeasurableSet {ω | (A ω).card = j} := by
    rw [hlevel j]
    exact Finset.measurableSet_biUnion _ fun S hS ↦ hm_E (Finset.mem_powersetCard.mp hS).1
  have hlevel_prob (j : ℕ) :
      P.real {ω | (A ω).card = j} = (k.choose j : ℝ) * (1 - q) ^ j * q ^ (k - j) := by
    rw [hlevel j, measureReal_biUnion_finset
      (fun _ _ _ _ hST ↦ Set.disjoint_left.mpr fun _ (h1 : A _ = _) (h2 : A _ = _) ↦
        hST (h1.symm.trans h2))
      (fun _ hS ↦ hm_E (Finset.mem_powersetCard.mp hS).1) (fun _ _ ↦ measure_ne_top P _)]
    have hsum_const : (∑ S ∈ (Finset.range k).powersetCard j, P.real (E S)) =
        ∑ _S ∈ (Finset.range k).powersetCard j, (1 - q) ^ j * q ^ (k - j) :=
      Finset.sum_congr rfl fun S hS ↦ by
        obtain ⟨hSk, hSc⟩ := Finset.mem_powersetCard.mp hS; rw [hfiber S hSk, hSc]
    rw [hsum_const, Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
    ring
  have hle_C : P.real {ω | walkPos (fun j ↦ T j ω) k < s} ≤ P.real {ω | (A ω).card ≤ m} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  refine hle_C.trans (le_of_eq ?_)
  rw [show {ω | (A ω).card ≤ m} = ⋃ j ∈ Finset.range (m + 1), {ω | (A ω).card = j} by ext; simp,
    measureReal_biUnion_finset
      (fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ (h1 : (A _).card = _) (h2 : (A _).card = _) ↦
        hij (h1.symm.trans h2))
      (fun j _ ↦ hlevel_meas j) (fun _ _ ↦ measure_ne_top P _)]
  exact Finset.sum_congr rfl fun j _ ↦ hlevel_prob j

/-- `lem:telescopic` (superexponential decay): when `0 < T 0` a.e. and `s > 0`,
`\mathbb{P}(P_k < s)` decays faster than every exponential `R^{-k}`. -/
theorem prob_walkPos_lt_superexp_decay (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    ∀ᶠ k in atTop, P.real {ω | walkPos (fun j ↦ T j ω) k < s} * R ^ k ≤ (1 / 2) ^ k := by
  have := hindep.isProbabilityMeasure
  have hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω := (ae_pos_iff_ae_nonneg_and_measure_zero.mp hpos).1
  let A : ℕ → Set Ω := fun n ↦ {ω | T 0 ω ≤ (s / 2) / (n + 1 : ℝ)}
  have hA_anti : Antitone A := fun m n hmn ω (hω : T 0 ω ≤ (s / 2) / (n + 1 : ℝ)) ↦
    le_trans hω (by gcongr)
  have hA_iInter : (⋂ n : ℕ, A n) = {ω | T 0 ω ≤ 0} := by
    ext ω; simp only [Set.mem_iInter, A, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) h,
      fun hω n ↦ hω.trans (div_nonneg (half_pos hs).le (by positivity))⟩
  have htend_P : Tendsto (fun n ↦ P (A n)) atTop (𝓝 0) := by
    have hz0 : P (⋂ n : ℕ, A n) = 0 := by
      rw [hA_iInter]
      exact measure_mono_null (fun ω (h : T 0 ω ≤ 0) ↦ not_lt.mpr h) (ae_iff.mp hpos)
    have hA_meas (n : ℕ) : NullMeasurableSet (A n) P :=
      ((hT 0) measurableSet_Iic).nullMeasurableSet
    simpa only [Function.comp_def, hz0] using
      tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩
  have htend_real : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_P
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  obtain ⟨n₀, hn₀⟩ := (htend_real.eventually (gt_mem_nhds (by positivity : 0 < 1 / (8 * M)))).exists
  let a : ℝ := (s / 2) / (n₀ + 1 : ℝ)
  have ha : 0 < a := by positivity
  let q : ℝ := P.real {ω | T 0 ω ≤ a}
  let m : ℕ := Nat.floor (s / a)
  have hbound (k : ℕ) (hk : m ≤ k) :
      P.real {ω | walkPos (fun j ↦ T j ω) k < s} ≤ (2 : ℝ) ^ k * q ^ (k - m) := by
    have hbin := prob_walkPos_lt_le_binomial_sum hT hindep hid hnn (s := s) ha k
    have hq1 : q ≤ 1 := measureReal_le_one
    have hq0 : 0 ≤ q := measureReal_nonneg
    have hsum_le :
        (∑ j ∈ Finset.range (m + 1), (k.choose j : ℝ) * (1 - q) ^ j * q ^ (k - j)) ≤
          ∑ j ∈ Finset.range (m + 1), (k.choose j : ℝ) * q ^ (k - m) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc (k.choose j : ℝ) * (1 - q) ^ j * q ^ (k - j)
          ≤ (k.choose j : ℝ) * 1 * q ^ (k - j) := by
            gcongr; exact pow_le_one₀ (sub_nonneg.mpr hq1) (sub_le_self 1 hq0)
        _ ≤ (k.choose j : ℝ) * q ^ (k - m) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hq0 hq1 (Nat.sub_le_sub_left hjm k)) (Nat.cast_nonneg _)
    have hsum_range : (∑ j ∈ Finset.range (m + 1), (k.choose j : ℝ) * q ^ (k - m)) ≤
        (2 : ℝ) ^ k * q ^ (k - m) := by
      rw [← Finset.sum_mul, show (2 : ℝ) ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) by
        exact_mod_cast (Nat.sum_range_choose k).symm]
      exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hk 1)) fun _ _ _ ↦ Nat.cast_nonneg _)
        (pow_nonneg hq0 _)
    exact hbin.trans (hsum_le.trans hsum_range)
  by_cases hq0 : q = 0
  · refine (eventually_ge_atTop (m + 1)).mono fun k hk ↦ ?_
    have hle0 := hbound k (Nat.le_of_succ_le hk)
    rw [hq0, zero_pow (by omega), mul_zero] at hle0
    exact (mul_nonpos_of_nonpos_of_nonneg hle0 (pow_nonneg hR.le k)).trans (by positivity)
  · have hq_pos : 0 < q := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq0)
    have hprod_le : 2 * R * q ≤ 1 / 4 := calc
      2 * R * q ≤ 2 * M * (1 / (8 * M)) :=
        mul_le_mul (by gcongr; exact le_max_left R 1) hn₀.le measureReal_nonneg (by positivity)
      _ = 1 / 4 := by field_simp; norm_num
    have htend0 : Tendsto (fun k : ℕ ↦ q⁻¹ ^ m * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (q⁻¹ ^ m)
    filter_upwards [eventually_ge_atTop m, htend0.eventually_le_const zero_lt_one]
      with k hk hhalf
    have hpow_eq : (2 : ℝ) ^ k * q ^ (k - m) * R ^ k = q⁻¹ ^ m * (2 * R * q) ^ k := by
      have hinv : q ^ m * q⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow]
      calc (2 : ℝ) ^ k * q ^ (k - m) * R ^ k
          = R ^ k * 2 ^ k * q ^ (k - m) * (q ^ m * q⁻¹ ^ m) := by rw [hinv, mul_one]; ring
        _ = q⁻¹ ^ m * ((2 * R) ^ k * (q ^ (k - m) * q ^ m)) := by rw [mul_pow]; ring
        _ = q⁻¹ ^ m * (2 * R * q) ^ k := by rw [← pow_add, Nat.sub_add_cancel hk, ← mul_pow]
    calc P.real {ω | walkPos (fun j ↦ T j ω) k < s} * R ^ k
        ≤ ((2 : ℝ) ^ k * q ^ (k - m)) * R ^ k :=
          mul_le_mul_of_nonneg_right (hbound k hk) (pow_nonneg hR.le k)
      _ ≤ q⁻¹ ^ m * (1 / 4 : ℝ) ^ k := by rw [hpow_eq]; gcongr
      _ = (q⁻¹ ^ m * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]; ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = (1 / 2 : ℝ) ^ k := one_mul _

/-- Under `0 < T 0` a.e. and `0 < s`, `\sum \mathbb{P}(P_{k+1} < s) z^{k+1}` is summable on `ℂ`. -/
theorem summable_prob_walkPos_lt_mul_pow (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Summable fun k : ℕ ↦
      (P.real {ω | walkPos (fun j ↦ T j ω) (k + 1) < s} : ℂ) * z ^ (k + 1) := by
  let R : ℝ := max ‖z‖ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right ‖z‖ 1)
  have hdec : ∀ᶠ k in atTop, P.real {ω | walkPos (fun j ↦ T j ω) k < s} * R ^ k ≤ (1 / 2) ^ k :=
    prob_walkPos_lt_superexp_decay hT hindep hid hpos hs hR
  have hdecay := (tendsto_add_atTop_nat 1).eventually hdec
  refine Summable.of_norm_bounded_eventually
    ((summable_geometric_two).comp_injective Nat.succ_injective) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hdecay] with k hk
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) _) measureReal_nonneg).trans hk

/-- Under `0 < T 0` a.e. and `0 < s`, `tauPgf` converges for every `z : ℂ`. -/
theorem summable_tauPgf_of_ae_pos (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Summable fun k : ℕ ↦ (firstPassageProb T P s k : ℂ) * z ^ k := by
  have := hindep.isProbabilityMeasure
  exact (tauPgf_eq_telescopic_of_summable hT hid
    (ae_pos_iff_ae_nonneg_and_measure_zero.mp hpos).1 hs
    (summable_prob_walkPos_lt_mul_pow hT hindep hid hpos hs z)).1

/-- Under `0 < T 0` a.e. and `0 < s`, the telescopic formula holds on all of `ℂ`. -/
theorem tauPgf_eq_telescopic_of_ae_pos (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s : ℝ} (hs : 0 < s) (z : ℂ) :
    tauPgf T P s z = z - (1 - z) *
      ∑' k : ℕ, (P.real {ω | walkPos (fun j ↦ T j ω) (k + 1) < s} : ℂ) * z ^ (k + 1) := by
  have := hindep.isProbabilityMeasure
  exact (tauPgf_eq_telescopic_of_summable hT hid
    (ae_pos_iff_ae_nonneg_and_measure_zero.mp hpos).1 hs
    (summable_prob_walkPos_lt_mul_pow hT hindep hid hpos hs z)).2

/-- `tauPgf` has an everywhere-convergent power series expansion when `0 < T 0` a.e. -/
theorem hasFPowerSeriesOnBall_tauPgf_of_ae_pos (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω) {s : ℝ} (hs : 0 < s) :
    HasFPowerSeriesOnBall (tauPgf T P s)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (firstPassageProb T P s k : ℂ)) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun k ↦ (firstPassageProb T P s k : ℂ)
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r ↦
      (summable_tauPgf_of_ae_pos hT hindep hid hpos hs (r : ℂ)).norm.congr fun k ↦ by
        simp only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (firstPassageProb_nonneg T P s k), norm_pow, NNReal.norm_eq]
  refine ⟨hrad.ge, WithTop.top_pos, fun {z} _ ↦ ?_⟩
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
    ← tauPgf_def] using (summable_tauPgf_of_ae_pos hT hindep hid hpos hs z).hasSum

/-- `lem:telescopic`: when `0 < T 0` a.e. and `0 < s`, `tauPgf T P s` is entire on `ℂ`. -/
theorem analyticOnNhd_tauPgf (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s : ℝ} (hs : 0 < s) : AnalyticOnNhd ℂ (tauPgf T P s) Set.univ :=
  (hasFPowerSeriesOnBall_tauPgf_of_ae_pos hT hindep hid hpos hs).analyticOnNhd.mono (by simp)

/-- When `0 < T 0` a.e. and `0 < s`, `tauPgf T P s` is complex-differentiable everywhere. -/
theorem differentiable_tauPgf (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s : ℝ} (hs : 0 < s) : Differentiable ℂ (tauPgf T P s) :=
  fun z ↦ (analyticOnNhd_tauPgf hT hindep hid hpos hs z trivial).differentiableAt

end

private theorem iteratedDeriv_ofScalars_zero {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 r) (hr : 0 < r)
    (n : ℕ) : iteratedDeriv n f 0 = (n.factorial : ℂ) * c n := by
  rw [hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow (by simpa using hr) n, tsum_eq_single n]
  · simp [Nat.descFactorial_self]
  · intro k hk
    rcases hk.lt_or_gt with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

/-- The `n`-th derivative of `tauPgf T P s` at `0` recovers `n! * \mathbb{P}(\tau_1(s) = n)`. -/
theorem iteratedDeriv_tauPgf_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (s : ℝ) (n : ℕ) :
    iteratedDeriv n (tauPgf T P s) 0 = (n.factorial : ℂ) * (firstPassageProb T P s n : ℂ) :=
  iteratedDeriv_ofScalars_zero (hasFPowerSeriesOnBall_tauPgf_unit hT (P := P) s) one_pos n

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}

/-- Under `0 < T 0` a.e. and `0 < s`, `tauPgfReal` converges for every `r : ℝ`. -/
theorem summable_tauPgfReal_of_ae_pos (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s : ℝ} (hs : 0 < s) (r : ℝ) : Summable fun k : ℕ ↦ firstPassageProb T P s k * r ^ k := by
  have hnorm := (summable_tauPgf_of_ae_pos hT hindep hid hpos hs (r : ℂ)).norm
  exact Summable.of_norm (hnorm.congr fun k ↦ by simp [norm_mul, norm_pow])

/-- `tauPgfReal` has an everywhere-convergent real power series when `0 < T 0` a.e. -/
theorem hasFPowerSeriesOnBall_tauPgfReal_of_ae_pos (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω) {s : ℝ} (hs : 0 < s) :
    HasFPowerSeriesOnBall (tauPgfReal T P s)
      (FormalMultilinearSeries.ofScalars ℝ (firstPassageProb T P s)) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ (firstPassageProb T P s)
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r ↦
      (summable_tauPgfReal_of_ae_pos hT hindep hid hpos hs (r : ℝ)).congr fun k ↦ by
        simp [p, abs_of_nonneg (firstPassageProb_nonneg T P s k)]
  refine ⟨hrad.ge, WithTop.top_pos, fun {r} _ ↦ ?_⟩
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
    ← tauPgfReal_def] using (summable_tauPgfReal_of_ae_pos hT hindep hid hpos hs r).hasSum

/-- When `0 < T 0` a.e. and `0 < s`, `tauPgfReal T P s` is real-analytic everywhere. -/
theorem analyticOnNhd_tauPgfReal (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s : ℝ} (hs : 0 < s) : AnalyticOnNhd ℝ (tauPgfReal T P s) Set.univ :=
  (hasFPowerSeriesOnBall_tauPgfReal_of_ae_pos hT hindep hid hpos hs).analyticOnNhd.mono (by simp)

/-- When `0 < T 0` a.e. and `0 < s`, `tauPgfReal T P s` is differentiable everywhere. -/
theorem differentiable_tauPgfReal (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s : ℝ} (hs : 0 < s) : Differentiable ℝ (tauPgfReal T P s) :=
  fun r ↦ (analyticOnNhd_tauPgfReal hT hindep hid hpos hs r trivial).differentiableAt

/-- When `0 < T 0` a.e. and `0 < s`, `tauPgfReal T P s` is `C^\infty` everywhere. -/
theorem contDiff_tauPgfReal (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s : ℝ} (hs : 0 < s) : ContDiff ℝ ⊤ (tauPgfReal T P s) :=
  contDiff_iff_contDiffAt.mpr fun r ↦
    (analyticOnNhd_tauPgfReal hT hindep hid hpos hs r trivial).contDiffAt

end

/-! ### Cauchy integral formulas (`eq:P`) -/

private theorem cauchy_prod_hasSum {a b : ℕ → ℝ} {z : ℂ} {A B : ℂ}
    (ha : Summable fun n ↦ ‖(a n : ℂ) * z ^ n‖) (hA : HasSum (fun n ↦ (a n : ℂ) * z ^ n) A)
    (hb : Summable fun n ↦ ‖(b n : ℂ) * z ^ n‖) (hB : HasSum (fun n ↦ (b n : ℂ) * z ^ n) B) :
    Summable (fun n ↦ ‖((∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 : ℝ) : ℂ) * z ^ n‖) ∧
      HasSum (fun n ↦ ((∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 : ℝ) : ℂ) * z ^ n)
        (A * B) := by
  let f : ℕ → ℂ := fun n ↦ (a n : ℂ) * z ^ n
  let g : ℕ → ℂ := fun n ↦ (b n : ℂ) * z ^ n
  have hsum_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm (f := f) (g := g) ha hb
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := f) (g := g) ha hb
  have hcongr (n : ℕ) : (∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) =
      ((∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 : ℝ) : ℂ) * z ^ n := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [f, g, Complex.ofReal_mul]; rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
  simp_rw [hcongr] at hsum_norm htsum
  refine ⟨hsum_norm, ?_⟩
  rw [← hA.tsum_eq, ← hB.tsum_eq, htsum]; exact hsum_norm.of_norm.hasSum

private theorem summable_and_hasSum_pow_tauPgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (s : ℝ) (M : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (tauPowerSeries T P s ^ M) : ℝ) : ℂ) * z ^ n‖) ∧
      HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (tauPowerSeries T P s ^ M) : ℝ) : ℂ) * z ^ n)
        (tauPgf T P s z ^ M) := by
  induction M with
  | zero =>
    have heq : (fun n : ℕ ↦ ((PowerSeries.coeff n (tauPowerSeries T P s ^ 0) : ℝ) : ℂ) * z ^ n) =
        fun n ↦ if n = 0 then (1 : ℂ) else 0 := by funext n; cases n <;> simp
    have hnorm :
        (fun n : ℕ ↦ ‖((PowerSeries.coeff n (tauPowerSeries T P s ^ 0) : ℝ) : ℂ) * z ^ n‖) =
          fun n ↦ if n = 0 then (1 : ℝ) else 0 := by funext n; cases n <;> simp
    rw [hnorm, heq]
    exact ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn],
      hasSum_single 0 fun n hn ↦ by simp [hn]⟩
  | succ M ih =>
    have hc := cauchy_prod_hasSum ih.1 ih.2
      (summable_norm_tauPgf_of_norm_le_one hT (P := P) s hz)
      (hasSum_tauPgf_of_norm_le_one hT s hz)
    simpa only [pow_succ (tauPowerSeries T P s), PowerSeries.coeff_mul, coeff_tauPowerSeries,
      pow_succ (tauPgf T P s z)] using hc

private theorem hasFPowerSeriesOnBall_tauPgf_pow_div_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (s : ℝ) (M : ℕ) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ tauPgf T P s z ^ M / (1 - z))
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        ((PowerSeries.coeff n
          (tauPowerSeries T P s ^ M * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹) : ℝ) : ℂ))
      0 1 := by
  let c : ℕ → ℂ := fun n ↦ ((PowerSeries.coeff n
    (tauPowerSeries T P s ^ M * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹) : ℝ) : ℂ)
  have hpoint {z : ℂ} (hz : ‖z‖ < 1) :
      Summable (fun n : ℕ ↦ ‖c n * z ^ n‖) ∧
        HasSum (fun n : ℕ ↦ c n * z ^ n) (tauPgf T P s z ^ M / (1 - z)) := by
    have hpow := summable_and_hasSum_pow_tauPgf hT (P := P) s M hz.le
    have hg_norm : Summable fun n : ℕ ↦ ‖((1 : ℝ) : ℂ) * z ^ n‖ := by
      simpa only [Complex.ofReal_one, one_mul, norm_pow] using
        summable_geometric_of_lt_one (norm_nonneg z) hz
    have hg_sum : HasSum (fun n : ℕ ↦ ((1 : ℝ) : ℂ) * z ^ n) (1 - z)⁻¹ := by
      simpa only [Complex.ofReal_one, one_mul] using hasSum_geometric_of_norm_lt_one hz
    have hc := cauchy_prod_hasSum hpow.1 hpow.2 hg_norm hg_sum
    simpa only [c, one_sub_X_inv, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      ← div_eq_mul_inv] using hc
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ p.le_radius_of_summable_norm (r := r) ?_
    refine (hpoint (z := (r : ℂ)) (by simpa using hr)).1.congr fun n ↦ ?_
    simp [p, norm_pow]
  refine ⟨hrad, one_pos, fun {z} hz ↦ ?_⟩
  rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one] at hz
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    (hpoint hz).2

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}

/-- `eq:P` inside the unit disk: for `0 < r < 1` and `1 ≤ M ≤ N`,
`\mathbb{P}(S^* \ge s) = \frac{1}{2\pi i} \oint_{|z|=r} \frac{p_s(z)^M}{(1-z) z^{N+1}}\,dz`. -/
theorem maxMinSpacing_ge_eq_circleIntegral (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (s : ℝ)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    (P.real {ω | s ≤ maxMinSpacing M N (walkPos fun j ↦ T j ω)} : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, r), tauPgf T P s z ^ M / ((1 - z) * z ^ (N + 1)) := by
  have := hindep.isProbabilityMeasure
  let f : ℂ → ℂ := fun z ↦ tauPgf T P s z ^ M / (1 - z)
  have hf_series := hasFPowerSeriesOnBall_tauPgf_pow_div_one_sub hT (P := P) s M
  have hderiv : iteratedDeriv N f 0 = (N.factorial : ℂ) *
      ((PowerSeries.coeff N
        (tauPowerSeries T P s ^ M * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹) : ℝ) : ℂ) :=
    iteratedDeriv_ofScalars_zero hf_series one_pos N
  have hdiff : DifferentiableOn ℂ f (closedBall 0 r) := by
    refine hf_series.analyticOnNhd.differentiableOn.mono fun z hz ↦ ?_
    rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt hr.2
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr.1 N
  have hintegrand (z : ℂ) : (1 / (z - 0) ^ (N + 1)) • f z =
      tauPgf T P s z ^ M / ((1 - z) * z ^ (N + 1)) := by
    rw [sub_zero, one_div, smul_eq_mul, inv_mul_eq_div, div_div]
  simp_rw [hintegrand] at hcauchy
  rw [hcauchy, hderiv, smul_eq_mul]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  rw [show (2 * (Real.pi : ℂ) * Complex.I / (N.factorial : ℂ)) * ((N.factorial : ℂ) *
      ((PowerSeries.coeff N _ : ℝ) : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((PowerSeries.coeff N _ : ℝ) : ℂ) by field_simp,
    ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul,
    maxMinSpacing_ge_eq_coeff_powerSeries hT hindep hid hnn hzero hM hMN s]

/-- `eq:P` outside the unit disk (`L1278–1298`): when `0 < T 0` a.e., `0 < s`, `r > 1`, and
`1 ≤ M ≤ N`,
`\mathbb{P}(S^* < s) = -\frac{1}{2\pi i} \oint_{|z|=r} \frac{p_s(z)^M}{(1-z) z^{N+1}}\,dz`. -/
theorem maxMinSpacing_lt_eq_neg_circleIntegral (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {s : ℝ} (hs : 0 < s)
    {r : ℝ} (hr : 1 < r) :
    (P.real {ω | maxMinSpacing M N (walkPos fun j ↦ T j ω) < s} : ℂ) =
      -((2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, r), tauPgf T P s z ^ M / ((1 - z) * z ^ (N + 1))) := by
  have := hindep.isProbabilityMeasure
  have hnn := (ae_pos_iff_ae_nonneg_and_measure_zero.mp hpos).1
  have hzero : P {ω | T 0 ω = 0} < 1 := by
    rw [(ae_pos_iff_ae_nonneg_and_measure_zero.mp hpos).2]; exact zero_lt_one
  have hp1 : tauPgf T P s 1 = 1 := tauPgf_one_eq_one hT hindep hid hnn hzero s
  let g : ℂ → ℂ := fun z ↦ tauPgf T P s z ^ M
  let F : ℂ → ℂ := fun z ↦ -(dslope g 1 z)
  have hF_diff : Differentiable ℂ F := by
    have hana := (analyticOnNhd_tauPgf hT hindep hid hpos hs).pow M |>.dslope 1
    exact differentiableOn_univ.mp hana.neg.differentiableOn
  have hF_int_eq (R : ℝ) (hR : 0 < R) :
      (∮ z in C(0, R), F z / z ^ (N + 1)) =
        (2 * Real.pi * Complex.I / (N.factorial : ℂ)) * iteratedDeriv N F 0 := by
    simpa only [sub_zero, one_div, smul_eq_mul, inv_mul_eq_div] using
      DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := 0) hR N
        hF_diff.differentiableOn
  have hsplit (R : ℝ) (hR : 0 < R) (hR1 : R ≠ 1) :
      (∮ z in C(0, R), tauPgf T P s z ^ M / ((1 - z) * z ^ (N + 1))) =
        (∮ z in C(0, R), F z / z ^ (N + 1)) + 2 * Real.pi * Complex.I +
          (∮ z in C(0, R), (1 - z)⁻¹) := by
    have hne0 : ∀ z ∈ sphere (0 : ℂ) R, z ≠ 0 := fun z hz h0 ↦
      hR.ne (by simpa [h0] using mem_sphere_zero_iff_norm.mp hz)
    have hne1 : ∀ z ∈ sphere (0 : ℂ) R, z ≠ 1 := fun z hz h1 ↦
      hR1 (by simpa [h1] using (mem_sphere_zero_iff_norm.mp hz).symm)
    let Q : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range (N + 1), (z - 0) ^ ((k : ℤ) - ((N + 1 : ℕ) : ℤ))
    have heq : Set.EqOn (fun z ↦ tauPgf T P s z ^ M / ((1 - z) * z ^ (N + 1)))
        (fun z ↦ (F z / z ^ (N + 1) + Q z) + (1 - z)⁻¹) (sphere (0 : ℂ) R) := by
      intro z hz; dsimp only
      have hz0 := hne0 z hz; have hz1 := hne1 z hz
      have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
      have hzN : z ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hz0
      have hF_val : F z = (tauPgf T P s z ^ M - 1) / (1 - z) := by
        simp only [F, dslope_of_ne g hz1, slope_def_field, g, hp1, one_pow]; field_simp; ring
      have hQ_val : Q z = (1 - z ^ (N + 1)) / ((1 - z) * z ^ (N + 1)) := by
        simp only [Q, sub_zero]
        have hsum_zpow : (∑ k ∈ Finset.range (N + 1), z ^ ((k : ℤ) - ((N + 1 : ℕ) : ℤ))) =
            (∑ k ∈ Finset.range (N + 1), z ^ k) * (z ^ (N + 1))⁻¹ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
        rw [hsum_zpow, ← geom_sum_mul_neg z (N + 1)]; field_simp
      rw [hF_val, hQ_val]; field_simp; ring
    have hiF : CircleIntegrable (fun z ↦ F z / z ^ (N + 1)) 0 R :=
      (hF_diff.continuous.continuousOn.div (continuousOn_pow (N + 1))
        fun z hz ↦ pow_ne_zero (N + 1) (hne0 z hz)).circleIntegrable hR.le
    have hiQ_term (k : ℕ) :
        CircleIntegrable (fun z : ℂ ↦ (z - 0) ^ ((k : ℤ) - ((N + 1 : ℕ) : ℤ))) 0 R :=
      ((continuousOn_id.sub continuousOn_const).zpow₀ _
        fun z hz ↦ Or.inl (by simpa using hne0 z hz)).circleIntegrable hR.le
    have hiQ : CircleIntegrable Q 0 R := by
      rw [show Q = ∑ k ∈ Finset.range (N + 1),
          fun z : ℂ ↦ (z - 0) ^ ((k : ℤ) - ((N + 1 : ℕ) : ℤ)) from
        funext fun z ↦ by simp [Q]]
      exact CircleIntegrable.sum (Finset.range (N + 1)) fun k _ ↦ hiQ_term k
    have hiInv : CircleIntegrable (fun z : ℂ ↦ (1 - z)⁻¹) 0 R :=
      ((continuousOn_const.sub continuousOn_id).inv₀
        fun z hz ↦ sub_ne_zero.mpr (hne1 z hz).symm).circleIntegrable hR.le
    rw [circleIntegral.integral_congr hR.le heq,
      circleIntegral.integral_add (f := fun z ↦ F z / z ^ (N + 1) + Q z) (hiF.add hiQ) hiInv,
      circleIntegral.integral_add (f := fun z ↦ F z / z ^ (N + 1)) hiF hiQ]
    have hQ_int : (∮ z in C(0, R), Q z) = 2 * Real.pi * Complex.I := by
      simp only [Q]
      rw [circleIntegral.integral_fun_sum fun k _ ↦ hiQ_term k, Finset.sum_eq_single N]
      · rw [show ((N : ℤ) - ((N + 1 : ℕ) : ℤ)) = -1 by omega]
        simpa [zpow_neg_one] using circleIntegral.integral_sub_center_inv 0 hR.ne'
      · intro k hk hne; exact circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 R
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hnot
    rw [hQ_int]
  have hhalf_inv : (∮ z in C(0, (1 / 2 : ℝ)), (1 - z)⁻¹) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable (by norm_num)
      Set.countable_empty ?_ ?_
    · refine (continuousOn_const.sub continuousOn_id).inv₀ fun z hz h1z ↦ ?_
      have h1 : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hz
      rw [show z = 1 from (sub_eq_zero.mp h1z).symm, norm_one] at h1; norm_num at h1
    · intro z hz
      exact ((differentiableAt_const 1).sub differentiableAt_id).inv fun h1z ↦ by
        have h1 : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz.1
        rw [show z = 1 from (sub_eq_zero.mp h1z).symm, norm_one] at h1; norm_num at h1
  have hr_inv : (∮ z in C(0, r), (1 - z)⁻¹) = -(2 * Real.pi * Complex.I) := by
    have heq : (fun z : ℂ ↦ (1 - z)⁻¹) = fun z ↦ -(z - 1)⁻¹ := by
      funext z; rw [← inv_neg, neg_sub]
    rw [heq, show (∮ z in C(0, r), -(z - 1)⁻¹) = -(∮ z in C(0, r), (z - 1)⁻¹) by
        simpa using circleIntegral.integral_const_mul (-1 : ℂ) (fun z ↦ (z - 1)⁻¹) 0 r,
      circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hr)]
  have hr_sub : (∮ z in C(0, r), tauPgf T P s z ^ M / ((1 - z) * z ^ (N + 1))) =
      (∮ z in C(0, (1 / 2 : ℝ)), tauPgf T P s z ^ M / ((1 - z) * z ^ (N + 1))) -
        2 * Real.pi * Complex.I := by
    rw [hsplit r (zero_lt_one.trans hr) hr.ne', hsplit (1 / 2) (by norm_num) (by norm_num),
      hF_int_eq r (zero_lt_one.trans hr), hF_int_eq (1 / 2) (by norm_num), hhalf_inv, hr_inv]; ring
  have hge := maxMinSpacing_ge_eq_circleIntegral hT hindep hid hnn hzero hM hMN s
    (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hcompl : P.real {ω | maxMinSpacing M N (walkPos fun j ↦ T j ω) < s} =
      1 - P.real {ω | s ≤ maxMinSpacing M N (walkPos fun j ↦ T j ω)} := by
    rw [show {ω | maxMinSpacing M N (walkPos fun j ↦ T j ω) < s} =
        {ω | s ≤ maxMinSpacing M N (walkPos fun j ↦ T j ω)}ᶜ by ext ω; simp [not_le],
      measureReal_compl (measurableSet_le measurable_const
        (measurable_maxMinSpacing M N (measurable_walkPos hT))), probReal_univ]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hcompl, Complex.ofReal_sub, Complex.ofReal_one, hge, hr_sub, mul_sub, inv_mul_cancel₀ h2pi]
  ring

end

end Papers.arxiv_2606_04837
