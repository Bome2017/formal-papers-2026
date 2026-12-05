module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paz Hashash, Arkady Poliakovsky, "Fine
   properties of Besov functions $B^r_{q,\infty}$ in metric spaces", arXiv:2603.12954 (v1),
   https://arxiv.org/abs/2603.12954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2603_12954.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Logarithmic Hausdorff Measure and Hausdorff Dimension Equivalence

This module formalizes the Hausdorff measure Carathéodory bridge, closed-ball diameter lower
bounds on Ahlfors regular spaces, the logarithmic gauge and logarithmic Hausdorff measure, and
the equality between logarithmic Hausdorff dimension and Hausdorff dimension from *Fine
properties of Besov functions $B^r_{q,\infty}$ in metric spaces* (`arXiv:2603.12954v1`), proved
under standard Lean axioms.

## Main declarations

* `caratheodoryMeasure_ediam_rpow_eq_hausdorffMeasure`: identification of Carathéodory's
  construction applied to `S ↦ (ediam S) ^ d` with `MeasureTheory.Measure.hausdorffMeasure`
  (`μH[d]`).
* `exists_ediam_closedBall_ge_of_isAhlforsRegular`,
  `isCaratheodoryAdmissible_ediam_rpow_of_isAhlforsRegular`: uniform linear closed-ball diameter
  lower bound `κ * R ≤ ediam (closedBall x R)` and Carathéodory admissibility of `S ↦ ediam S ^ d`
  on Ahlfors regular spaces.
* `logGauge`, `strictMonoOn_logGauge_Iic_one`, `logHausdorffApprox`, `logHausdorffMeasure`,
  `logHausdorffApprox_eq_inf_cover`: the logarithmic gauge `g_{s,β}`, its strict monotonicity on
  `[0, 1]`, and the logarithmic Hausdorff outer/Borel regular measures `Λ^{s,β}_δ` and `Λ^{s,β}`.
* `not_isCaratheodoryAdmissible_logGauge_twoPoint`, `isAhlforsRegular_unitInterval`,
  `exists_ne_logGauge_closedBall_unitInterval`,
  `isCaratheodoryAdmissible_logGauge_of_diam_closedBall_ge`,
  `isCaratheodoryAdmissible_logGauge_of_isAhlforsRegular`,
  `measurable_logGauge_ediam_closedBall_of_properSpace`: counterexamples to unrestricted
  metric-space admissibility/constancy of `x ↦ ζ(B_σ(x))` and sharp repaired admissibility and
  measurability theorems.
* `logHausdorffApprox_le_hausdorffApprox`, `logHausdorffMeasure_le_hausdorffMeasure`: comparison
  `Λ^{s,β}_δ(A) ≤ H^s_δ(A)` (`δ ≤ e⁻¹`) and `Λ^{s,β}(A) ≤ μH[s](A)`.
* `paperDimH`, `logDimH`, `paperDimH_eq_dimH`, `dimH_eq_iSup_hausdorffMeasure_eq_top`,
  `hausdorffMeasure_add_le_logHausdorffMeasure`, `logHausdorffMeasure_le_hausdorffMeasure_sub`,
  `logDimH_eq_dimH`, `logDimH_eq_iSup_logHausdorffMeasure_eq_top`,
  `dimH_le_of_logHausdorffMeasure_eq_zero`: equivalence of the paper's Hausdorff dimension,
  Mathlib's `dimH`, and the logarithmic Hausdorff dimension.

## Source correspondence

* `def:Hausdorff measures` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1047-1057`)
* `def:ln-Hausdorff measures` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1243-1265`)
* `prop:properties of the ln-measure`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1270-1303`)
* `eq:delta logarithmic measure in A is controlled by delta Hausdorff measure`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1305-1332`)
* `def:Hausdorff dimension and logarithmic Hausdorff dimension`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1335-1351`)
* `prop:equality between Hausdorff-D`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1354-1396`)

## Formalization notes

* `prop:properties of the ln-measure` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1270`):
  the statement asserts on an arbitrary metric space `X` that `ζ(A) := g_{s,β}(diam A)` satisfies
  positivity/finiteness on small closed balls, `5`-ball doubling, center-shift comparability, and
  measurability of `x ↦ ζ(B_σ(x))` because `diam(B_σ(x)) = 2σ`. On disconnected spaces with
  isolated points such as `{0, 1} ⊂ ℝ` (`not_isCaratheodoryAdmissible_logGauge_twoPoint`), small
  closed balls are singletons of diameter `0`, so `ζ(B_σ(x)) = 0` and positivity fails; even on
  the compact connected Ahlfors `1`-regular unit interval `[0, 1]`
  (`exists_ne_logGauge_closedBall_unitInterval`), `x ↦ ζ(B_{1/4}(x))` is not constant. Under a
  linear closed-ball diameter lower bound `κ R ≤ diam(B_R(x))` — which holds automatically on
  every Ahlfors `s₀`-regular space (`s₀ > 0`) of positive diameter by
  `exists_ediam_closedBall_ge_of_isAhlforsRegular` — positivity/finiteness, `5`-ball doubling, and
  center-shift comparability hold (`isCaratheodoryAdmissible_logGauge_of_isAhlforsRegular`), while
  Borel measurability of `x ↦ ζ(B_R(x))` holds on proper metric spaces and nontrivial normed
  spaces (`measurable_logGauge_ediam_closedBall_of_properSpace`,
  `measurable_logGauge_ediam_closedBall_of_normedSpace`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_12954

/-! ### 1. Carathéodory–Hausdorff Bridge and Closed-Ball Diameter Lower Bounds -/

section HausdorffBridge

/-- When a set function depends only on `ediam`, restricting Carathéodory covers to Borel sets
does not change `caratheodoryApprox` on any opens-measurable extended metric space, because
`closure S` is closed (hence measurable) with `ediam (closure S) = ediam S`. -/
theorem caratheodoryApprox_ediam_eq_mkMetric_pre {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (m : ℝ≥0∞ → ℝ≥0∞) (δ : ℝ≥0∞) :
    caratheodoryApprox (fun S : Set X ↦ m (ediam S)) δ =
      OuterMeasure.mkMetric'.pre (fun S : Set X ↦ m (ediam S)) δ := by
  rw [caratheodoryApprox_eq_mkMetric_pre]
  apply le_antisymm
  · rw [OuterMeasure.mkMetric'.le_pre]
    intro S hS
    have hcl : ediam (closure S) ≤ δ := by rwa [ediam_closure]
    calc OuterMeasure.mkMetric'.pre (fun T : Set X ↦ ⨅ (_ : MeasurableSet T), m (ediam T)) δ S
        ≤ OuterMeasure.mkMetric'.pre
            (fun T : Set X ↦ ⨅ (_ : MeasurableSet T), m (ediam T)) δ (closure S) :=
          OuterMeasure.mono _ subset_closure
      _ ≤ ⨅ (_ : MeasurableSet (closure S)), m (ediam (closure S)) :=
          OuterMeasure.mkMetric'.pre_le hcl
      _ = m (ediam S) := by rw [iInf_pos measurableSet_closure, ediam_closure]
  · rw [OuterMeasure.mkMetric'.le_pre]
    exact fun S hS ↦ le_iInf fun _ ↦ OuterMeasure.mkMetric'.pre_le hS

/-- `caratheodoryOuter` of `S ↦ m (ediam S)` agrees with `OuterMeasure.mkMetric m`. -/
theorem caratheodoryOuter_ediam_eq_mkMetric {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (m : ℝ≥0∞ → ℝ≥0∞) :
    caratheodoryOuter (fun S : Set X ↦ m (ediam S)) = OuterMeasure.mkMetric m := by
  simp_rw [caratheodoryOuter_def, caratheodoryApprox_ediam_eq_mkMetric_pre]
  rfl

/-- `caratheodoryMeasure` of `S ↦ m (ediam S)` agrees with `Measure.mkMetric m` on Borel
spaces. -/
theorem caratheodoryMeasure_ediam_eq_mkMetric {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : ℝ≥0∞ → ℝ≥0∞) :
    caratheodoryMeasure (fun S : Set X ↦ m (ediam S)) = Measure.mkMetric m := by
  apply Measure.toOuterMeasure_injective
  rw [caratheodoryMeasure_def, Measure.mkMetric'_toOuterMeasure, ← caratheodoryOuter_eq_mkMetric',
    trim_caratheodoryOuter, caratheodoryOuter_ediam_eq_mkMetric, Measure.mkMetric_toOuterMeasure]

/-- Carathéodory's construction applied to `S ↦ (ediam S) ^ d` coincides with the canonical
Hausdorff measure `μH[d]`. -/
theorem caratheodoryMeasure_ediam_rpow_eq_hausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (d : ℝ) :
    caratheodoryMeasure (fun S : Set X ↦ (ediam S) ^ d) = (μH[d] : Measure X) :=
  caratheodoryMeasure_ediam_eq_mkMetric (fun r ↦ r ^ d)

/-- Unrestricted countable `δ`-cover formula for `caratheodoryApprox (fun S ↦ m (ediam S)) δ`
whenever `m 0 = 0`. -/
theorem caratheodoryApprox_ediam_eq_inf_cover {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : ℝ≥0∞ → ℝ≥0∞} (hm₀ : m 0 = 0) (δ : ℝ≥0∞) (E : Set X) :
    caratheodoryApprox (fun S : Set X ↦ m (ediam S)) δ E =
      ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ),
        ∑' n, m (ediam (t n)) := by
  classical
  apply le_antisymm
  · refine le_iInf fun t ↦ le_iInf fun hcov ↦ le_iInf fun hdiam ↦ ?_
    have hcov_cl : E ⊆ ⋃ n, closure (t n) := hcov.trans (iUnion_mono fun _ ↦ subset_closure)
    refine (caratheodoryApprox_le_tsum hcov_cl (fun _ _ ↦ measurableSet_closure)
      (fun n _ ↦ ?_)).trans (tsum_le_tsum fun n ↦ iSup_le fun _ ↦ by rw [ediam_closure])
    rw [ediam_closure]; exact hdiam n
  · rw [caratheodoryApprox_apply]
    refine le_iInf fun t ↦ le_iInf fun hcov ↦ ?_
    by_cases hgood : ∀ n, (t n).Nonempty → MeasurableSet (t n) ∧ ediam (t n) ≤ δ
    · let u : ℕ → Set X := fun n ↦ if (t n).Nonempty then t n else ∅
      have hcov_u : E ⊆ ⋃ n, u n := fun x hx ↦ by
        obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hx)
        exact mem_iUnion.mpr ⟨n, by simp [u, show (t n).Nonempty from ⟨x, hn⟩, hn]⟩
      have hdiam_u : ∀ n, ediam (u n) ≤ δ := fun n ↦ by
        by_cases hne : (t n).Nonempty
        · simp only [u, hne, ↓reduceIte]; exact (hgood n hne).2
        · simp [u, hne]
      refine iInf_le_of_le u (iInf_le_of_le hcov_u
        (iInf_le_of_le hdiam_u (tsum_le_tsum fun n ↦ ?_)))
      by_cases hne : (t n).Nonempty
      · rw [iSup_pos hne, iInf_pos (hgood n hne)]
        simp [u, hne]
      · simp [u, hne, hm₀]
    · push Not at hgood
      obtain ⟨n₀, hne₀, hbad⟩ := hgood
      have htop : (∑' n, ⨆ _ : (t n).Nonempty,
          ⨅ (_ : MeasurableSet (t n) ∧ ediam (t n) ≤ δ), m (ediam (t n))) = ⊤ := by
        refine tsum_eq_top_of_eq_top ⟨n₀, ?_⟩
        rw [iSup_pos hne₀, iInf_eq_top]
        exact fun h ↦ absurd h.2 (not_le_of_gt (hbad h.1))
      rw [htop]; exact le_top

/-- Unrestricted countable `δ`-cover formula for the `d`-dimensional approximating Hausdorff
outer measure when `0 < d`. -/
theorem caratheodoryApprox_ediam_rpow_eq_inf_cover {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {d : ℝ} (hd : 0 < d) (δ : ℝ≥0∞) (E : Set X) :
    caratheodoryApprox (fun S : Set X ↦ (ediam S) ^ d) δ E =
      ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ),
        ∑' n, (ediam (t n)) ^ d :=
  caratheodoryApprox_ediam_eq_inf_cover (m := fun r ↦ r ^ d)
    (ENNReal.zero_rpow_of_pos hd) δ E

/-- On any Ahlfors `s`-regular space with `s > 0`, closed balls of radius `0 < R < diam X` satisfy
a uniform linear diameter lower bound `κ * R ≤ ediam (closedBall x R)` for some `0 < κ ≤ 2`. -/
theorem exists_ediam_closedBall_ge_of_isAhlforsRegular {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {s : ℝ} (hs : 0 < s) (μ : Measure X) [IsAhlforsRegular s μ] :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 2 ∧ ∀ (x : X) {R : ℝ}, 0 < R →
      ENNReal.ofReal R < ediam (univ : Set X) →
      ENNReal.ofReal (κ * R) ≤ ediam (closedBall x R) := by
  have h := isAhlforsRegularWith_constants s μ
  set c : ℝ := (lowerAhlforsRegularConstant s μ : ℝ)
  set C : ℝ := (upperAhlforsRegularConstant s μ : ℝ)
  have hc : 0 < c := NNReal.coe_pos.mpr h.left_pos
  have hC : 0 < C := NNReal.coe_pos.mpr h.right_pos
  have hratio_pos : 0 < c / (2 * C) := div_pos hc (mul_pos zero_lt_two hC)
  let κ : ℝ := min (1 / 2) ((c / (2 * C)) ^ (1 / s))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (Real.rpow_pos_of_pos hratio_pos _)
  refine ⟨κ, hκ_pos, (min_le_left _ _).trans (by norm_num), fun x R hR hR_diam ↦ ?_⟩
  have hκR_pos : 0 < κ * R := mul_pos hκ_pos hR
  have hκs_le : κ ^ s ≤ c / (2 * C) := by
    calc κ ^ s ≤ ((c / (2 * C)) ^ (1 / s)) ^ s :=
          Real.rpow_le_rpow hκ_pos.le (min_le_right _ _) hs.le
      _ = (c / (2 * C)) ^ ((1 / s) * s) := (Real.rpow_mul hratio_pos.le _ _).symm
      _ = c / (2 * C) := by rw [one_div_mul_cancel hs.ne', Real.rpow_one]
  have hCκ_lt : C * (κ * R) ^ s < c * R ^ s := by
    have h1 : C * κ ^ s ≤ c / 2 := by
      have := mul_le_mul_of_nonneg_left hκs_le hC.le
      have heq : C * (c / (2 * C)) = c / 2 := by field_simp [hC.ne']
      linarith
    calc C * (κ * R) ^ s = (C * κ ^ s) * R ^ s := by
          rw [Real.mul_rpow hκ_pos.le hR.le, mul_assoc]
      _ < c * R ^ s := mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hR s)
  have hμ_small : μ (closedBall x (κ * R)) ≤ ENNReal.ofReal (C * (κ * R) ^ s) := by
    rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_pos hκR_pos,
      ENNReal.ofReal_eq_coe_nnreal hC.le]
    exact h.measure_closedBall_le x hκR_pos
  have hμ_large : ENNReal.ofReal (c * R ^ s) ≤ μ (closedBall x R) := by
    rw [ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_rpow_of_pos hR,
      ENNReal.ofReal_eq_coe_nnreal hc.le]
    exact h.le_measure_closedBall x hR hR_diam
  have hμ_lt : μ (closedBall x (κ * R)) < μ (closedBall x R) :=
    hμ_small.trans_lt (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hc (Real.rpow_pos_of_pos hR s))).mpr hCκ_lt)
      hμ_large)
  obtain ⟨y, hyR, hyκ⟩ := not_subset.mp (fun hsub ↦ hμ_lt.not_ge (measure_mono hsub))
  rw [mem_closedBall, not_le] at hyκ
  exact (ENNReal.ofReal_le_ofReal hyκ.le).trans
    (edist_dist y x ▸ edist_le_ediam_of_mem hyR (mem_closedBall_self hR.le))

/-- Under a linear closed-ball diameter lower bound `κ * R ≤ ediam (closedBall x R)`, the
Hausdorff gauge `S ↦ (ediam S) ^ d` (`0 ≤ d`) is Carathéodory admissible and satisfies the
center-shift comparability bound on closed balls. -/
theorem isCaratheodoryAdmissible_ediam_rpow_of_diam_closedBall_ge {X : Type*}
    [PseudoMetricSpace X] {d κ : ℝ} (hd : 0 ≤ d) (hκ : 0 < κ) {R₀ : ℝ≥0∞} (hR₀ : 0 < R₀)
    (hdiam_lb : ∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < R₀ →
      ENNReal.ofReal (κ * R) ≤ ediam (closedBall x R)) :
    ∃ (lam lam' : ℝ≥0), 0 < lam' ∧
      IsCaratheodoryAdmissible (fun S : Set X ↦ (ediam S) ^ d) R₀ lam R₀ ∧
      (∀ (x y : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < R₀ →
        (ediam (closedBall x R)) ^ d ≤ (lam' : ℝ≥0∞) * (ediam (closedBall y R)) ^ d) := by
  have h10κ : 0 < (10 / κ) ^ d := Real.rpow_pos_of_pos (div_pos (by norm_num) hκ) d
  have h2κ : 0 < (2 / κ) ^ d := Real.rpow_pos_of_pos (div_pos zero_lt_two hκ) d
  let lam : ℝ≥0 := ⟨(10 / κ) ^ d, h10κ.le⟩
  let lam' : ℝ≥0 := ⟨(2 / κ) ^ d, h2κ.le⟩
  refine ⟨lam, lam', h2κ,
    isCaratheodoryAdmissible_iff.mpr ⟨hR₀, h10κ, hR₀, ?_, ?_⟩, ?_⟩
  · intro x R hR hR_lt
    have hpos : 0 < ediam (closedBall x R) :=
      (ENNReal.ofReal_pos.mpr (mul_pos hκ hR)).trans_le (hdiam_lb x hR hR_lt)
    have hlt_top : ediam (closedBall x R) < ⊤ :=
      (Metric.ediam_closedBall_le x R).trans_lt ENNReal.ofReal_lt_top
    exact ⟨ENNReal.rpow_pos hpos hlt_top.ne, ENNReal.rpow_lt_top_of_nonneg hd hlt_top.ne⟩
  · intro x R hR hR_lt
    have hκR_pos : 0 < κ * R := mul_pos hκ hR
    have hlow := hdiam_lb x hR hR_lt
    have hupp : ediam (closedBall x (5 * R)) ≤ ENNReal.ofReal (10 * R) :=
      (Metric.ediam_closedBall_le x (5 * R)).trans_eq (by congr 1; ring)
    calc (ediam (closedBall x (5 * R))) ^ d
        ≤ (ENNReal.ofReal (10 * R)) ^ d := ENNReal.rpow_le_rpow hupp hd
      _ = ENNReal.ofReal ((10 * R) ^ d) := ENNReal.ofReal_rpow_of_pos (mul_pos (by norm_num) hR)
      _ = ENNReal.ofReal ((10 / κ) ^ d * (κ * R) ^ d) := by
          have heq : 10 * R = (10 / κ) * (κ * R) := by field_simp [hκ.ne']
          rw [heq, Real.mul_rpow (div_pos (by norm_num) hκ).le hκR_pos.le]
      _ = (lam : ℝ≥0∞) * (ENNReal.ofReal (κ * R)) ^ d := by
          rw [ENNReal.ofReal_mul h10κ.le, ENNReal.ofReal_rpow_of_pos hκR_pos,
            ENNReal.ofReal_eq_coe_nnreal h10κ.le]
          rfl
      _ ≤ (lam : ℝ≥0∞) * (ediam (closedBall x R)) ^ d := by
          gcongr
  · intro x y R hR hR_lt
    have hκR_pos : 0 < κ * R := mul_pos hκ hR
    have hlow := hdiam_lb y hR hR_lt
    calc (ediam (closedBall x R)) ^ d
        ≤ (ENNReal.ofReal (2 * R)) ^ d :=
          ENNReal.rpow_le_rpow (Metric.ediam_closedBall_le x R) hd
      _ = ENNReal.ofReal ((2 * R) ^ d) := ENNReal.ofReal_rpow_of_pos (mul_pos zero_lt_two hR)
      _ = ENNReal.ofReal ((2 / κ) ^ d * (κ * R) ^ d) := by
          have heq : 2 * R = (2 / κ) * (κ * R) := by field_simp [hκ.ne']
          rw [heq, Real.mul_rpow (div_pos zero_lt_two hκ).le hκR_pos.le]
      _ = (lam' : ℝ≥0∞) * (ENNReal.ofReal (κ * R)) ^ d := by
          rw [ENNReal.ofReal_mul h2κ.le, ENNReal.ofReal_rpow_of_pos hκR_pos,
            ENNReal.ofReal_eq_coe_nnreal h2κ.le]
          rfl
      _ ≤ (lam' : ℝ≥0∞) * (ediam (closedBall y R)) ^ d := by
          gcongr

/-- On any Ahlfors `s`-regular space with `s > 0` and `0 < ediam univ`, the Hausdorff gauge
`S ↦ (ediam S) ^ d` (`0 ≤ d`) is Carathéodory admissible and satisfies center-shift comparability
on all closed balls of radius `0 < R < diam X`. -/
theorem isCaratheodoryAdmissible_ediam_rpow_of_isAhlforsRegular {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (μ : Measure X)
    [IsAhlforsRegular s μ] (hdiam : 0 < ediam (univ : Set X)) :
    ∃ (lam lam' : ℝ≥0), 0 < lam' ∧
      IsCaratheodoryAdmissible (fun S : Set X ↦ (ediam S) ^ d)
        (ediam (univ : Set X)) lam (ediam (univ : Set X)) ∧
      (∀ (x y : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < ediam (univ : Set X) →
        (ediam (closedBall x R)) ^ d ≤ (lam' : ℝ≥0∞) * (ediam (closedBall y R)) ^ d) := by
  obtain ⟨κ, hκ, _, hlb⟩ := exists_ediam_closedBall_ge_of_isAhlforsRegular hs μ
  exact isCaratheodoryAdmissible_ediam_rpow_of_diam_closedBall_ge hd hκ hdiam hlb

end HausdorffBridge

/-! ### 2. Logarithmic Gauge and Logarithmic Hausdorff Measure -/

section LogGauge

/-- The logarithmic gauge function `g_{s,β} : ℝ≥0∞ → ℝ≥0∞`, mapping `0 ↦ 0`, `1, ⊤ ↦ ⊤`, and
`r ∈ (0, ⊤) \ {1}` to `r^s / |log r|^β`. -/
noncomputable def logGauge (s β : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = 0 then 0
  else if r = 1 ∨ r = ⊤ then ⊤
  else ENNReal.ofReal (r.toReal ^ s / |Real.log r.toReal| ^ β)

/-- Unapplied definitional equality for `logGauge`. -/
theorem logGauge_def (s β : ℝ) :
    logGauge s β = fun r : ℝ≥0∞ ↦
      if r = 0 then 0
      else if r = 1 ∨ r = ⊤ then ⊤
      else ENNReal.ofReal (r.toReal ^ s / |Real.log r.toReal| ^ β) := by
  rfl

/-- Applied definitional equality for `logGauge`. -/
theorem logGauge_apply (s β : ℝ) (r : ℝ≥0∞) :
    logGauge s β r =
      if r = 0 then 0
      else if r = 1 ∨ r = ⊤ then ⊤
      else ENNReal.ofReal (r.toReal ^ s / |Real.log r.toReal| ^ β) := by
  rfl

/-- `logGauge` vanishes at `0`. -/
@[simp, grind =]
theorem logGauge_zero (s β : ℝ) : logGauge s β 0 = 0 := by simp [logGauge_apply]

/-- `logGauge` takes the value `⊤` at `1`. -/
@[simp, grind =]
theorem logGauge_one (s β : ℝ) : logGauge s β 1 = ⊤ := by simp [logGauge_apply]

/-- `logGauge` takes the value `⊤` at `⊤`. -/
@[simp, grind =]
theorem logGauge_top (s β : ℝ) : logGauge s β ⊤ = ⊤ := by simp [logGauge_apply]

/-- Formula for `logGauge s β r` when `r ∉ {0, 1, ⊤}`. -/
theorem logGauge_of_ne (s β : ℝ) {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) (hr_top : r ≠ ⊤) :
    logGauge s β r = ENNReal.ofReal (r.toReal ^ s / |Real.log r.toReal| ^ β) := by
  rw [logGauge_apply]
  split_ifs with h0 h1
  · exact absurd h0 hr₀
  · exact absurd h1 (not_or.mpr ⟨hr₁, hr_top⟩)
  · rfl

/-- Formula for `logGauge s β (ENNReal.ofReal r)` when `0 < r` and `r ≠ 1`. -/
theorem logGauge_ofReal (s β : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≠ 1) :
    logGauge s β (ENNReal.ofReal r) = ENNReal.ofReal (r ^ s / |Real.log r| ^ β) := by
  have h0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have h1 : ENNReal.ofReal r ≠ 1 := fun heq ↦
    hr₁ (by simpa [ENNReal.toReal_ofReal hr.le] using congrArg ENNReal.toReal heq)
  rw [logGauge_of_ne s β h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]

/-- `logGauge s β r` is strictly positive for `0 < r < ⊤` with `r ≠ 1`. -/
theorem logGauge_pos (s β : ℝ) {r : ℝ≥0∞} (hr₀ : 0 < r) (hr₁ : r ≠ 1) (hr_top : r < ⊤) :
    0 < logGauge s β r := by
  rw [logGauge_of_ne s β hr₀.ne' hr₁ hr_top.ne, ENNReal.ofReal_pos]
  have htr_pos : 0 < r.toReal := ENNReal.toReal_pos hr₀.ne' hr_top.ne
  have htr_ne : r.toReal ≠ 1 := fun h ↦
    hr₁ (by rw [← ENNReal.ofReal_toReal hr_top.ne, h, ENNReal.ofReal_one])
  have hlog : 0 < |Real.log r.toReal| :=
    abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one htr_pos htr_ne)
  exact div_pos (Real.rpow_pos_of_pos htr_pos s) (Real.rpow_pos_of_pos hlog β)

/-- `logGauge s β r` is finite for `r ≠ 1` and `r < ⊤`. -/
theorem logGauge_lt_top (s β : ℝ) {r : ℝ≥0∞} (hr₁ : r ≠ 1) (hr_top : r < ⊤) :
    logGauge s β r < ⊤ := by
  by_cases hr₀ : r = 0
  · simp [hr₀]
  · rw [logGauge_of_ne s β hr₀ hr₁ hr_top.ne]; exact ENNReal.ofReal_lt_top

/-- `logGauge s β` is Borel measurable on `ℝ≥0∞`. -/
theorem measurable_logGauge (s β : ℝ) : Measurable (logGauge s β) := by
  rw [logGauge_def]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Measurable.ite ((measurableSet_singleton 1).union (measurableSet_singleton ⊤))
    measurable_const (ENNReal.measurable_ofReal.comp ?_)
  exact (ENNReal.measurable_toReal.pow_const s).div
    ((continuous_abs.measurable.comp
      (Real.measurable_log.comp ENNReal.measurable_toReal)).pow_const β)

/-- For `0 ≤ s` and `0 < β`, `logGauge s β` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_logGauge_Iic_one {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β) :
    StrictMonoOn (logGauge s β) (Iic (1 : ℝ≥0∞)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [mem_Iic] at hr₁ hr₂
  rcases eq_or_lt_of_le hr₂ with rfl | hr₂_lt_one
  · rw [logGauge_one]
    exact logGauge_lt_top s β hlt.ne (hlt.trans ENNReal.one_lt_top)
  · rcases eq_zero_or_pos r₁ with rfl | hr₁_pos
    · rw [logGauge_zero]
      exact logGauge_pos s β hlt hr₂_lt_one.ne (hr₂_lt_one.trans ENNReal.one_lt_top)
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
      have hr₁_lt_one : r₁ < 1 := hlt.trans hr₂_lt_one
      have hr₁_top : r₁ ≠ ⊤ := (hr₁_lt_one.trans ENNReal.one_lt_top).ne
      have hr₂_top : r₂ ≠ ⊤ := (hr₂_lt_one.trans ENNReal.one_lt_top).ne
      rw [logGauge_of_ne s β hr₁_pos.ne' hr₁_lt_one.ne hr₁_top,
        logGauge_of_ne s β hr₂_pos.ne' hr₂_lt_one.ne hr₂_top]
      have hx₁_pos : 0 < r₁.toReal := ENNReal.toReal_pos hr₁_pos.ne' hr₁_top
      have hx₂_pos : 0 < r₂.toReal := ENNReal.toReal_pos hr₂_pos.ne' hr₂_top
      have hx_lt : r₁.toReal < r₂.toReal := (ENNReal.toReal_lt_toReal hr₁_top hr₂_top).mpr hlt
      have hx₂_lt_one : r₂.toReal < 1 := by
        simpa using (ENNReal.toReal_lt_toReal hr₂_top ENNReal.one_ne_top).mpr hr₂_lt_one
      have hlog₂_neg : Real.log r₂.toReal < 0 := Real.log_neg hx₂_pos hx₂_lt_one
      have hlog₁_lt_log₂ : Real.log r₁.toReal < Real.log r₂.toReal :=
        Real.log_lt_log hx₁_pos hx_lt
      have habs₂_pos : 0 < |Real.log r₂.toReal| := abs_pos.mpr hlog₂_neg.ne
      have habs_lt : |Real.log r₂.toReal| < |Real.log r₁.toReal| := by
        rw [abs_of_neg hlog₂_neg, abs_of_neg (hlog₁_lt_log₂.trans hlog₂_neg)]; linarith
      have hden_pos₂ : 0 < |Real.log r₂.toReal| ^ β := Real.rpow_pos_of_pos habs₂_pos β
      have hden_lt : |Real.log r₂.toReal| ^ β < |Real.log r₁.toReal| ^ β :=
        Real.rpow_lt_rpow habs₂_pos.le habs_lt hβ
      refine (ENNReal.ofReal_lt_ofReal_iff
        (div_pos (Real.rpow_pos_of_pos hx₂_pos s) hden_pos₂)).mpr ?_
      calc r₁.toReal ^ s / |Real.log r₁.toReal| ^ β
          < r₁.toReal ^ s / |Real.log r₂.toReal| ^ β :=
            div_lt_div_of_pos_left (Real.rpow_pos_of_pos hx₁_pos s) hden_pos₂ hden_lt
        _ ≤ r₂.toReal ^ s / |Real.log r₂.toReal| ^ β :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow hx₁_pos.le hx_lt.le hs) hden_pos₂.le

/-- For `0 ≤ s` and `0 < β`, `logGauge s β` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_logGauge_Iio_one {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β) :
    StrictMonoOn (logGauge s β) (Iio (1 : ℝ≥0∞)) :=
  (strictMonoOn_logGauge_Iic_one hs hβ).mono Iio_subset_Iic_self

/-- For `0 ≤ s` and `0 < β`, `logGauge s β` is monotone on `[0, 1]`. -/
theorem monotoneOn_logGauge_Iic_one {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β) :
    MonotoneOn (logGauge s β) (Iic (1 : ℝ≥0∞)) :=
  (strictMonoOn_logGauge_Iic_one hs hβ).monotoneOn

/-- For `0 ≤ s` and `0 < β`, `logGauge s β` is monotone on `[0, 1)`. -/
theorem monotoneOn_logGauge_Iio_one {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β) :
    MonotoneOn (logGauge s β) (Iio (1 : ℝ≥0∞)) :=
  (strictMonoOn_logGauge_Iio_one hs hβ).monotoneOn

/-- Pointwise monotonicity of `logGauge s β` for `r₁ ≤ r₂ ≤ 1`. -/
theorem logGauge_mono {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β) {r₁ r₂ : ℝ≥0∞}
    (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1) :
    logGauge s β r₁ ≤ logGauge s β r₂ :=
  monotoneOn_logGauge_Iic_one hs hβ (hle.trans hr₂) hr₂ hle

/-- The `δ`-approximating logarithmic Hausdorff outer measure `Λ^{s,β}_δ`. -/
noncomputable def logHausdorffApprox {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    (s β : ℝ) (δ : ℝ≥0∞) : OuterMeasure X :=
  caratheodoryApprox (fun S : Set X ↦ logGauge s β (ediam S)) δ

/-- Definitional unfolding of `logHausdorffApprox`. -/
theorem logHausdorffApprox_def {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    (s β : ℝ) (δ : ℝ≥0∞) :
    logHausdorffApprox s β δ =
      caratheodoryApprox (fun S : Set X ↦ logGauge s β (ediam S)) δ := by
  rfl

/-- The `s`-dimensional logarithmic Hausdorff measure `Λ^{s,β}` with decreasing factor `β`. -/
noncomputable def logHausdorffMeasure {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (s β : ℝ) : Measure X :=
  caratheodoryMeasure (fun S : Set X ↦ logGauge s β (ediam S))

/-- Definitional unfolding of `logHausdorffMeasure`. -/
theorem logHausdorffMeasure_def {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s β : ℝ) :
    logHausdorffMeasure s β =
      caratheodoryMeasure (fun S : Set X ↦ logGauge s β (ediam S)) := by
  rfl

/-- `logHausdorffMeasure s β` agrees on all sets with `⨆ δ > 0, logHausdorffApprox s β δ`. -/
theorem logHausdorffMeasure_apply {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s β : ℝ) (A : Set X) :
    logHausdorffMeasure s β A = ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), logHausdorffApprox s β δ A := by
  rw [logHausdorffMeasure_def, caratheodoryMeasure_apply]; rfl

/-- Limit characterization `lim_{δ → 0⁺} Λ^{s,β}_δ(A) = Λ^{s,β}(A)`. -/
theorem tendsto_logHausdorffApprox_logHausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (s β : ℝ) (A : Set X) :
    Tendsto (fun δ : ℝ≥0∞ ↦ logHausdorffApprox s β δ A) (𝓝[>] 0)
      (𝓝 (logHausdorffMeasure s β A)) := by
  rw [logHausdorffMeasure_def]
  exact tendsto_caratheodoryApprox_caratheodoryMeasure _ A

/-- Identification of `logHausdorffMeasure s β` with `Measure.mkMetric (logGauge s β)`. -/
theorem logHausdorffMeasure_eq_mkMetric {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (s β : ℝ) :
    (logHausdorffMeasure s β : Measure X) = Measure.mkMetric (logGauge s β) := by
  rw [logHausdorffMeasure_def, caratheodoryMeasure_ediam_eq_mkMetric]

/-- Unrestricted countable `δ`-cover formula for `logHausdorffApprox s β δ E`. -/
theorem logHausdorffApprox_eq_inf_cover {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (s β : ℝ) (δ : ℝ≥0∞) (E : Set X) :
    logHausdorffApprox s β δ E =
      ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ),
        ∑' n, logGauge s β (ediam (t n)) := by
  rw [logHausdorffApprox_def]
  exact caratheodoryApprox_ediam_eq_inf_cover (logGauge_zero s β) δ E

end LogGauge

/-! ### 3. Closed-Ball Properties of the Logarithmic Gauge: Counterexamples and Sharp Repair -/

section LogMeasureProperties

/-- Extended diameter of the canonical 2-point metric space `{0, 1} ⊂ ℝ` equals `1`. -/
theorem ediam_univ_twoPointReal :
    ediam (univ : Set ({(0 : ℝ), 1} : Set ℝ)) = 1 := by
  apply le_antisymm
  · refine (ediam_le_of_forall_dist_le (C := 1) fun a _ b _ ↦ ?_).trans_eq ENNReal.ofReal_one
    rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
    · simp [Subtype.dist_eq, ha, hb]
    · rw [mem_singleton_iff] at hb; simp [Subtype.dist_eq, ha, hb]
    · rw [mem_singleton_iff] at ha; simp [Subtype.dist_eq, ha, hb]
    · rw [mem_singleton_iff] at ha hb; simp [Subtype.dist_eq, ha, hb]
  · let p₀ : ({(0 : ℝ), 1} : Set ℝ) := ⟨0, Or.inl rfl⟩
    let p₁ : ({(0 : ℝ), 1} : Set ℝ) := ⟨1, Or.inr rfl⟩
    have hed : edist p₀ p₁ = 1 := by rw [edist_dist, Subtype.dist_eq]; norm_num [p₀, p₁]
    exact hed ▸ edist_le_ediam_of_mem (mem_univ p₀) (mem_univ p₁)

/-- Counterexample on the 2-point metric space `{0, 1} ⊂ ℝ`: for every choice of parameters,
`A ↦ logGauge s β (ediam A)` fails `IsCaratheodoryAdmissible` because sufficiently small closed
balls are singletons of diameter `0`. -/
theorem not_isCaratheodoryAdmissible_logGauge_twoPoint (s β : ℝ) (I : ℝ≥0∞) (lam : ℝ≥0)
    (γ : ℝ≥0∞) :
    ¬ IsCaratheodoryAdmissible
        (fun A : Set ({(0 : ℝ), 1} : Set ℝ) ↦ logGauge s β (ediam A)) I lam γ := by
  intro hadm
  rcases isCaratheodoryAdmissible_iff.mp hadm with ⟨hI, _, _, hpos, _⟩
  let R : ℝ := if I = ⊤ then 1 / 2 else min (1 / 2) (I.toReal / 2)
  have hR_pos : 0 < R := by
    by_cases htop : I = ⊤
    · simp [R, htop]
    · simp only [R, htop, ↓reduceIte]
      exact lt_min (by norm_num) (half_pos (ENNReal.toReal_pos hI.ne' htop))
  have hR_lt_one : R < 1 := by
    by_cases htop : I = ⊤
    · simp [R, htop]; norm_num
    · simp only [R, htop, ↓reduceIte]
      exact (min_le_left _ _).trans_lt (by norm_num)
  have hR_lt_I : ENNReal.ofReal R < I := by
    by_cases htop : I = ⊤
    · rw [htop]; exact ENNReal.ofReal_lt_top
    · simp only [R, htop, ↓reduceIte]
      have hIt : 0 < I.toReal := ENNReal.toReal_pos hI.ne' htop
      calc ENNReal.ofReal (min (1 / 2) (I.toReal / 2))
          ≤ ENNReal.ofReal (I.toReal / 2) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ < ENNReal.ofReal I.toReal := (ENNReal.ofReal_lt_ofReal_iff hIt).mpr (half_lt_self hIt)
        _ = I := ENNReal.ofReal_toReal htop
  let p₀ : ({(0 : ℝ), 1} : Set ℝ) := ⟨0, Or.inl rfl⟩
  have hsub : closedBall p₀ R ⊆ {p₀} := fun y hy ↦ by
    rw [mem_singleton_iff]
    ext
    rcases y.2 with hy0 | hy1
    · exact hy0
    · exfalso
      have hy_val : (y : ℝ) = 1 := hy1
      have hp0_val : (p₀ : ℝ) = 0 := rfl
      rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq, hy_val, hp0_val] at hy
      norm_num at hy
      linarith
  have hed : ediam (closedBall p₀ R) = 0 :=
    nonpos_iff_eq_zero.mp ((ediam_mono hsub).trans_eq ediam_singleton)
  have h0 := (hpos p₀ hR_pos hR_lt_I).1
  rw [hed, logGauge_zero] at h0
  exact lt_irrefl 0 h0

/-- Extended diameter of the compact unit interval `Icc (0 : ℝ) 1` equals `1`. -/
theorem ediam_univ_unitInterval :
    ediam (univ : Set (Icc (0 : ℝ) 1)) = 1 := by
  apply le_antisymm
  · refine (ediam_le_of_forall_dist_le (C := 1) fun a _ b _ ↦ ?_).trans_eq ENNReal.ofReal_one
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩
  · let p₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let p₁ : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have hed : edist p₀ p₁ = 1 := by rw [edist_dist, Subtype.dist_eq]; norm_num [p₀, p₁]
    exact hed ▸ edist_le_ediam_of_mem (mem_univ p₀) (mem_univ p₁)

/-- Restricted Lebesgue measure on the compact connected unit interval `Icc (0 : ℝ) 1` is Ahlfors
`1`-regular. -/
theorem isAhlforsRegular_unitInterval :
    IsAhlforsRegular 1 (Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume) := by
  set μI : Measure (Icc (0 : ℝ) 1) := Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have hball : ∀ (x : Icc (0 : ℝ) 1) {r : ℝ}, 0 < r →
      μI (closedBall x r) = ENNReal.ofReal (min 1 (x.1 + r) - max 0 (x.1 - r)) := by
    intro x r _
    have himg : Subtype.val '' closedBall x r = Icc (max 0 (x.1 - r)) (min 1 (x.1 + r)) := by
      ext t
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le] at hy
        exact ⟨max_le y.2.1 (by linarith), le_min y.2.2 (by linarith)⟩
      · rintro ⟨ht₁, ht₂⟩
        refine ⟨⟨t, (le_max_left _ _).trans ht₁, ht₂.trans (min_le_left _ _)⟩, ?_, rfl⟩
        rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
        exact ⟨by linarith [(le_max_right 0 (x.1 - r)).trans ht₁],
          by linarith [ht₂.trans (min_le_right 1 (x.1 + r))]⟩
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _
      isClosed_closedBall.measurableSet, himg, Real.volume_Icc]
  have hlow : IsLowerAhlforsRegularWith 1 (1 / 2 : ℝ≥0) μI := by
    refine ⟨by norm_num, fun x r hr hr_diam ↦ ?_⟩
    rw [ediam_univ_unitInterval] at hr_diam
    have hr1 : r < 1 := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.one_ne_top).mpr hr_diam
      simpa [ENNReal.toReal_ofReal hr.le] using this
    rw [hball x hr, ENNReal.rpow_one, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    by_cases hx : x.1 ≤ 1 / 2
    · linarith [le_min (by linarith : x.1 + r / 2 ≤ 1) (by linarith : x.1 + r / 2 ≤ x.1 + r),
        max_le x.2.1 (by linarith : x.1 - r ≤ x.1)]
    · linarith [max_le (by linarith : 0 ≤ x.1 - r / 2) (by linarith : x.1 - r ≤ x.1 - r / 2),
        le_min x.2.2 (by linarith : x.1 ≤ x.1 + r)]
  have hupp : IsUpperAhlforsRegularWith 1 (2 : ℝ≥0) μI := by
    refine ⟨by norm_num, fun x r hr ↦ ?_⟩
    rw [hball x hr, ENNReal.rpow_one, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith [le_max_right 0 (x.1 - r), min_le_right 1 (x.1 + r)]
  exact IsAhlforsRegularWith.isAhlforsRegular ⟨hlow, hupp⟩

/-- Counterexample on the compact connected Ahlfors `1`-regular space `Icc (0 : ℝ) 1`: for
`σ = 1 / 4 < 1 / 2`, `x ↦ logGauge s β (ediam (closedBall x σ))` is not constant across centers
(`x = 0` gives diameter `1 / 4` whereas `x = 1 / 2` gives diameter `1 / 2`). -/
theorem exists_ne_logGauge_closedBall_unitInterval {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β) :
    ∃ x y : Icc (0 : ℝ) 1,
      ediam (closedBall x (1 / 4)) = ENNReal.ofReal (1 / 4) ∧
      ediam (closedBall y (1 / 4)) = ENNReal.ofReal (1 / 2) ∧
      logGauge s β (ediam (closedBall x (1 / 4))) ≠
        logGauge s β (ediam (closedBall y (1 / 4))) := by
  let x : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let y : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hdx : ediam (closedBall x (1 / 4)) = ENNReal.ofReal (1 / 4) := by
    apply le_antisymm
    · refine ediam_le_of_forall_dist_le (C := 1 / 4) fun a ha b hb ↦ ?_
      rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq] at ha hb
      have ha' : a.1 ≤ 1 / 4 := by have := le_abs_self (a.1 - 0); linarith [a.2.1]
      have hb' : b.1 ≤ 1 / 4 := by have := le_abs_self (b.1 - 0); linarith [b.2.1]
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [a.2.1], by linarith [b.2.1]⟩
    · let q : Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num⟩
      have hx_mem : x ∈ closedBall x (1 / 4) := mem_closedBall_self (by norm_num)
      have hq_mem : q ∈ closedBall x (1 / 4) := by
        rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq]; norm_num [x, q]
      have hed : edist x q = ENNReal.ofReal (1 / 4) := by
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq]; norm_num [x, q]
      exact hed ▸ edist_le_ediam_of_mem hx_mem hq_mem
  have hdy : ediam (closedBall y (1 / 4)) = ENNReal.ofReal (1 / 2) := by
    apply le_antisymm
    · refine (Metric.ediam_closedBall_le y (1 / 4)).trans_eq ?_
      congr 1; norm_num
    · let q₁ : Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num⟩
      let q₂ : Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num⟩
      have hq₁ : q₁ ∈ closedBall y (1 / 4) := by
        rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq]; norm_num [y, q₁]
      have hq₂ : q₂ ∈ closedBall y (1 / 4) := by
        rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq]; norm_num [y, q₂]
      have hed : edist q₁ q₂ = ENNReal.ofReal (1 / 2) := by
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq]; norm_num [q₁, q₂]
      exact hed ▸ edist_le_ediam_of_mem hq₁ hq₂
  refine ⟨x, y, hdx, hdy, ?_⟩
  rw [hdx, hdy]
  have hlt : ENNReal.ofReal (1 / 4) < ENNReal.ofReal (1 / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hle : ENNReal.ofReal (1 / 2) ≤ 1 :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num)
  exact (strictMonoOn_logGauge_Iic_one hs hβ (hlt.le.trans hle) hle hlt).ne

/-- Sharp repaired admissibility theorem for the logarithmic gauge: whenever closed balls satisfy
a linear diameter lower bound `κ * R ≤ ediam (closedBall x R)` for `0 < R < R₀`, the set function
`A ↦ logGauge s β (ediam A)` (`0 ≤ s`, `0 < β`) satisfies positivity/finiteness on small balls,
`5`-ball doubling, and center-shift comparability across all pairs of centers. -/
theorem isCaratheodoryAdmissible_logGauge_of_diam_closedBall_ge {X : Type*} [PseudoMetricSpace X]
    {s β κ : ℝ} (hs : 0 ≤ s) (hβ : 0 < β) (hκ : 0 < κ) {R₀ : ℝ≥0∞} (hR₀ : 0 < R₀)
    (hdiam_lb : ∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < R₀ →
      ENNReal.ofReal (κ * R) ≤ ediam (closedBall x R)) :
    ∃ (I : ℝ≥0∞) (lam : ℝ≥0),
      IsCaratheodoryAdmissible (fun A : Set X ↦ logGauge s β (ediam A)) I lam I ∧
      (∀ (x y : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < I →
        logGauge s β (ediam (closedBall x R)) ≤
          (lam : ℝ≥0∞) * logGauge s β (ediam (closedBall y R))) := by
  let κ' : ℝ := min κ 1
  have hκ'_pos : 0 < κ' := lt_min hκ zero_lt_one
  have hκ'_le_one : κ' ≤ 1 := min_le_right _ _
  have hκ'_le_κ : κ' ≤ κ := min_le_left _ _
  let r_max : ℝ := Real.exp (-1) / 10
  have hr_max_pos : 0 < r_max := div_pos (Real.exp_pos (-1)) (by norm_num)
  let I : ℝ≥0∞ := min R₀ (ENNReal.ofReal r_max)
  have hI_pos : 0 < I := lt_min hR₀ (ENNReal.ofReal_pos.mpr hr_max_pos)
  have hlog_pos : 0 < Real.log (10 / κ') :=
    Real.log_pos ((one_lt_div hκ'_pos).mpr (by linarith))
  have hlam_real_pos : 0 < (10 / κ') ^ s * (1 + Real.log (10 / κ')) ^ β :=
    mul_pos (Real.rpow_pos_of_pos (div_pos (by norm_num) hκ'_pos) s)
      (Real.rpow_pos_of_pos (by linarith) β)
  let lam : ℝ≥0 := ⟨(10 / κ') ^ s * (1 + Real.log (10 / κ')) ^ β, hlam_real_pos.le⟩
  have hmain_bound : ∀ {R : ℝ}, 0 < R → ENNReal.ofReal R < I →
      logGauge s β (ENNReal.ofReal (10 * R)) ≤
        (lam : ℝ≥0∞) * logGauge s β (ENNReal.ofReal (κ' * R)) := by
    intro R hR hRI
    have hR_rmax : R < r_max :=
      (ENNReal.ofReal_lt_ofReal_iff hr_max_pos).mp (hRI.trans_le (min_le_right _ _))
    have h10R_le_exp : 10 * R ≤ Real.exp (-1) := by
      have : 10 * R < 10 * r_max := mul_lt_mul_of_pos_left hR_rmax (by norm_num)
      have heq : 10 * r_max = Real.exp (-1) := by simp [r_max]; ring
      linarith
    have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h10R_pos : 0 < 10 * R := by positivity
    have h10R_lt_one : 10 * R < 1 := h10R_le_exp.trans_lt hexp_lt_one
    have hκ'R_pos : 0 < κ' * R := mul_pos hκ'_pos hR
    have hκ'R_lt_one : κ' * R < 1 :=
      (mul_le_mul_of_nonneg_right (by linarith) hR.le).trans_lt h10R_lt_one
    rw [logGauge_ofReal s β h10R_pos h10R_lt_one.ne,
      logGauge_ofReal s β hκ'R_pos hκ'R_lt_one.ne,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg lam)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog10_le : Real.log (10 * R) ≤ -1 :=
      (Real.log_le_log h10R_pos h10R_le_exp).trans_eq (Real.log_exp (-1))
    have habs10_ge_one : 1 ≤ |Real.log (10 * R)| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hlogκ'_eq : |Real.log (κ' * R)| = Real.log (10 / κ') + |Real.log (10 * R)| := by
      have hsplit : κ' * R = (10 * R) / (10 / κ') := by field_simp [hκ'_pos.ne']
      rw [abs_of_neg (Real.log_neg hκ'R_pos hκ'R_lt_one),
        abs_of_neg (by linarith : Real.log (10 * R) < 0), hsplit,
        Real.log_div h10R_pos.ne' (by positivity)]
      ring
    have habs_le : |Real.log (κ' * R)| ≤ (1 + Real.log (10 / κ')) * |Real.log (10 * R)| := by
      rw [hlogκ'_eq]; nlinarith
    have habsκ'_pos : 0 < |Real.log (κ' * R)| := by linarith
    have habs10_pos : 0 < |Real.log (10 * R)| := by linarith
    have hpow_log_le :
        |Real.log (κ' * R)| ^ β ≤ (1 + Real.log (10 / κ')) ^ β * |Real.log (10 * R)| ^ β :=
      (Real.rpow_le_rpow habsκ'_pos.le habs_le hβ.le).trans_eq
        (Real.mul_rpow (by linarith) habs10_pos.le)
    have hpow_r : (10 * R) ^ s = (10 / κ') ^ s * (κ' * R) ^ s := by
      have heq : 10 * R = (10 / κ') * (κ' * R) := by field_simp [hκ'_pos.ne']
      rw [heq, Real.mul_rpow (by positivity) hκ'R_pos.le]
    have hden1 : 0 < |Real.log (10 * R)| ^ β := Real.rpow_pos_of_pos habs10_pos β
    have hden2 : 0 < |Real.log (κ' * R)| ^ β := Real.rpow_pos_of_pos habsκ'_pos β
    change (10 * R) ^ s / |Real.log (10 * R)| ^ β ≤
      ((10 / κ') ^ s * (1 + Real.log (10 / κ')) ^ β) *
        ((κ' * R) ^ s / |Real.log (κ' * R)| ^ β)
    rw [div_le_iff₀ hden1]
    calc (10 * R) ^ s
        = (10 / κ') ^ s * ((κ' * R) ^ s / |Real.log (κ' * R)| ^ β) * |Real.log (κ' * R)| ^ β := by
            rw [hpow_r, mul_assoc, div_mul_cancel₀ _ hden2.ne']
      _ ≤ (10 / κ') ^ s * ((κ' * R) ^ s / |Real.log (κ' * R)| ^ β) *
            ((1 + Real.log (10 / κ')) ^ β * |Real.log (10 * R)| ^ β) :=
            mul_le_mul_of_nonneg_left hpow_log_le
              (mul_nonneg (Real.rpow_nonneg (by positivity) s)
                (div_nonneg (Real.rpow_nonneg hκ'R_pos.le s) hden2.le))
      _ = ((10 / κ') ^ s * (1 + Real.log (10 / κ')) ^ β) *
            ((κ' * R) ^ s / |Real.log (κ' * R)| ^ β) * |Real.log (10 * R)| ^ β := by ring
  have hball_bounds : ∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < I →
      ENNReal.ofReal (κ' * R) ≤ ediam (closedBall x R) ∧
        ediam (closedBall x R) ≤ ENNReal.ofReal (2 * R) ∧
        ENNReal.ofReal (10 * R) < 1 := by
    intro x R hR hRI
    have hR_R₀ : ENNReal.ofReal R < R₀ := hRI.trans_le (min_le_left _ _)
    have hR_rmax : R < r_max :=
      (ENNReal.ofReal_lt_ofReal_iff hr_max_pos).mp (hRI.trans_le (min_le_right _ _))
    have h10R_lt_one : 10 * R < 1 := by
      have : 10 * R < 10 * r_max := mul_lt_mul_of_pos_left hR_rmax (by norm_num)
      have heq : 10 * r_max = Real.exp (-1) := by simp [r_max]; ring
      exact (by linarith : 10 * R < Real.exp (-1)).trans (Real.exp_lt_one_iff.mpr (by norm_num))
    refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hκ'_le_κ hR.le)).trans
      (hdiam_lb x hR hR_R₀), Metric.ediam_closedBall_le x R, ?_⟩
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr h10R_lt_one
  refine ⟨I, lam, isCaratheodoryAdmissible_iff.mpr ⟨hI_pos, hlam_real_pos, hI_pos, ?_, ?_⟩, ?_⟩
  · intro x R hR hRI
    obtain ⟨hlow, hupp, h10⟩ := hball_bounds x hR hRI
    have hed_lt_one : ediam (closedBall x R) < 1 :=
      hupp.trans_lt ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h10)
    have hed_pos : 0 < ediam (closedBall x R) :=
      (ENNReal.ofReal_pos.mpr (mul_pos hκ'_pos hR)).trans_le hlow
    exact ⟨logGauge_pos s β hed_pos hed_lt_one.ne (hed_lt_one.trans ENNReal.one_lt_top),
      logGauge_lt_top s β hed_lt_one.ne (hed_lt_one.trans ENNReal.one_lt_top)⟩
  · intro x R hR hRI
    obtain ⟨hlow, hupp, h10⟩ := hball_bounds x hR hRI
    have hupp5 : ediam (closedBall x (5 * R)) ≤ ENNReal.ofReal (10 * R) :=
      (Metric.ediam_closedBall_le x (5 * R)).trans_eq (by congr 1; ring)
    have hle_rx : logGauge s β (ENNReal.ofReal (κ' * R)) ≤
        logGauge s β (ediam (closedBall x R)) :=
      logGauge_mono hs hβ hlow
        (hupp.trans ((ENNReal.ofReal_le_ofReal (by linarith)).trans h10.le))
    calc logGauge s β (ediam (closedBall x (5 * R)))
        ≤ logGauge s β (ENNReal.ofReal (10 * R)) := logGauge_mono hs hβ hupp5 h10.le
      _ ≤ (lam : ℝ≥0∞) * logGauge s β (ENNReal.ofReal (κ' * R)) := hmain_bound hR hRI
      _ ≤ (lam : ℝ≥0∞) * logGauge s β (ediam (closedBall x R)) := by gcongr
  · intro x y R hR hRI
    obtain ⟨_, hupp_x, h10⟩ := hball_bounds x hR hRI
    obtain ⟨hlow_y, hupp_y, _⟩ := hball_bounds y hR hRI
    have h2_le_10 : ENNReal.ofReal (2 * R) ≤ ENNReal.ofReal (10 * R) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hle_ry : logGauge s β (ENNReal.ofReal (κ' * R)) ≤
        logGauge s β (ediam (closedBall y R)) :=
      logGauge_mono hs hβ hlow_y (hupp_y.trans (h2_le_10.trans h10.le))
    calc logGauge s β (ediam (closedBall x R))
        ≤ logGauge s β (ENNReal.ofReal (10 * R)) :=
          logGauge_mono hs hβ (hupp_x.trans h2_le_10) h10.le
      _ ≤ (lam : ℝ≥0∞) * logGauge s β (ENNReal.ofReal (κ' * R)) := hmain_bound hR hRI
      _ ≤ (lam : ℝ≥0∞) * logGauge s β (ediam (closedBall y R)) := by gcongr

/-- On any Ahlfors `s₀`-regular space (`s₀ > 0`) of positive total diameter, the logarithmic gauge
set function `A ↦ logGauge s β (ediam A)` (`0 ≤ s`, `0 < β`) is Carathéodory admissible and
satisfies center-shift comparability on small closed balls. -/
theorem isCaratheodoryAdmissible_logGauge_of_isAhlforsRegular {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {s₀ s β : ℝ} (hs₀ : 0 < s₀) (hs : 0 ≤ s) (hβ : 0 < β) (μ : Measure X)
    [IsAhlforsRegular s₀ μ] (hdiam : 0 < ediam (univ : Set X)) :
    ∃ (I : ℝ≥0∞) (lam : ℝ≥0),
      IsCaratheodoryAdmissible (fun A : Set X ↦ logGauge s β (ediam A)) I lam I ∧
      (∀ (x y : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < I →
        logGauge s β (ediam (closedBall x R)) ≤
          (lam : ℝ≥0∞) * logGauge s β (ediam (closedBall y R))) := by
  obtain ⟨κ, hκ, _, hlb⟩ := exists_ediam_closedBall_ge_of_isAhlforsRegular hs₀ μ
  exact isCaratheodoryAdmissible_logGauge_of_diam_closedBall_ge hs hβ hκ hdiam hlb

/-- In a proper pseudometric space, `x ↦ ediam (closedBall x R)` is upper semicontinuous for
every real radius `R`. -/
theorem upperSemicontinuous_ediam_closedBall {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (R : ℝ) :
    UpperSemicontinuous (fun x : X ↦ ediam (closedBall x R)) := by
  rcases lt_or_ge R 0 with hR_neg | hR_nonneg
  · have hconst : (fun x : X ↦ ediam (closedBall x R)) = fun _ ↦ 0 := by
      ext x; rw [closedBall_eq_empty.mpr hR_neg, ediam_empty]
    rw [hconst]; exact upperSemicontinuous_const
  · rw [upperSemicontinuous_iff]
    intro x₀ a ha
    obtain ⟨c, hc_gt, hc_lt⟩ := exists_between ha
    have hc_top : c ≠ ⊤ := hc_lt.ne_top
    have h_ev : ∃ n : ℕ, ediam (closedBall x₀ (R + 1 / ((n : ℝ) + 1))) ≤ c := by
      by_contra! hbad
      have hex : ∀ n : ℕ, ∃ p : X × X,
          p.1 ∈ closedBall x₀ (R + 1 / ((n : ℝ) + 1)) ∧
          p.2 ∈ closedBall x₀ (R + 1 / ((n : ℝ) + 1)) ∧ c < edist p.1 p.2 := fun n ↦ by
        by_contra! hall
        exact (hbad n).not_ge (Metric.ediam_le fun y hy z hz ↦ hall (y, z) hy hz)
      choose p hp₁ hp₂ hp_dist using hex
      have hK : IsCompact (closedBall x₀ (R + 1) ×ˢ closedBall x₀ (R + 1)) :=
        (isCompact_closedBall x₀ (R + 1)).prod (isCompact_closedBall x₀ (R + 1))
      have hp_mem : ∀ n : ℕ, p n ∈ closedBall x₀ (R + 1) ×ˢ closedBall x₀ (R + 1) := fun n ↦ by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hle : R + 1 / ((n : ℝ) + 1) ≤ R + 1 := by
          linarith [div_le_one_of_le₀ hn1 (by linarith)]
        exact ⟨closedBall_subset_closedBall hle (hp₁ n),
          closedBall_subset_closedBall hle (hp₂ n)⟩
      obtain ⟨q, _, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact hp_mem
      have h1_lim : Tendsto (fun k : ℕ ↦ R + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 R) := by
        nth_rw 2 [← add_zero R]
        exact tendsto_const_nhds.add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
      have hq₁ : q.1 ∈ closedBall x₀ R := mem_closedBall.mpr <|
        le_of_tendsto_of_tendsto
          (((continuous_fst.tendsto q).comp hφ_lim).dist tendsto_const_nhds) h1_lim
          (Filter.Eventually.of_forall fun k ↦ mem_closedBall.mp (hp₁ (φ k)))
      have hq₂ : q.2 ∈ closedBall x₀ R := mem_closedBall.mpr <|
        le_of_tendsto_of_tendsto
          (((continuous_snd.tendsto q).comp hφ_lim).dist tendsto_const_nhds) h1_lim
          (Filter.Eventually.of_forall fun k ↦ mem_closedBall.mp (hp₂ (φ k)))
      have hdist_ge : c.toReal ≤ dist q.1 q.2 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds
          ((continuous_dist.tendsto q).comp hφ_lim) (Filter.Eventually.of_forall fun k ↦ by
            have hk := hp_dist (φ k)
            rw [edist_dist] at hk
            exact le_of_lt (((ENNReal.toReal_lt_toReal hc_top ENNReal.ofReal_ne_top).mpr hk
              ).trans_eq (ENNReal.toReal_ofReal dist_nonneg)))
      have hed_ge : c ≤ edist q.1 q.2 := by
        rw [← ENNReal.ofReal_toReal hc_top, edist_dist]
        exact ENNReal.ofReal_le_ofReal hdist_ge
      exact hc_gt.not_ge (hed_ge.trans (edist_le_ediam_of_mem hq₁ hq₂))
    obtain ⟨n, hn⟩ := h_ev
    refine Filter.mem_of_superset (ball_mem_nhds x₀ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
      fun x hx ↦ ?_
    have hsub : closedBall x R ⊆ closedBall x₀ (R + 1 / ((n : ℝ) + 1)) := fun y hy ↦ by
      rw [mem_closedBall] at hy ⊢; rw [mem_ball] at hx
      linarith [dist_triangle y x x₀]
    exact ((ediam_mono hsub).trans hn).trans_lt hc_lt

/-- In a proper opens-measurable pseudometric space, `x ↦ ediam (closedBall x R)` is Borel
measurable. -/
theorem measurable_ediam_closedBall {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (R : ℝ) :
    Measurable (fun x : X ↦ ediam (closedBall x R)) :=
  (upperSemicontinuous_ediam_closedBall R).measurable

/-- In a proper opens-measurable pseudometric space, `x ↦ logGauge s β (ediam (closedBall x R))`
is Borel measurable for every radius `R`. -/
theorem measurable_logGauge_ediam_closedBall_of_properSpace {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (s β R : ℝ) :
    Measurable (fun x : X ↦ logGauge s β (ediam (closedBall x R))) :=
  (measurable_logGauge s β).comp (measurable_ediam_closedBall R)

/-- In any nontrivial real normed space, every closed ball of nonnegative radius `R` has exact
extended diameter `ENNReal.ofReal (2 * R)`. -/
theorem ediam_closedBall_eq_of_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (x : E) {R : ℝ} (hR : 0 ≤ R) :
    ediam (closedBall x R) = ENNReal.ofReal (2 * R) := by
  apply le_antisymm (Metric.ediam_closedBall_le x R)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := (R / ‖v‖) • v
  have hu_norm : ‖u‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
  have hy : x + u ∈ closedBall x R := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu_norm]
  have hz : x - u ∈ closedBall x R := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hu_norm]
  have hyz : edist (x + u) (x - u) = ENNReal.ofReal (2 * R) := by
    rw [edist_dist, dist_eq_norm]
    have h2 : (x + u) - (x - u) = (2 : ℝ) • u := by module
    rw [h2, norm_smul, Real.norm_of_nonneg zero_le_two, hu_norm]
  exact hyz ▸ edist_le_ediam_of_mem hy hz

/-- In any nontrivial real normed space, `x ↦ logGauge s β (ediam (closedBall x R))` is constant
and hence Borel measurable for every radius `R`. -/
theorem measurable_logGauge_ediam_closedBall_of_normedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E] (s β R : ℝ) :
    Measurable (fun x : E ↦ logGauge s β (ediam (closedBall x R))) := by
  rcases lt_or_ge R 0 with hR | hR
  · have hconst : (fun x : E ↦ logGauge s β (ediam (closedBall x R))) = fun _ ↦ 0 := by
      ext x; rw [closedBall_eq_empty.mpr hR, ediam_empty, logGauge_zero]
    rw [hconst]; exact measurable_const
  · have hconst : (fun x : E ↦ logGauge s β (ediam (closedBall x R))) =
        fun _ ↦ logGauge s β (ENNReal.ofReal (2 * R)) := by
      ext x; rw [ediam_closedBall_eq_of_normedSpace x hR]
    rw [hconst]; exact measurable_const

end LogMeasureProperties

/-! ### 4. Control of Logarithmic Hausdorff Measure by Hausdorff Measure -/

section ComparisonWithHausdorff

/-- For `0 ≤ β` and `r ≤ e⁻¹`, `logGauge s β r ≤ r ^ s`. -/
theorem logGauge_le_rpow (s : ℝ) {β : ℝ} (hβ : 0 ≤ β) {r : ℝ≥0∞}
    (hr : r ≤ ENNReal.ofReal (Real.exp (-1))) :
    logGauge s β r ≤ r ^ s := by
  rcases eq_zero_or_pos r with rfl | hr_pos
  · simp
  · have hr_lt_one : r < 1 := hr.trans_lt (ENNReal.ofReal_one ▸
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
    have hr_top : r ≠ ⊤ := (hr_lt_one.trans ENNReal.one_lt_top).ne
    rw [logGauge_of_ne s β hr_pos.ne' hr_lt_one.ne hr_top]
    have hx_pos : 0 < r.toReal := ENNReal.toReal_pos hr_pos.ne' hr_top
    have hx_le : r.toReal ≤ Real.exp (-1) := by
      simpa [ENNReal.toReal_ofReal (Real.exp_pos (-1)).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
    have hlog_le : Real.log r.toReal ≤ -1 :=
      (Real.log_le_log hx_pos hx_le).trans_eq (Real.log_exp (-1))
    have habs_ge_one : 1 ≤ |Real.log r.toReal| := by rw [abs_of_neg (by linarith)]; linarith
    have hdiv_le : r.toReal ^ s / |Real.log r.toReal| ^ β ≤ r.toReal ^ s :=
      div_le_self (Real.rpow_nonneg hx_pos.le s) (Real.one_le_rpow habs_ge_one hβ)
    calc ENNReal.ofReal (r.toReal ^ s / |Real.log r.toReal| ^ β)
        ≤ ENNReal.ofReal (r.toReal ^ s) := ENNReal.ofReal_le_ofReal hdiv_le
      _ = (ENNReal.ofReal r.toReal) ^ s := (ENNReal.ofReal_rpow_of_pos hx_pos).symm
      _ = r ^ s := by rw [ENNReal.ofReal_toReal hr_top]

/-- At scales `δ ≤ e⁻¹`, the `δ`-approximating logarithmic Hausdorff outer measure is bounded
above by the `δ`-approximating Hausdorff outer measure. -/
theorem logHausdorffApprox_le_hausdorffApprox {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    (s : ℝ) {β : ℝ} (hβ : 0 ≤ β) {δ : ℝ≥0∞} (hδ : δ ≤ ENNReal.ofReal (Real.exp (-1)))
    (A : Set X) :
    logHausdorffApprox s β δ A ≤
      caratheodoryApprox (fun S : Set X ↦ (ediam S) ^ s) δ A := by
  rw [logHausdorffApprox_def, caratheodoryApprox_apply, caratheodoryApprox_apply]
  refine iInf₂_mono fun t _ ↦ tsum_le_tsum fun n ↦ iSup_mono fun _ ↦ iInf_mono fun h ↦ ?_
  exact logGauge_le_rpow s hβ (h.2.trans hδ)

/-- For `0 ≤ β`, the logarithmic Hausdorff measure `Λ^{s,β}(A)` is bounded above by the Hausdorff
measure `μH[s](A)`. -/
theorem logHausdorffMeasure_le_hausdorffMeasure {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (s : ℝ) {β : ℝ} (hβ : 0 ≤ β) (A : Set X) :
    logHausdorffMeasure s β A ≤ (μH[s] : Measure X) A := by
  rw [logHausdorffMeasure_eq_mkMetric]
  refine Measure.mkMetric_mono ?_ A
  exact Filter.mem_of_superset
    (Iic_mem_nhds (ENNReal.ofReal_pos.mpr (Real.exp_pos (-1))))
    fun r hr ↦ logGauge_le_rpow s hβ hr

end ComparisonWithHausdorff

/-! ### 5. Hausdorff Dimension and Logarithmic Hausdorff Dimension -/

section DimensionEquivalence

/-- The paper's Hausdorff dimension formula `inf {s ≥ 0 | μH[s] E = 0}` in `ℝ≥0∞`. -/
noncomputable def paperDimH {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ) (_ : 0 ≤ s ∧ (μH[s] : Measure X) E = 0), ENNReal.ofReal s

/-- Definitional unfolding of `paperDimH`. -/
theorem paperDimH_def {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Set X) :
    paperDimH E = ⨅ (s : ℝ) (_ : 0 ≤ s ∧ (μH[s] : Measure X) E = 0), ENNReal.ofReal s := by
  rfl

/-- The logarithmic Hausdorff dimension `inf {s ≥ 0 | Λ^{s,β}(E) = 0}` in `ℝ≥0∞`. -/
noncomputable def logDimH {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (β : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ) (_ : 0 ≤ s ∧ logHausdorffMeasure s β E = 0), ENNReal.ofReal s

/-- Definitional unfolding of `logDimH`. -/
theorem logDimH_def {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (β : ℝ) (E : Set X) :
    logDimH β E = ⨅ (s : ℝ) (_ : 0 ≤ s ∧ logHausdorffMeasure s β E = 0), ENNReal.ofReal s := by
  rfl

/-- Infimum characterization of Mathlib's `dimH E` over nonnegative real exponents `0 ≤ s`. -/
theorem dimH_eq_iInf_hausdorffMeasure_eq_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (E : Set X) :
    dimH E = ⨅ (s : ℝ) (_ : 0 ≤ s ∧ (μH[s] : Measure X) E = 0), ENNReal.ofReal s := by
  rw [dimH_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun s ↦ le_iInf fun ⟨hs, hE⟩ ↦ ?_
    let d : ℝ≥0 := ⟨s, hs⟩
    have hdE : (μH[d] : Measure X) E = 0 := hE
    rw [ENNReal.ofReal_eq_coe_nnreal hs]; exact iInf₂_le d hdE
  · refine le_iInf fun d ↦ le_iInf fun hdE ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact iInf₂_le (d : ℝ) ⟨d.coe_nonneg, hdE⟩

/-- Exact agreement between `paperDimH E` and Mathlib's `dimH E`. -/
theorem paperDimH_eq_dimH {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Set X) :
    paperDimH E = dimH E :=
  (dimH_eq_iInf_hausdorffMeasure_eq_zero E).symm

/-- Supremum characterization of Mathlib's `dimH E` over nonnegative real exponents `0 ≤ s` with
`μH[s] E = ⊤`, valid for every set `E` (including sets of Hausdorff dimension zero). -/
theorem dimH_eq_iSup_hausdorffMeasure_eq_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (E : Set X) :
    dimH E = ⨆ (s : ℝ) (_ : 0 ≤ s ∧ (μH[s] : Measure X) E = ⊤), ENNReal.ofReal s := by
  rw [dimH_def]
  apply le_antisymm
  · refine iSup₂_le fun d hdE ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact le_iSup₂ (f := fun (s : ℝ) (_ : 0 ≤ s ∧ (μH[s] : Measure X) E = ⊤) ↦
      ENNReal.ofReal s) (d : ℝ) ⟨d.coe_nonneg, hdE⟩
  · refine iSup₂_le fun s ⟨hs, hE⟩ ↦ ?_
    let d : ℝ≥0 := ⟨s, hs⟩
    have hdE : (μH[d] : Measure X) E = ⊤ := hE
    rw [ENNReal.ofReal_eq_coe_nnreal hs]
    exact le_iSup₂ (f := fun (d : ℝ≥0) (_ : (μH[d] : Measure X) E = ⊤) ↦ (d : ℝ≥0∞)) d hdE

private lemma eventually_rpow_add_le_logGauge {s : ℝ} (hs : 0 ≤ s) (β : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    (fun r : ℝ≥0∞ ↦ r ^ (s + ε)) ≤ᶠ[𝓝 0] logGauge s β := by
  have hbound :=
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero β (neg_lt_zero.mpr hε)).bound zero_lt_one
  rw [eventually_nhdsWithin_iff] at hbound
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hbound
  let δ₀ : ℝ := min (r₀ / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr₀_pos) (by norm_num)
  refine Filter.mem_of_superset (Iic_mem_nhds (ENNReal.ofReal_pos.mpr hδ₀_pos)) fun r hr ↦ ?_
  change r ^ (s + ε) ≤ logGauge s β r
  rcases eq_zero_or_pos r with rfl | hr_pos
  · rw [ENNReal.zero_rpow_of_pos (add_pos_of_nonneg_of_pos hs hε), logGauge_zero]
  · have hr_lt_one : r < 1 := hr.trans_lt (ENNReal.ofReal_one ▸
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ((min_le_right _ _).trans_lt (by norm_num)))
    have hr_top : r ≠ ⊤ := (hr_lt_one.trans ENNReal.one_lt_top).ne
    have hx_pos : 0 < r.toReal := ENNReal.toReal_pos hr_pos.ne' hr_top
    have hx_le : r.toReal ≤ δ₀ := by
      simpa [ENNReal.toReal_ofReal hδ₀_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
    have hx_lt_r₀ : dist r.toReal 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (hx_le.trans (min_le_left _ _)).trans_lt (half_lt_self hr₀_pos)
    have hx_lt_one : r.toReal < 1 := (hx_le.trans (min_le_right _ _)).trans_lt (by norm_num)
    have habs_pos : 0 < |Real.log r.toReal| ^ β :=
      Real.rpow_pos_of_pos (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hx_pos hx_lt_one.ne)) β
    have hle_norm := hr₀ hx_lt_r₀ hx_pos
    rw [one_mul, Real.norm_of_nonneg habs_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le (-ε))] at hle_norm
    have hmul_le : r.toReal ^ ε * |Real.log r.toReal| ^ β ≤ 1 := by
      calc r.toReal ^ ε * |Real.log r.toReal| ^ β
          ≤ r.toReal ^ ε * r.toReal ^ (-ε) :=
            mul_le_mul_of_nonneg_left hle_norm (Real.rpow_nonneg hx_pos.le ε)
        _ = r.toReal ^ (ε + (-ε)) := (Real.rpow_add hx_pos ε (-ε)).symm
        _ = 1 := by simp
    have hreal_le : r.toReal ^ (s + ε) ≤ r.toReal ^ s / |Real.log r.toReal| ^ β := by
      rw [le_div_iff₀ habs_pos, Real.rpow_add hx_pos s ε, mul_assoc]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx_pos.le s) hmul_le
    rw [logGauge_of_ne s β hr_pos.ne' hr_lt_one.ne hr_top]
    calc r ^ (s + ε) = (ENNReal.ofReal r.toReal) ^ (s + ε) := by
          rw [ENNReal.ofReal_toReal hr_top]
      _ = ENNReal.ofReal (r.toReal ^ (s + ε)) := ENNReal.ofReal_rpow_of_pos hx_pos
      _ ≤ ENNReal.ofReal (r.toReal ^ s / |Real.log r.toReal| ^ β) :=
          ENNReal.ofReal_le_ofReal hreal_le

private lemma eventually_logGauge_le_rpow_sub (s β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    logGauge s β ≤ᶠ[𝓝 0] (fun r : ℝ≥0∞ ↦ r ^ (s - ε)) := by
  have hbound :=
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (-β) (neg_lt_zero.mpr hε)).bound zero_lt_one
  rw [eventually_nhdsWithin_iff] at hbound
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hbound
  let δ₀ : ℝ := min (r₀ / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr₀_pos) (by norm_num)
  refine Filter.mem_of_superset (Iic_mem_nhds (ENNReal.ofReal_pos.mpr hδ₀_pos)) fun r hr ↦ ?_
  change logGauge s β r ≤ r ^ (s - ε)
  rcases eq_zero_or_pos r with rfl | hr_pos
  · simp
  · have hr_lt_one : r < 1 := hr.trans_lt (ENNReal.ofReal_one ▸
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ((min_le_right _ _).trans_lt (by norm_num)))
    have hr_top : r ≠ ⊤ := (hr_lt_one.trans ENNReal.one_lt_top).ne
    have hx_pos : 0 < r.toReal := ENNReal.toReal_pos hr_pos.ne' hr_top
    have hx_le : r.toReal ≤ δ₀ := by
      simpa [ENNReal.toReal_ofReal hδ₀_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
    have hx_lt_r₀ : dist r.toReal 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (hx_le.trans (min_le_left _ _)).trans_lt (half_lt_self hr₀_pos)
    have hx_lt_one : r.toReal < 1 := (hx_le.trans (min_le_right _ _)).trans_lt (by norm_num)
    have hlog_pos : 0 < |Real.log r.toReal| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hx_pos hx_lt_one.ne)
    have hle_norm := hr₀ hx_lt_r₀ hx_pos
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le (-β)),
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le (-ε))] at hle_norm
    have hreal_le : r.toReal ^ s / |Real.log r.toReal| ^ β ≤ r.toReal ^ (s - ε) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hlog_pos.le, sub_eq_add_neg,
        Real.rpow_add hx_pos s (-ε)]
      exact mul_le_mul_of_nonneg_left hle_norm (Real.rpow_nonneg hx_pos.le s)
    rw [logGauge_of_ne s β hr_pos.ne' hr_lt_one.ne hr_top]
    calc ENNReal.ofReal (r.toReal ^ s / |Real.log r.toReal| ^ β)
        ≤ ENNReal.ofReal (r.toReal ^ (s - ε)) := ENNReal.ofReal_le_ofReal hreal_le
      _ = (ENNReal.ofReal r.toReal) ^ (s - ε) := (ENNReal.ofReal_rpow_of_pos hx_pos).symm
      _ = r ^ (s - ε) := by rw [ENNReal.ofReal_toReal hr_top]

/-- Lower measure comparison: for `0 ≤ s` and `0 < ε`,
`μH[s + ε] E ≤ logHausdorffMeasure s β E`. -/
theorem hausdorffMeasure_add_le_logHausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 ≤ s) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (E : Set X) :
    (μH[s + ε] : Measure X) E ≤ logHausdorffMeasure s β E := by
  rw [logHausdorffMeasure_eq_mkMetric]
  exact Measure.mkMetric_mono (eventually_rpow_add_le_logGauge hs β hε) E

/-- Upper measure comparison: for `0 < ε`, `logHausdorffMeasure s β E ≤ μH[s - ε] E`. -/
theorem logHausdorffMeasure_le_hausdorffMeasure_sub {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (s β : ℝ) {ε : ℝ} (hε : 0 < ε) (E : Set X) :
    logHausdorffMeasure s β E ≤ (μH[s - ε] : Measure X) E := by
  rw [logHausdorffMeasure_eq_mkMetric]
  exact Measure.mkMetric_mono (eventually_logGauge_le_rpow_sub s β hε) E

/-- Vanishing of the logarithmic Hausdorff measure `Λ^{s,β}(E) = 0` (`0 ≤ s`) implies the
Hausdorff dimension upper bound `dimH E ≤ ENNReal.ofReal s`. -/
theorem dimH_le_of_logHausdorffMeasure_eq_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} (hs : 0 ≤ s) {β : ℝ} {E : Set X}
    (hE : logHausdorffMeasure s β E = 0) :
    dimH E ≤ ENNReal.ofReal s := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_real : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hzero : (μH[s + (ε : ℝ)] : Measure X) E = 0 :=
    nonpos_iff_eq_zero.mp
      ((hausdorffMeasure_add_le_logHausdorffMeasure hs β hε_real E).trans_eq hE)
  let d : ℝ≥0 := ⟨s + (ε : ℝ), add_nonneg hs ε.coe_nonneg⟩
  have hd_coe : (d : ℝ) = s + (ε : ℝ) := rfl
  have hd_ne_top : (μH[d] : Measure X) E ≠ ⊤ := by
    rw [hd_coe, hzero]; exact ENNReal.zero_ne_top
  calc dimH E ≤ (d : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top hd_ne_top
    _ = ENNReal.ofReal (s + (ε : ℝ)) := by
        rw [← hd_coe, ENNReal.ofReal_coe_nnreal]
    _ = ENNReal.ofReal s + ε := by
        rw [ENNReal.ofReal_add hs ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Equality of logarithmic Hausdorff dimension and Hausdorff dimension:
`logDimH β E = dimH E` (independent of `β`). -/
theorem logDimH_eq_dimH {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (β : ℝ) (E : Set X) :
    logDimH β E = dimH E := by
  apply le_antisymm
  · by_cases htop : dimH E = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      have hδ_real : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
      set d : ℝ := (dimH E).toReal
      have hd_nonneg : 0 ≤ d := ENNReal.toReal_nonneg
      have hs_nonneg : 0 ≤ d + (δ : ℝ) := add_nonneg hd_nonneg δ.coe_nonneg
      have hε_pos : 0 < (δ : ℝ) / 2 := half_pos hδ_real
      have hs_sub_pos : 0 < (d + (δ : ℝ)) - (δ : ℝ) / 2 := by linarith
      let d' : ℝ≥0 := ⟨(d + (δ : ℝ)) - (δ : ℝ) / 2, hs_sub_pos.le⟩
      have hd'_coe : (d' : ℝ) = (d + (δ : ℝ)) - (δ : ℝ) / 2 := rfl
      have hdim_lt : dimH E < (d' : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_coe_nnreal, hd'_coe]
        exact (ENNReal.ofReal_lt_ofReal_iff hs_sub_pos).mpr (by linarith)
      have hH_zero : (μH[(d + (δ : ℝ)) - (δ : ℝ) / 2] : Measure X) E = 0 := by
        rw [← hd'_coe]
        exact hausdorffMeasure_of_dimH_lt hdim_lt
      have hL_zero : logHausdorffMeasure (d + (δ : ℝ)) β E = 0 :=
        nonpos_iff_eq_zero.mp ((logHausdorffMeasure_le_hausdorffMeasure_sub
          (d + (δ : ℝ)) β hε_pos E).trans_eq hH_zero)
      calc logDimH β E ≤ ENNReal.ofReal (d + (δ : ℝ)) :=
            iInf₂_le (d + (δ : ℝ)) ⟨hs_nonneg, hL_zero⟩
        _ = ENNReal.ofReal d + δ := by
            rw [ENNReal.ofReal_add hd_nonneg δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        _ = dimH E + δ := by rw [ENNReal.ofReal_toReal htop]
  · rw [logDimH_def]
    exact le_iInf fun s ↦ le_iInf fun ⟨hs, hE⟩ ↦ dimH_le_of_logHausdorffMeasure_eq_zero hs hE

/-- Equality between the paper's Hausdorff dimension and logarithmic Hausdorff dimension:
`paperDimH E = logDimH β E`. -/
theorem paperDimH_eq_logDimH {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (β : ℝ) (E : Set X) :
    paperDimH E = logDimH β E := by
  rw [paperDimH_eq_dimH, logDimH_eq_dimH]

/-- Supremum characterization of the logarithmic Hausdorff dimension over nonnegative exponents
`0 ≤ s` with `logHausdorffMeasure s β E = ⊤`. -/
theorem logDimH_eq_iSup_logHausdorffMeasure_eq_top {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (β : ℝ) (E : Set X) :
    logDimH β E = ⨆ (s : ℝ) (_ : 0 ≤ s ∧ logHausdorffMeasure s β E = ⊤), ENNReal.ofReal s := by
  rw [logDimH_eq_dimH]
  apply le_antisymm
  · refine dimH_le fun d hdE ↦ ?_
    rcases eq_or_lt_of_le d.coe_nonneg with hd₀ | hd_pos
    · have hd_zero : d = 0 := NNReal.eq hd₀.symm
      rw [hd_zero]; exact zero_le
    · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      have hδ_real : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
      set s : ℝ := max 0 ((d : ℝ) - (δ : ℝ))
      have hs_nonneg : 0 ≤ s := le_max_left _ _
      have hs_lt_d : s < (d : ℝ) := max_lt hd_pos (sub_lt_self _ hδ_real)
      have hε_pos : 0 < (d : ℝ) - s := sub_pos.mpr hs_lt_d
      have hL_top : logHausdorffMeasure s β E = ⊤ := top_unique <| by
        have hle := hausdorffMeasure_add_le_logHausdorffMeasure hs_nonneg β hε_pos E
        rwa [add_sub_cancel s (d : ℝ), hdE] at hle
      have hle_sup : ENNReal.ofReal s ≤
          ⨆ (t : ℝ) (_ : 0 ≤ t ∧ logHausdorffMeasure t β E = ⊤), ENNReal.ofReal t :=
        le_iSup₂ (f := fun (t : ℝ) (_ : 0 ≤ t ∧ logHausdorffMeasure t β E = ⊤) ↦
          ENNReal.ofReal t) s ⟨hs_nonneg, hL_top⟩
      have hd_le : (d : ℝ) ≤ s + (δ : ℝ) := by
        have : (d : ℝ) - (δ : ℝ) ≤ s := le_max_right _ _
        linarith
      calc (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        _ ≤ ENNReal.ofReal (s + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hd_le
        _ = ENNReal.ofReal s + δ := by
            rw [ENNReal.ofReal_add hs_nonneg δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        _ ≤ (⨆ (t : ℝ) (_ : 0 ≤ t ∧ logHausdorffMeasure t β E = ⊤), ENNReal.ofReal t) + δ := by
            gcongr
  · refine iSup₂_le fun s ⟨hs, hL_top⟩ ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_real : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp
    · set δ : ℝ := min (s / 2) (ε : ℝ)
      have hδ_pos : 0 < δ := lt_min (half_pos hs_pos) hε_real
      have hs_sub_nonneg : 0 ≤ s - δ := by
        have : δ ≤ s / 2 := min_le_left _ _
        linarith
      have hH_top : (μH[s - δ] : Measure X) E = ⊤ :=
        top_unique (hL_top ▸ logHausdorffMeasure_le_hausdorffMeasure_sub s β hδ_pos E)
      let d : ℝ≥0 := ⟨s - δ, hs_sub_nonneg⟩
      have hd_coe : (d : ℝ) = s - δ := rfl
      have hd_le_dim : (d : ℝ≥0∞) ≤ dimH E :=
        le_dimH_of_hausdorffMeasure_eq_top (by rwa [hd_coe])
      have hs_le : s ≤ (s - δ) + (ε : ℝ) := by
        have : δ ≤ (ε : ℝ) := min_le_right _ _
        linarith
      calc ENNReal.ofReal s ≤ ENNReal.ofReal ((s - δ) + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal hs_le
        _ = ENNReal.ofReal (s - δ) + ε := by
            rw [ENNReal.ofReal_add hs_sub_nonneg ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        _ = (d : ℝ≥0∞) + ε := by rw [← hd_coe, ENNReal.ofReal_coe_nnreal]
        _ ≤ dimH E + ε := by gcongr

end DimensionEquivalence

end Papers.arxiv_2603_12954
