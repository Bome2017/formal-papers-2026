module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Reno S. Cantuba, "Sufficient
   Conditions for Strong Natural Boundaries involving Lacunary Sequences", arXiv:2608.17197,
   https://arxiv.org/abs/2608.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2608_17197.CircleMeasure

/-!
# Core Definitions for Strong Natural Boundaries and Lacunary Power Series

Defines the core concepts from Section 2, Section 3,
Section 4, and Section 5 of `arXiv:2608.17197`:

* Unit-disc convergence `HasUnitDiscConvergence`, evaluation `seriesEval`, partial sums
  `partialSum`, and the canonical formal series bridge `lacunaryPowerSeries`.
* Unit-circle arcs `circleArc`, weak regular points `IsWeakRegularPoint`, classical regular
  points `IsRegularPoint`, strong natural boundaries `HasStrongNaturalBoundary`, and classical
  natural boundaries `HasClassicalNaturalBoundary`.
* Zero harmonic density `HasZeroHarmonicDensity`, zero density `HasZeroDensity`, and symmetric
  set density `HasZeroSetDensity`.
* Rotation of coefficients `rotatedCoeff`, point-mass Radon functionals `pointMassMeasure`,
  the localized density `iotaDensity`, and the localized Radon functional `iotaMeasure`.

## Source correspondence

* `main.tex` (`arXiv:2608.17197`):
  * Section 2: `HasUnitDiscConvergence`, `seriesEval`, `circleArc`,
    `IsWeakRegularPoint`, `IsRegularPoint`, `HasStrongNaturalBoundary`,
    `HasClassicalNaturalBoundary`.
  * Section 3: `iotaDensity`, `iotaMeasure`, `rotatedCoeff`.
  * Section 4: `partialSum`.
  * Section 5: `HasZeroHarmonicDensity`, `pointMassMeasure`, `HasZeroDensity`,
    `HasZeroSetDensity`.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

namespace Papers.arxiv_2608_17197

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate PowerSeries

noncomputable section

/-! ### Lacunary power series and unit-disc convergence -/

/-- The power series $\sum_{k=0}^\infty a_k z^{n_k}$ converges at every point of the open unit
disc `Metric.ball (0 : ℂ) 1`. -/
def HasUnitDiscConvergence (a : ℕ → ℂ) (n : ℕ → ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → Summable fun k : ℕ ↦ a k * z ^ n k

/-- Definitional unfolding of `HasUnitDiscConvergence`. -/
theorem hasUnitDiscConvergence_def (a : ℕ → ℂ) (n : ℕ → ℕ) :
    HasUnitDiscConvergence a n ↔ ∀ z : ℂ, ‖z‖ < 1 → Summable fun k : ℕ ↦ a k * z ^ n k :=
  Iff.rfl

/-- Characterization of `HasUnitDiscConvergence`. -/
@[simp]
theorem hasUnitDiscConvergence_iff {a : ℕ → ℂ} {n : ℕ → ℕ} :
    HasUnitDiscConvergence a n ↔ ∀ z : ℂ, ‖z‖ < 1 → Summable fun k : ℕ ↦ a k * z ^ n k :=
  Iff.rfl

/-- Evaluation of the series $f(z) = \sum_{k=0}^\infty a_k z^{n_k}$ on `ℂ`. -/
def seriesEval (a : ℕ → ℂ) (n : ℕ → ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, a k * z ^ n k

/-- Definitional unfolding of `seriesEval`. -/
theorem seriesEval_def (a : ℕ → ℂ) (n : ℕ → ℕ) (z : ℂ) :
    seriesEval a n z = ∑' k : ℕ, a k * z ^ n k := by
  rw [seriesEval]

/-- Pointwise evaluation formula for `seriesEval`. -/
@[simp]
theorem seriesEval_apply (a : ℕ → ℂ) (n : ℕ → ℕ) (z : ℂ) :
    seriesEval a n z = ∑' k : ℕ, a k * z ^ n k := by
  rw [seriesEval]

/-- The `K`-th partial sum $T_K(z) = \sum_{k=0}^{K-1} a_k z^{n_k}$. -/
def partialSum (a : ℕ → ℂ) (n : ℕ → ℕ) (K : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range K, a k * z ^ n k

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def (a : ℕ → ℂ) (n : ℕ → ℕ) (K : ℕ) (z : ℂ) :
    partialSum a n K z = ∑ k ∈ Finset.range K, a k * z ^ n k := by
  rw [partialSum]

/-- Pointwise evaluation formula for `partialSum`. -/
@[simp]
theorem partialSum_apply (a : ℕ → ℂ) (n : ℕ → ℕ) (K : ℕ) (z : ℂ) :
    partialSum a n K z = ∑ k ∈ Finset.range K, a k * z ^ n k := by
  rw [partialSum]

/-- The formal power series `ℂ⟦X⟧` corresponding to $\sum_{k=0}^\infty a_k X^{n_k}$. -/
def lacunaryPowerSeries (a : ℕ → ℂ) (n : ℕ → ℕ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m : ℕ ↦
    by classical exact if h : ∃ k : ℕ, n k = m then a h.choose else 0

/-- Definitional unfolding of `lacunaryPowerSeries`. -/
theorem lacunaryPowerSeries_def (a : ℕ → ℂ) (n : ℕ → ℕ) :
    lacunaryPowerSeries a n =
      PowerSeries.mk fun m : ℕ ↦
        by classical exact if h : ∃ k : ℕ, n k = m then a h.choose else 0 := by
  rw [lacunaryPowerSeries]

/-- Coefficient of `lacunaryPowerSeries a n` at degree `n k` when `n` is strictly increasing. -/
@[simp]
theorem coeff_lacunaryPowerSeries_apply {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (k : ℕ) :
    PowerSeries.coeff (n k) (lacunaryPowerSeries a n) = a k := by
  classical
  rw [lacunaryPowerSeries_def, PowerSeries.coeff_mk]
  split_ifs with h0
  · exact congrArg a (hn.injective h0.choose_spec)
  · exact False.elim (h0 ⟨k, rfl⟩)

/-- Coefficient of `lacunaryPowerSeries a n` vanishes off `Set.range n`. -/
theorem coeff_lacunaryPowerSeries_of_notMem {a : ℕ → ℂ} {n : ℕ → ℕ} {m : ℕ}
    (hm : m ∉ Set.range n) :
    PowerSeries.coeff m (lacunaryPowerSeries a n) = 0 := by
  classical
  rw [lacunaryPowerSeries_def, PowerSeries.coeff_mk]
  split_ifs with h0
  · exact False.elim (hm h0)
  · rfl

/-- `seriesEval a n z` agrees with `PowerSeries.evalSeries (lacunaryPowerSeries a n) z` whenever
`n` is strictly increasing. -/
theorem evalSeries_lacunaryPowerSeries_eq (a : ℕ → ℂ) {n : ℕ → ℕ}
    (hn : StrictMono n) (z : ℂ) :
    (lacunaryPowerSeries a n).evalSeries z = seriesEval a n z := by
  rw [PowerSeries.evalSeries_def, seriesEval_def]
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ n k.1) ?_ ?_ ?_
  · intro x y hxy
    exact Subtype.ext (hn.injective hxy)
  · intro m hm
    rw [Function.mem_support, ne_eq] at hm
    by_cases hmem : m ∈ Set.range n
    · obtain ⟨k, rfl⟩ := hmem
      refine ⟨⟨k, ?_⟩, rfl⟩
      rw [Function.mem_support, ne_eq]
      intro h0
      apply hm
      rw [coeff_lacunaryPowerSeries_apply hn k, h0]
    · exfalso
      apply hm
      rw [coeff_lacunaryPowerSeries_of_notMem hmem, zero_mul]
  · intro k
    rw [coeff_lacunaryPowerSeries_apply hn]

/-- `HasUnitDiscConvergence a n` is equivalent to `PowerSeries.OnOpenDisc 1` for
`lacunaryPowerSeries a n` whenever `n` is strictly increasing. -/
theorem hasUnitDiscConvergence_iff_onOpenDisc {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) :
    HasUnitDiscConvergence a n ↔ (lacunaryPowerSeries a n).OnOpenDisc 1 := by
  constructor
  · intro hconv
    rw [PowerSeries.onOpenDisc_iff]
    intro r hr0 hr1
    rw [PowerSeries.isRestricted_iff']
    have hsum : Summable fun m : ℕ ↦
        PowerSeries.coeff m (lacunaryPowerSeries a n) * (r : ℂ) ^ m := by
      have hsub := hconv (r : ℂ) (by simpa [Real.norm_of_nonneg hr0.le] using hr1)
      have hinj : Function.Injective n := hn.injective
      rw [← hinj.summable_iff]
      · refine hsub.congr fun k ↦ ?_
        simp [coeff_lacunaryPowerSeries_apply hn]
      · intro m hm
        rw [coeff_lacunaryPowerSeries_of_notMem hm, zero_mul]
    have hlim := hsum.tendsto_atTop_zero.norm
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_zero]
      at hlim ⊢
    exact hlim
  · intro hon z hz
    have hsum := hon.summable_coeff_mul_pow hz
    refine (hsum.comp_injective hn.injective).congr fun k ↦ ?_
    simp [coeff_lacunaryPowerSeries_apply hn]

/-- On `Metric.ball (0 : ℂ) 1`, `seriesEval a n` is analytic whenever
`HasUnitDiscConvergence a n` holds (with `StrictMono n`). -/
theorem analyticOnNhd_seriesEval {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n) :
    AnalyticOnNhd ℂ (seriesEval a n) (Metric.ball (0 : ℂ) 1) := by
  have hon : (lacunaryPowerSeries a n).OnOpenDisc 1 :=
    (hasUnitDiscConvergence_iff_onOpenDisc hn).mp hconv
  let p := FormalMultilinearSeries.ofScalars ℂ fun m ↦ PowerSeries.coeff m (lacunaryPowerSeries a n)
  have hp_rad : 1 ≤ p.radius := by
    refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨r, hpr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hr_lt : (r : ℝ) < 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one] at hr1
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hr1
    have hrestr : (lacunaryPowerSeries a n).IsRestricted (r : ℝ) :=
      hon.isRestricted (by simpa [abs_of_nonneg (NNReal.coe_nonneg r)] using hr_lt)
    have hle := PowerSeries.le_radius_of_isRestricted hrestr
    rw [PowerSeries.radius_eq_radius_ofScalars ℂ] at hle
    exact hpr.not_ge (by simpa using hle)
  have heq : p.sum = seriesEval a n := by
    ext z
    exact (PowerSeries.evalSeries_eq_ofScalarsSum _ z).symm.trans
      (evalSeries_lacunaryPowerSeries_eq a hn z)
  have hset : Metric.ball (0 : ℂ) 1 = Metric.eball (0 : ℂ) 1 := by
    ext z
    rw [Metric.mem_ball, Metric.mem_eball, dist_zero_right, edist_zero_right,
      eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff, ← coe_nnNorm z]
    exact NNReal.coe_lt_one.symm
  rw [← heq, hset]
  exact ((p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hp_rad)).mono zero_lt_one
    hp_rad).analyticOnNhd

/-- On `Metric.ball (0 : ℂ) 1`, `seriesEval a n` is continuous whenever
`HasUnitDiscConvergence a n` holds (with `StrictMono n`). -/
theorem continuousOn_seriesEval {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n) :
    ContinuousOn (seriesEval a n) (Metric.ball (0 : ℂ) 1) :=
  (analyticOnNhd_seriesEval hn hconv).continuousOn

/-! ### Arcs, weak regular points, regular points, and natural boundaries -/

/-- An open arc on the unit circle centered at `w₀ : Circle` of Euclidean radius `ε`. -/
def circleArc (w₀ : Circle) (ε : ℝ) : Set Circle :=
  {w : Circle | ‖(w : ℂ) - (w₀ : ℂ)‖ < ε}

/-- Definitional unfolding of `circleArc`. -/
theorem circleArc_def (w₀ : Circle) (ε : ℝ) :
    circleArc w₀ ε = {w : Circle | ‖(w : ℂ) - (w₀ : ℂ)‖ < ε} := by
  rw [circleArc]

/-- Membership characterization for `circleArc`. -/
@[simp]
theorem mem_circleArc_iff {w₀ w : Circle} {ε : ℝ} :
    w ∈ circleArc w₀ ε ↔ ‖(w : ℂ) - (w₀ : ℂ)‖ < ε := by
  rw [circleArc_def]
  rfl

/-- Every `circleArc w₀ ε` is open in `Circle`. -/
theorem isOpen_circleArc (w₀ : Circle) (ε : ℝ) : IsOpen (circleArc w₀ ε) := by
  rw [circleArc_def]
  exact isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const

/-- For `ε > 0`, `circleArc w₀ ε` contains its center `w₀` and is hence nonempty. -/
theorem self_mem_circleArc {w₀ : Circle} {ε : ℝ} (hε : 0 < ε) : w₀ ∈ circleArc w₀ ε := by
  simpa using hε

/-- For `ε > 0`, `circleArc w₀ ε` is nonempty. -/
theorem nonempty_circleArc {w₀ : Circle} {ε : ℝ} (hε : 0 < ε) : (circleArc w₀ ε).Nonempty :=
  ⟨w₀, self_mem_circleArc hε⟩

/-- `w₀ : Circle` is a *weak regular point* of $f(z) = \sum a_k z^{n_k}$ if there exists an arc
$I = \mathbb{T} \cap B(w_0, \varepsilon)$ on which the radial $L^1$ integral
$\int_{w \in I} |f(r w)|\,d\tau(w)$ is uniformly bounded for $r \in (0, 1)$. -/
def IsWeakRegularPoint (a : ℕ → ℂ) (n : ℕ → ℕ) (w₀ : Circle) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    BddAbove
      {M : ℝ | ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        M = ∫ w in circleArc w₀ ε, ‖seriesEval a n ((r : ℂ) * (w : ℂ))‖
          ∂(TauCeti.haarProb Circle)}

/-- Definitional unfolding of `IsWeakRegularPoint`. -/
theorem isWeakRegularPoint_def (a : ℕ → ℂ) (n : ℕ → ℕ) (w₀ : Circle) :
    IsWeakRegularPoint a n w₀ ↔
      ∃ ε : ℝ, 0 < ε ∧
        BddAbove
          {M : ℝ | ∃ r : ℝ, 0 < r ∧ r < 1 ∧
            M = ∫ w in circleArc w₀ ε, ‖seriesEval a n ((r : ℂ) * (w : ℂ))‖
              ∂(TauCeti.haarProb Circle)} :=
  Iff.rfl

/-- Characterization of `IsWeakRegularPoint`. -/
theorem isWeakRegularPoint_iff {a : ℕ → ℂ} {n : ℕ → ℕ} {w₀ : Circle} :
    IsWeakRegularPoint a n w₀ ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, ∀ r : ℝ, 0 < r → r < 1 →
        ∫ w in circleArc w₀ ε, ‖seriesEval a n ((r : ℂ) * (w : ℂ))‖
          ∂(TauCeti.haarProb Circle) ≤ M := by
  rw [isWeakRegularPoint_def]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun r hr0 hr1 ↦ hM ⟨r, hr0, hr1, rfl⟩⟩
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨r, hr0, hr1, rfl⟩
    exact hM r hr0 hr1

/-- `w₀ : Circle` is a *(classical) regular point* of `seriesEval a n` if `seriesEval a n`
admits an analytic continuation to some open disc `Metric.ball (w₀ : ℂ) δ` (`δ > 0`). -/
def IsRegularPoint (a : ℕ → ℂ) (n : ℕ → ℕ) (w₀ : Circle) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ F : ℂ → ℂ,
    AnalyticOnNhd ℂ F (Metric.ball (w₀ : ℂ) δ) ∧
      ∀ z ∈ Metric.ball (w₀ : ℂ) δ ∩ Metric.ball (0 : ℂ) 1, F z = seriesEval a n z

/-- Definitional unfolding of `IsRegularPoint`. -/
theorem isRegularPoint_def (a : ℕ → ℂ) (n : ℕ → ℕ) (w₀ : Circle) :
    IsRegularPoint a n w₀ ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ F : ℂ → ℂ,
        AnalyticOnNhd ℂ F (Metric.ball (w₀ : ℂ) δ) ∧
          ∀ z ∈ Metric.ball (w₀ : ℂ) δ ∩ Metric.ball (0 : ℂ) 1, F z = seriesEval a n z :=
  Iff.rfl

/-- Bridge to `PaperLib.RingTheory.PowerSeries.NaturalBoundary`: when `n` is strictly
increasing, `IsRegularPoint a n w₀` is equivalent to `PowerSeries.HasAnalyticContinuationAt` of
`lacunaryPowerSeries a n` at `(w₀ : ℂ)`. -/
theorem isRegularPoint_iff_hasAnalyticContinuationAt {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (w₀ : Circle) :
    IsRegularPoint a n w₀ ↔ (lacunaryPowerSeries a n).HasAnalyticContinuationAt 1 (w₀ : ℂ) := by
  rw [isRegularPoint_def, PowerSeries.hasAnalyticContinuationAt_def]
  constructor
  · rintro ⟨δ, hδ, F, hFan, hFeq⟩
    refine ⟨Metric.ball (w₀ : ℂ) δ, F, Metric.isOpen_ball, Metric.mem_ball_self hδ, hFan, ?_⟩
    intro z hz
    rw [hFeq z hz, evalSeries_lacunaryPowerSeries_eq a hn]
  · rintro ⟨U, F, hUo, hwU, hFan, hFeq⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hUo (w₀ : ℂ) hwU
    refine ⟨δ, hδ, F, hFan.mono hsub, ?_⟩
    intro z ⟨hzb, hz1⟩
    rw [hFeq z ⟨hsub hzb, hz1⟩, evalSeries_lacunaryPowerSeries_eq a hn]

/-- The unit circle `Circle` is a *strong natural boundary* of `seriesEval a n` if no point on
`Circle` is a weak regular point. -/
def HasStrongNaturalBoundary (a : ℕ → ℂ) (n : ℕ → ℕ) : Prop :=
  ∀ w : Circle, ¬ IsWeakRegularPoint a n w

/-- Definitional unfolding of `HasStrongNaturalBoundary`. -/
theorem hasStrongNaturalBoundary_def (a : ℕ → ℂ) (n : ℕ → ℕ) :
    HasStrongNaturalBoundary a n ↔ ∀ w : Circle, ¬ IsWeakRegularPoint a n w :=
  Iff.rfl

/-- The unit circle `Circle` is a *(classical) natural boundary* of `seriesEval a n` if no point
on `Circle` is a regular point. -/
def HasClassicalNaturalBoundary (a : ℕ → ℂ) (n : ℕ → ℕ) : Prop :=
  ∀ w : Circle, ¬ IsRegularPoint a n w

/-- Definitional unfolding of `HasClassicalNaturalBoundary`. -/
theorem hasClassicalNaturalBoundary_def (a : ℕ → ℂ) (n : ℕ → ℕ) :
    HasClassicalNaturalBoundary a n ↔ ∀ w : Circle, ¬ IsRegularPoint a n w :=
  Iff.rfl

/-! ### Rotated coefficients, gap conditions, and Radon measures -/

/-- The rotated coefficient sequence $k \mapsto a_k w_0^{n_k}$ corresponding to
$z \mapsto f(w_0 z)$. -/
def rotatedCoeff (a : ℕ → ℂ) (n : ℕ → ℕ) (w₀ : Circle) (k : ℕ) : ℂ :=
  a k * (w₀ : ℂ) ^ n k

/-- Definitional unfolding of `rotatedCoeff`. -/
theorem rotatedCoeff_def (a : ℕ → ℂ) (n : ℕ → ℕ) (w₀ : Circle) (k : ℕ) :
    rotatedCoeff a n w₀ k = a k * (w₀ : ℂ) ^ n k := by
  rw [rotatedCoeff]

/-- Pointwise evaluation formula for `rotatedCoeff`. -/
@[simp]
theorem rotatedCoeff_apply (a : ℕ → ℂ) (n : ℕ → ℕ) (w₀ : Circle) (k : ℕ) :
    rotatedCoeff a n w₀ k = a k * (w₀ : ℂ) ^ n k := by
  rw [rotatedCoeff]

/-- Rotating coefficients by `w₀ : Circle` preserves coefficient norms. -/
theorem norm_rotatedCoeff (a : ℕ → ℂ) (n : ℕ → ℕ) (w₀ : Circle) (k : ℕ) :
    ‖rotatedCoeff a n w₀ k‖ = ‖a k‖ := by
  rw [rotatedCoeff_apply, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]

/-- Rotation preserves unit-disc convergence. -/
theorem hasUnitDiscConvergence_rotatedCoeff {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hconv : HasUnitDiscConvergence a n) (w₀ : Circle) :
    HasUnitDiscConvergence (rotatedCoeff a n w₀) n := by
  intro z hz
  have hzw : ‖(w₀ : ℂ) * z‖ < 1 := by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact hz
  refine (hconv ((w₀ : ℂ) * z) hzw).congr fun k ↦ ?_
  rw [rotatedCoeff_apply, mul_pow, mul_assoc]

/-- Evaluating the rotated series at `z` equals evaluating the original series at `w₀ * z`. -/
theorem seriesEval_rotatedCoeff (a : ℕ → ℂ) (n : ℕ → ℕ) (w₀ : Circle) (z : ℂ) :
    seriesEval (rotatedCoeff a n w₀) n z = seriesEval a n ((w₀ : ℂ) * z) := by
  simp only [seriesEval_def, rotatedCoeff_apply]
  congr 1 with k
  rw [mul_pow, mul_assoc]

/-- A strictly increasing sequence `n : ℕ → ℕ` has *zero harmonic density* if for every nonempty
open subset `U ⊆ Circle` and every complex Radon measure `φ : StrongDual ℂ C(Circle, ℂ)`, there
exists `ν : StrongDual ℂ C(Circle, ℂ)` concentrated on `U` (`|ν|(Circle \ U) = 0`) matching the
Fourier–Stieltjes transform of `φ` at every character `z ↦ z ^ (n k)`. -/
def HasZeroHarmonicDensity (n : ℕ → ℕ) : Prop :=
  ∀ (U : Set Circle), IsOpen U → U.Nonempty →
    ∀ φ : StrongDual ℂ C(Circle, ℂ),
      ∃ ν : StrongDual ℂ C(Circle, ℂ),
        ComplexRadon.totalVariationMeasure ν Uᶜ = 0 ∧
          ∀ k : ℕ,
            fourierStieltjes ν
                (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) =
              fourierStieltjes φ
                (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ)))

/-- Definitional unfolding of `HasZeroHarmonicDensity`. -/
theorem hasZeroHarmonicDensity_def (n : ℕ → ℕ) :
    HasZeroHarmonicDensity n ↔
      ∀ (U : Set Circle), IsOpen U → U.Nonempty →
        ∀ φ : StrongDual ℂ C(Circle, ℂ),
          ∃ ν : StrongDual ℂ C(Circle, ℂ),
            ComplexRadon.totalVariationMeasure ν Uᶜ = 0 ∧
              ∀ k : ℕ,
                fourierStieltjes ν
                    (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) =
                  fourierStieltjes φ
                    (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) :=
  Iff.rfl

/-- A strictly increasing sequence `n : ℕ → ℕ` of positive integers has *zero density* if
`lim_{k → ∞} (k + 1) / n k = 0`. -/
def HasZeroDensity (n : ℕ → ℕ) : Prop :=
  Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (n k : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `HasZeroDensity`. -/
theorem hasZeroDensity_def (n : ℕ → ℕ) :
    HasZeroDensity n ↔ Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (n k : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

/-- Symmetric set-counting version of zero density for `E = Set.range n`:
`lim_{N → ∞} |E ∩ [-N, N]| / (2N + 1) = 0`. -/
def HasZeroSetDensity (n : ℕ → ℕ) : Prop :=
  Tendsto
    (fun N : ℕ ↦
      ((by classical exact
          ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
            fun m ↦ ∃ k : ℕ, (n k : ℤ) = m).card : ℕ) : ℝ) /
        ((2 * N + 1 : ℕ) : ℝ))
    atTop (𝓝 0)

/-- Definitional unfolding of `HasZeroSetDensity`. -/
theorem hasZeroSetDensity_def (n : ℕ → ℕ) :
    HasZeroSetDensity n ↔
      Tendsto
        (fun N : ℕ ↦
          ((by classical exact
              ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
                fun m ↦ ∃ k : ℕ, (n k : ℤ) = m).card : ℕ) : ℝ) /
            ((2 * N + 1 : ℕ) : ℝ))
        atTop (𝓝 0) :=
  Iff.rfl

/-- The point-mass evaluation functional `δ_{w₀} : StrongDual ℂ C(Circle, ℂ)`. -/
def pointMassMeasure (w₀ : Circle) : StrongDual ℂ C(Circle, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g w₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun g ↦ by simpa [one_mul] using g.norm_coe_le_norm w₀)

/-- Evaluation formula for `pointMassMeasure`. -/
@[simp]
theorem pointMassMeasure_apply (w₀ : Circle) (g : C(Circle, ℂ)) :
    pointMassMeasure w₀ g = g w₀ := by
  rw [pointMassMeasure]
  rfl

/-- Fourier–Stieltjes transform of `pointMassMeasure w₀` at the integer character `m : ℤ`. -/
theorem fourierStieltjes_pointMassMeasure (w₀ : Circle) (m : ℤ) :
    fourierStieltjes (pointMassMeasure w₀)
        (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd m)) =
      (w₀ : ℂ) ^ (-m) := by
  rw [fourierStieltjes_apply, pointMassMeasure_apply, PontryaginDual.toContinuousMapℂ_apply,
    Circle.pontryaginDualMulEquivInt_symm_apply]
  change ((((Circle.zpowContinuousMonoidHom m) w₀)⁻¹ : Circle) : ℂ) = (w₀ : ℂ) ^ (-m)
  simp only [Circle.zpowContinuousMonoidHom_apply, Circle.coe_inv, Circle.coe_zpow, zpow_neg]

/-- Density on `Circle` defining the localized Radon measure `ι_x` from Section 3:
$w \mapsto \mathbf{1}_U(w) f(r w x)$ where $U = \exp((a_0, b_0))$. -/
def iotaDensity (a : ℕ → ℂ) (n : ℕ → ℕ) (r a₀ b₀ : ℝ) (x w : Circle) : ℂ :=
  (Circle.exp '' Set.Ioo a₀ b₀).indicator
    (fun u ↦ seriesEval a n ((r : ℂ) * (u : ℂ) * (x : ℂ))) w

/-- Definitional unfolding of `iotaDensity`. -/
theorem iotaDensity_def (a : ℕ → ℂ) (n : ℕ → ℕ) (r a₀ b₀ : ℝ) (x w : Circle) :
    iotaDensity a n r a₀ b₀ x w =
      (Circle.exp '' Set.Ioo a₀ b₀).indicator
        (fun u ↦ seriesEval a n ((r : ℂ) * (u : ℂ) * (x : ℂ))) w := by
  rw [iotaDensity]

/-- Integrability of `iotaDensity` with respect to `TauCeti.haarProb Circle` when `0 < r < 1`
and `seriesEval a n` converges on the open unit disc. -/
theorem integrable_iotaDensity {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) (x : Circle) :
    Integrable (iotaDensity a n r a₀ b₀ x) (TauCeti.haarProb Circle) := by
  have hcont : Continuous fun u : Circle ↦ seriesEval a n ((r : ℂ) * (u : ℂ) * (x : ℂ)) := by
    refine (continuousOn_seriesEval hn hconv).comp_continuous ?_ ?_
    · fun_prop
    · intro u
      simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
      exact hr1
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hmU : MeasurableSet (Circle.exp '' Set.Ioo a₀ b₀) := measurableSet_exp_image_Ioo a₀ b₀
  refine Integrable.of_bound ?_ C (ae_of_all _ fun w ↦ ?_)
  · exact (hcont.aestronglyMeasurable).indicator hmU
  · rw [iotaDensity_def]
    by_cases hw : w ∈ Circle.exp '' Set.Ioo a₀ b₀
    · rw [Set.indicator_of_mem hw]
      exact hC w (Set.mem_univ w)
    · rw [Set.indicator_of_notMem hw, norm_zero]
      exact le_trans (norm_nonneg _) (hC 1 (Set.mem_univ 1))

/-- The localized complex Radon functional `ι_x` on `Circle` from Section 3:
$g \mapsto \int_{w \in U} g(w) f(r w x)\,d\tau(w)$. -/
def iotaMeasure {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) (x : Circle) :
    StrongDual ℂ C(Circle, ℂ) :=
  ComplexRadon.ofDensity (TauCeti.haarProb Circle) (iotaDensity a n r a₀ b₀ x)
    (integrable_iotaDensity hn hconv hr0 hr1 a₀ b₀ x)

/-- Definitional unfolding of `iotaMeasure`. -/
theorem iotaMeasure_def {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) (x : Circle) :
    iotaMeasure hn hconv hr0 hr1 a₀ b₀ x =
      ComplexRadon.ofDensity (TauCeti.haarProb Circle) (iotaDensity a n r a₀ b₀ x)
        (integrable_iotaDensity hn hconv hr0 hr1 a₀ b₀ x) := by
  rw [iotaMeasure]

/-- Evaluation formula for `iotaMeasure`. -/
@[simp]
theorem iotaMeasure_apply {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) (x : Circle) (g : C(Circle, ℂ)) :
    iotaMeasure hn hconv hr0 hr1 a₀ b₀ x g =
      ∫ w : Circle, g w * iotaDensity a n r a₀ b₀ x w ∂(TauCeti.haarProb Circle) := by
  rw [iotaMeasure_def, ComplexRadon.ofDensity_apply]

/-- Operator norm of `iotaMeasure` equals the $L^1(\tau)$ norm of `iotaDensity`. -/
theorem norm_iotaMeasure_eq {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) (x : Circle) :
    ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖ =
      ∫ w : Circle, ‖iotaDensity a n r a₀ b₀ x w‖ ∂(TauCeti.haarProb Circle) := by
  rw [iotaMeasure_def, ComplexRadon.norm_ofDensity_eq]

end

end Papers.arxiv_2608_17197
