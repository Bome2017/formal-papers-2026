module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Majorizing Measure Functionals and Min-Integral Rescaling

This module formalizes Section II-B and the Section IV-A min-integral exchange/rescaling steps of
Jingbo Liu, *Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
(`arXiv:2604.14061v1`, `CC0 1.0`):

* `ennrealMajorizingIntegrand μ t r` and `ennrealMajorizingIntegral μ t` ($I_\mu(t)$), guarded at
  zero-measure balls `μ (Metric.ball t r) = 0` by `⊤` so totalized `1 / 0 = 0` never corrupts
  the integral.
* `IsProbMeasureOnFinset A μ`: probability measures supported on a finite subset `A`.
* `ennrealMajorizingGamma2 A`, `majorizingGamma2 A` ($\gamma_2(A)$),
  `ennrealMajorizingDelta2 A`, and `majorizingDelta2 A` ($\delta_2(A)$).
* Min-integral exchange (`lintegral_inf'_le_inf'_ennrealMajorizingIntegral`) and positive-scale
  change of variables `r = c * σ` (`setLIntegral_Ioi_mul_left`,
  `setLIntegral_inf'_sqrt_log_ball_rescale`).

## Main declarations

* `Papers.«arxiv-2604.14061».ennrealMajorizingIntegrand`
* `Papers.«arxiv-2604.14061».ennrealMajorizingIntegral`,
  `Papers.«arxiv-2604.14061».majorizingIntegral`
* `Papers.«arxiv-2604.14061».IsProbMeasureOnFinset`
* `Papers.«arxiv-2604.14061».ennrealMajorizingGamma2`,
  `Papers.«arxiv-2604.14061».majorizingGamma2`
* `Papers.«arxiv-2604.14061».ennrealMajorizingDelta2`,
  `Papers.«arxiv-2604.14061».majorizingDelta2`
* `Papers.«arxiv-2604.14061».lintegral_inf'_le_inf'_ennrealMajorizingIntegral`,
  `Papers.«arxiv-2604.14061».setLIntegral_Ioi_mul_left`,
  `Papers.«arxiv-2604.14061».setLIntegral_inf'_sqrt_log_ball_rescale`

## Source correspondence

* `ISIT2026.tex`:
  - Eq. `\eqref{e_imu}` (line 190): `ennrealMajorizingIntegral`, `majorizingIntegral`.
  - Eq. `\eqref{e2}` (line 196): `ennrealMajorizingGamma2`, `majorizingGamma2`.
  - Eq. `\eqref{e1.4}` (line 206): `ennrealMajorizingDelta2`, `majorizingDelta2`.
  - Lines 560–567: `inf'_ennrealMajorizingIntegral_le_ennrealMajorizingDelta2`,
    `lintegral_inf'_le_inf'_ennrealMajorizingIntegral`, `setLIntegral_inf'_sqrt_log_ball_rescale`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_14061

section MajorizingDefs

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- Integrand `√(ln(1 / μ(B(t, r))))` of the majorizing measure integral `I_μ(t)` in `ℝ≥0∞`,
returning `⊤` when `μ (Metric.ball t r) = 0`. -/
def ennrealMajorizingIntegrand (μ : Measure T) (t : T) (r : ℝ) : ℝ≥0∞ :=
  if μ (Metric.ball t r) = 0 then ⊤
  else ENNReal.ofReal (Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal)))

/-- Definitional unfolding of `ennrealMajorizingIntegrand`. -/
theorem ennrealMajorizingIntegrand_def (μ : Measure T) (t : T) (r : ℝ) :
    ennrealMajorizingIntegrand μ t r =
      if μ (Metric.ball t r) = 0 then ⊤
      else ENNReal.ofReal (Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal))) := by
  rfl

/-- Lower bound removing the zero-ball guard from `ennrealMajorizingIntegrand`: since `0 ≤ ⊤`,
the totalized `ENNReal.ofReal (√(log (1 / (μ (ball t r)).toReal)))` never exceeds
`ennrealMajorizingIntegrand μ t r`. -/
theorem ofReal_sqrt_log_ball_le_ennrealMajorizingIntegrand (μ : Measure T) (t : T) (r : ℝ) :
    ENNReal.ofReal (Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal))) ≤
      ennrealMajorizingIntegrand μ t r := by
  rw [ennrealMajorizingIntegrand_def]
  split_ifs
  · exact le_top
  · exact le_rfl

/-- Evaluation of `ennrealMajorizingIntegrand` when `μ (Metric.ball t r) ≠ 0`. -/
theorem ennrealMajorizingIntegrand_of_ne_zero {μ : Measure T} {t : T} {r : ℝ}
    (h : μ (Metric.ball t r) ≠ 0) :
    ennrealMajorizingIntegrand μ t r =
      ENNReal.ofReal (Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal))) := by
  simp [ennrealMajorizingIntegrand_def, h]

/-- Extended-real majorizing measure integral
`I_\mu(t) = \int_0^\infty \sqrt{\ln(1 / \mu(B(t, \lambda)))} \, d\lambda` (eq. `\eqref{e_imu}`). -/
def ennrealMajorizingIntegral (μ : Measure T) (t : T) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioi (0 : ℝ), ennrealMajorizingIntegrand μ t r

/-- Definitional unfolding of `ennrealMajorizingIntegral`. -/
theorem ennrealMajorizingIntegral_def (μ : Measure T) (t : T) :
    ennrealMajorizingIntegral μ t =
      ∫⁻ r in Set.Ioi (0 : ℝ), ennrealMajorizingIntegrand μ t r := by
  rfl

/-- Real-valued majorizing measure integral `(ennrealMajorizingIntegral μ t).toReal`
(eq. `\eqref{e_imu}`). -/
def majorizingIntegral (μ : Measure T) (t : T) : ℝ :=
  (ennrealMajorizingIntegral μ t).toReal

/-- Definitional unfolding of `majorizingIntegral`. -/
theorem majorizingIntegral_def (μ : Measure T) (t : T) :
    majorizingIntegral μ t = (ennrealMajorizingIntegral μ t).toReal := by
  rfl

/-- Nonnegativity of `majorizingIntegral μ t`. -/
theorem majorizingIntegral_nonneg (μ : Measure T) (t : T) :
    0 ≤ majorizingIntegral μ t :=
  ENNReal.toReal_nonneg

/-- When every positive-radius ball around `t` has nonzero `μ`-measure and the integrand is
Bochner integrable on `(0, ∞)`, `majorizingIntegral μ t` coincides with the Bochner integral. -/
theorem majorizingIntegral_eq_integral (μ : Measure T) (t : T)
    (hpos : ∀ r > 0, μ (Metric.ball t r) ≠ 0)
    (hint : IntegrableOn
      (fun r : ℝ ↦ Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal)))
      (Set.Ioi (0 : ℝ))) :
    majorizingIntegral μ t =
      ∫ r in Set.Ioi (0 : ℝ), Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal)) := by
  have hcongr : ∫⁻ r in Set.Ioi (0 : ℝ), ennrealMajorizingIntegrand μ t r =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
      ennrealMajorizingIntegrand_of_ne_zero (hpos r hr)
  rw [majorizingIntegral_def, ennrealMajorizingIntegral_def, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrable (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]

/-- Predicate stating that `μ` is a probability measure on `T` supported on the finite subset `A`
(`μ (A : Set T) = 1`). -/
def IsProbMeasureOnFinset (A : Finset T) (μ : Measure T) : Prop :=
  IsProbabilityMeasure μ ∧ μ (A : Set T) = 1

omit [PseudoMetricSpace T] in
/-- Definitional unfolding of `IsProbMeasureOnFinset`. -/
theorem isProbMeasureOnFinset_def (A : Finset T) (μ : Measure T) :
    IsProbMeasureOnFinset A μ = (IsProbabilityMeasure μ ∧ μ (A : Set T) = 1) := by
  rfl

omit [PseudoMetricSpace T] in
/-- Characterization of `IsProbMeasureOnFinset A μ`. -/
@[simp, grind =]
theorem isProbMeasureOnFinset_iff (A : Finset T) (μ : Measure T) :
    IsProbMeasureOnFinset A μ ↔ IsProbabilityMeasure μ ∧ μ (A : Set T) = 1 := by
  rfl

omit [PseudoMetricSpace T] in
/-- Extracts `IsProbabilityMeasure μ` from `IsProbMeasureOnFinset A μ`. -/
theorem IsProbMeasureOnFinset.isProbabilityMeasure {A : Finset T} {μ : Measure T}
    (h : IsProbMeasureOnFinset A μ) : IsProbabilityMeasure μ :=
  h.1

omit [PseudoMetricSpace T] in
/-- Extracts `μ (A : Set T) = 1` from `IsProbMeasureOnFinset A μ`. -/
theorem IsProbMeasureOnFinset.measure_eq_one {A : Finset T} {μ : Measure T}
    (h : IsProbMeasureOnFinset A μ) : μ (A : Set T) = 1 :=
  h.2

/-- Extended-real majorizing measure functional
`\gamma_2(A) = \inf_\mu \sup_{t \in A} I_\mu(t)` (eq. `\eqref{e2}`). -/
def ennrealMajorizingGamma2 (A : Finset T) : ℝ≥0∞ :=
  if hA : A.Nonempty then
    ⨅ (μ : Measure T) (_ : IsProbMeasureOnFinset A μ),
      A.sup' hA (fun t ↦ ennrealMajorizingIntegral μ t)
  else 0

/-- Definitional unfolding of `ennrealMajorizingGamma2`. -/
theorem ennrealMajorizingGamma2_def (A : Finset T) :
    ennrealMajorizingGamma2 A =
      if hA : A.Nonempty then
        ⨅ (μ : Measure T) (_ : IsProbMeasureOnFinset A μ),
          A.sup' hA (fun t ↦ ennrealMajorizingIntegral μ t)
      else 0 := by
  rfl

/-- `ennrealMajorizingGamma2` of the empty finset is `0`. -/
@[simp, grind =]
theorem ennrealMajorizingGamma2_empty : ennrealMajorizingGamma2 (∅ : Finset T) = 0 := by
  simp [ennrealMajorizingGamma2]

/-- Unfolding of `ennrealMajorizingGamma2` on a nonempty finset `A`. -/
theorem ennrealMajorizingGamma2_of_nonempty {A : Finset T} (hA : A.Nonempty) :
    ennrealMajorizingGamma2 A =
      ⨅ (μ : Measure T) (_ : IsProbMeasureOnFinset A μ),
        A.sup' hA (fun t ↦ ennrealMajorizingIntegral μ t) := by
  simp [ennrealMajorizingGamma2_def, hA]

/-- Real-valued majorizing measure functional `(ennrealMajorizingGamma2 A).toReal`
(eq. `\eqref{e2}`). -/
def majorizingGamma2 (A : Finset T) : ℝ :=
  (ennrealMajorizingGamma2 A).toReal

/-- Definitional unfolding of `majorizingGamma2`. -/
theorem majorizingGamma2_def (A : Finset T) :
    majorizingGamma2 A = (ennrealMajorizingGamma2 A).toReal := by
  rfl

/-- `majorizingGamma2` of the empty finset is `0`. -/
@[simp, grind =]
theorem majorizingGamma2_empty : majorizingGamma2 (∅ : Finset T) = 0 := by
  simp [majorizingGamma2]

/-- Nonnegativity of `majorizingGamma2 A`. -/
theorem majorizingGamma2_nonneg (A : Finset T) : 0 ≤ majorizingGamma2 A :=
  ENNReal.toReal_nonneg

/-- Extended-real dual majorizing measure functional
`\delta_2(A) = \sup_\mu \inf_{t \in A} I_\mu(t)` (eq. `\eqref{e1.4}`). -/
def ennrealMajorizingDelta2 (A : Finset T) : ℝ≥0∞ :=
  if hA : A.Nonempty then
    ⨆ (μ : Measure T) (_ : IsProbMeasureOnFinset A μ),
      A.inf' hA (fun t ↦ ennrealMajorizingIntegral μ t)
  else 0

/-- Definitional unfolding of `ennrealMajorizingDelta2`. -/
theorem ennrealMajorizingDelta2_def (A : Finset T) :
    ennrealMajorizingDelta2 A =
      if hA : A.Nonempty then
        ⨆ (μ : Measure T) (_ : IsProbMeasureOnFinset A μ),
          A.inf' hA (fun t ↦ ennrealMajorizingIntegral μ t)
      else 0 := by
  rfl

/-- `ennrealMajorizingDelta2` of the empty finset is `0`. -/
@[simp, grind =]
theorem ennrealMajorizingDelta2_empty : ennrealMajorizingDelta2 (∅ : Finset T) = 0 := by
  simp [ennrealMajorizingDelta2]

/-- Unfolding of `ennrealMajorizingDelta2` on a nonempty finset `A`. -/
theorem ennrealMajorizingDelta2_of_nonempty {A : Finset T} (hA : A.Nonempty) :
    ennrealMajorizingDelta2 A =
      ⨆ (μ : Measure T) (_ : IsProbMeasureOnFinset A μ),
        A.inf' hA (fun t ↦ ennrealMajorizingIntegral μ t) := by
  simp [ennrealMajorizingDelta2_def, hA]

/-- Real-valued dual majorizing measure functional `(ennrealMajorizingDelta2 A).toReal`
(eq. `\eqref{e1.4}`). -/
def majorizingDelta2 (A : Finset T) : ℝ :=
  (ennrealMajorizingDelta2 A).toReal

/-- Definitional unfolding of `majorizingDelta2`. -/
theorem majorizingDelta2_def (A : Finset T) :
    majorizingDelta2 A = (ennrealMajorizingDelta2 A).toReal := by
  rfl

/-- `majorizingDelta2` of the empty finset is `0`. -/
@[simp, grind =]
theorem majorizingDelta2_empty : majorizingDelta2 (∅ : Finset T) = 0 := by
  simp [majorizingDelta2]

/-- Nonnegativity of `majorizingDelta2 A`. -/
theorem majorizingDelta2_nonneg (A : Finset T) : 0 ≤ majorizingDelta2 A :=
  ENNReal.toReal_nonneg

/-- Any probability distribution `μ` on a nonempty finset `A` gives a lower bound
`\min_{t \in A} I_\mu(t) \le \delta_2(A)`. -/
theorem inf'_ennrealMajorizingIntegral_le_ennrealMajorizingDelta2 {A : Finset T}
    (hA : A.Nonempty) {μ : Measure T} (hμ : IsProbMeasureOnFinset A μ) :
    A.inf' hA (fun t ↦ ennrealMajorizingIntegral μ t) ≤ ennrealMajorizingDelta2 A := by
  rw [ennrealMajorizingDelta2_of_nonempty hA]
  exact le_iSup₂_of_le μ hμ le_rfl

/-- **Min-integral exchange**: integrating the pointwise minimum over `t ∈ A` of the majorizing
integrand is at most the minimum over `t ∈ A` of `ennrealMajorizingIntegral μ t`. -/
theorem lintegral_inf'_le_inf'_ennrealMajorizingIntegral {A : Finset T} (hA : A.Nonempty)
    (μ : Measure T) :
    (∫⁻ r in Set.Ioi (0 : ℝ),
      A.inf' hA (fun t ↦
        ENNReal.ofReal (Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal))))) ≤
      A.inf' hA (fun t ↦ ennrealMajorizingIntegral μ t) := by
  refine Finset.le_inf' hA _ fun t ht ↦ ?_
  rw [ennrealMajorizingIntegral_def]
  exact lintegral_mono fun r ↦
    (Finset.inf'_le _ ht).trans (ofReal_sqrt_log_ball_le_ennrealMajorizingIntegrand μ t r)

/-- Combining `lintegral_inf'_le_inf'_ennrealMajorizingIntegral` and
`inf'_ennrealMajorizingIntegral_le_ennrealMajorizingDelta2`. -/
theorem lintegral_inf'_le_ennrealMajorizingDelta2 {A : Finset T} (hA : A.Nonempty)
    {μ : Measure T} (hμ : IsProbMeasureOnFinset A μ) :
    (∫⁻ r in Set.Ioi (0 : ℝ),
      A.inf' hA (fun t ↦
        ENNReal.ofReal (Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal))))) ≤
      ennrealMajorizingDelta2 A :=
  (lintegral_inf'_le_inf'_ennrealMajorizingIntegral hA μ).trans
    (inf'_ennrealMajorizingIntegral_le_ennrealMajorizingDelta2 hA hμ)

omit [PseudoMetricSpace T] [MeasurableSpace T] in
/-- Positive-scale change of variables `r = c * σ` on `Set.Ioi (0 : ℝ)` for any function
`f : ℝ → ℝ≥0∞` (without requiring measurability of `f`). -/
theorem setLIntegral_Ioi_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioi (0 : ℝ), f r =
      ENNReal.ofReal c * ∫⁻ σ in Set.Ioi (0 : ℝ), f (c * σ) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have hmap : ENNReal.ofReal c • Measure.map e volume = (volume : Measure ℝ) := by
    simpa [e, abs_of_pos hc] using Real.smul_map_volume_mul_left hc.ne'
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  conv_lhs => rw [← hmap]
  rw [lintegral_smul_measure, smul_eq_mul, e.measurableEmbedding.lintegral_map]
  congr 2
  funext σ
  change (Set.Ioi (0 : ℝ)).indicator f (c * σ) =
    (Set.Ioi (0 : ℝ)).indicator (fun s ↦ f (c * s)) σ
  by_cases hσ : σ ∈ Set.Ioi (0 : ℝ)
  · have hcσ : c * σ ∈ Set.Ioi (0 : ℝ) := mul_pos hc hσ
    rw [Set.indicator_of_mem hcσ, Set.indicator_of_mem hσ]
  · have hcσ : c * σ ∉ Set.Ioi (0 : ℝ) := fun h ↦ hσ (pos_of_mul_pos_right h hc.le)
    rw [Set.indicator_of_notMem hcσ, Set.indicator_of_notMem hσ]

/-- Rescaling identity `r = √N * σ` for the min-majorizing integral. -/
theorem setLIntegral_inf'_sqrt_log_ball_rescale {A : Finset T} (hA : A.Nonempty)
    (μ : Measure T) {N : ℕ} (hN : 0 < N) :
    (∫⁻ r in Set.Ioi (0 : ℝ),
      A.inf' hA (fun t ↦
        ENNReal.ofReal (Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal))))) =
      ENNReal.ofReal (Real.sqrt N) *
        ∫⁻ σ in Set.Ioi (0 : ℝ),
          A.inf' hA (fun t ↦ ENNReal.ofReal
            (Real.sqrt (Real.log (1 / (μ (Metric.ball t (Real.sqrt N * σ))).toReal)))) :=
  setLIntegral_Ioi_mul_left (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)) _

end MajorizingDefs

end Papers.arxiv_2604_14061

end
