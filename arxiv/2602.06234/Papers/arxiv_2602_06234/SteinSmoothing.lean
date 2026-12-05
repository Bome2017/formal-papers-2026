module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Vershynin, "Two friendly proofs of
   the Berry-Esseen theorem", arXiv:2602.06234 (v2), https://arxiv.org/abs/2602.06234. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SteinMethod.NormalEquation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.HasLaw
import PaperLib.Probability.SteinMethod.NormalEquation.Characterization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Stein's Method: Gaussian Integration by Parts, Smoothing, and Stein's ODE

This module formalizes Part II, Sections 6.2, 7, 8, and 9 of Roman Vershynin's
*Two Friendly Proofs of the Berry--Esseen Theorem* (`arXiv:2602.06234v2`). It is logically
independent of Part I and reuses the canonical Stein-equation API from
`PaperLib.Probability.SteinMethod.NormalEquation`.

## Main definitions

* `Papers.«arxiv-2602.06234».steinSmoothing`: the piecewise-linear `ε`-smoothing function `h_a`
  interpolating linearly from `1` to `0` on `[a, a + ε]`.

## Main results

* `Papers.«arxiv-2602.06234».stein_gaussian_ibp` and `stein_gaussian_ibp_hasLaw`: Gaussian
  integration by parts for `C¹` functions with bounded value and derivative (Section 6.2).
* `Papers.«arxiv-2602.06234».stein_smoothing_lemma`: Kolmogorov-distance smoothing bound using
  `steinSmoothing` and a bounded probability density (Lemma 7.1), with non-vacuity witness
  `stein_smoothing_witness`.
* `Papers.«arxiv-2602.06234».stein_ode_solution_eq_neg_Ioi`, `stein_ode_solution_solves`, and
  `stein_ode_solution_unique`: existence, tail-integral representation, and uniqueness of the
  bounded solution to Stein's ODE (Section 8).
* `Papers.«arxiv-2602.06234».stein_ode_solution_bounds`: uniform bounds `|f(x)| ≤ 2`,
  `|x f(x)| ≤ 1`, and `|f'(x)| ≤ 2` for continuous `[0, 1]`-valued test functions (Lemma 9.1).
* `Papers.«arxiv-2602.06234».stein_deriv_increment_bound`: deterministic increment bound on `f'`
  for `h = steinSmoothing a ε` (Lemma 9.2), with non-vacuity witness `stein_ode_solution_witness`.

## Implementation notes

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06234

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

/-! ### Section 6.2: Gaussian integration by parts -/

/-- Gaussian integration by parts for a `C¹` function `f : ℝ → ℝ` with bounded value and bounded
derivative, with respect to the standard normal measure `N(0, 1)`. -/
theorem stein_gaussian_ibp {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hb : ∃ A, ∀ x, |f x| ≤ A) (hdb : ∃ B, ∀ x, |deriv f x| ≤ B) :
    ∫ x, deriv f x ∂(gaussianReal 0 1) = ∫ x, x * f x ∂(gaussianReal 0 1) := by
  have hchar := (satisfiesGaussianStein_gaussianReal 0 1).2 f hf hb hdb
  have hid : Integrable id (gaussianReal 0 1) := (satisfiesGaussianStein_gaussianReal 0 1).1
  obtain ⟨A, hA⟩ := hb
  obtain ⟨B, hB⟩ := hdb
  have hxf : Integrable (fun x ↦ x * f x) (gaussianReal 0 1) := by
    refine Integrable.mono' (hid.norm.const_mul A) ?_ ?_
    · exact (continuous_id.mul hf.continuous).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc
        |x| * |f x| ≤ |x| * A := mul_le_mul_of_nonneg_left (hA x) (abs_nonneg x)
        _ = A * |x| := mul_comm _ _
  have hdf : Integrable (deriv f) (gaussianReal 0 1) := by
    refine Integrable.mono' (integrable_const B)
      (hf.continuous_deriv le_rfl).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hB x
  have hzero : ∫ x, (deriv f x - x * f x) ∂(gaussianReal 0 1) = 0 := by
    simpa [gaussianSteinOp_zero_one, normalSteinOp_apply] using hchar
  rw [integral_sub hdf hxf] at hzero
  exact sub_eq_zero.mp hzero

/-- Gaussian integration by parts formulated for any standard normal random variable `G`. -/
theorem stein_gaussian_ibp_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) P) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hb : ∃ A, ∀ x, |f x| ≤ A) (hdb : ∃ B, ∀ x, |deriv f x| ≤ B) :
    ∫ ω, deriv f (G ω) ∂P = ∫ ω, G ω * f (G ω) ∂P := by
  have h1 : ∫ ω, deriv f (G ω) ∂P = ∫ x, deriv f x ∂(gaussianReal 0 1) := by
    rw [← hG.map_eq, integral_map hG.aemeasurable (hf.continuous_deriv le_rfl).aestronglyMeasurable]
  have h2 : ∫ ω, G ω * f (G ω) ∂P = ∫ x, x * f x ∂(gaussianReal 0 1) := by
    rw [← hG.map_eq]
    exact (integral_map hG.aemeasurable
      (f := fun x ↦ x * f x) (continuous_id.mul hf.continuous).aestronglyMeasurable).symm
  rw [h1, h2]
  exact stein_gaussian_ibp hf hb hdb

/-! ### Section 7: Piecewise-linear smoothing and smoothing lemma -/

/-- The piecewise-linear `ε`-smoothing function `h_a` at `a`, equal to `1` on `(-∞, a]`, decreasing
linearly from `1` to `0` on `[a, a + ε]`, and equal to `0` on `[a + ε, ∞)`. -/
def steinSmoothing (a ε x : ℝ) : ℝ :=
  if x ≤ a then 1 else if x < a + ε then 1 - (x - a) / ε else 0

/-- Definitional unfolding of `steinSmoothing`. -/
lemma steinSmoothing_def (a ε x : ℝ) :
    steinSmoothing a ε x = if x ≤ a then 1 else if x < a + ε then 1 - (x - a) / ε else 0 := by
  rw [steinSmoothing]

/-- Clamped affine characterization of `steinSmoothing` for `ε > 0`. -/
lemma steinSmoothing_eq_max_min {a ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    steinSmoothing a ε x = max 0 (min 1 (1 - (x - a) / ε)) := by
  rw [steinSmoothing_def]
  split_ifs with h1 h2
  · have hdiv : (x - a) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) hε.le
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have hpos : 0 ≤ (x - a) / ε := div_nonneg (by linarith) hε.le
    have hle : (x - a) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · have hge : 1 ≤ (x - a) / ε := (one_le_div hε).mpr (by linarith)
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Nonnegativity of `steinSmoothing` for `ε > 0`. -/
lemma steinSmoothing_nonneg {a ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ steinSmoothing a ε x := by
  rw [steinSmoothing_eq_max_min hε]
  exact le_max_left _ _

/-- Upper bound `steinSmoothing a ε x ≤ 1` for `ε > 0`. -/
lemma steinSmoothing_le_one {a ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    steinSmoothing a ε x ≤ 1 := by
  rw [steinSmoothing_eq_max_min hε]
  exact max_le zero_le_one (min_le_left _ _)

/-- Continuity of `steinSmoothing a ε` for `ε > 0`. -/
lemma continuous_steinSmoothing {a ε : ℝ} (hε : 0 < ε) :
    Continuous (steinSmoothing a ε) := by
  have heq : steinSmoothing a ε = fun x ↦ max (0 : ℝ) (min 1 (1 - (x - a) / ε)) :=
    funext (steinSmoothing_eq_max_min hε)
  rw [heq]
  exact continuous_const.max
    (continuous_const.min (continuous_const.sub ((continuous_id.sub continuous_const).div_const ε)))

/-- Measurability of `steinSmoothing a ε` for `ε > 0`. -/
lemma measurable_steinSmoothing {a ε : ℝ} (hε : 0 < ε) :
    Measurable (steinSmoothing a ε) :=
  (continuous_steinSmoothing hε).measurable

/-- Lower pointwise sandwich `1_{(-∞, a]} ≤ h_a`. -/
lemma indicator_Iic_le_steinSmoothing {a ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Set.indicator (Set.Iic a) (fun _ ↦ (1 : ℝ)) x ≤ steinSmoothing a ε x := by
  by_cases hx : x ≤ a
  · rw [Set.indicator_of_mem hx, steinSmoothing_def]
    simp [hx]
  · rw [Set.indicator_of_notMem hx]
    exact steinSmoothing_nonneg hε x

/-- Upper pointwise sandwich `h_a ≤ 1_{(-∞, a + ε]}`. -/
lemma steinSmoothing_le_indicator_Iic {a ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    steinSmoothing a ε x ≤ Set.indicator (Set.Iic (a + ε)) (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ≤ a + ε
  · rw [Set.indicator_of_mem hx]
    exact steinSmoothing_le_one hε x
  · rw [Set.indicator_of_notMem hx, steinSmoothing_def]
    split_ifs <;> linarith

private lemma integrable_steinSmoothing_of_isProbabilityMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {a ε : ℝ} (hε : 0 < ε) :
    Integrable (steinSmoothing a ε) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (continuous_steinSmoothing hε).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (steinSmoothing_nonneg hε x)]
  exact steinSmoothing_le_one hε x

private lemma map_real_Iic_sub_le_of_pdf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} [HasPDF Y P volume]
    {M ε : ℝ} (hM_nonneg : 0 ≤ M) (hM : ∀ᵐ y ∂volume, pdf Y P volume y ≤ ENNReal.ofReal M)
    (hε : 0 < ε) (a : ℝ) :
    (P.map Y).real (Set.Iic (a + ε)) - (P.map Y).real (Set.Iic a) ≤ M * ε := by
  have hY : AEMeasurable Y P := HasPDF.aemeasurable Y P volume
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hsub : Set.Iic (a + ε) = Set.Iic a ∪ Set.Ioc a (a + ε) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      by_cases hxa : x ≤ a
      · exact Or.inl hxa
      · exact Or.inr ⟨lt_of_not_ge hxa, hx⟩
    · rintro (hxa | ⟨_, hx⟩)
      · linarith
      · exact hx
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a (a + ε)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx1 hx2.1
  have hadd : (P.map Y).real (Set.Iic (a + ε)) =
      (P.map Y).real (Set.Iic a) + (P.map Y).real (Set.Ioc a (a + ε)) := by
    rw [hsub, measureReal_union hdisj measurableSet_Ioc]
  rw [hadd, add_sub_cancel_left]
  have hmap : P.map Y = volume.withDensity (pdf Y P volume) := map_eq_withDensity_pdf Y P volume
  have hle_enn : (P.map Y) (Set.Ioc a (a + ε)) ≤ ENNReal.ofReal (M * ε) := by
    rw [hmap, withDensity_apply _ measurableSet_Ioc]
    calc
      ∫⁻ y in Set.Ioc a (a + ε), pdf Y P volume y ∂volume
        ≤ ∫⁻ _ in Set.Ioc a (a + ε), ENNReal.ofReal M ∂volume :=
          lintegral_mono_ae (ae_restrict_of_ae hM)
      _ = ENNReal.ofReal M * volume (Set.Ioc a (a + ε)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal M * ENNReal.ofReal ((a + ε) - a) := by
          rw [Real.volume_Ioc]
      _ = ENNReal.ofReal (M * ε) := by
          rw [add_sub_cancel_left, ← ENNReal.ofReal_mul hM_nonneg]
  have hne : ENNReal.ofReal (M * ε) ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    (P.map Y).real (Set.Ioc a (a + ε)) = ((P.map Y) (Set.Ioc a (a + ε))).toReal := rfl
    _ ≤ (ENNReal.ofReal (M * ε)).toReal := ENNReal.toReal_mono hne hle_enn
    _ = M * ε := ENNReal.toReal_ofReal (mul_nonneg hM_nonneg hε.le)

/-- Smoothing lemma for Kolmogorov distance using the piecewise-linear `ε`-smoothing function
`steinSmoothing`, assuming the target random variable `Y` has a density bounded by `M`. -/
theorem stein_smoothing_lemma {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X P₁) [HasPDF Y P₂ volume]
    {M ε : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ᵐ y ∂volume, pdf Y P₂ volume y ≤ ENNReal.ofReal M) (hε : 0 < ε) :
    sSup (Set.range fun a : ℝ ↦ |P₁.real {ω | X ω ≤ a} - P₂.real {ω | Y ω ≤ a}|) ≤
      sSup (Set.range fun a : ℝ ↦
        |∫ ω, steinSmoothing a ε (X ω) ∂P₁ - ∫ ω, steinSmoothing a ε (Y ω) ∂P₂|) + M * ε := by
  have hY : AEMeasurable Y P₂ := HasPDF.aemeasurable Y P₂ volume
  let μ₁ : Measure ℝ := P₁.map X
  let μ₂ : Measure ℝ := P₂.map Y
  have : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hP₁ : ∀ a : ℝ, P₁.real {ω | X ω ≤ a} = μ₁.real (Set.Iic a) := fun a ↦ by
    change (P₁ (X ⁻¹' Set.Iic a)).toReal = ((P₁.map X) (Set.Iic a)).toReal
    rw [Measure.map_apply_of_aemeasurable hX measurableSet_Iic]
  have hP₂ : ∀ a : ℝ, P₂.real {ω | Y ω ≤ a} = μ₂.real (Set.Iic a) := fun a ↦ by
    change (P₂ (Y ⁻¹' Set.Iic a)).toReal = ((P₂.map Y) (Set.Iic a)).toReal
    rw [Measure.map_apply_of_aemeasurable hY measurableSet_Iic]
  have hE₁ : ∀ a : ℝ, ∫ ω, steinSmoothing a ε (X ω) ∂P₁ = ∫ x, steinSmoothing a ε x ∂μ₁ :=
    fun a ↦ (integral_map hX (continuous_steinSmoothing hε).aestronglyMeasurable).symm
  have hE₂ : ∀ a : ℝ, ∫ ω, steinSmoothing a ε (Y ω) ∂P₂ = ∫ x, steinSmoothing a ε x ∂μ₂ :=
    fun a ↦ (integral_map hY (continuous_steinSmoothing hε).aestronglyMeasurable).symm
  have hbdd : BddAbove (Set.range fun a : ℝ ↦
      |∫ ω, steinSmoothing a ε (X ω) ∂P₁ - ∫ ω, steinSmoothing a ε (Y ω) ∂P₂|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨a, rfl⟩
    dsimp only
    rw [hE₁ a, hE₂ a]
    have h1_nn : 0 ≤ ∫ x, steinSmoothing a ε x ∂μ₁ :=
      integral_nonneg (steinSmoothing_nonneg hε)
    have h1_le : ∫ x, steinSmoothing a ε x ∂μ₁ ≤ 1 := by
      calc
        ∫ x, steinSmoothing a ε x ∂μ₁ ≤ ∫ _, (1 : ℝ) ∂μ₁ :=
          integral_mono (integrable_steinSmoothing_of_isProbabilityMeasure hε) (integrable_const 1)
            (steinSmoothing_le_one hε)
        _ = 1 := by simp
    have h2_nn : 0 ≤ ∫ x, steinSmoothing a ε x ∂μ₂ :=
      integral_nonneg (steinSmoothing_nonneg hε)
    have h2_le : ∫ x, steinSmoothing a ε x ∂μ₂ ≤ 1 := by
      calc
        ∫ x, steinSmoothing a ε x ∂μ₂ ≤ ∫ _, (1 : ℝ) ∂μ₂ :=
          integral_mono (integrable_steinSmoothing_of_isProbabilityMeasure hε) (integrable_const 1)
            (steinSmoothing_le_one hε)
        _ = 1 := by simp
    rw [abs_le]
    constructor <;> linarith
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [hP₁ a, hP₂ a, abs_sub_le_iff]
  have hind_le : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ),
      μ.real (Set.Iic b) ≤ ∫ x, steinSmoothing b ε x ∂μ := fun μ _ b ↦ by
    rw [← integral_indicator_one measurableSet_Iic]
    exact integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (integrable_steinSmoothing_of_isProbabilityMeasure hε)
      (indicator_Iic_le_steinSmoothing hε)
  have hle_ind : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ),
      ∫ x, steinSmoothing b ε x ∂μ ≤ μ.real (Set.Iic (b + ε)) := fun μ _ b ↦ by
    rw [← integral_indicator_one measurableSet_Iic]
    exact integral_mono (integrable_steinSmoothing_of_isProbabilityMeasure hε)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (steinSmoothing_le_indicator_Iic hε)
  constructor
  · have hdens := map_real_Iic_sub_le_of_pdf_le hM_nonneg hM hε a
    have hstep1 : μ₁.real (Set.Iic a) ≤ ∫ x, steinSmoothing a ε x ∂μ₁ := hind_le μ₁ a
    have hstep2 : ∫ x, steinSmoothing a ε x ∂μ₂ ≤ μ₂.real (Set.Iic (a + ε)) := hle_ind μ₂ a
    have hsup : |∫ ω, steinSmoothing a ε (X ω) ∂P₁ - ∫ ω, steinSmoothing a ε (Y ω) ∂P₂| ≤
        sSup (Set.range fun b : ℝ ↦
          |∫ ω, steinSmoothing b ε (X ω) ∂P₁ - ∫ ω, steinSmoothing b ε (Y ω) ∂P₂|) :=
      le_csSup hbdd ⟨a, rfl⟩
    have habs : ∫ x, steinSmoothing a ε x ∂μ₁ - ∫ x, steinSmoothing a ε x ∂μ₂ ≤
        |∫ ω, steinSmoothing a ε (X ω) ∂P₁ - ∫ ω, steinSmoothing a ε (Y ω) ∂P₂| := by
      rw [hE₁ a, hE₂ a]
      exact le_abs_self _
    linarith
  · have hdens := map_real_Iic_sub_le_of_pdf_le hM_nonneg hM hε (a - ε)
    rw [sub_add_cancel] at hdens
    have hstep1 : μ₂.real (Set.Iic (a - ε)) ≤ ∫ x, steinSmoothing (a - ε) ε x ∂μ₂ :=
      hind_le μ₂ (a - ε)
    have hstep2 : ∫ x, steinSmoothing (a - ε) ε x ∂μ₁ ≤ μ₁.real (Set.Iic a) := by
      simpa [sub_add_cancel] using hle_ind μ₁ (a - ε)
    have hsup : |∫ ω, steinSmoothing (a - ε) ε (X ω) ∂P₁ -
        ∫ ω, steinSmoothing (a - ε) ε (Y ω) ∂P₂| ≤
        sSup (Set.range fun b : ℝ ↦
          |∫ ω, steinSmoothing b ε (X ω) ∂P₁ - ∫ ω, steinSmoothing b ε (Y ω) ∂P₂|) :=
      le_csSup hbdd ⟨a - ε, rfl⟩
    have habs : ∫ x, steinSmoothing (a - ε) ε x ∂μ₂ - ∫ x, steinSmoothing (a - ε) ε x ∂μ₁ ≤
        |∫ ω, steinSmoothing (a - ε) ε (X ω) ∂P₁ -
          ∫ ω, steinSmoothing (a - ε) ε (Y ω) ∂P₂| := by
      rw [hE₁ (a - ε), hE₂ (a - ε)]
      simpa [neg_sub] using neg_le_abs (∫ x, steinSmoothing (a - ε) ε x ∂μ₁ -
        ∫ x, steinSmoothing (a - ε) ε x ∂μ₂)
    linarith

/-- Non-vacuity witness for `stein_smoothing_lemma` on `N(0, 2)` and `N(0, 1)` with
`M = (√(2π))⁻¹` and `ε = 1 / 2`, exhibiting distinct laws with strictly positive Kolmogorov
distance. -/
theorem stein_smoothing_witness :
    ∃ (P₁ P₂ : Measure ℝ) (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (_ : HasPDF (id : ℝ → ℝ) P₂ volume),
      P₁ ≠ P₂ ∧
      0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ ∧
      (∀ᵐ y ∂volume, pdf (id : ℝ → ℝ) P₂ volume y ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹) ∧
      0 < (1 / 2 : ℝ) ∧
      0 < sSup (Set.range fun a : ℝ ↦ |P₁.real {ω | ω ≤ a} - P₂.real {ω | ω ≤ a}|) ∧
      sSup (Set.range fun a : ℝ ↦ |P₁.real {ω | ω ≤ a} - P₂.real {ω | ω ≤ a}|) ≤
        sSup (Set.range fun a : ℝ ↦
          |∫ ω, steinSmoothing a (1 / 2) ω ∂P₁ - ∫ ω, steinSmoothing a (1 / 2) ω ∂P₂|) +
        (Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2) := by
  let P₁ : Measure ℝ := gaussianReal 0 2
  let P₂ : Measure ℝ := gaussianReal 0 1
  have hlaw2 : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) P₂ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hpdf : HasPDF (id : ℝ → ℝ) P₂ volume :=
    TauCeti.Probability.hasPDF_of_hasLaw_gaussianReal one_ne_zero hlaw2
  have hM_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hM : ∀ᵐ y ∂volume,
      pdf (id : ℝ → ℝ) P₂ volume y ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
    filter_upwards [TauCeti.Probability.pdf_eq_gaussianPDF_of_hasLaw_gaussianReal hlaw2] with y hy
    rw [hy, gaussianPDF]
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hpos_at_one : 0 < |P₁.real {ω | ω ≤ 1} - P₂.real {ω | ω ≤ 1}| := by
    have hscale : P₁ = P₂.map (fun x : ℝ ↦ Real.sqrt 2 * x) := by
      change gaussianReal 0 2 = (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt 2 * x)
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext
        simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_gt_one : (1 : ℝ) < Real.sqrt 2 := by
      have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by norm_num
      nlinarith
    have hinv_lt_one : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt_one
    have hP₁_one : P₁.real {ω | ω ≤ 1} = P₂.real (Set.Iic (Real.sqrt 2)⁻¹) := by
      change (P₁ (Set.Iic 1)).toReal = (P₂ (Set.Iic (Real.sqrt 2)⁻¹)).toReal
      have hmeas_mul : Measurable (fun x : ℝ ↦ Real.sqrt 2 * x) :=
        measurable_const.mul measurable_id
      rw [hscale, Measure.map_apply hmeas_mul measurableSet_Iic]
      congr 2
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic]
      constructor
      · intro hx
        calc
          x = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * x) := by field_simp
          _ ≤ (Real.sqrt 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hsqrt_pos.le)
          _ = (Real.sqrt 2)⁻¹ := mul_one _
      · intro hx
        calc
          Real.sqrt 2 * x ≤ Real.sqrt 2 * (Real.sqrt 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hx hsqrt_pos.le
          _ = 1 := mul_inv_cancel₀ hsqrt_pos.ne'
    have hdiff : P₂.real (Set.Iic 1) - P₁.real {ω | ω ≤ 1} =
        P₂.real (Set.Ioc (Real.sqrt 2)⁻¹ 1) := by
      rw [hP₁_one]
      have hsub : Set.Iic (1 : ℝ) = Set.Iic (Real.sqrt 2)⁻¹ ∪ Set.Ioc (Real.sqrt 2)⁻¹ 1 := by
        ext x
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hx
          by_cases h : x ≤ (Real.sqrt 2)⁻¹
          · exact Or.inl h
          · exact Or.inr ⟨lt_of_not_ge h, hx⟩
        · rintro (h | ⟨_, h⟩)
          · linarith
          · exact h
      have hdisj : Disjoint (Set.Iic (Real.sqrt 2)⁻¹) (Set.Ioc (Real.sqrt 2)⁻¹ 1) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        exact not_lt_of_ge hx1 hx2.1
      rw [hsub, measureReal_union hdisj measurableSet_Ioc, add_sub_cancel_left]
    have hpos_Ioc : 0 < P₂.real (Set.Ioc (Real.sqrt 2)⁻¹ 1) := by
      have hP₂_eq : P₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
        gaussianReal_of_var_ne_zero 0 one_ne_zero
      rw [hP₂_eq, TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x) measurableSet_Ioc
        (measurable_gaussianPDFReal 0 1).aemeasurable]
      have hlow : ∀ x ∈ Set.Ioc (Real.sqrt 2)⁻¹ 1,
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) ≤ gaussianPDFReal 0 1 x := by
        intro x hx
        rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have hx0 : 0 ≤ x := le_trans (inv_nonneg.mpr hsqrt_pos.le) hx.1.le
        have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.2]
        gcongr
        linarith
      have hconst_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) :=
        mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
      have hvol_pos : 0 < volume.real (Set.Ioc (Real.sqrt 2)⁻¹ 1) := by
        rw [Real.volume_real_Ioc_of_le hinv_lt_one.le]
        linarith
      calc
        0 < ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2))) *
              volume.real (Set.Ioc (Real.sqrt 2)⁻¹ 1) := mul_pos hconst_pos hvol_pos
        _ = ∫ _ in Set.Ioc (Real.sqrt 2)⁻¹ 1,
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2))) ∂volume := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Set.Ioc (Real.sqrt 2)⁻¹ 1, gaussianPDFReal 0 1 x ∂volume := by
            refine setIntegral_mono_on (integrableOn_const (by simp))
              (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hlow
    have hneq : P₁.real {ω | ω ≤ 1} - P₂.real {ω | ω ≤ 1} < 0 := by
      change P₁.real {ω | ω ≤ 1} - P₂.real (Set.Iic 1) < 0
      linarith
    exact abs_pos.mpr hneq.ne
  have hbdd_ks : BddAbove (Set.range fun a : ℝ ↦ |P₁.real {ω | ω ≤ a} - P₂.real {ω | ω ≤ a}|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨a, rfl⟩
    have h1 : 0 ≤ P₁.real {ω | ω ≤ a} := measureReal_nonneg
    have h1' : P₁.real {ω | ω ≤ a} ≤ 1 := by simp
    have h2 : 0 ≤ P₂.real {ω | ω ≤ a} := measureReal_nonneg
    have h2' : P₂.real {ω | ω ≤ a} ≤ 1 := by simp
    rw [abs_le]
    constructor <;> linarith
  have hPne : P₁ ≠ P₂ := by
    intro hEq
    rw [hEq, sub_self, abs_zero] at hpos_at_one
    exact lt_irrefl 0 hpos_at_one
  refine ⟨P₁, P₂, inferInstance, inferInstance, hpdf, hPne, hM_nn, hM, hε,
    lt_of_lt_of_le hpos_at_one (le_csSup hbdd_ks ⟨1, rfl⟩), ?_⟩
  exact stein_smoothing_lemma (X := id) (Y := id) aemeasurable_id hM_nn hM hε

/-! ### Section 8: Solving Stein's ODE -/

/-- Tail-integral representation of the canonical solution `normalSteinSol h` to Stein's ODE. -/
theorem stein_ode_solution_eq_neg_Ioi {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1)) (x : ℝ) :
    normalSteinSol h x = -Real.exp (x ^ 2 / 2) *
      ∫ u in Set.Ioi x, (h u - ∫ z, h z ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2)) :=
  normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi hh x

/-- The canonical solution `normalSteinSol h` satisfies Stein's ODE everywhere for continuous
`N(0, 1)`-integrable `h`. -/
theorem stein_ode_solution_solves {h : ℝ → ℝ} (hcont : Continuous h)
    (hh : Integrable h (gaussianReal 0 1)) (x : ℝ) :
    deriv (normalSteinSol h) x - x * normalSteinSol h x = h x - ∫ z, h z ∂gaussianReal 0 1 := by
  simpa [normalSteinOp_apply] using normalSteinOp_normalSteinSol hcont hh x

/-- Uniqueness of bounded solutions to Stein's ODE for bounded continuous `h`. -/
theorem stein_ode_solution_unique {h u : ℝ → ℝ} (hcont : Continuous h)
    (hh : ∃ M, ∀ x, |h x| ≤ M) (hu : Differentiable ℝ u) (hb : ∃ B, ∀ x, |u x| ≤ B)
    (hode : ∀ x, deriv u x - x * u x = h x - ∫ z, h z ∂gaussianReal 0 1) :
    u = normalSteinSol h := by
  obtain ⟨M, hM⟩ := hh
  have hint : Integrable h (gaussianReal 0 1) := by
    refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hM x
  have hsol_diff : Differentiable ℝ (normalSteinSol h) := differentiable_normalSteinSol hcont hint
  have hsol_bdd : ∃ B, ∀ x, |normalSteinSol h x| ≤ B :=
    ⟨2 * Real.sqrt (Real.pi / 2) * M, fun x ↦ abs_normalSteinSol_le_of_abs_le hcont hM x⟩
  refine eq_of_normalSteinOp_eq_of_bounded hu hsol_diff hb hsol_bdd fun x ↦ ?_
  rw [normalSteinOp_apply, hode x, normalSteinOp_normalSteinSol hcont hint x]

/-! ### Section 9: Properties of the solution of Stein's ODE -/

/-- Uniform bounds `|f(x)| ≤ 2`, `|x f(x)| ≤ 1`, and `|f'(x)| ≤ 2` for the canonical
solution `f = normalSteinSol h` when `h : ℝ → [0, 1]` is continuous. -/
theorem stein_ode_solution_bounds {h : ℝ → ℝ} (hcont : Continuous h)
    (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (x : ℝ) :
    |normalSteinSol h x| ≤ 2 ∧ |x * normalSteinSol h x| ≤ 1 ∧
      |deriv (normalSteinSol h) x| ≤ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := abs_normalSteinSol_le_of_mem_Icc hcont h01 x
    have hsqrt : Real.sqrt (Real.pi / 2) ≤ 2 := by
      have hpi : Real.pi / 2 ≤ 2 ^ 2 := by linarith [Real.pi_lt_four]
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, hpi⟩
    linarith
  · simpa using abs_mul_normalSteinSol_le_of_mem_Icc hcont h01 x
  · simpa using abs_deriv_normalSteinSol_le_of_mem_Icc hcont h01 x

private lemma integrable_indicator_Icc (a b : ℝ) :
    Integrable (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ))) volume :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

private lemma steinSmoothing_eq_one_sub_integral {a ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    steinSmoothing a ε u =
      1 - ε⁻¹ * ∫ t in a..u, Set.indicator (Set.Icc a (a + ε)) (fun _ ↦ (1 : ℝ)) t := by
  rw [steinSmoothing_def]
  split_ifs with h1 h2
  · rw [intervalIntegral.integral_of_ge h1, setIntegral_indicator measurableSet_Icc]
    have hnull : volume (Set.Ioc u a ∩ Set.Icc a (a + ε)) = 0 := by
      refine measure_mono_null (t := {a}) ?_ (by simp)
      intro t ht
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_singleton_iff] at ht ⊢
      linarith
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    ring
  · have hau : a ≤ u := by linarith
    rw [intervalIntegral.integral_of_le hau, setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Ioc a u ∩ Set.Icc a (a + ε) = Set.Ioc a u := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, and_iff_left_iff_imp]
      intro ht
      exact ⟨ht.1.le, le_trans ht.2 h2.le⟩
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hau]
    ring
  · have hau : a ≤ u := by linarith
    have hge : a + ε ≤ u := by linarith
    rw [intervalIntegral.integral_of_le hau, setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Ioc a u ∩ Set.Icc a (a + ε) = Set.Ioc a (a + ε) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · intro ht
        exact ⟨ht.1.1, ht.2.2⟩
      · intro ht
        exact ⟨⟨ht.1, le_trans ht.2 hge⟩, ⟨ht.1.le, ht.2⟩⟩
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (by linarith : a ≤ a + ε), add_sub_cancel_left,
      inv_mul_cancel₀ hε.ne', sub_self]

private lemma abs_steinSmoothing_sub_eq {a ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |steinSmoothing a ε (x + y) - steinSmoothing a ε x| =
      ε⁻¹ * |y| * ∫ s in (0 : ℝ)..1,
        Set.indicator (Set.Icc a (a + ε)) (fun _ ↦ (1 : ℝ)) (x + s * y) := by
  let g : ℝ → ℝ := Set.indicator (Set.Icc a (a + ε)) (fun _ ↦ (1 : ℝ))
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v :=
    fun u v ↦ (integrable_indicator_Icc a (a + ε)).intervalIntegrable
  have hdiff : steinSmoothing a ε (x + y) - steinSmoothing a ε x =
      -ε⁻¹ * ∫ t in x..(x + y), g t := by
    rw [steinSmoothing_eq_one_sub_integral hε (x + y), steinSmoothing_eq_one_sub_integral hε x]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int a x) (hg_int x (x + y))
    change (1 - ε⁻¹ * ∫ t in a..(x + y), g t) - (1 - ε⁻¹ * ∫ t in a..x, g t) =
      -ε⁻¹ * ∫ t in x..(x + y), g t
    rw [← hadj]
    ring
  have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..1, g (x + s * y) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  by_cases hy : y = 0
  · subst hy
    simp
  · have hchg : ∫ t in x..(x + y), g t = y * ∫ s in (0 : ℝ)..1, g (x + s * y) := by
      have hcomp := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1)
        (c := y) (d := x) hy
      simp only [mul_zero, zero_add, mul_one, add_comm y x] at hcomp
      have hcomm : (fun s : ℝ ↦ g (y * s + x)) = fun s : ℝ ↦ g (x + s * y) := by
        ext s
        ring_nf
      rw [hcomm] at hcomp
      have := congrArg (y * ·) hcomp
      simp only [← mul_assoc, mul_inv_cancel₀ hy, one_mul, smul_eq_mul] at this
      exact this.symm
    rw [hdiff, hchg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hε), abs_mul,
      abs_of_nonneg hI_nn, mul_assoc]

/-- Deterministic increment bound on the derivative `f'` of the canonical Stein solution
`f = normalSteinSol (steinSmoothing a ε)`. -/
theorem stein_deriv_increment_bound {a ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |deriv (normalSteinSol (steinSmoothing a ε)) (x + y) -
      deriv (normalSteinSol (steinSmoothing a ε)) x| ≤
      4 * |y| * (1 + |x| + ε⁻¹ * ∫ s in (0 : ℝ)..1,
        Set.indicator (Set.Icc a (a + ε)) (fun _ ↦ (1 : ℝ)) (x + s * y)) := by
  let h : ℝ → ℝ := steinSmoothing a ε
  let f : ℝ → ℝ := normalSteinSol h
  have hcont : Continuous h := continuous_steinSmoothing hε
  have h01 : ∀ u, 0 ≤ h u ∧ h u ≤ 1 := fun u ↦
    ⟨steinSmoothing_nonneg hε u, steinSmoothing_le_one hε u⟩
  have hint : Integrable h (gaussianReal 0 1) :=
    integrable_steinSmoothing_of_isProbabilityMeasure hε
  let I : ℝ := ∫ s in (0 : ℝ)..1, Set.indicator (Set.Icc a (a + ε)) (fun _ ↦ (1 : ℝ)) (x + s * y)
  have hI_nn : 0 ≤ I :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  by_cases hy : 1 < |y|
  · have hb1 : |deriv f (x + y)| ≤ 2 := (stein_ode_solution_bounds hcont h01 (x + y)).2.2
    have hb2 : |deriv f x| ≤ 2 := (stein_ode_solution_bounds hcont h01 x).2.2
    have htri : |deriv f (x + y) - deriv f x| ≤ 4 := by
      calc
        |deriv f (x + y) - deriv f x| ≤ |deriv f (x + y)| + |deriv f x| := abs_sub _ _
        _ ≤ 2 + 2 := add_le_add hb1 hb2
        _ = 4 := by norm_num
    have hinner : 1 ≤ 1 + |x| + ε⁻¹ * I := by
      have : 0 ≤ ε⁻¹ * I := mul_nonneg (inv_nonneg.mpr hε.le) hI_nn
      linarith [abs_nonneg x]
    calc
      |deriv f (x + y) - deriv f x| ≤ 4 := htri
      _ ≤ 4 * |y| := by linarith
      _ ≤ 4 * |y| * (1 + |x| + ε⁻¹ * I) := by
        nlinarith [abs_nonneg y]
  · push Not at hy
    have hode_diff : deriv f (x + y) - deriv f x =
        ((x + y) * f (x + y) - x * f x) + (h (x + y) - h x) := by
      rw [deriv_normalSteinSol hcont hint (x + y), deriv_normalSteinSol hcont hint x]
      ring
    have hxf_bound : |(x + y) * f (x + y) - x * f x| ≤ |y| * (2 + 2 * |x| + 2 * |y|) := by
      have hC1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol hcont hint
      have hderiv : ∀ t ∈ Set.uIcc x (x + y),
          HasDerivAt (fun u ↦ u * f u) (f t + t * deriv f t) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
        have h2 : HasDerivAt f (deriv f t) t :=
          (differentiable_normalSteinSol hcont hint t).hasDerivAt
        have hmul := h1.mul h2
        rw [one_mul] at hmul
        exact hmul
      have hint_d : IntervalIntegrable (fun t ↦ f t + t * deriv f t) volume x (x + y) :=
        (hC1.continuous.add (continuous_id.mul (hC1.continuous_deriv le_rfl))).intervalIntegrable
          x (x + y)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_d
      rw [← hftc]
      have hnorm : ‖∫ t in x..(x + y), (f t + t * deriv f t)‖ ≤
          (2 + 2 * |x| + 2 * |y|) * |(x + y) - x| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        have htu : t ∈ Set.uIcc x (x + y) := Set.Ioc_subset_Icc_self ht
        have htabs : |t| ≤ |x| + |y| := by
          rw [Set.mem_uIcc] at htu
          rcases htu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
            constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]
        have hfb := (stein_ode_solution_bounds hcont h01 t).1
        have hdfb := (stein_ode_solution_bounds hcont h01 t).2.2
        rw [Real.norm_eq_abs]
        calc
          |f t + t * deriv f t| ≤ |f t| + |t * deriv f t| := abs_add_le _ _
          _ = |f t| + |t| * |deriv f t| := by rw [abs_mul]
          _ ≤ 2 + (|x| + |y|) * 2 := by
            gcongr
          _ = 2 + 2 * |x| + 2 * |y| := by ring
      rw [Real.norm_eq_abs, add_sub_cancel_left] at hnorm
      linarith
    have hh_bound : |h (x + y) - h x| = ε⁻¹ * |y| * I := abs_steinSmoothing_sub_eq hε x y
    have htri : |deriv f (x + y) - deriv f x| ≤
        |(x + y) * f (x + y) - x * f x| + |h (x + y) - h x| := by
      rw [hode_diff]
      exact abs_add_le _ _
    have hεI_nn : 0 ≤ ε⁻¹ * I := mul_nonneg (inv_nonneg.mpr hε.le) hI_nn
    calc
      |deriv f (x + y) - deriv f x|
        ≤ |(x + y) * f (x + y) - x * f x| + |h (x + y) - h x| := htri
      _ ≤ |y| * (2 + 2 * |x| + 2 * |y|) + ε⁻¹ * |y| * I := by linarith
      _ = |y| * (2 + 2 * |x| + 2 * |y| + ε⁻¹ * I) := by ring
      _ ≤ |y| * (4 + 4 * |x| + 4 * (ε⁻¹ * I)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg y)
        linarith [abs_nonneg x]
      _ = 4 * |y| * (1 + |x| + ε⁻¹ * I) := by ring

/-- Non-vacuity witness instantiating `stein_ode_solution_bounds` and
`stein_deriv_increment_bound` on the canonical piecewise-linear smoothing function
`steinSmoothing 0 1`. -/
theorem stein_ode_solution_witness :
    steinSmoothing 0 1 0 = 1 ∧
    steinSmoothing 0 1 1 = 0 ∧
    (∀ x : ℝ, |normalSteinSol (steinSmoothing 0 1) x| ≤ 2 ∧
      |x * normalSteinSol (steinSmoothing 0 1) x| ≤ 1 ∧
      |deriv (normalSteinSol (steinSmoothing 0 1)) x| ≤ 2) ∧
    (∀ x y : ℝ,
      |deriv (normalSteinSol (steinSmoothing 0 1)) (x + y) -
        deriv (normalSteinSol (steinSmoothing 0 1)) x| ≤
      4 * |y| * (1 + |x| + ∫ s in (0 : ℝ)..1,
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) (x + s * y))) := by
  have hε : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [steinSmoothing_def]
  · simp [steinSmoothing_def]
  · intro x
    exact stein_ode_solution_bounds (continuous_steinSmoothing hε)
      (fun u ↦ ⟨steinSmoothing_nonneg hε u, steinSmoothing_le_one hε u⟩) x
  · intro x y
    simpa using stein_deriv_increment_bound (a := 0) (ε := 1) hε x y

end Papers.arxiv_2602_06234

end
