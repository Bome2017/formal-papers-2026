module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhexiao Lin, Peter J. Bickel, Peng Ding,
   "Introducing the b-value: combining unbiased and biased estimators from a sensitivity
   analysis perspective", arXiv:2602.16310 (v1), https://arxiv.org/abs/2602.16310v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16310.Defs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
import all Papers.arxiv_2602_16310.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.IntermediateValue

/-!
# Univariate Confidence Intervals for Precision-Weighted, Pretest, and Soft-Thresholding Estimators

Exact finite-sample distributions, coverage formulas, and shortest valid CIs (`sec:confidence`).

## Main declarations

- **Precision-weighted CI** (`thm:L_PW`): `pwHalfLength`, `pwCI`, `pwCoverageProb_eq`,
  `sInf_pwCoverageProb_eq`, `isValidCI_pwCI`, `isMonotoneCI_pwCI`, `shortest_pwCI`.
- **Pretest** (`lemma:clt_PT`, `eq:L_PT`, `eq:P_PT`, `thm:L_PT`): `ptRepMap`,
  `hasLaw_ptEstimator_sub`, `identDistrib_ptEstimator_sub`, `ptCoverageProb`,
  `measureReal_ptEstimator_eq`, `ptHalfLength`, `ptCI`, `sInf_ptCoverageProb_ptHalfLength`,
  `ptHalfLength_unique`, `isValidCI_ptCI`, `isMonotoneCI_ptCI`, `shortest_ptCI`.
- **Soft-thresholding** (`lemma:clt_ST`, `eq:L`, `eq:P_ST`, `thm:L_ST`): `stRepMap`,
  `hasLaw_stEstimator_sub`, `identDistrib_stEstimator_sub`, `stCoverageProb`,
  `measureReal_stEstimator_eq`, `hasDerivAt_stCoverageProb_t`, `strictAntiOn_stCoverageProb_Ici`,
  `stHalfLength`, `stCI`, `stCoverageProb_stHalfLength`, `stHalfLength_unique`, `isValidCI_stCI`,
  `isMonotoneCI_stCI`, `shortest_stCI`.

## Source correspondence

Sections 3.1–3.3 (`sec:confidence`) and Appendices B.1–B.3 (`sec:proof_main`) and C.1
(`sec:proof_additional`) of `arXiv:2602.16310v1`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_16310

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

/-! ### Auxiliary Calculus, Gaussian Integral, and Three-Term Coverage Lemmas -/

/-- Absolute bound $|H(L, \mu)| \le 1$ for all $L, \mu \in \mathbb{R}$. -/
theorem abs_foldedNormalProb_le_one (L μ : ℝ) : |foldedNormalProb L μ| ≤ 1 := by
  rw [foldedNormalProb_def, abs_le]
  exact ⟨by linarith [stdNormalCdf_pos (L - μ), stdNormalCdf_lt_one (-L - μ)],
    by linarith [stdNormalCdf_lt_one (L - μ), stdNormalCdf_pos (-L - μ)]⟩

/-- Integrability of the standard normal density. -/
theorem integrable_stdNormalPdf : Integrable stdNormalPdf :=
  integrable_gaussianPDFReal 0 1

/-- The standard normal density integrates to $1$ over $\mathbb{R}$. -/
theorem integral_stdNormalPdf : ∫ u, stdNormalPdf u = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- The integral of `stdNormalPdf` over `[a, b]` equals `Φ(b) - Φ(a)` for `a ≤ b`. -/
theorem integral_Icc_stdNormalPdf {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Icc a b, stdNormalPdf u = stdNormalCdf b - stdNormalCdf a := by
  have hmeas : (gaussianReal 0 1).real (Icc a b) = stdNormalCdf b - stdNormalCdf a := by
    rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hab
      Ioo_subset_Icc_self Subset.rfl, stdNormalCdf_def, stdNormalCdf_def]
    simp
  rw [← hmeas, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]; rfl

/-- Derivative of `x ↦ ∫ u in Iio x, g u` is `g x` for continuous integrable `g : ℝ → ℝ`. -/
theorem hasDerivAt_setIntegral_Iio {g : ℝ → ℝ} (hcont : Continuous g) (hint : Integrable g)
    (x : ℝ) : HasDerivAt (fun t ↦ ∫ u in Iio t, g u) (g x) x := by
  have hadd : ∀ {a b : ℝ}, a ≤ b →
      ∫ u in Iio b, g u = (∫ u in Iio a, g u) + ∫ u in Ico a b, g u := fun {a b} hab ↦ by
    rw [← Iio_union_Ico_eq_Iio hab, setIntegral_union
      ((Iio_disjoint_Ici le_rfl).mono_right Ico_subset_Ici_self) measurableSet_Ico
      hint.integrableOn hint.integrableOn]
  have hsplit : ∀ t : ℝ,
      ∫ u in Iio t, g u = (∫ u in Iio (0 : ℝ), g u) + ∫ u in (0 : ℝ)..t, g u := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [hadd ht, intervalIntegral.integral_of_le ht, integral_Ico_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
    · have h0 := hadd ht
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
        integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]; linarith
  rw [show (fun t ↦ ∫ u in Iio t, g u) =
      fun t ↦ (∫ u in Iio (0 : ℝ), g u) + ∫ u in (0 : ℝ)..t, g u from funext hsplit]
  simpa using (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt).const_add
    (∫ u in Iio (0 : ℝ), g u)

/-- Derivative of `x ↦ ∫ u in Ioi x, g u` is `-g x` for continuous integrable `g : ℝ → ℝ`. -/
theorem hasDerivAt_setIntegral_Ioi {g : ℝ → ℝ} (hcont : Continuous g) (hint : Integrable g)
    (x : ℝ) : HasDerivAt (fun t ↦ ∫ u in Ioi t, g u) (-g x) x := by
  have hsplit : ∀ t : ℝ, ∫ u in Ioi t, g u = (∫ u, g u) - ∫ u in Iio t, g u := fun t ↦ by
    have htot : ∫ u, g u = (∫ u in Iio t, g u) + ∫ u in Ici t, g u := by
      rw [← setIntegral_univ, ← Iio_union_Ici (a := t),
        setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici
          hint.integrableOn hint.integrableOn]
    rw [integral_Ici_eq_integral_Ioi] at htot; linarith
  rw [show (fun t ↦ ∫ u in Ioi t, g u) = fun t ↦ (∫ u, g u) - ∫ u in Iio t, g u from funext hsplit]
  simpa using (hasDerivAt_setIntegral_Iio hcont hint x).const_sub (∫ u, g u)

private lemma eq_abs_of_even {f : ℝ → ℝ} (h : ∀ x, f (-x) = f x) (x : ℝ) : f |x| = f x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, h]

private lemma integral_Iio_comp_neg (f : ℝ → ℝ) (a : ℝ) :
    ∫ u in Iio a, f u = ∫ u in Ioi (-a), f (-u) := by
  rw [← integral_Iic_eq_integral_Iio, integral_comp_neg_Ioi, neg_neg]

private lemma integral_Ioi_comp_neg (f : ℝ → ℝ) (a : ℝ) :
    ∫ u in Ioi a, f u = ∫ u in Iio (-a), f (-u) := by
  simpa using (integral_Iio_comp_neg (fun u ↦ f (-u)) (-a)).symm

private lemma integrable_foldedNormalProb_mul_pdf {h : ℝ → ℝ} (hh : Measurable h) (L : ℝ) :
    Integrable (fun u ↦ foldedNormalProb L (h u) * stdNormalPdf u) := by
  refine integrable_stdNormalPdf.mono'
    ((((continuous_foldedNormalProb.comp (continuous_const.prodMk continuous_id)).measurable.comp
      hh).mul continuous_stdNormalPdf.measurable).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos u)]
  simpa using mul_le_mul_of_nonneg_right
    (abs_foldedNormalProb_le_one L (h u)) (stdNormalPdf_pos u).le

private lemma integral_split_three {g : ℝ → ℝ} (hg : Integrable g) {a b : ℝ} (hab : a ≤ b) :
    ∫ u, g u = (∫ u in Icc a b, g u) + (∫ u in Iio a, g u) + (∫ u in Ioi b, g u) := by
  have hunion : (Icc a b ∪ Iio a) ∪ Ioi b = univ := by
    ext u; simp only [mem_union, mem_Icc, mem_Iio, mem_Ioi, mem_univ, iff_true]
    exact if h1 : u < a then Or.inl (Or.inr h1)
      else if h2 : b < u then Or.inr h2 else Or.inl (Or.inl ⟨not_lt.mp h1, not_lt.mp h2⟩)
  have hdisj1 : Disjoint (Icc a b) (Iio a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, mem_Iio.mp h2]
  have hdisj2 : Disjoint (Icc a b ∪ Iio a) (Ioi b) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with h1 | h1
    · linarith [h1.2, mem_Ioi.mp h2]
    · linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union hdisj2 measurableSet_Ioi hg.integrableOn hg.integrableOn,
    setIntegral_union hdisj1 measurableSet_Iio hg.integrableOn hg.integrableOn]

private lemma foldedNormalProb_add_tails_eq_one {c : ℝ} (hc : 0 ≤ c) (m : ℝ) :
    foldedNormalProb c m + (∫ u in Iio (-c - m), stdNormalPdf u) +
      (∫ u in Ioi (c - m), stdNormalPdf u) = 1 := by
  rw [show foldedNormalProb c m = ∫ u in Icc (-c - m) (c - m), stdNormalPdf u from
      (integral_Icc_stdNormalPdf (by linarith)).symm,
    ← integral_split_three integrable_stdNormalPdf (by linarith), integral_stdNormalPdf]

private lemma measureReal_abs_add_prod_gaussian {f : ℝ → ℝ} (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real {z : ℝ × ℝ | |z.1 + f z.2| ≤ L} =
      ∫ u, foldedNormalProb L (f u) * stdNormalPdf u := by
  set ν : Measure ℝ := gaussianReal 0 1
  set S : Set (ℝ × ℝ) := {z : ℝ × ℝ | |z.1 + f z.2| ≤ L}
  have hS : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_fst.add (hf.comp measurable_snd)))
      measurable_const
  have hsec : ∀ u : ℝ, ν ((fun x ↦ (x, u)) ⁻¹' S) = ENNReal.ofReal (foldedNormalProb L (f u)) := by
    intro u
    have hmap : ν.map (fun x ↦ x + f u) = gaussianReal (f u) 1 := by
      simpa [ν] using gaussianReal_map_add_const (μ := 0) (v := 1) (f u)
    have hreal : ν.real ((fun x ↦ (x, u)) ⁻¹' S) = foldedNormalProb L (f u) := by
      rw [show (fun x ↦ (x, u)) ⁻¹' S = (fun x ↦ x + f u) ⁻¹' {y : ℝ | |y| ≤ L} from rfl,
        ← map_measureReal_apply (by fun_prop)
          (measurableSet_le continuous_abs.measurable measurable_const),
        hmap, measureReal_abs_le_gaussianReal_one (f u) hL]
    rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hint_fn : Integrable (fun u ↦ foldedNormalProb L (f u)) ν :=
    Integrable.of_bound
      ((continuous_foldedNormalProb.comp (continuous_const.prodMk continuous_id)).measurable.comp
        hf).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
        simpa [Real.norm_eq_abs] using abs_foldedNormalProb_le_one L (f u))
  rw [measureReal_def, Measure.prod_apply_symm hS, lintegral_congr hsec,
    ← ofReal_integral_eq_lintegral_ofReal hint_fn
      (ae_of_all _ fun u ↦ foldedNormalProb_nonneg hL (f u)),
    ENNReal.toReal_ofReal (integral_nonneg fun u ↦ foldedNormalProb_nonneg hL (f u)),
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [smul_eq_mul, mul_comm]; rfl)

private lemma continuous_setIntegral_Iio_foldedNormal {h b : ℝ → ℝ}
    (hh : Continuous h) (hb : Continuous b) :
    Continuous (fun p : ℝ × ℝ ↦
      ∫ u in Iio (b p.2), foldedNormalProb p.1 (h u) * stdNormalPdf u) := by
  rw [show (fun p : ℝ × ℝ ↦ ∫ u in Iio (b p.2), foldedNormalProb p.1 (h u) * stdNormalPdf u) =
      fun p : ℝ × ℝ ↦
        ∫ u, (Iio (b p.2)).indicator (fun u ↦ foldedNormalProb p.1 (h u) * stdNormalPdf u) u
      from funext fun p ↦ (integral_indicator measurableSet_Iio).symm,
    continuous_iff_continuousAt]
  intro p₀
  refine continuousAt_of_dominated (bound := stdNormalPdf)
    (Eventually.of_forall fun p ↦ (((continuous_foldedNormalProb.comp
      (continuous_const.prodMk hh)).mul continuous_stdNormalPdf).measurable.indicator
      measurableSet_Iio).aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ae_of_all _ fun u ↦ by
      by_cases hu : u ∈ Iio (b p.2)
      · rw [indicator_of_mem hu, Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos u)]
        simpa using mul_le_mul_of_nonneg_right
          (abs_foldedNormalProb_le_one p.1 (h u)) (stdNormalPdf_pos u).le
      · rw [indicator_of_notMem hu, norm_zero]; exact (stdNormalPdf_pos u).le)
    integrable_stdNormalPdf ?_
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ b p₀.2 := by
    rw [ae_iff, show {u : ℝ | ¬ u ≠ b p₀.2} = {b p₀.2} by ext u; simp, Real.volume_singleton]
  filter_upwards [hne] with u hu
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hcv : ContinuousAt (fun p : ℝ × ℝ ↦ foldedNormalProb p.1 (h u) * stdNormalPdf u) p₀ :=
      ((continuous_foldedNormalProb.comp (continuous_fst.prodMk continuous_const)).mul
        continuous_const).continuousAt
    refine hcv.congr ?_
    filter_upwards [(isOpen_lt continuous_const (hb.comp continuous_snd)).mem_nhds hlt] with p hp
    rw [indicator_of_mem (show u ∈ Iio (b p.2) from hp)]
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p₀).congr ?_
    filter_upwards [(isOpen_lt (hb.comp continuous_snd) continuous_const).mem_nhds hgt] with p hp
    rw [indicator_of_notMem (not_lt.mpr (show b p.2 < u from hp).le)]

private lemma continuous_setIntegral_Ioi_foldedNormal {h b : ℝ → ℝ}
    (hh : Continuous h) (hb : Continuous b) :
    Continuous (fun p : ℝ × ℝ ↦
      ∫ u in Ioi (b p.2), foldedNormalProb p.1 (h u) * stdNormalPdf u) := by
  rw [show (fun p : ℝ × ℝ ↦ ∫ u in Ioi (b p.2), foldedNormalProb p.1 (h u) * stdNormalPdf u) =
      fun p : ℝ × ℝ ↦ ∫ u in Iio (-b p.2), foldedNormalProb p.1 (h (-u)) * stdNormalPdf u from
    funext fun p ↦ by
      rw [integral_Ioi_comp_neg]
      exact setIntegral_congr_fun measurableSet_Iio fun u _ ↦ by rw [stdNormalPdf_neg]]
  exact continuous_setIntegral_Iio_foldedNormal (hh.comp continuous_neg) hb.neg

private noncomputable def threeTermCov (c a b : ℝ) (h₁ h₂ : ℝ → ℝ) (L t : ℝ) : ℝ :=
  foldedNormalProb c (a * t) * foldedNormalProb L (b * t) +
    (∫ u in Iio (-c - a * t), foldedNormalProb L (h₁ u) * stdNormalPdf u) +
    (∫ u in Ioi (c - a * t), foldedNormalProb L (h₂ u) * stdNormalPdf u)

private lemma threeTermCov_nonneg {c a b L : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (t : ℝ) : 0 ≤ threeTermCov c a b h₁ h₂ L t := by
  unfold threeTermCov
  have h1 := mul_nonneg (foldedNormalProb_nonneg hc (a * t)) (foldedNormalProb_nonneg hL (b * t))
  have h2 : 0 ≤ ∫ u in Iio (-c - a * t), foldedNormalProb L (h₁ u) * stdNormalPdf u :=
    setIntegral_nonneg measurableSet_Iio fun u _ ↦
      mul_nonneg (foldedNormalProb_nonneg hL (h₁ u)) (stdNormalPdf_pos u).le
  have h3 : 0 ≤ ∫ u in Ioi (c - a * t), foldedNormalProb L (h₂ u) * stdNormalPdf u :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦
      mul_nonneg (foldedNormalProb_nonneg hL (h₂ u)) (stdNormalPdf_pos u).le
  linarith

private lemma threeTermCov_lt_one {c a b : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hc : 0 < c) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (L t : ℝ) :
    threeTermCov c a b h₁ h₂ L t < 1 := by
  unfold threeTermCov
  have hHc_pos : 0 < foldedNormalProb c (a * t) := by
    simpa using strictMono_foldedNormalProb_left (a * t) hc
  have h1 : foldedNormalProb c (a * t) * foldedNormalProb L (b * t) <
      foldedNormalProb c (a * t) := by
    simpa using mul_lt_mul_of_pos_left (foldedNormalProb_lt_one L (b * t)) hHc_pos
  have hbd : ∀ (s : Set ℝ) (h : ℝ → ℝ), MeasurableSet s → Continuous h →
      ∫ u in s, foldedNormalProb L (h u) * stdNormalPdf u ≤ ∫ u in s, stdNormalPdf u :=
    fun s h hs hh ↦ setIntegral_mono_on
      (integrable_foldedNormalProb_mul_pdf hh.measurable L).integrableOn
      integrable_stdNormalPdf.integrableOn hs fun u _ ↦ by
        simpa using mul_le_mul_of_nonneg_right
          (foldedNormalProb_lt_one L (h u)).le (stdNormalPdf_pos u).le
  linarith [foldedNormalProb_add_tails_eq_one hc.le (a * t),
    hbd (Iio (-c - a * t)) h₁ measurableSet_Iio hh₁,
    hbd (Ioi (c - a * t)) h₂ measurableSet_Ioi hh₂]

private lemma continuous_threeTermCov (c a b : ℝ) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) :
    Continuous (fun p : ℝ × ℝ ↦ threeTermCov c a b h₁ h₂ p.1 p.2) := by
  unfold threeTermCov
  exact (((continuous_foldedNormalProb.comp
      (continuous_const.prodMk (continuous_const.mul continuous_snd))).mul
    (continuous_foldedNormalProb.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd)))).add
    (continuous_setIntegral_Iio_foldedNormal hh₁ (show Continuous (fun t : ℝ ↦ -c - a * t) by
      fun_prop))).add
    (continuous_setIntegral_Ioi_foldedNormal hh₂ (show Continuous (fun t : ℝ ↦ c - a * t) by
      fun_prop))

private lemma strictMono_threeTermCov_left {c a b : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hc : 0 < c) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (t : ℝ) :
    StrictMono (fun L ↦ threeTermCov c a b h₁ h₂ L t) := by
  intro L₁ L₂ hlt; unfold threeTermCov
  have hHc_pos : 0 < foldedNormalProb c (a * t) := by
    simpa using strictMono_foldedNormalProb_left (a * t) hc
  have h1 := mul_lt_mul_of_pos_left (strictMono_foldedNormalProb_left (b * t) hlt) hHc_pos
  have hmono : ∀ (s : Set ℝ) (h : ℝ → ℝ), MeasurableSet s → Continuous h →
      ∫ u in s, foldedNormalProb L₁ (h u) * stdNormalPdf u ≤
        ∫ u in s, foldedNormalProb L₂ (h u) * stdNormalPdf u := fun s h hs hh ↦
    setIntegral_mono_on (integrable_foldedNormalProb_mul_pdf hh.measurable L₁).integrableOn
      (integrable_foldedNormalProb_mul_pdf hh.measurable L₂).integrableOn hs fun u _ ↦
        mul_le_mul_of_nonneg_right
          ((strictMono_foldedNormalProb_left _).monotone hlt.le) (stdNormalPdf_pos u).le
  linarith [hmono (Iio (-c - a * t)) h₁ measurableSet_Iio hh₁,
    hmono (Ioi (c - a * t)) h₂ measurableSet_Ioi hh₂]

private lemma threeTermCov_neg {c a b : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hodd : ∀ u, h₁ (-u) = -h₂ u) (L t : ℝ) :
    threeTermCov c a b h₁ h₂ L (-t) = threeTermCov c a b h₁ h₂ L t := by
  unfold threeTermCov
  have h1 : foldedNormalProb c (a * -t) * foldedNormalProb L (b * -t) =
      foldedNormalProb c (a * t) * foldedNormalProb L (b * t) := by
    rw [mul_neg, mul_neg, foldedNormalProb_neg, foldedNormalProb_neg]
  have h2 : ∫ u in Iio (-c - a * -t), foldedNormalProb L (h₁ u) * stdNormalPdf u =
      ∫ u in Ioi (c - a * t), foldedNormalProb L (h₂ u) * stdNormalPdf u := by
    rw [integral_Iio_comp_neg, show -(-c - a * -t) = c - a * t by ring]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [hodd u, foldedNormalProb_neg, stdNormalPdf_neg]
  have h3 : ∫ u in Ioi (c - a * -t), foldedNormalProb L (h₂ u) * stdNormalPdf u =
      ∫ u in Iio (-c - a * t), foldedNormalProb L (h₁ u) * stdNormalPdf u := by
    rw [integral_Ioi_comp_neg, show -(c - a * -t) = -c - a * t by ring]
    exact setIntegral_congr_fun measurableSet_Iio fun u _ ↦ by
      have h2' : h₂ (-u) = -h₁ u := by have := hodd (-u); rw [neg_neg] at this; linarith
      rw [h2', foldedNormalProb_neg, stdNormalPdf_neg]
  rw [h1, h2, h3]; ring

private lemma hasLaw_stdPW_diff_centered {τ Δ σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    HasLaw
      (fun p : ℝ × ℝ ↦
        (√(1 + varianceRatio σ₀ σ₁) / σ₀ * (pwEstimator p.1 p.2 σ₀ σ₁ - τ) -
            varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * (Δ / σ₀),
          (p.2 - p.1) / diffStd σ₀ σ₁ -
            √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (bivariateLaw τ Δ σ₀ σ₁) := by
  set γ := varianceRatio σ₀ σ₁
  set m₁ := γ / √(1 + γ) * (Δ / σ₀)
  set m₂ := √(γ / (1 + γ)) * (Δ / σ₀)
  let shift : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x ↦ x - m₁) (fun y ↦ y - m₂)
  have hcomp := (hasLaw_map (show Measurable shift by unfold shift; fun_prop).aemeasurable).comp
    (hasLaw_stdPW_diff_pair (τ := τ) (Δ := Δ) h₀ h₁)
  have hmap : ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)).map shift =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    dsimp only [shift]; rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    congr 1
    · simpa [sub_eq_add_neg] using gaussianReal_map_add_const (μ := m₁) (v := 1) (-m₁)
    · simpa [sub_eq_add_neg] using gaussianReal_map_add_const (μ := m₂) (v := 1) (-m₂)
  rw [hmap] at hcomp; exact hcomp

private lemma mul_div_le_mul_div {x y a b : ℝ} (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x / b * a ≤ y / b * a := by
  calc x / b * a = x * (a / b) := by ring
    _ ≤ y * (a / b) := mul_le_mul_of_nonneg_right hxy (div_nonneg ha hb)
    _ = y / b * a := by ring

private lemma isMonotoneCI_of_sInf_coverage {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀)
    (P : ℝ → ℝ → ℝ) (hzero : ∀ t, P 0 t = 0) (hlt1 : ∀ L t, P L t < 1)
    (hne : ∀ b ζ, 0 ≤ b → 0 < ζ → ζ < 1 →
      {L : ℝ | 0 ≤ L ∧ ∀ t ∈ Icc (-b) b, 1 - ζ ≤ P L t}.Nonempty) :
    IsMonotoneCI (fun b ζ _ _ ↦
      let c := sInf {L : ℝ | 0 ≤ L ∧ ∀ t ∈ Icc (-b) b, 1 - ζ ≤ P L t} /
        √(1 + varianceRatio σ₀ σ₁) * σ₀
      Icc (-c) c) := by
  set γ := varianceRatio σ₀ σ₁
  set half : ℝ → ℝ → ℝ := fun b ζ ↦ sInf {L : ℝ | 0 ≤ L ∧ ∀ t ∈ Icc (-b) b, 1 - ζ ≤ P L t}
  constructor
  · intro _ _ ζ b b' hb hbb'
    have hL : half b ζ ≤ half b' ζ := by
      by_cases hζ0 : ζ ≤ 0
      · have hempty : ∀ r ≥ 0, {L : ℝ | 0 ≤ L ∧ ∀ t ∈ Icc (-r) r, 1 - ζ ≤ P L t} = ∅ := by
          intro r hr; ext L; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro _ hall; linarith [hall 0 ⟨by linarith, hr⟩, hlt1 L 0]
        change sInf {L : ℝ | 0 ≤ L ∧ ∀ t ∈ Icc (-b) b, 1 - ζ ≤ P L t} ≤
          sInf {L : ℝ | 0 ≤ L ∧ ∀ t ∈ Icc (-b') b', 1 - ζ ≤ P L t}
        rw [hempty b hb, hempty b' (hb.trans hbb')]
      · by_cases hζ1 : 1 ≤ ζ
        · have h0 : ∀ r, half r ζ = 0 := fun r ↦ le_antisymm
            (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, fun t _ ↦ by rw [hzero t]; linarith⟩)
            (Real.sInf_nonneg fun _ h ↦ h.1)
          rw [h0 b, h0 b']
        · refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩
            (hne b' ζ (hb.trans hbb') (not_le.mp hζ0) (not_le.mp hζ1))
            fun L ⟨hL0, hall⟩ ↦ ⟨hL0, fun t ht ↦ hall t ⟨by linarith [ht.1], ht.2.trans hbb'⟩⟩
    have hc := mul_div_le_mul_div hL h₀.le (Real.sqrt_nonneg (1 + γ))
    exact Icc_subset_Icc (neg_le_neg hc) hc
  · intro _ _ b ζ ζ' hζ'0 hζ'ζ hζ1
    have hL : half b ζ ≤ half b ζ' := by
      by_cases hb : 0 ≤ b
      · refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (hne b ζ' hb hζ'0 (hζ'ζ.trans_lt hζ1))
          fun L ⟨hL0, hall⟩ ↦ ⟨hL0, fun t ht ↦ by linarith [hall t ht]⟩
      · have h0 : ∀ z, half b z = 0 := fun z ↦ le_antisymm
          (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, fun t ht ↦ by linarith [ht.1, ht.2]⟩)
          (Real.sInf_nonneg fun _ h ↦ h.1)
        rw [h0 ζ, h0 ζ']
    have hc := mul_div_le_mul_div hL h₀.le (Real.sqrt_nonneg (1 + γ))
    exact Icc_subset_Icc (neg_le_neg hc) hc

private lemma isValidCI_symm_iff {τ σ₀ σ₁ b ζ : ℝ} {r : ℝ → ℝ → ℝ} {est : ℝ → ℝ → ℝ} :
    IsValidCI τ σ₀ σ₁ b ζ est (fun b ζ _ _ ↦ Icc (-r b ζ) (r b ζ)) ↔
      1 - ζ ≤ sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
        p = (bivariateLaw τ Δ σ₀ σ₁).real {x : ℝ × ℝ | |est x.1 x.2 - τ| ≤ r b ζ}} := by
  rw [IsValidCI_def]
  have hset : {x : ℝ × ℝ | est x.1 x.2 - τ ∈ Icc (-r b ζ) (r b ζ)} =
      {x : ℝ × ℝ | |est x.1 x.2 - τ| ≤ r b ζ} := Set.ext fun _ ↦ abs_le.symm
  rw [hset]

private lemma shortest_symm_of_strictMono {τ σ₀ σ₁ b ζ c L₀ : ℝ}
    {est : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (hc : 0 ≤ c)
    (hvalid : IsValidCI τ σ₀ σ₁ b ζ est (fun _ _ _ _ ↦ Icc (-c) c))
    (hcov : ∀ L ≥ 0, sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | |est x.1 x.2 - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀}} = g L)
    (hL₀ : g L₀ = 1 - ζ) (hmono : StrictMono g) :
    L₀ / √(1 + varianceRatio σ₀ σ₁) * σ₀ ≤ c := by
  set γ := varianceRatio σ₀ σ₁
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  set L := c * √(1 + γ) / σ₀
  have hL : 0 ≤ L := by positivity
  have hc_eq : c = L / √(1 + γ) * σ₀ := by dsimp only [L]; field_simp
  rw [isValidCI_symm_iff (r := fun _ _ ↦ c), hc_eq, hcov L hL, ← hL₀] at hvalid
  rw [hc_eq]
  exact mul_div_le_mul_div (hmono.le_iff_le.mp hvalid) h₀.le (Real.sqrt_nonneg (1 + γ))

private lemma sInf_eq_of_anti_abs {τ σ₀ σ₁ b L : ℝ} {est : ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    (h₀ : 0 < σ₀) (hb : 0 ≤ b)
    (heq : ∀ Δ : ℝ, (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | |est x.1 x.2 - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀} = P (Δ / σ₀))
    (hanti : ∀ t : ℝ, |t| ≤ b → P b ≤ P t) :
    sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | |est x.1 x.2 - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀}} = P b := by
  have hmem : P b ∈ {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧ p = (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | |est x.1 x.2 - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀}} :=
    ⟨b * σ₀, by rw [mul_div_cancel_right₀ b h₀.ne', abs_of_nonneg hb],
      by rw [heq, mul_div_cancel_right₀ b h₀.ne']⟩
  have hlb : ∀ p ∈ {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧ p = (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | |est x.1 x.2 - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀}}, P b ≤ p := by
    rintro p ⟨Δ, hΔ, rfl⟩; rw [heq]; exact hanti (Δ / σ₀) hΔ
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

private lemma pw_recenter_identity {τ Δ σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (p : ℝ × ℝ) :
    σ₀ / √(1 + varianceRatio σ₀ σ₁) *
      (√(1 + varianceRatio σ₀ σ₁) / σ₀ * (pwEstimator p.1 p.2 σ₀ σ₁ - τ) -
        varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * (Δ / σ₀)) =
      (pwEstimator p.1 p.2 σ₀ σ₁ - τ) - varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * Δ := by
  set γ := varianceRatio σ₀ σ₁
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  have h1γsq : √(1 + γ) ^ 2 = 1 + γ := Real.sq_sqrt (by linarith)
  field_simp; ring_nf; rw [h1γsq]; ring

/-! ### Section 3.1: Precision-Weighted Confidence Interval (`thm:L_PW`) -/

/-- Precision-weighted critical value $\hat{L}_{\rm PW}(b, \zeta, \gamma)$, the $(1 - \zeta)$
quantile of $|N(\frac{\gamma}{\sqrt{1+\gamma}} b, 1)|$ (Theorem `thm:L_PW`). -/
noncomputable def pwHalfLength (b ζ γ : ℝ) : ℝ :=
  (TauCeti.Probability.foldedNormalMeasure (γ / √(1 + γ) * b) 1).quantile (1 - ζ)

theorem pwHalfLength_def (b ζ γ : ℝ) :
    pwHalfLength b ζ γ =
      (TauCeti.Probability.foldedNormalMeasure (γ / √(1 + γ) * b) 1).quantile (1 - ζ) := by rfl

/-- Symmetric centered confidence interval family $\mathcal{I}_{\rm PW}(b, \zeta)$
(Theorem `thm:L_PW`). -/
noncomputable def pwCI (σ₀ σ₁ : ℝ) : ℝ → ℝ → ℝ → ℝ → Set ℝ :=
  fun b ζ _ _ ↦
    let c := pwHalfLength b ζ (varianceRatio σ₀ σ₁) / √(1 + varianceRatio σ₀ σ₁) * σ₀
    Icc (-c) c

theorem pwCI_def (σ₀ σ₁ b ζ t₀ t₁ : ℝ) :
    pwCI σ₀ σ₁ b ζ t₀ t₁ =
      Icc (-(pwHalfLength b ζ (varianceRatio σ₀ σ₁) / √(1 + varianceRatio σ₀ σ₁) * σ₀))
        (pwHalfLength b ζ (varianceRatio σ₀ σ₁) / √(1 + varianceRatio σ₀ σ₁) * σ₀) := by rfl

/-- $\hat{L}_{\rm PW}(b, \zeta, \gamma) > 0$ for $\zeta \in (0, 1)$. -/
theorem pwHalfLength_pos {b ζ γ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    0 < pwHalfLength b ζ γ :=
  TauCeti.Probability.quantile_foldedNormalMeasure_pos one_pos ⟨by linarith, by linarith⟩

/-- $\hat{L}_{\rm PW}$ solves $H(L, \frac{\gamma}{\sqrt{1+\gamma}} b) = 1 - \zeta$
(Theorem `thm:L_PW`). -/
theorem foldedNormalProb_pwHalfLength {b ζ γ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    foldedNormalProb (pwHalfLength b ζ γ) (γ / √(1 + γ) * b) = 1 - ζ := by
  rw [foldedNormalProb_eq_cdf (pwHalfLength_pos hζ0 hζ1).le, pwHalfLength,
    TauCeti.Probability.cdf_quantile_foldedNormalMeasure one_pos ⟨by linarith, by linarith⟩]

/-- Uniqueness of the solution $L$ to $H(L, \frac{\gamma}{\sqrt{1+\gamma}} b) = 1 - \zeta$
(Theorem `thm:L_PW`). -/
theorem pwHalfLength_unique {b ζ γ L : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (heq : foldedNormalProb L (γ / √(1 + γ) * b) = 1 - ζ) : L = pwHalfLength b ζ γ :=
  (strictMono_foldedNormalProb_left _).injective
    (heq.trans (foldedNormalProb_pwHalfLength hζ0 hζ1).symm)

/-- Equivalence characterization of $\hat{L}_{\rm PW}(b, \zeta, \gamma)$ (Theorem `thm:L_PW`). -/
theorem pwHalfLength_eq_iff {b ζ γ L : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    L = pwHalfLength b ζ γ ↔ 0 ≤ L ∧ foldedNormalProb L (γ / √(1 + γ) * b) = 1 - ζ :=
  ⟨by rintro rfl; exact ⟨(pwHalfLength_pos hζ0 hζ1).le, foldedNormalProb_pwHalfLength hζ0 hζ1⟩,
    fun ⟨_, heq⟩ ↦ pwHalfLength_unique hζ0 hζ1 heq⟩

/-- Special case $b = 0$: $\hat{L}_{\rm PW}(0, \zeta, \gamma) = c_{\zeta/2}$ (`sec:simple`). -/
theorem pwHalfLength_zero {ζ γ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    pwHalfLength 0 ζ γ = stdNormalUpperQuantile (ζ / 2) := by
  unfold pwHalfLength
  rw [stdNormalUpperQuantile_def, mul_zero,
    TauCeti.Probability.quantile_foldedNormalMeasure_zero_loc one_pos
      ⟨by linarith, by linarith⟩, one_mul]
  congr 1; ring

/-- $b \mapsto \hat{L}_{\rm PW}(b, \zeta, \gamma)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_pwHalfLength {ζ γ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hγ : 0 < γ) :
    StrictMonoOn (fun b ↦ pwHalfLength b ζ γ) (Ici 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have hcpos : 0 < γ / √(1 + γ) := by positivity
  have hanti := strictAntiOn_foldedNormalProb_Ici (pwHalfLength_pos (b := b₁) (γ := γ) hζ0 hζ1)
    (mul_nonneg hcpos.le hb₁) (mul_nonneg hcpos.le hb₂) (mul_lt_mul_of_pos_left hlt hcpos)
  rw [foldedNormalProb_pwHalfLength hζ0 hζ1,
    ← foldedNormalProb_pwHalfLength (b := b₂) (γ := γ) hζ0 hζ1] at hanti
  exact (strictMono_foldedNormalProb_left _).lt_iff_lt.mp hanti

/-- As $b \to \infty$, $\hat{L}_{\rm PW}(b, \zeta, \gamma) \to \infty$ (`sec:simple`). -/
theorem tendsto_pwHalfLength_atTop {ζ γ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hγ : 0 < γ) :
    Tendsto (fun b ↦ pwHalfLength b ζ γ) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  have hcpos : 0 < γ / √(1 + γ) := by positivity
  rcases eventually_atTop.mp ((tendsto_foldedNormalProb_right_atTop M).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 - ζ by linarith))) with ⟨μ₀, hμ₀⟩
  refine ⟨max 0 (μ₀ / (γ / √(1 + γ))), fun b hb ↦ ?_⟩
  have hlt : foldedNormalProb M (γ / √(1 + γ) * b) <
      foldedNormalProb (pwHalfLength b ζ γ) (γ / √(1 + γ) * b) := by
    rw [foldedNormalProb_pwHalfLength hζ0 hζ1]
    exact hμ₀ _ ((div_le_iff₀' hcpos).mp ((le_max_right _ _).trans hb))
  exact ((strictMono_foldedNormalProb_left _).lt_iff_lt.mp hlt).le

/-- Exact finite-sample coverage probability of a symmetric precision-weighted interval. -/
theorem pwCoverageProb_eq {τ Δ σ₀ σ₁ L : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (hL : 0 ≤ L) :
    (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | |pwEstimator x.1 x.2 σ₀ σ₁ - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀} =
      foldedNormalProb L (varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * (Δ / σ₀)) := by
  set γ := varianceRatio σ₀ σ₁
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hscale : 0 < √(1 + γ) / σ₀ := by positivity
  have hset : {x : ℝ × ℝ | |pwEstimator x.1 x.2 σ₀ σ₁ - τ| ≤ L / √(1 + γ) * σ₀} =
      {x : ℝ × ℝ | |√(1 + γ) / σ₀ * (pwEstimator x.1 x.2 σ₀ σ₁ - τ)| ≤ L} := by
    ext x; simp only [mem_ofPred_eq, abs_mul, abs_of_pos hscale]
    exact ⟨fun hx ↦ (mul_le_mul_of_nonneg_left hx hscale.le).trans_eq (by field_simp), fun hx ↦ by
      have hinv : 0 < σ₀ / √(1 + γ) := by positivity
      calc |pwEstimator x.1 x.2 σ₀ σ₁ - τ|
          = σ₀ / √(1 + γ) * (√(1 + γ) / σ₀ * |pwEstimator x.1 x.2 σ₀ σ₁ - τ|) := by field_simp
        _ ≤ σ₀ / √(1 + γ) * L := mul_le_mul_of_nonneg_left hx hinv.le
        _ = L / √(1 + γ) * σ₀ := by ring⟩
  rw [hset]
  have hfst : HasLaw (fun x : ℝ × ℝ ↦ √(1 + γ) / σ₀ * (pwEstimator x.1 x.2 σ₀ σ₁ - τ))
      (gaussianReal (γ / √(1 + γ) * (Δ / σ₀)) 1) (bivariateLaw τ Δ σ₀ σ₁) := by
    have hcomp := (hasLaw_map measurable_fst.aemeasurable).comp
      (hasLaw_stdPW_diff_pair (τ := τ) (Δ := Δ) h₀ h₁)
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hcomp; exact hcomp
  rw [hfst.measureReal_eq (p := fun y : ℝ ↦ |y| ≤ L)
    (measurableSet_le continuous_abs.measurable measurable_const),
    measureReal_abs_le_gaussianReal_one _ hL]

/-- Worst-case precision-weighted coverage over $|\Delta / \sigma_0| \le b$ (Theorem `thm:L_PW`). -/
theorem sInf_pwCoverageProb_eq {τ σ₀ σ₁ b L : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hb : 0 ≤ b) (hL : 0 ≤ L) :
    sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | |pwEstimator x.1 x.2 σ₀ σ₁ - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀}} =
      foldedNormalProb L (varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * b) := by
  have hγ : 0 < varianceRatio σ₀ σ₁ := varianceRatio_pos h₀ h₁
  have hc : 0 < varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) := by positivity
  refine sInf_eq_of_anti_abs (est := fun t₀ t₁ ↦ pwEstimator t₀ t₁ σ₀ σ₁)
    (P := fun t ↦ foldedNormalProb L (varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * t))
    h₀ hb (fun _ ↦ pwCoverageProb_eq h₀ h₁ hL) fun t ht ↦ ?_
  refine foldedNormalProb_le_of_abs_le hL ?_
  rw [abs_mul, abs_of_pos hc, abs_of_nonneg (mul_nonneg hc.le hb)]
  exact mul_le_mul_of_nonneg_left ht hc.le

/-- Validity of the precision-weighted confidence interval (Theorem `thm:L_PW`). -/
theorem isValidCI_pwCI {τ σ₀ σ₁ b ζ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ pwEstimator t₀ t₁ σ₀ σ₁) (pwCI σ₀ σ₁) := by
  rw [show pwCI σ₀ σ₁ = fun b ζ _ _ ↦
      Icc (-(pwHalfLength b ζ (varianceRatio σ₀ σ₁) / √(1 + varianceRatio σ₀ σ₁) * σ₀))
        (pwHalfLength b ζ (varianceRatio σ₀ σ₁) / √(1 + varianceRatio σ₀ σ₁) * σ₀) from rfl,
    isValidCI_symm_iff, sInf_pwCoverageProb_eq h₀ h₁ hb (pwHalfLength_pos hζ0 hζ1).le,
    foldedNormalProb_pwHalfLength hζ0 hζ1]

/-- Monotonicity of `pwCI` in $(b, \zeta)$ (Assumption `asp:monotonicity`). -/
theorem isMonotoneCI_pwCI {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    IsMonotoneCI (pwCI σ₀ σ₁) := by
  set γ := varianceRatio σ₀ σ₁
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  constructor
  · intro _ _ ζ b b' hb hbb'
    have hL : pwHalfLength b ζ γ ≤ pwHalfLength b' ζ γ := by
      by_cases hζ : 1 - ζ ∈ Ioo (0 : ℝ) 1
      · exact (strictMonoOn_pwHalfLength (by linarith [hζ.2]) (by linarith [hζ.1]) hγ).monotoneOn
          hb (hb.trans hbb') hbb'
      · simp [pwHalfLength, TauCeti.Probability.quantile_foldedNormalMeasure_of_notMem_Ioo hζ]
    have hc := mul_div_le_mul_div hL h₀.le (Real.sqrt_nonneg (1 + γ))
    exact Icc_subset_Icc (neg_le_neg hc) hc
  · intro _ _ b ζ ζ' hζ'0 hζ'ζ hζ1
    have hL : pwHalfLength b ζ γ ≤ pwHalfLength b ζ' γ :=
      (TauCeti.Probability.strictMonoOn_quantile_foldedNormalMeasure one_pos).monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hc := mul_div_le_mul_div hL h₀.le (Real.sqrt_nonneg (1 + γ))
    exact Icc_subset_Icc (neg_le_neg hc) hc

/-- Optimality of `pwCI` among symmetric centered valid CIs (Theorem `thm:L_PW`). -/
theorem shortest_pwCI {τ σ₀ σ₁ b ζ c : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hc : 0 ≤ c)
    (hvalid : IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ pwEstimator t₀ t₁ σ₀ σ₁)
      (fun _ _ _ _ ↦ Icc (-c) c)) :
    pwHalfLength b ζ (varianceRatio σ₀ σ₁) / √(1 + varianceRatio σ₀ σ₁) * σ₀ ≤ c :=
  shortest_symm_of_strictMono h₀ h₁ hc hvalid
    (fun _ hL ↦ sInf_pwCoverageProb_eq h₀ h₁ hb hL)
    (foldedNormalProb_pwHalfLength hζ0 hζ1) (strictMono_foldedNormalProb_left _)

/-! ### Section 3.2: Pretest Distribution and Confidence Interval (`lemma:clt_PT`, `thm:L_PT`) -/

/-- Distributional representation map for $\hat\tau_{\rm PT} - \tau$ (Lemma `lemma:clt_PT`). -/
noncomputable def ptRepMap (Δ σ₀ σ₁ α : ℝ) (z : ℝ × ℝ) : ℝ :=
  σ₀ / √(1 + varianceRatio σ₀ σ₁) * z.1 +
    if |z.2 + √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)| ≤
        stdNormalUpperQuantile (α / 2)
    then varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * Δ
    else -(√(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * σ₀ * z.2)

theorem ptRepMap_def (Δ σ₀ σ₁ α : ℝ) (z : ℝ × ℝ) :
    ptRepMap Δ σ₀ σ₁ α z =
      σ₀ / √(1 + varianceRatio σ₀ σ₁) * z.1 +
        if |z.2 + √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)| ≤
            stdNormalUpperQuantile (α / 2)
        then varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * Δ
        else -(√(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * σ₀ * z.2) := by rfl

private lemma measurable_ptRepMap (Δ σ₀ σ₁ α : ℝ) : Measurable (ptRepMap Δ σ₀ σ₁ α) := by
  unfold ptRepMap
  exact (measurable_const.mul measurable_fst).add (Measurable.ite (measurableSet_le
    (continuous_abs.measurable.comp (measurable_snd.add measurable_const)) measurable_const)
    measurable_const (by fun_prop))

/-- Exact finite-sample distribution of $\hat\tau_{\rm PT} - \tau$ (Lemma `lemma:clt_PT`). -/
theorem hasLaw_ptEstimator_sub {τ Δ σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    HasLaw (fun p : ℝ × ℝ ↦ ptEstimator p.1 p.2 σ₀ σ₁ α - τ)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (ptRepMap Δ σ₀ σ₁ α))
      (bivariateLaw τ Δ σ₀ σ₁) := by
  set γ := varianceRatio σ₀ σ₁
  set σ := diffStd σ₀ σ₁
  have hσ : 0 < σ := diffStd_pos h₀ h₁
  have hcomp := (hasLaw_map (measurable_ptRepMap Δ σ₀ σ₁ α).aemeasurable).comp
    (hasLaw_stdPW_diff_centered (τ := τ) (Δ := Δ) h₀ h₁)
  have heq : (ptRepMap Δ σ₀ σ₁ α ∘ fun p : ℝ × ℝ ↦
      (√(1 + γ) / σ₀ * (pwEstimator p.1 p.2 σ₀ σ₁ - τ) - γ / √(1 + γ) * (Δ / σ₀),
        (p.2 - p.1) / σ - √(γ / (1 + γ)) * (Δ / σ₀))) =
      fun p : ℝ × ℝ ↦ ptEstimator p.1 p.2 σ₀ σ₁ α - τ := by
    funext p; simp only [Function.comp_apply, ptRepMap]
    rw [show (p.2 - p.1) / σ - √(γ / (1 + γ)) * (Δ / σ₀) + √(γ / (1 + γ)) * (Δ / σ₀) =
        (p.2 - p.1) / σ by ring, ptEstimator_eq_pw_sub, pw_recenter_identity h₀ h₁ p]
    have hcond : |(p.2 - p.1) / σ| ≤ stdNormalUpperQuantile (α / 2) ↔
        |p.2 - p.1| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) := by
      rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ, mul_comm]
    by_cases h : |p.2 - p.1| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2)
    · simp only [hcond.mpr h, h, ↓reduceIte]; ring
    · simp only [mt hcond.mp h, h, ↓reduceIte]
      have hsub : -(√(γ / (1 + γ)) * σ₀ * ((p.2 - p.1) / σ - √(γ / (1 + γ)) * (Δ / σ₀))) =
          γ / (1 + γ) * Δ - γ / (1 + γ) * (p.2 - p.1) := by
        rw [← div_diffStd_eq h₀ h₁ Δ, ← weight_mul_diffStd h₀ h₁]
        have : γ / (1 + γ) * σ * ((p.2 - p.1) / σ - Δ / σ) =
            γ / (1 + γ) * (p.2 - p.1) - γ / (1 + γ) * Δ := by field_simp
        linarith
      linarith
  rw [heq] at hcomp; exact hcomp

/-- General probability-space formulation of Lemma `lemma:clt_PT` for independent standard normal
variables $Z_1, Z_2$ on any $(\Omega, P)$. -/
theorem identDistrib_ptEstimator_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z₁ Z₂ : Ω → ℝ} {τ Δ σ₀ σ₁ α : ℝ}
    (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (hind : IndepFun Z₁ Z₂ P)
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P) (hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P) :
    IdentDistrib (fun p : ℝ × ℝ ↦ ptEstimator p.1 p.2 σ₀ σ₁ α - τ)
      (fun ω ↦ ptRepMap Δ σ₀ σ₁ α (Z₁ ω, Z₂ ω)) (bivariateLaw τ Δ σ₀ σ₁) P := by
  have hlawR := (hasLaw_map (measurable_ptRepMap Δ σ₀ σ₁ α).aemeasurable).comp
    ((indepFun_iff_hasLaw_prodMk_prod hZ₁ hZ₂).mp hind)
  exact (hasLaw_ptEstimator_sub (τ := τ) (Δ := Δ) (α := α) h₀ h₁).identDistrib hlawR

/-- Explicit 3-term pretest coverage probability formula `eq:P_PT` (Theorem `thm:L_PT`). -/
noncomputable def ptCoverageProb (γ α L t : ℝ) : ℝ :=
  let c := stdNormalUpperQuantile (α / 2)
  let a := √(γ / (1 + γ))
  foldedNormalProb c (a * t) * foldedNormalProb L (γ / √(1 + γ) * t) +
    (∫ u in Iio (-c - a * t), foldedNormalProb L (-√γ * u) * stdNormalPdf u) +
    (∫ u in Ioi (c - a * t), foldedNormalProb L (-√γ * u) * stdNormalPdf u)

theorem ptCoverageProb_def (γ α L t : ℝ) :
    ptCoverageProb γ α L t =
      foldedNormalProb (stdNormalUpperQuantile (α / 2)) (√(γ / (1 + γ)) * t) *
        foldedNormalProb L (γ / √(1 + γ) * t) +
      (∫ u in Iio (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        foldedNormalProb L (-√γ * u) * stdNormalPdf u) +
      (∫ u in Ioi (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        foldedNormalProb L (-√γ * u) * stdNormalPdf u) := by rfl

/-- Verbatim CDF form of `ptCoverageProb` matching `eq:P_PT` in `Combine.tex:550-552`. -/
theorem ptCoverageProb_eq_cdf (γ α L t : ℝ) :
    ptCoverageProb γ α L t =
      (stdNormalCdf (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t) -
        stdNormalCdf (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t)) *
      (stdNormalCdf (L - γ / √(1 + γ) * t) -
        stdNormalCdf (-L - γ / √(1 + γ) * t)) +
      (∫ u in Iio (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        (stdNormalCdf (L + √γ * u) - stdNormalCdf (-L + √γ * u)) * stdNormalPdf u) +
      (∫ u in Ioi (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        (stdNormalCdf (L + √γ * u) - stdNormalCdf (-L + √γ * u)) * stdNormalPdf u) := by
  simp only [ptCoverageProb, foldedNormalProb_def, neg_mul, sub_neg_eq_add]

private lemma measureReal_threeTerm_of_hasLaw {τ Δ σ₀ σ₁ c L : ℝ} {est : ℝ × ℝ → ℝ}
    {rep : ℝ × ℝ → ℝ} {f h₁ h₂ : ℝ → ℝ} (h₀ : 0 < σ₀) (h₁pos : 0 < σ₁) (hc : 0 < c)
    (hL : 0 ≤ L) (hrep_meas : Measurable rep) (hf_meas : Measurable f)
    (hlaw : HasLaw est (((gaussianReal 0 1).prod (gaussianReal 0 1)).map rep)
      (bivariateLaw τ Δ σ₀ σ₁))
    (hscale_eq : ∀ z : ℝ × ℝ, √(1 + varianceRatio σ₀ σ₁) / σ₀ * rep z = z.1 + f z.2)
    (hmid : ∀ u ∈ Icc (-c - √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀))
        (c - √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)),
      f u = varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * (Δ / σ₀))
    (hlo : ∀ u ∈ Iio (-c - √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)),
      f u = h₁ u)
    (hhi : ∀ u ∈ Ioi (c - √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)),
      f u = h₂ u) :
    (bivariateLaw τ Δ σ₀ σ₁).real
      {p : ℝ × ℝ | |est p| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀} =
      threeTermCov c (√(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)))
        (varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁)) h₁ h₂ L (Δ / σ₀) := by
  set γ := varianceRatio σ₀ σ₁
  set t := Δ / σ₀
  set a := √(γ / (1 + γ))
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁pos
  have hscale : 0 < √(1 + γ) / σ₀ := by positivity
  have hmeas_evt : MeasurableSet {y : ℝ | |y| ≤ L / √(1 + γ) * σ₀} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hlaw.measureReal_eq (p := fun y ↦ |y| ≤ L / √(1 + γ) * σ₀) hmeas_evt,
    map_measureReal_apply hrep_meas hmeas_evt]
  have hpre : rep ⁻¹' {y : ℝ | |y| ≤ L / √(1 + γ) * σ₀} =
      {z : ℝ × ℝ | |z.1 + f z.2| ≤ L} := by
    ext z; simp only [mem_preimage, mem_ofPred_eq]
    rw [← hscale_eq z, abs_mul, abs_of_pos hscale]
    exact ⟨fun h ↦ (mul_le_mul_of_nonneg_left h hscale.le).trans_eq (by field_simp), fun h ↦ by
      have hinv : 0 < σ₀ / √(1 + γ) := by positivity
      calc |rep z| = σ₀ / √(1 + γ) * (√(1 + γ) / σ₀ * |rep z|) := by field_simp
        _ ≤ σ₀ / √(1 + γ) * L := mul_le_mul_of_nonneg_left h hinv.le
        _ = L / √(1 + γ) * σ₀ := by ring⟩
  rw [hpre, measureReal_abs_add_prod_gaussian hf_meas hL,
    integral_split_three (integrable_foldedNormalProb_mul_pdf hf_meas L)
      (by linarith : -c - a * t ≤ c - a * t)]
  have hterm1 : ∫ u in Icc (-c - a * t) (c - a * t), foldedNormalProb L (f u) * stdNormalPdf u =
      foldedNormalProb c (a * t) * foldedNormalProb L (γ / √(1 + γ) * t) := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun u hu ↦ by rw [hmid u hu]),
      integral_const_mul, integral_Icc_stdNormalPdf (by linarith), mul_comm]; rfl
  rw [hterm1, setIntegral_congr_fun measurableSet_Iio (fun u hu ↦ by rw [hlo u hu]),
    setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ by rw [hhi u hu])]; rfl

/-- Exact pretest coverage probability equals `ptCoverageProb γ α L (Δ / σ₀)` (`eq:P_PT`). -/
theorem measureReal_ptEstimator_eq {τ Δ σ₀ σ₁ α L : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 ≤ L) :
    (bivariateLaw τ Δ σ₀ σ₁).real
      {p : ℝ × ℝ | |ptEstimator p.1 p.2 σ₀ σ₁ α - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀} =
      ptCoverageProb (varianceRatio σ₀ σ₁) α L (Δ / σ₀) := by
  set γ := varianceRatio σ₀ σ₁; set t := Δ / σ₀
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ))
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hc : 0 < c := stdNormalUpperQuantile_half_pos hα0 hα1
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  have h1γsq : √(1 + γ) ^ 2 = 1 + γ := Real.sq_sqrt (by linarith)
  let f : ℝ → ℝ := fun u ↦ if |u + a * t| ≤ c then γ / √(1 + γ) * t else -(√γ * u)
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
      (measurable_id.add measurable_const)) measurable_const) measurable_const (by fun_prop)
  refine measureReal_threeTerm_of_hasLaw h₀ h₁ hc hL (measurable_ptRepMap Δ σ₀ σ₁ α) hf_meas
    (hasLaw_ptEstimator_sub h₀ h₁) (fun z ↦ ?_) (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · change √(1 + γ) / σ₀ *
      (σ₀ / √(1 + γ) * z.1 + if |z.2 + a * t| ≤ c then γ / (1 + γ) * Δ else -(a * σ₀ * z.2)) =
      z.1 + f z.2
    dsimp only [f]; split_ifs
    · dsimp only [t]; field_simp; ring_nf; rw [h1γsq]; ring
    · have hprod : √(1 + γ) * a = √γ := by
        dsimp only [a]; rw [Real.sqrt_div hγ.le, mul_div_cancel₀ _ h1γ.ne']
      calc √(1 + γ) / σ₀ * (σ₀ / √(1 + γ) * z.1 + -(a * σ₀ * z.2))
          = z.1 - (√(1 + γ) * a) * z.2 := by field_simp; ring
        _ = z.1 + -(√γ * z.2) := by rw [hprod]; ring
  · have habs : |u + a * t| ≤ c := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [f, habs, ↓reduceIte]; rfl
  · have hnot : ¬ |u + a * t| ≤ c := by rw [abs_le]; push Not; intro _; linarith [mem_Iio.mp hu]
    simp only [f, hnot, ↓reduceIte]; ring
  · have hnot : ¬ |u + a * t| ≤ c := by rw [abs_le]; push Not; intro _; linarith [mem_Ioi.mp hu]
    simp only [f, hnot, ↓reduceIte]; ring

/-- Symmetry of pretest coverage: `ptCoverageProb γ α L (-t) = ptCoverageProb γ α L t`. -/
theorem ptCoverageProb_neg (γ α L t : ℝ) :
    ptCoverageProb γ α L (-t) = ptCoverageProb γ α L t :=
  threeTermCov_neg (fun u ↦ by ring) L t

/-- `ptCoverageProb` vanishes at $L = 0$. -/
@[simp]
theorem ptCoverageProb_zero_left (γ α t : ℝ) : ptCoverageProb γ α 0 t = 0 := by
  simp [ptCoverageProb]

/-- `ptCoverageProb` is nonnegative for $L \ge 0$ and $\alpha \in (0, 1)$. -/
theorem ptCoverageProb_nonneg {γ α L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 ≤ L) (t : ℝ) :
    0 ≤ ptCoverageProb γ α L t :=
  threeTermCov_nonneg (stdNormalUpperQuantile_half_pos hα0 hα1).le hL t

/-- `ptCoverageProb` is strictly less than $1$ for $\alpha \in (0, 1)$. -/
theorem ptCoverageProb_lt_one {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (L t : ℝ) :
    ptCoverageProb γ α L t < 1 :=
  threeTermCov_lt_one (stdNormalUpperQuantile_half_pos hα0 hα1) (by fun_prop) (by fun_prop) L t

/-- Joint continuity of `ptCoverageProb γ α` in $(L, t)$. -/
theorem continuous_ptCoverageProb (γ α : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ ptCoverageProb γ α p.1 p.2) :=
  continuous_threeTermCov _ _ _ (by fun_prop) (by fun_prop)

/-- `L ↦ ptCoverageProb γ α L t` is strictly increasing on `ℝ`. -/
theorem strictMono_ptCoverageProb_left {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    StrictMono (fun L ↦ ptCoverageProb γ α L t) :=
  strictMono_threeTermCov_left (stdNormalUpperQuantile_half_pos hα0 hα1) (by fun_prop)
    (by fun_prop) t

/-- `L ↦ ptCoverageProb γ α L t` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_ptCoverageProb_left {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    StrictMonoOn (fun L ↦ ptCoverageProb γ α L t) (Ici 0) :=
  (strictMono_ptCoverageProb_left hα0 hα1 t).strictMonoOn _

/-- Uniform union-bound lower bound on `ptCoverageProb`:
$\text{ptCoverageProb}\,\gamma\,\alpha\,L\,t \ge H(L, \frac{\gamma}{\sqrt{1+\gamma}} t) +
H(L / \sqrt{1+\gamma}, 0) - 1$. -/
theorem ptCoverageProb_ge_pw_add_unbiased {γ α L : ℝ} (hγ : 0 < γ) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : 0 ≤ L) (t : ℝ) :
    foldedNormalProb L (γ / √(1 + γ) * t) + foldedNormalProb (L / √(1 + γ)) 0 - 1 ≤
      ptCoverageProb γ α L t := by
  set σ₁ : ℝ := 1 / √γ; have hσ₁ : 0 < σ₁ := by positivity
  have hvr : varianceRatio 1 σ₁ = γ := by
    rw [varianceRatio_def]; dsimp only [σ₁]
    rw [one_pow, div_pow, one_pow, Real.sq_sqrt hγ.le, one_div_one_div]
  set μ : Measure (ℝ × ℝ) := bivariateLaw 0 t 1 σ₁
  set r : ℝ := L / √(1 + γ); have hr : 0 ≤ r := by positivity
  set A : Set (ℝ × ℝ) := {p | |pwEstimator p.1 p.2 1 σ₁| ≤ r}
  set B : Set (ℝ × ℝ) := {p | |p.1| ≤ r}
  set C : Set (ℝ × ℝ) := {p | |ptEstimator p.1 p.2 1 σ₁ α| ≤ r}
  have hB_meas : MeasurableSet B :=
    measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const
  have hsub : A ∩ B ⊆ C := by
    rintro ⟨t₀, t₁⟩ ⟨hA, hB⟩; dsimp only [A, B, C, mem_ofPred_eq] at hA hB ⊢
    rw [ptEstimator_def]; split_ifs
    · exact hA
    · simpa using hB
  have hPT : μ.real C = ptCoverageProb γ α L t := by
    simpa [μ, C, r, hvr] using measureReal_ptEstimator_eq (τ := 0) (Δ := t) (σ₀ := 1)
      (σ₁ := σ₁) (α := α) one_pos hσ₁ hα0 hα1 hL
  have hPW : μ.real A = foldedNormalProb L (γ / √(1 + γ) * t) := by
    simpa [μ, A, r, hvr] using
      pwCoverageProb_eq (τ := 0) (Δ := t) (σ₀ := 1) (σ₁ := σ₁) one_pos hσ₁ hL
  have h0 : μ.real B = foldedNormalProb r 0 := by
    rw [show B = Prod.fst ⁻¹' {x : ℝ | |x| ≤ r} from rfl,
      ← map_measureReal_apply measurable_fst
        (measurableSet_le continuous_abs.measurable measurable_const)]
    have hfst : μ.map Prod.fst = gaussianReal 0 1 := by
      have : IsProbabilityMeasure (gaussianReal (0 + t) ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) :=
        instIsProbabilityMeasureGaussianReal _ _
      dsimp only [μ]; rw [bivariateLaw_def, Measure.map_fst_prod, measure_univ, one_smul]
      congr 1; exact NNReal.coe_injective (show (1 : ℝ) ^ 2 = 1 by norm_num)
    rw [hfst, measureReal_abs_le_gaussianReal_one 0 hr]
  have hunion : μ.real (A ∪ B) + μ.real (A ∩ B) = μ.real A + μ.real B :=
    measureReal_union_add_inter hB_meas
  have hle1 : μ.real (A ∪ B) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
  linarith [measureReal_mono (μ := μ) hsub]

/-- Uniform convergence of the worst-case pretest coverage probability to $1$ as $L \to \infty$. -/
theorem tendsto_sInf_ptCoverageProb_atTop {b γ α : ℝ} (hb : 0 ≤ b) (hγ : 0 < γ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun L ↦ sInf ((ptCoverageProb γ α L) '' Icc 0 b)) atTop (𝓝 1) := by
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  have hlow_tend : Tendsto (fun L ↦
      foldedNormalProb L (γ / √(1 + γ) * b) + foldedNormalProb (L / √(1 + γ)) 0 - 1)
      atTop (𝓝 1) := by
    simpa using ((tendsto_foldedNormalProb_left_atTop (γ / √(1 + γ) * b)).add
      ((tendsto_foldedNormalProb_left_atTop 0).comp (Tendsto.atTop_div_const h1γ tendsto_id))).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    refine le_csInf ⟨ptCoverageProb γ α L 0, ⟨0, ⟨le_rfl, hb⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hc : 0 < γ / √(1 + γ) := by positivity
    have hmono : foldedNormalProb L (γ / √(1 + γ) * b) ≤
        foldedNormalProb L (γ / √(1 + γ) * t) := by
      refine foldedNormalProb_le_of_abs_le hL ?_
      rw [abs_of_nonneg (mul_nonneg hc.le ht.1), abs_of_nonneg (mul_nonneg hc.le hb)]
      exact mul_le_mul_of_nonneg_left ht.2 hc.le
    linarith [ptCoverageProb_ge_pw_add_unbiased hγ hα0 hα1 hL t]
  · refine Eventually.of_forall fun L ↦ ?_
    have hbd : BddBelow ((ptCoverageProb γ α L) '' Icc 0 b) :=
      (isCompact_Icc.image
        ((continuous_ptCoverageProb γ α).comp (continuous_const.prodMk continuous_id))).bddBelow
    exact (csInf_le hbd ⟨0, ⟨le_rfl, hb⟩, rfl⟩).trans (ptCoverageProb_lt_one hα0 hα1 L 0).le

/-- Pretest critical value $\hat{L}_{\rm PT}(b, \zeta, \gamma, \alpha)$ (`eq:L_PT`). -/
noncomputable def ptHalfLength (b ζ γ α : ℝ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ t ∈ Icc (-b) b, 1 - ζ ≤ ptCoverageProb γ α L t}

theorem ptHalfLength_def (b ζ γ α : ℝ) :
    ptHalfLength b ζ γ α =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ t ∈ Icc (-b) b, 1 - ζ ≤ ptCoverageProb γ α L t} := by rfl

/-- Symmetric centered confidence interval family $\mathcal{I}_{\rm PT}(b, \zeta)$
(Theorem `thm:L_PT`). -/
noncomputable def ptCI (σ₀ σ₁ α : ℝ) : ℝ → ℝ → ℝ → ℝ → Set ℝ :=
  fun b ζ _ _ ↦
    let c := ptHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀
    Icc (-c) c

theorem ptCI_def (σ₀ σ₁ α b ζ t₀ t₁ : ℝ) :
    ptCI σ₀ σ₁ α b ζ t₀ t₁ =
      Icc (-(ptHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀))
        (ptHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀) := by rfl

private lemma exists_min_ptCoverageProb {b γ α : ℝ} (hb : 0 ≤ b) (L : ℝ) :
    ∃ t₀ ∈ Icc 0 b, ptCoverageProb γ α L t₀ = sInf ((ptCoverageProb γ α L) '' Icc 0 b) ∧
      ∀ t ∈ Icc 0 b, ptCoverageProb γ α L t₀ ≤ ptCoverageProb γ α L t := by
  have hcont : ContinuousOn (fun t ↦ ptCoverageProb γ α L t) (Icc 0 b) :=
    ((continuous_ptCoverageProb γ α).comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb) hcont
  refine ⟨t₀, ht₀, le_antisymm
    (le_csInf ⟨_, ⟨t₀, ht₀, rfl⟩⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin ht)
    (csInf_le ⟨ptCoverageProb γ α L t₀, fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin ht⟩ ⟨t₀, ht₀, rfl⟩),
    fun t ht ↦ hmin ht⟩

private lemma strictMono_sInf_ptCoverageProb {b γ α : ℝ} (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMono (fun L ↦ sInf ((ptCoverageProb γ α L) '' Icc 0 b)) := by
  intro L₁ L₂ hlt
  obtain ⟨t₂, ht₂, hmin₂, _⟩ := exists_min_ptCoverageProb (γ := γ) (α := α) hb L₂
  obtain ⟨t₁, _, _, hle₁⟩ := exists_min_ptCoverageProb (γ := γ) (α := α) hb L₁
  calc sInf ((ptCoverageProb γ α L₁) '' Icc 0 b)
      ≤ ptCoverageProb γ α L₁ t₂ :=
        csInf_le ⟨ptCoverageProb γ α L₁ t₁, fun _ ⟨t, ht, h⟩ ↦ h ▸ hle₁ t ht⟩ ⟨t₂, ht₂, rfl⟩
    _ < ptCoverageProb γ α L₂ t₂ := strictMono_ptCoverageProb_left hα0 hα1 t₂ hlt
    _ = sInf ((ptCoverageProb γ α L₂) '' Icc 0 b) := hmin₂

private lemma continuous_sInf_ptCoverageProb {b γ α : ℝ} (hb : 0 ≤ b) :
    Continuous (fun L ↦ sInf ((ptCoverageProb γ α L) '' Icc 0 b)) := by
  rw [Metric.continuous_iff]; intro L₀ ε hε
  have hcomp : IsCompact (Icc (L₀ - 1) (L₀ + 1) ×ˢ Icc 0 b) := isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous (continuous_ptCoverageProb γ α).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (by positivity)
  refine ⟨min δ 1, lt_min hδpos one_pos, fun L hL ↦ ?_⟩
  have hL_mem : L ∈ Icc (L₀ - 1) (L₀ + 1) := by
    rw [Real.dist_eq, abs_lt] at hL; have := min_le_right δ 1; exact ⟨by linarith, by linarith⟩
  have hclose : ∀ t ∈ Icc 0 b, |ptCoverageProb γ α L t - ptCoverageProb γ α L₀ t| < ε / 2 := by
    intro t ht
    have hdist : dist (L, t) (L₀, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hL.trans_le (min_le_left δ 1)
    simpa [Real.dist_eq] using
      hδ (L, t) ⟨hL_mem, ht⟩ (L₀, t) ⟨⟨by linarith, by linarith⟩, ht⟩ hdist
  obtain ⟨t₁, ht₁, hmin₁, hle₁⟩ := exists_min_ptCoverageProb (γ := γ) (α := α) hb L
  obtain ⟨t₀, ht₀, hmin₀, hle₀⟩ := exists_min_ptCoverageProb (γ := γ) (α := α) hb L₀
  rw [Real.dist_eq, ← hmin₁, ← hmin₀, abs_lt]
  exact ⟨by linarith [hle₀ t₁ ht₁, (abs_lt.mp (hclose t₁ ht₁)).1],
    by linarith [hle₁ t₀ ht₀, (abs_lt.mp (hclose t₀ ht₀)).2]⟩

private lemma sInf_eq_root_of_ivt {g : ℝ → ℝ} {S : Set ℝ} {ζ : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hcont : Continuous g) (hmono : StrictMono g)
    (hg0 : g 0 = 0) (htend : Tendsto g atTop (𝓝 1))
    (hS : ∀ L, L ∈ S ↔ 0 ≤ L ∧ 1 - ζ ≤ g L) : g (sInf S) = 1 - ζ := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (by linarith : 1 - ζ < 1)))
  obtain ⟨Lstar, hLstar_mem, hLstar_eq⟩ := intermediate_value_Icc (le_max_right M 0)
    hcont.continuousOn (by rw [hg0]; exact ⟨by linarith, (hM _ (le_max_left M 0)).le⟩)
  have hSeq : S = Ici Lstar := by
    ext L; rw [hS, mem_Ici]
    exact ⟨fun ⟨_, hge⟩ ↦ hmono.le_iff_le.mp (hLstar_eq.symm ▸ hge),
      fun hle ↦ ⟨hLstar_mem.1.trans hle, hLstar_eq ▸ hmono.monotone hle⟩⟩
  rw [hSeq, csInf_Ici]; exact hLstar_eq

/-- `ptHalfLength` solves $\min_{0 \le t \le b} P_{\rm PT}(L, t) = 1 - \zeta$
(Theorem `thm:L_PT`). -/
theorem sInf_ptCoverageProb_ptHalfLength {b ζ γ α : ℝ} (hb : 0 ≤ b)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hγ : 0 < γ) (hα0 : 0 < α) (hα1 : α < 1) :
    sInf ((ptCoverageProb γ α (ptHalfLength b ζ γ α)) '' Icc 0 b) = 1 - ζ := by
  refine sInf_eq_root_of_ivt hζ0 hζ1 (continuous_sInf_ptCoverageProb hb)
    (strictMono_sInf_ptCoverageProb hb hα0 hα1) ?_
    (tendsto_sInf_ptCoverageProb_atTop hb hγ hα0 hα1) fun L ↦ ?_
  · obtain ⟨_, _, hmin, _⟩ := exists_min_ptCoverageProb (γ := γ) (α := α) hb 0
    rw [← hmin, ptCoverageProb_zero_left]
  · simp only [mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun hall ↦ ?_, fun hge t ht ↦ ?_⟩
    · refine le_csInf ⟨ptCoverageProb γ α L 0, ⟨0, ⟨le_rfl, hb⟩, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩; exact hall t ⟨by linarith [ht.1], ht.2⟩
    · obtain ⟨t₁, _, _, hle₁⟩ := exists_min_ptCoverageProb (γ := γ) (α := α) hb L
      have hpt : sInf ((ptCoverageProb γ α L) '' Icc 0 b) ≤ ptCoverageProb γ α L |t| :=
        csInf_le ⟨ptCoverageProb γ α L t₁, fun _ ⟨s, hs, h⟩ ↦ h ▸ hle₁ s hs⟩
          ⟨|t|, ⟨abs_nonneg t, abs_le.mpr ht⟩, rfl⟩
      rw [eq_abs_of_even (ptCoverageProb_neg γ α L) t] at hpt; linarith

/-- $\hat{L}_{\rm PT}(b, \zeta, \gamma, \alpha) > 0$ (Theorem `thm:L_PT`). -/
theorem ptHalfLength_pos {b ζ γ α : ℝ} (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hγ : 0 < γ) (hα0 : 0 < α) (hα1 : α < 1) : 0 < ptHalfLength b ζ γ α := by
  have h0 : sInf ((ptCoverageProb γ α 0) '' Icc 0 b) = 0 := by
    obtain ⟨_, _, hmin, _⟩ := exists_min_ptCoverageProb (γ := γ) (α := α) hb 0
    rw [← hmin, ptCoverageProb_zero_left]
  have hlt : sInf ((ptCoverageProb γ α 0) '' Icc 0 b) <
      sInf ((ptCoverageProb γ α (ptHalfLength b ζ γ α)) '' Icc 0 b) := by
    rw [h0, sInf_ptCoverageProb_ptHalfLength hb hζ0 hζ1 hγ hα0 hα1]; linarith
  exact (strictMono_sInf_ptCoverageProb hb hα0 hα1).lt_iff_lt.mp hlt

/-- Worst-case pretest coverage at `ptHalfLength` is attained on $[0, b]$ (Theorem `thm:L_PT`). -/
theorem exists_min_ptCoverageProb_ptHalfLength {b ζ γ α : ℝ} (hb : 0 ≤ b)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hγ : 0 < γ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ t₀ ∈ Icc 0 b,
      ptCoverageProb γ α (ptHalfLength b ζ γ α) t₀ = 1 - ζ ∧
      ∀ t ∈ Icc 0 b, 1 - ζ ≤ ptCoverageProb γ α (ptHalfLength b ζ γ α) t := by
  obtain ⟨t₀, ht₀, hmin, hle⟩ := exists_min_ptCoverageProb (γ := γ) (α := α) hb
    (ptHalfLength b ζ γ α)
  rw [sInf_ptCoverageProb_ptHalfLength hb hζ0 hζ1 hγ hα0 hα1] at hmin
  exact ⟨t₀, ht₀, hmin, fun t ht ↦ hmin ▸ hle t ht⟩

/-- Uniqueness of the solution $L$ to $\min_{0 \le t \le b} P_{\rm PT}(L, t) = 1 - \zeta$. -/
theorem ptHalfLength_unique {b ζ γ α L : ℝ} (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hγ : 0 < γ) (hα0 : 0 < α) (hα1 : α < 1)
    (heq : sInf ((ptCoverageProb γ α L) '' Icc 0 b) = 1 - ζ) : L = ptHalfLength b ζ γ α :=
  (strictMono_sInf_ptCoverageProb hb hα0 hα1).injective
    (heq.trans (sInf_ptCoverageProb_ptHalfLength hb hζ0 hζ1 hγ hα0 hα1).symm)

/-- Worst-case pretest coverage over $|\Delta / \sigma_0| \le b$ equals its minimum over
$0 \le t \le b$ (Theorem `thm:L_PT`). -/
theorem sInf_ptCoverageProb_eq {τ σ₀ σ₁ α b L : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 ≤ L) :
    sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | |ptEstimator x.1 x.2 σ₀ σ₁ α - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀}} =
      sInf ((ptCoverageProb (varianceRatio σ₀ σ₁) α L) '' Icc 0 b) := by
  set γ := varianceRatio σ₀ σ₁
  congr 1; ext p; simp only [mem_ofPred_eq, mem_image, mem_Icc]
  constructor
  · rintro ⟨Δ, hΔ, rfl⟩
    rw [measureReal_ptEstimator_eq h₀ h₁ hα0 hα1 hL]
    exact ⟨|Δ / σ₀|, ⟨abs_nonneg _, hΔ⟩, eq_abs_of_even (ptCoverageProb_neg γ α L) _⟩
  · rintro ⟨t, ⟨ht0, htb⟩, rfl⟩
    exact ⟨t * σ₀, by rw [mul_div_cancel_right₀ t h₀.ne', abs_of_nonneg ht0]; exact htb,
      by rw [measureReal_ptEstimator_eq h₀ h₁ hα0 hα1 hL, mul_div_cancel_right₀ t h₀.ne']⟩

/-- Validity of the pretest confidence interval `ptCI` (Theorem `thm:L_PT`). -/
theorem isValidCI_ptCI {τ σ₀ σ₁ α b ζ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ ptEstimator t₀ t₁ σ₀ σ₁ α) (ptCI σ₀ σ₁ α) := by
  have hγ : 0 < varianceRatio σ₀ σ₁ := varianceRatio_pos h₀ h₁
  rw [show ptCI σ₀ σ₁ α = fun b ζ _ _ ↦
      Icc (-(ptHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀))
        (ptHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀) from rfl,
    isValidCI_symm_iff, sInf_ptCoverageProb_eq h₀ h₁ hα0 hα1
      (ptHalfLength_pos hb hζ0 hζ1 hγ hα0 hα1).le,
    sInf_ptCoverageProb_ptHalfLength hb hζ0 hζ1 hγ hα0 hα1]

/-- Monotonicity of `ptCI` in $(b, \zeta)$ (Assumption `asp:monotonicity`). -/
theorem isMonotoneCI_ptCI {σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) : IsMonotoneCI (ptCI σ₀ σ₁ α) := by
  set γ := varianceRatio σ₀ σ₁; have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  refine isMonotoneCI_of_sInf_coverage h₀ (ptCoverageProb γ α)
    (ptCoverageProb_zero_left γ α) (ptCoverageProb_lt_one hα0 hα1) fun b ζ hb hζ0 hζ1 ↦ ?_
  refine ⟨ptHalfLength b ζ γ α, (ptHalfLength_pos hb hζ0 hζ1 hγ hα0 hα1).le, fun t ht ↦ ?_⟩
  obtain ⟨_, _, _, hle⟩ := exists_min_ptCoverageProb_ptHalfLength hb hζ0 hζ1 hγ hα0 hα1
  rw [← eq_abs_of_even (ptCoverageProb_neg γ α _) t]; exact hle |t| ⟨abs_nonneg t, abs_le.mpr ht⟩

/-- Optimality of `ptCI` among symmetric centered valid CIs (Theorem `thm:L_PT`). -/
theorem shortest_ptCI {τ σ₀ σ₁ α b ζ c : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hc : 0 ≤ c)
    (hvalid : IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ ptEstimator t₀ t₁ σ₀ σ₁ α)
      (fun _ _ _ _ ↦ Icc (-c) c)) :
    ptHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀ ≤ c :=
  shortest_symm_of_strictMono h₀ h₁ hc hvalid
    (fun _ hL ↦ sInf_ptCoverageProb_eq h₀ h₁ hα0 hα1 hL)
    (sInf_ptCoverageProb_ptHalfLength hb hζ0 hζ1 (varianceRatio_pos h₀ h₁) hα0 hα1)
    (strictMono_sInf_ptCoverageProb hb hα0 hα1)

/-! ### Section 3.3: Soft-Thresholding Distribution and CI (`lemma:clt_ST`, `thm:L_ST`) -/

/-- Distributional representation map for $\hat\tau_{\rm ST} - \tau$ (Lemma `lemma:clt_ST`). -/
noncomputable def stRepMap (Δ σ₀ σ₁ α : ℝ) (z : ℝ × ℝ) : ℝ :=
  let γ := varianceRatio σ₀ σ₁
  let c := stdNormalUpperQuantile (α / 2)
  let u := z.2 + √(γ / (1 + γ)) * (Δ / σ₀)
  σ₀ / √(1 + γ) * z.1 +
    if |u| ≤ c then γ / (1 + γ) * Δ
    else -(√(γ / (1 + γ)) * σ₀ * (z.2 - c * SignType.sign u))

theorem stRepMap_def (Δ σ₀ σ₁ α : ℝ) (z : ℝ × ℝ) :
    stRepMap Δ σ₀ σ₁ α z =
      σ₀ / √(1 + varianceRatio σ₀ σ₁) * z.1 +
        if |z.2 + √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)| ≤
            stdNormalUpperQuantile (α / 2)
        then varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * Δ
        else -(√(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * σ₀ *
          (z.2 - stdNormalUpperQuantile (α / 2) *
            SignType.sign (z.2 + √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) *
              (Δ / σ₀)))) := by rfl

private lemma measurable_sign_real : Measurable (fun x : ℝ ↦ (SignType.sign x : ℝ)) := by
  rw [show (fun x : ℝ ↦ (SignType.sign x : ℝ)) =
      fun x ↦ if 0 < x then (1 : ℝ) else if x < 0 then (-1 : ℝ) else 0 by
    funext x; rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [sign_neg hx]; simp [hx, not_lt.mpr hx.le]
    · simp
    · rw [sign_pos hx]; simp [hx]]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma measurable_stRepMap (Δ σ₀ σ₁ α : ℝ) : Measurable (stRepMap Δ σ₀ σ₁ α) := by
  unfold stRepMap
  refine (measurable_const.mul measurable_fst).add (Measurable.ite ?_ measurable_const ?_)
  · exact measurableSet_le
      (continuous_abs.measurable.comp (measurable_snd.add measurable_const)) measurable_const
  · exact (measurable_const.mul (measurable_snd.sub (measurable_const.mul
      (measurable_sign_real.comp (measurable_snd.add measurable_const))))).neg

/-- Exact finite-sample distribution of $\hat\tau_{\rm ST} - \tau$ (Lemma `lemma:clt_ST`). -/
theorem hasLaw_stEstimator_sub {τ Δ σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    HasLaw (fun p : ℝ × ℝ ↦ stEstimator p.1 p.2 σ₀ σ₁ α - τ)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (stRepMap Δ σ₀ σ₁ α))
      (bivariateLaw τ Δ σ₀ σ₁) := by
  set γ := varianceRatio σ₀ σ₁; set σ := diffStd σ₀ σ₁; set c := stdNormalUpperQuantile (α / 2)
  have hσ : 0 < σ := diffStd_pos h₀ h₁
  have hcomp := (hasLaw_map (measurable_stRepMap Δ σ₀ σ₁ α).aemeasurable).comp
    (hasLaw_stdPW_diff_centered (τ := τ) (Δ := Δ) h₀ h₁)
  have heq : (stRepMap Δ σ₀ σ₁ α ∘ fun p : ℝ × ℝ ↦
      (√(1 + γ) / σ₀ * (pwEstimator p.1 p.2 σ₀ σ₁ - τ) - γ / √(1 + γ) * (Δ / σ₀),
        (p.2 - p.1) / σ - √(γ / (1 + γ)) * (Δ / σ₀))) =
      fun p : ℝ × ℝ ↦ stEstimator p.1 p.2 σ₀ σ₁ α - τ := by
    funext p; simp only [Function.comp_apply, stRepMap]
    rw [show (p.2 - p.1) / σ - √(γ / (1 + γ)) * (Δ / σ₀) + √(γ / (1 + γ)) * (Δ / σ₀) =
        (p.2 - p.1) / σ by ring, stEstimator_eq_pw_sub, pw_recenter_identity h₀ h₁ p]
    have hcond : |(p.2 - p.1) / σ| ≤ stdNormalUpperQuantile (α / 2) ↔
        |p.2 - p.1| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) := by
      rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ, mul_comm]
    by_cases h : |p.2 - p.1| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2)
    · simp only [hcond.mpr h, h, ↓reduceIte]; ring
    · simp only [mt hcond.mp h, h, ↓reduceIte]
      have hsign : SignType.sign ((p.2 - p.1) / σ) = SignType.sign (p.2 - p.1) := by
        rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr hσ), mul_one]
      rw [hsign]
      have hsub : -(√(γ / (1 + γ)) * σ₀ *
          ((p.2 - p.1) / σ - √(γ / (1 + γ)) * (Δ / σ₀) - c * SignType.sign (p.2 - p.1))) =
          γ / (1 + γ) * Δ - γ / (1 + γ) * (p.2 - p.1 - σ * c * SignType.sign (p.2 - p.1)) := by
        rw [← div_diffStd_eq h₀ h₁ Δ, ← weight_mul_diffStd h₀ h₁]
        have : γ / (1 + γ) * σ * ((p.2 - p.1) / σ - Δ / σ - c * SignType.sign (p.2 - p.1)) =
            γ / (1 + γ) * (p.2 - p.1 - σ * c * SignType.sign (p.2 - p.1)) -
              γ / (1 + γ) * Δ := by field_simp; ring
        linarith
      linarith
  rw [heq] at hcomp; exact hcomp

/-- General probability-space formulation of Lemma `lemma:clt_ST` for independent standard normal
variables $Z_1, Z_2$ on any $(\Omega, P)$. -/
theorem identDistrib_stEstimator_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z₁ Z₂ : Ω → ℝ} {τ Δ σ₀ σ₁ α : ℝ}
    (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (hind : IndepFun Z₁ Z₂ P)
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P) (hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P) :
    IdentDistrib (fun p : ℝ × ℝ ↦ stEstimator p.1 p.2 σ₀ σ₁ α - τ)
      (fun ω ↦ stRepMap Δ σ₀ σ₁ α (Z₁ ω, Z₂ ω)) (bivariateLaw τ Δ σ₀ σ₁) P := by
  have hlawR := (hasLaw_map (measurable_stRepMap Δ σ₀ σ₁ α).aemeasurable).comp
    ((indepFun_iff_hasLaw_prodMk_prod hZ₁ hZ₂).mp hind)
  exact (hasLaw_stEstimator_sub (τ := τ) (Δ := Δ) (α := α) h₀ h₁).identDistrib hlawR

/-- Soft-thresholding coverage probability formula `eq:P_ST` (Theorem `thm:L_ST`). -/
noncomputable def stCoverageProb (γ α L t : ℝ) : ℝ :=
  let c := stdNormalUpperQuantile (α / 2)
  let a := √(γ / (1 + γ))
  foldedNormalProb c (a * t) * foldedNormalProb L (γ / √(1 + γ) * t) +
    (∫ u in Iio (-c - a * t), foldedNormalProb L (-√γ * (u + c)) * stdNormalPdf u) +
    (∫ u in Ioi (c - a * t), foldedNormalProb L (-√γ * (u - c)) * stdNormalPdf u)

theorem stCoverageProb_def (γ α L t : ℝ) :
    stCoverageProb γ α L t =
      foldedNormalProb (stdNormalUpperQuantile (α / 2)) (√(γ / (1 + γ)) * t) *
        foldedNormalProb L (γ / √(1 + γ) * t) +
      (∫ u in Iio (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        foldedNormalProb L (-√γ * (u + stdNormalUpperQuantile (α / 2))) * stdNormalPdf u) +
      (∫ u in Ioi (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        foldedNormalProb L (-√γ * (u - stdNormalUpperQuantile (α / 2))) * stdNormalPdf u) := by
  rfl

/-- Verbatim CDF form of `stCoverageProb` matching `eq:P_ST` in `Combine.tex:590-592`. -/
theorem stCoverageProb_eq_cdf (γ α L t : ℝ) :
    stCoverageProb γ α L t =
      (stdNormalCdf (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t) -
        stdNormalCdf (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t)) *
      (stdNormalCdf (L - γ / √(1 + γ) * t) -
        stdNormalCdf (-L - γ / √(1 + γ) * t)) +
      (∫ u in Iio (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        (stdNormalCdf (L + √γ * (u + stdNormalUpperQuantile (α / 2))) -
          stdNormalCdf (-L + √γ * (u + stdNormalUpperQuantile (α / 2)))) * stdNormalPdf u) +
      (∫ u in Ioi (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        (stdNormalCdf (L + √γ * (u - stdNormalUpperQuantile (α / 2))) -
          stdNormalCdf (-L + √γ * (u - stdNormalUpperQuantile (α / 2)))) * stdNormalPdf u) := by
  simp only [stCoverageProb, foldedNormalProb_def, neg_mul, sub_neg_eq_add]

/-- Exact soft-thresholding coverage probability equals `stCoverageProb γ α L (Δ / σ₀)`. -/
theorem measureReal_stEstimator_eq {τ Δ σ₀ σ₁ α L : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 ≤ L) :
    (bivariateLaw τ Δ σ₀ σ₁).real
      {p : ℝ × ℝ | |stEstimator p.1 p.2 σ₀ σ₁ α - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀} =
      stCoverageProb (varianceRatio σ₀ σ₁) α L (Δ / σ₀) := by
  set γ := varianceRatio σ₀ σ₁; set t := Δ / σ₀
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ))
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hc : 0 < c := stdNormalUpperQuantile_half_pos hα0 hα1
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  have h1γsq : √(1 + γ) ^ 2 = 1 + γ := Real.sq_sqrt (by linarith)
  let f : ℝ → ℝ := fun u ↦
    if |u + a * t| ≤ c then γ / √(1 + γ) * t else -(√γ * (u - c * SignType.sign (u + a * t)))
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
      (measurable_id.add measurable_const)) measurable_const) measurable_const
      (measurable_const.mul (measurable_id.sub (measurable_const.mul
        (measurable_sign_real.comp (measurable_id.add measurable_const))))).neg
  refine measureReal_threeTerm_of_hasLaw h₀ h₁ hc hL (measurable_stRepMap Δ σ₀ σ₁ α) hf_meas
    (hasLaw_stEstimator_sub h₀ h₁) (fun z ↦ ?_) (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · change √(1 + γ) / σ₀ *
      (σ₀ / √(1 + γ) * z.1 +
        if |z.2 + a * t| ≤ c then γ / (1 + γ) * Δ
        else -(a * σ₀ * (z.2 - c * SignType.sign (z.2 + a * t)))) = z.1 + f z.2
    dsimp only [f]; split_ifs
    · dsimp only [t]; field_simp; ring_nf; rw [h1γsq]; ring
    · have hprod : √(1 + γ) * a = √γ := by
        dsimp only [a]; rw [Real.sqrt_div hγ.le, mul_div_cancel₀ _ h1γ.ne']
      set d := z.2 - c * SignType.sign (z.2 + a * t)
      calc √(1 + γ) / σ₀ * (σ₀ / √(1 + γ) * z.1 + -(a * σ₀ * d))
          = z.1 - (√(1 + γ) * a) * d := by field_simp; ring
        _ = z.1 + -(√γ * d) := by rw [hprod]; ring
  · have habs : |u + a * t| ≤ c := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [f, habs, ↓reduceIte]; rfl
  · have hnot : ¬ |u + a * t| ≤ c := by rw [abs_le]; push Not; intro _; linarith [mem_Iio.mp hu]
    have hsign : (SignType.sign (u + a * t) : ℝ) = -1 := by
      rw [sign_neg (by linarith [mem_Iio.mp hu, hc])]; norm_num
    simp only [f, hnot, ↓reduceIte, hsign]; ring
  · have hnot : ¬ |u + a * t| ≤ c := by rw [abs_le]; push Not; intro _; linarith [mem_Ioi.mp hu]
    have hsign : (SignType.sign (u + a * t) : ℝ) = 1 := by
      rw [sign_pos (by linarith [mem_Ioi.mp hu, hc])]; norm_num
    simp only [f, hnot, ↓reduceIte, hsign]; ring

/-- Symmetry of soft-thresholding coverage: `stCoverageProb γ α L (-t) = stCoverageProb γ α L t`. -/
theorem stCoverageProb_neg (γ α L t : ℝ) :
    stCoverageProb γ α L (-t) = stCoverageProb γ α L t :=
  threeTermCov_neg (fun u ↦ by ring) L t

/-- `stCoverageProb` vanishes at $L = 0$. -/
@[simp]
theorem stCoverageProb_zero_left (γ α t : ℝ) : stCoverageProb γ α 0 t = 0 := by
  simp [stCoverageProb]

/-- `stCoverageProb` is nonnegative for $L \ge 0$ and $\alpha \in (0, 1)$. -/
theorem stCoverageProb_nonneg {γ α L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 ≤ L) (t : ℝ) :
    0 ≤ stCoverageProb γ α L t :=
  threeTermCov_nonneg (stdNormalUpperQuantile_half_pos hα0 hα1).le hL t

/-- `stCoverageProb` is strictly less than $1$ for $\alpha \in (0, 1)$. -/
theorem stCoverageProb_lt_one {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (L t : ℝ) :
    stCoverageProb γ α L t < 1 :=
  threeTermCov_lt_one (stdNormalUpperQuantile_half_pos hα0 hα1) (by fun_prop) (by fun_prop) L t

/-- Joint continuity of `stCoverageProb γ α` in $(L, t)$. -/
theorem continuous_stCoverageProb (γ α : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ stCoverageProb γ α p.1 p.2) :=
  continuous_threeTermCov _ _ _ (by fun_prop) (by fun_prop)

/-- `L ↦ stCoverageProb γ α L t` is strictly increasing on `ℝ`. -/
theorem strictMono_stCoverageProb_left {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    StrictMono (fun L ↦ stCoverageProb γ α L t) :=
  strictMono_threeTermCov_left (stdNormalUpperQuantile_half_pos hα0 hα1) (by fun_prop)
    (by fun_prop) t

/-- `L ↦ stCoverageProb γ α L t` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_stCoverageProb_left {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    StrictMonoOn (fun L ↦ stCoverageProb γ α L t) (Ici 0) :=
  (strictMono_stCoverageProb_left hα0 hα1 t).strictMonoOn _

/-- Exact derivative of $t \mapsto \text{stCoverageProb}\,\gamma\,\alpha\,L\,t$: all tail boundary
terms cancel identically with the derivative of the acceptance probability (Theorem `thm:L_ST`). -/
theorem hasDerivAt_stCoverageProb_t {γ : ℝ} (hγ : 0 < γ) (α L t : ℝ) :
    HasDerivAt (fun s ↦ stCoverageProb γ α L s)
      (foldedNormalProb (stdNormalUpperQuantile (α / 2)) (√(γ / (1 + γ)) * t) *
        (γ / √(1 + γ)) *
        (stdNormalPdf (L + γ / √(1 + γ) * t) - stdNormalPdf (L - γ / √(1 + γ) * t))) t := by
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ)); set b := γ / √(1 + γ)
  have hsa : √γ * a = b := by
    dsimp only [a, b]; rw [Real.sqrt_div hγ.le, ← mul_div_assoc, Real.mul_self_sqrt hγ.le]
  have hd_at : HasDerivAt (fun s ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  have hd_bt : HasDerivAt (fun s ↦ b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
  have hd_H1 := (hasDerivAt_foldedNormalProb_right c (a * t)).comp t hd_at
  have hd_H2 := (hasDerivAt_foldedNormalProb_right L (b * t)).comp t hd_bt
  let g₁ : ℝ → ℝ := fun u ↦ foldedNormalProb L (-√γ * (u + c)) * stdNormalPdf u
  let g₂ : ℝ → ℝ := fun u ↦ foldedNormalProb L (-√γ * (u - c)) * stdNormalPdf u
  have hd_T2 : HasDerivAt (fun s ↦ ∫ u in Iio (-c - a * s), g₁ u) (g₁ (-c - a * t) * (-a)) t := by
    have hc₁ : Continuous g₁ := (continuous_foldedNormalProb.comp
      (continuous_const.prodMk (by fun_prop))).mul continuous_stdNormalPdf
    simpa [Function.comp_def] using (hasDerivAt_setIntegral_Iio hc₁
      (integrable_foldedNormalProb_mul_pdf (by fun_prop) L) (-c - a * t)).comp t
      (by simpa using hd_at.const_sub (-c) : HasDerivAt (fun s ↦ -c - a * s) (-a) t)
  have hd_T3 : HasDerivAt (fun s ↦ ∫ u in Ioi (c - a * s), g₂ u) ((-g₂ (c - a * t)) * (-a)) t := by
    have hc₂ : Continuous g₂ := (continuous_foldedNormalProb.comp
      (continuous_const.prodMk (by fun_prop))).mul continuous_stdNormalPdf
    simpa [Function.comp_def] using (hasDerivAt_setIntegral_Ioi hc₂
      (integrable_foldedNormalProb_mul_pdf (by fun_prop) L) (c - a * t)).comp t
      (by simpa using hd_at.const_sub c : HasDerivAt (fun s ↦ c - a * s) (-a) t)
  have hd_sum : HasDerivAt (fun s ↦ stCoverageProb γ α L s)
      ((stdNormalPdf (c + a * t) - stdNormalPdf (c - a * t)) * a * foldedNormalProb L (b * t) +
        foldedNormalProb c (a * t) * ((stdNormalPdf (L + b * t) - stdNormalPdf (L - b * t)) * b) +
        g₁ (-c - a * t) * (-a) + (-g₂ (c - a * t)) * (-a)) t := by
    have hfn : (fun s ↦ stCoverageProb γ α L s) =
        (((fun s ↦ foldedNormalProb c (a * s)) * fun s ↦ foldedNormalProb L (b * s)) +
          fun s ↦ ∫ u in Iio (-c - a * s), g₁ u) + fun s ↦ ∫ u in Ioi (c - a * s), g₂ u := rfl
    rw [hfn]; exact ((hd_H1.mul hd_H2).add hd_T2).add hd_T3
  have hg₁ : g₁ (-c - a * t) = foldedNormalProb L (b * t) * stdNormalPdf (c + a * t) := by
    dsimp only [g₁]
    rw [show -√γ * (-c - a * t + c) = b * t by rw [← hsa]; ring,
      show stdNormalPdf (-c - a * t) = stdNormalPdf (c + a * t) by
        rw [← stdNormalPdf_neg]; congr 1; ring]
  have hg₂ : g₂ (c - a * t) = foldedNormalProb L (b * t) * stdNormalPdf (c - a * t) := by
    dsimp only [g₂]; rw [show -√γ * (c - a * t - c) = b * t by rw [← hsa]; ring]
  have heq : (stdNormalPdf (c + a * t) - stdNormalPdf (c - a * t)) * a *
        foldedNormalProb L (b * t) +
      foldedNormalProb c (a * t) * ((stdNormalPdf (L + b * t) - stdNormalPdf (L - b * t)) * b) +
      g₁ (-c - a * t) * (-a) + (-g₂ (c - a * t)) * (-a) =
      foldedNormalProb c (a * t) * b * (stdNormalPdf (L + b * t) - stdNormalPdf (L - b * t)) := by
    rw [hg₁, hg₂]; ring
  rwa [heq] at hd_sum

/-- $t \mapsto \text{stCoverageProb}\,\gamma\,\alpha\,L\,t$ is strictly decreasing on $[0, \infty)$
for $L > 0, \gamma > 0, \alpha \in (0, 1)$ (Theorem `thm:L_ST`). -/
theorem strictAntiOn_stCoverageProb_Ici {γ α L : ℝ} (hγ : 0 < γ)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) :
    StrictAntiOn (stCoverageProb γ α L) (Ici 0) := by
  have hc := stdNormalUpperQuantile_half_pos hα0 hα1
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    ((continuous_stCoverageProb γ α).comp (continuous_const.prodMk continuous_id)).continuousOn ?_
  intro t ht; rw [interior_Ici, mem_Ioi] at ht
  rw [(hasDerivAt_stCoverageProb_t hγ α L t).deriv]
  have hHc : 0 < foldedNormalProb (stdNormalUpperQuantile (α / 2)) (√(γ / (1 + γ)) * t) := by
    simpa using strictMono_foldedNormalProb_left (√(γ / (1 + γ)) * t) hc
  have hb : 0 < γ / √(1 + γ) := by positivity
  have hbt : 0 < γ / √(1 + γ) * t := mul_pos hb ht
  have habs : |L - γ / √(1 + γ) * t| < |L + γ / √(1 + γ) * t| := by
    rw [abs_of_pos (show 0 < L + γ / √(1 + γ) * t by linarith), abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hpdf := stdNormalPdf_lt_of_abs_lt habs
  have hprod := mul_pos hHc hb
  nlinarith

/-- Monotonicity of `stCoverageProb` in $|t|$ (Theorem `thm:L_ST`). -/
theorem stCoverageProb_le_of_abs_le {γ α L t₁ t₂ : ℝ} (hγ : 0 < γ)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 ≤ L) (h : |t₁| ≤ |t₂|) :
    stCoverageProb γ α L t₂ ≤ stCoverageProb γ α L t₁ := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp
  · rw [← eq_abs_of_even (stCoverageProb_neg γ α L) t₁,
      ← eq_abs_of_even (stCoverageProb_neg γ α L) t₂]
    exact (strictAntiOn_stCoverageProb_Ici hγ hα0 hα1 hLpos).antitoneOn
      (abs_nonneg t₁) (abs_nonneg t₂) h

/-- $\text{stCoverageProb}\,\gamma\,\alpha\,L\,t \to 1$ as $L \to \infty$. -/
theorem tendsto_stCoverageProb_left_atTop {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    Tendsto (fun L ↦ stCoverageProb γ α L t) atTop (𝓝 1) := by
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ))
  have hc : 0 < c := stdNormalUpperQuantile_half_pos hα0 hα1
  have h1 : Tendsto (fun L ↦ foldedNormalProb c (a * t) * foldedNormalProb L (γ / √(1 + γ) * t))
      atTop (𝓝 (foldedNormalProb c (a * t))) := by
    simpa using tendsto_const_nhds.mul (tendsto_foldedNormalProb_left_atTop (γ / √(1 + γ) * t))
  have htail : ∀ (s : Set ℝ) (h : ℝ → ℝ), Continuous h →
      Tendsto (fun L ↦ ∫ u in s, foldedNormalProb L (h u) * stdNormalPdf u)
        atTop (𝓝 (∫ u in s, stdNormalPdf u)) := fun s h hh ↦
    tendsto_integral_filter_of_dominated_convergence stdNormalPdf
      (Eventually.of_forall fun L ↦
        (integrable_foldedNormalProb_mul_pdf hh.measurable L).aestronglyMeasurable.restrict)
      (Eventually.of_forall fun L ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos u)]
        simpa using mul_le_mul_of_nonneg_right
          (abs_foldedNormalProb_le_one L (h u)) (stdNormalPdf_pos u).le)
      integrable_stdNormalPdf.integrableOn
      (ae_of_all _ fun u ↦ by
        simpa using (tendsto_foldedNormalProb_left_atTop (h u)).mul_const (stdNormalPdf u))
  rw [← foldedNormalProb_add_tails_eq_one hc.le (a * t)]
  exact (h1.add (htail _ _ (by fun_prop))).add (htail _ _ (by fun_prop))

/-- Soft-thresholding critical value $\hat{L}_{\rm ST}(b, \zeta, \gamma, \alpha)$ (`eq:L`). -/
noncomputable def stHalfLength (b ζ γ α : ℝ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ t ∈ Icc (-b) b, 1 - ζ ≤ stCoverageProb γ α L t}

theorem stHalfLength_def (b ζ γ α : ℝ) :
    stHalfLength b ζ γ α =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ t ∈ Icc (-b) b, 1 - ζ ≤ stCoverageProb γ α L t} := by rfl

/-- Symmetric centered confidence interval family $\mathcal{I}_{\rm ST}(b, \zeta)$
(Theorem `thm:L_ST`). -/
noncomputable def stCI (σ₀ σ₁ α : ℝ) : ℝ → ℝ → ℝ → ℝ → Set ℝ :=
  fun b ζ _ _ ↦
    let c := stHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀
    Icc (-c) c

theorem stCI_def (σ₀ σ₁ α b ζ t₀ t₁ : ℝ) :
    stCI σ₀ σ₁ α b ζ t₀ t₁ =
      Icc (-(stHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀))
        (stHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀) := by rfl

/-- `stHalfLength` solves `stCoverageProb γ α L b = 1 - ζ` (Theorem `thm:L_ST`). -/
theorem stCoverageProb_stHalfLength {b ζ γ α : ℝ} (hb : 0 ≤ b)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hγ : 0 < γ) (hα0 : 0 < α) (hα1 : α < 1) :
    stCoverageProb γ α (stHalfLength b ζ γ α) b = 1 - ζ := by
  refine sInf_eq_root_of_ivt hζ0 hζ1
    ((continuous_stCoverageProb γ α).comp (continuous_id.prodMk continuous_const))
    (strictMono_stCoverageProb_left hα0 hα1 b) (stCoverageProb_zero_left γ α b)
    (tendsto_stCoverageProb_left_atTop hα0 hα1 b) fun L ↦ ?_
  simp only [mem_ofPred_eq]
  exact and_congr_right fun hL ↦ ⟨fun hall ↦ hall b ⟨by linarith, le_rfl⟩, fun hge t ht ↦
    hge.trans (stCoverageProb_le_of_abs_le hγ hα0 hα1 hL
      (by rw [abs_of_nonneg hb]; exact abs_le.mpr ht))⟩

/-- $\hat{L}_{\rm ST}(b, \zeta, \gamma, \alpha) > 0$ (Theorem `thm:L_ST`). -/
theorem stHalfLength_pos {b ζ γ α : ℝ} (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hγ : 0 < γ) (hα0 : 0 < α) (hα1 : α < 1) : 0 < stHalfLength b ζ γ α := by
  have hlt : stCoverageProb γ α 0 b < stCoverageProb γ α (stHalfLength b ζ γ α) b := by
    rw [stCoverageProb_zero_left, stCoverageProb_stHalfLength hb hζ0 hζ1 hγ hα0 hα1]; linarith
  exact (strictMono_stCoverageProb_left hα0 hα1 b).lt_iff_lt.mp hlt

/-- Uniqueness of the solution $L$ to `stCoverageProb γ α L b = 1 - ζ` (Theorem `thm:L_ST`). -/
theorem stHalfLength_unique {b ζ γ α L : ℝ} (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hγ : 0 < γ) (hα0 : 0 < α) (hα1 : α < 1)
    (heq : stCoverageProb γ α L b = 1 - ζ) : L = stHalfLength b ζ γ α :=
  (strictMono_stCoverageProb_left hα0 hα1 b).injective
    (heq.trans (stCoverageProb_stHalfLength hb hζ0 hζ1 hγ hα0 hα1).symm)

/-- Worst-case soft-thresholding coverage over $|\Delta / \sigma_0| \le b$ is attained at
$\Delta / \sigma_0 = b$ (Theorem `thm:L_ST`). -/
theorem sInf_stCoverageProb_eq {τ σ₀ σ₁ α b L : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | |stEstimator x.1 x.2 σ₀ σ₁ α - τ| ≤ L / √(1 + varianceRatio σ₀ σ₁) * σ₀}} =
      stCoverageProb (varianceRatio σ₀ σ₁) α L b :=
  sInf_eq_of_anti_abs (est := fun t₀ t₁ ↦ stEstimator t₀ t₁ σ₀ σ₁ α)
    (P := stCoverageProb (varianceRatio σ₀ σ₁) α L) h₀ hb
    (fun _ ↦ measureReal_stEstimator_eq h₀ h₁ hα0 hα1 hL)
    fun _ ht ↦ stCoverageProb_le_of_abs_le (varianceRatio_pos h₀ h₁) hα0 hα1 hL
      (by rw [abs_of_nonneg hb]; exact ht)

/-- Validity of the soft-thresholding confidence interval `stCI` (Theorem `thm:L_ST`). -/
theorem isValidCI_stCI {τ σ₀ σ₁ α b ζ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ stEstimator t₀ t₁ σ₀ σ₁ α) (stCI σ₀ σ₁ α) := by
  have hγ : 0 < varianceRatio σ₀ σ₁ := varianceRatio_pos h₀ h₁
  rw [show stCI σ₀ σ₁ α = fun b ζ _ _ ↦
      Icc (-(stHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀))
        (stHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀) from rfl,
    isValidCI_symm_iff, sInf_stCoverageProb_eq h₀ h₁ hα0 hα1 hb
      (stHalfLength_pos hb hζ0 hζ1 hγ hα0 hα1).le,
    stCoverageProb_stHalfLength hb hζ0 hζ1 hγ hα0 hα1]

/-- Monotonicity of `stCI` in $(b, \zeta)$ (Assumption `asp:monotonicity`). -/
theorem isMonotoneCI_stCI {σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) : IsMonotoneCI (stCI σ₀ σ₁ α) := by
  set γ := varianceRatio σ₀ σ₁; have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  refine isMonotoneCI_of_sInf_coverage h₀ (stCoverageProb γ α)
    (stCoverageProb_zero_left γ α) (stCoverageProb_lt_one hα0 hα1) fun b ζ hb hζ0 hζ1 ↦ ?_
  have hL0 := (stHalfLength_pos hb hζ0 hζ1 hγ hα0 hα1).le
  refine ⟨stHalfLength b ζ γ α, hL0, fun t ht ↦ ?_⟩
  rw [← stCoverageProb_stHalfLength hb hζ0 hζ1 hγ hα0 hα1]
  exact stCoverageProb_le_of_abs_le hγ hα0 hα1 hL0 (by rw [abs_of_nonneg hb]; exact abs_le.mpr ht)

/-- Optimality of `stCI` among symmetric centered valid CIs (Theorem `thm:L_ST`). -/
theorem shortest_stCI {τ σ₀ σ₁ α b ζ c : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hc : 0 ≤ c)
    (hvalid : IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ stEstimator t₀ t₁ σ₀ σ₁ α)
      (fun _ _ _ _ ↦ Icc (-c) c)) :
    stHalfLength b ζ (varianceRatio σ₀ σ₁) α / √(1 + varianceRatio σ₀ σ₁) * σ₀ ≤ c :=
  shortest_symm_of_strictMono h₀ h₁ hc hvalid
    (fun _ hL ↦ sInf_stCoverageProb_eq h₀ h₁ hα0 hα1 hb hL)
    (stCoverageProb_stHalfLength hb hζ0 hζ1 (varianceRatio_pos h₀ h₁) hα0 hα1)
    (strictMono_stCoverageProb_left hα0 hα1 b)

end Papers.arxiv_2602_16310
