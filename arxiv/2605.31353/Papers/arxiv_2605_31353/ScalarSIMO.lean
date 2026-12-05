module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Geng, Wenyi Zhang, "Sensing with Random
   Signals: The Role of Time Sharing", arXiv:2605.31353 (v1), https://arxiv.org/abs/2605.31353v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ChoquetRepresentation
public import Papers.arxiv_2605_31353.BPSKConvexity
public import Papers.arxiv_2605_31353.BPSKDefs
public import Papers.arxiv_2605_31353.GaussianReduction
public import Papers.arxiv_2605_31353.MLROrdering

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Scalar Rayleigh-BPSK and i.i.d. SIMO-BPSK Frontier Classification (§IV-A–C, Appendix C)

Differentiation under the integral sign for general positive SNR densities `w : ℝ → ℝ`, first and
second derivatives of the single-mode communication--sensing frontier `C_0(D) = R(G^{-1}(D))`,
the marginal communication cost curvature identity
`η'(p) = η(p) (𝔼_{μ_{c,p}}[κ_p(Γ)] - 𝔼_{μ_{s,p}}[κ_p(Γ)])`, the monotone likelihood-ratio
(MLR) concavity/convexity criterion, and the complete regime classifications for scalar
Rayleigh-fading BPSK (Theorem 2) and i.i.d. SIMO-BPSK (Theorem 3) of `arXiv:2605.31353v1`
(*Sensing with Random Signals: The Role of Time Sharing*).

## Main declarations

- `Papers.arxiv_2605_31353.continuousOn_bpskExpectation`,
  `Papers.arxiv_2605_31353.hasDerivAt_bpskExpectation`,
  `Papers.arxiv_2605_31353.hasDerivAt_deriv_bpskExpectation`,
  `Papers.arxiv_2605_31353.deriv_bpskExpectation_neg`,
  `Papers.arxiv_2605_31353.deriv_deriv_bpskExpectation_neg`,
  `Papers.arxiv_2605_31353.strictAntiOn_bpskExpectation`.
- `Papers.arxiv_2605_31353.bpskSingleModeFrontier_comp_self`,
  `Papers.arxiv_2605_31353.hasDerivAt_bpskSingleModeFrontier`,
  `Papers.arxiv_2605_31353.hasDerivAt_deriv_bpskSingleModeFrontier`,
  `Papers.arxiv_2605_31353.deriv_marginalCommCost_eq`,
  `Papers.arxiv_2605_31353.concaveOn_bpskSingleModeFrontier_of_mlr`,
  `Papers.arxiv_2605_31353.strictConcaveOn_bpskSingleModeFrontier_of_mlr`,
  `Papers.arxiv_2605_31353.convexOn_bpskSingleModeFrontier_of_anti_mlr`,
  `Papers.arxiv_2605_31353.strictConvexOn_bpskSingleModeFrontier_of_anti_mlr`.
- `Papers.arxiv_2605_31353.thm_scalar_bpsk_classification`,
  `Papers.arxiv_2605_31353.witness_thm_scalar_bpsk_classification`.
- `Papers.arxiv_2605_31353.thm_simo_bpsk_classification`,
  `Papers.arxiv_2605_31353.witness_thm_simo_bpsk_classification`.

## Source correspondence

`full_v1.tex` (`arXiv:2605.31353v1`):
- §IV-A (L351–529) & Appendix C (L985–1285): integral representations of `R(p)` and `G(p)`,
  frontier derivatives, marginal cost derivative `η'(p)`, and MLR curvature criterion.
- §IV-B (L530–607): Theorem 2 (`thm:scalar_bpsk_classification`).
- §IV-C (L609–684): Theorem 3 (`thm_simo_bpsk_classification`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_31353

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Set

/-! ### 1. Smoothness & Integral Differentiation for General Positive SNR Densities -/

section IntegralDifferentiation

private lemma setIntegral_Ioi_pos_of_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0) volume)
    (hpos : ∀ γ ∈ Ioi (0 : ℝ), 0 < f γ) : 0 < ∫ γ in Ioi (0 : ℝ), f γ := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun γ hγ ↦ (hpos γ hγ).le) hint]
  have hvol : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  exact lt_of_lt_of_le hvol (measure_mono fun γ hγ ↦ (hpos γ hγ).ne')

private lemma setIntegral_Ioi_neg_of_neg {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0) volume)
    (hneg : ∀ γ ∈ Ioi (0 : ℝ), f γ < 0) : ∫ γ in Ioi (0 : ℝ), f γ < 0 := by
  have hpos := setIntegral_Ioi_pos_of_pos hint.neg fun γ hγ ↦ neg_pos.mpr (hneg γ hγ)
  change 0 < ∫ γ in Ioi (0 : ℝ), -f γ at hpos
  rw [integral_neg] at hpos
  linarith

private lemma integrableOn_bpskAWGNMI_mul {w : ℝ → ℝ}
    (hw_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) (hw_int : IntegrableOn w (Ioi 0) volume) (p : ℝ) :
    IntegrableOn (fun γ ↦ bpskAWGNMI p γ * w γ) (Ioi 0) volume := by
  refine hw_int.mono'
    ((measurable_bpskAWGNMI_right p).aestronglyMeasurable.mul hw_int.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun γ hγ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bpskAWGNMI_nonneg p γ),
    abs_of_pos (hw_pos γ hγ)]
  exact mul_le_of_le_one_left (hw_pos γ hγ).le (bpskAWGNMI_le_one p γ)

private lemma integrableOn_deriv_bpskAWGNMI_mul {w : ℝ → ℝ}
    (hw_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) (hw_int : IntegrableOn w (Ioi 0) volume)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun γ ↦ deriv (fun t ↦ bpskAWGNMI t γ) p * w γ) (Ioi 0) volume := by
  set C := 2 * Real.artanh (max |2 * p - 1| |2 * p - 1|) / Real.log 2
  refine (hw_int.const_mul C).mono'
    ((aestronglyMeasurable_deriv_bpskAWGNMI hp).mul hw_int.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun γ hγ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos γ hγ)]
  exact mul_le_mul_of_nonneg_right
    (abs_deriv_bpskAWGNMI_le hp.1 hp.2 ⟨le_rfl, le_rfl⟩ hγ) (hw_pos γ hγ).le

private lemma integrableOn_deriv_deriv_bpskAWGNMI_mul {w : ℝ → ℝ}
    (hw_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) (hw_int : IntegrableOn w (Ioi 0) volume)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun γ ↦ deriv (deriv (fun t ↦ bpskAWGNMI t γ)) p * w γ) (Ioi 0) volume := by
  set C := 4 / ((1 - (max |2 * p - 1| |2 * p - 1|) ^ 2) * Real.log 2)
  refine (hw_int.const_mul C).mono'
    ((aestronglyMeasurable_deriv_deriv_bpskAWGNMI hp).mul hw_int.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun γ hγ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos γ hγ)]
  exact mul_le_mul_of_nonneg_right
    (abs_deriv_deriv_bpskAWGNMI_le hp.1 hp.2 ⟨le_rfl, le_rfl⟩ hγ) (hw_pos γ hγ).le

/-- Continuity of `p ↦ ∫ γ in Ioi 0, bpskAWGNMI p γ * w γ` on `[0, 1]` for any positive integrable
SNR density `w` on `(0, ∞)`. -/
theorem continuousOn_bpskExpectation {w : ℝ → ℝ}
    (hw_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) (hw_int : IntegrableOn w (Ioi 0) volume) :
    ContinuousOn (fun p ↦ ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w γ) (Icc 0 1) := by
  refine continuousOn_of_dominated
    (fun p _ ↦ (integrableOn_bpskAWGNMI_mul hw_pos hw_int p).aestronglyMeasurable)
    (fun p _ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun γ hγ ↦ ?_)
    hw_int (ae_restrict_of_forall_mem measurableSet_Ioi fun γ hγ ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bpskAWGNMI_nonneg p γ),
      abs_of_pos (hw_pos γ hγ)]
    exact mul_le_of_le_one_left (hw_pos γ hγ).le (bpskAWGNMI_le_one p γ)
  · exact (continuousOn_bpskAWGNMI_left hγ.le).mul continuousOn_const

/-- First derivative under the integral sign for `p ↦ ∫ γ in Ioi 0, bpskAWGNMI p γ * w γ` on
`(0, 1)`. -/
theorem hasDerivAt_bpskExpectation {w : ℝ → ℝ}
    (hw_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) (hw_int : IntegrableOn w (Ioi 0) volume)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ ∫ γ in Ioi (0 : ℝ), bpskAWGNMI t γ * w γ)
      (∫ γ in Ioi (0 : ℝ), deriv (fun s ↦ bpskAWGNMI s γ) p * w γ) p := by
  let p₀ := p / 2; let p₁ := (p + 1) / 2
  have hp₀ : 0 < p₀ := half_pos hp.1
  have hp₁ : p₁ < 1 := by dsimp only [p₁]; linarith [hp.2]
  let s := Ioo p₀ p₁
  have hs : s ∈ 𝓝 p := Ioo_mem_nhds (by dsimp only [p₀]; linarith [hp.1])
    (by dsimp only [p₁]; linarith [hp.2])
  set C := 2 * Real.artanh (max |2 * p₀ - 1| |2 * p₁ - 1|) / Real.log 2
  have hmeas : AEStronglyMeasurable (fun γ ↦ deriv (fun s ↦ bpskAWGNMI s γ) p * w γ)
      (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_deriv_bpskAWGNMI hp).mul hw_int.aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t γ ↦ bpskAWGNMI t γ * w γ)
    (F' := fun t γ ↦ deriv (fun s ↦ bpskAWGNMI s γ) t * w γ) hs
    (Eventually.of_forall fun t ↦
      (integrableOn_bpskAWGNMI_mul hw_pos hw_int t).aestronglyMeasurable)
    (integrableOn_bpskAWGNMI_mul hw_pos hw_int p) hmeas ?_ (hw_int.const_mul C) ?_).2
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun γ hγ t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos γ hγ)]
    exact mul_le_mul_of_nonneg_right
      (abs_deriv_bpskAWGNMI_le hp₀ hp₁ ⟨ht.1.le, ht.2.le⟩ hγ) (hw_pos γ hγ).le
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun γ hγ t ht ↦ ?_
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hp₀ ht.1, lt_trans ht.2 hp₁⟩
    have hd := hasDerivAt_bpskAWGNMI ht01 hγ
    exact (hd.congr_deriv hd.deriv.symm).mul_const (w γ)

/-- Second derivative under the integral sign for `p ↦ ∫ γ in Ioi 0, bpskAWGNMI p γ * w γ` on
`(0, 1)`. -/
theorem hasDerivAt_deriv_bpskExpectation {w : ℝ → ℝ}
    (hw_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) (hw_int : IntegrableOn w (Ioi 0) volume)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (fun t ↦ ∫ γ in Ioi (0 : ℝ), bpskAWGNMI t γ * w γ))
      (∫ γ in Ioi (0 : ℝ), deriv (deriv (fun s ↦ bpskAWGNMI s γ)) p * w γ) p := by
  let p₀ := p / 2; let p₁ := (p + 1) / 2
  have hp₀ : 0 < p₀ := half_pos hp.1
  have hp₁ : p₁ < 1 := by dsimp only [p₁]; linarith [hp.2]
  let s := Ioo p₀ p₁
  have hs : s ∈ 𝓝 p := Ioo_mem_nhds (by dsimp only [p₀]; linarith [hp.1])
    (by dsimp only [p₁]; linarith [hp.2])
  set C := 4 / ((1 - (max |2 * p₀ - 1| |2 * p₁ - 1|) ^ 2) * Real.log 2)
  have hmeas : AEStronglyMeasurable (fun γ ↦ deriv (deriv (fun s ↦ bpskAWGNMI s γ)) p * w γ)
      (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_deriv_deriv_bpskAWGNMI hp).mul hw_int.aestronglyMeasurable
  have hint_p : Integrable (fun γ ↦ deriv (fun s ↦ bpskAWGNMI s γ) p * w γ)
      (volume.restrict (Ioi 0)) :=
    integrableOn_deriv_bpskAWGNMI_mul hw_pos hw_int hp
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t γ ↦ deriv (fun s ↦ bpskAWGNMI s γ) t * w γ)
    (F' := fun t γ ↦ deriv (deriv (fun s ↦ bpskAWGNMI s γ)) t * w γ) hs
    (by filter_upwards [hs] with t ht
        exact (integrableOn_deriv_bpskAWGNMI_mul hw_pos hw_int
          ⟨lt_trans hp₀ ht.1, lt_trans ht.2 hp₁⟩).aestronglyMeasurable)
    hint_p hmeas
    (by refine ae_restrict_of_forall_mem measurableSet_Ioi fun γ hγ t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos γ hγ)]
        exact mul_le_mul_of_nonneg_right
          (abs_deriv_deriv_bpskAWGNMI_le hp₀ hp₁ ⟨ht.1.le, ht.2.le⟩ hγ) (hw_pos γ hγ).le)
    (hw_int.const_mul C)
    (by refine ae_restrict_of_forall_mem measurableSet_Ioi fun γ hγ t ht ↦ ?_
        have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hp₀ ht.1, lt_trans ht.2 hp₁⟩
        have hd := hasDerivAt_deriv_bpskAWGNMI ht01 hγ
        exact (hd.congr_deriv hd.deriv.symm).mul_const (w γ))).2
  have hcongr : deriv (fun t ↦ ∫ γ in Ioi (0 : ℝ), bpskAWGNMI t γ * w γ) =ᶠ[𝓝 p]
      fun t ↦ ∫ γ in Ioi (0 : ℝ), deriv (fun s ↦ bpskAWGNMI s γ) t * w γ := by
    filter_upwards [hs] with t ht
    exact (hasDerivAt_bpskExpectation hw_pos hw_int ⟨lt_trans hp₀ ht.1, lt_trans ht.2 hp₁⟩).deriv
  exact hderiv_int.congr_of_eventuallyEq hcongr

/-- Strict negativity of the first derivative of `p ↦ ∫ γ in Ioi 0, bpskAWGNMI p γ * w γ` on
`(1/2, 1)`. -/
theorem deriv_bpskExpectation_neg {w : ℝ → ℝ}
    (hw_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) (hw_int : IntegrableOn w (Ioi 0) volume)
    {p : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    deriv (fun t ↦ ∫ γ in Ioi (0 : ℝ), bpskAWGNMI t γ * w γ) p < 0 := by
  have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  rw [(hasDerivAt_bpskExpectation hw_pos hw_int hp01).deriv]
  exact setIntegral_Ioi_neg_of_neg (integrableOn_deriv_bpskAWGNMI_mul hw_pos hw_int hp01)
    fun γ hγ ↦ mul_neg_of_neg_of_pos (deriv_bpskAWGNMI_neg hp hγ) (hw_pos γ hγ)

/-- Strict negativity of the second derivative of `p ↦ ∫ γ in Ioi 0, bpskAWGNMI p γ * w γ` on
`(0, 1)`. -/
theorem deriv_deriv_bpskExpectation_neg {w : ℝ → ℝ}
    (hw_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) (hw_int : IntegrableOn w (Ioi 0) volume)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (fun t ↦ ∫ γ in Ioi (0 : ℝ), bpskAWGNMI t γ * w γ)) p < 0 := by
  rw [(hasDerivAt_deriv_bpskExpectation hw_pos hw_int hp).deriv]
  exact setIntegral_Ioi_neg_of_neg (integrableOn_deriv_deriv_bpskAWGNMI_mul hw_pos hw_int hp)
    fun γ hγ ↦ mul_neg_of_neg_of_pos (deriv_deriv_bpskAWGNMI_neg hp hγ) (hw_pos γ hγ)

/-- Strict antitone monotonicity of `p ↦ ∫ γ in Ioi 0, bpskAWGNMI p γ * w γ` on `[1/2, 1]`. -/
theorem strictAntiOn_bpskExpectation {w : ℝ → ℝ}
    (hw_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) (hw_int : IntegrableOn w (Ioi 0) volume) :
    StrictAntiOn (fun p ↦ ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w γ) (Icc (1 / 2) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1)
    ((continuousOn_bpskExpectation hw_pos hw_int).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
    fun p hp ↦ deriv_bpskExpectation_neg hw_pos hw_int (by rwa [interior_Icc] at hp)

/-- Integrability of `exponentialPDFReal r` on `(0, ∞)` for `r > 0`. -/
theorem integrableOn_exponentialPDFReal_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (exponentialPDFReal r) (Ioi 0) volume := by
  have h1 : IntegrableOn (gammaPDFReal 1 r) (Ioi 0) volume :=
    (integrable_gammaPDFReal zero_lt_one hr).integrableOn
  refine h1.congr_fun (fun γ hγ ↦ ?_) measurableSet_Ioi
  rw [exponentialPDFReal, gammaPDFReal_of_nonneg (le_of_lt hγ)]

/-- Integrability of `gammaPDFReal (N : ℝ) r` on `(0, ∞)` for `0 < N` and `0 < r`. -/
theorem integrableOn_gammaPDFReal_Ioi {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (gammaPDFReal (N : ℝ) r) (Ioi 0) volume :=
  (integrable_gammaPDFReal (Nat.cast_pos.mpr hN) hr).integrableOn

end IntegralDifferentiation

/-! ### 2. Single-Mode Frontier Derivatives, Marginal Cost, and MLR Curvature Criterion -/

section FrontierAndMLR

private lemma strictMonoOn_image_Icc {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG_cont : ContinuousOn G (Icc a b)) (hG_mono : StrictMonoOn G (Icc a b)) :
    G '' Icc a b = Icc (G a) (G b) := by
  refine subset_antisymm ?_ (intermediate_value_Icc hab hG_cont)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨hG_mono.monotoneOn (left_mem_Icc.mpr hab) hp hp.1,
    hG_mono.monotoneOn hp (right_mem_Icc.mpr hab) hp.2⟩

private lemma strictMonoOn_image_Ioo {G : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hG_cont : ContinuousOn G (Icc a b)) (hG_mono : StrictMonoOn G (Icc a b)) :
    G '' Ioo a b = Ioo (G a) (G b) := by
  refine subset_antisymm ?_ (intermediate_value_Ioo hab.le hG_cont)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨hG_mono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hp) hp.1,
    hG_mono (Ioo_subset_Icc_self hp) (right_mem_Icc.mpr hab.le) hp.2⟩

private lemma invFunOn_leftInv_of_injOn {G : ℝ → ℝ} {s : Set ℝ}
    (hG_inj : Set.InjOn G s) {p : ℝ} (hp : p ∈ s) :
    Function.invFunOn G s (G p) = p := by
  have him : G p ∈ G '' s := ⟨p, hp, rfl⟩
  exact hG_inj (Function.invFunOn_mem him) hp (Function.invFunOn_eq him)

private lemma invFunOn_Icc_mem_and_rightInv {G : ℝ → ℝ} {a b D : ℝ} (hab : a ≤ b)
    (hG_cont : ContinuousOn G (Icc a b)) (hG_mono : StrictMonoOn G (Icc a b))
    (hD : D ∈ Icc (G a) (G b)) :
    Function.invFunOn G (Icc a b) D ∈ Icc a b ∧ G (Function.invFunOn G (Icc a b) D) = D := by
  have him : D ∈ G '' Icc a b := (strictMonoOn_image_Icc hab hG_cont hG_mono).symm ▸ hD
  exact ⟨Function.invFunOn_mem him, Function.invFunOn_eq him⟩

private lemma invFunOn_Ioo_mem {G : ℝ → ℝ} {a b D : ℝ} (hab : a < b)
    (hG_cont : ContinuousOn G (Icc a b)) (hG_mono : StrictMonoOn G (Icc a b))
    (hD : D ∈ Ioo (G a) (G b)) :
    Function.invFunOn G (Icc a b) D ∈ Ioo a b := by
  have him : D ∈ G '' Ioo a b := (strictMonoOn_image_Ioo hab hG_cont hG_mono).symm ▸ hD
  rcases him with ⟨p, hp, rfl⟩
  rwa [invFunOn_leftInv_of_injOn hG_mono.injOn (Ioo_subset_Icc_self hp)]

private lemma strictMonoOn_invFunOn_Icc {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG_cont : ContinuousOn G (Icc a b)) (hG_mono : StrictMonoOn G (Icc a b)) :
    StrictMonoOn (Function.invFunOn G (Icc a b)) (Icc (G a) (G b)) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  obtain ⟨hp₁, hG₁⟩ := invFunOn_Icc_mem_and_rightInv hab hG_cont hG_mono hD₁
  obtain ⟨hp₂, hG₂⟩ := invFunOn_Icc_mem_and_rightInv hab hG_cont hG_mono hD₂
  by_contra hle
  push Not at hle
  have hG_le := hG_mono.monotoneOn hp₂ hp₁ hle
  linarith

private lemma continuousOn_invFunOn_Icc {G : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hG_cont : ContinuousOn G (Icc a b)) (hG_mono : StrictMonoOn G (Icc a b)) :
    ContinuousOn (Function.invFunOn G (Icc a b)) (Icc (G a) (G b)) := by
  set g := Function.invFunOn G (Icc a b)
  have hg_mono := strictMonoOn_invFunOn_Icc hab.le hG_cont hG_mono
  rw [Metric.continuousOn_iff]
  intro D₀ hD₀ ε hε
  obtain ⟨hp₀, hGp₀⟩ := invFunOn_Icc_mem_and_rightInv hab.le hG_cont hG_mono hD₀
  set p₀ := g D₀
  set p₁ := max a (p₀ - ε / 2)
  set p₂ := min b (p₀ + ε / 2)
  have hp₁_mem : p₁ ∈ Icc a b :=
    ⟨le_max_left a _, max_le hab.le (by linarith [hp₀.2])⟩
  have hp₂_mem : p₂ ∈ Icc a b :=
    ⟨le_min hab.le (by linarith [hp₀.1]), min_le_left b _⟩
  let δ₁ := if a < p₀ then D₀ - G p₁ else 1
  let δ₂ := if p₀ < b then G p₂ - D₀ else 1
  have hδ₁ : 0 < δ₁ := by
    dsimp only [δ₁]; split_ifs with ha
    · have hp₁_lt : p₁ < p₀ := max_lt ha (by linarith)
      linarith [hG_mono hp₁_mem hp₀ hp₁_lt]
    · exact zero_lt_one
  have hδ₂ : 0 < δ₂ := by
    dsimp only [δ₂]; split_ifs with hb
    · have hp₀_lt : p₀ < p₂ := lt_min hb (by linarith)
      linarith [hG_mono hp₀ hp₂_mem hp₀_lt]
    · exact zero_lt_one
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun D hD hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  obtain ⟨hpD, hGpD⟩ := invFunOn_Icc_mem_and_rightInv hab.le hG_cont hG_mono hD
  have hlow : p₀ - ε < g D := by
    rcases eq_or_lt_of_le hp₀.1 with ha | ha
    · linarith [hpD.1]
    · have hd1 : -min δ₁ δ₂ < D - D₀ := (abs_lt.mp hdist).1
      have hd1' : D₀ - D < δ₁ := by linarith [min_le_left δ₁ δ₂]
      have hGp₁_lt : G p₁ < D := by
        have hδ₁_eq : δ₁ = D₀ - G p₁ := ite_eq_left_iff.mpr fun hnot ↦ absurd ha hnot
        linarith
      have hp₁_lt_gD : p₁ < g D := by
        rw [← invFunOn_leftInv_of_injOn hG_mono.injOn hp₁_mem]
        exact hg_mono ⟨hG_mono.monotoneOn (left_mem_Icc.mpr hab.le) hp₁_mem hp₁_mem.1,
          hG_mono.monotoneOn hp₁_mem (right_mem_Icc.mpr hab.le) hp₁_mem.2⟩ hD hGp₁_lt
      linarith [le_max_right a (p₀ - ε / 2)]
  have hhigh : g D < p₀ + ε := by
    rcases eq_or_lt_of_le hp₀.2 with hb | hb
    · linarith [hpD.2]
    · have hd2 : D - D₀ < min δ₁ δ₂ := (abs_lt.mp hdist).2
      have hd2' : D - D₀ < δ₂ := lt_of_lt_of_le hd2 (min_le_right δ₁ δ₂)
      have hD_lt_Gp₂ : D < G p₂ := by
        have hδ₂_eq : δ₂ = G p₂ - D₀ := ite_eq_left_iff.mpr fun hnot ↦ absurd hb hnot
        linarith
      have hgD_lt_p₂ : g D < p₂ := by
        rw [← invFunOn_leftInv_of_injOn hG_mono.injOn hp₂_mem]
        exact hg_mono hD ⟨hG_mono.monotoneOn (left_mem_Icc.mpr hab.le) hp₂_mem hp₂_mem.1,
          hG_mono.monotoneOn hp₂_mem (right_mem_Icc.mpr hab.le) hp₂_mem.2⟩ hD_lt_Gp₂
      linarith [min_le_right b (p₀ + ε / 2)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Evaluation of `bpskSingleModeFrontier R G` at `G p` for `p ∈ [1/2, 1]` when `G` is strictly
increasing on `[1/2, 1]`. -/
theorem bpskSingleModeFrontier_comp_self {R G : ℝ → ℝ}
    (hG_mono : StrictMonoOn G (Icc (1 / 2) 1)) {p : ℝ} (hp : p ∈ Icc (1 / 2 : ℝ) 1) :
    bpskSingleModeFrontier R G (G p) = R p := by
  rw [bpskSingleModeFrontier_def, invFunOn_leftInv_of_injOn hG_mono.injOn hp]

/-- First derivative of the single-mode frontier `C_0(D) = R(G^{-1}(D))` at `D = G(p)` for
`p ∈ (1/2, 1)` (eq. (15)): `C_0'(G(p)) = -η(p)`. -/
theorem hasDerivAt_bpskSingleModeFrontier {R G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Icc (1 / 2) 1)) (hG_mono : StrictMonoOn G (Icc (1 / 2) 1))
    {p : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) {R' G' : ℝ}
    (hR_deriv : HasDerivAt R R' p) (hG_deriv : HasDerivAt G G' p) (hG'_pos : 0 < G') :
    HasDerivAt (bpskSingleModeFrontier R G) (-marginalCommCost R G p) (G p) := by
  have hab : (1 / 2 : ℝ) < 1 := by norm_num
  have hp_icc : p ∈ Icc (1 / 2 : ℝ) 1 := Ioo_subset_Icc_self hp
  set g := Function.invFunOn G (Icc (1 / 2) 1)
  have hGp_ioo : G p ∈ Ioo (G (1 / 2)) (G 1) :=
    (strictMonoOn_image_Ioo hab hG_cont hG_mono) ▸ ⟨p, hp, rfl⟩
  have hg_cont : ContinuousAt g (G p) :=
    (continuousOn_invFunOn_Icc hab hG_cont hG_mono).continuousAt
      (Icc_mem_nhds hGp_ioo.1 hGp_ioo.2)
  have hgp : g (G p) = p := invFunOn_leftInv_of_injOn hG_mono.injOn hp_icc
  have hfg : ∀ᶠ D in 𝓝 (G p), G (g D) = D := by
    filter_upwards [Icc_mem_nhds hGp_ioo.1 hGp_ioo.2] with D hD
    exact (invFunOn_Icc_mem_and_rightInv hab.le hG_cont hG_mono hD).2
  have hg_deriv : HasDerivAt g G'⁻¹ (G p) :=
    HasDerivAt.of_local_left_inverse hg_cont (hgp.symm ▸ hG_deriv) hG'_pos.ne' hfg
  have hcomp : HasDerivAt (R ∘ g) (R' * G'⁻¹) (G p) :=
    HasDerivAt.comp_of_eq (G p) hR_deriv hg_deriv hgp.symm
  have heq_f : bpskSingleModeFrontier R G = R ∘ g :=
    funext fun D ↦ bpskSingleModeFrontier_def R G D
  rw [heq_f]
  refine hcomp.congr_deriv ?_
  rw [marginalCommCost_def, hR_deriv.deriv, hG_deriv.deriv, neg_neg, div_eq_mul_inv]

/-- Second derivative of the single-mode frontier `C_0(D) = R(G^{-1}(D))` at `D = G(p)` for
`p ∈ (1/2, 1)` (eq. (16)): `C_0''(G(p)) = -η'(p) / G'(p)`. -/
theorem hasDerivAt_deriv_bpskSingleModeFrontier {R G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Icc (1 / 2) 1)) (hG_mono : StrictMonoOn G (Icc (1 / 2) 1))
    (hR_diff : ∀ q ∈ Ioo (1 / 2 : ℝ) 1, DifferentiableAt ℝ R q)
    (hR2_diff : ∀ q ∈ Ioo (1 / 2 : ℝ) 1, DifferentiableAt ℝ (deriv R) q)
    (hG_diff : ∀ q ∈ Ioo (1 / 2 : ℝ) 1, DifferentiableAt ℝ G q)
    (hG2_diff : ∀ q ∈ Ioo (1 / 2 : ℝ) 1, DifferentiableAt ℝ (deriv G) q)
    (hG'_pos : ∀ q ∈ Ioo (1 / 2 : ℝ) 1, 0 < deriv G q)
    {p : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    HasDerivAt (deriv (bpskSingleModeFrontier R G))
      (-deriv (marginalCommCost R G) p / deriv G p) (G p) := by
  have hab : (1 / 2 : ℝ) < 1 := by norm_num
  have hp_icc : p ∈ Icc (1 / 2 : ℝ) 1 := Ioo_subset_Icc_self hp
  set g := Function.invFunOn G (Icc (1 / 2) 1)
  have hGp_ioo : G p ∈ Ioo (G (1 / 2)) (G 1) :=
    (strictMonoOn_image_Ioo hab hG_cont hG_mono) ▸ ⟨p, hp, rfl⟩
  have hg_cont : ContinuousAt g (G p) :=
    (continuousOn_invFunOn_Icc hab hG_cont hG_mono).continuousAt
      (Icc_mem_nhds hGp_ioo.1 hGp_ioo.2)
  have hgp : g (G p) = p := invFunOn_leftInv_of_injOn hG_mono.injOn hp_icc
  have hfg : ∀ᶠ D in 𝓝 (G p), G (g D) = D := by
    filter_upwards [Icc_mem_nhds hGp_ioo.1 hGp_ioo.2] with D hD
    exact (invFunOn_Icc_mem_and_rightInv hab.le hG_cont hG_mono hD).2
  have hg_deriv : HasDerivAt g (deriv G p)⁻¹ (G p) :=
    HasDerivAt.of_local_left_inverse hg_cont (hgp.symm ▸ (hG_diff p hp).hasDerivAt)
      (hG'_pos p hp).ne' hfg
  have hη_diff : DifferentiableAt ℝ (marginalCommCost R G) p := by
    have heq : marginalCommCost R G = fun t ↦ -(deriv R t / deriv G t) :=
      funext fun t ↦ marginalCommCost_def R G t
    rw [heq]
    exact ((hR2_diff p hp).div (hG2_diff p hp) (hG'_pos p hp).ne').neg
  have hcomp : HasDerivAt ((-marginalCommCost R G) ∘ g)
      (-deriv (marginalCommCost R G) p * (deriv G p)⁻¹) (G p) :=
    HasDerivAt.comp_of_eq (G p) hη_diff.hasDerivAt.neg hg_deriv hgp.symm
  have hcongr : deriv (bpskSingleModeFrontier R G) =ᶠ[𝓝 (G p)] (-marginalCommCost R G) ∘ g := by
    filter_upwards [Ioo_mem_nhds hGp_ioo.1 hGp_ioo.2] with D hD
    have hq : g D ∈ Ioo (1 / 2 : ℝ) 1 := invFunOn_Ioo_mem hab hG_cont hG_mono hD
    have hGq : G (g D) = D :=
      (invFunOn_Icc_mem_and_rightInv hab.le hG_cont hG_mono (Ioo_subset_Icc_self hD)).2
    have hd := hasDerivAt_bpskSingleModeFrontier hG_cont hG_mono hq
      (hR_diff (g D) hq).hasDerivAt (hG_diff (g D) hq).hasDerivAt (hG'_pos (g D) hq)
    rw [hGq] at hd
    exact hd.deriv
  refine (hcomp.congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [div_eq_mul_inv]

/-- Marginal communication cost curvature identity (eq. (19), App. C.3):
`η'(p) = η(p) (𝔼_{μ_{c,p}}[κ_p(Γ)] - 𝔼_{μ_{s,p}}[κ_p(Γ)])`. -/
theorem deriv_marginalCommCost_eq {R G w_c w_s : ℝ → ℝ}
    (hwc_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_c γ) (hwc_int : IntegrableOn w_c (Ioi 0) volume)
    (hws_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_s γ) (hws_int : IntegrableOn w_s (Ioi 0) volume)
    {p : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1)
    (hR_deriv : HasDerivAt R (∫ γ in Ioi (0 : ℝ), deriv (fun s ↦ bpskAWGNMI s γ) p * w_c γ) p)
    (hR2_deriv : HasDerivAt (deriv R)
      (∫ γ in Ioi (0 : ℝ), deriv (deriv (fun s ↦ bpskAWGNMI s γ)) p * w_c γ) p)
    (hG_deriv : HasDerivAt G (-∫ γ in Ioi (0 : ℝ), deriv (fun s ↦ bpskAWGNMI s γ) p * w_s γ) p)
    (hG2_deriv : HasDerivAt (deriv G)
      (-∫ γ in Ioi (0 : ℝ), deriv (deriv (fun s ↦ bpskAWGNMI s γ)) p * w_s γ) p) :
    deriv (marginalCommCost R G) p =
      marginalCommCost R G p * (tiltedKappaMean w_c p - tiltedKappaMean w_s p) := by
  have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hR'_neg : deriv R p < 0 := by
    rw [hR_deriv.deriv]
    exact setIntegral_Ioi_neg_of_neg (integrableOn_deriv_bpskAWGNMI_mul hwc_pos hwc_int hp01)
      fun γ hγ ↦ mul_neg_of_neg_of_pos (deriv_bpskAWGNMI_neg hp hγ) (hwc_pos γ hγ)
  have hG'_pos : 0 < deriv G p := by
    rw [hG_deriv.deriv]
    have hneg := setIntegral_Ioi_neg_of_neg (integrableOn_deriv_bpskAWGNMI_mul hws_pos hws_int hp01)
      fun γ hγ ↦ mul_neg_of_neg_of_pos (deriv_bpskAWGNMI_neg hp hγ) (hws_pos γ hγ)
    linarith
  have hquot : HasDerivAt (marginalCommCost R G)
      (-((deriv (deriv R) p * deriv G p - deriv R p * deriv (deriv G) p) / deriv G p ^ 2)) p := by
    have heq : marginalCommCost R G = fun t ↦ -(deriv R t / deriv G t) :=
      funext fun t ↦ marginalCommCost_def R G t
    rw [heq]
    exact (hR2_deriv.differentiableAt.hasDerivAt.div
      hG2_deriv.differentiableAt.hasDerivAt hG'_pos.ne').neg
  have hkappa_eval : ∀ w : ℝ → ℝ,
      tiltedKappaMean w p =
        (∫ γ in Ioi (0 : ℝ), deriv (deriv (fun s ↦ bpskAWGNMI s γ)) p * w γ) /
          (∫ t in Ioi (0 : ℝ), deriv (fun s ↦ bpskAWGNMI s t) p * w t) := fun w ↦ by
    rw [tiltedKappaMean_def]
    simp_rw [tiltedSNRDensity_def]
    rw [tilted_integral_eq_div]
    have hnum : ∫ γ in Ioi (0 : ℝ),
        bpskCurvatureRatio p γ * (-deriv (fun s ↦ bpskAWGNMI s γ) p * w γ) =
        -(∫ γ in Ioi (0 : ℝ), deriv (deriv (fun s ↦ bpskAWGNMI s γ)) p * w γ) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
      have hd_ne : deriv (fun s ↦ bpskAWGNMI s γ) p ≠ 0 := (deriv_bpskAWGNMI_neg hp hγ).ne
      rw [bpskCurvatureRatio_def]
      field_simp [hd_ne]
    have hden : ∫ t in Ioi (0 : ℝ), -deriv (fun s ↦ bpskAWGNMI s t) p * w t =
        -(∫ t in Ioi (0 : ℝ), deriv (fun s ↦ bpskAWGNMI s t) p * w t) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hnum, hden, neg_div_neg_eq]
  have hkc : tiltedKappaMean w_c p = deriv (deriv R) p / deriv R p := by
    rw [hkappa_eval w_c, hR_deriv.deriv, hR2_deriv.deriv]
  have hks : tiltedKappaMean w_s p = deriv (deriv G) p / deriv G p := by
    rw [hkappa_eval w_s, hG_deriv.deriv, hG2_deriv.deriv, neg_div_neg_eq]
  rw [hquot.deriv, hkc, hks, marginalCommCost_def]
  field_simp [hR'_neg.ne, hG'_pos.ne']

private lemma mlr_tiltedKappaMean_comparison {w_c w_s : ℝ → ℝ}
    (hwc_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_c γ) (hwc_int : IntegrableOn w_c (Ioi 0) volume)
    (hws_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_s γ) (hws_int : IntegrableOn w_s (Ioi 0) volume)
    {p : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    (MonotoneOn (fun γ ↦ w_c γ / w_s γ) (Ioi 0) →
      tiltedKappaMean w_s p ≤ tiltedKappaMean w_c p) ∧
    (StrictMonoOn (fun γ ↦ w_c γ / w_s γ) (Ioi 0) →
      tiltedKappaMean w_s p < tiltedKappaMean w_c p) ∧
    (AntitoneOn (fun γ ↦ w_c γ / w_s γ) (Ioi 0) →
      tiltedKappaMean w_c p ≤ tiltedKappaMean w_s p) ∧
    (StrictAntiOn (fun γ ↦ w_c γ / w_s γ) (Ioi 0) →
      tiltedKappaMean w_c p < tiltedKappaMean w_s p) := by
  have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  set a : ℝ → ℝ := fun γ ↦ -deriv (fun s ↦ bpskAWGNMI s γ) p
  have ha_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < a γ := fun γ hγ ↦
    neg_pos.mpr (deriv_bpskAWGNMI_neg hp hγ)
  have hint_aw : ∀ w : ℝ → ℝ, (∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) → IntegrableOn w (Ioi 0) volume →
      IntegrableOn (fun γ ↦ a γ * w γ) (Ioi 0) volume := fun w hwp hwi ↦ by
    have heq : (fun γ ↦ a γ * w γ) = fun γ ↦ -(deriv (fun s ↦ bpskAWGNMI s γ) p * w γ) :=
      funext fun γ ↦ by dsimp only [a]; ring
    rw [heq]
    exact (integrableOn_deriv_bpskAWGNMI_mul hwp hwi hp01).neg
  have hZ_pos : ∀ w : ℝ → ℝ, (∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) → IntegrableOn w (Ioi 0) volume →
      0 < ∫ t in Ioi (0 : ℝ), a t * w t := fun w hwp hwi ↦
    setIntegral_Ioi_pos_of_pos (hint_aw w hwp hwi) fun γ hγ ↦ mul_pos (ha_pos γ hγ) (hwp γ hγ)
  have hint_φaw : ∀ w : ℝ → ℝ, (∀ γ ∈ Ioi (0 : ℝ), 0 < w γ) → IntegrableOn w (Ioi 0) volume →
      IntegrableOn (fun γ ↦ bpskCurvatureRatio p γ * (a γ * w γ)) (Ioi 0) volume :=
        fun w hwp hwi ↦ by
    refine (integrableOn_deriv_deriv_bpskAWGNMI_mul hwp hwi hp01).neg.congr_fun
      (fun γ hγ ↦ ?_) measurableSet_Ioi
    have hd_ne : deriv (fun s ↦ bpskAWGNMI s γ) p ≠ 0 := (deriv_bpskAWGNMI_neg hp hγ).ne
    dsimp only [a]
    rw [bpskCurvatureRatio_def]
    change -(deriv (deriv (fun t ↦ bpskAWGNMI t γ)) p * w γ) = _
    field_simp [hd_ne]
  have hκ_strict := lemma_kappa_strictMono hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmono
    rw [tiltedKappaMean_def, tiltedKappaMean_def]
    simp_rw [tiltedSNRDensity_def]
    exact mlr_tilted_integral_le measurableSet_Ioi (fun γ hγ ↦ (ha_pos γ hγ).le) hws_pos
      (hint_aw w_c hwc_pos hwc_int) (hint_aw w_s hws_pos hws_int)
      (hZ_pos w_c hwc_pos hwc_int) (hZ_pos w_s hws_pos hws_int)
      (hint_φaw w_c hwc_pos hwc_int) (hint_φaw w_s hws_pos hws_int)
      hmono hκ_strict.monotoneOn
  · intro hstrict
    rw [tiltedKappaMean_def, tiltedKappaMean_def]
    simp_rw [tiltedSNRDensity_def]
    exact mlr_tilted_integral_lt measurableSet_Ioi (fun γ hγ ↦ (ha_pos γ hγ).le) hws_pos
      (hint_aw w_c hwc_pos hwc_int) (hint_aw w_s hws_pos hws_int)
      (hZ_pos w_c hwc_pos hwc_int) (hZ_pos w_s hws_pos hws_int)
      (hint_φaw w_c hwc_pos hwc_int) (hint_φaw w_s hws_pos hws_int)
      hstrict hκ_strict
  · intro hanti
    rw [tiltedKappaMean_def, tiltedKappaMean_def]
    simp_rw [tiltedSNRDensity_def]
    exact mlr_tilted_integral_le_of_anti measurableSet_Ioi (fun γ hγ ↦ (ha_pos γ hγ).le) hws_pos
      (hint_aw w_c hwc_pos hwc_int) (hint_aw w_s hws_pos hws_int)
      (hZ_pos w_c hwc_pos hwc_int) (hZ_pos w_s hws_pos hws_int)
      (hint_φaw w_c hwc_pos hwc_int) (hint_φaw w_s hws_pos hws_int)
      hanti hκ_strict.monotoneOn
  · intro hanti
    rw [tiltedKappaMean_def, tiltedKappaMean_def]
    simp_rw [tiltedSNRDensity_def]
    exact mlr_tilted_integral_lt_of_anti measurableSet_Ioi (fun γ hγ ↦ (ha_pos γ hγ).le) hws_pos
      (hint_aw w_c hwc_pos hwc_int) (hint_aw w_s hws_pos hws_int)
      (hZ_pos w_c hwc_pos hwc_int) (hZ_pos w_s hws_pos hws_int)
      (hint_φaw w_c hwc_pos hwc_int) (hint_φaw w_s hws_pos hws_int)
      hanti hκ_strict

private lemma frontier_regularity_of_integral_rep {R G w_c w_s : ℝ → ℝ} {C_s : ℝ}
    (hwc_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_c γ) (hwc_int : IntegrableOn w_c (Ioi 0) volume)
    (hws_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_s γ) (hws_int : IntegrableOn w_s (Ioi 0) volume)
    (hR_eq : ∀ p, R p = ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_c γ)
    (hG_eq : ∀ p, G p = C_s - ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_s γ) :
    ContinuousOn R (Icc (1 / 2) 1) ∧
    ContinuousOn G (Icc (1 / 2) 1) ∧
    StrictMonoOn G (Icc (1 / 2) 1) ∧
    ContinuousOn (bpskSingleModeFrontier R G) (Icc (G (1 / 2)) (G 1)) ∧
    DifferentiableOn ℝ (bpskSingleModeFrontier R G) (interior (Icc (G (1 / 2)) (G 1))) ∧
    DifferentiableOn ℝ (deriv (bpskSingleModeFrontier R G)) (interior (Icc (G (1 / 2)) (G 1))) ∧
    ∀ p ∈ Ioo (1 / 2 : ℝ) 1,
      0 < marginalCommCost R G p / deriv G p ∧
      deriv^[2] (bpskSingleModeFrontier R G) (G p) =
        -(marginalCommCost R G p / deriv G p) * (tiltedKappaMean w_c p -
          tiltedKappaMean w_s p) := by
  have hab : (1 / 2 : ℝ) < 1 := by norm_num
  have hR_fun : R = fun p ↦ ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_c γ := funext hR_eq
  have hG_fun : G = fun p ↦ C_s - ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_s γ := funext hG_eq
  have hR_cont : ContinuousOn R (Icc (1 / 2) 1) := by
    rw [hR_fun]
    exact (continuousOn_bpskExpectation hwc_pos hwc_int).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hG_cont : ContinuousOn G (Icc (1 / 2) 1) := by
    rw [hG_fun]
    exact continuousOn_const.sub
      ((continuousOn_bpskExpectation hws_pos hws_int).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hG_mono : StrictMonoOn G (Icc (1 / 2) 1) := by
    rw [hG_fun]
    exact fun x hx y hy hxy ↦
      sub_lt_sub_left (strictAntiOn_bpskExpectation hws_pos hws_int hx hy hxy) C_s
  have hR_d1 : ∀ p ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivAt R (∫ γ in Ioi (0 : ℝ), deriv (fun s ↦ bpskAWGNMI s γ) p * w_c γ) p := by
    intro p hp; rw [hR_fun]
    exact hasDerivAt_bpskExpectation hwc_pos hwc_int ⟨by linarith [hp.1], hp.2⟩
  have hR_d2 : ∀ p ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivAt (deriv R) (∫ γ in Ioi (0 : ℝ),
        deriv (deriv (fun s ↦ bpskAWGNMI s γ)) p * w_c γ) p := by
    intro p hp; rw [hR_fun]
    exact hasDerivAt_deriv_bpskExpectation hwc_pos hwc_int ⟨by linarith [hp.1], hp.2⟩
  have hG_d1 : ∀ p ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivAt G (-∫ γ in Ioi (0 : ℝ), deriv (fun s ↦ bpskAWGNMI s γ) p * w_s γ) p := by
    intro p hp; rw [hG_fun]
    exact (hasDerivAt_bpskExpectation hws_pos hws_int ⟨by linarith [hp.1], hp.2⟩).const_sub C_s
  have hG_d2 : ∀ p ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivAt (deriv G)
        (-∫ γ in Ioi (0 : ℝ), deriv (deriv (fun s ↦ bpskAWGNMI s γ)) p * w_s γ) p := by
    intro p hp
    have hcongr : deriv G =ᶠ[𝓝 p]
        fun t ↦ -deriv (fun s ↦ ∫ γ in Ioi (0 : ℝ), bpskAWGNMI s γ * w_s γ) t := by
      filter_upwards [Ioo_mem_nhds hp.1 hp.2] with t ht
      have hd1 := (hasDerivAt_bpskExpectation hws_pos hws_int ⟨by linarith [ht.1], ht.2⟩).deriv
      have hd2 := (hG_d1 t ht).deriv
      linarith
    exact (hasDerivAt_deriv_bpskExpectation hws_pos hws_int
      ⟨by linarith [hp.1], hp.2⟩).neg.congr_of_eventuallyEq hcongr
  have hR'_neg : ∀ p ∈ Ioo (1 / 2 : ℝ) 1, deriv R p < 0 := fun p hp ↦ by
    rw [hR_fun]; exact deriv_bpskExpectation_neg hwc_pos hwc_int hp
  have hG'_pos : ∀ p ∈ Ioo (1 / 2 : ℝ) 1, 0 < deriv G p := fun p hp ↦ by
    rw [(hG_d1 p hp).deriv]
    have hneg := setIntegral_Ioi_neg_of_neg
      (integrableOn_deriv_bpskAWGNMI_mul hws_pos hws_int ⟨by linarith [hp.1], hp.2⟩)
      fun γ hγ ↦ mul_neg_of_neg_of_pos (deriv_bpskAWGNMI_neg hp hγ) (hws_pos γ hγ)
    linarith
  have hC0_cont : ContinuousOn (bpskSingleModeFrontier R G) (Icc (G (1 / 2)) (G 1)) := by
    have heq : bpskSingleModeFrontier R G = R ∘ Function.invFunOn G (Icc (1 / 2) 1) :=
      funext fun D ↦ bpskSingleModeFrontier_def R G D
    rw [heq]
    exact hR_cont.comp (continuousOn_invFunOn_Icc hab hG_cont hG_mono)
      fun D hD ↦ (invFunOn_Icc_mem_and_rightInv hab.le hG_cont hG_mono hD).1
  have hint_eq : interior (Icc (G (1 / 2)) (G 1)) = G '' Ioo (1 / 2) 1 := by
    rw [interior_Icc, strictMonoOn_image_Ioo hab hG_cont hG_mono]
  have hC0_d1 : DifferentiableOn ℝ (bpskSingleModeFrontier R G)
      (interior (Icc (G (1 / 2)) (G 1))) := by
    rw [hint_eq]; rintro _ ⟨p, hp, rfl⟩
    exact (hasDerivAt_bpskSingleModeFrontier hG_cont hG_mono hp
      (hR_d1 p hp) (hG_d1 p hp)
      ((hG_d1 p hp).deriv ▸ hG'_pos p hp)).differentiableAt.differentiableWithinAt
  have hC0_d2 : DifferentiableOn ℝ (deriv (bpskSingleModeFrontier R G))
      (interior (Icc (G (1 / 2)) (G 1))) := by
    rw [hint_eq]; rintro _ ⟨p, hp, rfl⟩
    exact (hasDerivAt_deriv_bpskSingleModeFrontier hG_cont hG_mono
      (fun q hq ↦ (hR_d1 q hq).differentiableAt) (fun q hq ↦ (hR_d2 q hq).differentiableAt)
      (fun q hq ↦ (hG_d1 q hq).differentiableAt) (fun q hq ↦ (hG_d2 q hq).differentiableAt)
      hG'_pos hp).differentiableAt.differentiableWithinAt
  refine ⟨hR_cont, hG_cont, hG_mono, hC0_cont, hC0_d1, hC0_d2, fun p hp ↦ ?_⟩
  have hη_pos : 0 < marginalCommCost R G p := by
    rw [marginalCommCost_def, ← neg_div]
    exact div_pos (neg_pos.mpr (hR'_neg p hp)) (hG'_pos p hp)
  have hd2 := hasDerivAt_deriv_bpskSingleModeFrontier hG_cont hG_mono
    (fun q hq ↦ (hR_d1 q hq).differentiableAt) (fun q hq ↦ (hR_d2 q hq).differentiableAt)
    (fun q hq ↦ (hG_d1 q hq).differentiableAt) (fun q hq ↦ (hG_d2 q hq).differentiableAt)
    hG'_pos hp
  have hη' := deriv_marginalCommCost_eq hwc_pos hwc_int hws_pos hws_int hp
    (hR_d1 p hp) (hR_d2 p hp) (hG_d1 p hp) (hG_d2 p hp)
  refine ⟨div_pos hη_pos (hG'_pos p hp), ?_⟩
  change deriv (deriv (bpskSingleModeFrontier R G)) (G p) = _
  rw [hd2.deriv, hη']
  ring

/-- General MLR concavity criterion (§IV-A, §IV-C L624–628): if `w_c / w_s` is nondecreasing on
`(0, ∞)`, then the single-mode frontier `C_0(D) = R(G^{-1}(D))` is concave on `[G(1/2), G(1)]`. -/
theorem concaveOn_bpskSingleModeFrontier_of_mlr {R G w_c w_s : ℝ → ℝ} {C_s : ℝ}
    (hwc_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_c γ) (hwc_int : IntegrableOn w_c (Ioi 0) volume)
    (hws_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_s γ) (hws_int : IntegrableOn w_s (Ioi 0) volume)
    (hR_eq : ∀ p, R p = ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_c γ)
    (hG_eq : ∀ p, G p = C_s - ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_s γ)
    (hmlr : MonotoneOn (fun γ ↦ w_c γ / w_s γ) (Ioi 0)) :
    ConcaveOn ℝ (Icc (G (1 / 2)) (G 1)) (bpskSingleModeFrontier R G) := by
  obtain ⟨_, hG_cont, hG_mono, hC0_cont, hC0_d1, hC0_d2, hcurv⟩ :=
    frontier_regularity_of_integral_rep hwc_pos hwc_int hws_pos hws_int hR_eq hG_eq
  refine concaveOn_of_deriv2_nonpos (convex_Icc _ _) hC0_cont hC0_d1 hC0_d2 fun D hD ↦ ?_
  rw [interior_Icc, ← strictMonoOn_image_Ioo (by norm_num) hG_cont hG_mono] at hD
  rcases hD with ⟨p, hp, rfl⟩
  obtain ⟨hpos, heq⟩ := hcurv p hp
  have hle := (mlr_tiltedKappaMean_comparison hwc_pos hwc_int hws_pos hws_int hp).1 hmlr
  rw [heq]
  nlinarith

/-- General strict MLR concavity criterion (§IV-A): if `w_c / w_s` is strictly increasing on
`(0, ∞)`, then `C_0(D)` is strictly concave on `[G(1/2), G(1)]`. -/
theorem strictConcaveOn_bpskSingleModeFrontier_of_mlr {R G w_c w_s : ℝ → ℝ} {C_s : ℝ}
    (hwc_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_c γ) (hwc_int : IntegrableOn w_c (Ioi 0) volume)
    (hws_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_s γ) (hws_int : IntegrableOn w_s (Ioi 0) volume)
    (hR_eq : ∀ p, R p = ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_c γ)
    (hG_eq : ∀ p, G p = C_s - ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_s γ)
    (hmlr : StrictMonoOn (fun γ ↦ w_c γ / w_s γ) (Ioi 0)) :
    StrictConcaveOn ℝ (Icc (G (1 / 2)) (G 1)) (bpskSingleModeFrontier R G) := by
  obtain ⟨_, hG_cont, hG_mono, hC0_cont, _, _, hcurv⟩ :=
    frontier_regularity_of_integral_rep hwc_pos hwc_int hws_pos hws_int hR_eq hG_eq
  refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hC0_cont fun D hD ↦ ?_
  rw [interior_Icc, ← strictMonoOn_image_Ioo (by norm_num) hG_cont hG_mono] at hD
  rcases hD with ⟨p, hp, rfl⟩
  obtain ⟨hpos, heq⟩ := hcurv p hp
  have hlt := (mlr_tiltedKappaMean_comparison hwc_pos hwc_int hws_pos hws_int hp).2.1 hmlr
  rw [heq]
  nlinarith

/-- General antitone likelihood-ratio convexity criterion (§IV-A, §IV-C L624–628): if `w_c / w_s`
is nonincreasing on `(0, ∞)`, then `C_0(D)` is convex on `[G(1/2), G(1)]`. -/
theorem convexOn_bpskSingleModeFrontier_of_anti_mlr {R G w_c w_s : ℝ → ℝ} {C_s : ℝ}
    (hwc_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_c γ) (hwc_int : IntegrableOn w_c (Ioi 0) volume)
    (hws_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_s γ) (hws_int : IntegrableOn w_s (Ioi 0) volume)
    (hR_eq : ∀ p, R p = ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_c γ)
    (hG_eq : ∀ p, G p = C_s - ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_s γ)
    (hmlr : AntitoneOn (fun γ ↦ w_c γ / w_s γ) (Ioi 0)) :
    ConvexOn ℝ (Icc (G (1 / 2)) (G 1)) (bpskSingleModeFrontier R G) := by
  obtain ⟨_, hG_cont, hG_mono, hC0_cont, hC0_d1, hC0_d2, hcurv⟩ :=
    frontier_regularity_of_integral_rep hwc_pos hwc_int hws_pos hws_int hR_eq hG_eq
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _) hC0_cont hC0_d1 hC0_d2 fun D hD ↦ ?_
  rw [interior_Icc, ← strictMonoOn_image_Ioo (by norm_num) hG_cont hG_mono] at hD
  rcases hD with ⟨p, hp, rfl⟩
  obtain ⟨hpos, heq⟩ := hcurv p hp
  have hle := (mlr_tiltedKappaMean_comparison hwc_pos hwc_int hws_pos hws_int hp).2.2.1 hmlr
  rw [heq]
  nlinarith

/-- General strict antitone likelihood-ratio convexity criterion (§IV-A): if `w_c / w_s` is
strictly decreasing on `(0, ∞)`, then `C_0(D)` is strictly convex on `[G(1/2), G(1)]`. -/
theorem strictConvexOn_bpskSingleModeFrontier_of_anti_mlr {R G w_c w_s : ℝ → ℝ} {C_s : ℝ}
    (hwc_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_c γ) (hwc_int : IntegrableOn w_c (Ioi 0) volume)
    (hws_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_s γ) (hws_int : IntegrableOn w_s (Ioi 0) volume)
    (hR_eq : ∀ p, R p = ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_c γ)
    (hG_eq : ∀ p, G p = C_s - ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_s γ)
    (hmlr : StrictAntiOn (fun γ ↦ w_c γ / w_s γ) (Ioi 0)) :
    StrictConvexOn ℝ (Icc (G (1 / 2)) (G 1)) (bpskSingleModeFrontier R G) := by
  obtain ⟨_, hG_cont, hG_mono, hC0_cont, _, _, hcurv⟩ :=
    frontier_regularity_of_integral_rep hwc_pos hwc_int hws_pos hws_int hR_eq hG_eq
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _) hC0_cont fun D hD ↦ ?_
  rw [interior_Icc, ← strictMonoOn_image_Ioo (by norm_num) hG_cont hG_mono] at hD
  rcases hD with ⟨p, hp, rfl⟩
  obtain ⟨hpos, heq⟩ := hcurv p hp
  have hlt := (mlr_tiltedKappaMean_comparison hwc_pos hwc_int hws_pos hws_int hp).2.2.2 hmlr
  rw [heq]
  nlinarith

private lemma concaveOn_tangent_majorant {a b x : ℝ} {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Icc a b) f) (hx : x ∈ Ioo a b) (hf_diff : DifferentiableAt ℝ f x) :
    ∀ z ∈ Icc a b, f z ≤ deriv f x * (z - x) + f x := by
  intro z hz
  by_cases hzx : z = x
  · subst hzx; simp
  · have hd : HasDerivAt (fun t : ℝ ↦ f (x + t * (z - x))) (deriv f x * (z - x)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x + t * (z - x)) (z - x) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (z - x)).const_add x
      exact HasDerivAt.comp_of_eq (0 : ℝ) hf_diff.hasDerivAt hlin (by simp)
    have hlim : Tendsto (fun t : ℝ ↦ (f (x + t * (z - x)) - f x) / t)
        (𝓝[>] 0) (𝓝 (deriv f x * (z - x))) := by
      have hslope := hd.tendsto_slope_zero_right
      simpa [div_eq_inv_mul] using hslope
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, f z - f x ≤ (f (x + t * (z - x)) - f x) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hx_icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
      have hconv := hf_conc.2 hx_icc hz (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
      simp only [smul_eq_mul] at hconv
      have harg : (1 - t) * x + t * z = x + t * (z - x) := by ring
      rw [harg] at hconv
      rw [le_div_iff₀ ht.1]
      linarith
    have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
    linarith

private lemma upperConcaveEnvelope_eq_self_of_concaveOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_conc : ConcaveOn ℝ (Icc a b) f)
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) {D : ℝ} (hD : D ∈ Icc a b) :
    Convex.upperConcaveEnvelope (Icc a b) (fun z ↦ f z.1) ⟨D, hD⟩ = f D := by
  have hbdd : BddAbove (Set.range (fun z : Icc a b ↦ f z.1)) := by
    have himg : Set.range (fun z : Icc a b ↦ f z.1) = f '' Icc a b := by
      ext y; simp
    rw [himg]
    exact (isCompact_Icc.image_of_continuousOn hf_cont).bddAbove
  refine le_antisymm ?_ (Convex.le_upperConcaveEnvelope hbdd ⟨D, hD⟩)
  have h_env_le_tangent : ∀ x ∈ Ioo a b, ∀ (y : ℝ) (hy : y ∈ Icc a b),
      Convex.upperConcaveEnvelope (Icc a b) (fun z ↦ f z.1) ⟨y, hy⟩ ≤
        deriv f x * (y - x) + f x := by
    intro x hx y hy
    let l : StrongDual ℝ ℝ := deriv f x • ContinuousLinearMap.id ℝ ℝ
    have hmaj := concaveOn_tangent_majorant hf_conc hx
      (hf_diff.differentiableAt (Ioo_mem_nhds hx.1 hx.2))
    have hle := Convex.upperConcaveEnvelope_le (K := Icc a b) (f := fun z ↦ f z.1)
      (l := l) (c := f x - deriv f x * x)
      (fun z ↦ by
        simp only [l, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        linarith [hmaj z.1 z.2]) ⟨y, hy⟩
    simp only [l, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hle
    linarith
  rcases eq_or_lt_of_le hD.1 with hDa_eq | hDa
  · let x₁ := (a + b) / 2
    have hx₁_ioo : x₁ ∈ Ioo a b := ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
    have hx₁_icc : x₁ ∈ Icc a b := Ioo_subset_Icc_self hx₁_ioo
    have hfa : ContinuousWithinAt f (Ioi a) a :=
      (hf_cont a (left_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab)
    have hlim : Tendsto (fun x : ℝ ↦ f x - ((f x₁ - f x) / (x₁ - x)) * (x - a))
        (𝓝[>] a) (𝓝 (f a)) := by
      have h1 : Tendsto f (𝓝[>] a) (𝓝 (f a)) := hfa
      have h2 : Tendsto (fun x : ℝ ↦ x₁ - x) (𝓝[>] a) (𝓝 (x₁ - a)) :=
        (continuous_const.sub continuous_id).continuousWithinAt
      have h3 : Tendsto (fun x : ℝ ↦ (f x₁ - f x) / (x₁ - x)) (𝓝[>] a)
          (𝓝 ((f x₁ - f a) / (x₁ - a))) :=
        (tendsto_const_nhds.sub h1).div h2 (by dsimp only [x₁]; linarith)
      have h4 : Tendsto (fun x : ℝ ↦ x - a) (𝓝[>] a) (𝓝 (a - a)) :=
        (continuous_id.sub continuous_const).continuousWithinAt
      simpa using h1.sub (h3.mul h4)
    have hev : ∀ᶠ x : ℝ in 𝓝[>] a,
        Convex.upperConcaveEnvelope (Icc a b) (fun z ↦ f z.1) ⟨a, left_mem_Icc.mpr hab.le⟩ ≤
          f x - ((f x₁ - f x) / (x₁ - x)) * (x - a) := by
      filter_upwards [Ioo_mem_nhdsGT (show a < x₁ by dsimp only [x₁]; linarith)] with x hx
      have hx_ioo : x ∈ Ioo a b := ⟨hx.1, by dsimp only [x₁] at hx; linarith [hx.2]⟩
      have hmaj := concaveOn_tangent_majorant hf_conc hx_ioo
        (hf_diff.differentiableAt (Ioo_mem_nhds hx_ioo.1 hx_ioo.2)) x₁ hx₁_icc
      have hsl : (f x₁ - f x) / (x₁ - x) ≤ deriv f x := by
        rw [div_le_iff₀ (sub_pos.mpr hx.2)]; linarith
      have hmul : ((f x₁ - f x) / (x₁ - x)) * (x - a) ≤ deriv f x * (x - a) :=
        mul_le_mul_of_nonneg_right hsl (sub_nonneg.mpr hx.1.le)
      linarith [h_env_le_tangent x hx_ioo a (left_mem_Icc.mpr hab.le)]
    have hle_a := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
    simpa [hDa_eq] using hle_a
  · rcases eq_or_lt_of_le hD.2 with hDb_eq | hDb
    · let x₁ := (a + b) / 2
      have hx₁_ioo : x₁ ∈ Ioo a b := ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
      have hx₁_icc : x₁ ∈ Icc a b := Ioo_subset_Icc_self hx₁_ioo
      have hfb : ContinuousWithinAt f (Iio b) b :=
        (hf_cont b (right_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hab)
      have hlim : Tendsto (fun x : ℝ ↦ ((f x - f x₁) / (x - x₁)) * (b - x) + f x)
          (𝓝[<] b) (𝓝 (f b)) := by
        have h1 : Tendsto f (𝓝[<] b) (𝓝 (f b)) := hfb
        have h2 : Tendsto (fun x : ℝ ↦ x - x₁) (𝓝[<] b) (𝓝 (b - x₁)) :=
          (continuous_id.sub continuous_const).continuousWithinAt
        have h3 : Tendsto (fun x : ℝ ↦ (f x - f x₁) / (x - x₁)) (𝓝[<] b)
            (𝓝 ((f b - f x₁) / (b - x₁))) :=
          (h1.sub tendsto_const_nhds).div h2 (by dsimp only [x₁]; linarith)
        have h4 : Tendsto (fun x : ℝ ↦ b - x) (𝓝[<] b) (𝓝 (b - b)) :=
          (continuous_const.sub continuous_id).continuousWithinAt
        simpa using (h3.mul h4).add h1
      have hev : ∀ᶠ x : ℝ in 𝓝[<] b,
          Convex.upperConcaveEnvelope (Icc a b) (fun z ↦ f z.1) ⟨b, right_mem_Icc.mpr hab.le⟩ ≤
            ((f x - f x₁) / (x - x₁)) * (b - x) + f x := by
        filter_upwards [Ioo_mem_nhdsLT (show x₁ < b by dsimp only [x₁]; linarith)] with x hx
        have hx_ioo : x ∈ Ioo a b := ⟨by dsimp only [x₁] at hx; linarith [hx.1], hx.2⟩
        have hmaj := concaveOn_tangent_majorant hf_conc hx_ioo
          (hf_diff.differentiableAt (Ioo_mem_nhds hx_ioo.1 hx_ioo.2)) x₁ hx₁_icc
        have hsl : deriv f x ≤ (f x - f x₁) / (x - x₁) := by
          rw [le_div_iff₀ (sub_pos.mpr hx.1)]; linarith
        have hmul : deriv f x * (b - x) ≤ ((f x - f x₁) / (x - x₁)) * (b - x) :=
          mul_le_mul_of_nonneg_right hsl (sub_nonneg.mpr hx.2.le)
        linarith [h_env_le_tangent x hx_ioo b (right_mem_Icc.mpr hab.le)]
      have hle_b := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
      simpa [hDb_eq] using hle_b
    · simpa using h_env_le_tangent D ⟨hDa, hDb⟩ D hD

private lemma lt_upperConcaveEnvelope_of_strictConvexOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_conv : StrictConvexOn ℝ (Icc a b) f)
    {D : ℝ} (hD : D ∈ Ioo a b) :
    f D < Convex.upperConcaveEnvelope (Icc a b) (fun z ↦ f z.1) ⟨D, Ioo_subset_Icc_self hD⟩ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set t₁ := (b - D) / (b - a)
  set t₂ := (D - a) / (b - a)
  have ht₁ : 0 < t₁ := div_pos (sub_pos.mpr hD.2) hba
  have ht₂ : 0 < t₂ := div_pos (sub_pos.mpr hD.1) hba
  have ht12 : t₁ + t₂ = 1 := by
    dsimp only [t₁, t₂]; rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
  have hcomb : t₁ * a + t₂ * b = D := by
    dsimp only [t₁, t₂]; field_simp [hba.ne']; ring
  have hslt : f D < t₁ * f a + t₂ * f b := by
    have h := hf_conv.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.ne ht₁ ht₂ ht12
    simp only [smul_eq_mul, hcomb] at h
    exact h
  have hbdd : BddAbove (Set.range (fun z : Icc a b ↦ f z.1)) := by
    have himg : Set.range (fun z : Icc a b ↦ f z.1) = f '' Icc a b := by
      ext y; simp
    rw [himg]
    exact (isCompact_Icc.image_of_continuousOn hf_cont).bddAbove
  have hne : { r : ℝ | ∃ (l : StrongDual ℝ ℝ) (c : ℝ),
      (∀ z : Icc a b, f z.1 ≤ l z.1 + c) ∧ r = l D + c }.Nonempty := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, 0, M, fun z ↦ ?_, by simp⟩
    simpa using hM (Set.mem_range_self z)
  have hle_env : t₁ * f a + t₂ * f b ≤
      Convex.upperConcaveEnvelope (Icc a b) (fun z ↦ f z.1) ⟨D, Ioo_subset_Icc_self hD⟩ := by
    rw [Convex.upperConcaveEnvelope_def]
    refine le_csInf hne ?_
    rintro _ ⟨l, c, hlc, rfl⟩
    have ha : f a ≤ l a + c := hlc ⟨a, left_mem_Icc.mpr hab.le⟩
    have hb : f b ≤ l b + c := hlc ⟨b, right_mem_Icc.mpr hab.le⟩
    have hlin : l D = t₁ * l a + t₂ * l b := by
      have hm := l.map_add (t₁ • a) (t₂ • b)
      rw [l.map_smul, l.map_smul] at hm
      simpa only [smul_eq_mul, hcomb] using hm
    have h1 : t₁ * f a ≤ t₁ * (l a + c) := mul_le_mul_of_nonneg_left ha ht₁.le
    have h2 : t₂ * f b ≤ t₂ * (l b + c) := mul_le_mul_of_nonneg_left hb ht₂.le
    have h3 : t₁ * (l a + c) + t₂ * (l b + c) = l D + c := by
      rw [hlin]
      linear_combination c * ht12
    exact (add_le_add h1 h2).trans_eq h3
  exact lt_of_lt_of_le hslt hle_env

end FrontierAndMLR

/-! ### 3. Scalar Rayleigh-BPSK Classification (Theorem 2, §IV-B) -/

section ScalarRayleighClassification

private lemma exp_ratio_eq {γ_c γ_s γ : ℝ} (hγc : 0 < γ_c) (hγs : 0 < γ_s) (hγ : 0 < γ) :
    exponentialPDFReal γ_c⁻¹ γ / exponentialPDFReal γ_s⁻¹ γ =
      (γ_s / γ_c) * Real.exp (γ * (γ_s⁻¹ - γ_c⁻¹)) := by
  rw [exponentialPDFReal, exponentialPDFReal, gammaPDFReal_of_nonneg hγ.le,
    gammaPDFReal_of_nonneg hγ.le]
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, Real.Gamma_one, div_one, mul_one]
  have h1 : (γ_c⁻¹ * Real.exp (-(γ_c⁻¹ * γ))) / (γ_s⁻¹ * Real.exp (-(γ_s⁻¹ * γ))) =
      (γ_s / γ_c) * (Real.exp (-(γ_c⁻¹ * γ)) / Real.exp (-(γ_s⁻¹ * γ))) := by
    field_simp [hγc.ne', hγs.ne']
  rw [h1, ← Real.exp_sub]
  congr 2
  ring

private lemma strictMonoOn_exp_ratio {γ_c γ_s : ℝ} (hγc : 0 < γ_c) (hγs : 0 < γ_s)
    (hlt : γ_s < γ_c) :
    StrictMonoOn (fun γ ↦ exponentialPDFReal γ_c⁻¹ γ / exponentialPDFReal γ_s⁻¹ γ) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [exp_ratio_eq hγc hγs hx, exp_ratio_eq hγc hγs hy]
  have hdiff : 0 < γ_s⁻¹ - γ_c⁻¹ := sub_pos.mpr (inv_strictAnti₀ hγs hlt)
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hxy hdiff)) (div_pos hγs hγc)

private lemma strictAntiOn_exp_ratio {γ_c γ_s : ℝ} (hγc : 0 < γ_c) (hγs : 0 < γ_s)
    (hlt : γ_c < γ_s) :
    StrictAntiOn (fun γ ↦ exponentialPDFReal γ_c⁻¹ γ / exponentialPDFReal γ_s⁻¹ γ) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [exp_ratio_eq hγc hγs hx, exp_ratio_eq hγc hγs hy]
  have hdiff : γ_s⁻¹ - γ_c⁻¹ < 0 := sub_neg.mpr (inv_strictAnti₀ hγc hlt)
  have hmul : y * (γ_s⁻¹ - γ_c⁻¹) < x * (γ_s⁻¹ - γ_c⁻¹) := by nlinarith
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hmul) (div_pos hγs hγc)

/-- **Theorem 2 (`thm:scalar_bpsk_classification`, §IV-B)**: complete curvature and time-sharing
classification for the scalar Rayleigh-fading BPSK single-mode frontier
`C_0(D) = R(G^{-1}(D))` on `[G(1/2), G(1)]`:
- If `γ_s < γ_c`, `C_0` is strictly concave on `[G(1/2), G(1)]` and coincides everywhere with its
  upper concave envelope (time sharing is unnecessary).
- If `γ_c < γ_s`, `C_0` is strictly convex on `[G(1/2), G(1)]` and lies strictly below its upper
  concave envelope on `(G(1/2), G(1))` (time sharing yields a strict gain).
- If `γ_c = γ_s`, `R(p) + G(p) = log_2(1 + P Ω_S / σ_2^2)` for all `p ∈ [1/2, 1]` and `C_0` is
  affine on `[G(1/2), G(1)]`. -/
theorem thm_scalar_bpsk_classification {P Ω_H Ω_S σ₁ σ₂ : ℝ}
    (hP : 0 < P) (hΩH : 0 < Ω_H) (hΩS : 0 < Ω_S) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let γ_c := rayleighAvgSNR P Ω_H σ₁
    let γ_s := rayleighAvgSNR P Ω_S σ₂
    let R := rayleighCommMI P Ω_H σ₁
    let G := rayleighSensMI P Ω_S σ₂
    let C_0 := bpskSingleModeFrontier R G
    (γ_s < γ_c →
      StrictConcaveOn ℝ (Icc (G (1 / 2)) (G 1)) C_0 ∧
      ∀ (D : ℝ) (hD : D ∈ Icc (G (1 / 2)) (G 1)),
        Convex.upperConcaveEnvelope (Icc (G (1 / 2)) (G 1)) (fun z ↦ C_0 z.1) ⟨D, hD⟩ = C_0 D) ∧
    (γ_c < γ_s →
      StrictConvexOn ℝ (Icc (G (1 / 2)) (G 1)) C_0 ∧
      ∀ (D : ℝ) (hD : D ∈ Ioo (G (1 / 2)) (G 1)),
        C_0 D < Convex.upperConcaveEnvelope (Icc (G (1 / 2)) (G 1))
          (fun z ↦ C_0 z.1) ⟨D, Ioo_subset_Icc_self hD⟩) ∧
    (γ_c = γ_s →
      (∀ p ∈ Icc (1 / 2 : ℝ) 1, R p + G p = Real.logb 2 (1 + P * Ω_S / σ₂ ^ 2)) ∧
      ∀ D ∈ Icc (G (1 / 2)) (G 1), C_0 D = Real.logb 2 (1 + P * Ω_S / σ₂ ^ 2) - D) := by
  dsimp only
  set γ_c := rayleighAvgSNR P Ω_H σ₁
  set γ_s := rayleighAvgSNR P Ω_S σ₂
  set R := rayleighCommMI P Ω_H σ₁
  set G := rayleighSensMI P Ω_S σ₂
  set C_0 := bpskSingleModeFrontier R G
  have hγc_pos : 0 < γ_c := rayleighAvgSNR_pos hP hΩH hσ₁
  have hγs_pos : 0 < γ_s := rayleighAvgSNR_pos hP hΩS hσ₂
  set w_c : ℝ → ℝ := exponentialPDFReal γ_c⁻¹
  set w_s : ℝ → ℝ := exponentialPDFReal γ_s⁻¹
  have hwc_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_c γ := fun _ hγ ↦
    exponentialPDFReal_pos (inv_pos.mpr hγc_pos) hγ
  have hws_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_s γ := fun _ hγ ↦
    exponentialPDFReal_pos (inv_pos.mpr hγs_pos) hγ
  have hwc_int := integrableOn_exponentialPDFReal_Ioi (inv_pos.mpr hγc_pos)
  have hws_int := integrableOn_exponentialPDFReal_Ioi (inv_pos.mpr hγs_pos)
  have hR_eq : ∀ p, R p = ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_c γ :=
    rayleighCommMI_eq_integral hP hΩH hσ₁
  have hG_eq : ∀ p, G p = Real.logb 2 (1 + P * Ω_S / σ₂ ^ 2) -
      ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_s γ :=
    rayleighSensMI_eq_sub_integral hP hΩS hσ₂
  obtain ⟨_, hG_cont, hG_mono, hC0_cont, hC0_d1, _, _⟩ :=
    frontier_regularity_of_integral_rep hwc_pos hwc_int hws_pos hws_int hR_eq hG_eq
  have hab : (1 / 2 : ℝ) < 1 := by norm_num
  have hGab : G (1 / 2) < G 1 :=
    hG_mono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hconc := strictConcaveOn_bpskSingleModeFrontier_of_mlr
      hwc_pos hwc_int hws_pos hws_int hR_eq hG_eq (strictMonoOn_exp_ratio hγc_pos hγs_pos hlt)
    refine ⟨hconc, fun D hD ↦ upperConcaveEnvelope_eq_self_of_concaveOn hGab hC0_cont
      hconc.concaveOn (hC0_d1.mono (by rw [interior_Icc])) hD⟩
  · intro hlt
    have hconv := strictConvexOn_bpskSingleModeFrontier_of_anti_mlr
      hwc_pos hwc_int hws_pos hws_int hR_eq hG_eq (strictAntiOn_exp_ratio hγc_pos hγs_pos hlt)
    exact ⟨hconv, fun D hD ↦ lt_upperConcaveEnvelope_of_strictConvexOn hGab hC0_cont hconv hD⟩
  · intro heq
    have hsum : ∀ p ∈ Icc (1 / 2 : ℝ) 1, R p + G p = Real.logb 2 (1 + P * Ω_S / σ₂ ^ 2) := by
      intro p _
      rw [hR_eq p, hG_eq p]
      dsimp only [w_c, w_s]
      rw [heq]
      ring
    refine ⟨hsum, fun D hD ↦ ?_⟩
    obtain ⟨hp, hGp⟩ := invFunOn_Icc_mem_and_rightInv hab.le hG_cont hG_mono hD
    have hC0p : C_0 (G (Function.invFunOn G (Icc (1 / 2) 1) D)) =
        R (Function.invFunOn G (Icc (1 / 2) 1) D) :=
      bpskSingleModeFrontier_comp_self hG_mono hp
    rw [hGp] at hC0p
    linarith [hsum (Function.invFunOn G (Icc (1 / 2) 1) D) hp]

/-- Unconditional non-degenerate witness instantiating all three regimes of Theorem 2
(`thm_scalar_bpsk_classification`) with explicit positive channel parameters. -/
theorem witness_thm_scalar_bpsk_classification :
    (StrictConcaveOn ℝ
      (Icc (rayleighSensMI 1 1 1 (1 / 2)) (rayleighSensMI 1 1 1 1))
      (bpskSingleModeFrontier (rayleighCommMI 1 2 1) (rayleighSensMI 1 1 1))) ∧
    (StrictConvexOn ℝ
      (Icc (rayleighSensMI 1 2 1 (1 / 2)) (rayleighSensMI 1 2 1 1))
      (bpskSingleModeFrontier (rayleighCommMI 1 1 1) (rayleighSensMI 1 2 1))) ∧
    (∀ D ∈ Icc (rayleighSensMI 1 1 1 (1 / 2)) (rayleighSensMI 1 1 1 1),
      bpskSingleModeFrontier (rayleighCommMI 1 1 1) (rayleighSensMI 1 1 1) D =
        Real.logb 2 (1 + 1 * 1 / 1 ^ 2) - D) := by
  have h1 := (thm_scalar_bpsk_classification (P := 1) (Ω_H := 2) (Ω_S := 1) (σ₁ := 1) (σ₂ := 1)
    zero_lt_one (by norm_num) zero_lt_one zero_lt_one zero_lt_one).1
    (by simp [rayleighAvgSNR_def])
  have h2 := (thm_scalar_bpsk_classification (P := 1) (Ω_H := 1) (Ω_S := 2) (σ₁ := 1) (σ₂ := 1)
    zero_lt_one zero_lt_one (by norm_num) zero_lt_one zero_lt_one).2.1
    (by simp [rayleighAvgSNR_def])
  have h3 := (thm_scalar_bpsk_classification (P := 1) (Ω_H := 1) (Ω_S := 1) (σ₁ := 1) (σ₂ := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one).2.2 rfl
  exact ⟨h1.1, h2.1, h3.2⟩

end ScalarRayleighClassification

/-! ### 4. i.i.d. SIMO-BPSK Classification (Theorem 3, §IV-C) -/

section SIMOClassification

private lemma gammaPDFReal_ratio_eq {N_c N_s : ℕ} (hNc : 0 < N_c) (hNs : 0 < N_s)
    {θ_c θ_s γ : ℝ} (hθc : 0 < θ_c) (hθs : 0 < θ_s) (hγ : 0 < γ) :
    gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ =
      ((θ_c⁻¹ ^ (N_c : ℝ) / Real.Gamma N_c) / (θ_s⁻¹ ^ (N_s : ℝ) / Real.Gamma N_s)) *
        (γ ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (γ * (θ_s⁻¹ - θ_c⁻¹))) := by
  rw [gammaPDFReal_of_nonneg hγ.le, gammaPDFReal_of_nonneg hγ.le]
  have hpow : γ ^ ((N_c : ℝ) - 1) / γ ^ ((N_s : ℝ) - 1) = γ ^ ((N_c : ℝ) - (N_s : ℝ)) := by
    rw [← Real.rpow_sub hγ]
    congr 1; ring
  have hexp : Real.exp (-(θ_c⁻¹ * γ)) / Real.exp (-(θ_s⁻¹ * γ)) =
      Real.exp (γ * (θ_s⁻¹ - θ_c⁻¹)) := by
    rw [← Real.exp_sub]
    congr 1; ring
  have hAc : 0 < θ_c⁻¹ ^ (N_c : ℝ) / Real.Gamma N_c :=
    div_pos (Real.rpow_pos_of_pos (inv_pos.mpr hθc) _)
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hNc))
  have hAs : 0 < θ_s⁻¹ ^ (N_s : ℝ) / Real.Gamma N_s :=
    div_pos (Real.rpow_pos_of_pos (inv_pos.mpr hθs) _)
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hNs))
  have hgp : 0 < γ ^ ((N_s : ℝ) - 1) := Real.rpow_pos_of_pos hγ _
  calc (θ_c⁻¹ ^ (N_c : ℝ) / Real.Gamma N_c * γ ^ ((N_c : ℝ) - 1) * Real.exp (-(θ_c⁻¹ * γ))) /
        (θ_s⁻¹ ^ (N_s : ℝ) / Real.Gamma N_s * γ ^ ((N_s : ℝ) - 1) * Real.exp (-(θ_s⁻¹ * γ)))
      = ((θ_c⁻¹ ^ (N_c : ℝ) / Real.Gamma N_c) / (θ_s⁻¹ ^ (N_s : ℝ) / Real.Gamma N_s)) *
          ((γ ^ ((N_c : ℝ) - 1) / γ ^ ((N_s : ℝ) - 1)) *
            (Real.exp (-(θ_c⁻¹ * γ)) / Real.exp (-(θ_s⁻¹ * γ)))) := by
        field_simp [hAs.ne', hgp.ne', (Real.exp_pos _).ne']
    _ = ((θ_c⁻¹ ^ (N_c : ℝ) / Real.Gamma N_c) / (θ_s⁻¹ ^ (N_s : ℝ) / Real.Gamma N_s)) *
          (γ ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (γ * (θ_s⁻¹ - θ_c⁻¹))) := by
        rw [hpow, hexp]

private lemma gammaRatioConst_pos {N_c N_s : ℕ} (hNc : 0 < N_c) (hNs : 0 < N_s)
    {θ_c θ_s : ℝ} (hθc : 0 < θ_c) (hθs : 0 < θ_s) :
    0 < (θ_c⁻¹ ^ (N_c : ℝ) / Real.Gamma N_c) / (θ_s⁻¹ ^ (N_s : ℝ) / Real.Gamma N_s) :=
  div_pos
    (div_pos (Real.rpow_pos_of_pos (inv_pos.mpr hθc) _)
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hNc)))
    (div_pos (Real.rpow_pos_of_pos (inv_pos.mpr hθs) _)
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hNs)))

private lemma gammaPDFReal_ratio_mono {N_c N_s : ℕ} (hNc : 0 < N_c) (hNs : 0 < N_s)
    {θ_c θ_s : ℝ} (hθc : 0 < θ_c) (hθs : 0 < θ_s) (hN : N_s ≤ N_c) (hθ : θ_s ≤ θ_c) :
    MonotoneOn (fun γ ↦ gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ) (Ioi 0)
      := by
  intro x hx y hy hxy
  dsimp only
  rw [gammaPDFReal_ratio_eq hNc hNs hθc hθs hx, gammaPDFReal_ratio_eq hNc hNs hθc hθs hy]
  have hC := gammaRatioConst_pos hNc hNs hθc hθs
  have hdN : 0 ≤ (N_c : ℝ) - (N_s : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hN)
  have hdθ : 0 ≤ θ_s⁻¹ - θ_c⁻¹ := sub_nonneg.mpr (inv_anti₀ hθs hθ)
  have h1 : x ^ ((N_c : ℝ) - (N_s : ℝ)) ≤ y ^ ((N_c : ℝ) - (N_s : ℝ)) :=
    Real.rpow_le_rpow hx.out.le hxy hdN
  have h2 : Real.exp (x * (θ_s⁻¹ - θ_c⁻¹)) ≤ Real.exp (y * (θ_s⁻¹ - θ_c⁻¹)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hdθ)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_pos_of_pos hy _).le) hC.le

private lemma gammaPDFReal_ratio_strictMono {N_c N_s : ℕ} (hNc : 0 < N_c) (hNs : 0 < N_s)
    {θ_c θ_s : ℝ} (hθc : 0 < θ_c) (hθs : 0 < θ_s) (hN : N_s ≤ N_c) (hθ : θ_s ≤ θ_c)
    (hstrict : N_s < N_c ∨ θ_s < θ_c) :
    StrictMonoOn (fun γ ↦ gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ) (Ioi 0)
      := by
  intro x hx y hy hxy
  dsimp only
  rw [gammaPDFReal_ratio_eq hNc hNs hθc hθs hx, gammaPDFReal_ratio_eq hNc hNs hθc hθs hy]
  have hC := gammaRatioConst_pos hNc hNs hθc hθs
  have hdN : 0 ≤ (N_c : ℝ) - (N_s : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hN)
  have hdθ : 0 ≤ θ_s⁻¹ - θ_c⁻¹ := sub_nonneg.mpr (inv_anti₀ hθs hθ)
  have h1 : x ^ ((N_c : ℝ) - (N_s : ℝ)) ≤ y ^ ((N_c : ℝ) - (N_s : ℝ)) :=
    Real.rpow_le_rpow hx.out.le hxy.le hdN
  have h2 : Real.exp (x * (θ_s⁻¹ - θ_c⁻¹)) ≤ Real.exp (y * (θ_s⁻¹ - θ_c⁻¹)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy.le hdθ)
  rcases hstrict with hN_lt | hθ_lt
  · have h1' : x ^ ((N_c : ℝ) - (N_s : ℝ)) < y ^ ((N_c : ℝ) - (N_s : ℝ)) :=
      Real.rpow_lt_rpow hx.out.le hxy (sub_pos.mpr (Nat.cast_lt.mpr hN_lt))
    have hprod : x ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (x * (θ_s⁻¹ - θ_c⁻¹)) <
        y ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (y * (θ_s⁻¹ - θ_c⁻¹)) :=
      calc x ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (x * (θ_s⁻¹ - θ_c⁻¹))
          < y ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (x * (θ_s⁻¹ - θ_c⁻¹)) :=
            mul_lt_mul_of_pos_right h1' (Real.exp_pos _)
        _ ≤ y ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (y * (θ_s⁻¹ - θ_c⁻¹)) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hy _).le
    exact mul_lt_mul_of_pos_left hprod hC
  · have h2' : Real.exp (x * (θ_s⁻¹ - θ_c⁻¹)) < Real.exp (y * (θ_s⁻¹ - θ_c⁻¹)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hxy (sub_pos.mpr (inv_strictAnti₀ hθs hθ_lt)))
    have hprod : x ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (x * (θ_s⁻¹ - θ_c⁻¹)) <
        y ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (y * (θ_s⁻¹ - θ_c⁻¹)) :=
      calc x ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (x * (θ_s⁻¹ - θ_c⁻¹))
          < x ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (y * (θ_s⁻¹ - θ_c⁻¹)) :=
            mul_lt_mul_of_pos_left h2' (Real.rpow_pos_of_pos hx _)
        _ ≤ y ^ ((N_c : ℝ) - (N_s : ℝ)) * Real.exp (y * (θ_s⁻¹ - θ_c⁻¹)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    exact mul_lt_mul_of_pos_left hprod hC

private lemma gammaPDFReal_ratio_anti {N_c N_s : ℕ} (hNc : 0 < N_c) (hNs : 0 < N_s)
    {θ_c θ_s : ℝ} (hθc : 0 < θ_c) (hθs : 0 < θ_s) (hN : N_c ≤ N_s) (hθ : θ_c ≤ θ_s) :
    AntitoneOn (fun γ ↦ gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ) (Ioi 0)
      := by
  have hmono := gammaPDFReal_ratio_mono hNs hNc hθs hθc hN hθ
  intro x hx y hy hxy
  have hx_pos : 0 < gammaPDFReal (N_s : ℝ) θ_s⁻¹ x / gammaPDFReal (N_c : ℝ) θ_c⁻¹ x :=
    div_pos (gammaPDFReal_pos (Nat.cast_pos.mpr hNs) (inv_pos.mpr hθs) hx)
      (gammaPDFReal_pos (Nat.cast_pos.mpr hNc) (inv_pos.mpr hθc) hx)
  dsimp only
  rw [← inv_div (gammaPDFReal (N_s : ℝ) θ_s⁻¹ x) _, ← inv_div (gammaPDFReal (N_s : ℝ) θ_s⁻¹ y) _]
  exact inv_anti₀ hx_pos (hmono hx hy hxy)

private lemma gammaPDFReal_ratio_strictAnti {N_c N_s : ℕ} (hNc : 0 < N_c) (hNs : 0 < N_s)
    {θ_c θ_s : ℝ} (hθc : 0 < θ_c) (hθs : 0 < θ_s) (hN : N_c ≤ N_s) (hθ : θ_c ≤ θ_s)
    (hstrict : N_c < N_s ∨ θ_c < θ_s) :
    StrictAntiOn (fun γ ↦ gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ) (Ioi 0)
      := by
  have hmono := gammaPDFReal_ratio_strictMono hNs hNc hθs hθc hN hθ hstrict
  intro x hx y hy hxy
  have hx_pos : 0 < gammaPDFReal (N_s : ℝ) θ_s⁻¹ x / gammaPDFReal (N_c : ℝ) θ_c⁻¹ x :=
    div_pos (gammaPDFReal_pos (Nat.cast_pos.mpr hNs) (inv_pos.mpr hθs) hx)
      (gammaPDFReal_pos (Nat.cast_pos.mpr hNc) (inv_pos.mpr hθc) hx)
  dsimp only
  rw [← inv_div (gammaPDFReal (N_s : ℝ) θ_s⁻¹ x) _, ← inv_div (gammaPDFReal (N_s : ℝ) θ_s⁻¹ y) _]
  exact inv_strictAnti₀ hx_pos (hmono hx hy hxy)

private lemma gammaPDFReal_ratio_not_monotone_of_gt_lt {N_c N_s : ℕ} (hNc : 0 < N_c) (hNs : 0 < N_s)
    {θ_c θ_s : ℝ} (hθc : 0 < θ_c) (hθs : 0 < θ_s) (hN : N_s < N_c) (hθ : θ_c < θ_s) :
    ¬MonotoneOn (fun γ ↦ gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ) (Ioi 0) ∧
    ¬AntitoneOn (fun γ ↦ gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ) (Ioi 0)
      := by
  set ΔN : ℝ := (N_c : ℝ) - (N_s : ℝ)
  set Δr : ℝ := θ_c⁻¹ - θ_s⁻¹
  have hΔN : 0 < ΔN := sub_pos.mpr (Nat.cast_lt.mpr hN)
  have hΔr : 0 < Δr := sub_pos.mpr (inv_strictAnti₀ hθc hθ)
  set γ₀ : ℝ := ΔN / Δr
  have hγ₀ : 0 < γ₀ := div_pos hΔN hΔr
  have hC := gammaRatioConst_pos hNc hNs hθc hθs
  let h : ℝ → ℝ := fun γ ↦ ΔN * Real.log γ + (-Δr) * γ
  have hr_eq : ∀ {γ : ℝ}, 0 < γ →
      gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ =
        ((θ_c⁻¹ ^ (N_c : ℝ) / Real.Gamma N_c) / (θ_s⁻¹ ^ (N_s : ℝ) / Real.Gamma N_s)) *
          Real.exp (h γ) := by
    intro γ hγ
    rw [gammaPDFReal_ratio_eq hNc hNs hθc hθs hγ]
    congr 1
    rw [Real.rpow_def_of_pos hγ, ← Real.exp_add]
    congr 1
    dsimp only [h, ΔN, Δr]; ring
  have hprod : Δr * γ₀ = ΔN := mul_div_cancel₀ ΔN hΔr.ne'
  have h_left : h (γ₀ / 3) < h γ₀ := by
    dsimp only [h]
    rw [Real.log_div hγ₀.ne' (by norm_num)]
    have hlog3_inv : Real.log (1 / 3 : ℝ) < 1 / 3 - 1 :=
      Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    rw [one_div, Real.log_inv] at hlog3_inv
    have hlog3 : (2 / 3 : ℝ) < Real.log 3 := by linarith
    have h3 : (2 / 3 : ℝ) * ΔN < ΔN * Real.log 3 := by
      simpa only [mul_comm] using mul_lt_mul_of_pos_right hlog3 hΔN
    calc ΔN * (Real.log γ₀ - Real.log 3) + -Δr * (γ₀ / 3)
        = ΔN * Real.log γ₀ - ΔN * Real.log 3 - (Δr * γ₀) / 3 := by ring
      _ = ΔN * Real.log γ₀ - ΔN * Real.log 3 - ΔN / 3 := by rw [hprod]
      _ < ΔN * Real.log γ₀ - (2 / 3 : ℝ) * ΔN - ΔN / 3 := by linarith
      _ = ΔN * Real.log γ₀ - ΔN := by ring
      _ = ΔN * Real.log γ₀ - Δr * γ₀ := by rw [hprod]
      _ = ΔN * Real.log γ₀ + -Δr * γ₀ := by ring
  have h_right : h (2 * γ₀) < h γ₀ := by
    dsimp only [h]
    rw [Real.log_mul (by norm_num) hγ₀.ne']
    have hlog2 : Real.log 2 < 2 - 1 :=
      Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    have h2' : ΔN * Real.log 2 < ΔN := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (show Real.log 2 < 1 by linarith) hΔN
    calc ΔN * (Real.log 2 + Real.log γ₀) + -Δr * (2 * γ₀)
        = ΔN * Real.log γ₀ + ΔN * Real.log 2 - 2 * (Δr * γ₀) := by ring
      _ = ΔN * Real.log γ₀ + ΔN * Real.log 2 - 2 * ΔN := by rw [hprod]
      _ < ΔN * Real.log γ₀ + ΔN - 2 * ΔN := by linarith
      _ = ΔN * Real.log γ₀ - ΔN := by ring
      _ = ΔN * Real.log γ₀ - Δr * γ₀ := by rw [hprod]
      _ = ΔN * Real.log γ₀ + -Δr * γ₀ := by ring
  have hγ₃ : 0 < γ₀ / 3 := div_pos hγ₀ (by norm_num)
  have hγ₂ : 0 < 2 * γ₀ := mul_pos (by norm_num) hγ₀
  have hr_left :
      gammaPDFReal (N_c : ℝ) θ_c⁻¹ (γ₀ / 3) / gammaPDFReal (N_s : ℝ) θ_s⁻¹ (γ₀ / 3) <
        gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ₀ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ₀ := by
    rw [hr_eq hγ₃, hr_eq hγ₀]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h_left) hC
  have hr_right :
      gammaPDFReal (N_c : ℝ) θ_c⁻¹ (2 * γ₀) / gammaPDFReal (N_s : ℝ) θ_s⁻¹ (2 * γ₀) <
        gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ₀ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ₀ := by
    rw [hr_eq hγ₂, hr_eq hγ₀]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h_right) hC
  refine ⟨fun hmono ↦ ?_, fun hanti ↦ ?_⟩
  · have hle := hmono (show γ₀ ∈ Ioi 0 from hγ₀) (show 2 * γ₀ ∈ Ioi 0 from hγ₂) (by linarith)
    linarith [hr_right]
  · have hle := hanti (show γ₀ / 3 ∈ Ioi 0 from hγ₃) (show γ₀ ∈ Ioi 0 from hγ₀) (by linarith)
    linarith [hr_left]

private lemma gammaPDFReal_ratio_not_monotone {N_c N_s : ℕ} (hNc : 0 < N_c) (hNs : 0 < N_s)
    {θ_c θ_s : ℝ} (hθc : 0 < θ_c) (hθs : 0 < θ_s)
    (hmix : (N_s < N_c ∧ θ_c < θ_s) ∨ (N_c < N_s ∧ θ_s < θ_c)) :
    ¬MonotoneOn (fun γ ↦ gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ) (Ioi 0) ∧
    ¬AntitoneOn (fun γ ↦ gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ) (Ioi 0)
      := by
  rcases hmix with ⟨hN, hθ⟩ | ⟨hN, hθ⟩
  · exact gammaPDFReal_ratio_not_monotone_of_gt_lt hNc hNs hθc hθs hN hθ
  · obtain ⟨hnot_mono, hnot_anti⟩ :=
      gammaPDFReal_ratio_not_monotone_of_gt_lt hNs hNc hθs hθc hN hθ
    refine ⟨fun hmono ↦ hnot_anti fun x hx y hy hxy ↦ ?_,
      fun hanti ↦ hnot_mono fun x hx y hy hxy ↦ ?_⟩
    · have hx_pos : 0 < gammaPDFReal (N_c : ℝ) θ_c⁻¹ x / gammaPDFReal (N_s : ℝ) θ_s⁻¹ x :=
        div_pos (gammaPDFReal_pos (Nat.cast_pos.mpr hNc) (inv_pos.mpr hθc) hx)
          (gammaPDFReal_pos (Nat.cast_pos.mpr hNs) (inv_pos.mpr hθs) hx)
      dsimp only
      rw [← inv_div (gammaPDFReal (N_c : ℝ) θ_c⁻¹ x) _,
        ← inv_div (gammaPDFReal (N_c : ℝ) θ_c⁻¹ y) _]
      exact inv_anti₀ hx_pos (hmono hx hy hxy)
    · have hy_pos : 0 < gammaPDFReal (N_c : ℝ) θ_c⁻¹ y / gammaPDFReal (N_s : ℝ) θ_s⁻¹ y :=
        div_pos (gammaPDFReal_pos (Nat.cast_pos.mpr hNc) (inv_pos.mpr hθc) hy)
          (gammaPDFReal_pos (Nat.cast_pos.mpr hNs) (inv_pos.mpr hθs) hy)
      dsimp only
      rw [← inv_div (gammaPDFReal (N_c : ℝ) θ_c⁻¹ x) _,
        ← inv_div (gammaPDFReal (N_c : ℝ) θ_c⁻¹ y) _]
      exact inv_anti₀ hy_pos (hanti hx hy hxy)

/-- **Theorem 3 (`thm_simo_bpsk_classification`, §IV-C)**: complete regime classification for the
i.i.d. SIMO-BPSK single-mode frontier `C_0(D) = R(G^{-1}(D))` on `[G(1/2), G(1)]`:
- If `N_s ≤ N_c` and `θ_s ≤ θ_c`, `C_0` is concave on `[G(1/2), G(1)]`; if at least one inequality
  is strict, `C_0` is strictly concave and coincides everywhere with its upper concave envelope.
- If `N_c ≤ N_s` and `θ_c ≤ θ_s`, `C_0` is convex on `[G(1/2), G(1)]`; if at least one inequality
  is strict, `C_0` is strictly convex and lies strictly below its upper concave envelope on
  `(G(1/2), G(1))`.
- If `N_c = N_s` and `θ_c = θ_s`, `R(p) + G(p) = N_s log_2(1 + P Ω_s / σ^2)` on `[1/2, 1]` and
  `C_0` is affine on `[G(1/2), G(1)]`.
- In the mixed regimes (`N_s < N_c ∧ θ_c < θ_s` or `N_c < N_s ∧ θ_s < θ_c`), the post-combining
  Gamma likelihood ratio `f_c(γ) / f_s(γ)` is neither monotone nor antitone on `(0, ∞)`. -/
theorem thm_simo_bpsk_classification {N_c N_s : ℕ} (hNc : 0 < N_c) (hNs : 0 < N_s)
    {P Ω_c Ω_s σ : ℝ} (hP : 0 < P) (hΩc : 0 < Ω_c) (hΩs : 0 < Ω_s) (hσ : 0 < σ) :
    let θ_c := rayleighAvgSNR P Ω_c σ
    let θ_s := rayleighAvgSNR P Ω_s σ
    let R := simoCommMI N_c P Ω_c σ
    let G := simoSensMI N_s P Ω_s σ
    let C_0 := bpskSingleModeFrontier R G
    (N_s ≤ N_c ∧ θ_s ≤ θ_c →
      ConcaveOn ℝ (Icc (G (1 / 2)) (G 1)) C_0 ∧
      ((N_s < N_c ∨ θ_s < θ_c) →
        StrictConcaveOn ℝ (Icc (G (1 / 2)) (G 1)) C_0 ∧
        ∀ (D : ℝ) (hD : D ∈ Icc (G (1 / 2)) (G 1)),
          Convex.upperConcaveEnvelope (Icc (G (1 / 2)) (G 1)) (fun z ↦ C_0 z.1) ⟨D, hD⟩ = C_0 D)) ∧
    (N_c ≤ N_s ∧ θ_c ≤ θ_s →
      ConvexOn ℝ (Icc (G (1 / 2)) (G 1)) C_0 ∧
      ((N_c < N_s ∨ θ_c < θ_s) →
        StrictConvexOn ℝ (Icc (G (1 / 2)) (G 1)) C_0 ∧
        ∀ (D : ℝ) (hD : D ∈ Ioo (G (1 / 2)) (G 1)),
          C_0 D < Convex.upperConcaveEnvelope (Icc (G (1 / 2)) (G 1))
            (fun z ↦ C_0 z.1) ⟨D, Ioo_subset_Icc_self hD⟩)) ∧
    (N_c = N_s ∧ θ_c = θ_s →
      (∀ p ∈ Icc (1 / 2 : ℝ) 1, R p + G p = (N_s : ℝ) * Real.logb 2 (1 + P * Ω_s / σ ^ 2)) ∧
      ∀ D ∈ Icc (G (1 / 2)) (G 1), C_0 D = (N_s : ℝ) * Real.logb 2 (1 + P * Ω_s / σ ^ 2) - D) ∧
    ((N_s < N_c ∧ θ_c < θ_s) ∨ (N_c < N_s ∧ θ_s < θ_c) →
      ¬MonotoneOn (fun γ ↦ gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ)
        (Ioi 0) ∧
      ¬AntitoneOn (fun γ ↦ gammaPDFReal (N_c : ℝ) θ_c⁻¹ γ / gammaPDFReal (N_s : ℝ) θ_s⁻¹ γ) (Ioi 0))
        := by
  dsimp only
  set θ_c := rayleighAvgSNR P Ω_c σ
  set θ_s := rayleighAvgSNR P Ω_s σ
  set R := simoCommMI N_c P Ω_c σ
  set G := simoSensMI N_s P Ω_s σ
  set C_0 := bpskSingleModeFrontier R G
  have hθc_pos : 0 < θ_c := rayleighAvgSNR_pos hP hΩc hσ
  have hθs_pos : 0 < θ_s := rayleighAvgSNR_pos hP hΩs hσ
  set w_c : ℝ → ℝ := gammaPDFReal (N_c : ℝ) θ_c⁻¹
  set w_s : ℝ → ℝ := gammaPDFReal (N_s : ℝ) θ_s⁻¹
  have hwc_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_c γ := fun _ hγ ↦
    gammaPDFReal_pos (Nat.cast_pos.mpr hNc) (inv_pos.mpr hθc_pos) hγ
  have hws_pos : ∀ γ ∈ Ioi (0 : ℝ), 0 < w_s γ := fun _ hγ ↦
    gammaPDFReal_pos (Nat.cast_pos.mpr hNs) (inv_pos.mpr hθs_pos) hγ
  have hwc_int := integrableOn_gammaPDFReal_Ioi hNc (inv_pos.mpr hθc_pos)
  have hws_int := integrableOn_gammaPDFReal_Ioi hNs (inv_pos.mpr hθs_pos)
  have hR_eq : ∀ p, R p = ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_c γ :=
    simoCommMI_eq_integral hNc hP hΩc hσ
  have hG_eq : ∀ p, G p = (N_s : ℝ) * Real.logb 2 (1 + P * Ω_s / σ ^ 2) -
      ∫ γ in Ioi (0 : ℝ), bpskAWGNMI p γ * w_s γ :=
    simoSensMI_eq_sub_integral hNs hP hΩs hσ
  obtain ⟨_, hG_cont, hG_mono, hC0_cont, hC0_d1, _, _⟩ :=
    frontier_regularity_of_integral_rep hwc_pos hwc_int hws_pos hws_int hR_eq hG_eq
  have hab : (1 / 2 : ℝ) < 1 := by norm_num
  have hGab : G (1 / 2) < G 1 :=
    hG_mono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hN, hθ⟩
    refine ⟨concaveOn_bpskSingleModeFrontier_of_mlr hwc_pos hwc_int hws_pos hws_int hR_eq hG_eq
      (gammaPDFReal_ratio_mono hNc hNs hθc_pos hθs_pos hN hθ), fun hstrict ↦ ?_⟩
    have hconc := strictConcaveOn_bpskSingleModeFrontier_of_mlr hwc_pos hwc_int hws_pos hws_int
      hR_eq hG_eq (gammaPDFReal_ratio_strictMono hNc hNs hθc_pos hθs_pos hN hθ hstrict)
    exact ⟨hconc, fun D hD ↦ upperConcaveEnvelope_eq_self_of_concaveOn hGab hC0_cont
      hconc.concaveOn (hC0_d1.mono (by rw [interior_Icc])) hD⟩
  · rintro ⟨hN, hθ⟩
    refine ⟨convexOn_bpskSingleModeFrontier_of_anti_mlr hwc_pos hwc_int hws_pos hws_int hR_eq hG_eq
      (gammaPDFReal_ratio_anti hNc hNs hθc_pos hθs_pos hN hθ), fun hstrict ↦ ?_⟩
    have hconv := strictConvexOn_bpskSingleModeFrontier_of_anti_mlr hwc_pos hwc_int hws_pos hws_int
      hR_eq hG_eq (gammaPDFReal_ratio_strictAnti hNc hNs hθc_pos hθs_pos hN hθ hstrict)
    exact ⟨hconv, fun D hD ↦ lt_upperConcaveEnvelope_of_strictConvexOn hGab hC0_cont hconv hD⟩
  · rintro ⟨hN, hθ⟩
    have hsum : ∀ p ∈ Icc (1 / 2 : ℝ) 1,
        R p + G p = (N_s : ℝ) * Real.logb 2 (1 + P * Ω_s / σ ^ 2) := by
      intro p _
      rw [hR_eq p, hG_eq p]
      dsimp only [w_c, w_s]
      rw [hN, hθ]
      ring
    refine ⟨hsum, fun D hD ↦ ?_⟩
    obtain ⟨hp, hGp⟩ := invFunOn_Icc_mem_and_rightInv hab.le hG_cont hG_mono hD
    have hC0p : C_0 (G (Function.invFunOn G (Icc (1 / 2) 1) D)) =
        R (Function.invFunOn G (Icc (1 / 2) 1) D) :=
      bpskSingleModeFrontier_comp_self hG_mono hp
    rw [hGp] at hC0p
    linarith [hsum (Function.invFunOn G (Icc (1 / 2) 1) D) hp]
  · exact gammaPDFReal_ratio_not_monotone hNc hNs hθc_pos hθs_pos

/-- Unconditional non-degenerate witness instantiating all four regimes of Theorem 3
(`thm_simo_bpsk_classification`) with explicit positive antenna counts and channel parameters. -/
theorem witness_thm_simo_bpsk_classification :
    (StrictConcaveOn ℝ
      (Icc (simoSensMI 1 1 1 1 (1 / 2)) (simoSensMI 1 1 1 1 1))
      (bpskSingleModeFrontier (simoCommMI 2 1 2 1) (simoSensMI 1 1 1 1))) ∧
    (StrictConvexOn ℝ
      (Icc (simoSensMI 2 1 2 1 (1 / 2)) (simoSensMI 2 1 2 1 1))
      (bpskSingleModeFrontier (simoCommMI 1 1 1 1) (simoSensMI 2 1 2 1))) ∧
    (∀ D ∈ Icc (simoSensMI 2 1 1 1 (1 / 2)) (simoSensMI 2 1 1 1 1),
      bpskSingleModeFrontier (simoCommMI 2 1 1 1) (simoSensMI 2 1 1 1) D =
        (2 : ℝ) * Real.logb 2 (1 + 1 * 1 / 1 ^ 2) - D) ∧
    (¬MonotoneOn (fun γ ↦
        gammaPDFReal (2 : ℝ) (rayleighAvgSNR 1 1 1)⁻¹ γ /
          gammaPDFReal (1 : ℝ) (rayleighAvgSNR 1 2 1)⁻¹ γ) (Ioi 0) ∧
      ¬AntitoneOn (fun γ ↦
        gammaPDFReal (2 : ℝ) (rayleighAvgSNR 1 1 1)⁻¹ γ /
          gammaPDFReal (1 : ℝ) (rayleighAvgSNR 1 2 1)⁻¹ γ) (Ioi 0)) := by
  have h1 := ((thm_simo_bpsk_classification (N_c := 2) (N_s := 1) (by norm_num) zero_lt_one
    (P := 1) (Ω_c := 2) (Ω_s := 1) (σ := 1)
    zero_lt_one (by norm_num) zero_lt_one zero_lt_one).1
    ⟨by norm_num, by simp [rayleighAvgSNR_def]⟩).2 (Or.inl (by norm_num))
  have h2 := ((thm_simo_bpsk_classification (N_c := 1) (N_s := 2) zero_lt_one (by norm_num)
    (P := 1) (Ω_c := 1) (Ω_s := 2) (σ := 1)
    zero_lt_one zero_lt_one (by norm_num) zero_lt_one).2.1
    ⟨by norm_num, by simp [rayleighAvgSNR_def]⟩).2 (Or.inl (by norm_num))
  have h3 := (thm_simo_bpsk_classification (N_c := 2) (N_s := 2) (by norm_num) (by norm_num)
    (P := 1) (Ω_c := 1) (Ω_s := 1) (σ := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one).2.2.1 ⟨rfl, rfl⟩
  have h4 := (thm_simo_bpsk_classification (N_c := 2) (N_s := 1) (by norm_num) zero_lt_one
    (P := 1) (Ω_c := 1) (Ω_s := 2) (σ := 1)
    zero_lt_one zero_lt_one (by norm_num) zero_lt_one).2.2.2
    (Or.inl ⟨by norm_num, by simp [rayleighAvgSNR_def]⟩)
  exact ⟨h1.1, h2.1, h3.2, by simpa using h4⟩

end SIMOClassification

end Papers.arxiv_2605_31353

end
