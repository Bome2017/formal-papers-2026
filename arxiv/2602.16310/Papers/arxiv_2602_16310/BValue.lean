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

public import Papers.arxiv_2602_16310.UnivariateCI
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Efficient Computation of the b-Value (`sec:bvalue`)

Formalizes the b-value characterizations for symmetric fixed-length centered confidence intervals
and the three canonical univariate combined estimators in Appendix `sec:bvalue` of
`arXiv:2602.16310v1`.

## Main declarations

- **General symmetric fixed-length CI b-value characterization** (`Combine.tex:1083-1089`):
  `bValue_symmetric_eq_zero_of_le`, `bValue_symmetric_eq_top_of_forall_lt`,
  `bValue_symmetric_eq_of_strictMono`,
  `bValue_symmetric_exists_unique_of_continuousOn_strictMonoOn`.
- **Gaussian folded-normal convolution identity**:
  `integral_foldedNormalProb_mul_stdNormalPdf`, unifying the large-bias limits of both pretest and
  soft-thresholding coverage probabilities.
- **Precision-weighted b-value** (`thm:b_PW`): `thm_b_PW`.
- **Pretest b-value** (`thm:b_PT`): `tendsto_ptCoverageProb_right_atTop`,
  `exists_ptCoverageProb_lt_limit`, `exists_isMinOn_ptCoverageProb_Ici`,
  `measureReal_ptEstimator_le_abs_eq`, `thm_b_PT`.
- **Soft-thresholding b-value** (repaired `thm:b_ST` and Erratum #4 counterexamples):
  `stCoverageProbLimit`, `tendsto_stCoverageProb_right_atTop`, `stCoverageProbLimit_lt`,
  `measureReal_stEstimator_le_abs_eq`, `thm_b_ST`, `thm_b_ST_boundary_counterexample`,
  `thm_b_ST_boundary_counterexample_concrete`.

## Source correspondence

Appendix `sec:bvalue` (`Combine.tex:1079-1154`) and proofs (`Combine.tex:2336-2468`) of
`arXiv:2602.16310v1`.

## Formalization Notes

In `thm:b_ST` (`Combine.tex:1132-1153`, proof `2449-2452`), the condition for
$b^*_{\rm ST}(\zeta) = \infty$ is written with strict inequality
$\mathrm{P}_{\Delta/\sigma_0 = \infty}(|\tilde\tau_{\rm ST} - \tau| \le |\hat\tau_{\rm ST}| \mid
\hat\tau_{\rm ST}) > 1 - \zeta$. Because $b \mapsto P_{\rm ST}(L_0, b)$ is strictly decreasing on
$[0, \infty)$ whenever $L_0 > 0$, exact equality $P_{\rm ST}(L_0, \infty) = 1 - \zeta$ admits no
finite root $b \in [0, \infty)$ and forces $b^*_{\rm ST}(\zeta) = \infty$. Both the repaired
characterization (`thm_b_ST`) and compiling counterexamples (`thm_b_ST_boundary_counterexample`,
`thm_b_ST_boundary_counterexample_concrete`) are proved below.
-/

public section

namespace Papers.arxiv_2602_16310

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

/-! ### General Symmetric Fixed-Length CI b-Value Characterization (`Combine.tex:1083-1089`) -/

/-- For a symmetric fixed-length CI $[-c(b, \zeta), c(b, \zeta)]$, if $|\hat\tau| \le c(0, \zeta)$
then $b^*(\zeta) = 0$ (`Combine.tex:1088`). -/
theorem bValue_symmetric_eq_zero_of_le {ζ : ℝ} {est : ℝ → ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    {t₀ t₁ : ℝ} (hle : |est t₀ t₁| ≤ c 0 ζ) :
    bValue ζ est (fun b ζ _ _ ↦ Icc (-c b ζ) (c b ζ)) t₀ t₁ = 0 :=
  bValue_eq_zero_of_mem_zero (abs_le.mp hle)

/-- For a symmetric fixed-length CI $[-c(b, \zeta), c(b, \zeta)]$, if $c(b, \zeta) < |\hat\tau|$
for all $b \ge 0$, then $b^*(\zeta) = \infty$ (`Combine.tex:1088`). -/
theorem bValue_symmetric_eq_top_of_forall_lt {ζ : ℝ} {est : ℝ → ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    {t₀ t₁ : ℝ} (hlt : ∀ b : ℝ, 0 ≤ b → c b ζ < |est t₀ t₁|) :
    bValue ζ est (fun b ζ _ _ ↦ Icc (-c b ζ) (c b ζ)) t₀ t₁ = ⊤ :=
  bValue_eq_top_of_forall_notMem fun r hr hmem ↦
    not_lt_of_ge (abs_le.mpr hmem) (hlt r hr)

/-- If $b \mapsto c(b, \zeta)$ is strictly increasing on $[0, \infty)$ and $b^* \ge 0$ solves
$c(b^*, \zeta) = |\hat\tau|$, then $b^*(\zeta) = b^*$ and $b^*$ is the unique nonnegative root
(`Combine.tex:1088`). -/
theorem bValue_symmetric_eq_of_strictMono {ζ : ℝ} {est : ℝ → ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    {t₀ t₁ bStar : ℝ} (hmono : StrictMonoOn (fun b ↦ c b ζ) (Ici 0))
    (hbStar : 0 ≤ bStar) (hroot : c bStar ζ = |est t₀ t₁|) :
    bValue ζ est (fun b ζ _ _ ↦ Icc (-c b ζ) (c b ζ)) t₀ t₁ = ENNReal.ofReal bStar ∧
      ∀ b : ℝ, 0 ≤ b → c b ζ = |est t₀ t₁| → b = bStar := by
  constructor
  · rw [bValue_symmetric_eq]
    refine le_antisymm ?_ ?_
    · exact sInf_le ⟨bStar, hbStar, rfl, hroot.ge⟩
    · refine le_sInf ?_
      rintro x ⟨r, hr, rfl, hle⟩
      have hbr : bStar ≤ r := (hmono.le_iff_le hbStar hr).mp (hroot.trans_le hle)
      exact ENNReal.ofReal_le_ofReal hbr
  · intro b hb hcb
    exact hmono.injOn hb hbStar (hcb.trans hroot.symm)

/-- If $b \mapsto c(b, \zeta)$ is continuous and strictly increasing on $[0, \infty)$ with
$c(0, \zeta) \le |\hat\tau| \le c(b_1, \zeta)$ for some $b_1 \ge 0$, then there exists a unique
$b^* \ge 0$ solving $c(b^*, \zeta) = |\hat\tau|$, and $b^*(\zeta) = b^*$ (`Combine.tex:1088`). -/
theorem bValue_symmetric_exists_unique_of_continuousOn_strictMonoOn {ζ : ℝ}
    {est : ℝ → ℝ → ℝ} {c : ℝ → ℝ → ℝ} {t₀ t₁ b₁ : ℝ}
    (hcont : ContinuousOn (fun b ↦ c b ζ) (Ici 0))
    (hmono : StrictMonoOn (fun b ↦ c b ζ) (Ici 0))
    (hlow : c 0 ζ ≤ |est t₀ t₁|) (hb₁ : 0 ≤ b₁) (hhigh : |est t₀ t₁| ≤ c b₁ ζ) :
    (∃! b : ℝ, 0 ≤ b ∧ c b ζ = |est t₀ t₁|) ∧
      ∀ b : ℝ, 0 ≤ b → c b ζ = |est t₀ t₁| →
        bValue ζ est (fun b ζ _ _ ↦ Icc (-c b ζ) (c b ζ)) t₀ t₁ = ENNReal.ofReal b := by
  obtain ⟨bStar, hbStar_mem, hroot⟩ :=
    intermediate_value_Icc hb₁ (hcont.mono Icc_subset_Ici_self) ⟨hlow, hhigh⟩
  obtain ⟨hbval, huniq⟩ := bValue_symmetric_eq_of_strictMono hmono hbStar_mem.1 hroot
  refine ⟨⟨bStar, ⟨hbStar_mem.1, hroot⟩, fun b ⟨hb, hcb⟩ ↦ huniq b hb hcb⟩, ?_⟩
  intro b hb hcb
  rw [huniq b hb hcb, hbval]

/-! ### Private Helpers: Scaling, Dominated Convergence, Derivative Calculus, and Root Infima -/

private lemma rpow_neg_half_mul_eq {γ σ₀ : ℝ} (hγ : 0 < γ) :
    (1 + γ) ^ (-(1 : ℝ) / 2) * σ₀ = σ₀ / √(1 + γ) := by
  rw [neg_div, Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + γ), ← Real.sqrt_eq_rpow,
    div_eq_mul_inv, mul_comm]

private lemma scaled_abs_le_iff {γ σ₀ x L : ℝ} (hγ : 0 < γ) (h₀ : 0 < σ₀) :
    |x| ≤ L / √(1 + γ) * σ₀ ↔ |x| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀) ≤ L := by
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < σ₀ / √(1 + γ) := div_pos h₀ h1γ
  rw [rpow_neg_half_mul_eq hγ, div_le_iff₀ hden]
  have heq : L * (σ₀ / √(1 + γ)) = L / √(1 + γ) * σ₀ := by ring
  rw [heq]

private lemma scaled_abs_eq_mul {γ σ₀ x : ℝ} (hγ : 0 < γ) (h₀ : 0 < σ₀) :
    (|x| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)) / √(1 + γ) * σ₀ = |x| := by
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  rw [rpow_neg_half_mul_eq hγ]
  field_simp

private lemma integrable_foldedNormalProb_mul_pdf {h : ℝ → ℝ} (hh : Measurable h) (L : ℝ) :
    Integrable (fun u ↦ foldedNormalProb L (h u) * stdNormalPdf u) := by
  refine integrable_stdNormalPdf.mono'
    ((((continuous_foldedNormalProb.comp (continuous_const.prodMk continuous_id)).measurable.comp
      hh).mul continuous_stdNormalPdf.measurable).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos u)]
  simpa using mul_le_mul_of_nonneg_right
    (abs_foldedNormalProb_le_one L (h u)) (stdNormalPdf_pos u).le

private lemma tendsto_setIntegral_Iio_atBot {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun x ↦ ∫ u in Iio x, g u) atBot (𝓝 0) := by
  rw [show (fun x : ℝ ↦ ∫ u in Iio x, g u) = fun x ↦ ∫ u, (Iio x).indicator g u from
    funext fun x ↦ (integral_indicator measurableSet_Iio).symm,
    show (0 : ℝ) = ∫ _u : ℝ, (0 : ℝ) from (integral_zero ℝ ℝ).symm]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖g u‖)
    (Eventually.of_forall fun x ↦ hg.aestronglyMeasurable.indicator measurableSet_Iio)
    (Eventually.of_forall fun x ↦ ae_of_all _ fun u ↦ ?_)
    hg.norm (ae_of_all _ fun u ↦ ?_)
  · by_cases hu : u ∈ Iio x
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, norm_zero]; exact norm_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot u] with x hx
    rw [indicator_of_notMem (not_lt.mpr hx)]

private lemma tendsto_setIntegral_Ioi_atBot {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun x ↦ ∫ u in Ioi x, g u) atBot (𝓝 (∫ u, g u)) := by
  rw [show (fun x : ℝ ↦ ∫ u in Ioi x, g u) = fun x ↦ ∫ u, (Ioi x).indicator g u from
    funext fun x ↦ (integral_indicator measurableSet_Ioi).symm]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖g u‖)
    (Eventually.of_forall fun x ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun x ↦ ae_of_all _ fun u ↦ ?_)
    hg.norm (ae_of_all _ fun u ↦ ?_)
  · by_cases hu : u ∈ Ioi x
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, norm_zero]; exact norm_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot u] with x hx
    rw [indicator_of_mem hx]

private lemma tendsto_const_sub_mul_atBot {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun t : ℝ ↦ c - a * t) atTop atBot := by
  have heq : (fun t : ℝ ↦ c - a * t) = (fun x : ℝ ↦ c + x) ∘ (fun t : ℝ ↦ -(a * t)) := by
    funext t; dsimp only [Function.comp]; ring
  rw [heq]
  exact (tendsto_atBot_add_const_left (α := ℝ) atBot c tendsto_id).comp
    (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop ha tendsto_id))

private lemma hasDerivAt_stdNormalPdf (x : ℝ) :
    HasDerivAt stdNormalPdf (-x * stdNormalPdf x) x := by
  have hfn : stdNormalPdf = fun t : ℝ ↦ (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) := by
    funext t
    rw [stdNormalPdf_def, gaussianPDFReal]
    simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hdiv : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-(2 * x) / 2) x :=
      hsq.neg.div_const 2
    convert hdiv using 1
    ring
  have h2 := (h1.exp).const_mul (√(2 * π))⁻¹
  convert h2 using 1
  ring

private lemma strictAntiOn_mul_stdNormalPdf_Ici_one :
    StrictAntiOn (fun x : ℝ ↦ x * stdNormalPdf x) (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    (continuous_id.mul continuous_stdNormalPdf).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  have hd : HasDerivAt (fun t : ℝ ↦ t * stdNormalPdf t) ((1 - x ^ 2) * stdNormalPdf x) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * stdNormalPdf t)
        (1 * stdNormalPdf x + x * (-x * stdNormalPdf x)) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_stdNormalPdf x)
    have heq : 1 * stdNormalPdf x + x * (-x * stdNormalPdf x) =
        (1 - x ^ 2) * stdNormalPdf x := by ring
    rwa [heq] at hmul
  rw [hd.deriv]
  have hneg : 1 - x ^ 2 < 0 := by nlinarith
  exact mul_neg_of_neg_of_pos hneg (stdNormalPdf_pos x)

private lemma strictMonoOn_deriv_foldedNormalProb_right {L : ℝ} (hL : 0 < L) :
    StrictMonoOn (fun μ : ℝ ↦ stdNormalPdf (L + μ) - stdNormalPdf (L - μ)) (Ici (L + 1)) := by
  have hcont : Continuous (fun μ : ℝ ↦ stdNormalPdf (L + μ) - stdNormalPdf (L - μ)) :=
    (continuous_stdNormalPdf.comp (continuous_const.add continuous_id)).sub
      (continuous_stdNormalPdf.comp (continuous_const.sub continuous_id))
  refine strictMonoOn_of_deriv_pos (convex_Ici (L + 1)) hcont.continuousOn fun μ hμ ↦ ?_
  rw [interior_Ici, mem_Ioi] at hμ
  have hd1 : HasDerivAt (fun m ↦ stdNormalPdf (L + m))
      (-(L + μ) * stdNormalPdf (L + μ) * 1) μ :=
    (hasDerivAt_stdNormalPdf (L + μ)).comp μ ((hasDerivAt_id μ).const_add L)
  have hd2 : HasDerivAt (fun m ↦ stdNormalPdf (L - m))
      (-(L - μ) * stdNormalPdf (L - μ) * (-1)) μ :=
    (hasDerivAt_stdNormalPdf (L - μ)).comp μ ((hasDerivAt_id μ).const_sub L)
  have hd : HasDerivAt (fun m ↦ stdNormalPdf (L + m) - stdNormalPdf (L - m))
      (-(L + μ) * stdNormalPdf (L + μ) * 1 - -(L - μ) * stdNormalPdf (L - μ) * (-1)) μ :=
    hd1.sub hd2
  rw [hd.deriv]
  have hpdf_neg : stdNormalPdf (L - μ) = stdNormalPdf (μ - L) := by
    rw [← stdNormalPdf_neg]; congr 1; ring
  have hval : -(L + μ) * stdNormalPdf (L + μ) * 1 - -(L - μ) * stdNormalPdf (L - μ) * (-1) =
      (μ - L) * stdNormalPdf (μ - L) - (μ + L) * stdNormalPdf (μ + L) := by
    rw [hpdf_neg, show L + μ = μ + L by ring]; ring
  rw [hval]
  have hlt := strictAntiOn_mul_stdNormalPdf_Ici_one
    (show (1 : ℝ) ≤ μ - L by linarith) (show (1 : ℝ) ≤ μ + L by linarith) (by linarith)
  linarith

private lemma foldedNormalProb_strictConvex_step {L M d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (hM : L + 1 < M - d) :
    foldedNormalProb L M - foldedNormalProb L (M + d) <
      foldedNormalProb L (M - d) - foldedNormalProb L M := by
  have hcont : Continuous (foldedNormalProb L) :=
    continuous_foldedNormalProb.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope (foldedNormalProb L)
    (fun x ↦ stdNormalPdf (L + x) - stdNormalPdf (L - x)) (by linarith : M - d < M)
    hcont.continuousOn (fun x _ ↦ hasDerivAt_foldedNormalProb_right L x)
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope (foldedNormalProb L)
    (fun x ↦ stdNormalPdf (L + x) - stdNormalPdf (L - x)) (by linarith : M < M + d)
    hcont.continuousOn (fun x _ ↦ hasDerivAt_foldedNormalProb_right L x)
  have hlt_deriv : stdNormalPdf (L + ξ₁) - stdNormalPdf (L - ξ₁) <
      stdNormalPdf (L + ξ₂) - stdNormalPdf (L - ξ₂) :=
    strictMonoOn_deriv_foldedNormalProb_right hL
      (show L + 1 ≤ ξ₁ by linarith [hξ₁.1])
      (show L + 1 ≤ ξ₂ by linarith [hξ₁.1, hξ₁.2, hξ₂.1])
      (by linarith [hξ₁.2, hξ₂.1])
  rw [hslope₁, hslope₂, show M - (M - d) = d by ring, show M + d - M = d by ring,
    div_lt_div_iff_of_pos_right hd] at hlt_deriv
  linarith

private lemma integral_split_three_local {g : ℝ → ℝ} (hg : Integrable g) {a b : ℝ} (hab : a ≤ b) :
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

private lemma exists_min_ptCoverageProb_Icc {b γ α : ℝ} (hb : 0 ≤ b) (L : ℝ) :
    ∃ t₀ ∈ Icc 0 b, ptCoverageProb γ α L t₀ = sInf ((ptCoverageProb γ α L) '' Icc 0 b) ∧
      ∀ t ∈ Icc 0 b, ptCoverageProb γ α L t₀ ≤ ptCoverageProb γ α L t := by
  have hcont : ContinuousOn (fun t ↦ ptCoverageProb γ α L t) (Icc 0 b) :=
    ((continuous_ptCoverageProb γ α).comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb) hcont
  refine ⟨t₀, ht₀, le_antisymm
    (le_csInf ⟨_, ⟨t₀, ht₀, rfl⟩⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin ht)
    (csInf_le ⟨ptCoverageProb γ α L t₀, fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin ht⟩ ⟨t₀, ht₀, rfl⟩),
    fun t ht ↦ hmin ht⟩

private lemma strictMono_sInf_ptCoverageProb_left {b γ α : ℝ} (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMono (fun L ↦ sInf ((ptCoverageProb γ α L) '' Icc 0 b)) := by
  intro L₁ L₂ hlt
  obtain ⟨t₂, ht₂, hmin₂, _⟩ := exists_min_ptCoverageProb_Icc (γ := γ) (α := α) hb L₂
  obtain ⟨t₁, _, _, hle₁⟩ := exists_min_ptCoverageProb_Icc (γ := γ) (α := α) hb L₁
  calc sInf ((ptCoverageProb γ α L₁) '' Icc 0 b)
      ≤ ptCoverageProb γ α L₁ t₂ :=
        csInf_le ⟨ptCoverageProb γ α L₁ t₁, fun _ ⟨t, ht, h⟩ ↦ h ▸ hle₁ t ht⟩ ⟨t₂, ht₂, rfl⟩
    _ < ptCoverageProb γ α L₂ t₂ := strictMono_ptCoverageProb_left hα0 hα1 t₂ hlt
    _ = sInf ((ptCoverageProb γ α L₂) '' Icc 0 b) := hmin₂

private lemma continuousOn_runningMin_Ici {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun b : ℝ ↦ sInf (f '' Icc 0 b)) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro b₀ hb₀ ε hε
  have hmin_att : ∀ b : ℝ, 0 ≤ b →
      ∃ t ∈ Icc 0 b, f t = sInf (f '' Icc 0 b) ∧ ∀ s ∈ Icc 0 b, f t ≤ f s := fun b hb ↦ by
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb) hf.continuousOn
    exact ⟨t, ht, le_antisymm
      (le_csInf ⟨_, ⟨t, ht, rfl⟩⟩ fun _ ⟨s, hs, h⟩ ↦ h ▸ hmin hs)
      (csInf_le ⟨f t, fun _ ⟨s, hs, h⟩ ↦ h ▸ hmin hs⟩ ⟨t, ht, rfl⟩), fun s hs ↦ hmin hs⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (by positivity)
  refine ⟨δ, hδpos, fun b hb hdist ↦ ?_⟩
  obtain ⟨t₀, ht₀, hm₀, hle₀⟩ := hmin_att b₀ hb₀
  obtain ⟨t₁, ht₁, hm₁, hle₁⟩ := hmin_att b hb
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total b₀ b with hle | hle
  · have hmono : sInf (f '' Icc 0 b) ≤ sInf (f '' Icc 0 b₀) := by
      rw [← hm₁, ← hm₀]
      exact hle₁ t₀ ⟨ht₀.1, ht₀.2.trans hle⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
    by_cases ht : t₁ ≤ b₀
    · have heq : sInf (f '' Icc 0 b₀) ≤ sInf (f '' Icc 0 b) := by
        rw [← hm₀, ← hm₁]; exact hle₀ t₁ ⟨ht₁.1, ht⟩
      linarith
    · push Not at ht
      have hdt : dist t₁ b₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [ht₁.2, (abs_lt.mp hdist).2]
      have hft := hδ hdt
      rw [Real.dist_eq] at hft
      have hfb₀ : sInf (f '' Icc 0 b₀) ≤ f b₀ := by
        rw [← hm₀]; exact hle₀ b₀ ⟨hb₀, le_rfl⟩
      linarith [(abs_lt.mp hft).1, hm₁]
  · have hmono : sInf (f '' Icc 0 b₀) ≤ sInf (f '' Icc 0 b) := by
      rw [← hm₀, ← hm₁]
      exact hle₀ t₁ ⟨ht₁.1, ht₁.2.trans hle⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    by_cases ht : t₀ ≤ b
    · have heq : sInf (f '' Icc 0 b) ≤ sInf (f '' Icc 0 b₀) := by
        rw [← hm₁, ← hm₀]; exact hle₁ t₀ ⟨ht₀.1, ht⟩
      linarith
    · push Not at ht
      have hdt : dist t₀ b₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht₀.2])]; linarith [(abs_lt.mp hdist).1]
      have hft := hδ hdt
      have hfb := hδ (x := b) (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at hft hfb
      have hfb_le : sInf (f '' Icc 0 b) ≤ f b := by
        rw [← hm₁]; exact hle₁ b ⟨hb, le_rfl⟩
      linarith [(abs_lt.mp hft).1, (abs_lt.mp hfb).2, hm₀]

private lemma bValue_eq_of_strictAnti_level {ζ : ℝ} {est : ℝ → ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ → Set ℝ} {t₀ t₁ : ℝ} {f : ℝ → ℝ}
    (hequiv : ∀ r : ℝ, 0 ≤ r → (est t₀ t₁ ∈ I r ζ t₀ t₁ ↔ f r ≤ 1 - ζ))
    (hanti : StrictAntiOn f (Ici 0)) {bStar : ℝ} (hbStar : 0 ≤ bStar) (hroot : f bStar = 1 - ζ) :
    bValue ζ est I t₀ t₁ = ENNReal.ofReal bStar := by
  rw [bValue_def]
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨bStar, hbStar, rfl, (hequiv bStar hbStar).mpr hroot.le⟩
  · refine le_sInf ?_
    rintro x ⟨r, hr, rfl, hmem⟩
    have hle : f r ≤ f bStar := ((hequiv r hr).mp hmem).trans_eq hroot.symm
    exact ENNReal.ofReal_le_ofReal ((hanti.le_iff_ge hr hbStar).mp hle)

/-! ### Gaussian Folded-Normal Convolution Identity -/

/-- Exact Gaussian convolution identity for folded-normal probabilities: for $\gamma > 0$,
$L \ge 0$, and $\delta \in \mathbb{R}$,
$$\int_{-\infty}^{\infty} H\big(L, \sqrt{\gamma}(u - \delta)\big)\,\phi(u)\,\mathrm{d}u
  = H\!\left(\frac{L}{\sqrt{1+\gamma}},\, \sqrt{\frac{\gamma}{1+\gamma}}\,\delta\right).$$ -/
theorem integral_foldedNormalProb_mul_stdNormalPdf {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (δ : ℝ) :
    ∫ u, foldedNormalProb L (√γ * (u - δ)) * stdNormalPdf u =
      foldedNormalProb (L / √(1 + γ)) (√(γ / (1 + γ)) * δ) := by
  set ν : Measure ℝ := gaussianReal 0 1
  set P : Measure (ℝ × ℝ) := ν.prod ν
  set f : ℝ → ℝ := fun u ↦ √γ * (u - δ)
  set S : Set (ℝ × ℝ) := {z : ℝ × ℝ | |z.1 + f z.2| ≤ L}
  have hf_meas : Measurable f := by unfold f; fun_prop
  have hS : MeasurableSet S :=
    measurableSet_le
      (continuous_abs.measurable.comp (measurable_fst.add (hf_meas.comp measurable_snd)))
      measurable_const
  have hLHS : P.real S = ∫ u, foldedNormalProb L (f u) * stdNormalPdf u := by
    have hsec : ∀ u : ℝ,
        ν ((fun x ↦ (x, u)) ⁻¹' S) = ENNReal.ofReal (foldedNormalProb L (f u)) := by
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
          hf_meas).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
          simpa [Real.norm_eq_abs] using abs_foldedNormalProb_le_one L (f u))
    rw [measureReal_def, Measure.prod_apply_symm hS, lintegral_congr hsec,
      ← ofReal_integral_eq_lintegral_ofReal hint_fn
        (ae_of_all _ fun u ↦ foldedNormalProb_nonneg hL (f u)),
      ENNReal.toReal_ofReal (integral_nonneg fun u ↦ foldedNormalProb_nonneg hL (f u)),
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [smul_eq_mul, mul_comm, stdNormalPdf_def])
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  set a : ℝ := 1 / √(1 + γ)
  set b : ℝ := √(γ / (1 + γ))
  set m : ℝ := -(b * δ)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity), ← add_div]
    exact div_self (by linarith)
  have hlin : P.map (fun z : ℝ × ℝ ↦ a * z.1 + b * z.2 + m) = gaussianReal m 1 := by
    have hcomp : (fun z : ℝ × ℝ ↦ a * z.1 + b * z.2 + m) =
        (fun y : ℝ ↦ y + m) ∘ (fun z : ℝ × ℝ ↦ a * z.1 + b * z.2) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      TauCeti.Probability.gaussianReal_map_linear_combination a b hab,
      gaussianReal_map_add_const]
    simp
  have hS_pre : S = (fun z : ℝ × ℝ ↦ a * z.1 + b * z.2 + m) ⁻¹' {y : ℝ | |y| ≤ L / √(1 + γ)} := by
    ext z
    simp only [S, f, mem_ofPred_eq, mem_preimage]
    have hval : (z.1 + √γ * (z.2 - δ)) / √(1 + γ) = a * z.1 + b * z.2 + m := by
      dsimp only [a, b, m]
      rw [Real.sqrt_div hγ.le]
      field_simp
      ring
    rw [← hval, abs_div, abs_of_pos h1γ, div_le_div_iff_of_pos_right h1γ]
  have hRHS : P.real S = foldedNormalProb (L / √(1 + γ)) (b * δ) := by
    rw [hS_pre, ← map_measureReal_apply (by fun_prop)
        (measurableSet_le continuous_abs.measurable measurable_const),
      hlin, measureReal_abs_le_gaussianReal_one m (by positivity),
      show m = -(b * δ) from rfl, foldedNormalProb_neg]
  exact hLHS.symm.trans hRHS

/-! ### Theorem `thm:b_PW`: Precision-Weighted Estimator b-Value (`Combine.tex:1094-1103`) -/

/-- Exact characterization of the precision-weighted b-value $b^*_{\rm PW}(\zeta)$
(Theorem `thm:b_PW`, `Combine.tex:1094-1103`, proof `2336-2374`). -/
theorem thm_b_PW {σ₀ σ₁ ζ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (t₀ t₁ : ℝ) :
    let γ := varianceRatio σ₀ σ₁
    let L₀ := |pwEstimator t₀ t₁ σ₀ σ₁| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
    (foldedNormalProb L₀ 0 < 1 - ζ →
      bValue ζ (fun a b ↦ pwEstimator a b σ₀ σ₁) (pwCI σ₀ σ₁) t₀ t₁ = 0) ∧
    (1 - ζ ≤ foldedNormalProb L₀ 0 →
      (∃! b : ℝ, 0 ≤ b ∧ foldedNormalProb L₀ (γ / √(1 + γ) * b) = 1 - ζ) ∧
        ∀ b : ℝ, 0 ≤ b → foldedNormalProb L₀ (γ / √(1 + γ) * b) = 1 - ζ →
          bValue ζ (fun a b ↦ pwEstimator a b σ₀ σ₁) (pwCI σ₀ σ₁) t₀ t₁ = ENNReal.ofReal b) := by
  set γ := varianceRatio σ₀ σ₁
  set L₀ := |pwEstimator t₀ t₁ σ₀ σ₁| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hc : 0 < γ / √(1 + γ) := by positivity
  have hL₀_nonneg : 0 ≤ L₀ := by
    dsimp only [L₀]; rw [rpow_neg_half_mul_eq hγ]; positivity
  have hequiv : ∀ b : ℝ, 0 ≤ b →
      (pwEstimator t₀ t₁ σ₀ σ₁ ∈ pwCI σ₀ σ₁ b ζ t₀ t₁ ↔
        foldedNormalProb L₀ (γ / √(1 + γ) * b) ≤ 1 - ζ) := by
    intro b _
    rw [pwCI_def, mem_Icc, ← abs_le, scaled_abs_le_iff hγ h₀,
      ← (strictMono_foldedNormalProb_left (γ / √(1 + γ) * b)).le_iff_le,
      foldedNormalProb_pwHalfLength hζ0 hζ1]
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · exact bValue_eq_zero_of_mem_zero ((hequiv 0 le_rfl).mpr (by simpa using hlt.le))
  · have hL₀_pos : 0 < L₀ := by
      rcases hL₀_nonneg.eq_or_lt with hzero | hpos
      · change 1 - ζ ≤ foldedNormalProb L₀ 0 at hge
        rw [← hzero, foldedNormalProb_zero_left] at hge; linarith
      · exact hpos
    let f : ℝ → ℝ := fun b ↦ foldedNormalProb L₀ (γ / √(1 + γ) * b)
    have hf_cont : Continuous f :=
      continuous_foldedNormalProb.comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))
    have hf_anti : StrictAntiOn f (Ici 0) := by
      intro b₁ hb₁ b₂ hb₂ hlt
      exact strictAntiOn_foldedNormalProb_Ici hL₀_pos
        (mul_nonneg hc.le hb₁) (mul_nonneg hc.le hb₂) (mul_lt_mul_of_pos_left hlt hc)
    have hf_tend : Tendsto f atTop (𝓝 0) :=
      (tendsto_foldedNormalProb_right_atTop L₀).comp (Tendsto.const_mul_atTop hc tendsto_id)
    obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
      (hf_tend.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 - ζ by linarith)))
    set B := max B₀ 0
    have hB_nonneg : 0 ≤ B := le_max_right B₀ 0
    have hfB : f B ≤ 1 - ζ := (hB₀ B (le_max_left B₀ 0)).le
    have hf0 : 1 - ζ ≤ f 0 := by simpa [f] using hge
    obtain ⟨bStar, hbStar_mem, hroot⟩ :=
      intermediate_value_Icc' hB_nonneg hf_cont.continuousOn ⟨hfB, hf0⟩
    refine ⟨⟨bStar, ⟨hbStar_mem.1, hroot⟩,
      fun b ⟨hb, hfb⟩ ↦ hf_anti.injOn hb hbStar_mem.1 (hfb.trans hroot.symm)⟩, ?_⟩
    intro b hb hfb
    exact bValue_eq_of_strictAnti_level hequiv hf_anti hb hfb

/-! ### Theorem `thm:b_PT`: b-Value for the Pretest Estimator (`Combine.tex:1107-1128`) -/

/-- Large-bias limit of the pretest coverage probability:
$\lim_{t \to \infty} P_{\rm PT}(L, t) = H(L / \sqrt{1 + \gamma}, 0)$. -/
theorem tendsto_ptCoverageProb_right_atTop {γ α L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) :
    Tendsto (ptCoverageProb γ α L) atTop (𝓝 (foldedNormalProb (L / √(1 + γ)) 0)) := by
  set c := stdNormalUpperQuantile (α / 2)
  set a := √(γ / (1 + γ))
  set b := γ / √(1 + γ)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  let g : ℝ → ℝ := fun u ↦ foldedNormalProb L (-√γ * u) * stdNormalPdf u
  have hg_int : Integrable g := integrable_foldedNormalProb_mul_pdf (by fun_prop) L
  have h1 : Tendsto (fun t : ℝ ↦ foldedNormalProb c (a * t) * foldedNormalProb L (b * t))
      atTop (𝓝 (0 * 0)) :=
    ((tendsto_foldedNormalProb_right_atTop c).comp (Tendsto.const_mul_atTop ha tendsto_id)).mul
      ((tendsto_foldedNormalProb_right_atTop L).comp (Tendsto.const_mul_atTop hb tendsto_id))
  have h2 : Tendsto (fun t : ℝ ↦ ∫ u in Iio (-c - a * t), g u) atTop (𝓝 0) :=
    (tendsto_setIntegral_Iio_atBot hg_int).comp (tendsto_const_sub_mul_atBot ha (-c))
  have h3 : Tendsto (fun t : ℝ ↦ ∫ u in Ioi (c - a * t), g u) atTop (𝓝 (∫ u, g u)) :=
    (tendsto_setIntegral_Ioi_atBot hg_int).comp (tendsto_const_sub_mul_atBot ha c)
  have hint_eq : ∫ u, g u = foldedNormalProb (L / √(1 + γ)) 0 := by
    have hcongr : g = fun u ↦ foldedNormalProb L (√γ * (u - 0)) * stdNormalPdf u := by
      funext u; dsimp only [g]
      rw [sub_zero, neg_mul, foldedNormalProb_neg]
    rw [hcongr, integral_foldedNormalProb_mul_stdNormalPdf hγ hL 0, mul_zero]
  have hsum := (h1.add h2).add h3
  rw [mul_zero, add_zero, zero_add, hint_eq] at hsum
  have hfn : ptCoverageProb γ α L = fun t ↦
      foldedNormalProb c (a * t) * foldedNormalProb L (b * t) +
        (∫ u in Iio (-c - a * t), g u) + (∫ u in Ioi (c - a * t), g u) := by
    funext t; exact ptCoverageProb_def γ α L t
  rwa [hfn]

/-- For every $\gamma > 0$, $\alpha \in (0, 1)$, and $L > 0$, the pretest coverage probability
strictly dips below its large-bias limit at some finite $t_0 > 0$. -/
theorem exists_ptCoverageProb_lt_limit {γ α L : ℝ} (hγ : 0 < γ)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ptCoverageProb γ α L t₀ < foldedNormalProb (L / √(1 + γ)) 0 := by
  set c := stdNormalUpperQuantile (α / 2)
  set a := √(γ / (1 + γ))
  set b := γ / √(1 + γ)
  have hc : 0 < c := stdNormalUpperQuantile_half_pos hα0 hα1
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hsa : √γ * a = b := by
    dsimp only [a, b]; rw [Real.sqrt_div hγ.le, ← mul_div_assoc, Real.mul_self_sqrt hγ.le]
  set t₀ : ℝ := (L + 2 + √γ * c) / b
  have ht₀ : 0 < t₀ := by positivity
  refine ⟨t₀, ht₀, ?_⟩
  set M : ℝ := b * t₀
  have hM_eq : M = L + 2 + √γ * c := mul_div_cancel₀ _ hb.ne'
  let g : ℝ → ℝ := fun u ↦ foldedNormalProb L (-√γ * u) * stdNormalPdf u
  have hg_int : Integrable g := integrable_foldedNormalProb_mul_pdf (by fun_prop) L
  have hlim_eq : foldedNormalProb (L / √(1 + γ)) 0 = ∫ u, g u := by
    have hcongr : g = fun u ↦ foldedNormalProb L (√γ * (u - 0)) * stdNormalPdf u := by
      funext u; dsimp only [g]; rw [sub_zero, neg_mul, foldedNormalProb_neg]
    rw [hcongr, integral_foldedNormalProb_mul_stdNormalPdf hγ hL.le 0, mul_zero]
  have hdiff : ptCoverageProb γ α L t₀ - foldedNormalProb (L / √(1 + γ)) 0 =
      ∫ u in Icc (-c - a * t₀) (c - a * t₀),
        (foldedNormalProb L M - foldedNormalProb L (-√γ * u)) * stdNormalPdf u := by
    rw [ptCoverageProb_def, hlim_eq,
      integral_split_three_local hg_int (by linarith : -c - a * t₀ ≤ c - a * t₀)]
    have hmid : foldedNormalProb c (a * t₀) * foldedNormalProb L M =
        ∫ u in Icc (-c - a * t₀) (c - a * t₀), foldedNormalProb L M * stdNormalPdf u := by
      rw [integral_const_mul, integral_Icc_stdNormalPdf (by linarith), foldedNormalProb_def,
        mul_comm]
    have hsub : (∫ u in Icc (-c - a * t₀) (c - a * t₀),
          foldedNormalProb L M * stdNormalPdf u) -
        (∫ u in Icc (-c - a * t₀) (c - a * t₀), g u) =
        ∫ u in Icc (-c - a * t₀) (c - a * t₀),
          (foldedNormalProb L M - foldedNormalProb L (-√γ * u)) * stdNormalPdf u := by
      rw [← integral_sub (integrable_stdNormalPdf.const_mul _).integrableOn hg_int.integrableOn]
      exact setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by dsimp only [g]; ring
    linarith
  let F : ℝ → ℝ := fun v ↦
    (foldedNormalProb L M - foldedNormalProb L (M - √γ * v)) * stdNormalPdf (v - a * t₀)
  have hF_cont : Continuous F :=
    (continuous_const.sub (continuous_foldedNormalProb.comp
      (continuous_const.prodMk (by fun_prop)))).mul
      (continuous_stdNormalPdf.comp (by fun_prop))
  have hshift : ∫ u in Icc (-c - a * t₀) (c - a * t₀),
      (foldedNormalProb L M - foldedNormalProb L (-√γ * u)) * stdNormalPdf u =
      ∫ v in (0 : ℝ)..c, (F v + F (-v)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_comp_sub_right
        (fun u ↦ (foldedNormalProb L M - foldedNormalProb L (-√γ * u)) * stdNormalPdf u)
        (a * t₀)]
    have hcongr : ∀ v : ℝ,
        (foldedNormalProb L M - foldedNormalProb L (-√γ * (v - a * t₀))) *
          stdNormalPdf (v - a * t₀) = F v := fun v ↦ by
      dsimp only [F]
      congr 2
      have harg : -√γ * (v - a * t₀) = M - √γ * v := by
        dsimp only [M]; rw [← hsa]; ring
      rw [harg]
    simp_rw [hcongr]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (-c) 0) (hF_cont.intervalIntegrable 0 c)]
    have hrefl : ∫ v in (-c)..(0 : ℝ), F v = ∫ v in (0 : ℝ)..c, F (-v) := by
      have h := intervalIntegral.integral_comp_neg F (a := (0 : ℝ)) (b := c)
      rw [neg_zero] at h
      exact h.symm
    have hFn : Continuous (fun v : ℝ ↦ F (-v)) := hF_cont.comp continuous_neg
    rw [hrefl, add_comm,
      ← intervalIntegral.integral_add (hF_cont.intervalIntegrable 0 c)
        (hFn.intervalIntegrable 0 c)]
  have hneg_pointwise : ∀ v ∈ Ioc (0 : ℝ) c, F v + F (-v) < 0 := by
    intro v hv
    have hvpos : 0 < v := hv.1
    have hd : 0 < √γ * v := mul_pos (Real.sqrt_pos.mpr hγ) hvpos
    have hMd : L + 1 < M - √γ * v := by
      have hle : √γ * v ≤ √γ * c := mul_le_mul_of_nonneg_left hv.2 (Real.sqrt_nonneg γ)
      linarith
    have hconv := foldedNormalProb_strictConvex_step hL hd hMd
    have hB_pos : 0 < foldedNormalProb L M - foldedNormalProb L (M + √γ * v) := by
      have hanti := strictAntiOn_foldedNormalProb_Ici hL
        (by linarith : (0 : ℝ) ≤ M) (by linarith : (0 : ℝ) ≤ M + √γ * v) (by linarith)
      linarith
    have hpdf_lt : stdNormalPdf (-v - a * t₀) < stdNormalPdf (v - a * t₀) := by
      refine stdNormalPdf_lt_of_abs_lt ?_
      have hat : 0 < a * t₀ := mul_pos ha ht₀
      have hpos : 0 < v + a * t₀ := by linarith
      rw [show -v - a * t₀ = -(v + a * t₀) by ring, abs_neg, abs_of_pos hpos, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hpdf_pos : 0 < stdNormalPdf (-v - a * t₀) := stdNormalPdf_pos _
    dsimp only [F]
    rw [show M - √γ * -v = M + √γ * v by ring]
    nlinarith
  have hpos_int : 0 < ∫ v in (0 : ℝ)..c, -(F v + F (-v)) := by
    refine intervalIntegral.integral_pos hc
      ((hF_cont.add (hF_cont.comp continuous_neg)).neg.continuousOn)
      (fun v hv ↦ (neg_pos.mpr (hneg_pointwise v hv)).le)
      ⟨c / 2, ⟨by linarith, by linarith⟩, by
        have := hneg_pointwise (c / 2) ⟨by linarith, by linarith⟩; linarith⟩
  rw [intervalIntegral.integral_neg] at hpos_int
  linarith

/-- For every $\gamma > 0$, $\alpha \in (0, 1)$, and $L \ge 0$, the pretest coverage probability
$t \mapsto P_{\rm PT}(L, t)$ attains its global minimum on $[0, \infty)$. -/
theorem exists_isMinOn_ptCoverageProb_Ici {γ α L : ℝ} (hγ : 0 < γ)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 ≤ L) :
    ∃ tStar ∈ Ici (0 : ℝ), IsMinOn (ptCoverageProb γ α L) (Ici 0) tStar := by
  rcases hL.eq_or_lt with rfl | hLpos
  · exact ⟨0, le_rfl, fun t _ ↦ by simp⟩
  · obtain ⟨t₀, ht₀, hlt⟩ := exists_ptCoverageProb_lt_limit hγ hα0 hα1 hLpos
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      ((tendsto_ptCoverageProb_right_atTop hγ hL).eventually (Ioi_mem_nhds hlt))
    set T := max t₀ T₁
    have hT : 0 ≤ T := ht₀.le.trans (le_max_left t₀ T₁)
    have hcont : ContinuousOn (ptCoverageProb γ α L) (Icc 0 T) :=
      ((continuous_ptCoverageProb γ α).comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨tStar, htStar, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hcont
    refine ⟨tStar, htStar.1, fun t ht ↦ ?_⟩
    by_cases htT : t ≤ T
    · exact hmin ⟨ht, htT⟩
    · push Not at htT
      have hle₀ : ptCoverageProb γ α L tStar ≤ ptCoverageProb γ α L t₀ :=
        hmin ⟨ht₀.le, le_max_left t₀ T₁⟩
      have hgt₀ : ptCoverageProb γ α L t₀ < ptCoverageProb γ α L t :=
        hT₁ t ((le_max_right t₀ T₁).trans htT.le)
      exact hle₀.trans hgt₀.le

/-- Exact probabilistic representation of `ptCoverageProb` evaluated at the observed pretest
threshold $L_0 = |\hat\tau_{\rm PT}| / ((1 + \gamma)^{-1/2} \sigma_0)$
(`Combine.tex:1121-1127`). -/
theorem measureReal_ptEstimator_le_abs_eq {σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (t₀ t₁ τ t : ℝ) :
    let γ := varianceRatio σ₀ σ₁
    let L₀ := |ptEstimator t₀ t₁ σ₀ σ₁ α| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
    (bivariateLaw τ (σ₀ * t) σ₀ σ₁).real
      {x : ℝ × ℝ | |ptEstimator x.1 x.2 σ₀ σ₁ α - τ| ≤ |ptEstimator t₀ t₁ σ₀ σ₁ α|} =
      ptCoverageProb γ α L₀ t := by
  set γ := varianceRatio σ₀ σ₁
  set L₀ := |ptEstimator t₀ t₁ σ₀ σ₁ α| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; rw [rpow_neg_half_mul_eq hγ]; positivity
  have hrad : L₀ / √(1 + γ) * σ₀ = |ptEstimator t₀ t₁ σ₀ σ₁ α| := scaled_abs_eq_mul hγ h₀
  have h := measureReal_ptEstimator_eq (τ := τ) (Δ := σ₀ * t) (σ₀ := σ₀) (σ₁ := σ₁)
    (α := α) (L := L₀) h₀ h₁ hα0 hα1 hL₀
  rw [hrad, mul_div_cancel_left₀ t h₀.ne'] at h
  exact h

/-- Exact characterization of the pretest b-value $b^*_{\rm PT}(\zeta)$
(Theorem `thm:b_PT`, `Combine.tex:1107-1128`, proof `2376-2421`). -/
theorem thm_b_PT {σ₀ σ₁ α ζ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (t₀ t₁ : ℝ) :
    let γ := varianceRatio σ₀ σ₁
    let L₀ := |ptEstimator t₀ t₁ σ₀ σ₁ α| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
    let mInf := sInf ((ptCoverageProb γ α L₀) '' Ici 0)
    (∃ tStar : ℝ, 0 ≤ tStar ∧ ptCoverageProb γ α L₀ tStar = mInf ∧
      ∀ t : ℝ, 0 ≤ t → mInf ≤ ptCoverageProb γ α L₀ t) ∧
    (ptCoverageProb γ α L₀ 0 < 1 - ζ →
      bValue ζ (fun a b ↦ ptEstimator a b σ₀ σ₁ α) (ptCI σ₀ σ₁ α) t₀ t₁ = 0) ∧
    (1 - ζ < mInf →
      bValue ζ (fun a b ↦ ptEstimator a b σ₀ σ₁ α) (ptCI σ₀ σ₁ α) t₀ t₁ = ⊤) ∧
    (mInf ≤ 1 - ζ → 1 - ζ ≤ ptCoverageProb γ α L₀ 0 →
      ∃ bStar : ℝ, 0 ≤ bStar ∧
        bValue ζ (fun a b ↦ ptEstimator a b σ₀ σ₁ α) (ptCI σ₀ σ₁ α) t₀ t₁ =
          ENNReal.ofReal bStar ∧
        sInf ((ptCoverageProb γ α L₀) '' Icc 0 bStar) = 1 - ζ ∧
        ∀ b : ℝ, 0 ≤ b → sInf ((ptCoverageProb γ α L₀) '' Icc 0 b) = 1 - ζ → bStar ≤ b) ∧
    (∀ τ t : ℝ, (bivariateLaw τ (σ₀ * t) σ₀ σ₁).real
      {x : ℝ × ℝ | |ptEstimator x.1 x.2 σ₀ σ₁ α - τ| ≤ |ptEstimator t₀ t₁ σ₀ σ₁ α|} =
      ptCoverageProb γ α L₀ t) := by
  set γ := varianceRatio σ₀ σ₁
  set L₀ := |ptEstimator t₀ t₁ σ₀ σ₁ α| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
  set mInf := sInf ((ptCoverageProb γ α L₀) '' Ici 0)
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; rw [rpow_neg_half_mul_eq hγ]; positivity
  obtain ⟨tStar, htStar, hmin_Ici⟩ := exists_isMinOn_ptCoverageProb_Ici hγ hα0 hα1 hL₀
  have hmin_eq : ptCoverageProb γ α L₀ tStar = mInf := by
    refine le_antisymm
      (le_csInf ⟨_, ⟨tStar, htStar, rfl⟩⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin_Ici ht)
      (csInf_le ⟨ptCoverageProb γ α L₀ tStar, fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin_Ici ht⟩
        ⟨tStar, htStar, rfl⟩)
  have hmin_le : ∀ t : ℝ, 0 ≤ t → mInf ≤ ptCoverageProb γ α L₀ t := fun t ht ↦
    hmin_eq ▸ hmin_Ici ht
  let g : ℝ → ℝ := fun b ↦ sInf ((ptCoverageProb γ α L₀) '' Icc 0 b)
  have hg0 : g 0 = ptCoverageProb γ α L₀ 0 := by
    simp [g, Icc_self]
  have hgmInf_le : ∀ b : ℝ, 0 ≤ b → mInf ≤ g b := fun b hb ↦
    le_csInf ⟨_, ⟨0, ⟨le_rfl, hb⟩, rfl⟩⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin_le t ht.1
  have hgtStar : g tStar = mInf := by
    refine le_antisymm ?_ (hgmInf_le tStar htStar)
    rw [← hmin_eq]
    exact csInf_le ⟨mInf, fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin_le t ht.1⟩ ⟨tStar, ⟨htStar, le_rfl⟩, rfl⟩
  have hequiv : ∀ b : ℝ, 0 ≤ b →
      (ptEstimator t₀ t₁ σ₀ σ₁ α ∈ ptCI σ₀ σ₁ α b ζ t₀ t₁ ↔ g b ≤ 1 - ζ) := by
    intro b hb
    rw [ptCI_def, mem_Icc, ← abs_le, scaled_abs_le_iff hγ h₀,
      ← (strictMono_sInf_ptCoverageProb_left hb hα0 hα1).le_iff_le,
      sInf_ptCoverageProb_ptHalfLength hb hζ0 hζ1 hγ hα0 hα1]
  refine ⟨⟨tStar, htStar, hmin_eq, hmin_le⟩, fun hlt0 ↦ ?_, fun hltInf ↦ ?_,
    fun hle1 hle2 ↦ ?_, fun τ t ↦ measureReal_ptEstimator_le_abs_eq h₀ h₁ hα0 hα1 t₀ t₁ τ t⟩
  · exact bValue_eq_zero_of_mem_zero ((hequiv 0 le_rfl).mpr (by rw [hg0]; exact hlt0.le))
  · exact bValue_eq_top_of_forall_notMem fun r hr hmem ↦
      not_lt_of_ge ((hequiv r hr).mp hmem) (hltInf.trans_le (hgmInf_le r hr))
  · set S : Set ℝ := {b : ℝ | 0 ≤ b ∧ g b ≤ 1 - ζ}
    have hS_ne : S.Nonempty := ⟨tStar, htStar, hgtStar.trans_le hle1⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
    set bStar := sInf S
    have hbStar : 0 ≤ bStar := Real.sInf_nonneg fun _ h ↦ h.1
    have hg_cont : ContinuousOn g (Ici 0) :=
      continuousOn_runningMin_Ici
        ((continuous_ptCoverageProb γ α).comp (continuous_const.prodMk continuous_id))
    have hS_closed : IsClosed S := by
      have heq : S = Ici 0 ∩ g ⁻¹' Iic (1 - ζ) := rfl
      rw [heq]
      exact hg_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    have hbStar_mem : bStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hgbStar_eq : g bStar = 1 - ζ := by
      refine le_antisymm hbStar_mem.2 ?_
      rcases hbStar.eq_or_lt with hzero | hpos
      · rw [← hzero, hg0]; exact hle2
      · have hgt : ∀ r ∈ Ico 0 bStar, 1 - ζ < g r := by
          intro r hr
          by_contra hle
          push Not at hle
          exact not_lt_of_ge (csInf_le hS_bdd ⟨hr.1, hle⟩) hr.2
        have hcont_at : ContinuousWithinAt g (Ici 0) bStar := hg_cont bStar hbStar
        have hnhds : 𝓝[Ico 0 bStar] bStar ≤ 𝓝[Ici 0] bStar :=
          nhdsWithin_mono bStar Ico_subset_Ici_self
        have hne_bot : (𝓝[Ico 0 bStar] bStar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hpos]
          exact nhdsLT_neBot bStar
        have htend : Tendsto g (𝓝[Ico 0 bStar] bStar) (𝓝 (g bStar)) :=
          hcont_at.tendsto.mono_left hnhds
        exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun r hr ↦ (hgt r hr).le)
    have hbval : bValue ζ (fun a b ↦ ptEstimator a b σ₀ σ₁ α) (ptCI σ₀ σ₁ α) t₀ t₁ =
        ENNReal.ofReal bStar := by
      rw [bValue_def]
      refine le_antisymm ?_ ?_
      · exact sInf_le ⟨bStar, hbStar, rfl, (hequiv bStar hbStar).mpr hbStar_mem.2⟩
      · refine le_sInf ?_
        rintro x ⟨r, hr, rfl, hmem⟩
        exact ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨hr, (hequiv r hr).mp hmem⟩)
    exact ⟨bStar, hbStar, hbval, hgbStar_eq,
      fun b hb hgb ↦ csInf_le hS_bdd ⟨hb, hgb.le⟩⟩

/-! ### Repaired Theorem `thm:b_ST` and Erratum #4 Counterexamples (`Combine.tex:1132-1153`) -/

/-- Limiting soft-thresholding coverage probability as $t \to \infty$:
$P_{\rm ST}(L, \infty) = H\big(L / \sqrt{1 + \gamma},\, \sqrt{\gamma / (1 + \gamma)}\,
c_{\alpha/2}\big)$. -/
noncomputable def stCoverageProbLimit (γ α L : ℝ) : ℝ :=
  foldedNormalProb (L / √(1 + γ)) (√(γ / (1 + γ)) * stdNormalUpperQuantile (α / 2))

theorem stCoverageProbLimit_def (γ α L : ℝ) :
    stCoverageProbLimit γ α L =
      foldedNormalProb (L / √(1 + γ)) (√(γ / (1 + γ)) * stdNormalUpperQuantile (α / 2)) := by
  rfl

/-- Large-bias limit of the soft-thresholding coverage probability:
$\lim_{t \to \infty} P_{\rm ST}(L, t) = \mathrm{stCoverageProbLimit}\,\gamma\,\alpha\,L$. -/
theorem tendsto_stCoverageProb_right_atTop {γ α L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) :
    Tendsto (stCoverageProb γ α L) atTop (𝓝 (stCoverageProbLimit γ α L)) := by
  set c := stdNormalUpperQuantile (α / 2)
  set a := √(γ / (1 + γ))
  set b := γ / √(1 + γ)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  let g₁ : ℝ → ℝ := fun u ↦ foldedNormalProb L (-√γ * (u + c)) * stdNormalPdf u
  let g₂ : ℝ → ℝ := fun u ↦ foldedNormalProb L (-√γ * (u - c)) * stdNormalPdf u
  have hg₁_int : Integrable g₁ := integrable_foldedNormalProb_mul_pdf (by fun_prop) L
  have hg₂_int : Integrable g₂ := integrable_foldedNormalProb_mul_pdf (by fun_prop) L
  have h1 : Tendsto (fun t : ℝ ↦ foldedNormalProb c (a * t) * foldedNormalProb L (b * t))
      atTop (𝓝 (0 * 0)) :=
    ((tendsto_foldedNormalProb_right_atTop c).comp (Tendsto.const_mul_atTop ha tendsto_id)).mul
      ((tendsto_foldedNormalProb_right_atTop L).comp (Tendsto.const_mul_atTop hb tendsto_id))
  have h2 : Tendsto (fun t : ℝ ↦ ∫ u in Iio (-c - a * t), g₁ u) atTop (𝓝 0) :=
    (tendsto_setIntegral_Iio_atBot hg₁_int).comp (tendsto_const_sub_mul_atBot ha (-c))
  have h3 : Tendsto (fun t : ℝ ↦ ∫ u in Ioi (c - a * t), g₂ u) atTop (𝓝 (∫ u, g₂ u)) :=
    (tendsto_setIntegral_Ioi_atBot hg₂_int).comp (tendsto_const_sub_mul_atBot ha c)
  have hint_eq : ∫ u, g₂ u = stCoverageProbLimit γ α L := by
    have hcongr : g₂ = fun u ↦ foldedNormalProb L (√γ * (u - c)) * stdNormalPdf u := by
      funext u; dsimp only [g₂]; rw [neg_mul, foldedNormalProb_neg]
    rw [hcongr, integral_foldedNormalProb_mul_stdNormalPdf hγ hL c, stCoverageProbLimit_def]
  have hsum := (h1.add h2).add h3
  rw [mul_zero, add_zero, zero_add, hint_eq] at hsum
  have hfn : stCoverageProb γ α L = fun t ↦
      foldedNormalProb c (a * t) * foldedNormalProb L (b * t) +
        (∫ u in Iio (-c - a * t), g₁ u) + (∫ u in Ioi (c - a * t), g₂ u) := by
    funext t; exact stCoverageProb_def γ α L t
  rwa [hfn]

/-- For $L > 0$, the large-bias limit `stCoverageProbLimit γ α L` is strictly below
`stCoverageProb γ α L b` for every finite $b \ge 0$. -/
theorem stCoverageProbLimit_lt {γ α L b : ℝ} (hγ : 0 < γ)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hb : 0 ≤ b) :
    stCoverageProbLimit γ α L < stCoverageProb γ α L b := by
  have hstep : stCoverageProb γ α L (b + 1) < stCoverageProb γ α L b :=
    strictAntiOn_stCoverageProb_Ici hγ hα0 hα1 hL hb
      (show (0 : ℝ) ≤ b + 1 by linarith) (by linarith)
  have hle : stCoverageProbLimit γ α L ≤ stCoverageProb γ α L (b + 1) := by
    refine le_of_tendsto (tendsto_stCoverageProb_right_atTop hγ hL.le) ?_
    filter_upwards [eventually_ge_atTop (b + 1)] with t ht
    exact (strictAntiOn_stCoverageProb_Ici hγ hα0 hα1 hL).antitoneOn
      (show (0 : ℝ) ≤ b + 1 by linarith) (show (0 : ℝ) ≤ t by linarith) ht
  exact hle.trans_lt hstep

/-- Exact probabilistic representation of `stCoverageProb` evaluated at the observed
soft-thresholding threshold $L_0 = |\hat\tau_{\rm ST}| / ((1 + \gamma)^{-1/2} \sigma_0)$
(`Combine.tex:1146-1152`). -/
theorem measureReal_stEstimator_le_abs_eq {σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (t₀ t₁ τ t : ℝ) :
    let γ := varianceRatio σ₀ σ₁
    let L₀ := |stEstimator t₀ t₁ σ₀ σ₁ α| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
    (bivariateLaw τ (σ₀ * t) σ₀ σ₁).real
      {x : ℝ × ℝ | |stEstimator x.1 x.2 σ₀ σ₁ α - τ| ≤ |stEstimator t₀ t₁ σ₀ σ₁ α|} =
      stCoverageProb γ α L₀ t := by
  set γ := varianceRatio σ₀ σ₁
  set L₀ := |stEstimator t₀ t₁ σ₀ σ₁ α| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; rw [rpow_neg_half_mul_eq hγ]; positivity
  have hrad : L₀ / √(1 + γ) * σ₀ = |stEstimator t₀ t₁ σ₀ σ₁ α| := scaled_abs_eq_mul hγ h₀
  have h := measureReal_stEstimator_eq (τ := τ) (Δ := σ₀ * t) (σ₀ := σ₀) (σ₁ := σ₁)
    (α := α) (L := L₀) h₀ h₁ hα0 hα1 hL₀
  rw [hrad, mul_div_cancel_left₀ t h₀.ne'] at h
  exact h

/-- Repaired characterization of the soft-thresholding b-value $b^*_{\rm ST}(\zeta)$
(Theorem `thm:b_ST`, `Combine.tex:1132-1153`, proof `2423-2468`, repairing the boundary condition
for $b^*_{\rm ST}(\zeta) = \infty$ from `> 1 - ζ` to `≥ 1 - ζ`). -/
theorem thm_b_ST {σ₀ σ₁ α ζ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (t₀ t₁ : ℝ) :
    let γ := varianceRatio σ₀ σ₁
    let L₀ := |stEstimator t₀ t₁ σ₀ σ₁ α| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
    (stCoverageProb γ α L₀ 0 < 1 - ζ →
      bValue ζ (fun a b ↦ stEstimator a b σ₀ σ₁ α) (stCI σ₀ σ₁ α) t₀ t₁ = 0) ∧
    (1 - ζ ≤ stCoverageProbLimit γ α L₀ →
      bValue ζ (fun a b ↦ stEstimator a b σ₀ σ₁ α) (stCI σ₀ σ₁ α) t₀ t₁ = ⊤) ∧
    (stCoverageProbLimit γ α L₀ < 1 - ζ → 1 - ζ ≤ stCoverageProb γ α L₀ 0 →
      (∃! b : ℝ, 0 ≤ b ∧ stCoverageProb γ α L₀ b = 1 - ζ) ∧
        ∀ b : ℝ, 0 ≤ b → stCoverageProb γ α L₀ b = 1 - ζ →
          bValue ζ (fun a b ↦ stEstimator a b σ₀ σ₁ α) (stCI σ₀ σ₁ α) t₀ t₁ =
            ENNReal.ofReal b) ∧
    (∀ τ t : ℝ, (bivariateLaw τ (σ₀ * t) σ₀ σ₁).real
      {x : ℝ × ℝ | |stEstimator x.1 x.2 σ₀ σ₁ α - τ| ≤ |stEstimator t₀ t₁ σ₀ σ₁ α|} =
      stCoverageProb γ α L₀ t) := by
  set γ := varianceRatio σ₀ σ₁
  set L₀ := |stEstimator t₀ t₁ σ₀ σ₁ α| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hL₀_nonneg : 0 ≤ L₀ := by dsimp only [L₀]; rw [rpow_neg_half_mul_eq hγ]; positivity
  have hequiv : ∀ b : ℝ, 0 ≤ b →
      (stEstimator t₀ t₁ σ₀ σ₁ α ∈ stCI σ₀ σ₁ α b ζ t₀ t₁ ↔
        stCoverageProb γ α L₀ b ≤ 1 - ζ) := by
    intro b hb
    rw [stCI_def, mem_Icc, ← abs_le, scaled_abs_le_iff hγ h₀,
      ← (strictMono_stCoverageProb_left hα0 hα1 b).le_iff_le,
      stCoverageProb_stHalfLength hb hζ0 hζ1 hγ hα0 hα1]
  refine ⟨fun hlt0 ↦ ?_, fun hleLim ↦ ?_, fun hltLim hge0 ↦ ?_,
    fun τ t ↦ measureReal_stEstimator_le_abs_eq h₀ h₁ hα0 hα1 t₀ t₁ τ t⟩
  · exact bValue_eq_zero_of_mem_zero ((hequiv 0 le_rfl).mpr hlt0.le)
  · have hL₀_pos : 0 < L₀ := by
      rcases hL₀_nonneg.eq_or_lt with hzero | hpos
      · change 1 - ζ ≤ stCoverageProbLimit γ α L₀ at hleLim
        rw [← hzero, stCoverageProbLimit_def, zero_div, foldedNormalProb_zero_left] at hleLim
        linarith
      · exact hpos
    exact bValue_eq_top_of_forall_notMem fun r hr hmem ↦
      not_lt_of_ge ((hequiv r hr).mp hmem)
        (hleLim.trans_lt (stCoverageProbLimit_lt hγ hα0 hα1 hL₀_pos hr))
  · have hL₀_pos : 0 < L₀ := by
      rcases hL₀_nonneg.eq_or_lt with hzero | hpos
      · change 1 - ζ ≤ stCoverageProb γ α L₀ 0 at hge0
        rw [← hzero, stCoverageProb_zero_left] at hge0; linarith
      · exact hpos
    have hcont : Continuous (stCoverageProb γ α L₀) :=
      (continuous_stCoverageProb γ α).comp (continuous_const.prodMk continuous_id)
    have hanti : StrictAntiOn (stCoverageProb γ α L₀) (Ici 0) :=
      strictAntiOn_stCoverageProb_Ici hγ hα0 hα1 hL₀_pos
    obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
      ((tendsto_stCoverageProb_right_atTop hγ hL₀_nonneg).eventually
        (Iio_mem_nhds hltLim))
    set B := max B₀ 0
    have hB_nonneg : 0 ≤ B := le_max_right B₀ 0
    have hB_le : stCoverageProb γ α L₀ B ≤ 1 - ζ := (hB₀ B (le_max_left B₀ 0)).le
    obtain ⟨bStar, hbStar_mem, hroot⟩ :=
      intermediate_value_Icc' hB_nonneg hcont.continuousOn ⟨hB_le, hge0⟩
    refine ⟨⟨bStar, ⟨hbStar_mem.1, hroot⟩,
      fun b ⟨hb, hfb⟩ ↦ hanti.injOn hb hbStar_mem.1 (hfb.trans hroot.symm)⟩, ?_⟩
    intro b hb hfb
    exact bValue_eq_of_strictAnti_level hequiv hanti hb hfb

/-- Erratum #4 parametric counterexample to the literal boundary condition of `thm:b_ST`
(`Combine.tex:1132-1153`, proof `2449-2452`): for any $\sigma_0, \sigma_1 > 0$,
$\alpha \in (0, 1)$, and any $(t_0, t_1)$ with $\hat\tau_{\rm ST}(t_0, t_1) \neq 0$, setting
$\zeta = 1 - P_{\rm ST}(L_0, \infty) \in (0, 1)$ gives exact equality
$P_{\rm ST}(L_0, \infty) = 1 - \zeta$, yet there is no finite solution $b \ge 0$ to
$P_{\rm ST}(L_0, b) = 1 - \zeta$ and $b^*_{\rm ST}(\zeta) = \infty$. -/
theorem thm_b_ST_boundary_counterexample {σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) {t₀ t₁ : ℝ} (hne : stEstimator t₀ t₁ σ₀ σ₁ α ≠ 0) :
    let γ := varianceRatio σ₀ σ₁
    let L₀ := |stEstimator t₀ t₁ σ₀ σ₁ α| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
    let ζ := 1 - stCoverageProbLimit γ α L₀
    0 < ζ ∧ ζ < 1 ∧
      stCoverageProbLimit γ α L₀ = 1 - ζ ∧
      (∀ b : ℝ, 0 ≤ b → stCoverageProb γ α L₀ b ≠ 1 - ζ) ∧
      bValue ζ (fun a b ↦ stEstimator a b σ₀ σ₁ α) (stCI σ₀ σ₁ α) t₀ t₁ = ⊤ := by
  set γ := varianceRatio σ₀ σ₁
  set L₀ := |stEstimator t₀ t₁ σ₀ σ₁ α| / ((1 + γ) ^ (-(1 : ℝ) / 2) * σ₀)
  set ζ := 1 - stCoverageProbLimit γ α L₀
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hL₀ : 0 < L₀ := by
    dsimp only [L₀]; rw [rpow_neg_half_mul_eq hγ]
    exact div_pos (abs_pos.mpr hne) (div_pos h₀ (Real.sqrt_pos.mpr (by linarith)))
  have hlim_pos : 0 < stCoverageProbLimit γ α L₀ := by
    rw [stCoverageProbLimit_def]
    have hdiv : 0 < L₀ / √(1 + γ) := div_pos hL₀ (Real.sqrt_pos.mpr (by linarith))
    simpa [foldedNormalProb_zero_left] using
      strictMono_foldedNormalProb_left (√(γ / (1 + γ)) * stdNormalUpperQuantile (α / 2)) hdiv
  have hlim_lt : stCoverageProbLimit γ α L₀ < 1 := by
    rw [stCoverageProbLimit_def]; exact foldedNormalProb_lt_one _ _
  have hζ0 : 0 < ζ := by dsimp only [ζ]; linarith
  have hζ1 : ζ < 1 := by dsimp only [ζ]; linarith
  have heq : stCoverageProbLimit γ α L₀ = 1 - ζ := by dsimp only [ζ]; ring
  refine ⟨hζ0, hζ1, heq, ?_, ?_⟩
  · intro b hb
    exact (ne_of_gt (heq ▸ stCoverageProbLimit_lt hγ hα0 hα1 hL₀ hb))
  · exact (thm_b_ST h₀ h₁ hα0 hα1 hζ0 hζ1 t₀ t₁).2.1 heq.ge

/-- Erratum #4 concrete counterexample at $\sigma_0 = \sigma_1 = 1$, $\alpha = 1/2$,
$t_0 = t_1 = 1$ (where $\hat\tau_{\rm ST} = 1$, $\gamma = 1$, $L_0 = \sqrt{2}$). -/
theorem thm_b_ST_boundary_counterexample_concrete :
    let ζ := 1 - stCoverageProbLimit 1 (1 / 2) √2
    stEstimator 1 1 1 1 (1 / 2) = 1 ∧
      0 < ζ ∧ ζ < 1 ∧
      stCoverageProbLimit 1 (1 / 2) √2 = 1 - ζ ∧
      (∀ b : ℝ, 0 ≤ b → stCoverageProb 1 (1 / 2) √2 b ≠ 1 - ζ) ∧
      bValue ζ (fun a b ↦ stEstimator a b 1 1 (1 / 2)) (stCI 1 1 (1 / 2)) 1 1 = ⊤ := by
  have hst : stEstimator 1 1 1 1 (1 / 2) = 1 := by
    rw [stEstimator_def]; simp
  have hγ : varianceRatio 1 1 = 1 := by
    rw [varianceRatio_def]; norm_num
  have hL₀ : |stEstimator 1 1 1 1 (1 / 2)| /
      ((1 + varianceRatio 1 1) ^ (-(1 : ℝ) / 2) * 1) = √2 := by
    rw [hst, hγ, abs_one, rpow_neg_half_mul_eq one_pos]
    norm_num
  have hmain := thm_b_ST_boundary_counterexample (σ₀ := 1) (σ₁ := 1) (α := 1 / 2)
    one_pos one_pos (by norm_num) (by norm_num) (t₀ := 1) (t₁ := 1) (by rw [hst]; exact one_ne_zero)
  dsimp only at hmain
  rw [hL₀, hγ] at hmain
  exact ⟨hst, hmain⟩

end Papers.arxiv_2602_16310
