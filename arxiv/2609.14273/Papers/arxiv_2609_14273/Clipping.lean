module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Disorder transfer for the
   critical SK overlap law", arXiv:2609.14273, https://arxiv.org/abs/2609.14273. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2609_14273.Comparison
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Truncated Overlap Clipping in Wasserstein-2 Topology

Formalizes the overlap clipping operators of Section 4 of Pei (`arXiv:2609.14273`): the real
truncation map $T_L(x) = \max(-L, \min(x, L))$, its pushforward $\mu^L = (T_L)_\# \mu$ on
`TauCeti.WassersteinSpace 2 ℝ`, the quadratic clipping error
$h_L(\mu) = W_2(\mu, \mu^L) = (\int (|x| - L)_+^2 \, \mu(dx))^{1/2}$, and the pushforward outer
law $\zeta^L$ on `TauCeti.WassersteinSpace 2 (TauCeti.WassersteinSpace 2 ℝ)`.

## Main declarations

* `Papers.arxiv_2609_14273.clipReal`, `Papers.arxiv_2609_14273.clipWasserstein`: real clipping
  map $T_L(x) = \max(-L, \min(x, L))$ and pushforward $\mu^L = (T_L)_\# \mu$ on
  `TauCeti.WassersteinSpace 2 ℝ`.
* `Papers.arxiv_2609_14273.clippingErrorSq`, `Papers.arxiv_2609_14273.clippingError`:
  quadratic clipping error $h_L(\mu) = W_2(\mu, \mu^L) = (\int (|x| - L)_+^2 \, \mu(dx))^{1/2}$.
* `Papers.arxiv_2609_14273.pushforwardClippedOuterLaw`: pushforward outer law $\zeta^L$ and its
  $W_2$ distance bound `dist_self_pushforwardClippedOuterLaw_sq_le`.

## Source correspondence

* `sk-note.tex`:
  - Section 4: `clipReal`, `clipWasserstein`, `clippingErrorSq`, `clippingError`,
    `pushforwardClippedOuterLaw`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_14273

local instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactTwoNeTop : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

private lemma max_abs_sub_zero_sq_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    (max (|x| - L) 0) ^ 2 ≤ x ^ 2 := by
  have h1 : 0 ≤ max (|x| - L) 0 := le_max_right _ _
  have h2 : max (|x| - L) 0 ≤ |x| := max_le (by linarith) (abs_nonneg x)
  calc (max (|x| - L) 0) ^ 2 ≤ |x| ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg h1, abs_abs]; exact h2)
    _ = x ^ 2 := sq_abs x

/-- Real clipping map $T_L(x) = \max(-L, \min(x, L))$. -/
def clipReal (L x : ℝ) : ℝ := max (-L) (min x L)

lemma clipReal_def (L x : ℝ) : clipReal L x = max (-L) (min x L) := rfl

theorem clipReal_mem_Icc {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    clipReal L x ∈ Set.Icc (-L) L := by
  rw [clipReal_def, Set.mem_Icc]
  refine ⟨le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
  linarith

theorem lipschitzWith_clipReal (L : ℝ) : LipschitzWith 1 (clipReal L) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clipReal_def]
  have h1 : |min x L - min y L| ≤ |x - y| := by
    rcases le_total x L with hx | hx <;> rcases le_total y L with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · simp only [min_eq_left hx, min_eq_right hy]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp only [min_eq_right hx, min_eq_left hy]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  calc |max (-L) (min x L) - max (-L) (min y L)|
      ≤ |min x L - min y L| := by
        rcases le_total (-L) (min x L) with hx | hx <;> rcases le_total (-L) (min y L) with hy | hy
        · simp [max_eq_right hx, max_eq_right hy]
        · simp only [max_eq_right hx, max_eq_left hy]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · simp only [max_eq_left hx, max_eq_right hy]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · simp [max_eq_left hx, max_eq_left hy]
    _ ≤ |x - y| := h1

@[fun_prop]
theorem continuous_clipReal (L : ℝ) : Continuous (clipReal L) := by
  unfold clipReal
  fun_prop

theorem abs_sub_clipReal_eq {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    |x - clipReal L x| = max (|x| - L) 0 := by
  rw [clipReal_def]
  rcases lt_trichotomy x (-L) with hlt | rfl | hgt
  · have hmin : min x L = x := min_eq_left (by linarith)
    have hmax : max (-L) x = -L := max_eq_left (by linarith)
    rw [hmin, hmax, abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
    rw [max_eq_left (by linarith)]
    ring
  · have hmin : min (-L) L = -L := min_eq_left (by linarith)
    have hmax : max (-L) (-L) = -L := max_self _
    rw [hmin, hmax, sub_self, abs_zero, abs_neg, abs_of_nonneg hL, sub_self, max_self]
  · rcases le_total x L with hle | hgt2
    · have hmin : min x L = x := min_eq_left hle
      have hmax : max (-L) x = x := max_eq_right (by linarith)
      rw [hmin, hmax, sub_self, abs_zero]
      have habs : |x| ≤ L := abs_le.mpr ⟨by linarith, hle⟩
      rw [max_eq_right (by linarith)]
    · have hmin : min x L = L := min_eq_right hgt2
      have hmax : max (-L) L = L := max_eq_right (by linarith)
      rw [hmin, hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      rw [max_eq_left (by linarith)]

/-- Clipped probability measure $\mu^L = (T_L)_\# \mu$ in `TauCeti.WassersteinSpace 2 ℝ`. -/
noncomputable def clipWasserstein {L : ℝ} (hL : 0 ≤ L) (μ : WassersteinSpace 2 ℝ) :
    WassersteinSpace 2 ℝ :=
  have := (continuous_clipReal L).measurable
  WassersteinSpace.mk ((μ : ProbabilityMeasure ℝ).map (clipReal L)) <| by
    rw [hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top (0 : ℝ),
      ProbabilityMeasure.toMeasure_map,
      lintegral_map (measurable_edist_right.pow_const _) (continuous_clipReal L).measurable]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (L ^ 2)) ENNReal.ofReal_ne_top ?_
    calc ∫⁻ x : ℝ, edist (0 : ℝ) (clipReal L x) ^ (2 : ℝ≥0∞).toReal
          ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (L ^ 2) ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
          refine lintegral_mono fun x ↦ ?_
          rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]
          exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
            rw [abs_of_nonneg hL, abs_abs]
            exact abs_le.mpr (Set.mem_Icc.mp (clipReal_mem_Icc hL x))))
      _ = ENNReal.ofReal (L ^ 2) := by simp

lemma clipWasserstein_coe {L : ℝ} (hL : 0 ≤ L) (μ : WassersteinSpace 2 ℝ) :
    ((clipWasserstein hL μ : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ).map (clipReal L) := by
  dsimp [clipWasserstein]
  rw [WassersteinSpace.coe_mk, ProbabilityMeasure.toMeasure_map]

/-- Clipping is $1$-Lipschitz in $W_2$: $W_2(\mu_1^L, \mu_2^L) \le W_2(\mu_1, \mu_2)$. -/
theorem lipschitzWith_clipWasserstein {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith 1 (clipWasserstein hL) := by
  have h1 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro μ₁ μ₂
  simp only [NNReal.coe_one, one_mul]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hc_pos : 0 < c := lt_of_le_of_lt dist_nonneg hc
  have hlt_edist : wassersteinEDist 2
      ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ) < ENNReal.ofReal c := by
    rw [← WassersteinSpace.edist_def, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hc
  obtain ⟨π, hπ, hπc⟩ := wassersteinEDist_lt_iff.mp hlt_edist
  let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let f : ℝ × ℝ → ℝ × ℝ := fun z ↦ (clipReal L z.1, clipReal L z.2)
  have hf_meas : Measurable f :=
    (continuous_clipReal L).measurable.comp measurable_fst |>.prodMk
      ((continuous_clipReal L).measurable.comp measurable_snd)
  have hπL : IsCoupling (π.map f)
      ((clipWasserstein hL μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((clipWasserstein hL μ₂ : ProbabilityMeasure ℝ) : Measure ℝ) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hf_meas, clipWasserstein_coe, ← hπ.fst_eq,
        Measure.fst, Measure.map_map (continuous_clipReal L).measurable measurable_fst]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hf_meas, clipWasserstein_coe, ← hπ.snd_eq,
        Measure.snd, Measure.map_map (continuous_clipReal L).measurable measurable_snd]
      rfl
  have hed_le : wassersteinEDist 2
      ((clipWasserstein hL μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((clipWasserstein hL μ₂ : ProbabilityMeasure ℝ) : Measure ℝ) ≤ ENNReal.ofReal c := by
    calc wassersteinEDist 2
            ((clipWasserstein hL μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
            ((clipWasserstein hL μ₂ : ProbabilityMeasure ℝ) : Measure ℝ)
        ≤ eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2 (π.map f) :=
          wassersteinEDist_le hπL 2
      _ = eLpNorm (fun z : ℝ × ℝ ↦ edist (clipReal L z.1) (clipReal L z.2)) 2 π :=
          eLpNorm_map_measure measurable_edist.aestronglyMeasurable hf_meas.aemeasurable
      _ ≤ eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2 π := by
          refine eLpNorm_mono_eNorm_ae
            (measurable_edist.comp ((continuous_clipReal L).measurable.prodMap
              (continuous_clipReal L).measurable)).aestronglyMeasurable
            (ae_of_all _ fun z ↦ ?_)
          simp only [eNorm_eq_self, edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa using (lipschitzWith_clipReal L).dist_le_mul z.1 z.2
      _ ≤ ENNReal.ofReal c := hπc.le
  rw [← WassersteinSpace.edist_def, edist_dist] at hed_le
  exact (ENNReal.ofReal_le_ofReal_iff hc_pos.le).mp hed_le

/-- Quadratic clipping error $h_L(\mu)^2 = \int (|x| - L)_+^2 \, \mu(dx)$. -/
noncomputable def clippingErrorSq (L : ℝ) (μ : WassersteinSpace 2 ℝ) : ℝ :=
  ∫ x : ℝ, (max (|x| - L) 0) ^ 2 ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)

lemma clippingErrorSq_def (L : ℝ) (μ : WassersteinSpace 2 ℝ) :
    clippingErrorSq L μ =
      ∫ x : ℝ, (max (|x| - L) 0) ^ 2 ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := rfl

theorem clippingErrorSq_nonneg (L : ℝ) (μ : WassersteinSpace 2 ℝ) :
    0 ≤ clippingErrorSq L μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem integrable_clippingErrorSq {L : ℝ} (hL : 0 ≤ L) (μ : WassersteinSpace 2 ℝ) :
    Integrable (fun x : ℝ ↦ (max (|x| - L) 0) ^ 2)
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
    simpa using WassersteinSpace.integrable_dist_rpow μ (0 : ℝ)
  refine Integrable.mono' hint2
    (((continuous_abs.sub continuous_const).max continuous_const).pow 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact max_abs_sub_zero_sq_le hL x

/-- Clipping error $h_L(\mu) = \bigl(\int (|x| - L)_+^2 \, \mu(dx)\bigr)^{1/2}$. -/
noncomputable def clippingError (L : ℝ) (μ : WassersteinSpace 2 ℝ) : ℝ :=
  Real.sqrt (clippingErrorSq L μ)

lemma clippingError_def (L : ℝ) (μ : WassersteinSpace 2 ℝ) :
    clippingError L μ = Real.sqrt (clippingErrorSq L μ) := rfl

theorem clippingError_nonneg (L : ℝ) (μ : WassersteinSpace 2 ℝ) :
    0 ≤ clippingError L μ :=
  Real.sqrt_nonneg _

theorem clippingError_sq (L : ℝ) (μ : WassersteinSpace 2 ℝ) :
    clippingError L μ ^ 2 = clippingErrorSq L μ :=
  Real.sq_sqrt (clippingErrorSq_nonneg L μ)

/-- Exact identity $W_2(\mu, \mu^L) = h_L(\mu)$ (Section 4). -/
theorem dist_self_clipWasserstein_eq {L : ℝ} (hL : 0 ≤ L) (μ : WassersteinSpace 2 ℝ) :
    dist μ (clipWasserstein hL μ) = clippingError L μ := by
  have h1 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h_upper : dist μ (clipWasserstein hL μ) ≤ clippingError L μ := by
    have hmap := wassersteinEDist_map_le (μ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
      (T := clipReal L) measurable_edist (continuous_clipReal L).aemeasurable 2
    rw [← clipWasserstein_coe hL μ, ← WassersteinSpace.edist_def, edist_dist] at hmap
    have hsq : dist μ (clipWasserstein hL μ) ^ 2 ≤ clippingErrorSq L μ := by
      have hpow := ENNReal.rpow_le_rpow hmap (by norm_num : (0 : ℝ) ≤ (2 : ℝ≥0∞).toReal)
      rw [eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
        (continuous_id'.edist (continuous_clipReal L)).aemeasurable,
        ENNReal.toReal_ofNat] at hpow
      have hpow' : ENNReal.ofReal (dist μ (clipWasserstein hL μ) ^ 2) ≤
          ∫⁻ (a : ℝ), edist a (clipReal L a) ^ (2 : ℝ)
            ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
        rw [ENNReal.ofReal_pow dist_nonneg 2]
        exact_mod_cast hpow
      rw [clippingErrorSq_def]
      have hlint : (∫⁻ x : ℝ, edist x (clipReal L x) ^ (2 : ℝ)
          ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) =
          ENNReal.ofReal (∫ x : ℝ, (max (|x| - L) 0) ^ 2
            ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_clippingErrorSq hL μ)
          (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        rw [edist_dist, Real.dist_eq, abs_sub_clipReal_eq hL,
          ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) zero_le_two, Real.rpow_two]
      rw [hlint] at hpow'
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hpow'
    calc dist μ (clipWasserstein hL μ) = Real.sqrt (dist μ (clipWasserstein hL μ) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (clippingErrorSq L μ) := Real.sqrt_le_sqrt hsq
      _ = clippingError L μ := rfl
  have h_lower : clippingError L μ ≤ dist μ (clipWasserstein hL μ) := by
    suffices h : clippingErrorSq L μ ≤ dist μ (clipWasserstein hL μ) ^ 2 by
      calc clippingError L μ = Real.sqrt (clippingErrorSq L μ) := rfl
        _ ≤ Real.sqrt (dist μ (clipWasserstein hL μ) ^ 2) := Real.sqrt_le_sqrt h
        _ = dist μ (clipWasserstein hL μ) := Real.sqrt_sq dist_nonneg
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hc_pos : 0 < c := lt_of_le_of_lt (sq_nonneg _) hc
    have hlt_dist : dist μ (clipWasserstein hL μ) < Real.sqrt c := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hc
    have hlt_edist : wassersteinEDist 2
        ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
        ((clipWasserstein hL μ : ProbabilityMeasure ℝ) : Measure ℝ) <
        ENNReal.ofReal (Real.sqrt c) := by
      rw [← WassersteinSpace.edist_def, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr hc_pos)).mpr hlt_dist
    obtain ⟨π, hπ, hπc⟩ := wassersteinEDist_lt_iff.mp hlt_edist
    let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hy_icc : ∀ᵐ z : ℝ × ℝ ∂π, z.2 ∈ Set.Icc (-L) L := by
      have hae2 : ∀ᵐ y : ℝ ∂((clipWasserstein hL μ : ProbabilityMeasure ℝ) : Measure ℝ),
          y ∈ Set.Icc (-L) L := by
        rw [ae_iff, clipWasserstein_coe]
        change (Measure.map (clipReal L) ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
          (Set.Icc (-L) L)ᶜ = 0
        rw [Measure.map_apply (continuous_clipReal L).measurable measurableSet_Icc.compl]
        have hemp : clipReal L ⁻¹' (Set.Icc (-L) L)ᶜ = ∅ := by
          ext x
          simp [clipReal_mem_Icc hL x]
        simp [hemp]
      rw [← hπ.snd_eq] at hae2
      exact ae_of_ae_map measurable_snd.aemeasurable hae2
    have hpow := ENNReal.rpow_lt_rpow hπc (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    rw [eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
      measurable_edist.aemeasurable, ENNReal.toReal_ofNat] at hpow
    have hsq_eq : ENNReal.ofReal (Real.sqrt c) ^ (2 : ℝ) = ENNReal.ofReal c := by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc_pos.le]
    have hpow' : (∫⁻ a : ℝ × ℝ, edist a.1 a.2 ^ (2 : ℝ) ∂π) < ENNReal.ofReal c := by
      rwa [hsq_eq] at hpow
    have hmeas_g : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((max (|x| - L) 0) ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_abs.sub continuous_const).max continuous_const).pow 2).measurable
    have hsub_lint :
        (∫⁻ x : ℝ, ENNReal.ofReal ((max (|x| - L) 0) ^ 2)
          ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) ≤
        ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
      rw [← hπ.fst_eq, Measure.fst, lintegral_map hmeas_g measurable_fst]
      refine lintegral_mono_ae ?_
      filter_upwards [hy_icc] with z hz
      have hdist_ge : max (|z.1| - L) 0 ≤ |z.1 - z.2| := by
        rw [max_le_iff]
        refine ⟨?_, abs_nonneg _⟩
        have hy_abs : |z.2| ≤ L := abs_le.mpr hz
        have htri : |z.1| ≤ |z.1 - z.2| + |z.2| := by
          simpa [sub_add_cancel] using abs_add_le (z.1 - z.2) z.2
        linarith
      rw [edist_dist, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]
      exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
        rw [abs_of_nonneg (le_max_right _ _), abs_abs]; exact hdist_ge))
    rw [← ENNReal.ofReal_le_ofReal_iff hc_pos.le, clippingErrorSq_def,
      ofReal_integral_eq_lintegral_ofReal (integrable_clippingErrorSq hL μ)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hsub_lint.trans hpow'.le
  exact le_antisymm h_upper h_lower

/-- The clipping error $h_L(\mu) = W_2(\mu, \mu^L)$ is $1$-Lipschitz in $W_2$. -/
theorem lipschitzWith_clippingError {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith 1 (clippingError L) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro μ₁ μ₂
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← dist_self_clipWasserstein_eq hL]
  have hmeas_g : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((max (|x| - L) 0) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_abs.sub continuous_const).max continuous_const).pow 2).measurable
  have h1 : dist μ₁ (clipWasserstein hL μ₁) ≤
      dist μ₁ μ₂ + dist μ₂ (clipWasserstein hL μ₂) := by
    calc dist μ₁ (clipWasserstein hL μ₁)
        ≤ dist μ₁ (clipWasserstein hL μ₂) := by
          refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
          have hc_pos : 0 < c := lt_of_le_of_lt dist_nonneg hc
          have hlt_edist : wassersteinEDist 2
              ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
              ((clipWasserstein hL μ₂ : ProbabilityMeasure ℝ) : Measure ℝ) <
              ENNReal.ofReal c := by
            rw [← WassersteinSpace.edist_def, edist_dist]
            exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hc
          obtain ⟨π, hπ, hπc⟩ := wassersteinEDist_lt_iff.mp hlt_edist
          let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
          have hy_icc : ∀ᵐ z : ℝ × ℝ ∂π, z.2 ∈ Set.Icc (-L) L := by
            have hae2 : ∀ᵐ y : ℝ ∂((clipWasserstein hL μ₂ : ProbabilityMeasure ℝ) : Measure ℝ),
                y ∈ Set.Icc (-L) L := by
              rw [ae_iff, clipWasserstein_coe]
              change (Measure.map (clipReal L) ((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ))
                (Set.Icc (-L) L)ᶜ = 0
              rw [Measure.map_apply (continuous_clipReal L).measurable measurableSet_Icc.compl]
              have hemp : clipReal L ⁻¹' (Set.Icc (-L) L)ᶜ = ∅ := by
                ext x; simp [clipReal_mem_Icc hL x]
              simp [hemp]
            rw [← hπ.snd_eq] at hae2
            exact ae_of_ae_map measurable_snd.aemeasurable hae2
          have hpow := ENNReal.rpow_lt_rpow hπc (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          rw [eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
            measurable_edist.aemeasurable, ENNReal.toReal_ofNat] at hpow
          have hsq_eq : ENNReal.ofReal c ^ (2 : ℝ) = ENNReal.ofReal (c ^ 2) := by
            rw [ENNReal.rpow_two, ENNReal.ofReal_pow hc_pos.le]
          have hpow' : (∫⁻ a : ℝ × ℝ, edist a.1 a.2 ^ (2 : ℝ) ∂π) < ENNReal.ofReal (c ^ 2) := by
            rwa [hsq_eq] at hpow
          have hsub_lint :
              (∫⁻ x : ℝ, ENNReal.ofReal ((max (|x| - L) 0) ^ 2)
                ∂((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)) ≤
              ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
            rw [← hπ.fst_eq, Measure.fst, lintegral_map hmeas_g measurable_fst]
            refine lintegral_mono_ae ?_
            filter_upwards [hy_icc] with z hz
            have hdist_ge : max (|z.1| - L) 0 ≤ |z.1 - z.2| := by
              rw [max_le_iff]
              refine ⟨?_, abs_nonneg _⟩
              have hy_abs : |z.2| ≤ L := abs_le.mpr hz
              have htri : |z.1| ≤ |z.1 - z.2| + |z.2| := by
                simpa [sub_add_cancel] using abs_add_le (z.1 - z.2) z.2
              linarith
            rw [edist_dist, Real.dist_eq,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]
            exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
              rw [abs_of_nonneg (le_max_right _ _), abs_abs]; exact hdist_ge))
          have hsq_le : clippingErrorSq L μ₁ ≤ c ^ 2 := by
            rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg c), clippingErrorSq_def,
              ofReal_integral_eq_lintegral_ofReal (integrable_clippingErrorSq hL μ₁)
                (ae_of_all _ fun _ ↦ sq_nonneg _)]
            exact hsub_lint.trans hpow'.le
          calc dist μ₁ (clipWasserstein hL μ₁) = clippingError L μ₁ :=
                dist_self_clipWasserstein_eq hL μ₁
            _ = Real.sqrt (clippingErrorSq L μ₁) := rfl
            _ ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hsq_le
            _ = c := Real.sqrt_sq hc_pos.le
      _ ≤ dist μ₁ μ₂ + dist μ₂ (clipWasserstein hL μ₂) := dist_triangle _ _ _
  have h2 : dist μ₂ (clipWasserstein hL μ₂) ≤
      dist μ₁ μ₂ + dist μ₁ (clipWasserstein hL μ₁) := by
    calc dist μ₂ (clipWasserstein hL μ₂)
        ≤ dist μ₂ (clipWasserstein hL μ₁) := by
          refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
          have hc_pos : 0 < c := lt_of_le_of_lt dist_nonneg hc
          have hlt_edist : wassersteinEDist 2
              ((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ)
              ((clipWasserstein hL μ₁ : ProbabilityMeasure ℝ) : Measure ℝ) <
              ENNReal.ofReal c := by
            rw [← WassersteinSpace.edist_def, edist_dist]
            exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hc
          obtain ⟨π, hπ, hπc⟩ := wassersteinEDist_lt_iff.mp hlt_edist
          let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
          have hy_icc : ∀ᵐ z : ℝ × ℝ ∂π, z.2 ∈ Set.Icc (-L) L := by
            have hae2 : ∀ᵐ y : ℝ ∂((clipWasserstein hL μ₁ : ProbabilityMeasure ℝ) : Measure ℝ),
                y ∈ Set.Icc (-L) L := by
              rw [ae_iff, clipWasserstein_coe]
              change (Measure.map (clipReal L) ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ))
                (Set.Icc (-L) L)ᶜ = 0
              rw [Measure.map_apply (continuous_clipReal L).measurable measurableSet_Icc.compl]
              have hemp : clipReal L ⁻¹' (Set.Icc (-L) L)ᶜ = ∅ := by
                ext x; simp [clipReal_mem_Icc hL x]
              simp [hemp]
            rw [← hπ.snd_eq] at hae2
            exact ae_of_ae_map measurable_snd.aemeasurable hae2
          have hpow := ENNReal.rpow_lt_rpow hπc (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          rw [eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
            measurable_edist.aemeasurable, ENNReal.toReal_ofNat] at hpow
          have hsq_eq : ENNReal.ofReal c ^ (2 : ℝ) = ENNReal.ofReal (c ^ 2) := by
            rw [ENNReal.rpow_two, ENNReal.ofReal_pow hc_pos.le]
          have hpow' : (∫⁻ a : ℝ × ℝ, edist a.1 a.2 ^ (2 : ℝ) ∂π) < ENNReal.ofReal (c ^ 2) := by
            rwa [hsq_eq] at hpow
          have hsub_lint :
              (∫⁻ x : ℝ, ENNReal.ofReal ((max (|x| - L) 0) ^ 2)
                ∂((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ)) ≤
              ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
            rw [← hπ.fst_eq, Measure.fst, lintegral_map hmeas_g measurable_fst]
            refine lintegral_mono_ae ?_
            filter_upwards [hy_icc] with z hz
            have hdist_ge : max (|z.1| - L) 0 ≤ |z.1 - z.2| := by
              rw [max_le_iff]
              refine ⟨?_, abs_nonneg _⟩
              have hy_abs : |z.2| ≤ L := abs_le.mpr hz
              have htri : |z.1| ≤ |z.1 - z.2| + |z.2| := by
                simpa [sub_add_cancel] using abs_add_le (z.1 - z.2) z.2
              linarith
            rw [edist_dist, Real.dist_eq,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]
            exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
              rw [abs_of_nonneg (le_max_right _ _), abs_abs]; exact hdist_ge))
          have hsq_le : clippingErrorSq L μ₂ ≤ c ^ 2 := by
            rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg c), clippingErrorSq_def,
              ofReal_integral_eq_lintegral_ofReal (integrable_clippingErrorSq hL μ₂)
                (ae_of_all _ fun _ ↦ sq_nonneg _)]
            exact hsub_lint.trans hpow'.le
          calc dist μ₂ (clipWasserstein hL μ₂) = clippingError L μ₂ :=
                dist_self_clipWasserstein_eq hL μ₂
            _ = Real.sqrt (clippingErrorSq L μ₂) := rfl
            _ ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hsq_le
            _ = c := Real.sqrt_sq hc_pos.le
      _ ≤ dist μ₂ μ₁ + dist μ₁ (clipWasserstein hL μ₁) := dist_triangle _ _ _
      _ = dist μ₁ μ₂ + dist μ₁ (clipWasserstein hL μ₁) := by rw [dist_comm]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Pushforward of an outer law $\zeta \in \mathcal{P}_2(\mathcal{P}_2(\mathbb{R}))$ under the
clipping map $\mu \mapsto \mu^L$. -/
noncomputable def pushforwardClippedOuterLaw {L : ℝ} (hL : 0 ≤ L)
    (ζ : WassersteinSpace 2 (WassersteinSpace 2 ℝ)) :
    WassersteinSpace 2 (WassersteinSpace 2 ℝ) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have := (lipschitzWith_clipWasserstein hL).continuous.measurable
  WassersteinSpace.mk
    ((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)).map (clipWasserstein hL)) <| by
    rw [hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      two_ne_zero ENNReal.ofNat_ne_top diracZeroW2,
      ProbabilityMeasure.toMeasure_map,
      lintegral_map (measurable_edist_right.pow_const _)
        (lipschitzWith_clipWasserstein hL).continuous.measurable]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (L ^ 2)) ENNReal.ofReal_ne_top ?_
    calc ∫⁻ μ : WassersteinSpace 2 ℝ,
            edist diracZeroW2 (clipWasserstein hL μ) ^ (2 : ℝ≥0∞).toReal
          ∂((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ))
        ≤ ∫⁻ _ : WassersteinSpace 2 ℝ, ENNReal.ofReal (L ^ 2)
          ∂((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)) := by
          refine lintegral_mono fun μ ↦ ?_
          rw [ENNReal.toReal_ofNat, edist_comm, edist_dist]
          have hdist_le : dist (clipWasserstein hL μ) diracZeroW2 ^ 2 ≤ L ^ 2 := by
            have h1_fact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
            have h0 : edist (clipWasserstein hL μ) diracZeroW2 =
                eLpNorm (fun y : ℝ ↦ edist (0 : ℝ) y) 2
                  ((clipWasserstein hL μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
              rw [WassersteinSpace.edist_def, wassersteinEDist_comm measurable_edist,
                diracZeroW2_coe, wassersteinEDist_dirac_left measurable_edist 2 (0 : ℝ) _]
            have hpow := ENNReal.rpow_le_rpow h0.le (by norm_num : (0 : ℝ) ≤ (2 : ℝ≥0∞).toReal)
            rw [eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
              measurable_edist_right.aemeasurable, ENNReal.toReal_ofNat, edist_dist,
              ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two,
              clipWasserstein_coe,
              lintegral_map (measurable_edist_right.pow_const _)
                (continuous_clipReal L).measurable] at hpow
            have hle_L2 :
                (∫⁻ x : ℝ, edist (0 : ℝ) (clipReal L x) ^ (2 : ℝ)
                  ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) ≤ ENNReal.ofReal (L ^ 2) := by
              calc ∫⁻ x : ℝ, edist (0 : ℝ) (clipReal L x) ^ (2 : ℝ)
                    ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)
                  ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (L ^ 2)
                    ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
                    refine lintegral_mono fun x ↦ ?_
                    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg,
                      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]
                    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
                      rw [abs_of_nonneg hL, abs_abs]
                      exact abs_le.mpr (Set.mem_Icc.mp (clipReal_mem_Icc hL x))))
                _ = ENNReal.ofReal (L ^ 2) := by simp
            exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp (hpow.trans hle_L2)
          rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
          exact ENNReal.ofReal_le_ofReal hdist_le
      _ = ENNReal.ofReal (L ^ 2) := by simp

lemma pushforwardClippedOuterLaw_coe {L : ℝ} (hL : 0 ≤ L)
    (ζ : WassersteinSpace 2 (WassersteinSpace 2 ℝ)) :
    ((pushforwardClippedOuterLaw hL ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
      Measure (WassersteinSpace 2 ℝ)) =
      ((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
        Measure (WassersteinSpace 2 ℝ)).map (clipWasserstein hL) := by
  dsimp [pushforwardClippedOuterLaw]
  rw [WassersteinSpace.coe_mk, ProbabilityMeasure.toMeasure_map]

/-- Distance between $\zeta$ and its clipped pushforward $\zeta^L$ is bounded by
$\|h_L\|_{L^2(\zeta)}$. -/
theorem dist_self_pushforwardClippedOuterLaw_sq_le {L : ℝ} (hL : 0 ≤ L)
    (ζ : WassersteinSpace 2 (WassersteinSpace 2 ℝ)) :
    dist ζ (pushforwardClippedOuterLaw hL ζ) ^ 2 ≤
      ∫ μ : WassersteinSpace 2 ℝ, clippingErrorSq L μ
        ∂((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ)) := by
  have hmap := wassersteinEDist_map_le
    (μ := ((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)))
    (T := clipWasserstein hL) measurable_edist
    (lipschitzWith_clipWasserstein hL).continuous.aemeasurable 2
  rw [← pushforwardClippedOuterLaw_coe hL ζ, ← WassersteinSpace.edist_def, edist_dist] at hmap
  have hpow := ENNReal.rpow_le_rpow hmap (by norm_num : (0 : ℝ) ≤ (2 : ℝ≥0∞).toReal)
  have hm_edist : AEMeasurable (fun μ : WassersteinSpace 2 ℝ ↦ edist μ (clipWasserstein hL μ))
      ((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)) :=
    (continuous_id.edist (lipschitzWith_clipWasserstein hL).continuous).aemeasurable
  have hnn : 0 ≤ dist ζ (pushforwardClippedOuterLaw hL ζ) := dist_nonneg
  rw [eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hm_edist,
    ENNReal.toReal_ofNat] at hpow
  have hpow2 : ENNReal.ofReal (dist ζ (pushforwardClippedOuterLaw hL ζ) ^ 2) ≤
      ∫⁻ (a : WassersteinSpace 2 ℝ), edist a (clipWasserstein hL a) ^ (2 : ℝ)
        ∂((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
          Measure (WassersteinSpace 2 ℝ)) := by
    rw [ENNReal.ofReal_pow hnn 2]
    simpa [ENNReal.rpow_two] using hpow
  have hint : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ clippingErrorSq L μ)
      ((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)) := by
    have hint_dist : Integrable (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2)
        ((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)) := by
      simpa using WassersteinSpace.integrable_dist_rpow ζ diracZeroW2
    refine Integrable.mono' hint_dist
      (((lipschitzWith_clippingError hL).continuous.pow 2).congr fun μ ↦
        clippingError_sq L μ).aestronglyMeasurable
      (ae_of_all _ fun μ ↦ ?_)
    rw [Real.norm_of_nonneg (clippingErrorSq_nonneg L μ)]
    have hle : dist μ (clipWasserstein hL μ) ≤ dist μ diracZeroW2 := by
      rw [dist_self_clipWasserstein_eq hL]
      have hsq : clippingErrorSq L μ ≤ dist μ diracZeroW2 ^ 2 := by
        have h0_eq : dist μ diracZeroW2 ^ 2 =
            ∫ x : ℝ, x ^ 2 ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
          have hd0 : edist μ diracZeroW2 =
              eLpNorm (fun y : ℝ ↦ edist (0 : ℝ) y) 2
                ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
            rw [WassersteinSpace.edist_def, wassersteinEDist_comm measurable_edist,
              diracZeroW2_coe, wassersteinEDist_dirac_left measurable_edist 2 (0 : ℝ) _]
          have hpow0 : (edist μ diracZeroW2 ^ (2 : ℕ)).toReal = dist μ diracZeroW2 ^ 2 := by
            rw [ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
          rw [← hpow0, hd0, ← ENNReal.rpow_natCast,
            show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal from rfl,
            eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
              measurable_edist_right.aemeasurable]
          have hint2 : Integrable (fun y : ℝ ↦ y ^ 2)
              ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
            simpa using WassersteinSpace.integrable_dist_rpow μ (0 : ℝ)
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
            hint2.aestronglyMeasurable]
          congr 1
          refine lintegral_congr fun y ↦ ?_
          rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
        rw [h0_eq, clippingErrorSq_def]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (by simpa using WassersteinSpace.integrable_dist_rpow μ (0 : ℝ))
          (ae_of_all _ fun x ↦ ?_)
        exact max_abs_sub_zero_sq_le hL x
      calc clippingError L μ = Real.sqrt (clippingErrorSq L μ) := rfl
        _ ≤ Real.sqrt (dist μ diracZeroW2 ^ 2) := Real.sqrt_le_sqrt hsq
        _ = dist μ diracZeroW2 := Real.sqrt_sq dist_nonneg
    rw [← clippingError_sq L μ]
    exact pow_le_pow_left₀ (clippingError_nonneg L μ)
      ((dist_self_clipWasserstein_eq hL μ) ▸ hle) 2
  have hlint :
      (∫⁻ μ : WassersteinSpace 2 ℝ, edist μ (clipWasserstein hL μ) ^ (2 : ℝ)
        ∂((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ))) =
      ∫⁻ μ : WassersteinSpace 2 ℝ, ENNReal.ofReal (clippingErrorSq L μ)
        ∂((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)) := by
    refine lintegral_congr fun μ ↦ ?_
    rw [edist_dist, dist_self_clipWasserstein_eq hL,
      ENNReal.ofReal_rpow_of_nonneg (clippingError_nonneg L μ) zero_le_two,
      Real.rpow_two, clippingError_sq]
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ clippingErrorSq_nonneg L _),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ clippingErrorSq_nonneg L _),
    ← hlint]
  exact hpow2


end Papers.arxiv_2609_14273
