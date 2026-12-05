module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.Existence

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.RieszPotential
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Radial `L^p → L^r` Improving Estimates for `R_α`

This module formalizes Question 2, Theorem 5.2, Remark 5.4, and the `L^1`-critical failure
witness of Erratum 2 from Section 5 (`\label{LPImprovingSection}`, lines 532–783) of Datta,
Deshmukh, and Kumar (`arXiv:2610.39502v1`), under standard Lean axioms (sufficiency for Theorem 5.3
lives in `RadialLpImprovingSufficient`):

1. **Boundedness predicate & condition `(5.3)`**:
   `RadialLpImprovingBound` and `RadialLpImprovingCond`.
2. **Radial profile measurability & 1D norm/shell tools**:
   `exists_stronglyMeasurable_radialHyp_profile`, `weightedELpNormHyp_radialHypOf`,
   `xiKMeasure_distOriginXiK_Ioo_pos`, `le_eLpNorm_top_xiKMeasure_of_pos_measure`,
   `lintegral_xiKWeightMeasure_cosh`, and `weightedELpNormXiK_cosh_eq`.
3. **Theorem 5.2 & Remark 5.4**:
   `lpImprovingNecessary` and `one_div_p_sub_one_div_r_le_of_radialLpImprovingBound`.
4. **Erratum 2 (`L^1` critical failure)**:
   `not_radialLpImprovingBound_of_L1_critical` and `erratum2_L1_critical_counterexample`.

## Source correspondence

* Section 5 (`\label{LPImprovingSection}`, lines 532–783):
  * Question 2 (`\label{LPImprovingQuestion}`, Eq. `(5.1)`): `RadialLpImprovingBound`.
  * Theorem 5.2 (`\label{LPImprovingNecessary}`, Eq. `(5.3)`): `RadialLpImprovingCond`,
    `lpImprovingNecessary`.
  * Remark 5.4:
    `one_div_p_sub_one_div_r_le_of_radialLpImprovingBound`.
  * Theorem 5.3: in `RadialLpImprovingSufficient`.

## Formalization Notes

* **Erratum 2 (Theorem 5.3 Part (B))**: At `1 ≤ α < 2` and `p = 1`, the critical boundary
  `1 - 1 / r = α / 2` fails because 1D HLS / Rubin Theorem 3.64 requires `1 < p`; sharp is
  `1 - 1 / r < α / 2` for `p = 1` and `1 / p - 1 / r ≤ α / 2` for `1 < p` (witnessed by
  `erratum2_L1_critical_counterexample`).
* Minor typos in §5: L566 `\nu_1+\nu_1`, L621 missing `^{1/r}`, L635 `\nu_2+n-k`, L648 `\mu_2≤-n`,
  L719 `1/2`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal Interval Manifold Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Radial `L^p → L^r` Improving Predicate and Condition `(5.3)` -/

/-- Radial `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness inequality
for `E`-valued functions. -/
def RadialLpImprovingBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ ν₁ ν₂ p r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {f : HypSpace m → E}, IsRadialHyp f →
      MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ f →
      MemWeightedLpXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ f

theorem radialLpImprovingBound_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ ν₁ ν₂ p r : ℝ) :
    RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ {f : HypSpace m → E}, IsRadialHyp f →
          MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ f →
          MemWeightedLpXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
          weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
            ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ f :=
  Iff.rfl

/-- Necessary and sufficient exponent condition for radial
`L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness, with `n = m + 1`. -/
def RadialLpImprovingCond (m k : ℕ) (α μ₁ μ₂ ν₁ ν₂ p r : ℝ) : Prop :=
  (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁ ∧
    ((ν₂ + (k : ℝ) - 1) / r - (μ₂ - 1) / p ≤
      (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / r) ∧
    (ν₁ + ν₂ ≤ r * (α - 1) - (m : ℝ) →
      (ν₂ + (k : ℝ) - 1) / r - (μ₂ - 1) / p <
        (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / r) ∧
    (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / r ≤ α

theorem radialLpImprovingCond_def (m k : ℕ) (α μ₁ μ₂ ν₁ ν₂ p r : ℝ) :
    RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r ↔
      (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁ ∧
        ((ν₂ + (k : ℝ) - 1) / r - (μ₂ - 1) / p ≤
          (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / r) ∧
        (ν₁ + ν₂ ≤ r * (α - 1) - (m : ℝ) →
          (ν₂ + (k : ℝ) - 1) / r - (μ₂ - 1) / p <
            (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / r) ∧
        (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / r ≤ α :=
  Iff.rfl

/-! ### 2. Radial Measurability, Norm, and Positive-Measure Shell Helpers -/

private lemma measurable_cosh_hypDist (m : ℕ) :
    Measurable (fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x)) := by
  have heq : (fun x : HypSpace m ↦ hypDist (hypOrigin m) x) =
      fun x ↦ Real.arsinh ‖x.ofWithMetric‖ := funext fun x ↦ hypDist_hypOrigin x
  have hm : Measurable (fun x : HypSpace m ↦ hypDist (hypOrigin m) x) := by
    rw [heq]
    exact Real.continuous_arsinh.measurable.comp WithMetric.continuous_ofWithMetric.norm.measurable
  exact Real.continuous_cosh.measurable.comp hm

private lemma xiKSubmanifoldMeasure_preimage_cosh_null {m k : ℕ} (hk1 : 1 ≤ k) (ξ : XiK m k)
    {N : Set ℝ} (hN : MeasurableSet N) (hN_vol : volume N = 0) :
    xiKSubmanifoldMeasure hk1 ξ
      {x : HypSpace m | Real.cosh (hypDist (hypOrigin m) x) ∈ N} = 0 := by
  have hpre : MeasurableSet {x : HypSpace m | Real.cosh (hypDist (hypOrigin m) x) ∈ N} :=
    hN.preimage (measurable_cosh_hypDist m)
  rw [← lintegral_indicator_one hpre]
  have heq : {x : HypSpace m | Real.cosh (hypDist (hypOrigin m) x) ∈ N}.indicator
      (1 : HypSpace m → ℝ≥0∞) = radialHypOf m (N.indicator (fun _ ↦ 1)) := by
    ext x; by_cases hx : Real.cosh (hypDist (hypOrigin m) x) ∈ N <;> simp [hx]
  rw [heq, ← eWeightedKPlaneTransform_natCast_self hk1 _ ξ,
    eWeightedKPlaneTransform_radialHypOf hk1 (k : ℝ) (measurable_const.indicator hN) ξ]
  have hnotN : ∀ᵐ t : ℝ ∂volume, t ∉ N := ae_iff.mpr (by simpa using hN_vol)
  have hae : (fun t ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
      ENNReal.ofReal ((t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ ((k : ℝ) / 2 - 1))) =ᵐ[volume]
      fun _ ↦ (0 : ℝ≥0∞) :=
    hnotN.mono fun t ht ↦ by simp [ht]
  rw [lintegral_congr_ae (ae_restrict_of_ae hae), lintegral_zero, mul_zero]

private lemma radialHypOf_ae_eq_of_null {E : Type*} {m : ℕ} {μ : Measure (HypSpace m)}
    {N : Set ℝ} (h0 : μ {hypOrigin m} = 0)
    (hN : μ ((fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x)) ⁻¹' N) = 0)
    {f₀ g₀ : ℝ → E} (hf₀_eq : ∀ t ∈ Ioi 1, t ∉ N → f₀ t = g₀ t) :
    radialHypOf m f₀ =ᵐ[μ] radialHypOf m g₀ := by
  filter_upwards [compl_mem_ae_iff.mpr hN, compl_mem_ae_iff.mpr h0] with x hxN hx0
  have hxne : x ≠ hypOrigin m := by simpa using hx0
  have hd : 0 < hypDist (hypOrigin m) x :=
    lt_of_le_of_ne (hypDist_nonneg _ _) fun h ↦ hxne (hypDist_eq_zero.mp h.symm).symm
  rw [radialHypOf_apply, radialHypOf_apply]
  exact hf₀_eq _ (Real.one_lt_cosh.mpr hd.ne') (by simpa using hxN)

private lemma hypWeightMeasure_singleton_origin (m : ℕ) (μ₁ μ₂ : ℝ) :
    hypWeightMeasure m μ₁ μ₂ {hypOrigin m} = 0 := by
  rw [hypWeightMeasure_def, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_eq_zero.mpr (riemannianVolume_singleton_hypSpace m (hypOrigin m)),
    lintegral_zero_measure]

/-- Given a radial function `radialHypOf m f₀` that is a.e. strongly measurable under
`hypWeightMeasure m μ₁ μ₂`, extract a `StronglyMeasurable` profile `g₀ : ℝ → E` agreeing with
`f₀` outside a Lebesgue-null set `N ⊆ Ioi 1`, preserving `weightedELpNormHyp` and
`weightedKPlaneTransform` identically everywhere. -/
theorem exists_stronglyMeasurable_radialHyp_profile {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (μ₁ μ₂ : ℝ) {f₀ : ℝ → E}
    (hf : AEStronglyMeasurable (radialHypOf m f₀) (hypWeightMeasure m μ₁ μ₂)) :
    ∃ g₀ : ℝ → E, StronglyMeasurable g₀ ∧
      radialHypOf m f₀ =ᵐ[hypWeightMeasure m μ₁ μ₂] radialHypOf m g₀ ∧
      (∀ (k : ℕ) (hk1 : 1 ≤ k) (α : ℝ) (ξ : XiK m k),
        weightedKPlaneTransform hk1 α (radialHypOf m f₀) ξ =
          weightedKPlaneTransform hk1 α (radialHypOf m g₀) ξ) := by
  obtain ⟨f', hf'_sm, hf'_ae⟩ := hf
  obtain ⟨M, hNM, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hf'_ae)
  have hF_meas : Measurable (fun x : HypSpace m ↦
      ENNReal.ofReal (hypWeight m μ₁ μ₂ x) * M.indicator 1 x) :=
    (measurable_hypWeight m μ₁ μ₂).ennreal_ofReal.mul (measurable_const.indicator hM_meas)
  have hpol : ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        (ENNReal.ofReal (hypWeight m μ₁ μ₂ (hypPolarOrigin r ω)) *
          M.indicator 1 (hypPolarOrigin r ω)) * ENNReal.ofReal (Real.sinh r ^ m))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere = 0 := by
    have hl := lintegral_hypSpace_polar (hypOrigin m) hF_meas
    simp_rw [hypPolarAt_hypOrigin] at hl
    have hmul_w : (∫⁻ x : HypSpace m,
        ENNReal.ofReal (hypWeight m μ₁ μ₂ x) * M.indicator 1 x
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) =
        ∫⁻ x : HypSpace m, M.indicator 1 x ∂hypWeightMeasure m μ₁ μ₂ := by
      rw [hypWeightMeasure_def]
      exact (lintegral_withDensity_eq_lintegral_mul₀'
        (measurable_hypWeight m μ₁ μ₂).ennreal_ofReal.aemeasurable
        (measurable_const.indicator hM_meas).aemeasurable).symm
    rw [← hl, hmul_w, lintegral_indicator_one hM_meas, hM_zero]
  have hcont : Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ↦
      hypPolarOrigin p.2 p.1) := by
    simp_rw [← hypPolarAt_hypOrigin]
    exact (contMDiff_hypPolarAt (hypOrigin m)).continuous.comp
      (continuous_snd.prodMk continuous_fst)
  have hjoint_meas : Measurable (fun p :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ↦
      (ENNReal.ofReal (hypWeight m μ₁ μ₂ (hypPolarOrigin p.2 p.1)) *
        M.indicator 1 (hypPolarOrigin p.2 p.1)) * ENNReal.ofReal (Real.sinh p.2 ^ m)) :=
    (hF_meas.comp hcont.measurable).mul
      ((Real.continuous_sinh.pow m).measurable.comp measurable_snd).ennreal_ofReal
  have hae_ω := (lintegral_eq_zero_iff (hjoint_meas.lintegral_prod_right')).mp hpol
  have hS_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ := by
    rw [← ofReal_sphereArea (m + 1)]
    exact ENNReal.ofReal_pos.mpr (sphereArea_pos (Nat.le_add_left 1 m))
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        (ENNReal.ofReal (hypWeight m μ₁ μ₂ (hypPolarOrigin r ω₀)) *
          M.indicator 1 (hypPolarOrigin r ω₀)) * ENNReal.ofReal (Real.sinh r ^ m)) = 0 := by
    by_contra! hne
    exact hS_pos.ne' (by rw [← compl_empty]; exact ae_iff.mp (hae_ω.mono fun ω h0 ↦ hne ω h0))
  have hae_r := (lintegral_eq_zero_iff'
    (hjoint_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).mp hω₀
  have hc_r : Continuous (fun r : ℝ ↦ hypPolarOrigin r ω₀) :=
    hcont.comp (continuous_const.prodMk continuous_id)
  let N_r : Set ℝ := Ioi 0 ∩ {r : ℝ | hypPolarOrigin r ω₀ ∈ M}
  have hN_r_meas : MeasurableSet N_r := measurableSet_Ioi.inter (hM_meas.preimage hc_r.measurable)
  have hr_null : volume N_r = 0 := by
    have hae_sub : ∀ᵐ r ∂volume.restrict N_r, False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_r,
        ae_restrict_mem hN_r_meas] with r hr0 ⟨hr_pos, hrM⟩
      have hw_pos : 0 < hypWeight m μ₁ μ₂ (hypPolarOrigin r ω₀) := by
        rw [hypWeight_def, hypDist_hypOrigin_hypPolarOrigin hr_pos.le ω₀]
        exact mul_pos (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr hr_pos) _)
          (Real.rpow_pos_of_pos (Real.cosh_pos r) _)
      have hrM' : hypPolarOrigin r ω₀ ∈ M := hrM
      have hpos : 0 < (ENNReal.ofReal (hypWeight m μ₁ μ₂ (hypPolarOrigin r ω₀)) *
          M.indicator 1 (hypPolarOrigin r ω₀)) * ENNReal.ofReal (Real.sinh r ^ m) := by
        rw [indicator_of_mem hrM', Pi.one_apply, mul_one]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hw_pos).ne'
          (ENNReal.ofReal_pos.mpr (pow_pos (Real.sinh_pos_iff.mpr hr_pos) m)).ne'
      exact hpos.ne' hr0
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hae_sub
  let N : Set ℝ := Real.cosh '' N_r
  have hN_eq : N = Ioi 1 ∩ Real.arcosh ⁻¹' N_r := by
    ext t; simp only [N, N_r, mem_image, mem_inter_iff, mem_Ioi, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨r, ⟨hr0, hrM⟩, rfl⟩
      exact ⟨Real.one_lt_cosh.mpr hr0.ne', by rw [Real.arcosh_cosh hr0.le]; exact ⟨hr0, hrM⟩⟩
    · rintro ⟨ht1, hr0, hrM⟩; exact ⟨Real.arcosh t, ⟨hr0, hrM⟩, Real.cosh_arcosh ht1.le⟩
  have har : Measurable Real.arcosh := by
    rw [show Real.arcosh = fun x ↦ Real.log (x + Real.sqrt (x ^ 2 - 1)) from funext fun _ ↦ rfl]
    exact Real.measurable_log.comp
      (measurable_id.add
        (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).sub measurable_const)))
  have hN_meas : MeasurableSet N := hN_eq ▸ measurableSet_Ioi.inter (hN_r_meas.preimage har)
  have hN_vol : volume N = 0 := by
    rw [← setLIntegral_one]
    have heq : (∫⁻ _ in Real.cosh '' N_r, (1 : ℝ≥0∞)) =
        ∫⁻ r in N_r, ENNReal.ofReal (Real.sinh r) * (fun _ ↦ (1 : ℝ≥0∞)) (Real.cosh r) :=
      lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hN_r_meas
        (fun r _ ↦ (Real.hasDerivAt_cosh r).hasDerivWithinAt)
        (Real.cosh_strictMonoOn.monotoneOn.mono fun r hr ↦ Set.mem_Ici.mpr hr.1.le)
        (fun _ ↦ (1 : ℝ≥0∞))
    change (∫⁻ _ in Real.cosh '' N_r, (1 : ℝ≥0∞)) = 0
    rw [heq, Measure.restrict_eq_zero.mpr hr_null, lintegral_zero_measure]
  let g₀ : ℝ → E := (Ioi (1 : ℝ)).indicator (fun t ↦ f' (hypPolarOrigin (Real.arcosh t) ω₀))
  have hg₀_sm : StronglyMeasurable g₀ :=
    (hf'_sm.comp_measurable (hc_r.measurable.comp har)).indicator measurableSet_Ioi
  have hf₀_eq : ∀ t ∈ Ioi 1, t ∉ N → f₀ t = g₀ t := fun t ht1 htN ↦ by
    have hnot_mem : hypPolarOrigin (Real.arcosh t) ω₀ ∉ M := fun hmem ↦
      htN (by rw [hN_eq]; exact ⟨ht1, Real.arcosh_pos ht1, hmem⟩)
    have heq_f : radialHypOf m f₀ (hypPolarOrigin (Real.arcosh t) ω₀) =
        f' (hypPolarOrigin (Real.arcosh t) ω₀) := by_contra fun hne ↦ hnot_mem (hNM hne)
    rw [radialHypOf_hypPolarOrigin, Real.cosh_arcosh ht1.le] at heq_f
    simpa [g₀, ht1] using heq_f
  have hN_hyp : hypWeightMeasure m μ₁ μ₂
      ((fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x)) ⁻¹' N) = 0 := by
    have hpre : MeasurableSet
        ((fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x)) ⁻¹' N) :=
      hN_meas.preimage (measurable_cosh_hypDist m)
    rw [← lintegral_indicator_one hpre,
      show ((fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x)) ⁻¹' N).indicator
        (1 : HypSpace m → ℝ≥0∞) = radialHypOf m (N.indicator (fun _ ↦ 1)) from funext fun x ↦ by
          by_cases hx : Real.cosh (hypDist (hypOrigin m) x) ∈ N <;> simp [hx],
      lintegral_hypWeightMeasure_radialHypOf μ₁ μ₂ (measurable_const.indicator hN_meas)]
    have hae_N : ∀ᵐ t ∂volume, t ∉ N := ae_iff.mpr (by simpa using hN_vol)
    have hae : (fun t ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
        ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂)) =ᵐ[volume]
        fun _ ↦ (0 : ℝ≥0∞) := hae_N.mono fun t ht ↦ by simp [ht]
    rw [lintegral_congr_ae (ae_restrict_of_ae hae), lintegral_zero, mul_zero]
  refine ⟨g₀, hg₀_sm, radialHypOf_ae_eq_of_null (hypWeightMeasure_singleton_origin m μ₁ μ₂)
    hN_hyp hf₀_eq, fun k hk1 α ξ ↦ ?_⟩
  have hae_xi := radialHypOf_ae_eq_of_null (xiKSubmanifoldMeasure_singleton hk1 ξ (hypOrigin m))
    (xiKSubmanifoldMeasure_preimage_cosh_null hk1 ξ hN_meas hN_vol) hf₀_eq
  rw [weightedKPlaneTransform_def, weightedKPlaneTransform_def]
  exact integral_congr_ae (hae_xi.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Exact 1D `t = cosh d(0, x) ∈ (1, ∞)` expression for `weightedELpNormHyp` of a radial
function with strongly measurable profile `f₀` (`0 < p < ∞`). -/
theorem weightedELpNormHyp_radialHypOf {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {p : ℝ} (hp : 0 < p) (μ₁ μ₂ : ℝ) {f₀ : ℝ → E} (hf₀ : StronglyMeasurable f₀) :
    weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialHypOf m f₀) =
      (ENNReal.ofReal (sphereArea (m + 1)) *
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (‖f₀ t‖ ^ p) *
          ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂)) ^ (1 / p) := by
  have hsm : AEStronglyMeasurable (radialHypOf m f₀) (hypWeightMeasure m μ₁ μ₂) :=
    (stronglyMeasurable_radialHypOf hf₀).aestronglyMeasurable
  change eLpNorm (radialHypOf m f₀) (ENNReal.ofReal p) (hypWeightMeasure m μ₁ μ₂) = _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hsm, ENNReal.toReal_ofReal hp.le,
    show (fun x : HypSpace m ↦ ‖radialHypOf m f₀ x‖ₑ ^ p) =
      radialHypOf m (fun t ↦ ENNReal.ofReal (‖f₀ t‖ ^ p)) from funext fun x ↦ by
        rw [radialHypOf_apply, radialHypOf_apply, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le],
    lintegral_hypWeightMeasure_radialHypOf μ₁ μ₂ (hf₀.norm.measurable.pow_const p).ennreal_ofReal]

/-- Every radial distance shell `{ξ | distOriginXiK ξ ∈ Ioo a b}` (`0 ≤ a < b`) has strictly
positive `xiKMeasure`. -/
theorem xiKMeasure_distOriginXiK_Ioo_pos {m k : ℕ} (hk : k ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    0 < xiKMeasure m k hk {ξ : XiK m k | distOriginXiK ξ ∈ Ioo a b} := by
  let U : Set (XiK m k) := {ξ : XiK m k | distOriginXiK ξ ∈ Ioo a b}
  have hU : MeasurableSet U := measurableSet_Ioo.preimage (measurable_distOriginXiK m k)
  rw [← lintegral_indicator_one hU, lintegral_xiKMeasure m k hk (measurable_one.indicator hU)]
  have hsh_pos : 0 < Real.sinh ((a + b) / 2) := Real.sinh_pos_iff.mpr (by linarith)
  let c₀ : ℝ := Real.sinh ((a + b) / 2) ^ (m - k)
  have hc₀ : 0 < c₀ := pow_pos hsh_pos _
  have hsub : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      ENNReal.ofReal c₀ * ENNReal.ofReal (b - (a + b) / 2) ≤
        ∫⁻ θ in Ioi (0 : ℝ), U.indicator (1 : XiK m k → ℝ≥0∞)
          (orthActXiK Q (stdXiKAt m k hk θ)) *
          ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k) := fun Q ↦ by
    rw [← Real.volume_Ioo, ← setLIntegral_const (Ioo ((a + b) / 2) b)]
    refine (setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_).trans
      (lintegral_mono_set fun θ hθ ↦ show (0 : ℝ) < θ by linarith [hθ.1, ha, hab])
    have hθU : orthActXiK Q (stdXiKAt m k hk θ) ∈ U := by
      simp only [U, mem_ofPred_eq, distOriginXiK_orthActXiK,
        distOriginXiK_stdXiKAt m k hk (show 0 ≤ θ by linarith [hθ.1, ha])]
      exact ⟨by linarith [hθ.1], hθ.2⟩
    rw [indicator_of_mem hθU, Pi.one_apply, one_mul]
    exact ENNReal.ofReal_le_ofReal (by
      have h1 : c₀ ≤ Real.sinh θ ^ (m - k) :=
        pow_le_pow_left₀ hsh_pos.le (Real.sinh_le_sinh.mpr hθ.1.le) _
      have h2 : (1 : ℝ) ≤ Real.cosh θ ^ k := one_le_pow₀ (Real.one_le_cosh θ)
      nlinarith [hc₀])
  have hconst : ENNReal.ofReal c₀ * ENNReal.ofReal (b - (a + b) / 2) =
      ∫⁻ _ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        ENNReal.ofReal c₀ * ENNReal.ofReal (b - (a + b) / 2)
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := by
    rw [lintegral_const, measure_univ, mul_one]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
    (sphereArea_pos (Nat.le_add_left 1 (m - k)))).ne' ((ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr hc₀).ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne').trans_le
    (hconst.symm ▸ lintegral_mono hsub)).ne'

/-- Lower bound for `eLpNorm ... ∞ (xiKMeasure m k hk)` from a uniform pointwise bound on a
positive-measure set `U`. -/
theorem le_eLpNorm_top_xiKMeasure_of_pos_measure {E : Type*} [NormedAddCommGroup E]
    {m k : ℕ} (hk : k ≤ m) {φ : XiK m k → E} {U : Set (XiK m k)} (hU_meas : MeasurableSet U)
    (hU_pos : 0 < xiKMeasure m k hk U) {L : ℝ} (hpt : ∀ ξ ∈ U, L ≤ ‖φ ξ‖) :
    ENNReal.ofReal L ≤ eLpNorm φ ∞ (xiKMeasure m k hk) := by
  by_cases hsm : AEStronglyMeasurable φ (xiKMeasure m k hk)
  · rw [eLpNorm_exponent_top hsm, eLpNormEssSup_eq_essSup_eNorm]
    by_contra! hlt
    have hae := ae_le_essSup (μ := xiKMeasure m k hk) (f := fun ξ ↦ ‖φ ξ‖ₑ)
      ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩
    have hae_false : ∀ᵐ ξ ∂(xiKMeasure m k hk).restrict U, False := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hU_meas] with ξ hle hξU
      exact not_lt_of_ge ((ofReal_norm (φ ξ) ▸ ENNReal.ofReal_le_ofReal (hpt ξ hξU)).trans hle) hlt
    exact hU_pos.ne' (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hae_false)
  · rw [eLpNorm_of_not_aestronglyMeasurable hsm]; exact le_top

/-! ### 3. Elementary Comparison and Asymptotic Exponent Helpers -/

private lemma rpow_le_max_rpow_mul {a b x y s : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hlo : a * y ≤ x) (hhi : x ≤ b * y) : x ^ s ≤ max (a ^ s) (b ^ s) * y ^ s := by
  have hx : 0 < x := lt_of_lt_of_le (mul_pos ha hy) hlo
  by_cases hs : 0 ≤ s
  · have hb : 0 < b := by nlinarith [hx]
    exact (Real.rpow_le_rpow hx.le hhi hs).trans_eq (Real.mul_rpow hb.le hy.le) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le _))
  · exact (Real.rpow_le_rpow_of_nonpos (mul_pos ha hy) hlo (le_of_not_ge hs)).trans_eq
      (Real.mul_rpow ha.le hy.le) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _))

private lemma min_rpow_mul_le {a b x y s : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hlo : a * y ≤ x) (hhi : x ≤ b * y) : min (a ^ s) (b ^ s) * y ^ s ≤ x ^ s := by
  have hx : 0 < x := lt_of_lt_of_le (mul_pos ha hy) hlo
  by_cases hs : 0 ≤ s
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hy.le _)).trans_eq
      (Real.mul_rpow ha.le hy.le).symm |>.trans (Real.rpow_le_rpow (mul_pos ha hy).le hlo hs)
  · have hb : 0 < b := by nlinarith [hx]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hy.le _)).trans_eq
      (Real.mul_rpow hb.le hy.le).symm |>.trans
      (Real.rpow_le_rpow_of_nonpos hx hhi (le_of_not_ge hs))

private lemma rpow_le_max_of_mem {a b x s : ℝ} (ha : 0 < a) (hlo : a ≤ x) (hhi : x ≤ b) :
    x ^ s ≤ max (a ^ s) (b ^ s) := by
  simpa [Real.one_rpow] using
    rpow_le_max_rpow_mul ha one_pos (by simpa using hlo) (by simpa using hhi) (s := s)

private lemma min_le_rpow_of_mem {a b x s : ℝ} (ha : 0 < a) (hlo : a ≤ x) (hhi : x ≤ b) :
    min (a ^ s) (b ^ s) ≤ x ^ s := by
  simpa [Real.one_rpow] using
    min_rpow_mul_le ha one_pos (by simpa using hlo) (by simpa using hhi) (s := s)

private lemma exponent_le_of_forall_Ioo_small {c C e₁ e₂ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), c * δ ^ e₁ ≤ C * δ ^ e₂) : e₂ ≤ e₁ := by
  by_contra! hlt
  have hdiff : 0 < e₂ - e₁ := sub_pos.mpr hlt
  let δ : ℝ := min (1 / 8) ((c / (2 * C)) ^ (1 / (e₂ - e₁)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hbd := h δ ⟨hδ0, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hdiv : c / C ≤ δ ^ (e₂ - e₁) := by
    have h1 : 0 < δ ^ e₁ := Real.rpow_pos_of_pos hδ0 _
    calc c / C = (c * δ ^ e₁) / (C * δ ^ e₁) := by field_simp [hC.ne', h1.ne']
      _ ≤ (C * δ ^ e₂) / (C * δ ^ e₁) := div_le_div_of_nonneg_right hbd (by positivity)
      _ = δ ^ (e₂ - e₁) := by rw [Real.rpow_sub hδ0]; field_simp [hC.ne']
  have hpow : δ ^ (e₂ - e₁) ≤ c / (2 * C) := by
    refine (Real.rpow_le_rpow hδ0.le (min_le_right _ _) hdiff.le).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one]
  linarith [hdiv.trans hpow, show c / C = 2 * (c / (2 * C)) by ring,
    show (0 : ℝ) < c / (2 * C) by positivity]

private lemma exponent_le_of_forall_Ici_large {c C e₁ e₂ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ R : ℝ, 4 ≤ R → c * R ^ e₁ ≤ C * R ^ e₂) : e₁ ≤ e₂ := by
  by_contra! hlt
  have hdiff : 0 < e₁ - e₂ := sub_pos.mpr hlt
  let R : ℝ := max 4 ((2 * C / c) ^ (1 / (e₁ - e₂)))
  have hR0 : 0 < R := by linarith [le_max_left 4 ((2 * C / c) ^ (1 / (e₁ - e₂)))]
  have hbd := h R (le_max_left _ _)
  have hdiv : R ^ (e₁ - e₂) ≤ C / c := by
    rw [le_div_iff₀ hc, Real.rpow_sub hR0, div_mul_eq_mul_div,
      div_le_iff₀ (Real.rpow_pos_of_pos hR0 e₂)]; linarith
  have hpow : 2 * C / c ≤ R ^ (e₁ - e₂) := by
    refine (le_of_eq ?_).trans (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hdiff.le)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one]
  have hbad := hpow.trans hdiv; rw [mul_div_assoc] at hbad
  linarith [show (0 : ℝ) < C / c by positivity]

/-! ### 4. 1D `XiK` Norm Formula, Logarithmic Bounds, and Radial Shell Test Functions -/

private lemma image_cosh_Ioi_zero' : Real.cosh '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
  ext t; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ by
      rw [← Real.cosh_zero]
      exact Real.cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr,
    fun ht ↦ ⟨Real.arcosh t, Real.arcosh_pos ht, Real.cosh_arcosh ht.le⟩⟩

/-- One-dimensional `s = cosh d(0, ξ) ∈ (1, ∞)` integral formula on `xiKWeightMeasure`. -/
theorem lintegral_xiKWeightMeasure_cosh {m k : ℕ} (hk : k ≤ m) (ν₁ ν₂ : ℝ)
    {F₀ : ℝ → ℝ≥0∞} (hF₀ : Measurable F₀) :
    ∫⁻ ξ, F₀ (Real.cosh (distOriginXiK ξ)) ∂xiKWeightMeasure m k hk ν₁ ν₂ =
      ENNReal.ofReal (sphereArea (m - k + 1)) *
        ∫⁻ s in Ioi (1 : ℝ), F₀ s *
          ENNReal.ofReal
            ((s ^ 2 - 1) ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) *
              s ^ (ν₂ + (k : ℝ))) := by
  have hcomp : (fun ξ : XiK m k ↦ F₀ (Real.cosh (distOriginXiK ξ))) =
      fun ξ ↦ (F₀ ∘ Real.cosh) (distOriginXiK ξ) := rfl
  rw [hcomp, lintegral_xiKWeightMeasure_dist hk ν₁ ν₂ (hF₀.comp Real.continuous_cosh.measurable)]
  congr 1; symm
  rw [← image_cosh_Ioi_zero',
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
      (fun h _ ↦ (Real.hasDerivAt_cosh h).hasDerivWithinAt)
      (Real.cosh_strictMonoOn.monotoneOn.mono Ioi_subset_Ici_self)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun h (hh : 0 < h) ↦ ?_
  have hsh : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh
  have hch : 0 < Real.cosh h := Real.cosh_pos h
  have hrpow : ((Real.cosh h ^ 2 - 1) ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1)) =
      Real.sinh h ^ (ν₁ + ((m : ℝ) - (k : ℝ)) - 1) := by
    rw [show Real.cosh h ^ 2 - 1 = Real.sinh h ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq h],
      ← Real.rpow_natCast (Real.sinh h) 2, ← Real.rpow_mul hsh.le]
    congr 1; push_cast; ring
  rw [hrpow, mul_comm (ENNReal.ofReal (Real.sinh h)), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  calc Real.sinh h ^ (ν₁ + ((m : ℝ) - (k : ℝ)) - 1) * Real.cosh h ^ (ν₂ + (k : ℝ)) * Real.sinh h
      = (Real.sinh h ^ (ν₁ + ((m : ℝ) - (k : ℝ)) - 1) * Real.sinh h ^ (1 : ℝ)) *
          Real.cosh h ^ (ν₂ + (k : ℝ)) := by rw [Real.rpow_one]; ring
    _ = Real.sinh h ^ (ν₁ + ((m : ℝ) - (k : ℝ))) * Real.cosh h ^ (ν₂ + (k : ℝ)) := by
        rw [← Real.rpow_add hsh]; congr 2; ring

/-- Exact 1D `s = cosh d(0, ξ) ∈ (1, ∞)` expression for `weightedELpNormXiK` of a radial
function `ξ ↦ φ₀ (cosh d(0, ξ))` (`0 < r < ∞`). -/
theorem weightedELpNormXiK_cosh_eq {E : Type*} [NormedAddCommGroup E]
    {m k : ℕ} (hk : k ≤ m) {r : ℝ} (hr : 0 < r) (ν₁ ν₂ : ℝ)
    {φ₀ : ℝ → E} (hφ₀ : StronglyMeasurable φ₀) :
    weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂
        (fun ξ ↦ φ₀ (Real.cosh (distOriginXiK ξ))) =
      (ENNReal.ofReal (sphereArea (m - k + 1)) *
        ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (‖φ₀ s‖ ^ r) *
          ENNReal.ofReal
            ((s ^ 2 - 1) ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) *
              s ^ (ν₂ + (k : ℝ)))) ^ (1 / r) := by
  have hsm : AEStronglyMeasurable (fun ξ : XiK m k ↦ φ₀ (Real.cosh (distOriginXiK ξ)))
      (xiKWeightMeasure m k hk ν₁ ν₂) :=
    (hφ₀.comp_measurable
      (Real.continuous_cosh.measurable.comp (measurable_distOriginXiK m k))).aestronglyMeasurable
  change eLpNorm (fun ξ ↦ φ₀ (Real.cosh (distOriginXiK ξ))) (ENNReal.ofReal r)
    (xiKWeightMeasure m k hk ν₁ ν₂) = _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hsm, ENNReal.toReal_ofReal hr.le,
    show (fun ξ : XiK m k ↦ ‖φ₀ (Real.cosh (distOriginXiK ξ))‖ₑ ^ r) =
      (fun ξ ↦ (fun s ↦ ENNReal.ofReal (‖φ₀ s‖ ^ r)) (Real.cosh (distOriginXiK ξ))) from
        funext fun ξ ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le],
    lintegral_xiKWeightMeasure_cosh hk ν₁ ν₂ (hφ₀.norm.measurable.pow_const r).ennreal_ofReal]

private lemma lintegral_Ioo_inv_ge_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ENNReal.ofReal (Real.log (b / a)) ≤ ∫⁻ s in Ioo a b, ENNReal.ofReal s⁻¹ := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s⁻¹) (uIcc a b) := continuousOn_inv₀.mono fun x hx ↦ by
    rw [uIcc_of_le hab] at hx; exact (ha.trans_le hx.1).ne'
  have hder : ∀ x ∈ uIcc a b, HasDerivAt Real.log x⁻¹ x := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx; exact Real.hasDerivAt_log (ha.trans_le hx.1).ne'
  have hint : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume a b := hcont.intervalIntegrable
  rw [Real.log_div (ha.trans_le hab).ne' ha.ne',
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun s : ℝ ↦ s⁻¹ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ inv_nonneg.mpr (ha.trans hs.1).le
  rw [ofReal_integral_eq_lintegral_ofReal (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    hint).mono_set Ioo_subset_Ioc_self) hnn]

private lemma lintegral_Ioo_sub_inv_ge_log {c a b : ℝ} (hab : a ≤ b) (hbc : b < c) :
    ENNReal.ofReal (Real.log ((c - a) / (c - b))) ≤
      ∫⁻ s in Ioo a b, ENNReal.ofReal (c - s)⁻¹ := by
  have heq : (Ioo a b).indicator (fun s : ℝ ↦ ENNReal.ofReal (c - s)⁻¹) =
      fun s ↦ (Ioo (c - b) (c - a)).indicator (fun u : ℝ ↦ ENNReal.ofReal u⁻¹) (c - s) := by
    ext s; by_cases hs : s ∈ Ioo a b
    · have hs' : c - s ∈ Ioo (c - b) (c - a) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [indicator_of_mem hs, indicator_of_mem hs']
    · have hs' : c - s ∉ Ioo (c - b) (c - a) := fun ⟨h1, h2⟩ ↦ hs ⟨by linarith, by linarith⟩
      rw [indicator_of_notMem hs, indicator_of_notMem hs']
  rw [← lintegral_indicator measurableSet_Ioo, heq, lintegral_sub_left_eq_self _ c,
    lintegral_indicator measurableSet_Ioo]
  exact lintegral_Ioo_inv_ge_log (sub_pos.mpr hbc) (by linarith)

private abbrev radialShell {E : Type*} [SMul ℝ E] (m : ℕ) (a b : ℝ) (e₀ : E) :
    HypSpace m → E :=
  radialHypOf m (fun t ↦ (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t • e₀)

private lemma stronglyMeasurable_radialShell_profile {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b : ℝ) (e₀ : E) :
    StronglyMeasurable (fun t : ℝ ↦ (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t • e₀) :=
  (measurable_one.indicator measurableSet_Ioo).stronglyMeasurable.smul stronglyMeasurable_const

private lemma memWeightedLpHyp_radialShell_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {p : ℝ} (hp : 0 < p) (μ₁ μ₂ : ℝ) {e₀ : E} (he₀ : ‖e₀‖ = 1)
    {a b M : ℝ} (ha : 1 < a) (hab : a < b) (hM : 0 ≤ M)
    (hbd : ∀ t ∈ Ioo a b, (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂ ≤ M) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialShell m a b e₀) ∧
      weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialShell m a b e₀) ≤
        ENNReal.ofReal ((sphereArea (m + 1) * M * (b - a)) ^ (1 / p)) := by
  have hnorm_eq : weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialShell m a b e₀) =
      (ENNReal.ofReal (sphereArea (m + 1)) *
        ∫⁻ t in Ioo a b,
          ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂)) ^ (1 / p) := by
    rw [weightedELpNormHyp_radialHypOf hp μ₁ μ₂ (stronglyMeasurable_radialShell_profile a b e₀)]
    congr 2
    have hfun : ∀ t : ℝ, ENNReal.ofReal (‖(Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t • e₀‖ ^ p) =
        (Ioo a b).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := fun t ↦ by
      by_cases ht : t ∈ Ioo a b <;> simp [ht, he₀, hp.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [hfun t],
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo a b
    · have ht1 : t ∈ Ioi (1 : ℝ) := ha.trans ht.1
      simp [ht, ht1]
    · by_cases ht1 : t ∈ Ioi (1 : ℝ) <;> simp [ht, ht1]
  have hle_M : ∫⁻ t in Ioo a b,
      ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) ≤
      ENNReal.ofReal M * ENNReal.ofReal (b - a) :=
    (setLIntegral_mono' measurableSet_Ioo fun t ht ↦
      ENNReal.ofReal_le_ofReal (hbd t ht)).trans_eq (by rw [setLIntegral_const, Real.volume_Ioo])
  have hnorm_le : weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialShell m a b e₀) ≤
      ENNReal.ofReal ((sphereArea (m + 1) * M * (b - a)) ^ (1 / p)) := by
    rw [hnorm_eq]
    refine (ENNReal.rpow_le_rpow
      (mul_le_mul_of_nonneg_left hle_M bot_le) (by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (sphereArea_nonneg _), ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (sphereArea_nonneg _) hM)
        (sub_pos.mpr hab).le) (by positivity)]
  exact ⟨hnorm_le.trans_lt ENNReal.ofReal_lt_top, hnorm_le⟩

private lemma le_weightedKPlaneTransform_radialShell {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) {α : ℝ}
    {e₀ : E} (he₀ : ‖e₀‖ = 1) {a b L₀ : ℝ} (ha : 1 < a) (hab : a < b)
    (ξ : XiK m k) (hsa : Real.cosh (distOriginXiK ξ) < a) (hL₀ : 0 ≤ L₀)
    (hpt : ∀ t ∈ Ioo a b, L₀ ≤ (t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (α / 2 - 1)) :
    ENNReal.ofReal ((sphereArea k / Real.cosh (distOriginXiK ξ) ^ (α - 1)) * L₀ * (b - a)) ≤
      ‖weightedKPlaneTransform hk1 α (radialShell m a b e₀) ξ‖ₑ := by
  set s := Real.cosh (distOriginXiK ξ); have hs1 : 1 ≤ s := Real.one_le_cosh _
  rw [weightedKPlaneTransform_radialHypOf hk1 α (stronglyMeasurable_radialShell_profile a b e₀) ξ,
    show (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (α / 2 - 1) •
      ((Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t • e₀)) =
      fun t ↦ ((t ^ 2 - s ^ 2) ^ (α / 2 - 1) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t) • e₀ from
      funext fun t ↦ smul_smul _ _ e₀,
    integral_smul_const, smul_smul, eNorm_smul, Real.eNorm_eq_ofReal_abs,
    ← ofReal_norm, he₀, ENNReal.ofReal_one, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpref_pos : 0 < sphereArea k / s ^ (α - 1) :=
    div_pos (sphereArea_pos hk1) (Real.rpow_pos_of_pos (by linarith) _)
  have hint_real : IntegrableOn (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (α / 2 - 1)) (Ioo a b) := by
    let M₀ : ℝ := max ((a ^ 2 - s ^ 2) ^ (α / 2 - 1)) ((b ^ 2 - s ^ 2) ^ (α / 2 - 1))
    refine (integrableOn_const (C := M₀) measure_Ioo_lt_top.ne).mono'
      (((continuous_id.pow 2).sub continuous_const).measurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsq_pos : 0 < t ^ 2 - s ^ 2 := by nlinarith [ht.1, hsa, hs1]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsq_pos.le _)]
    by_cases hα2 : 0 ≤ α / 2 - 1
    · exact (Real.rpow_le_rpow hsq_pos.le (by nlinarith [ht.1, ht.2, ha, hs1]) hα2).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by nlinarith [hsa, hs1]) (by nlinarith [ht.1, hsa, hs1])
        (le_of_not_ge hα2)).trans (le_max_left _ _)
  have hint_eq : (∫ t in Ioi s, (t ^ 2 - s ^ 2) ^ (α / 2 - 1) *
      (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t) =
      ∫ t in Ioo a b, (t ^ 2 - s ^ 2) ^ (α / 2 - 1) := by
    rw [show (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (α / 2 - 1) *
        (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t) =
        (Ioo a b).indicator (fun t ↦ (t ^ 2 - s ^ 2) ^ (α / 2 - 1)) from funext fun t ↦ by
          by_cases ht : t ∈ Ioo a b <;> simp [ht],
      setIntegral_indicator measurableSet_Ioo,
      show Ioi s ∩ Ioo a b = Ioo a b from inter_eq_right.mpr fun t ht ↦ lt_trans hsa ht.1]
  rw [hint_eq]
  have hmono : L₀ * (b - a) ≤ ∫ t in Ioo a b, (t ^ 2 - s ^ 2) ^ (α / 2 - 1) := by
    rw [(show L₀ * (b - a) = ∫ _ in Ioo a b, L₀ by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul, mul_comm])]
    exact setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hint_real
      measurableSet_Ioo hpt
  rw [abs_of_nonneg (mul_nonneg hpref_pos.le ((mul_nonneg hL₀ (sub_pos.mpr hab).le).trans hmono)),
    mul_assoc (sphereArea k / s ^ (α - 1))]
  exact mul_le_mul_of_nonneg_left hmono hpref_pos.le

private lemma le_weightedELpNormXiK_radialShell {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α r : ℝ}
    (hr : 0 < r) (ν₁ ν₂ : ℝ) {e₀ : E} (he₀ : ‖e₀‖ = 1) {a b s₁ s₂ : ℝ}
    (ha : 1 < a) (hab : a < b) (hs₁ : 1 ≤ s₁) (hs₂a : s₂ ≤ a)
    {L₀ : ℝ → ℝ} (hL₀_meas : Measurable L₀) (hL₀_nn : ∀ s ∈ Ioo s₁ s₂, 0 ≤ L₀ s)
    (hpt : ∀ s ∈ Ioo s₁ s₂, ∀ t ∈ Ioo a b, L₀ s ≤ (t ^ 2 - s ^ 2) ^ (α / 2 - 1)) :
    (ENNReal.ofReal (sphereArea (m - k + 1)) *
      ∫⁻ s in Ioo s₁ s₂,
        ENNReal.ofReal (((sphereArea k / s ^ (α - 1)) * L₀ s * (b - a)) ^ r) *
        ENNReal.ofReal
          ((s ^ 2 - 1) ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) *
            s ^ (ν₂ + (k : ℝ)))) ^ (1 / r) ≤
      weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂
        (weightedKPlaneTransform hk1 α (radialShell m a b e₀)) := by
  let ψ : ℝ → ℝ :=
    (Ioo s₁ s₂).indicator (fun s ↦ (sphereArea k / s ^ (α - 1)) * L₀ s * (b - a))
  have hψ_sm : StronglyMeasurable ψ :=
    ((((measurable_const.div (measurable_id.pow_const _)).mul hL₀_meas).mul
      measurable_const).indicator measurableSet_Ioo).stronglyMeasurable
  have hψ_xi_sm : AEStronglyMeasurable (fun ξ : XiK m k ↦ ψ (Real.cosh (distOriginXiK ξ)))
      (xiKWeightMeasure m k hk ν₁ ν₂) :=
    (hψ_sm.comp_measurable
      (Real.continuous_cosh.measurable.comp (measurable_distOriginXiK m k))).aestronglyMeasurable
  have hmono : weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂
      (fun ξ ↦ ψ (Real.cosh (distOriginXiK ξ))) ≤
      weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂
        (weightedKPlaneTransform hk1 α (radialShell m a b e₀)) := by
    refine eLpNorm_mono_eNorm hψ_xi_sm fun ξ ↦ ?_
    by_cases hmem : Real.cosh (distOriginXiK ξ) ∈ Ioo s₁ s₂
    · have hψ_nn : 0 ≤ ψ (Real.cosh (distOriginXiK ξ)) := by
        dsimp only [ψ]; rw [indicator_of_mem hmem]
        exact mul_nonneg (mul_nonneg (div_nonneg (sphereArea_nonneg _)
          (Real.rpow_nonneg (Real.cosh_pos _).le _)) (hL₀_nn _ hmem)) (sub_pos.mpr hab).le
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hψ_nn]
      dsimp only [ψ]; rw [indicator_of_mem hmem]
      exact le_weightedKPlaneTransform_radialShell hk1 he₀ ha hab ξ
        (lt_of_lt_of_le hmem.2 hs₂a) (hL₀_nn _ hmem) (hpt _ hmem)
    · dsimp only [ψ]; rw [indicator_of_notMem hmem, eNorm_zero]; exact bot_le
  refine le_trans ?_ hmono
  rw [weightedELpNormXiK_cosh_eq hk hr ν₁ ν₂ hψ_sm]
  refine ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left ?_ bot_le) (by positivity)
  have heq_int : (fun s : ℝ ↦ ENNReal.ofReal (‖ψ s‖ ^ r) *
      ENNReal.ofReal ((s ^ 2 - 1) ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) *
        s ^ (ν₂ + (k : ℝ)))) =
      (Ioo s₁ s₂).indicator (fun s ↦
        ENNReal.ofReal (((sphereArea k / s ^ (α - 1)) * L₀ s * (b - a)) ^ r) *
        ENNReal.ofReal ((s ^ 2 - 1) ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) *
          s ^ (ν₂ + (k : ℝ)))) := by
    ext s; by_cases hs : s ∈ Ioo s₁ s₂
    · have hnn : 0 ≤ (sphereArea k / s ^ (α - 1)) * L₀ s * (b - a) :=
        mul_nonneg (mul_nonneg (div_nonneg (sphereArea_nonneg _)
          (Real.rpow_nonneg (by linarith [hs.1]) _)) (hL₀_nn s hs)) (sub_pos.mpr hab).le
      simp [ψ, hs, Real.norm_of_nonneg hnn]
    · simp [ψ, hs, hr.ne']
  rw [heq_int, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun s ↦ ?_
  by_cases hs : s ∈ Ioo s₁ s₂
  · simp [hs, hs₁.trans_lt hs.1]
  · simp [hs]

private lemma rpow_factor_pull {A X W L r : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (hr : 0 < r) :
    (A * (X ^ r * W * L)) ^ (1 / r) = (A * W * L) ^ (1 / r) * X := by
  have h1 : A * (X ^ r * W * L) = (A * W * L) * X ^ r := by ring
  rw [h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hX r), ← Real.rpow_mul hX,
    mul_one_div_cancel hr.ne', Real.rpow_one]

private lemma radialShell_const_test_ineq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r C : ℝ} (hC_pos : 0 < C) (hp : 0 < p) (hr : 0 < r)
    (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (hC : ∀ {f : HypSpace m → E}, IsRadialHyp f →
      MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ f →
      MemWeightedLpXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ f)
    {a b s₁ s₂ M_p S_hi L₀ W_lo : ℝ}
    (ha : 1 < a) (hab : a < b) (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ < s₂) (hs₂a : s₂ ≤ a)
    (hM_p : 0 ≤ M_p) (hS_hi : 0 < S_hi) (hL₀ : 0 ≤ L₀) (hW_lo : 0 ≤ W_lo)
    (hp_bd : ∀ t ∈ Ioo a b, (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂ ≤ M_p)
    (hS_bd : ∀ s ∈ Ioo s₁ s₂, s ^ (α - 1) ≤ S_hi)
    (hL_bd : ∀ s ∈ Ioo s₁ s₂, ∀ t ∈ Ioo a b, L₀ ≤ (t ^ 2 - s ^ 2) ^ (α / 2 - 1))
    (hW_bd : ∀ s ∈ Ioo s₁ s₂,
      W_lo ≤ (s ^ 2 - 1) ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) * s ^ (ν₂ + (k : ℝ))) :
    (sphereArea (m - k + 1) * W_lo * (s₂ - s₁)) ^ (1 / r) *
        ((sphereArea k / S_hi) * L₀ * (b - a)) ≤
      C * (sphereArea (m + 1) * M_p * (b - a)) ^ (1 / p) := by
  have hsp1 := (sphereArea_pos (Nat.le_add_left 1 (m - k))).le
  have hsp2 := (sphereArea_pos hk1).le
  have hsp3 := (sphereArea_pos (Nat.le_add_left 1 m)).le
  have hba : 0 < b - a := sub_pos.mpr hab
  have hs21 : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
  have hK_nn : 0 ≤ (sphereArea k / S_hi) * L₀ * (b - a) :=
    mul_nonneg (mul_nonneg (div_nonneg hsp2 hS_hi.le) hL₀) hba.le
  obtain ⟨hf_mem, hf_norm⟩ := memWeightedLpHyp_radialShell_le hp μ₁ μ₂ he₀ ha hab hM_p hp_bd
  have hlow := le_weightedELpNormXiK_radialShell hk1 hk hr ν₁ ν₂ he₀ ha hab hs₁ hs₂a
    (L₀ := fun _ ↦ L₀) measurable_const (fun _ _ ↦ hL₀) hL_bd
  have hconst_le : ENNReal.ofReal ((sphereArea (m - k + 1) *
      (((sphereArea k / S_hi) * L₀ * (b - a)) ^ r * W_lo * (s₂ - s₁))) ^ (1 / r)) ≤
      weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂
        (weightedKPlaneTransform hk1 α (radialShell m a b e₀)) := by
    refine le_trans ?_ hlow
    rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hsp1 (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg hK_nn _) hW_lo) hs21.le)) (by positivity), ENNReal.ofReal_mul hsp1]
    refine ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left ?_ bot_le) (by positivity)
    have hvol : ENNReal.ofReal (((sphereArea k / S_hi) * L₀ * (b - a)) ^ r * W_lo * (s₂ - s₁)) =
        ∫⁻ _ in Ioo s₁ s₂, ENNReal.ofReal (((sphereArea k / S_hi) * L₀ * (b - a)) ^ r * W_lo) := by
      rw [setLIntegral_const, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hK_nn _) hW_lo)]
    rw [hvol]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_mul (Real.rpow_nonneg
      (mul_nonneg (mul_nonneg (div_nonneg hsp2
        (Real.rpow_nonneg (by linarith [hs₁, hs.1]) _)) hL₀) hba.le) _))
    have h1 : (sphereArea k / S_hi) * L₀ * (b - a) ≤ (sphereArea k / s ^ (α - 1)) * L₀ * (b - a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hsp2 (Real.rpow_pos_of_pos (by linarith [hs₁, hs.1]) _)
          (hS_bd s hs)) hL₀) hba.le
    exact mul_le_mul (Real.rpow_le_rpow hK_nn h1 hr.le) (hW_bd s hs) hW_lo
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg (div_nonneg hsp2
        (Real.rpow_nonneg (by linarith [hs₁, hs.1]) _)) hL₀) hba.le) _)
  have htot := hconst_le.trans ((hC (isRadialHyp_radialHypOf m _) hf_mem).2.trans
    (mul_le_mul_of_nonneg_left hf_norm bot_le))
  rw [← ENNReal.ofReal_mul hC_pos.le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg hsp3 hM_p) hba.le) _))] at htot
  rwa [rpow_factor_pull hsp1 hK_nn hW_lo hs21.le hr] at htot

/-! ### 5. Theorem 5.2 (Necessity), Remark 5.4, and Erratum 2 -/

private lemma not_lintegral_Ioo_one_rpow_le {γ : ℝ} (hγ : γ ≤ -1) {M : ℝ} (hM : 0 < M) :
    ¬ (∫⁻ s in Ioo (1 : ℝ) (3 / 2), ENNReal.ofReal ((s ^ 2 - 1) ^ γ * M)) < ⊤ := by
  intro hlt
  have hge : ∀ ε ∈ Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal (3 ^ γ * M * Real.log ((1 / 2) / ε)) ≤
      ∫⁻ s in Ioo (1 : ℝ) (3 / 2), ENNReal.ofReal ((s ^ 2 - 1) ^ γ * M) := fun ε hε ↦ by
    have hlog := lintegral_Ioo_inv_ge_log hε.1 (show ε ≤ 1 / 2 by linarith [hε.2])
    have him : (fun s : ℝ ↦ s - 1) '' Ioo (1 + ε) (3 / 2) = Ioo ε (1 / 2) := by
      ext u; simp only [mem_image, mem_Ioo]
      exact ⟨by rintro ⟨s, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith,
        fun ⟨h1, h2⟩ ↦ ⟨u + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hsub_eq := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
      (s := Ioo (1 + ε) (3 / 2)) measurableSet_Ioo
      (fun s _ ↦ ((hasDerivAt_id' s).sub_const 1).hasDerivWithinAt)
      (fun _ _ _ _ hxy ↦ sub_le_sub_right hxy 1) (fun u : ℝ ↦ ENNReal.ofReal u⁻¹)
    rw [him] at hsub_eq
    have hsub : ∫⁻ u in Ioo ε (1 / 2), ENNReal.ofReal u⁻¹ ≤
        ∫⁻ s in Ioo (1 + ε) (3 / 2), ENNReal.ofReal ((s - 1)⁻¹) :=
      hsub_eq.symm ▸ (setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp).le
    have hpow_ge : ENNReal.ofReal (3 ^ γ * M) *
        ∫⁻ s in Ioo (1 + ε) (3 / 2), ENNReal.ofReal ((s - 1)⁻¹) ≤
        ∫⁻ s in Ioo (1 : ℝ) (3 / 2), ENNReal.ofReal ((s ^ 2 - 1) ^ γ * M) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
        (lintegral_mono_set (Ioo_subset_Ioo (by linarith [hε.1]) le_rfl))
      have hs1 : 0 < s - 1 := by linarith [hs.1, hε.1]
      have h1 : (s - 1)⁻¹ ≤ (s - 1) ^ γ := by
        rw [← Real.rpow_neg_one (s - 1)]
        exact Real.rpow_le_rpow_of_exponent_ge hs1 (by linarith [hs.2]) hγ
      have h2 : (3 * (s - 1)) ^ γ ≤ (s ^ 2 - 1) ^ γ :=
        Real.rpow_le_rpow_of_nonpos (by nlinarith [hs.1, hε.1]) (by nlinarith [hs.2]) (by linarith)
      rw [Real.mul_rpow zero_le_three hs1.le] at h2; rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg zero_le_three γ); nlinarith [hM])
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hlog.trans hsub) bot_le).trans hpow_ge
  let B : ℝ := (∫⁻ s in Ioo (1 : ℝ) (3 / 2), ENNReal.ofReal ((s ^ 2 - 1) ^ γ * M)).toReal + 1
  have hB_lt : 0 < B := by positivity
  have hB_eq : ∫⁻ s in Ioo (1 : ℝ) (3 / 2), ENNReal.ofReal ((s ^ 2 - 1) ^ γ * M) ≤
      ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal hlt.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith))
  let c₀ : ℝ := 3 ^ γ * M; have hc₀ : 0 < c₀ := by positivity
  let ε : ℝ := min (1 / 8) ((1 / 2) * Real.exp (-(B + 1) / c₀))
  have hε_mem : ε ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hbad := (hge ε hε_mem).trans hB_eq; rw [ENNReal.ofReal_le_ofReal_iff hB_lt.le] at hbad
  have h2 : Real.exp ((B + 1) / c₀) ≤ (1 / 2) / ε := by
    rw [le_div_iff₀ hε_mem.1]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le).trans_eq (by
      rw [mul_left_comm, ← Real.exp_add, show (B + 1) / c₀ + -(B + 1) / c₀ = 0 by ring,
        Real.exp_zero, mul_one])
  have hlog_ge := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at hlog_ge
  have := mul_le_mul_of_nonneg_left hlog_ge hc₀.le
  rw [mul_div_cancel₀ _ hc₀.ne'] at this; linarith

private lemma rpow_prod_lhs {A W S k₀ L₀ c₀ d₁ e₁ e₂ eL l₁ l₂ q X : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hd₁ : 0 ≤ d₁) (hX : 0 < X) :
    (A * (W * X ^ e₁) * (d₁ * X ^ l₁)) ^ q *
        (k₀ / (S * X ^ e₂) * (L₀ * X ^ eL) * (c₀ * X ^ l₂)) =
      ((A * W * d₁) ^ q * (k₀ / S * L₀ * c₀)) * X ^ ((e₁ + l₁) * q + eL - e₂ + l₂) := by
  have h1 : A * (W * X ^ e₁) * (d₁ * X ^ l₁) = (A * W * d₁) * X ^ (e₁ + l₁) := by
    rw [Real.rpow_add hX]; ring
  have h2 : k₀ / (S * X ^ e₂) * (L₀ * X ^ eL) * (c₀ * X ^ l₂) =
      (k₀ / S * L₀ * c₀) * X ^ (eL - e₂ + l₂) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv (_ / S) (X ^ e₂), ← Real.rpow_neg hX.le,
      show k₀ / S * X ^ (-e₂) * (L₀ * X ^ eL) * (c₀ * X ^ l₂) =
        (k₀ / S * L₀ * c₀) * (X ^ eL * X ^ (-e₂) * X ^ l₂) by ring,
      ← Real.rpow_add hX, ← Real.rpow_add hX, sub_eq_add_neg]
  rw [h1, h2, Real.mul_rpow (mul_nonneg (mul_nonneg hA hW) hd₁) (Real.rpow_nonneg hX.le _),
    ← Real.rpow_mul hX.le, mul_mul_mul_comm, ← Real.rpow_add hX]; congr 2; ring

private lemma rpow_prod_rhs {C A M d e l q X : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hd : 0 ≤ d) (hX : 0 < X) :
    C * (A * (M * X ^ e) * (d * X ^ l)) ^ q = (C * (A * M * d) ^ q) * X ^ ((e + l) * q) := by
  rw [show A * (M * X ^ e) * (d * X ^ l) = (A * M * d) * X ^ (e + l) by
      rw [Real.rpow_add hX]; ring,
    Real.mul_rpow (mul_nonneg (mul_nonneg hA hM) hd) (Real.rpow_nonneg hX.le _),
    ← Real.rpow_mul hX.le]; ring

private lemma lintegral_lt_top_of_mul_rpow_lt_top {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    {I B : ℝ≥0∞} (hle : (ENNReal.ofReal A * I) ^ (1 / r) ≤ B) (hB : B < ⊤) : I < ⊤ := by
  by_contra! htop; rw [top_le_iff] at htop
  have htop' : (ENNReal.ofReal A * I) ^ (1 / r) = ⊤ := by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA).ne',
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hr)]
  exact (hle.trans_lt hB).ne htop'

private lemma lpImprovingNecessary_nu1_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r C : ℝ} (hp : 0 < p) (hr : 0 < r) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (hC : ∀ {f : HypSpace m → E}, IsRadialHyp f →
      MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ f →
      MemWeightedLpXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ f) :
    (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁ := by
  by_contra! hle
  have hsp_mk1 : 0 < sphereArea (m - k + 1) := sphereArea_pos (Nat.le_add_left 1 (m - k))
  have hsp_k : 0 < sphereArea k := sphereArea_pos hk1
  let e_m : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  let e_n : ℝ := (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1
  let L₀ : ℝ := min ((7 / 4 : ℝ) ^ (α / 2 - 1)) (8 ^ (α / 2 - 1))
  have hL₀_pos : 0 < L₀ := lt_min (by positivity) (by positivity)
  have hf_mem : MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialShell m 2 3 e₀) := by
    refine (memWeightedLpHyp_radialShell_le hp μ₁ μ₂ he₀ (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < 3) (M := max (3 ^ e_m) (8 ^ e_m) * max (2 ^ μ₂) (3 ^ μ₂))
      (by positivity) fun t ht ↦ ?_).1
    exact mul_le_mul (rpow_le_max_of_mem zero_lt_three
        (by nlinarith [ht.1]) (by nlinarith [ht.1, ht.2]))
      (rpow_le_max_of_mem zero_lt_two (by linarith [ht.1]) (by linarith [ht.2]))
      (Real.rpow_nonneg (by linarith [ht.1]) _) (by positivity)
  have hlow := le_weightedELpNormXiK_radialShell hk1 hk hr ν₁ ν₂ he₀
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
    (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (3 / 2 : ℝ) ≤ 2)
    (L₀ := fun _ ↦ L₀) measurable_const (fun _ _ ↦ hL₀_pos.le) fun s hs t ht ↦
      min_le_rpow_of_mem (a := 7 / 4) (b := 8) (by norm_num)
        (by nlinarith [hs.1, hs.2, ht.1, ht.2]) (by nlinarith [hs.1, hs.2, ht.1, ht.2])
  have hpow_lt := lintegral_lt_top_of_mul_rpow_lt_top hsp_mk1 hr hlow
    (hC (isRadialHyp_radialHypOf m _) hf_mem).1.eLpNorm_lt_top
  let a₁ : ℝ := (sphereArea k / (3 / 2 : ℝ) ^ max 0 (α - 1)) * L₀ * (3 - 2)
  have ha₁_pos : 0 < a₁ :=
    mul_pos (mul_pos (div_pos hsp_k (Real.rpow_pos_of_pos (by norm_num) _)) hL₀_pos) (by norm_num)
  let c₁ : ℝ := a₁ ^ r
  let c₂ : ℝ := min ((1 : ℝ) ^ (ν₂ + (k : ℝ))) ((3 / 2 : ℝ) ^ (ν₂ + (k : ℝ)))
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos ha₁_pos _
  have hc₂_pos : 0 < c₂ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  refine not_lintegral_Ioo_one_rpow_le (γ := e_n) (by dsimp only [e_n]; linarith)
    (mul_pos hc₁_pos hc₂_pos)
    (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_) hpow_lt)
  have hsub_nn : 0 ≤ (s ^ 2 - 1) ^ e_n := Real.rpow_nonneg (by nlinarith [hs.1]) _
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_mul (Real.rpow_nonneg
    (mul_nonneg (mul_nonneg (div_nonneg hsp_k.le
      (Real.rpow_nonneg (by linarith [hs.1]) _)) hL₀_pos.le) (by norm_num)) _))
  have hs_pow : s ^ (α - 1) ≤ (3 / 2 : ℝ) ^ max 0 (α - 1) :=
    (Real.rpow_le_rpow_of_exponent_le hs.1.le (le_max_right _ _)).trans
      (Real.rpow_le_rpow (by linarith [hs.1]) hs.2.le (le_max_left _ _))
  have hmin : c₁ ≤ ((sphereArea k / s ^ (α - 1)) * L₀ * (3 - 2)) ^ r :=
    Real.rpow_le_rpow ha₁_pos.le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
        hsp_k.le (Real.rpow_pos_of_pos (by linarith [hs.1]) _) hs_pow) hL₀_pos.le)
        (by norm_num)) hr.le
  have hsc : c₂ ≤ s ^ (ν₂ + (k : ℝ)) :=
    min_le_rpow_of_mem zero_lt_one (by linarith [hs.1]) (by linarith [hs.2])
  calc (s ^ 2 - 1) ^ e_n * (c₁ * c₂) = c₁ * ((s ^ 2 - 1) ^ e_n * c₂) := by ring
    _ ≤ ((sphereArea k / s ^ (α - 1)) * L₀ * (3 - 2)) ^ r * ((s ^ 2 - 1) ^ e_n * c₂) :=
        mul_le_mul_of_nonneg_right hmin (mul_nonneg hsub_nn hc₂_pos.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hsub_nn)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (div_nonneg hsp_k.le
          (Real.rpow_nonneg (by linarith [hs.1]) _)) hL₀_pos.le) (by norm_num)) _)

private lemma lpImprovingNecessary_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r C : ℝ} (hC_pos : 0 < C) (hp : 0 < p) (hr : 0 < r) (e₀ : E)
    (he₀ : ‖e₀‖ = 1)
    (hC : ∀ {f : HypSpace m → E}, IsRadialHyp f →
      MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ f →
      MemWeightedLpXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ f) :
    (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / r ≤ α := by
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  set e_m : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  set e_n : ℝ := (ν₁ + nR - (k : ℝ)) / 2 - 1
  set M_p : ℝ := max (2 ^ e_m) (6 ^ e_m) * max (1 ^ μ₂) (2 ^ μ₂)
  set C_p : ℝ := (sphereArea (m + 1) * M_p * 1) ^ (1 / p)
  set L_0 : ℝ := min (1 ^ (α / 2 - 1)) (6 ^ (α / 2 - 1))
  set S_0 : ℝ := (2 : ℝ) ^ max 0 (α - 1)
  set w_r : ℝ := min ((1 / 2 : ℝ) ^ e_n) (2 ^ e_n) * min (1 ^ (ν₂ + (k : ℝ))) (2 ^ (ν₂ + (k : ℝ)))
  set K_r : ℝ :=
    (sphereArea (m - k + 1) * w_r * (1 / 4)) ^ (1 / r) * (sphereArea k / S_0 * L_0 * 1)
  have hsp_mk1 := sphereArea_pos (Nat.le_add_left 1 (m - k))
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  have hMp_pos : 0 < M_p :=
    mul_pos (lt_max_of_lt_left (by positivity)) (lt_max_of_lt_left (by positivity))
  have hL0_pos : 0 < L_0 := lt_min (by positivity) (by positivity)
  have hS0_pos : 0 < S_0 := by positivity
  have hwr_pos : 0 < w_r :=
    mul_pos (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hCp_pos : 0 < C_p := Real.rpow_pos_of_pos (mul_pos (mul_pos hsp_m1 hMp_pos) one_pos) _
  have hKr_pos : 0 < K_r := mul_pos (Real.rpow_pos_of_pos (mul_pos (mul_pos hsp_mk1 hwr_pos)
    (by norm_num)) _) (mul_pos (mul_pos (div_pos hsp_k hS0_pos) hL0_pos) one_pos)
  have hfor : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4),
      K_r * δ ^ (α / 2 + (ν₁ + nR - (k : ℝ)) / (2 * r)) ≤
        (C * C_p) * δ ^ ((μ₁ + nR) / (2 * p)) := fun δ hδ ↦ by
    have hbd := radialShell_const_test_ineq hk1 hk hC_pos hp hr e₀ he₀ @hC
      (a := 1 + δ) (b := 1 + 2 * δ) (s₁ := 1 + δ / 4) (s₂ := 1 + δ / 2)
      (M_p := M_p * δ ^ e_m) (S_hi := S_0) (L₀ := L_0 * δ ^ (α / 2 - 1)) (W_lo := w_r * δ ^ e_n)
      (by linarith [hδ.1]) (by linarith [hδ.1]) (by linarith [hδ.1]) (by linarith [hδ.1])
      (by linarith [hδ.1]) (mul_nonneg hMp_pos.le (Real.rpow_nonneg hδ.1.le _)) hS0_pos
      (mul_nonneg hL0_pos.le (Real.rpow_nonneg hδ.1.le _))
      (mul_nonneg hwr_pos.le (Real.rpow_nonneg hδ.1.le _))
      (fun t ht ↦ by
        have h1 := rpow_le_max_rpow_mul (a := 2) (b := 6) (x := t ^ 2 - 1) (y := δ) zero_lt_two
          hδ.1 (by nlinarith [ht.1, hδ.1]) (by nlinarith [ht.1, ht.2, hδ.1, hδ.2]) (s := e_m)
        have h2 := rpow_le_max_of_mem (a := 1) (b := 2) (x := t) (s := μ₂) zero_lt_one
          (by linarith [ht.1, hδ.1]) (by linarith [ht.2, hδ.2])
        exact (mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith [ht.1, hδ.1]) _)
          (mul_nonneg (le_max_of_le_left (Real.rpow_nonneg zero_le_two _))
            (Real.rpow_nonneg hδ.1.le _))).trans_eq (by dsimp only [M_p]; ring))
      (fun s hs ↦ (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.1, hδ.1])
        (le_max_right _ _)).trans (Real.rpow_le_rpow (by linarith [hs.1, hδ.1])
          (by linarith [hs.2, hδ.2]) (le_max_left _ _)))
      (fun s hs t ht ↦ min_rpow_mul_le (a := 1) (b := 6) (x := t ^ 2 - s ^ 2) (y := δ) zero_lt_one
        hδ.1 (s := α / 2 - 1) (by nlinarith [hs.1, hs.2, ht.1, hδ.1, hδ.2])
        (by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ.1, hδ.2]))
      (fun s hs ↦ by
        have h1 := min_rpow_mul_le (a := 1 / 2) (b := 2) (x := s ^ 2 - 1) (y := δ)
          (by norm_num) hδ.1 (by nlinarith [hs.1, hδ.1]) (by nlinarith [hs.1, hs.2, hδ.1, hδ.2])
          (s := e_n)
        have h2 := min_le_rpow_of_mem (a := 1) (b := 2) (x := s) (s := ν₂ + (k : ℝ)) zero_lt_one
          (by linarith [hs.1, hδ.1]) (by linarith [hs.2, hδ.2])
        exact (mul_le_mul h1 h2 (le_min (by positivity) (by positivity))
          (Real.rpow_nonneg (by nlinarith [hs.1, hδ.1]) _)).trans_eq' (by dsimp only [w_r]; ring))
    rw [show 1 + 2 * δ - (1 + δ) = 1 * δ ^ (1 : ℝ) by rw [Real.rpow_one]; ring,
      show 1 + δ / 2 - (1 + δ / 4) = (1 / 4 : ℝ) * δ ^ (1 : ℝ) by rw [Real.rpow_one]; ring,
      (show S_0 = S_0 * δ ^ (0 : ℝ) by rw [Real.rpow_zero, mul_one])] at hbd
    rw [rpow_prod_lhs hsp_mk1.le hwr_pos.le (by norm_num) hδ.1,
      rpow_prod_rhs hsp_m1.le hMp_pos.le zero_le_one hδ.1] at hbd
    convert hbd using 3
    · dsimp only [e_n]; field_simp [hr.ne']; ring
    · dsimp only [e_m, nR]; push_cast; field_simp [hp.ne']; ring
  have hexp := exponent_le_of_forall_Ioo_small hKr_pos (mul_pos hC_pos hCp_pos) hfor
  have hmul2 := mul_le_mul_of_nonneg_left hexp zero_le_two
  rw [show 2 * ((μ₁ + nR) / (2 * p)) = (μ₁ + nR) / p by ring,
    show 2 * (α / 2 + (ν₁ + nR - (k : ℝ)) / (2 * r)) = α + (ν₁ + nR - (k : ℝ)) / r by ring]
    at hmul2
  linarith

private lemma lpImprovingNecessary_large {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r C : ℝ} (hC_pos : 0 < C) (hp : 0 < p) (hr : 0 < r) (e₀ : E)
    (he₀ : ‖e₀‖ = 1)
    (hC : ∀ {f : HypSpace m → E}, IsRadialHyp f →
      MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ f →
      MemWeightedLpXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ f) :
    (ν₁ + ν₂ + ((m + 1 : ℕ) : ℝ) - 1) / r ≤ (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p := by
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  set e_m : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  set e_n : ℝ := (ν₁ + nR - (k : ℝ)) / 2 - 1
  set M_p : ℝ := max (3 ^ e_m) (9 ^ e_m) * max (2 ^ μ₂) (3 ^ μ₂)
  set C_p : ℝ := (sphereArea (m + 1) * M_p * 1) ^ (1 / p)
  set S_0 : ℝ := max (1 ^ (α - 1)) ((3 / 2 : ℝ) ^ (α - 1))
  set L_0 : ℝ := min ((7 / 4 : ℝ) ^ (α / 2 - 1)) (9 ^ (α / 2 - 1))
  set w_r : ℝ := min ((1 / 2 : ℝ) ^ e_n) ((9 / 4 : ℝ) ^ e_n) *
    min (1 ^ (ν₂ + (k : ℝ))) ((3 / 2 : ℝ) ^ (ν₂ + (k : ℝ)))
  set K_r : ℝ :=
    (sphereArea (m - k + 1) * w_r * (1 / 2)) ^ (1 / r) * (sphereArea k / S_0 * L_0 * 1)
  have hsp_mk1 := sphereArea_pos (Nat.le_add_left 1 (m - k))
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  have hMp_pos : 0 < M_p :=
    mul_pos (lt_max_of_lt_left (by positivity)) (lt_max_of_lt_left (by positivity))
  have hS0_pos : 0 < S_0 := lt_max_of_lt_left (by positivity)
  have hL0_pos : 0 < L_0 := lt_min (by positivity) (by positivity)
  have hwr_pos : 0 < w_r :=
    mul_pos (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hCp_pos : 0 < C_p := Real.rpow_pos_of_pos (mul_pos (mul_pos hsp_m1 hMp_pos) one_pos) _
  have hKr_pos : 0 < K_r := mul_pos (Real.rpow_pos_of_pos (mul_pos (mul_pos hsp_mk1 hwr_pos)
    (by norm_num)) _) (mul_pos (mul_pos (div_pos hsp_k hS0_pos) hL0_pos) one_pos)
  have hfor : ∀ R : ℝ, 4 ≤ R →
      K_r * R ^ ((ν₁ + ν₂ + nR - 1) / r) ≤ (C * C_p) * R ^ ((μ₁ + μ₂ + nR - 1) / p) :=
    fun R hR ↦ by
    have hR0 : 0 < R := by linarith
    have hbd := radialShell_const_test_ineq hk1 hk hC_pos hp hr e₀ he₀ @hC
      (a := 2 * R) (b := 3 * R) (s₁ := R) (s₂ := 3 * R / 2)
      (M_p := M_p * R ^ (2 * e_m + μ₂)) (S_hi := S_0 * R ^ (α - 1))
      (L₀ := L_0 * R ^ (α - 2)) (W_lo := w_r * R ^ (2 * e_n + ν₂ + (k : ℝ)))
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (mul_nonneg hMp_pos.le (Real.rpow_nonneg hR0.le _))
      (mul_pos hS0_pos (Real.rpow_pos_of_pos hR0 _))
      (mul_nonneg hL0_pos.le (Real.rpow_nonneg hR0.le _))
      (mul_nonneg hwr_pos.le (Real.rpow_nonneg hR0.le _))
      (fun t ht ↦ by
        have h1 := rpow_le_max_rpow_mul (a := 3) (b := 9) (x := t ^ 2 - 1) (y := R ^ 2)
          zero_lt_three (sq_pos_of_pos hR0) (by nlinarith [ht.1, hR])
          (by nlinarith [ht.1, ht.2, hR]) (s := e_m)
        have h2 := rpow_le_max_rpow_mul (a := 2) (b := 3) (x := t) (y := R) zero_lt_two hR0
          (by linarith [ht.1]) (by linarith [ht.2]) (s := μ₂)
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le,
          show ((2 : ℕ) : ℝ) * e_m = 2 * e_m by norm_num] at h1
        exact (mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith [ht.1]) _)
          (mul_nonneg (le_max_of_le_left (Real.rpow_nonneg zero_le_three _))
            (Real.rpow_nonneg hR0.le _))).trans_eq
          (by rw [mul_mul_mul_comm, ← Real.rpow_add hR0]))
      (fun s hs ↦ rpow_le_max_rpow_mul (a := 1) (b := 3 / 2) (x := s) (y := R) zero_lt_one hR0
        (by linarith [hs.1]) (by linarith [hs.2]))
      (fun s hs t ht ↦ by
        have h1 := min_rpow_mul_le (a := 7 / 4) (b := 9) (x := t ^ 2 - s ^ 2) (y := R ^ 2)
          (by norm_num) (sq_pos_of_pos hR0) (by nlinarith [hs.1, hs.2, ht.1, ht.2])
          (by nlinarith [hs.1, hs.2, ht.1, ht.2]) (s := α / 2 - 1)
        rwa [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le,
          show ((2 : ℕ) : ℝ) * (α / 2 - 1) = α - 2 by norm_num; ring] at h1)
      (fun s hs ↦ by
        have h1 := min_rpow_mul_le (a := 1 / 2) (b := 9 / 4) (x := s ^ 2 - 1) (y := R ^ 2)
          (by norm_num) (sq_pos_of_pos hR0) (by nlinarith [hs.1, hR])
          (by nlinarith [hs.1, hs.2, hR]) (s := e_n)
        have h2 := min_rpow_mul_le (a := 1) (b := 3 / 2) (x := s) (y := R) zero_lt_one hR0
          (by linarith [hs.1]) (by linarith [hs.2]) (s := ν₂ + (k : ℝ))
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le,
          show ((2 : ℕ) : ℝ) * e_n = 2 * e_n by norm_num] at h1
        exact (mul_le_mul h1 h2 (mul_nonneg (le_min (by positivity) (by positivity))
            (Real.rpow_nonneg hR0.le _))
          (Real.rpow_nonneg (by nlinarith [hs.1, hR]) _)).trans_eq'
          (by rw [mul_mul_mul_comm, ← Real.rpow_add hR0, add_assoc]))
    rw [show 3 * R - 2 * R = 1 * R ^ (1 : ℝ) by rw [Real.rpow_one]; ring,
      show 3 * R / 2 - R = (1 / 2 : ℝ) * R ^ (1 : ℝ) by rw [Real.rpow_one]; ring] at hbd
    rw [rpow_prod_lhs hsp_mk1.le hwr_pos.le (by norm_num) hR0,
      rpow_prod_rhs hsp_m1.le hMp_pos.le zero_le_one hR0] at hbd
    convert hbd using 3
    · dsimp only [e_n]; field_simp [hr.ne']; ring
    · dsimp only [e_m, nR]; push_cast; field_simp [hp.ne']; ring
  exact exponent_le_of_forall_Ici_large hKr_pos (mul_pos hC_pos hCp_pos) hfor

private lemma lpImprovingNecessary_strict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r C : ℝ} (hC_pos : 0 < C) (hp : 0 < p) (hr : 0 < r)
    (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    (hlarge : (ν₁ + ν₂ + ((m + 1 : ℕ) : ℝ) - 1) / r ≤
      (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p)
    (hν_le : ν₁ + ν₂ ≤ r * (α - 1) - (m : ℝ)) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (hC : ∀ {f : HypSpace m → E}, IsRadialHyp f →
      MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ f →
      MemWeightedLpXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ f) :
    (ν₁ + ν₂ + ((m + 1 : ℕ) : ℝ) - 1) / r < (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p := by
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  rcases lt_or_eq_of_le hν_le with hlt | heq
  · have h1 : (ν₁ + ν₂ + nR - 1) / r < α - 1 := by
      rw [div_lt_iff₀ hr]; nlinarith [show nR - 1 = (m : ℝ) by dsimp [nR]; push_cast; ring]
    exact h1.trans ((lt_div_iff₀ hp).mpr (by linarith))
  · by_contra! hge_op
    have h_eq : (ν₁ + ν₂ + nR - 1) / r = (μ₁ + μ₂ + nR - 1) / p := le_antisymm hlarge hge_op
    have h_op : (μ₁ + μ₂ + nR - 1) / p = α - 1 := by
      rw [← h_eq, heq]; dsimp [nR]; push_cast; field_simp [hr.ne']; ring
    set e_m : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
    set e_n : ℝ := (ν₁ + nR - (k : ℝ)) / 2 - 1
    set M_p : ℝ := max (3 ^ e_m) (9 ^ e_m) * max (2 ^ μ₂) (3 ^ μ₂)
    set C_p : ℝ := (sphereArea (m + 1) * M_p * 1) ^ (1 / p)
    set c_r : ℝ := sphereArea k * min (3 ^ (α / 2 - 1)) (9 ^ (α / 2 - 1))
    set w_r : ℝ := min ((3 / 4 : ℝ) ^ e_n) (1 ^ e_n)
    set K_r : ℝ := (sphereArea (m - k + 1) * w_r) ^ (1 / r) * c_r
    have hsp_mk1 := sphereArea_pos (Nat.le_add_left 1 (m - k))
    have hsp_k := sphereArea_pos hk1
    have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
    have hMp_pos : 0 < M_p :=
      mul_pos (lt_max_of_lt_left (by positivity)) (lt_max_of_lt_left (by positivity))
    have hCp_pos : 0 < C_p := Real.rpow_pos_of_pos (mul_pos (mul_pos hsp_m1 hMp_pos) one_pos) _
    have hcr_pos : 0 < c_r := mul_pos hsp_k (lt_min (by positivity) (by positivity))
    have hwr_pos : 0 < w_r := lt_min (by positivity) (by positivity)
    have hK_pos : 0 < K_r := mul_pos (Real.rpow_pos_of_pos (mul_pos hsp_mk1 hwr_pos) _) hcr_pos
    set R : ℝ := 4 * Real.exp (((C * C_p + 1) / K_r) ^ r)
    have hR4_lt : 4 < R := by
      have : 1 < Real.exp (((C * C_p + 1) / K_r) ^ r) := Real.one_lt_exp_iff.mpr
        (Real.rpow_pos_of_pos (div_pos (add_pos (mul_pos hC_pos hCp_pos) one_pos) hK_pos) _)
      linarith
    have hR0 : 0 < R := by linarith
    obtain ⟨hf_mem, hf_norm⟩ := memWeightedLpHyp_radialShell_le hp μ₁ μ₂ he₀
      (by linarith : 1 < 2 * R) (by linarith : 2 * R < 3 * R)
      (M := M_p * R ^ (2 * e_m + μ₂)) (mul_nonneg hMp_pos.le (Real.rpow_nonneg hR0.le _))
      fun t ht ↦ by
        have h1 := rpow_le_max_rpow_mul (a := 3) (b := 9) (x := t ^ 2 - 1) (y := R ^ 2)
          zero_lt_three (sq_pos_of_pos hR0) (by nlinarith [ht.1, hR4_lt])
          (by nlinarith [ht.1, ht.2, hR4_lt]) (s := e_m)
        have h2 := rpow_le_max_rpow_mul (a := 2) (b := 3) (x := t) (y := R) zero_lt_two hR0
          (by linarith [ht.1]) (by linarith [ht.2]) (s := μ₂)
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le,
          show ((2 : ℕ) : ℝ) * e_m = 2 * e_m by norm_num] at h1
        exact (mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith [ht.1]) _)
          (mul_nonneg (le_max_of_le_left (Real.rpow_nonneg zero_le_three _))
            (Real.rpow_nonneg hR0.le _))).trans_eq
          (by rw [mul_mul_mul_comm, ← Real.rpow_add hR0])
    have hlow := le_weightedELpNormXiK_radialShell hk1 hk hr ν₁ ν₂ he₀
      (by linarith : 1 < 2 * R) (by linarith : 2 * R < 3 * R)
      (by norm_num : (1 : ℝ) ≤ 4) (by linarith : R ≤ 2 * R)
      (L₀ := fun _ ↦ min (3 ^ (α / 2 - 1)) (9 ^ (α / 2 - 1)) * R ^ (α - 2))
      measurable_const (fun _ _ ↦ mul_nonneg (le_min (by positivity) (by positivity))
        (Real.rpow_nonneg hR0.le _)) fun s hs t ht ↦ by
        have h1 := min_rpow_mul_le (a := 3) (b := 9) (x := t ^ 2 - s ^ 2) (y := R ^ 2)
          zero_lt_three (sq_pos_of_pos hR0) (by nlinarith [hs.1, hs.2, ht.1, ht.2])
          (by nlinarith [hs.1, hs.2, ht.1, ht.2]) (s := α / 2 - 1)
        rwa [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le,
          show ((2 : ℕ) : ℝ) * (α / 2 - 1) = α - 2 by norm_num; ring] at h1
    have hexp_n : r * (-(α - 1)) + (2 * e_n + ν₂ + (k : ℝ)) = -1 := by
      dsimp only [e_n, nR]; push_cast; linarith
    have hlow' : ENNReal.ofReal (K_r * R ^ (α - 1) * Real.log (R / 4) ^ (1 / r)) ≤
        weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂
          (weightedKPlaneTransform hk1 α (radialShell m (2 * R) (3 * R) e₀)) := by
      refine le_trans ?_ hlow
      have hlog_nn : 0 ≤ Real.log (R / 4) := Real.log_nonneg (by linarith)
      have hlhs_eq : K_r * R ^ (α - 1) * Real.log (R / 4) ^ (1 / r) =
          (sphereArea (m - k + 1) *
            ((c_r ^ r * R ^ (r * (α - 1)) * w_r) * Real.log (R / 4))) ^ (1 / r) := by
        have hcr_r : (c_r ^ r) ^ (1 / r) = c_r := by
          rw [← Real.rpow_mul hcr_pos.le, mul_one_div_cancel hr.ne', Real.rpow_one]
        have hRr_r : (R ^ (r * (α - 1))) ^ (1 / r) = R ^ (α - 1) := by
          rw [← Real.rpow_mul hR0.le, (show r * (α - 1) * (1 / r) = α - 1 by field_simp [hr.ne'])]
        rw [show sphereArea (m - k + 1) * (c_r ^ r * R ^ (r * (α - 1)) * w_r *
              Real.log (R / 4)) = ((sphereArea (m - k + 1) * w_r) * c_r ^ r * R ^ (r * (α - 1))) *
              Real.log (R / 4) by ring,
          Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg hsp_mk1.le hwr_pos.le)
            (Real.rpow_nonneg hcr_pos.le _)) (Real.rpow_nonneg hR0.le _)) hlog_nn,
          Real.mul_rpow (mul_nonneg (mul_nonneg hsp_mk1.le hwr_pos.le)
            (Real.rpow_nonneg hcr_pos.le _)) (Real.rpow_nonneg hR0.le _),
          Real.mul_rpow (mul_nonneg hsp_mk1.le hwr_pos.le) (Real.rpow_nonneg hcr_pos.le _),
          hcr_r, hRr_r]
      have hprod_nn : 0 ≤ c_r ^ r * R ^ (r * (α - 1)) * w_r := mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hcr_pos.le _) (Real.rpow_nonneg hR0.le _)) hwr_pos.le
      rw [hlhs_eq, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hsp_mk1.le
        (mul_nonneg hprod_nn hlog_nn)) (by positivity), ENNReal.ofReal_mul hsp_mk1.le]
      refine ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left ?_ bot_le) (by positivity)
      have hmul_le := mul_le_mul_of_nonneg_left
        (lintegral_Ioo_inv_ge_log (by norm_num : (0 : ℝ) < 4) hR4_lt.le)
        (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (c_r ^ r * R ^ (r * (α - 1)) * w_r))
      rw [← ENNReal.ofReal_mul hprod_nn,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmul_le
      refine hmul_le.trans (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_)
      have hs_pos : 0 < s := by linarith [hs.1]
      have hL_nn : 0 ≤ (sphereArea k / s ^ (α - 1)) *
          (min (3 ^ (α / 2 - 1)) (9 ^ (α / 2 - 1)) * R ^ (α - 2)) * (3 * R - 2 * R) :=
        mul_nonneg (mul_nonneg (div_nonneg hsp_k.le (Real.rpow_nonneg hs_pos.le _))
          (mul_nonneg (le_min (by positivity) (by positivity)) (Real.rpow_nonneg hR0.le _)))
          (by linarith)
      rw [← ENNReal.ofReal_mul hprod_nn, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL_nn _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc_eq : c_r * R ^ (α - 1) * s ^ (-(α - 1)) = (sphereArea k / s ^ (α - 1)) *
          (min (3 ^ (α / 2 - 1)) (9 ^ (α / 2 - 1)) * R ^ (α - 2)) * (3 * R - 2 * R) := by
        rw [show 3 * R - 2 * R = R by ring, Real.rpow_neg hs_pos.le, div_eq_mul_inv,
          show c_r * R ^ (α - 1) * (s ^ (α - 1))⁻¹ = sphereArea k * (s ^ (α - 1))⁻¹ *
              (min (3 ^ (α / 2 - 1)) (9 ^ (α / 2 - 1)) * (R ^ (α - 2) * R)) by
            dsimp only [c_r]; rw [← Real.rpow_add_one hR0.ne']; ring_nf]; ring
      have hw1' := min_rpow_mul_le (a := 3 / 4) (b := 1) (x := s ^ 2 - 1) (y := s ^ 2)
        (by norm_num) (sq_pos_of_pos hs_pos) (by nlinarith [hs.1]) (by nlinarith [hs.1]) (s := e_n)
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
        show ((2 : ℕ) : ℝ) * e_n = 2 * e_n by norm_num, Real.rpow_natCast] at hw1'
      have hs_pow_eq : s ^ (-(α - 1) * r) * s ^ (2 * e_n) * s ^ (ν₂ + (k : ℝ)) = s⁻¹ := by
        rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos,
          show (-(α - 1) * r + 2 * e_n + (ν₂ + (k : ℝ))) =
            r * -(α - 1) + (2 * e_n + ν₂ + (k : ℝ)) by ring, hexp_n, Real.rpow_neg_one]
      have hstep : (c_r ^ r * R ^ (r * (α - 1)) * w_r) * s⁻¹ = (c_r * R ^ (α - 1) *
          s ^ (-(α - 1))) ^ r * (w_r * s ^ (2 * e_n)) * s ^ (ν₂ + (k : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs_pos.le _),
          Real.mul_rpow hcr_pos.le (Real.rpow_nonneg hR0.le _), ← Real.rpow_mul hR0.le,
          ← Real.rpow_mul hs_pos.le, ← hs_pow_eq, mul_comm (α - 1) r]; ring
      rw [hstep, hc_eq]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw1' (Real.rpow_nonneg hL_nn r))
        (Real.rpow_nonneg hs_pos.le (ν₂ + (k : ℝ)))).trans_eq (mul_assoc _ _ _)
    have hexp_m : (2 * e_m + μ₂ + 1) * (1 / p) = α - 1 := by
      dsimp only [e_m, nR] at h_op ⊢; push_cast at h_op ⊢; field_simp [hp.ne'] at h_op ⊢; linarith
    have hf_norm' : weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂
        (radialShell m (2 * R) (3 * R) e₀) ≤ ENNReal.ofReal (C_p * R ^ (α - 1)) := by
      refine hf_norm.trans_eq ?_; congr 1
      have hrhs := rpow_prod_rhs (C := 1) hsp_m1.le hMp_pos.le zero_le_one hR0
        (A := sphereArea (m + 1)) (M := M_p) (e := 2 * e_m + μ₂) (d := 1) (l := 1) (q := 1 / p)
      rw [Real.rpow_one, show (1 : ℝ) * R = 3 * R - 2 * R by ring, one_mul, one_mul, hexp_m]
        at hrhs
      exact hrhs
    have htot := hlow'.trans ((hC (isRadialHyp_radialHypOf m _) hf_mem).2.trans
      (mul_le_mul_of_nonneg_left hf_norm' bot_le))
    rw [← ENNReal.ofReal_mul hC_pos.le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le
      (mul_nonneg hCp_pos.le (Real.rpow_nonneg hR0.le _)))] at htot
    have hlog_eq : Real.log (R / 4) ^ (1 / r) = (C * C_p + 1) / K_r := by
      dsimp only [R]
      rw [mul_div_cancel_left₀ _ (by norm_num), Real.log_exp,
        ← Real.rpow_mul (div_pos (add_pos (mul_pos hC_pos hCp_pos) one_pos) hK_pos).le,
        mul_one_div_cancel hr.ne', Real.rpow_one]
    have hdiv := div_le_div_of_nonneg_right htot (Real.rpow_pos_of_pos hR0 (α - 1)).le
    rw [mul_right_comm K_r, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hR0 _).ne',
      ← mul_assoc C, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hR0 _).ne', hlog_eq,
      mul_div_cancel₀ _ hK_pos.ne'] at hdiv
    linarith

/-- Necessary exponent conditions for radial `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))`
boundedness of `R_α`. -/
theorem lpImprovingNecessary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p r : ℝ}
    (hp1 : 1 ≤ p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) (hpr : p ≤ r)
    (hbd : RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r) :
    RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r := by
  obtain ⟨C, hC_pos, hC⟩ := hbd; obtain ⟨e, he_ne⟩ := exists_ne (0 : E)
  let e₀ : E := ‖e‖⁻¹ • e
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he_ne)]
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1; have hr_pos : 0 < r := hp_pos.trans_le hpr
  have hν₁ := lpImprovingNecessary_nu1_gt hk1 hk hp_pos hr_pos e₀ he₀ @hC
  have hsmall := lpImprovingNecessary_small hk1 hk hC_pos hp_pos hr_pos e₀ he₀ @hC
  have hlarge := lpImprovingNecessary_large hk1 hk hC_pos hp_pos hr_pos e₀ he₀ @hC
  have h1 : (ν₁ + ν₂ + ((m + 1 : ℕ) : ℝ) - 1) / r =
      (ν₂ + (k : ℝ) - 1) / r + (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / r := by ring
  have h2 : (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p =
      (μ₁ + ((m + 1 : ℕ) : ℝ)) / p + (μ₂ - 1) / p := by ring
  refine ⟨hν₁, by linarith, fun hν_le ↦ ?_, hsmall⟩
  linarith [lpImprovingNecessary_strict hk1 hk hC_pos hp_pos hr_pos hp_lt hlarge hν_le e₀ he₀ @hC]

/-- The condition `1 / p - 1 / r ≤ α / 2` is necessary for radial
`L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness for all `0 < p`, `0 < r`. -/
theorem one_div_p_sub_one_div_r_le_of_radialLpImprovingBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ p r : ℝ}
    (hp : 0 < p) (hr : 0 < r)
    (hbd : RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p r) :
    1 / p - 1 / r ≤ α / 2 := by
  obtain ⟨C, hC_pos, hC⟩ := hbd; obtain ⟨e, he_ne⟩ := exists_ne (0 : E)
  let e₀ : E := ‖e‖⁻¹ • e
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he_ne)]
  set e_m : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  set e_n : ℝ := (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1
  set M_p : ℝ := max (3 ^ e_m) (6 ^ e_m) * max (2 ^ μ₂) (3 ^ μ₂)
  set C_p : ℝ := (sphereArea (m + 1) * M_p * 1) ^ (1 / p)
  set S_0 : ℝ := (2 : ℝ) ^ max 0 (α - 1)
  set L_0 : ℝ := min (3 ^ (α / 2 - 1)) (15 ^ (α / 2 - 1))
  set w_r : ℝ := min ((5 / 4 : ℝ) ^ e_n) (3 ^ e_n) *
    min ((3 / 2 : ℝ) ^ (ν₂ + (k : ℝ))) (2 ^ (ν₂ + (k : ℝ)))
  set K_r : ℝ := (sphereArea (m - k + 1) * w_r * 1) ^ (1 / r) * (sphereArea k / S_0 * L_0 * 1)
  have hsp_mk1 := sphereArea_pos (Nat.le_add_left 1 (m - k))
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  have hMp_pos : 0 < M_p :=
    mul_pos (lt_max_of_lt_left (by positivity)) (lt_max_of_lt_left (by positivity))
  have hS0_pos : 0 < S_0 := by positivity
  have hL0_pos : 0 < L_0 := lt_min (by positivity) (by positivity)
  have hwr_pos : 0 < w_r :=
    mul_pos (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hCp_pos : 0 < C_p := Real.rpow_pos_of_pos (mul_pos (mul_pos hsp_m1 hMp_pos) one_pos) _
  have hKr_pos : 0 < K_r := mul_pos (Real.rpow_pos_of_pos (mul_pos (mul_pos hsp_mk1 hwr_pos)
    one_pos) _) (mul_pos (mul_pos (div_pos hsp_k hS0_pos) hL0_pos) one_pos)
  have hfor : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4),
      K_r * δ ^ (α / 2 + 1 / r) ≤ (C * C_p) * δ ^ (1 / p) := fun δ hδ ↦ by
    have hbd := radialShell_const_test_ineq hk1 hk hC_pos hp hr e₀ he₀ @hC
      (a := 2) (b := 2 + δ) (s₁ := 2 - 2 * δ) (s₂ := 2 - δ)
      (M_p := M_p * δ ^ (0 : ℝ)) (S_hi := S_0 * δ ^ (0 : ℝ)) (L₀ := L_0 * δ ^ (α / 2 - 1))
      (W_lo := w_r * δ ^ (0 : ℝ)) (by norm_num) (by linarith [hδ.1]) (by linarith [hδ.2])
      (by linarith [hδ.1]) (by linarith [hδ.1]) (by rw [Real.rpow_zero, mul_one]; exact hMp_pos.le)
      (by rw [Real.rpow_zero, mul_one]; exact hS0_pos)
      (mul_nonneg hL0_pos.le (Real.rpow_nonneg hδ.1.le _))
      (by rw [Real.rpow_zero, mul_one]; exact hwr_pos.le)
      (fun t ht ↦ by
        rw [Real.rpow_zero, mul_one]
        exact mul_le_mul (rpow_le_max_of_mem (a := 3) (b := 6) zero_lt_three
            (by nlinarith [ht.1]) (by nlinarith [ht.1, ht.2, hδ.1, hδ.2]))
          (rpow_le_max_of_mem (a := 2) (b := 3) zero_lt_two (by linarith [ht.1])
            (by linarith [ht.2, hδ.2])) (Real.rpow_nonneg (by linarith [ht.1]) _) (by positivity))
      (fun s hs ↦ by
        rw [Real.rpow_zero, mul_one]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.1, hδ.2])
          (le_max_right _ _)).trans (Real.rpow_le_rpow (by linarith [hs.1, hδ.2])
            (by linarith [hs.2, hδ.1]) (le_max_left _ _)))
      (fun s hs t ht ↦ min_rpow_mul_le (a := 3) (b := 15) zero_lt_three hδ.1 (s := α / 2 - 1)
        (by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ.1, hδ.2])
        (by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ.1, hδ.2]))
      (fun s hs ↦ by
        rw [Real.rpow_zero, mul_one]
        exact mul_le_mul (min_le_rpow_of_mem (a := 5 / 4) (b := 3) (by norm_num)
            (by nlinarith [hs.1, hδ.2]) (by nlinarith [hs.1, hs.2, hδ.1, hδ.2]))
          (min_le_rpow_of_mem (a := 3 / 2) (b := 2) (by norm_num) (by linarith [hs.1, hδ.2])
            (by linarith [hs.2, hδ.1])) (le_min (by positivity) (by positivity))
          (Real.rpow_nonneg (by nlinarith [hs.1, hδ.2]) _))
    rw [show 2 + δ - 2 = 1 * δ ^ (1 : ℝ) by rw [Real.rpow_one]; ring,
      show 2 - δ - (2 - 2 * δ) = 1 * δ ^ (1 : ℝ) by rw [Real.rpow_one]; ring,
      rpow_prod_lhs hsp_mk1.le hwr_pos.le zero_le_one hδ.1,
      rpow_prod_rhs hsp_m1.le hMp_pos.le zero_le_one hδ.1] at hbd
    convert hbd using 3 <;> ring
  linarith [exponent_le_of_forall_Ioo_small hKr_pos (mul_pos hC_pos hCp_pos) hfor]

/-- Unconditional `L^1` critical failure: whenever `α < 2` and `1 - 1 / r = α / 2`, radial
`L^1_{μ₁, μ₂}(ℍ^{m+1}) → L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness fails for every choice of weights
`μ₁, μ₂, ν₁, ν₂`. -/
theorem not_radialLpImprovingBound_of_L1_critical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ r : ℝ}
    (hα2 : α < 2) (hcrit : 1 - 1 / r = α / 2) :
    ¬ RadialLpImprovingBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ 1 r := by
  intro ⟨C, hC_pos, hC⟩; obtain ⟨e, he_ne⟩ := exists_ne (0 : E)
  let e₀ : E := ‖e‖⁻¹ • e
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he_ne)]
  have hsp_mk1 := sphereArea_pos (Nat.le_add_left 1 (m - k))
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  have hr_pos : 0 < r := one_div_pos.mp (by linarith)
  have hexp_crit : (α / 2 - 1) * r = -1 := by
    rw [show α / 2 - 1 = -(1 / r) by linarith]; field_simp [hr_pos.ne']
  set e_m : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  set e_n : ℝ := (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1
  set M_1 : ℝ := max (3 ^ e_m) (6 ^ e_m) * max (2 ^ μ₂) (3 ^ μ₂)
  set C_1 : ℝ := sphereArea (m + 1) * M_1
  set c_r : ℝ := (sphereArea k / 2 ^ max 0 (α - 1)) * 5 ^ (α / 2 - 1)
  set w_r : ℝ :=
    min ((5 / 4 : ℝ) ^ e_n) (3 ^ e_n) * min ((3 / 2 : ℝ) ^ (ν₂ + (k : ℝ))) (2 ^ (ν₂ + (k : ℝ)))
  set K_r : ℝ := (sphereArea (m - k + 1) * (c_r ^ r * w_r)) ^ (1 / r)
  have hM1_pos : 0 < M_1 := mul_pos (lt_max_of_lt_left (by positivity))
    (lt_max_of_lt_left (by positivity))
  have hC1_pos : 0 < C_1 := mul_pos hsp_m1 hM1_pos
  have hc_r_pos : 0 < c_r := mul_pos (div_pos hsp_k (by positivity)) (by positivity)
  have hwr_pos : 0 < w_r := mul_pos (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hK_pos : 0 < K_r := Real.rpow_pos_of_pos
    (mul_pos hsp_mk1 (mul_pos (Real.rpow_pos_of_pos hc_r_pos _) hwr_pos)) _
  set M_log : ℝ := ((C * C_1 + 1) / K_r) ^ r
  have hM_log_pos : 0 < M_log :=
    Real.rpow_pos_of_pos (div_pos (add_pos (mul_pos hC_pos hC1_pos) one_pos) hK_pos) _
  set T : ℝ := max 4 (Real.exp M_log); have hT4 : 4 ≤ T := le_max_left _ _
  set δ : ℝ := (1 / 2) / (T - 1); have hδ0 : 0 < δ := div_pos (by norm_num) (by linarith)
  have hδ_lt : δ < 1 / 4 := by rw [div_lt_iff₀ (by linarith : 0 < T - 1)]; linarith
  obtain ⟨hf_mem, hf_norm⟩ := memWeightedLpHyp_radialShell_le one_pos μ₁ μ₂ he₀
    (by norm_num : (1 : ℝ) < 2) (by linarith : 2 < 2 + δ) (M := M_1) hM1_pos.le fun t ht ↦
      mul_le_mul (rpow_le_max_of_mem (a := 3) (b := 6) zero_lt_three (by nlinarith [ht.1])
          (by nlinarith [ht.1, ht.2, hδ0, hδ_lt]))
        (rpow_le_max_of_mem (a := 2) (b := 3) zero_lt_two (by linarith [ht.1])
          (by linarith [ht.2, hδ_lt])) (Real.rpow_nonneg (by linarith [ht.1]) _) (by positivity)
  have hlow := le_weightedELpNormXiK_radialShell hk1 hk hr_pos ν₁ ν₂ he₀
    (by norm_num : (1 : ℝ) < 2) (by linarith : 2 < 2 + δ)
    (by norm_num : (1 : ℝ) ≤ 3 / 2) (le_refl (2 : ℝ))
    (L₀ := fun s : ℝ ↦ 5 ^ (α / 2 - 1) * (2 + δ - s) ^ (α / 2 - 1))
    (measurable_const.mul ((measurable_const.sub measurable_id).pow_const _))
    (fun s hs ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hs.2]) _))
    fun s hs t ht ↦ (Real.rpow_le_rpow_of_nonpos (by nlinarith [hs.1, hs.2, ht.1])
        (by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ_lt] : t ^ 2 - s ^ 2 ≤ 5 * (2 + δ - s))
        (by linarith : α / 2 - 1 ≤ 0)).trans_eq'
      (by rw [Real.mul_rpow (by norm_num) (by linarith [hs.2])])
  have hlow' : ENNReal.ofReal (K_r * δ * Real.log ((1 / 2 + δ) / δ) ^ (1 / r)) ≤
      weightedELpNormXiK m k hk (ENNReal.ofReal r) ν₁ ν₂
        (weightedKPlaneTransform hk1 α (radialShell m 2 (2 + δ) e₀)) := by
    refine le_trans ?_ hlow
    have hlog_nn : 0 ≤ Real.log ((1 / 2 + δ) / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    have hprod_nn : 0 ≤ c_r ^ r * w_r * δ ^ r := mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hc_r_pos.le _) hwr_pos.le) (Real.rpow_nonneg hδ0.le _)
    have hlhs_eq : K_r * δ * Real.log ((1 / 2 + δ) / δ) ^ (1 / r) =
        (sphereArea (m - k + 1) * ((c_r ^ r * w_r * δ ^ r) * Real.log ((1 / 2 + δ) / δ))) ^
          (1 / r) := by
      rw [show sphereArea (m - k + 1) * (c_r ^ r * w_r * δ ^ r * Real.log ((1 / 2 + δ) / δ)) =
            sphereArea (m - k + 1) * (c_r ^ r * w_r) * (δ ^ r * Real.log ((1 / 2 + δ) / δ))
            by ring,
        Real.mul_rpow (mul_nonneg hsp_mk1.le (mul_nonneg (Real.rpow_nonneg hc_r_pos.le _)
          hwr_pos.le)) (mul_nonneg (Real.rpow_nonneg hδ0.le _) hlog_nn),
        Real.mul_rpow (Real.rpow_nonneg hδ0.le r) hlog_nn,
        ← Real.rpow_mul hδ0.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      dsimp only [K_r]; ring
    rw [hlhs_eq, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hsp_mk1.le
      (mul_nonneg hprod_nn hlog_nn)) (by positivity), ENNReal.ofReal_mul hsp_mk1.le]
    refine ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left ?_ bot_le) (by positivity)
    have hlog_ge : ENNReal.ofReal (Real.log ((1 / 2 + δ) / δ)) ≤
        ∫⁻ s in Ioo (3 / 2 : ℝ) 2, ENNReal.ofReal (2 + δ - s)⁻¹ := by
      convert lintegral_Ioo_sub_inv_ge_log (by norm_num : (3 / 2 : ℝ) ≤ 2)
        (by linarith : (2 : ℝ) < 2 + δ) using 3; ring
    have hmul := mul_le_mul_of_nonneg_left hlog_ge
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (c_r ^ r * w_r * δ ^ r))
    rw [← ENNReal.ofReal_mul hprod_nn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmul
    refine hmul.trans (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_)
    have hs_pos : 0 < s := by linarith [hs.1]
    have h2ds : 0 < 2 + δ - s := by linarith [hs.2]
    have h_nn1 : 0 ≤ (sphereArea k / s ^ (α - 1)) *
        (5 ^ (α / 2 - 1) * (2 + δ - s) ^ (α / 2 - 1)) * (2 + δ - 2) :=
      mul_nonneg (mul_nonneg (div_nonneg hsp_k.le (Real.rpow_nonneg hs_pos.le _))
        (mul_nonneg (by positivity) (Real.rpow_nonneg h2ds.le _))) (by linarith)
    rw [← ENNReal.ofReal_mul hprod_nn, ← ENNReal.ofReal_mul (Real.rpow_nonneg h_nn1 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs_pow : s ^ (α - 1) ≤ 2 ^ max 0 (α - 1) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.1]) (le_max_right _ _)).trans
        (Real.rpow_le_rpow (by linarith [hs.1]) hs.2.le (le_max_left _ _))
    have hc_le : c_r * (2 + δ - s) ^ (α / 2 - 1) * δ ≤ (sphereArea k / s ^ (α - 1)) *
        (5 ^ (α / 2 - 1) * (2 + δ - s) ^ (α / 2 - 1)) * (2 + δ - 2) := by
      have hcr_eq : c_r * (2 + δ - s) ^ (α / 2 - 1) = (sphereArea k / 2 ^ max 0 (α - 1)) *
          (5 ^ (α / 2 - 1) * (2 + δ - s) ^ (α / 2 - 1)) := by dsimp only [c_r]; ring
      rw [hcr_eq, show 2 + δ - 2 = δ by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hsp_k.le (Real.rpow_pos_of_pos hs_pos _) hs_pow)
        (mul_nonneg (by positivity) (Real.rpow_nonneg h2ds.le _))) hδ0.le
    have hpow_r : (c_r ^ r * δ ^ r) * (2 + δ - s)⁻¹ =
        (c_r * (2 + δ - s) ^ (α / 2 - 1) * δ) ^ r := by
      rw [Real.mul_rpow (mul_nonneg hc_r_pos.le (Real.rpow_nonneg h2ds.le _)) hδ0.le,
        Real.mul_rpow hc_r_pos.le (Real.rpow_nonneg h2ds.le _),
        ← Real.rpow_mul h2ds.le, hexp_crit, Real.rpow_neg_one]; ring
    have hw12 : w_r ≤ (s ^ 2 - 1) ^ e_n * s ^ (ν₂ + (k : ℝ)) := mul_le_mul
      (min_le_rpow_of_mem (a := 5 / 4) (b := 3) (by norm_num) (by nlinarith [hs.1])
        (by nlinarith [hs.1, hs.2]))
      (min_le_rpow_of_mem (a := 3 / 2) (b := 2) (by norm_num) (by linarith [hs.1])
        (by linarith [hs.2]))
      (le_min (by positivity) (by positivity)) (Real.rpow_nonneg (by nlinarith [hs.1]) _)
    have hcr_rpow := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hc_r_pos.le
      (Real.rpow_nonneg h2ds.le _)) hδ0.le) hc_le hr_pos.le
    calc (c_r ^ r * w_r * δ ^ r) * (2 + δ - s)⁻¹
        = (c_r * (2 + δ - s) ^ (α / 2 - 1) * δ) ^ r * w_r := by rw [← hpow_r]; ring
      _ ≤ _ := mul_le_mul hcr_rpow hw12 hwr_pos.le (Real.rpow_nonneg h_nn1 _)
  have hf_norm' : weightedELpNormHyp m (ENNReal.ofReal 1) μ₁ μ₂
      (radialShell m 2 (2 + δ) e₀) ≤ ENNReal.ofReal (C_1 * δ) := by
    refine hf_norm.trans_eq ?_; rw [show 2 + δ - 2 = δ by ring, div_one, Real.rpow_one]
  have htot := hlow'.trans ((hC (isRadialHyp_radialHypOf m _) hf_mem).2.trans
    (mul_le_mul_of_nonneg_left hf_norm' bot_le))
  rw [← ENNReal.ofReal_mul hC_pos.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (mul_nonneg hC1_pos.le hδ0.le))] at htot
  have hlog_ge : M_log ≤ Real.log ((1 / 2 + δ) / δ) := by
    rw [show (1 / 2 + δ) / δ = T by dsimp only [δ]; field_simp [show T - 1 ≠ 0 by linarith]; ring]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos M_log) (le_max_right 4 _)
  have hpow_ge : (C * C_1 + 1) / K_r ≤ Real.log ((1 / 2 + δ) / δ) ^ (1 / r) := by
    have hmr : M_log ^ (1 / r) = (C * C_1 + 1) / K_r := by
      dsimp only [M_log]
      rw [← Real.rpow_mul (div_pos (add_pos (mul_pos hC_pos hC1_pos) one_pos) hK_pos).le,
        mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    rw [← hmr]; exact Real.rpow_le_rpow hM_log_pos.le hlog_ge (by positivity)
  have hdiv := div_le_div_of_nonneg_right htot hδ0.le
  rw [mul_assoc K_r δ, mul_comm δ _, ← mul_assoc K_r, mul_div_cancel_right₀ _ hδ0.ne',
    mul_div_assoc C, mul_div_cancel_right₀ _ hδ0.ne'] at hdiv
  have h2 := mul_le_mul_of_nonneg_left hpow_ge hK_pos.le
  rw [mul_div_cancel₀ _ hK_pos.ne'] at h2; linarith

/-- Concrete `L^1`-critical counterexample: at `n = 3` (`m = 2`), `k = 1`, `α = 3/2`, `p = 1`,
`r = 4`, `μ₁ = 0`, `μ₂ = 2`, `ν₁ = 5`, `ν₂ = 0`, every exponent inequality holds with
`1 / p - 1 / r = 3 / 4 = α / 2`, yet `RadialLpImprovingBound` fails. -/
theorem erratum2_L1_critical_counterexample :
    let m : ℕ := 2; let k : ℕ := 1; let α : ℝ := 3 / 2; let μ₁ : ℝ := 0; let μ₂ : ℝ := 2
    let ν₁ : ℝ := 5; let ν₂ : ℝ := 0; let p : ℝ := 1; let r : ℝ := 4
    1 ≤ α ∧ α < 2 ∧ α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂ ∧ 1 ≤ p ∧
      (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1 ∧ p ≤ r ∧
      RadialLpImprovingCond m k α μ₁ μ₂ ν₁ ν₂ p r ∧ 1 / p - 1 / r ≤ α / 2 ∧
      ¬ RadialLpImprovingBound ℝ m k (le_refl 1) (by decide) α μ₁ μ₂ ν₁ ν₂ p r :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, by norm_num⟩, by norm_num,
    not_radialLpImprovingBound_of_L1_critical (le_refl 1) (by decide)
      (by norm_num) (by norm_num)⟩

end Papers.arxiv_2610_39502

end
