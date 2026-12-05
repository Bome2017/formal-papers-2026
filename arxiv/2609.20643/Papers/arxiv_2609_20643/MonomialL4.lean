module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.WeightedGeneral
public import Papers.arxiv_2609_20643.MonomialEnergySum

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Monomial $L^4$ Extension Estimates and Sharp Weighted Threshold

This module formalizes Section 4.3--4.4 (`40_monomial_RGM-EN.tex:258-325`) and Headline Theorem
`thm:intro-direct-monomial` (`10_intro_RGM-EN.tex:157-168`) of `arXiv:2609.20643` for the real
monomial model $\gamma_k(t) = (t, t^k)$, $t \in [0, 1]$, $k \ge 3$:

- `ball_direct_monomial` (Theorem `thm:ball-direct-monomial`): local ball $L^4$ bound
  $\int_{B(x_0, R)} |E_{\gamma_k} f|^4 \lesssim_k \mathcal{E}_{R, k}(f)$ for $R \ge 1$.
- `weighted_direct_monomial` (Corollary `cor:weighted-direct-monomial`): global weighted $L^4$
  estimate for $\iota > \frac{k - 1}{k}$.
- `weighted_monomial_threshold_necessary`: subendpoint failure of the global weighted inequality
  for $\iota < \frac{k - 1}{k}$ (applying Proposition `prop:weighted-threshold-necessary` at
  $t_0 = 0$ with vanishing order $m = k - 2$).
- `intro_direct_monomial` (Theorem `thm:intro-direct-monomial`).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-- Lifting an a.e. strongly measurable function on `monomialSigma k` produces an a.e. strongly
measurable function on `(monomialCurve k hk).surfaceMeasure`. -/
lemma aestronglyMeasurable_liftMonomialFn {k : ℝ} (hk : 3 ≤ k) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (monomialSigma k)) :
    AEStronglyMeasurable (liftMonomialFn f) (monomialCurve k hk).surfaceMeasure := by
  let fm : ℝ → ℂ := hf.mk f
  have hfm_meas : Measurable fm := hf.stronglyMeasurable_mk.measurable
  let proj₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 0
  have hproj_meas : Measurable proj₀ := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hlift_fm : AEStronglyMeasurable (liftMonomialFn fm) (monomialCurve k hk).surfaceMeasure := by
    have hcomp : liftMonomialFn fm = fm ∘ proj₀ := funext (liftMonomialFn_def fm)
    rw [hcomp]
    exact (hfm_meas.comp hproj_meas).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  have hae : liftMonomialFn f =ᵐ[(monomialCurve k hk).surfaceMeasure] liftMonomialFn fm := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {p | ¬liftMonomialFn f p = liftMonomialFn fm p} ⊆ proj₀ ⁻¹' N := by
      intro p hp
      rw [Set.mem_ofPred_eq, liftMonomialFn_def, liftMonomialFn_def] at hp
      exact hN_sub hp
    refine measure_mono_null hsub ?_
    rw [monomialCurve_surfaceMeasure_eq hk,
      Measure.map_apply (isClosedEmbedding_monomialGamma hk).measurable
        (hN_meas.preimage hproj_meas)]
    have hpre : monomialGamma k ⁻¹' (proj₀ ⁻¹' N) = N := by
      ext t; simp [proj₀, monomialGamma_def]
    rwa [hpre]
  exact hlift_fm.congr hae.symm

/-- Theorem `thm:ball-direct-monomial` (`40_monomial_RGM-EN.tex:258-281`): for real $k \ge 3$,
there exists $C_{\mathrm{ball}} > 0$ depending only on $k$ such that for all $R \ge 1$,
$x_0 \in \mathbb{R}^2$, and $\sigma$-measurable $f : \mathbb{R} \to \mathbb{C}$,
$\int_{B(x_0, R)} |E_{\gamma_k} f(x)|^4 \, dx \le C_{\mathrm{ball}} \, \mathcal{E}_{R, k}(f)$. -/
theorem ball_direct_monomial {k : ℝ} (hk : 3 ≤ k) :
    ∃ C_ball > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : ℝ → ℂ}, AEStronglyMeasurable f (monomialSigma k) →
      ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖monomialExtensionOp k f x‖ ^ 4) ≤
        ENNReal.ofReal C_ball * monomialEnergy k R f := by
  obtain ⟨D, _, hD⟩ := monomialCurve_isLocallyDoubling hk
  obtain ⟨C₁, hC₁, hball⟩ := (monomialCurve k hk).direct_general_ball hD
  obtain ⟨_, c₂, _, hc₂, henergy⟩ := generalEnergy_monomialCurve_asymp_monomialEnergy hk
  refine ⟨C₁ * c₂, mul_pos hC₁ hc₂, fun {R} hR x₀ {f} hf ↦ ?_⟩
  have hext : (fun x ↦ ENNReal.ofReal (‖monomialExtensionOp k f x‖ ^ 4)) =
      fun x ↦ ENNReal.ofReal (‖(monomialCurve k hk).extensionOp (liftMonomialFn f) x‖ ^ 4) := by
    ext x; rw [monomialCurve_extensionOp_eq hk]
  rw [hext]
  calc ∫⁻ x in Metric.ball x₀ R,
          ENNReal.ofReal (‖(monomialCurve k hk).extensionOp (liftMonomialFn f) x‖ ^ 4)
      ≤ ENNReal.ofReal C₁ * (monomialCurve k hk).generalEnergy R (liftMonomialFn f) :=
        hball hR x₀ (aestronglyMeasurable_liftMonomialFn hk hf)
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal c₂ * monomialEnergy k R f) :=
        mul_le_mul_of_nonneg_left (henergy R hR f).2 zero_le
    _ = ENNReal.ofReal (C₁ * c₂) * monomialEnergy k R f := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁.le]

/-- Corollary `cor:weighted-direct-monomial` (`40_monomial_RGM-EN.tex:303-325`): for real $k \ge 3$
and $\iota > \frac{k - 1}{k}$, there exists $C_{\mathrm{wt}} > 0$ depending only on $(k, \iota)$
such that for all $R \ge 1$, $x_0 \in \mathbb{R}^2$, and $\sigma$-measurable $f$,
$\int_{\mathbb{R}^2} |E_{\gamma_k} f(x)|^4 (1 + |x - x_0| / R)^{-\iota}\,dx \le
C_{\mathrm{wt}} \, \mathcal{E}_{R, k}(f)$. -/
theorem weighted_direct_monomial {k ι : ℝ} (hk : 3 ≤ k) (hι : (k - 1) / k < ι) :
    ∃ C_wt > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : ℝ → ℂ}, AEStronglyMeasurable f (monomialSigma k) →
      ∫⁻ x, ENNReal.ofReal (‖monomialExtensionOp k f x‖ ^ 4) *
          ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι)) ≤
        ENNReal.ofReal C_wt * monomialEnergy k R f := by
  set β_k := (k - 1) / k
  have hβ_nn : 0 ≤ β_k := div_nonneg (by linarith) (by linarith)
  obtain ⟨C_ball, hC_ball, hball⟩ := ball_direct_monomial hk
  have hr_lt1 : (2 : ℝ) ^ (β_k - ι) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C_wt := C_ball * 1 *
    ((2 : ℝ) ^ β_k + (2 : ℝ) ^ (2 * β_k) / (1 - (2 : ℝ) ^ (β_k - ι)))
  have hsum_pos : 0 < (2 : ℝ) ^ β_k + (2 : ℝ) ^ (2 * β_k) / (1 - (2 : ℝ) ^ (β_k - ι)) :=
    add_pos (Real.rpow_pos_of_pos two_pos _)
      (div_pos (Real.rpow_pos_of_pos two_pos _) (by linarith))
  refine ⟨C_wt, mul_pos (mul_pos hC_ball zero_lt_one) hsum_pos, fun {R} hR x₀ {f} hf ↦ ?_⟩
  exact weighted_lintegral_le_of_ball_and_growth hβ_nn hι hC_ball zero_lt_one hR x₀
    (fun r hr ↦ hball hr x₀ hf)
    (fun lam hlam ↦ by simpa [one_mul] using radius_comparison_monomial hk hR hlam f)

/-- Pointwise curvature bound $\kappa_{\Gamma_k}(s) \le k (k - 1) s^{k - 2}$ along arc length
$s \in [0, L_k]$ for the monomial curve $\Gamma_k$. -/
lemma monomialCurve_curvature_le {k s : ℝ} (hk : 3 ≤ k)
    (hs : s ∈ Set.Icc 0 (monomialCurve k hk).length) :
    (monomialCurve k hk).curvature s ≤ k * (k - 1) * s ^ (k - 2) := by
  set L := monomialArcLen k 1
  have hL_eq : (monomialCurve k hk).length = L := monomialCurve_length hk
  have hsL : s ∈ Set.Icc 0 L := hL_eq ▸ hs
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (monomialArcLen_one_bounds hk).1
  have hdom : (monomialCurve k hk).paramDomain = Set.Icc 0 L := by
    simp [ConvexPlanarCurve.paramDomain_def, L]
  have hpos_case : ∀ u ∈ Set.Ioc 0 L,
      (monomialCurve k hk).curvature u ≤ k * (k - 1) * u ^ (k - 2) := by
    intro u hu
    have huL : u ∈ Set.Icc 0 L := ⟨hu.1.le, hu.2⟩
    set t := monomialParamOfArcLen k u
    have ht : t ∈ Set.Icc 0 1 := monomialParamOfArcLen_mem_Icc hk huL
    have ht_pos : 0 < t := by
      have h0 : monomialParamOfArcLen k 0 = 0 := by
        simpa [monomialArcLen_zero] using
          monomialParamOfArcLen_arcLen hk (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      rw [← h0]
      exact strictMonoOn_monomialParamOfArcLen hk ⟨le_rfl, hLpos.le⟩ huL hu.1
    have ht_le_u : t ≤ u := by
      have hsub := (monomialArcLen_sub_bounds hk ⟨le_rfl, zero_le_one⟩ ht ht.1).1
      rwa [monomialArcLen_paramOfArcLen hk huL, monomialArcLen_zero, sub_zero, sub_zero] at hsub
    have hd1 : HasDerivWithinAt (monomialCurve k hk).angle
        ((monomialCurve k hk).curvature u) (Set.Icc 0 L) u :=
      hdom ▸ (monomialCurve k hk).hasDerivWithinAt_angle (hdom.symm ▸ huL)
    have hpow := Real.hasDerivAt_rpow_const (x := t) (p := k - 1) (Or.inl ht_pos.ne')
    have hpow' : HasDerivAt (fun x : ℝ ↦ k * x ^ (k - 1)) (k * ((k - 1) * t ^ (k - 2))) t := by
      simpa [show k - 1 - 1 = k - 2 by ring] using hpow.const_mul k
    have harc : HasDerivAt (fun x : ℝ ↦ Real.arctan (k * x ^ (k - 1)))
        (1 / (1 + (k * t ^ (k - 1)) ^ 2) * (k * ((k - 1) * t ^ (k - 2)))) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_arctan (k * t ^ (k - 1))).comp t hpow'
    have hd2 : HasDerivWithinAt (monomialCurve k hk).angle
        (1 / (1 + (k * t ^ (k - 1)) ^ 2) * (k * ((k - 1) * t ^ (k - 2))) *
          (monomialSpeed k t)⁻¹)
        (Set.Icc 0 L) u := by
      have hang_eq : (monomialCurve k hk).angle =
          fun x ↦ Real.arctan (k * (monomialParamOfArcLen k x) ^ (k - 1)) :=
        funext (monomialCurve_angle hk)
      rw [hang_eq]
      simpa [Function.comp_def, mul_assoc, t, L] using
        harc.comp_hasDerivWithinAt u (hasDerivWithinAt_monomialParamOfArcLen hk huL)
    have huniq := uniqueDiffOn_Icc hLpos u huL
    have hcurv_eq : (monomialCurve k hk).curvature u =
        1 / (1 + (k * t ^ (k - 1)) ^ 2) * (k * ((k - 1) * t ^ (k - 2))) *
          (monomialSpeed k t)⁻¹ := by
      rw [← hd1.derivWithin huniq, hd2.derivWithin huniq]
    rw [hcurv_eq]
    have hkk_nn : 0 ≤ k * ((k - 1) * t ^ (k - 2)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))
    have hf1 : 1 / (1 + (k * t ^ (k - 1)) ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [sq_nonneg (k * t ^ (k - 1))]) (by positivity)
    have hf2 : (monomialSpeed k t)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (monomialSpeed_bounds hk ht).1
    have hf3 : t ^ (k - 2) ≤ u ^ (k - 2) := Real.rpow_le_rpow ht.1 ht_le_u (by linarith)
    calc 1 / (1 + (k * t ^ (k - 1)) ^ 2) * (k * ((k - 1) * t ^ (k - 2))) * (monomialSpeed k t)⁻¹
        ≤ 1 * (k * ((k - 1) * t ^ (k - 2))) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hf1 hkk_nn) hf2
            (inv_nonneg.mpr (le_trans zero_le_one (monomialSpeed_bounds hk ht).1))
            (by linarith)
      _ = k * (k - 1) * t ^ (k - 2) := by ring
      _ ≤ k * (k - 1) * u ^ (k - 2) :=
          mul_le_mul_of_nonneg_left hf3 (mul_nonneg (by linarith) (by linarith))
  rcases eq_or_lt_of_le hsL.1 with rfl | hs_pos
  · have hc1 : ContinuousWithinAt (monomialCurve k hk).curvature (Set.Icc 0 L) 0 :=
      hdom ▸ (monomialCurve k hk).continuousOn_curvature 0 (hdom.symm ▸ hsL)
    have hc2 : ContinuousWithinAt (fun u : ℝ ↦ k * (k - 1) * u ^ (k - 2)) (Set.Icc 0 L) 0 :=
      (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).continuousWithinAt
    have h0_cl : (0 : ℝ) ∈ closure (Set.Ioo 0 L) := by
      rw [closure_Ioo hLpos.ne]; exact ⟨le_rfl, hLpos.le⟩
    have : (𝓝[Set.Ioo 0 L] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_cl
    exact le_of_tendsto_of_tendsto
      (hc1.mono Set.Ioo_subset_Icc_self) (hc2.mono Set.Ioo_subset_Icc_self)
      (eventually_nhdsWithin_of_forall fun u hu ↦ hpos_case u ⟨hu.1, hu.2.le⟩)
  · exact hpos_case s ⟨hs_pos, hsL.2⟩

/-- Subendpoint failure for the monomial weighted inequality (`10_intro_RGM-EN.tex:167-168`):
for real $k \ge 3$, $R_0 \ge 1$, $x_0 \in \mathbb{R}^2$, and $\iota < \frac{k - 1}{k}$, no uniform
constant $C > 0$ satisfies $\int_{\mathbb{R}^2} |E_{\gamma_k} g|^4 (1 + |x - x_0| / R_0)^{-\iota}
\le C \, \mathcal{E}_{R_0, k}(g)$ for all integrable test functions $g$ on $([0, 1], \sigma)$. -/
theorem weighted_monomial_threshold_necessary {k R₀ ι : ℝ} (hk : 3 ≤ k) (hR₀ : 1 ≤ R₀)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (hι : ι < (k - 1) / k) :
    ∀ C > 0, ∃ g : ℝ → ℂ,
      Integrable g (monomialSigma k) ∧
      (∫⁻ t, ENNReal.ofReal (‖g t‖ ^ 2) ∂monomialSigma k = 1) ∧
      ENNReal.ofReal C * monomialEnergy k R₀ g <
        ∫⁻ x, ENNReal.ofReal (‖monomialExtensionOp k g x‖ ^ 4) *
          ENNReal.ofReal ((1 + ‖x - x₀‖ / R₀) ^ (-ι)) := by
  intro C hC
  set Γ := monomialCurve k hk
  obtain ⟨c₁, _, hc₁, _, henergy⟩ := generalEnergy_monomialCurve_asymp_monomialEnergy hk
  have hside : 0 + Γ.length ≤ Γ.length ∧
      ∀ u ∈ Set.Icc 0 Γ.length, Γ.curvature (0 + u) ≤ (k * (k - 1)) * u ^ (k - 2) := by
    refine ⟨by ring_nf; exact le_rfl, fun u hu ↦ ?_⟩
    rw [zero_add]
    exact monomialCurve_curvature_le hk hu
  have hι_m : ι < ((k - 2) + 1) / ((k - 2) + 2) := by
    convert hι using 1; ring
  obtain ⟨f, hf_int, _, hf_m, _, hviol⟩ :=
    Γ.weighted_threshold_necessary ⟨le_rfl, Γ.length_pos.le⟩ Γ.length_pos (by linarith)
      (mul_pos (by linarith) (by linarith) : 0 < k * (k - 1)) (Or.inl hside)
      (by linarith : 0 < R₀) x₀ hι_m (C / c₁) 1 (div_pos hC hc₁) zero_lt_one
  let g : ℝ → ℂ := fun t ↦ f (monomialGamma k t)
  have hcl := isClosedEmbedding_monomialGamma hk
  have hf_map : Integrable f (Measure.map (monomialGamma k) (monomialSigma k)) := by
    rwa [← monomialCurve_surfaceMeasure_eq hk]
  have hg_int : Integrable g (monomialSigma k) :=
    hcl.measurableEmbedding.integrable_map_iff.mp hf_map
  have hae_lift : liftMonomialFn g =ᵐ[Γ.surfaceMeasure] f := by
    rw [Filter.EventuallyEq, ae_iff, monomialCurve_surfaceMeasure_eq hk]
    have hsub : {p | ¬liftMonomialFn g p = f p} ⊆ (Set.range (monomialGamma k))ᶜ := by
      intro p hp
      rintro ⟨t, rfl⟩
      exact hp (by simp [g])
    refine measure_mono_null hsub ?_
    rw [Measure.map_apply hcl.measurable hcl.isClosed_range.measurableSet.compl]
    have hempty : monomialGamma k ⁻¹' (Set.range (monomialGamma k))ᶜ = ∅ := by
      ext t; simp
    rw [hempty, measure_empty]
  have hg_mass : ∫⁻ t, ENNReal.ofReal (‖g t‖ ^ 2) ∂monomialSigma k = 1 := by
    rw [← hcl.measurableEmbedding.lintegral_map (f := fun p ↦ ENNReal.ofReal (‖f p‖ ^ 2)),
      ← monomialCurve_surfaceMeasure_eq hk, hf_m]
  have hext_eq : ∀ x, monomialExtensionOp k g x = Γ.extensionOp f x := fun x ↦ by
    rw [← monomialCurve_extensionOp_eq hk g x, ConvexPlanarCurve.extensionOp_def,
      ConvexPlanarCurve.extensionOp_def]
    refine integral_congr_ae ?_
    filter_upwards [hae_lift] with ξ hξ
    rw [hξ]
  have hgen_eq : Γ.generalEnergy R₀ (liftMonomialFn g) = Γ.generalEnergy R₀ f := by
    rw [ConvexPlanarCurve.generalEnergy_def, ConvexPlanarCurve.generalEnergy_def]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_lift] with ξ hξ
    refine lintegral_congr_ae ?_
    filter_upwards [hae_lift] with η hη
    rw [hξ, hη]
  have henergy_le : ENNReal.ofReal C * monomialEnergy k R₀ g ≤
      ENNReal.ofReal (C / c₁) * Γ.generalEnergy R₀ f := by
    have h1 := (henergy R₀ hR₀ g).1
    rw [hgen_eq] at h1
    calc ENNReal.ofReal C * monomialEnergy k R₀ g
        = ENNReal.ofReal (C / c₁) * (ENNReal.ofReal c₁ * monomialEnergy k R₀ g) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hC.le hc₁.le),
            div_mul_cancel₀ _ hc₁.ne']
      _ ≤ ENNReal.ofReal (C / c₁) * Γ.generalEnergy R₀ f :=
          mul_le_mul_of_nonneg_left h1 zero_le
  refine ⟨g, hg_int, hg_mass, henergy_le.trans_lt (hviol.trans_eq ?_)⟩
  refine lintegral_congr fun x ↦ ?_
  rw [hext_eq x]

/-- Theorem `thm:intro-direct-monomial` (`10_intro_RGM-EN.tex:157-168`, Monomial $L^4$ estimate and
sharp threshold): for real $k \ge 3$, the ball $L^4$ bound holds uniformly for $R \ge 1$, and the
global weighted $L^4$ inequality holds for every $\iota > \frac{k - 1}{k}$ while failing for every
$\iota < \frac{k - 1}{k}$. -/
theorem intro_direct_monomial {k : ℝ} (hk : 3 ≤ k) :
    (∃ C_ball > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : ℝ → ℂ}, AEStronglyMeasurable f (monomialSigma k) →
      ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖monomialExtensionOp k f x‖ ^ 4) ≤
        ENNReal.ofReal C_ball * monomialEnergy k R f) ∧
    (∀ {ι : ℝ}, (k - 1) / k < ι →
      ∃ C_wt > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
        {f : ℝ → ℂ}, AEStronglyMeasurable f (monomialSigma k) →
        ∫⁻ x, ENNReal.ofReal (‖monomialExtensionOp k f x‖ ^ 4) *
            ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι)) ≤
          ENNReal.ofReal C_wt * monomialEnergy k R f) ∧
    (∀ {R₀ ι : ℝ}, 1 ≤ R₀ → (x₀ : EuclideanSpace ℝ (Fin 2)) → ι < (k - 1) / k →
      ∀ C > 0, ∃ g : ℝ → ℂ,
        Integrable g (monomialSigma k) ∧
        (∫⁻ t, ENNReal.ofReal (‖g t‖ ^ 2) ∂monomialSigma k = 1) ∧
        ENNReal.ofReal C * monomialEnergy k R₀ g <
          ∫⁻ x, ENNReal.ofReal (‖monomialExtensionOp k g x‖ ^ 4) *
            ENNReal.ofReal ((1 + ‖x - x₀‖ / R₀) ^ (-ι))) :=
  ⟨ball_direct_monomial hk, fun hι ↦ weighted_direct_monomial hk hι,
    fun hR₀ x₀ hι ↦ weighted_monomial_threshold_necessary hk hR₀ x₀ hι⟩

end Papers.arxiv_2609_20643
