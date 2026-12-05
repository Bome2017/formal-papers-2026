module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2603_27718.Defs
public import Papers.arxiv_2603_27718.WeibullPseudoTrue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2603_27718.PlugInAsymptotics
import Papers.arxiv_2603_27718.WeibullLocalPower
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Proportional Weibull Local Power: Misspecified Plug-In Limit and `eqUMisspec`

Plug-in distribution theory, negative-log score expectation characterization, `O(ς - 1)` error
analysis for the leading misspecified CDF display (`eqUMisspec`), and counterexamples showing
why omitting the `+ O(ς - 1)` remainder breaks exact equality in Section 6.2 (`exampleTrueWeibull`,
`inducedRepl20261115.tex`, lines 601–620) and Appendix F.2 (`secWeibullEstPsi`, `eqUMisspec`,
`inducedRepl20261115.tex`, lines 1152–1168) of H. S. Battey and N. Reid, *Induced replication and
the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms:
`tendsto_cdf_propExpReplicate_weibullPseudoTrue`,
`integral_negLogScore_weibullPseudoTrue_eq_one_iff`, `weibullLiteralMisspecCDF`,
`weibull_eqUMisspec_uniform_bound`, `weibull_eqUMisspec_uniform_bigO`,
`weibull_literal_eqUMisspec_cdf_counterexample`, and
`weibull_literal_eqUMisspec_mean_counterexample`.
-/

public section

namespace Papers.arxiv_2603_27718

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set
open scoped ENNReal NNReal Topology

/-! #### Misspecified plug-in distribution limit and `eqUMisspec` counterexamples -/

private theorem rpow_sub_one_mul {x ς : ℝ} (hx : 0 < x) : x ^ (ς - 1) * x = x ^ ς := by
  rw [Real.rpow_sub hx, Real.rpow_one, div_mul_cancel₀ _ hx.ne']

private theorem image_one_sub_Ioo : (fun u : ℝ ↦ 1 - u) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  ext u; simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨w, ⟨hw0, hw1⟩, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hu0, hu1⟩ ↦ ⟨1 - u, ⟨by linarith, by linarith⟩, by ring⟩⟩

private theorem hasDerivWithinAt_one_sub (u : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1) (Ioo 0 1) u := by
  have hd0 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  exact hd0.hasDerivWithinAt

private theorem setIntegral_one_sub_Ioo (f : ℝ → ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, f u = ∫ u in Ioo (0 : ℝ) 1, f (1 - u) := by
  nth_rw 1 [← image_one_sub_Ioo]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ hasDerivWithinAt_one_sub u) (fun a _ b _ h ↦ by linarith)]
  simp [smul_eq_mul]

private theorem integrableOn_one_sub_Ioo {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun u ↦ f (1 - u)) (Ioo (0 : ℝ) 1) := by
  have h_img := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ hasDerivWithinAt_one_sub u) (fun a _ b _ h ↦ by linarith) f).mp
    (image_one_sub_Ioo.symm ▸ hf)
  refine h_img.congr_fun (fun u _ ↦ by simp [smul_eq_mul]) measurableSet_Ioo

private theorem continuous_weibullPseudoTrueCDF {ς : ℝ} (hς : 0 < ς) :
    Continuous (fun u : ℝ ↦
      if u ≤ 0 then 0 else if 1 ≤ u then 1 else u ^ ς / ((1 - u) ^ ς + u ^ ς)) := by
  let a : ℝ → ℝ := fun u ↦ (max u 0) ^ ς; let b : ℝ → ℝ := fun u ↦ (max (1 - u) 0) ^ ς
  have ha : Continuous a := (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hς.le
  have hb : Continuous b :=
    ((continuous_const.sub continuous_id).max continuous_const).rpow_const fun _ ↦ Or.inr hς.le
  have hden : ∀ u, b u + a u ≠ 0 := fun u ↦ by
    by_cases hu : u ≤ 1 / 2
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos
        (by linarith [le_max_left (1 - u) 0]) ς) (Real.rpow_nonneg (le_max_right _ _) ς))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (le_max_right _ _) ς)
        (Real.rpow_pos_of_pos (by linarith [le_max_left u 0]) ς))
  let h : ℝ → ℝ := fun u ↦ if 1 ≤ u then 1 else a u / (b u + a u)
  have hh : Continuous h := continuous_if_le continuous_const continuous_id continuousOn_const
    (ha.div (hb.add ha) hden).continuousOn
    fun u hu ↦ by subst hu; simp [a, b, Real.zero_rpow hς.ne']
  have hglue : Continuous (fun u : ℝ ↦ if u ≤ 0 then (0 : ℝ) else h u) :=
    continuous_if_le continuous_id continuous_const continuousOn_const hh.continuousOn
      fun u hu ↦ by subst hu; simp [h, a, b, Real.zero_rpow hς.ne']
  refine hglue.congr fun u ↦ ?_
  by_cases hu0 : u ≤ 0
  · simp [hu0]
  · push Not at hu0; by_cases hu1 : 1 ≤ u
    · simp [not_le.mpr hu0, h, hu1]
    · push Not at hu1; simp [not_le.mpr hu0, h, not_le.mpr hu1, a, b, max_eq_left hu0.le,
        max_eq_left (by linarith : 0 ≤ 1 - u)]

/-- Repaired plug-in asymptotic distribution function of `propExpReplicate (ψ_hat n ω) (Y ω)`
when `ψ_hat` converges in probability to `weibullPseudoTrue ς ψ_star`: the limit `u ^ ς /
((1 - u) ^ ς + u ^ ς)` on `(0, 1)` is free of `ψ_star`. -/
theorem tendsto_cdf_propExpReplicate_weibullPseudoTrue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ × ℝ} {ς γ ψ_star : ℝ} (hς : 0 < ς) (hγ : 0 < γ)
    (hψ_star : 0 < ψ_star) (hY : HasLaw Y (weibullPairMeasure ς γ ψ_star) P)
    {ψ_hat : ℕ → Ω → ℝ} (hψ_meas : ∀ n, AEMeasurable (ψ_hat n) P)
    (hψ : TendstoInMeasure P ψ_hat atTop (fun _ ↦ weibullPseudoTrue ς ψ_star)) (u : ℝ) :
    Tendsto (fun n ↦ cdf (P.map (fun ω ↦ propExpReplicate (ψ_hat n ω) (Y ω))) u) atTop
      (𝓝 (if u ≤ 0 then 0 else if 1 ≤ u then 1 else u ^ ς / ((1 - u) ^ ς + u ^ ς))) := by
  have := isProbabilityMeasure_weibullPairMeasure hς hγ hψ_star
  have _ : IsProbabilityMeasure P := ⟨by
    have h1 : (P.map Y) univ = 1 := by rw [hY.map_eq]; exact measure_univ
    rwa [Measure.map_apply_of_aemeasurable hY.aemeasurable MeasurableSet.univ, preimage_univ] at h1⟩
  let c := weibullPseudoTrue ς ψ_star
  have hc : 0 < c := by
    dsimp only [c]; rw [weibullPseudoTrue_apply]; exact Real.rpow_pos_of_pos hψ_star _
  have hc_pow := weibullPseudoTrue_rpow hς hψ_star
  have hae_pos : ∀ᵐ ω ∂P, Y ω ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    have h_ae := ae_pos_weibullPairMeasure ς γ ψ_star hς hγ hψ_star; rw [← hY.map_eq] at h_ae
    exact (ae_map_iff hY.aemeasurable (measurableSet_Ioi.prod measurableSet_Ioi)).mp h_ae
  have hcont : ∀ᵐ ω ∂P, ContinuousAt (fun ψ ↦ propExpReplicate ψ (Y ω)) c := by
    filter_upwards [hae_pos] with ω ⟨(hy₁ : 0 < (Y ω).1), (hy₂ : 0 < (Y ω).2)⟩
    rw [show (fun ψ ↦ propExpReplicate ψ (Y ω)) = fun ψ ↦ (Y ω).1 * ψ / ((Y ω).2 + (Y ω).1 * ψ)
      by ext ψ; simp]
    exact ((continuous_const.mul continuous_id).continuousAt).div
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt) (by positivity)
  have hm_uncurry : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ propExpReplicate p.1 p.2) := by
    rw [show (fun p : ℝ × (ℝ × ℝ) ↦ propExpReplicate p.1 p.2) =
      fun p ↦ p.2.1 * p.1 / (p.2.2 + p.2.1 * p.1) by ext p; simp]
    fun_prop
  have htd := tendstoInDistribution_uhat_ae Y hψ (fun y ψ ↦ propExpReplicate ψ y) hcont
    (fun n ↦ hm_uncurry.comp_aemeasurable ((hψ_meas n).prodMk hY.aemeasurable))
  have hmap_lim : P.map (fun ω ↦ propExpReplicate c (Y ω)) =
      (weibullPairMeasure ς γ ψ_star).map (propExpReplicate c) := by
    change P.map (propExpReplicate c ∘ Y) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_propExpReplicate c).aemeasurable
        hY.aemeasurable, hY.map_eq]
  have hcdf_eq : ⇑(cdf (P.map (fun ω ↦ propExpReplicate c (Y ω)))) =
      fun w ↦ if w ≤ 0 then 0 else if 1 ≤ w then 1 else w ^ ς / ((1 - w) ^ ς + w ^ ς) := by
    rw [hmap_lim, cdf_map_propExpReplicate_weibull hς hγ hψ_star hc]
    ext w; rw [weibullInducedCDF_apply, hc_pow]; split_ifs <;> try rfl
    field_simp [hψ_star.ne']
  have hcont_cdf : ContinuousAt (cdf (P.map (fun ω ↦ propExpReplicate c (Y ω)))) u := by
    rw [hcdf_eq]; exact (continuous_weibullPseudoTrueCDF hς).continuousAt
  have hres := htd.tendsto_cdf_of_continuousAt hcont_cdf
  change Tendsto (fun n ↦ cdf (P.map (fun ω ↦ propExpReplicate (ψ_hat n ω) (Y ω))) u)
    atTop (𝓝 (cdf (P.map (fun ω ↦ propExpReplicate c (Y ω))) u)) at hres
  rwa [hcdf_eq] at hres

private theorem half_rpow_le_symm_sum {ς u : ℝ} (hς : 0 < ς) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 / 2 : ℝ) ^ ς ≤ (1 - u) ^ ς + u ^ ς := by
  have hu1' : 0 < 1 - u := by linarith [hu.2]
  by_cases h12 : u ≤ 1 / 2
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow (by norm_num) (by linarith) hς.le)
      (Real.rpow_nonneg hu.1.le ς)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hu1'.le ς)
      (Real.rpow_le_rpow (by norm_num) (by linarith) hς.le)

private theorem weibullPseudoTrue_mean_defect {ς γ ψ_star : ℝ} (hς : 0 < ς) (hγ : 0 < γ)
    (hψ : 0 < ψ_star) :
    2 * ((∫ y, negLogScore (propExpReplicate (weibullPseudoTrue ς ψ_star) y)
          ∂weibullPairMeasure ς γ ψ_star) - 1) =
      ∫ u in Ioo 0 1,
        (1 - 2 * u) * (u ^ (ς - 1) - (1 - u) ^ (ς - 1)) / ((1 - u) ^ ς + u ^ ς) := by
  let c := weibullPseudoTrue ς ψ_star
  have hc : 0 < c := by
    dsimp only [c]; rw [weibullPseudoTrue_apply]; exact Real.rpow_pos_of_pos hψ _
  have hc_pow := weibullPseudoTrue_rpow hς hψ
  let F : ℝ → ℝ := fun u ↦ u ^ ς / ((1 - u) ^ ς + u ^ ς)
  have hE : ∫ y, negLogScore (propExpReplicate c y) ∂weibullPairMeasure ς γ ψ_star =
      ∫ u in Ioo 0 1, F u / u := by
    rw [(integral_negLogScore_weibull_eq hς hγ hψ hc).1]
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hu1⟩ ↦ ?_
    rw [weibullInducedCDF_apply, hc_pow, ite_eq_right (not_le.mpr hu0),
      ite_eq_right (not_le.mpr hu1)]
    dsimp only [F]; field_simp [hψ.ne']
  have hF_int : IntegrableOn (fun u ↦ F u / u) (Ioo 0 1) := by
    have hmaj : IntegrableOn (fun u : ℝ ↦ (2 : ℝ) ^ ς * u ^ (ς - 1)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
    have hF_meas : AEStronglyMeasurable (fun u ↦ F u / u) (volume.restrict (Ioo 0 1)) := by
      have hu_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < u := fun _ h ↦ h.1
      have h1u_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < 1 - u := fun _ h ↦ by linarith [h.2]
      have hnum : ContinuousOn (fun u : ℝ ↦ u ^ ς) (Ioo 0 1) :=
        continuousOn_id.rpow_const fun u hu ↦ Or.inl (hu_pos u hu).ne'
      have h1u : ContinuousOn (fun u : ℝ ↦ (1 - u) ^ ς) (Ioo 0 1) :=
        (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦ Or.inl (h1u_pos u hu).ne'
      exact ((hnum.div (h1u.add hnum) fun u hu ↦ ne_of_gt (add_pos
        (Real.rpow_pos_of_pos (h1u_pos u hu) ς)
        (Real.rpow_pos_of_pos (hu_pos u hu) ς))).div continuousOn_id
        fun u hu ↦ (hu_pos u hu).ne').aestronglyMeasurable measurableSet_Ioo
    refine hmaj.mono' hF_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, hu1⟩
    have hu1' : 0 < 1 - u := by linarith
    have huς : 0 < u ^ ς := Real.rpow_pos_of_pos hu0 ς
    have hu1ς : 0 < (1 - u) ^ ς := Real.rpow_pos_of_pos hu1' ς
    rw [Real.norm_of_nonneg (by dsimp only [F]; positivity)]; dsimp only [F]
    rw [div_div, mul_comm ((1 - u) ^ ς + u ^ ς) u, ← div_div,
      show u ^ ς / u = u ^ (ς - 1) by rw [Real.rpow_sub hu0, Real.rpow_one],
      show 2 ^ ς * u ^ (ς - 1) = u ^ (ς - 1) / (1 / 2 : ℝ) ^ ς by
        rw [one_div, Real.inv_rpow (by norm_num), div_inv_eq_mul, mul_comm]]
    exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hu0 _).le
      (Real.rpow_pos_of_pos (by norm_num) ς) (half_rpow_le_symm_sum hς ⟨hu0, hu1⟩)
  have hF_refl : ∀ u ∈ Ioo (0 : ℝ) 1, F (1 - u) / (1 - u) = (1 - F u) / (1 - u) :=
    fun u ⟨hu0, hu1⟩ ↦ by
      have hu1' : 0 < 1 - u := by linarith
      have hd : (1 - u) ^ ς + u ^ ς ≠ 0 :=
        ne_of_gt (add_pos (Real.rpow_pos_of_pos hu1' ς) (Real.rpow_pos_of_pos hu0 ς))
      dsimp only [F]; rw [show 1 - (1 - u) = u by ring]; congr 1; field_simp [hd]; ring
  have hsymm : ∫ u in Ioo 0 1, F u / u = ∫ u in Ioo 0 1, (1 - F u) / (1 - u) :=
    (setIntegral_one_sub_Ioo fun u ↦ F u / u).trans
      (setIntegral_congr_fun measurableSet_Ioo hF_refl)
  have hF1_int : IntegrableOn (fun u ↦ (1 - F u) / (1 - u)) (Ioo 0 1) :=
    (integrableOn_one_sub_Ioo hF_int).congr_fun hF_refl measurableSet_Ioo
  have h2_eq : 2 * ((∫ u in Ioo 0 1, F u / u) - 1) =
      ((∫ u in Ioo 0 1, F u / u) + (∫ u in Ioo 0 1, (1 - F u) / (1 - u))) -
        ∫ _ in Ioo (0 : ℝ) 1, (2 : ℝ) := by
    rw [show ∫ _ in Ioo (0 : ℝ) 1, (2 : ℝ) = 2 by simp [Measure.real, Real.volume_Ioo], ← hsymm]
    ring
  have hF_add_int : IntegrableOn (fun u ↦ F u / u + (1 - F u) / (1 - u)) (Ioo 0 1) :=
    hF_int.add hF1_int
  have hadd_sub : (∫ u in Ioo 0 1, F u / u) + (∫ u in Ioo 0 1, (1 - F u) / (1 - u)) -
      ∫ _ in Ioo (0 : ℝ) 1, (2 : ℝ) =
      ∫ u in Ioo 0 1, (F u / u + (1 - F u) / (1 - u) - 2) := by
    rw [← integral_add hF_int hF1_int,
      ← integral_sub hF_add_int (integrableOn_const (hs := by simp [Real.volume_Ioo]))]
  change 2 * ((∫ y, negLogScore (propExpReplicate c y) ∂weibullPairMeasure ς γ ψ_star) - 1) = _
  rw [hE, h2_eq, hadd_sub]
  refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hu1⟩ ↦ ?_
  have hu1' : 0 < 1 - u := by linarith
  have hd : (1 - u) ^ ς + u ^ ς ≠ 0 :=
    ne_of_gt (add_pos (Real.rpow_pos_of_pos hu1' ς) (Real.rpow_pos_of_pos hu0 ς))
  dsimp only [F]
  rw [← rpow_sub_one_mul hu0, ← rpow_sub_one_mul hu1']
  field_simp [hu0.ne', hu1'.ne', hd]; ring

private theorem setIntegral_Ioo_pos_of_half {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hnn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f u) (hpos : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), 0 < f u) :
    0 < ∫ u in Ioo 0 1, f u := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hnn u hu) hf]
  refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) (1 / 2)) by
    rw [Real.volume_Ioo]; norm_num) (measure_mono fun u ⟨hu0, hu12⟩ ↦
      ⟨(hpos u ⟨hu0, hu12⟩).ne', hu0, by linarith⟩)

/-- For `0 < ς < 1`, the plug-in score expectation at `weibullPseudoTrue ς ψ_star` strictly
exceeds `1`; for `1 < ς`, it is strictly below `1`; thus it equals `1` iff `ς = 1`. -/
theorem integral_negLogScore_weibullPseudoTrue_eq_one_iff {ς γ ψ_star : ℝ} (hς : 0 < ς)
    (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    (ς < 1 → 1 < ∫ y, negLogScore (propExpReplicate (weibullPseudoTrue ς ψ_star) y)
      ∂weibullPairMeasure ς γ ψ_star) ∧
    (1 < ς → ∫ y, negLogScore (propExpReplicate (weibullPseudoTrue ς ψ_star) y)
      ∂weibullPairMeasure ς γ ψ_star < 1) ∧
    (∫ y, negLogScore (propExpReplicate (weibullPseudoTrue ς ψ_star) y)
      ∂weibullPairMeasure ς γ ψ_star = 1 ↔ ς = 1) := by
  let K : ℝ → ℝ := fun u ↦
    (1 - 2 * u) * (u ^ (ς - 1) - (1 - u) ^ (ς - 1)) / ((1 - u) ^ ς + u ^ ς)
  have hdef := weibullPseudoTrue_mean_defect hς hγ hψ
  have hK_int : IntegrableOn K (Ioo 0 1) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (ς - 1)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine ((h1.add (integrableOn_one_sub_Ioo h1)).const_mul (2 ^ ς)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, hu1⟩
    have hu1' : 0 < 1 - u := by linarith
    have hden_pos : 0 < (1 - u) ^ ς + u ^ ς :=
      add_pos (Real.rpow_pos_of_pos hu1' ς) (Real.rpow_pos_of_pos hu0 ς)
    dsimp only [K]; rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden_pos]
    have habs1 : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs2 : |u ^ (ς - 1) - (1 - u) ^ (ς - 1)| ≤ u ^ (ς - 1) + (1 - u) ^ (ς - 1) :=
      (abs_sub _ _).trans (by rw [abs_of_pos (Real.rpow_pos_of_pos hu0 _),
        abs_of_pos (Real.rpow_pos_of_pos hu1' _)])
    have hrhs : (2 : ℝ) ^ ς * (u ^ (ς - 1) + (1 - u) ^ (ς - 1)) =
        (u ^ (ς - 1) + (1 - u) ^ (ς - 1)) / (1 / 2 : ℝ) ^ ς := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    change |1 - 2 * u| * |u ^ (ς - 1) - (1 - u) ^ (ς - 1)| / ((1 - u) ^ ς + u ^ ς) ≤
      (2 : ℝ) ^ ς * (u ^ (ς - 1) + (1 - u) ^ (ς - 1))
    rw [hrhs]
    exact div_le_div₀ (by positivity [Real.rpow_pos_of_pos hu0 (ς - 1),
      Real.rpow_pos_of_pos hu1' (ς - 1)])
      ((mul_le_mul habs1 habs2 (abs_nonneg _) zero_le_one).trans (by linarith))
      (Real.rpow_pos_of_pos (by norm_num) ς) (half_rpow_le_symm_sum hς ⟨hu0, hu1⟩)
  have hlt1 : ς < 1 → 1 < ∫ y, negLogScore (propExpReplicate (weibullPseudoTrue ς ψ_star) y)
      ∂weibullPairMeasure ς γ ψ_star := fun hς1 ↦ by
    have hint_pos := setIntegral_Ioo_pos_of_half hK_int (fun u ⟨hu0, hu1⟩ ↦ by
      have hu1' : 0 < 1 - u := by linarith
      dsimp only [K]
      refine div_nonneg ?_ (add_pos (Real.rpow_pos_of_pos hu1' ς) (Real.rpow_pos_of_pos hu0 ς)).le
      rcases lt_trichotomy u (1 / 2) with h | rfl | h
      · exact mul_nonneg (by linarith) (sub_nonneg.mpr
          (Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith)))
      · simp
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr
          (Real.rpow_le_rpow_of_nonpos hu1' (by linarith) (by linarith))))
      fun u ⟨hu0, hu12⟩ ↦ by
        have hu1' : 0 < 1 - u := by linarith
        exact div_pos (mul_pos (by linarith) (sub_pos.mpr
          (Real.rpow_lt_rpow_of_neg hu0 (by linarith) (by linarith))))
          (add_pos (Real.rpow_pos_of_pos hu1' ς) (Real.rpow_pos_of_pos hu0 ς))
    linarith [hdef]
  have hgt1 : 1 < ς → ∫ y, negLogScore (propExpReplicate (weibullPseudoTrue ς ψ_star) y)
      ∂weibullPairMeasure ς γ ψ_star < 1 := fun hς1 ↦ by
    have hς1' : 0 ≤ ς - 1 := by linarith
    have hint_neg := setIntegral_Ioo_pos_of_half hK_int.neg (fun u ⟨hu0, hu1⟩ ↦ by
      have hu1' : 0 < 1 - u := by linarith
      have hden : 0 < (1 - u) ^ ς + u ^ ς :=
        add_pos (Real.rpow_pos_of_pos hu1' ς) (Real.rpow_pos_of_pos hu0 ς)
      refine neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ?_ hden.le)
      rcases lt_trichotomy u (1 / 2) with h | rfl | h
      · have hle := Real.rpow_le_rpow hu0.le (by linarith : u ≤ 1 - u) hς1'
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hle)
      · simp
      · have hle := Real.rpow_le_rpow hu1'.le (by linarith : 1 - u ≤ u) hς1'
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hle))
      fun u ⟨hu0, hu12⟩ ↦ by
        have hu1' : 0 < 1 - u := by linarith
        have hden : 0 < (1 - u) ^ ς + u ^ ς :=
          add_pos (Real.rpow_pos_of_pos hu1' ς) (Real.rpow_pos_of_pos hu0 ς)
        have hlt := Real.rpow_lt_rpow hu0.le (by linarith : u < 1 - u) (by linarith : 0 < ς - 1)
        exact neg_pos.mpr
          (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hlt)) hden)
    have hneg : ∫ u in Ioo 0 1, (-K) u = -∫ u in Ioo 0 1, K u := integral_neg K
    linarith [hdef, hneg]
  refine ⟨hlt1, hgt1, ⟨fun heq ↦ ?_, fun h1 ↦ ?_⟩⟩
  · rcases lt_trichotomy ς 1 with h | h | h
    · linarith [hlt1 h]
    · exact h
    · linarith [hgt1 h]
  · subst h1
    have h0 : ∫ u in Ioo 0 1, K u = 0 := by
      rw [setIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioo (fun u _ ↦ by simp [K]),
        integral_zero]
    rw [h0] at hdef; linarith [hdef]

/-- Leading closed-form term in the misspecified Weibull plug-in CDF display (`eqUMisspec`,
`inducedRepl20261115.tex:1157`), obtained by replacing `weibullPseudoTrue ς ψ_star` with
`ψ_star` modulo the `O(ς - 1)` remainder and used to plot `figHeatmap`. -/
noncomputable def weibullLiteralMisspecCDF (ς ψ_star u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if 1 ≤ u then 1
  else ψ_star ^ (1 - ς) * u ^ ς / ((1 - u) ^ ς + ψ_star ^ (1 - ς) * u ^ ς)

theorem weibullLiteralMisspecCDF_def (ς ψ_star : ℝ) :
    weibullLiteralMisspecCDF ς ψ_star = fun u ↦
      if u ≤ 0 then 0
      else if 1 ≤ u then 1
      else ψ_star ^ (1 - ς) * u ^ ς / ((1 - u) ^ ς + ψ_star ^ (1 - ς) * u ^ ς) := by rfl

@[simp]
theorem weibullLiteralMisspecCDF_apply (ς ψ_star u : ℝ) :
    weibullLiteralMisspecCDF ς ψ_star u =
      if u ≤ 0 then 0
      else if 1 ≤ u then 1
      else ψ_star ^ (1 - ς) * u ^ ς / ((1 - u) ^ ς + ψ_star ^ (1 - ς) * u ^ ς) := by rfl

/-- Uniform `O(ς - 1)` error bound justifying `eqUMisspec` (`inducedRepl20261115.tex:1157`):
for any `ψ_star > 0`, the true pseudo-true plug-in CDF and the leading closed-form display
`weibullLiteralMisspecCDF` differ uniformly over `γ > 0` and `u : ℝ` by at most `C * |ς - 1|`
near `ς = 1`. -/
theorem weibull_eqUMisspec_uniform_bound {ψ_star : ℝ} (hψ : 0 < ψ_star) :
    ∃ C > 0, ∀ᶠ ς in 𝓝 (1 : ℝ), ∀ γ > 0, ∀ u : ℝ,
      |cdf ((weibullPairMeasure ς γ ψ_star).map (propExpReplicate (weibullPseudoTrue ς ψ_star))) u -
        weibullLiteralMisspecCDF ς ψ_star u| ≤ C * |ς - 1| := by
  have hderiv : HasDerivAt (fun ς : ℝ ↦ ψ_star ^ (1 - ς)) (-Real.log ψ_star) 1 := by
    have hexp : HasDerivAt (fun ς : ℝ ↦ Real.exp (Real.log ψ_star * (1 - ς)))
        (-Real.log ψ_star) 1 := by
      have hlin : HasDerivAt (fun ς : ℝ ↦ Real.log ψ_star * (1 - ς)) (-Real.log ψ_star) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)).const_mul (Real.log ψ_star)
      simpa using hlin.exp
    refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ς ↦ ?_)
    exact Real.rpow_def_of_pos hψ (1 - ς)
  have hbigO : (fun ς : ℝ ↦ ψ_star ^ (1 - ς) - 1) =O[𝓝 (1 : ℝ)] (fun ς ↦ ς - 1) := by
    simpa [sub_self, Real.rpow_zero] using hderiv.isBigO_sub
  obtain ⟨c, hc⟩ := hbigO.bound
  refine ⟨max c 1, lt_of_lt_of_le zero_lt_one (le_max_right c 1), ?_⟩
  filter_upwards [Ioi_mem_nhds zero_lt_one, hc] with ς (hς : 0 < ς) hς_err γ hγ u
  have hc_pos : 0 < weibullPseudoTrue ς ψ_star := by
    rw [weibullPseudoTrue_apply]; exact Real.rpow_pos_of_pos hψ _
  rw [cdf_map_propExpReplicate_weibull hς hγ hψ hc_pos, weibullInducedCDF_apply,
    weibullLiteralMisspecCDF_apply]
  have hC_nn : 0 ≤ max c 1 * |ς - 1| :=
    mul_nonneg (le_trans zero_le_one (le_max_right c 1)) (abs_nonneg _)
  by_cases hu0 : u ≤ 0
  · simp [hu0, hC_nn]
  · push Not at hu0
    by_cases hu1 : 1 ≤ u
    · simp [not_le.mpr hu0, hu1, hC_nn]
    · push Not at hu1
      simp only [not_le.mpr hu0, not_le.mpr hu1, ↓reduceIte, weibullPseudoTrue_rpow hς hψ]
      have hu1' : 0 < 1 - u := by linarith
      set a : ℝ := u ^ ς
      set b : ℝ := ψ_star ^ (1 - ς) * u ^ ς
      set k : ℝ := (1 - u) ^ ς
      have ha_pos : 0 < a := Real.rpow_pos_of_pos hu0 ς
      have hk_pos : 0 < k := Real.rpow_pos_of_pos hu1' ς
      have hb_pos : 0 < b := mul_pos (Real.rpow_pos_of_pos hψ _) ha_pos
      have htrue_eq : ψ_star * a / (ψ_star * k + ψ_star * a) = a / (k + a) := by
        have : ψ_star * k + ψ_star * a = ψ_star * (k + a) := by ring
        rw [this, mul_div_mul_left _ _ hψ.ne']
      rw [htrue_eq, show a / (k + a) - b / (k + b) = k * (a - b) / ((k + a) * (k + b)) by
        field_simp [(add_pos hk_pos ha_pos).ne', (add_pos hk_pos hb_pos).ne']; ring]
      rw [abs_div, abs_mul, abs_of_pos hk_pos, abs_of_pos (mul_pos (add_pos hk_pos ha_pos)
        (add_pos hk_pos hb_pos))]
      have hden_ge : a * k ≤ (k + a) * (k + b) := by
        have hnonneg : 0 ≤ k * k + k * b + a * b := by positivity
        linarith
      have hstep1 : k * |a - b| / ((k + a) * (k + b)) ≤ k * |a - b| / (a * k) :=
        div_le_div_of_nonneg_left (mul_nonneg hk_pos.le (abs_nonneg _)) (mul_pos ha_pos hk_pos)
          hden_ge
      have hstep2 : k * |a - b| / (a * k) = |ψ_star ^ (1 - ς) - 1| := by
        have hab : a - b = a * (1 - ψ_star ^ (1 - ς)) := by dsimp only [a, b]; ring
        rw [hab, abs_mul, abs_of_pos ha_pos, show k * (a * |1 - ψ_star ^ (1 - ς)|) =
          (a * k) * |1 - ψ_star ^ (1 - ς)| by ring, mul_div_cancel_left₀ _
          (mul_pos ha_pos hk_pos).ne', abs_sub_comm]
      have hς_abs : |ψ_star ^ (1 - ς) - 1| ≤ c * |ς - 1| := by
        simpa [Real.norm_eq_abs] using hς_err
      have hc_le : c * |ς - 1| ≤ max c 1 * |ς - 1| :=
        mul_le_mul_of_nonneg_right (le_max_left c 1) (abs_nonneg _)
      exact hstep1.trans (hstep2.trans_le (hς_abs.trans hc_le))

/-- Uniform `Asymptotics.IsBigO` formulation of `eqUMisspec` (`inducedRepl20261115.tex:1157`):
the supremum over `u : ℝ` of the difference between the true pseudo-true plug-in CDF and
`weibullLiteralMisspecCDF` is `O(ς - 1)` as `ς → 1`. -/
theorem weibull_eqUMisspec_uniform_bigO {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    (fun ς ↦ ⨆ u : ℝ,
      |cdf ((weibullPairMeasure ς γ ψ_star).map (propExpReplicate (weibullPseudoTrue ς ψ_star))) u -
        weibullLiteralMisspecCDF ς ψ_star u|) =O[𝓝 (1 : ℝ)] (fun ς ↦ ς - 1) := by
  obtain ⟨C, hC_pos, hbound⟩ := weibull_eqUMisspec_uniform_bound hψ
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hbound] with ς hς
  have hle : ∀ u : ℝ,
      |cdf ((weibullPairMeasure ς γ ψ_star).map (propExpReplicate (weibullPseudoTrue ς ψ_star))) u -
        weibullLiteralMisspecCDF ς ψ_star u| ≤ C * |ς - 1| := fun u ↦ hς γ hγ u
  have hsup_le : (⨆ u : ℝ,
      |cdf ((weibullPairMeasure ς γ ψ_star).map (propExpReplicate (weibullPseudoTrue ς ψ_star))) u -
        weibullLiteralMisspecCDF ς ψ_star u|) ≤ C * |ς - 1| := ciSup_le hle
  have hsup_nn : 0 ≤ ⨆ u : ℝ,
      |cdf ((weibullPairMeasure ς γ ψ_star).map (propExpReplicate (weibullPseudoTrue ς ψ_star))) u -
        weibullLiteralMisspecCDF ς ψ_star u| :=
    le_ciSup_of_le ⟨C * |ς - 1|, Set.forall_mem_range.mpr hle⟩ 0 (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn]
  simpa [Real.norm_eq_abs] using hsup_le

/-- Counterexample showing why omitting the `+ O(ς - 1)` remainder in `eqUMisspec`
(`inducedRepl20261115.tex:1157`) breaks exact equality on `weibullPairMeasure 2 1 4`:
`weibullPseudoTrue 2 4 = 2 ≠ 4`, and at `u = 1 / 2` the true limiting plug-in CDF equals `1 / 2`,
whereas the leading term `weibullLiteralMisspecCDF 2 4 (1 / 2)` equals `1 / 5`. -/
theorem weibull_literal_eqUMisspec_cdf_counterexample :
    weibullPseudoTrue 2 4 = 2 ∧
    weibullPseudoTrue 2 4 ≠ 4 ∧
    cdf ((weibullPairMeasure 2 1 4).map (propExpReplicate (weibullPseudoTrue 2 4))) (1 / 2) =
      1 / 2 ∧
    weibullLiteralMisspecCDF 2 4 (1 / 2) = 1 / 5 ∧
    cdf ((weibullPairMeasure 2 1 4).map (propExpReplicate (weibullPseudoTrue 2 4))) (1 / 2) ≠
      weibullLiteralMisspecCDF 2 4 (1 / 2) := by
  have hpt : weibullPseudoTrue 2 4 = 2 := by
    rw [weibullPseudoTrue_apply, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hcdf : cdf ((weibullPairMeasure 2 1 4).map
      (propExpReplicate (weibullPseudoTrue 2 4))) (1 / 2) = 1 / 2 := by
    rw [hpt, cdf_map_propExpReplicate_weibull zero_lt_two zero_lt_one (by norm_num) zero_lt_two,
      weibullInducedCDF_apply]; norm_num
  have hlit : weibullLiteralMisspecCDF 2 4 (1 / 2) = 1 / 5 := by
    rw [weibullLiteralMisspecCDF_apply, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  exact ⟨hpt, by linarith, hcdf, hlit, by linarith⟩

/-- Counterexample showing why omitting `+ O(ς - 1)` in `eqUMisspec`
(`inducedRepl20261115.tex:1157`) breaks the unit-score iff `ς = 1` property: at shape
`ς = 2 ≠ 1`, there exists `ψ_star > 0` for which the leading display
`weibullLiteralMisspecCDF 2 ψ_star` has unit negative-log score expectation `1`, whereas for the
exact plug-in CDF unit expectation holds iff `ς = 1`
(`integral_negLogScore_weibullPseudoTrue_eq_one_iff`). -/
theorem weibull_literal_eqUMisspec_mean_counterexample :
    ∃ ψ_star > 0, (2 : ℝ) ≠ 1 ∧
      ∫ u in Ioo 0 1, weibullLiteralMisspecCDF 2 ψ_star u / u = 1 := by
  obtain ⟨c, ⟨hc_pos, hc_eq⟩, _⟩ :=
    existsUnique_integral_negLogScore_weibull_eq_one (ς := 2) (γ := 1) (ψ_star := 1)
      zero_lt_two zero_lt_one zero_lt_one
  rw [(integral_negLogScore_weibull_eq zero_lt_two zero_lt_one zero_lt_one hc_pos).1] at hc_eq
  refine ⟨c ^ 2, sq_pos_of_pos hc_pos, by norm_num, ?_⟩
  have heq_int : ∫ u in Ioo (0 : ℝ) 1, weibullLiteralMisspecCDF 2 (c ^ 2) u / u =
      ∫ u in Ioo (0 : ℝ) 1, weibullInducedCDF 2 1 c u / u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hu1⟩ ↦ ?_
    simp only [weibullLiteralMisspecCDF_apply, weibullInducedCDF_apply,
      not_le.mpr hu0, not_le.mpr hu1, ite_false,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
    have hc2 : c ^ 2 ≠ 0 := (sq_pos_of_pos hc_pos).ne'
    have hden : c ^ 2 * (1 - u) ^ 2 + u ^ 2 ≠ 0 := ne_of_gt (by positivity)
    rw [div_div, div_div]; field_simp [hc2, hden]
  exact heq_int.trans hc_eq

end Papers.arxiv_2603_27718
