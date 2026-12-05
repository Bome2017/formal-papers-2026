module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.PlanarStripFourierIntegrability
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Strip Exit Measures (`j = 0, 2, 3`), Smooth/Jump Densities, and `\label{doubleintegral}`

Proves the exponential-convolution identities for `planarStripLowerExitMeasure L c lam x y j₀`
(`j₀ = 0, 2`), decomposes them into an `L¹`-smooth part (via `stripFourierU0Smooth` /
`stripFourierU2Smooth`) plus an explicit one-sided exponential jump at `z = x`, establishes full
Radon–Nikodym density recovery `planarStripLowerExitMeasure_{zero,two}_eq_withDensity`, and proves
`\label{doubleintegral}` (`L625`) and `IsPlanarOrthogonalProcess` transfers for `j = 0, 2, 3`.

## Main declarations

* `planarStripLowerExitMeasure_zero_eq_conv`, `planarStripLowerExitMeasure_two_eq_conv`,
  `stripFourierU0Smooth`, `stripFourierU2Smooth`, `stripLowerSmoothDensity0`,
  `stripLowerSmoothDensity2`, `stripLowerDensity0`, `stripLowerDensity2`.
* `integrable_stripFourierU0Smooth_alpha`, `integrable_stripFourierU2Smooth_alpha`,
  `integrable_cexp_mul_stripFourierU0Smooth`, `integrable_cexp_mul_stripFourierU2Smooth`.
* `planarStripLowerExitMeasure_zero_eq_withDensity`,
  `planarStripLowerExitMeasure_two_eq_withDensity`,
  `integrable_stripLowerDensity0`, `integrable_stripLowerDensity2`.
* `planarStripLowerExitMeasure_zero_real_apply_eq_integral`,
  `planarStripLowerExitMeasure_two_real_apply_eq_integral`,
  `planarStripLowerExitMeasure_three_real_apply_eq_integral`,
  `planarStripLowerProb_zero_eq_integral_density`,
  `planarStripLowerProb_two_eq_integral_density`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_integral_density_zero`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_integral_density_two`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_integral_density_three`.

## Source correspondence

Formalizes Section 4 (`L482–499`, `L552–561`, `L571`, `L625`) of `arXiv:2605.05430`:
* Exponential convolution representations: `planarStripLowerExitMeasure_zero_eq_conv`,
  `planarStripLowerExitMeasure_two_eq_conv`.
* Smooth + exponential jump densities: `stripLowerDensity0`, `stripLowerDensity2`,
  `planarStripLowerExitMeasure_zero_eq_withDensity`,
  `planarStripLowerExitMeasure_two_eq_withDensity`.
* `\label{doubleintegral}` (`L625`): `planarStripLowerProb_zero_eq_integral_density`,
  `planarStripLowerProb_two_eq_integral_density`, and transferred exit-law densities.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Convolution Identities and Shifted Exponential Densities -/

section StripDensities02AndConvolution

private lemma smul_conv (r : ℝ≥0∞) (μ ν : Measure ℝ) [SFinite ν] :
    (r • μ).conv ν = r • (μ.conv ν) := by
  simp only [Measure.conv, Measure.prod_smul_left]
  exact Measure.map_smul r (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2).aemeasurable

private lemma charFun_half_add {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (t : ℝ) :
    charFun ((1 / 2 : ℝ≥0∞) • (μ + ν)) t = (2 : ℂ)⁻¹ * (charFun μ t + charFun ν t) := by
  have hcont : Continuous fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) := by fun_prop
  have hbm : ∀ w : ℝ, ‖Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)‖ ≤ 1 := fun w ↦ by
    have hre : ((t : ℂ) * (w : ℂ) * Complex.I).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint1 : Integrable (fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)) μ :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbm)
  have hint2 : Integrable (fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)) ν :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbm)
  rw [charFun_apply_real, integral_smul_measure, integral_add_measure hint1 hint2,
    charFun_apply_real, charFun_apply_real, Complex.real_smul]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.ofReal_inv,
    Complex.ofReal_ofNat]

private lemma charFun_map_neg (μ : Measure ℝ) (t : ℝ) :
    charFun (μ.map Neg.neg) t = charFun μ (-t) := by
  have hcont : Continuous fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) := by fun_prop
  rw [charFun_apply_real, integral_map measurable_neg.aemeasurable hcont.aestronglyMeasurable,
    charFun_apply_real]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; congr 1; push_cast; ring

private lemma charFun_expMeasure_neg {a : ℝ} (ha : 0 < a) (t : ℝ) :
    charFun ((ProbabilityTheory.expMeasure a).map Neg.neg) t =
      (a : ℂ) / ((a : ℂ) + Complex.I * t) := by
  rw [charFun_map_neg, TauCeti.Probability.charFun_expMeasure ha (-t)]
  congr 1; push_cast; ring

/-- Convolution representation for `j₀ = 0`:
`u₀(x, y; ·) = ((1/2) (u₁(x, y; ·) + u₃(x, y; ·))) * Exp(λ / c)`. -/
theorem planarStripLowerExitMeasure_zero_eq_conv {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerExitMeasure L c lam x y 0 =
      ((1 / 2 : ℝ≥0∞) •
        (planarStripLowerExitMeasure L c lam x y 1 +
          planarStripLowerExitMeasure L c lam x y 3)).conv
        (ProbabilityTheory.expMeasure (lam / c)) := by
  have ha : 0 < lam / c := div_pos hlam hc
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam / c)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure ha
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (planarStripLowerExitMeasure L c lam x y 1 +
        planarStripLowerExitMeasure L c lam x y 3)) :=
    ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_conv, charFun_half_add, TauCeti.Probability.charFun_expMeasure ha t,
    charFun_planarStripLowerExitMeasure, charFun_planarStripLowerExitMeasure,
    charFun_planarStripLowerExitMeasure, planarStripLowerCharFun_zero_eq hL hc hlam (-t) hy]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd : (lam : ℂ) + Complex.I * c * (-t : ℝ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hd2 : ((lam / c : ℝ) : ℂ) - Complex.I * t ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
    exact hre.elim hlam.ne' hc.ne'
  push_cast; field_simp [hc', hd, hd2]; ring

/-- Convolution representation for `j₀ = 2`:
`u₂(x, y; ·) = ((1/2) (u₁(x, y; ·) + u₃(x, y; ·))) * (-Exp(λ / c))`. -/
theorem planarStripLowerExitMeasure_two_eq_conv {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerExitMeasure L c lam x y 2 =
      ((1 / 2 : ℝ≥0∞) •
        (planarStripLowerExitMeasure L c lam x y 1 +
          planarStripLowerExitMeasure L c lam x y 3)).conv
        ((ProbabilityTheory.expMeasure (lam / c)).map Neg.neg) := by
  have ha : 0 < lam / c := div_pos hlam hc
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam / c)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure ha
  have : IsFiniteMeasure ((ProbabilityTheory.expMeasure (lam / c)).map Neg.neg) := inferInstance
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (planarStripLowerExitMeasure L c lam x y 1 +
        planarStripLowerExitMeasure L c lam x y 3)) :=
    ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_conv, charFun_half_add, charFun_expMeasure_neg ha t,
    charFun_planarStripLowerExitMeasure, charFun_planarStripLowerExitMeasure,
    charFun_planarStripLowerExitMeasure, planarStripLowerCharFun_two_eq hL hc hlam (-t) hy]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd : (lam : ℂ) - Complex.I * c * (-t : ℝ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hd2 : ((lam / c : ℝ) : ℂ) + Complex.I * t ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
    exact hre.elim hlam.ne' hc.ne'
  push_cast; field_simp [hc', hd, hd2]; ring

private lemma setLIntegral_preimage_of_measurePreserving (e : ℝ ≃ᵐ ℝ)
    (hmp : MeasurePreserving e volume volume) (f : ℝ → ℝ≥0∞) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ t in e ⁻¹' B, f t ∂volume = ∫⁻ z in B, f (e.symm z) ∂volume := by
  rw [← lintegral_indicator (e.measurable hB), ← lintegral_indicator hB]
  have hcomp : ∫⁻ z : ℝ, B.indicator (fun z ↦ f (e.symm z)) z ∂volume =
      ∫⁻ t : ℝ, B.indicator (fun z ↦ f (e.symm z)) (e t) ∂volume :=
    (hmp.lintegral_comp_emb e.measurableEmbedding (B.indicator fun z ↦ f (e.symm z))).symm
  rw [hcomp]
  refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  by_cases ht : t ∈ e ⁻¹' B
  · have hmem : e t ∈ B := ht
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem, e.symm_apply_apply]
  · have hmem : e t ∉ B := ht
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hmem]

private lemma expMeasure_map_add_left (a x : ℝ) :
    (ProbabilityTheory.expMeasure a).map (x + ·) =
      volume.withDensity (fun z ↦
        ENNReal.ofReal (if x < z then a * Real.exp (-(a * (z - x))) else 0)) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft x
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_left volume x
  ext B hB
  rw [show (fun t : ℝ ↦ x + t) = (e : ℝ → ℝ) from rfl,
    Measure.map_apply e.measurable hB, TauCeti.Probability.expMeasure_eq_withDensity,
    withDensity_apply _ (e.measurable hB), withDensity_apply _ hB,
    setLIntegral_preimage_of_measurePreserving e hmp (ProbabilityTheory.exponentialPDF a) hB]
  refine lintegral_congr_ae ?_
  have hnull : ({x} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton x)
  filter_upwards [ae_restrict_of_ae hnull] with z hz
  have hne : z ≠ x := by simpa using hz
  have hsymm : e.symm z = z - x := by simp [e, sub_eq_add_neg, add_comm]
  rw [hsymm, ProbabilityTheory.exponentialPDF_eq]
  have hiff : 0 ≤ z - x ↔ x < z :=
    ⟨fun h ↦ lt_of_le_of_ne (by linarith) hne.symm, fun h ↦ by linarith⟩
  simp only [hiff]

private lemma expMeasure_map_neg_map_add_left (a x : ℝ) :
    ((ProbabilityTheory.expMeasure a).map Neg.neg).map (x + ·) =
      volume.withDensity (fun z ↦
        ENNReal.ofReal (if z < x then a * Real.exp (-(a * (x - z))) else 0)) := by
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft x)
  have hmp : MeasurePreserving e volume volume := by
    change MeasurePreserving (fun t : ℝ ↦ x + -t) volume volume
    exact (measurePreserving_add_left volume x).comp
      ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  rw [Measure.map_map (by fun_prop : Measurable fun t : ℝ ↦ x + t) measurable_neg]
  ext B hB
  rw [show (fun t : ℝ ↦ x + t) ∘ Neg.neg = (e : ℝ → ℝ) from rfl,
    Measure.map_apply e.measurable hB, TauCeti.Probability.expMeasure_eq_withDensity,
    withDensity_apply _ (e.measurable hB), withDensity_apply _ hB,
    setLIntegral_preimage_of_measurePreserving e hmp (ProbabilityTheory.exponentialPDF a) hB]
  refine lintegral_congr_ae ?_
  have hnull : ({x} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton x)
  filter_upwards [ae_restrict_of_ae hnull] with z hz
  have hne : z ≠ x := by simpa using hz
  have hsymm : e.symm z = x - z := by simp [e, sub_eq_add_neg, add_comm]
  rw [hsymm, ProbabilityTheory.exponentialPDF_eq]
  have hiff : 0 ≤ x - z ↔ z < x :=
    ⟨fun h ↦ lt_of_le_of_ne (by linarith) hne, fun h ↦ by linarith⟩
  simp only [hiff]

end StripDensities02AndConvolution

/-! ### 2. Smooth Components `ũ₀,smooth`, `ũ₂,smooth`, Densities, and `\label{doubleintegral}` -/

section StripSmoothAndJumpDensities

/-- `L¹(ℝ)` smooth part of `ũ₀(α, y; z)` after isolating the exponential singular convolution
`(λ / (2(λ + i c α))) exp(-λ y / c + i α z)`. -/
@[expose] noncomputable def stripFourierU0Smooth (L c lam α y z : ℝ) : ℂ :=
  (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) *
    (stripFourierU1 L c lam α y z +
      ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) * stripFourierU3Cont L c lam α y z)

theorem stripFourierU0Smooth_def (L c lam α y z : ℝ) :
    stripFourierU0Smooth L c lam α y z =
      (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) *
        (stripFourierU1 L c lam α y z +
          ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) * stripFourierU3Cont L c lam α y z) := rfl

/-- `L¹(ℝ)` smooth part of `ũ₂(α, y; z)` after isolating the exponential singular convolution
`(λ / (2(λ - i c α))) exp(-λ y / c + i α z)`. -/
@[expose] noncomputable def stripFourierU2Smooth (L c lam α y z : ℝ) : ℂ :=
  (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) *
    (stripFourierU1 L c lam α y z +
      ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) * stripFourierU3Cont L c lam α y z)

theorem stripFourierU2Smooth_def (L c lam α y z : ℝ) :
    stripFourierU2Smooth L c lam α y z =
      (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) *
        (stripFourierU1 L c lam α y z +
          ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) * stripFourierU3Cont L c lam α y z) := rfl

theorem stripFourierU0_eq_smooth_add_singular {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (L α : ℝ) {y : ℝ} (hy0 : 0 < y) (z : ℝ) :
    stripFourierU0 L c lam α y z =
      stripFourierU0Smooth L c lam α y z +
        (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) *
          Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z) := by
  rw [stripFourierU0_def, stripFourierU0Smooth_def,
    stripFourierU3_eq_singular_add_cont hc hlam L α hy0 z]
  ring

theorem stripFourierU2_eq_smooth_add_singular {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (L α : ℝ) {y : ℝ} (hy0 : 0 < y) (z : ℝ) :
    stripFourierU2 L c lam α y z =
      stripFourierU2Smooth L c lam α y z +
        (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) *
          Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z) := by
  rw [stripFourierU2_def, stripFourierU2Smooth_def,
    stripFourierU3_eq_singular_add_cont hc hlam L α hy0 z]
  ring

theorem stripFourierU0Smooth_neg (L c lam α y z : ℝ) :
    stripFourierU0Smooth L c lam (-α) y z = star (stripFourierU0Smooth L c lam α y z) := by
  rw [stripFourierU0Smooth_def, stripFourierU0Smooth_def, star_mul, star_add, star_mul,
    ← stripFourierU1_neg, ← stripFourierU3Cont_neg]
  have hre : star (((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ)) =
      ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hre, mul_comm (stripFourierU3Cont L c lam (-α) y z),
    mul_comm (stripFourierU1 L c lam (-α) y z + _)]
  congr 1
  simp only [Complex.star_def, map_div₀, map_mul, map_add, Complex.conj_ofReal, Complex.conj_ofNat,
    Complex.conj_I, Complex.ofReal_neg]
  ring_nf

theorem stripFourierU2Smooth_neg (L c lam α y z : ℝ) :
    stripFourierU2Smooth L c lam (-α) y z = star (stripFourierU2Smooth L c lam α y z) := by
  rw [stripFourierU2Smooth_def, stripFourierU2Smooth_def, star_mul, star_add, star_mul,
    ← stripFourierU1_neg, ← stripFourierU3Cont_neg]
  have hre : star (((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ)) =
      ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hre, mul_comm (stripFourierU3Cont L c lam (-α) y z),
    mul_comm (stripFourierU1 L c lam (-α) y z + _)]
  congr 1
  simp only [Complex.star_def, map_div₀, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_ofNat,
    Complex.conj_I, Complex.ofReal_neg]
  ring_nf

private lemma norm_expFactor_plus_le {c lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    ‖(lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α))‖ ≤ 1 / 2 := by
  have hden_norm : lam ≤ ‖(lam : ℂ) + Complex.I * c * α‖ := by
    have hsq : lam ^ 2 ≤ ‖(lam : ℂ) + Complex.I * c * α‖ ^ 2 := by
      rw [Complex.sq_norm]
      have hre : ((lam : ℂ) + Complex.I * c * α).re = lam := by simp
      have him : ((lam : ℂ) + Complex.I * c * α).im = c * α := by simp
      rw [Complex.normSq_apply, hre, him]
      nlinarith [sq_nonneg (c * α)]
    nlinarith [norm_nonneg ((lam : ℂ) + Complex.I * c * α), hlam]
  have hpos : 0 < ‖(lam : ℂ) + Complex.I * c * α‖ := hlam.trans_le hden_norm
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam, norm_mul,
    Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  nlinarith

private lemma norm_expFactor_minus_le {c lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    ‖(lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α))‖ ≤ 1 / 2 := by
  have hden_norm : lam ≤ ‖(lam : ℂ) - Complex.I * c * α‖ := by
    have hsq : lam ^ 2 ≤ ‖(lam : ℂ) - Complex.I * c * α‖ ^ 2 := by
      rw [Complex.sq_norm]
      have hre : ((lam : ℂ) - Complex.I * c * α).re = lam := by simp
      have him : ((lam : ℂ) - Complex.I * c * α).im = -(c * α) := by simp
      rw [Complex.normSq_apply, hre, him]
      nlinarith [sq_nonneg (c * α)]
    nlinarith [norm_nonneg ((lam : ℂ) - Complex.I * c * α), hlam]
  have hpos : 0 < ‖(lam : ℂ) - Complex.I * c * α‖ := hlam.trans_le hden_norm
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam, norm_mul,
    Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  nlinarith

private lemma continuous_expFactor_plus {c lam : ℝ} (hlam : 0 < lam) :
    Continuous fun α : ℝ ↦ (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) := by
  refine continuous_const.div (continuous_const.mul (by fun_prop)) fun α h ↦ ?_
  have hne : (lam : ℂ) + Complex.I * c * α ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith
  exact (mul_ne_zero two_ne_zero hne) h

private lemma continuous_expFactor_minus {c lam : ℝ} (hlam : 0 < lam) :
    Continuous fun α : ℝ ↦ (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) := by
  refine continuous_const.div (continuous_const.mul (by fun_prop)) fun α h ↦ ?_
  have hne : (lam : ℂ) - Complex.I * c * α ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith
  exact (mul_ne_zero two_ne_zero hne) h

theorem continuous_stripFourierU0Smooth_alpha {L c lam y : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Continuous fun α : ℝ ↦ stripFourierU0Smooth L c lam α y z := by
  simp_rw [stripFourierU0Smooth_def]
  exact (continuous_expFactor_plus hlam).mul
    ((continuous_stripFourierU1_alpha hL hc hlam hy z).add
      (continuous_const.mul (continuous_stripFourierU3Cont_alpha hL hc hlam hy z)))

theorem continuous_stripFourierU2Smooth_alpha {L c lam y : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Continuous fun α : ℝ ↦ stripFourierU2Smooth L c lam α y z := by
  simp_rw [stripFourierU2Smooth_def]
  exact (continuous_expFactor_minus hlam).mul
    ((continuous_stripFourierU1_alpha hL hc hlam hy z).add
      (continuous_const.mul (continuous_stripFourierU3Cont_alpha hL hc hlam hy z)))

theorem integrable_stripFourierU0Smooth_alpha {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    Integrable (fun α : ℝ ↦ stripFourierU0Smooth L c lam α y z) volume := by
  have hL : 0 < L := hy0.trans_le hyL
  have hm : AEStronglyMeasurable (fun α : ℝ ↦ stripFourierU0Smooth L c lam α y z) volume :=
    (continuous_stripFourierU0Smooth_alpha hL hc hlam ⟨hy0.le, hyL⟩ z).aestronglyMeasurable
  have hsum : Integrable (fun α : ℝ ↦ stripFourierU1 L c lam α y z +
      ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) * stripFourierU3Cont L c lam α y z) volume :=
    (integrable_stripFourierU1_alpha hL hc hlam ⟨hy0.le, hyL⟩ z).add
      ((integrable_stripFourierU3Cont_alpha hc hlam hy0 hyL z).const_mul _)
  refine hsum.norm.const_mul (1 / 2) |>.mono hm (Eventually.of_forall fun α ↦ ?_)
  rw [stripFourierU0Smooth_def, norm_mul, Real.norm_of_nonneg (mul_nonneg (by positivity)
    (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (norm_expFactor_plus_le hlam α) (norm_nonneg _)

theorem integrable_stripFourierU2Smooth_alpha {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    Integrable (fun α : ℝ ↦ stripFourierU2Smooth L c lam α y z) volume := by
  have hL : 0 < L := hy0.trans_le hyL
  have hm : AEStronglyMeasurable (fun α : ℝ ↦ stripFourierU2Smooth L c lam α y z) volume :=
    (continuous_stripFourierU2Smooth_alpha hL hc hlam ⟨hy0.le, hyL⟩ z).aestronglyMeasurable
  have hsum : Integrable (fun α : ℝ ↦ stripFourierU1 L c lam α y z +
      ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) * stripFourierU3Cont L c lam α y z) volume :=
    (integrable_stripFourierU1_alpha hL hc hlam ⟨hy0.le, hyL⟩ z).add
      ((integrable_stripFourierU3Cont_alpha hc hlam hy0 hyL z).const_mul _)
  refine hsum.norm.const_mul (1 / 2) |>.mono hm (Eventually.of_forall fun α ↦ ?_)
  rw [stripFourierU2Smooth_def, norm_mul, Real.norm_of_nonneg (mul_nonneg (by positivity)
    (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (norm_expFactor_minus_le hlam α) (norm_nonneg _)

theorem integrable_cexp_mul_stripFourierU0Smooth {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    Integrable (fun α : ℝ ↦
      Complex.exp (-Complex.I * α * x) * stripFourierU0Smooth L c lam α y z) volume := by
  have hL : 0 < L := hy0.trans_le hyL
  have hm : AEStronglyMeasurable (fun α : ℝ ↦
      Complex.exp (-Complex.I * α * x) * stripFourierU0Smooth L c lam α y z) volume :=
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU0Smooth_alpha hL hc hlam ⟨hy0.le, hyL⟩ z)).aestronglyMeasurable
  refine (integrable_stripFourierU0Smooth_alpha hc hlam hy0 hyL z).mono hm
    (Eventually.of_forall fun α ↦ ?_)
  have hnorm_exp : ‖Complex.exp (-Complex.I * α * x)‖ = 1 := by
    have hre : (-Complex.I * (α : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [norm_mul, hnorm_exp, one_mul]

theorem integrable_cexp_mul_stripFourierU2Smooth {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    Integrable (fun α : ℝ ↦
      Complex.exp (-Complex.I * α * x) * stripFourierU2Smooth L c lam α y z) volume := by
  have hL : 0 < L := hy0.trans_le hyL
  have hm : AEStronglyMeasurable (fun α : ℝ ↦
      Complex.exp (-Complex.I * α * x) * stripFourierU2Smooth L c lam α y z) volume :=
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU2Smooth_alpha hL hc hlam ⟨hy0.le, hyL⟩ z)).aestronglyMeasurable
  refine (integrable_stripFourierU2Smooth_alpha hc hlam hy0 hyL z).mono hm
    (Eventually.of_forall fun α ↦ ?_)
  have hnorm_exp : ‖Complex.exp (-Complex.I * α * x)‖ = 1 := by
    have hre : (-Complex.I * (α : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [norm_mul, hnorm_exp, one_mul]

/-- Smooth inverse-Fourier density component for initial rightward motion `d₀`. -/
@[expose] noncomputable def stripLowerSmoothDensity0 (L c lam x y z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * stripFourierU0Smooth L c lam α y z).re

theorem stripLowerSmoothDensity0_def (L c lam x y z : ℝ) :
    stripLowerSmoothDensity0 L c lam x y z =
      (2 * Real.pi)⁻¹ *
        (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * stripFourierU0Smooth L c lam α y z).re := rfl

/-- Smooth inverse-Fourier density component for initial leftward motion `d₂`. -/
@[expose] noncomputable def stripLowerSmoothDensity2 (L c lam x y z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * stripFourierU2Smooth L c lam α y z).re

theorem stripLowerSmoothDensity2_def (L c lam x y z : ℝ) :
    stripLowerSmoothDensity2 L c lam x y z =
      (2 * Real.pi)⁻¹ *
        (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * stripFourierU2Smooth L c lam α y z).re := rfl

/-- Exact Radon–Nikodym exit-point density `u₀(x, y; z)` (`\label{smville}` for `j = 0`): smooth
inverse-Fourier density plus exponential rightward jump for `x < z`. -/
@[expose] noncomputable def stripLowerDensity0 (L c lam x y z : ℝ) : ℝ :=
  stripLowerSmoothDensity0 L c lam x y z +
    if x < z then (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (z - x)) else 0

theorem stripLowerDensity0_def (L c lam x y z : ℝ) :
    stripLowerDensity0 L c lam x y z =
      stripLowerSmoothDensity0 L c lam x y z +
        if x < z then
          (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (z - x))
        else 0 := rfl

/-- Exact Radon–Nikodym exit-point density `u₂(x, y; z)` (`\label{smville}` for `j = 2`): smooth
inverse-Fourier density plus exponential leftward jump for `z < x`. -/
@[expose] noncomputable def stripLowerDensity2 (L c lam x y z : ℝ) : ℝ :=
  stripLowerSmoothDensity2 L c lam x y z +
    if z < x then (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (x - z)) else 0

theorem stripLowerDensity2_def (L c lam x y z : ℝ) :
    stripLowerDensity2 L c lam x y z =
      stripLowerSmoothDensity2 L c lam x y z +
        if z < x then
          (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (x - z))
        else 0 := rfl

private noncomputable def planarStripLowerExitSmoothMeasure0 (L c lam x y : ℝ) : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞) •
    (planarStripLowerExitMeasure L c lam x y 1 +
      ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
        planarStripLowerExitContMeasure L c lam x y)).conv
    (ProbabilityTheory.expMeasure (lam / c))

private noncomputable def planarStripLowerExitSmoothMeasure2 (L c lam x y : ℝ) : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞) •
    (planarStripLowerExitMeasure L c lam x y 1 +
      ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
        planarStripLowerExitContMeasure L c lam x y)).conv
    ((ProbabilityTheory.expMeasure (lam / c)).map Neg.neg)

private lemma isFiniteMeasure_smooth_inner (L c lam x y : ℝ) :
    IsFiniteMeasure (planarStripLowerExitMeasure L c lam x y 1 +
      ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
        planarStripLowerExitContMeasure L c lam x y) := by
  have : IsFiniteMeasure (ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
      planarStripLowerExitContMeasure L c lam x y) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  infer_instance

private lemma isFiniteMeasure_smooth0 {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (L x y : ℝ) :
    IsFiniteMeasure (planarStripLowerExitSmoothMeasure0 L c lam x y) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam / c)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (div_pos hlam hc)
  have hm_in := isFiniteMeasure_smooth_inner L c lam x y
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (planarStripLowerExitMeasure L c lam x y 1 +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y)) :=
    ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  change IsFiniteMeasure (Measure.map _ _)
  infer_instance

private lemma isFiniteMeasure_smooth2 {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (L x y : ℝ) :
    IsFiniteMeasure (planarStripLowerExitSmoothMeasure2 L c lam x y) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam / c)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (div_pos hlam hc)
  have : IsFiniteMeasure ((ProbabilityTheory.expMeasure (lam / c)).map Neg.neg) := inferInstance
  have hm_in := isFiniteMeasure_smooth_inner L c lam x y
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (planarStripLowerExitMeasure L c lam x y 1 +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y)) :=
    ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  change IsFiniteMeasure (Measure.map _ _)
  infer_instance

private lemma planarStripLowerExitMeasure_zero_eq_add_smooth {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    planarStripLowerExitMeasure L c lam x y 0 =
      planarStripLowerExitSmoothMeasure0 L c lam x y +
        ENNReal.ofReal (Real.exp (-(lam * y) / c) / 2) •
          ((ProbabilityTheory.expMeasure (lam / c)).map (x + ·)) := by
  have ha : 0 < lam / c := div_pos hlam hc
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam / c)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure ha
  have hm_pre := isFiniteMeasure_smooth_inner L c lam x y
  have hm_dir : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-(lam * y) / c)) •
      Measure.dirac x) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hm_half_pre : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (planarStripLowerExitMeasure L c lam x y 1 +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y)) :=
    ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hm_half_dir : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x)) :=
    ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hreord : planarStripLowerExitMeasure L c lam x y 1 +
      (ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y) =
      (planarStripLowerExitMeasure L c lam x y 1 +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y) +
        ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x := by
    rw [add_comm (ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x), ← add_assoc]
  rw [planarStripLowerExitMeasure_zero_eq_conv hL hc hlam x ⟨hy0.le, hyL⟩,
    planarStripLowerExitMeasure_three_eq_add hc hlam x hy0 hyL,
    hreord, smul_add, Measure.add_conv]
  congr 1
  rw [smul_conv, smul_conv, smul_smul, Measure.dirac_conv]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 2; ring

private lemma planarStripLowerExitMeasure_two_eq_add_smooth {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    planarStripLowerExitMeasure L c lam x y 2 =
      planarStripLowerExitSmoothMeasure2 L c lam x y +
        ENNReal.ofReal (Real.exp (-(lam * y) / c) / 2) •
          (((ProbabilityTheory.expMeasure (lam / c)).map Neg.neg).map (x + ·)) := by
  have ha : 0 < lam / c := div_pos hlam hc
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam / c)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure ha
  have hm_neg : IsFiniteMeasure ((ProbabilityTheory.expMeasure (lam / c)).map Neg.neg) :=
    inferInstance
  have hm_pre := isFiniteMeasure_smooth_inner L c lam x y
  have hm_dir : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-(lam * y) / c)) •
      Measure.dirac x) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hm_half_pre : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (planarStripLowerExitMeasure L c lam x y 1 +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y)) :=
    ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hm_half_dir : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x)) :=
    ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hreord : planarStripLowerExitMeasure L c lam x y 1 +
      (ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y) =
      (planarStripLowerExitMeasure L c lam x y 1 +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y) +
        ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x := by
    rw [add_comm (ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x), ← add_assoc]
  rw [planarStripLowerExitMeasure_two_eq_conv hL hc hlam x ⟨hy0.le, hyL⟩,
    planarStripLowerExitMeasure_three_eq_add hc hlam x hy0 hyL,
    hreord, smul_add, Measure.add_conv]
  congr 1
  rw [smul_conv, smul_conv, smul_smul, Measure.dirac_conv]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 2; ring

private lemma charFun_smooth_inner {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ)
    {y : ℝ} (hy0 : 0 < y) (t : ℝ) :
    charFun (planarStripLowerExitMeasure L c lam x y 1 +
      ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
        planarStripLowerExitContMeasure L c lam x y) t =
      Complex.exp (Complex.I * t * x) *
        (planarStripLowerCharFun L c lam (-t) y 1 +
          ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
            planarStripLowerContCharFun L c lam (-t) y) := by
  have h1m : 0 ≤ 1 - Real.exp (-(lam * y) / c) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hlam hy0)) hc).le
  have hcont : Continuous fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) := by fun_prop
  have hbm : ∀ w : ℝ, ‖Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)‖ ≤ 1 := fun w ↦ by
    have hre : ((t : ℂ) * (w : ℂ) * Complex.I).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint1 : Integrable (fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I))
      (planarStripLowerExitMeasure L c lam x y 1) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbm)
  have hint2 : Integrable (fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I))
      (ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
        planarStripLowerExitContMeasure L c lam x y) :=
    (Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbm)).smul_measure
      ENNReal.ofReal_ne_top
  rw [charFun_apply_real, integral_add_measure hint1 hint2, integral_smul_measure,
    ENNReal.toReal_ofReal h1m, Complex.real_smul, ← charFun_apply_real, ← charFun_apply_real,
    charFun_planarStripLowerExitMeasure, charFun_planarStripLowerExitContMeasure]
  ring

private lemma charFun_smooth0 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam) (x : ℝ)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (t z : ℝ) :
    Complex.exp (-(t * z * Complex.I)) *
        charFun (planarStripLowerExitSmoothMeasure0 L c lam x y) t =
      Complex.exp (-Complex.I * (-t : ℝ) * x) * stripFourierU0Smooth L c lam (-t) y z := by
  have ha : 0 < lam / c := div_pos hlam hc
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam / c)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure ha
  have hm3s : IsFiniteMeasure (ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
      planarStripLowerExitContMeasure L c lam x y) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hm_pre : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (planarStripLowerExitMeasure L c lam x y 1 +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y)) :=
    ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hcont : Continuous fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) := by fun_prop
  have hbm : ∀ w : ℝ, ‖Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)‖ ≤ 1 := fun w ↦ by
    have hre : ((t : ℂ) * (w : ℂ) * Complex.I).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint_in : Integrable (fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I))
      (planarStripLowerExitMeasure L c lam x y 1 +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbm)
  rw [planarStripLowerExitSmoothMeasure0, charFun_conv, charFun_apply_real, integral_smul_measure,
    Complex.real_smul, ← charFun_apply_real, charFun_smooth_inner hc hlam x hy0 t,
    TauCeti.Probability.charFun_expMeasure ha t, stripFourierU0Smooth_def,
    ← planarStripLowerCharFun_one_eq hL hc hlam (-t) z ⟨hy0.le, hyL⟩,
    ← planarStripLowerContCharFun_eq hL hc hlam (-t) z hy0 hyL]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd1 : (lam : ℂ) + Complex.I * c * (-t : ℝ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hd2 : ((lam / c : ℝ) : ℂ) - Complex.I * t ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
    exact hre.elim hlam.ne' hc.ne'
  have hexp : Complex.exp (-(t * z * Complex.I)) * Complex.exp (Complex.I * t * x) =
      Complex.exp (-Complex.I * (-t : ℝ) * x) * Complex.exp (Complex.I * (-t : ℝ) * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hfac : ((2 : ℂ)⁻¹ * ((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) - Complex.I * t)) =
      (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * (-t : ℝ))) := by
    push_cast; field_simp [hc', hd1, hd2]; ring
  calc Complex.exp (-(t * z * Complex.I)) *
        ((2 : ℂ)⁻¹ * (Complex.exp (Complex.I * t * x) *
            (planarStripLowerCharFun L c lam (-t) y 1 +
              ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
                planarStripLowerContCharFun L c lam (-t) y)) *
          (((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) - Complex.I * t)))
      = (Complex.exp (-(t * z * Complex.I)) * Complex.exp (Complex.I * t * x)) *
          (((2 : ℂ)⁻¹ * ((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) - Complex.I * t)) *
            (planarStripLowerCharFun L c lam (-t) y 1 +
              ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
                planarStripLowerContCharFun L c lam (-t) y)) := by ring
    _ = Complex.exp (-Complex.I * (-t : ℝ) * x) *
          ((lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * (-t : ℝ))) *
            (Complex.exp (Complex.I * (-t : ℝ) * z) * planarStripLowerCharFun L c lam (-t) y 1 +
              ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (-t : ℝ) * z) *
                  planarStripLowerContCharFun L c lam (-t) y))) := by
        rw [hexp, hfac]; ring

private lemma charFun_smooth2 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam) (x : ℝ)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (t z : ℝ) :
    Complex.exp (-(t * z * Complex.I)) *
        charFun (planarStripLowerExitSmoothMeasure2 L c lam x y) t =
      Complex.exp (-Complex.I * (-t : ℝ) * x) * stripFourierU2Smooth L c lam (-t) y z := by
  have ha : 0 < lam / c := div_pos hlam hc
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam / c)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure ha
  have hm_neg : IsFiniteMeasure ((ProbabilityTheory.expMeasure (lam / c)).map Neg.neg) :=
    inferInstance
  have hm3s : IsFiniteMeasure (ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
      planarStripLowerExitContMeasure L c lam x y) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hm_pre : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) •
      (planarStripLowerExitMeasure L c lam x y 1 +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y)) :=
    ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hcont : Continuous fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) := by fun_prop
  have hbm : ∀ w : ℝ, ‖Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)‖ ≤ 1 := fun w ↦ by
    have hre : ((t : ℂ) * (w : ℂ) * Complex.I).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint_in : Integrable (fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I))
      (planarStripLowerExitMeasure L c lam x y 1 +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbm)
  rw [planarStripLowerExitSmoothMeasure2, charFun_conv, charFun_apply_real, integral_smul_measure,
    Complex.real_smul, ← charFun_apply_real, charFun_smooth_inner hc hlam x hy0 t,
    charFun_expMeasure_neg ha t, stripFourierU2Smooth_def,
    ← planarStripLowerCharFun_one_eq hL hc hlam (-t) z ⟨hy0.le, hyL⟩,
    ← planarStripLowerContCharFun_eq hL hc hlam (-t) z hy0 hyL]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd1 : (lam : ℂ) - Complex.I * c * (-t : ℝ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hd2 : ((lam / c : ℝ) : ℂ) + Complex.I * t ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
    exact hre.elim hlam.ne' hc.ne'
  have hexp : Complex.exp (-(t * z * Complex.I)) * Complex.exp (Complex.I * t * x) =
      Complex.exp (-Complex.I * (-t : ℝ) * x) * Complex.exp (Complex.I * (-t : ℝ) * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hfac : ((2 : ℂ)⁻¹ * ((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) + Complex.I * t)) =
      (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * (-t : ℝ))) := by
    push_cast; field_simp [hc', hd1, hd2]; ring
  calc Complex.exp (-(t * z * Complex.I)) *
        ((2 : ℂ)⁻¹ * (Complex.exp (Complex.I * t * x) *
            (planarStripLowerCharFun L c lam (-t) y 1 +
              ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
                planarStripLowerContCharFun L c lam (-t) y)) *
          (((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) + Complex.I * t)))
      = (Complex.exp (-(t * z * Complex.I)) * Complex.exp (Complex.I * t * x)) *
          (((2 : ℂ)⁻¹ * ((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) + Complex.I * t)) *
            (planarStripLowerCharFun L c lam (-t) y 1 +
              ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
                planarStripLowerContCharFun L c lam (-t) y)) := by ring
    _ = Complex.exp (-Complex.I * (-t : ℝ) * x) *
          ((lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * (-t : ℝ))) *
            (Complex.exp (Complex.I * (-t : ℝ) * z) * planarStripLowerCharFun L c lam (-t) y 1 +
              ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (-t : ℝ) * z) *
                  planarStripLowerContCharFun L c lam (-t) y))) := by
        rw [hexp, hfac]; ring

private lemma stripLowerSmoothDensity0_eq_charFunDensity {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    stripLowerSmoothDensity0 L c lam x y z =
      (planarStripLowerExitSmoothMeasure0 L c lam x y).charFunDensity z := by
  rw [stripLowerSmoothDensity0_def, Measure.charFunDensity_def]
  congr 2
  have hfun : (fun t : ℝ ↦ Complex.exp (-(t * z * Complex.I)) *
      charFun (planarStripLowerExitSmoothMeasure0 L c lam x y) t) =
      fun t : ℝ ↦
        Complex.exp (-Complex.I * (-t : ℝ) * x) * stripFourierU0Smooth L c lam (-t) y z :=
    funext fun t ↦ charFun_smooth0 hL hc hlam x hy0 hyL t z
  rw [hfun]
  exact (integral_neg_eq_self (fun α : ℝ ↦
    Complex.exp (-Complex.I * α * x) * stripFourierU0Smooth L c lam α y z) volume).symm

private lemma stripLowerSmoothDensity2_eq_charFunDensity {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    stripLowerSmoothDensity2 L c lam x y z =
      (planarStripLowerExitSmoothMeasure2 L c lam x y).charFunDensity z := by
  rw [stripLowerSmoothDensity2_def, Measure.charFunDensity_def]
  congr 2
  have hfun : (fun t : ℝ ↦ Complex.exp (-(t * z * Complex.I)) *
      charFun (planarStripLowerExitSmoothMeasure2 L c lam x y) t) =
      fun t : ℝ ↦
        Complex.exp (-Complex.I * (-t : ℝ) * x) * stripFourierU2Smooth L c lam (-t) y z :=
    funext fun t ↦ charFun_smooth2 hL hc hlam x hy0 hyL t z
  rw [hfun]
  exact (integral_neg_eq_self (fun α : ℝ ↦
    Complex.exp (-Complex.I * α * x) * stripFourierU2Smooth L c lam α y z) volume).symm

private lemma integrable_charFun_smooth0 {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    Integrable (charFun (planarStripLowerExitSmoothMeasure0 L c lam x y)) volume := by
  have hL : 0 < L := hy0.trans_le hyL
  have hfun : charFun (planarStripLowerExitSmoothMeasure0 L c lam x y) = fun t : ℝ ↦
      Complex.exp (-Complex.I * (-t : ℝ) * x) * stripFourierU0Smooth L c lam (-t) y 0 := by
    ext t
    have h := charFun_smooth0 hL hc hlam x hy0 hyL t 0
    simpa using h
  rw [hfun]
  exact (integrable_cexp_mul_stripFourierU0Smooth hc hlam x hy0 hyL 0).comp_neg

private lemma integrable_charFun_smooth2 {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ)
    {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    Integrable (charFun (planarStripLowerExitSmoothMeasure2 L c lam x y)) volume := by
  have hL : 0 < L := hy0.trans_le hyL
  have hfun : charFun (planarStripLowerExitSmoothMeasure2 L c lam x y) = fun t : ℝ ↦
      Complex.exp (-Complex.I * (-t : ℝ) * x) * stripFourierU2Smooth L c lam (-t) y 0 := by
    ext t
    have h := charFun_smooth2 hL hc hlam x hy0 hyL t 0
    simpa using h
  rw [hfun]
  exact (integrable_cexp_mul_stripFourierU2Smooth hc hlam x hy0 hyL 0).comp_neg

theorem nonneg_stripLowerSmoothDensity0 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    0 ≤ stripLowerSmoothDensity0 L c lam x y z := by
  have : IsFiniteMeasure (planarStripLowerExitSmoothMeasure0 L c lam x y) :=
    isFiniteMeasure_smooth0 hc hlam L x y
  rw [stripLowerSmoothDensity0_eq_charFunDensity hL hc hlam x hy0 hyL z]
  exact Measure.charFunDensity_nonneg z

theorem continuous_stripLowerSmoothDensity0 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    Continuous (stripLowerSmoothDensity0 L c lam x y) := by
  have : IsFiniteMeasure (planarStripLowerExitSmoothMeasure0 L c lam x y) :=
    isFiniteMeasure_smooth0 hc hlam L x y
  have hfun : stripLowerSmoothDensity0 L c lam x y =
      (planarStripLowerExitSmoothMeasure0 L c lam x y).charFunDensity :=
    funext (stripLowerSmoothDensity0_eq_charFunDensity hL hc hlam x hy0 hyL)
  rw [hfun]; exact Measure.continuous_charFunDensity

theorem nonneg_stripLowerSmoothDensity2 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    0 ≤ stripLowerSmoothDensity2 L c lam x y z := by
  have : IsFiniteMeasure (planarStripLowerExitSmoothMeasure2 L c lam x y) :=
    isFiniteMeasure_smooth2 hc hlam L x y
  rw [stripLowerSmoothDensity2_eq_charFunDensity hL hc hlam x hy0 hyL z]
  exact Measure.charFunDensity_nonneg z

theorem continuous_stripLowerSmoothDensity2 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    Continuous (stripLowerSmoothDensity2 L c lam x y) := by
  have : IsFiniteMeasure (planarStripLowerExitSmoothMeasure2 L c lam x y) :=
    isFiniteMeasure_smooth2 hc hlam L x y
  have hfun : stripLowerSmoothDensity2 L c lam x y =
      (planarStripLowerExitSmoothMeasure2 L c lam x y).charFunDensity :=
    funext (stripLowerSmoothDensity2_eq_charFunDensity hL hc hlam x hy0 hyL)
  rw [hfun]; exact Measure.continuous_charFunDensity

theorem nonneg_stripLowerDensity0 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    0 ≤ stripLowerDensity0 L c lam x y z := by
  rw [stripLowerDensity0_def]
  refine add_nonneg (nonneg_stripLowerSmoothDensity0 hL hc hlam x hy0 hyL z) ?_
  split_ifs <;> positivity

theorem nonneg_stripLowerDensity2 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    0 ≤ stripLowerDensity2 L c lam x y z := by
  rw [stripLowerDensity2_def]
  refine add_nonneg (nonneg_stripLowerSmoothDensity2 hL hc hlam x hy0 hyL z) ?_
  split_ifs <;> positivity

/-- Radon–Nikodym density recovery (`\label{smville}` for `j = 0`):
`u₀(x, y; dz) = stripLowerDensity0(x, y; z) dz`. -/
theorem planarStripLowerExitMeasure_zero_eq_withDensity {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    planarStripLowerExitMeasure L c lam x y 0 =
      volume.withDensity (fun z ↦ ENNReal.ofReal (stripLowerDensity0 L c lam x y z)) := by
  have hsmooth : planarStripLowerExitSmoothMeasure0 L c lam x y =
      volume.withDensity
        (fun z ↦ ENNReal.ofReal (stripLowerSmoothDensity0 L c lam x y z)) := by
    have : IsFiniteMeasure (planarStripLowerExitSmoothMeasure0 L c lam x y) :=
      isFiniteMeasure_smooth0 hc hlam L x y
    rw [Measure.eq_withDensity_charFunDensity (integrable_charFun_smooth0 hc hlam x hy0 hyL)]
    congr 1; ext z; rw [stripLowerSmoothDensity0_eq_charFunDensity hL hc hlam x hy0 hyL z]
  have hm_smooth : Measurable
      (fun z ↦ ENNReal.ofReal (stripLowerSmoothDensity0 L c lam x y z)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_stripLowerSmoothDensity0 hL hc hlam x hy0 hyL).measurable
  let jfn : ℝ → ℝ := fun z ↦
    if x < z then (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (z - x)) else 0
  have hjump_meas : ENNReal.ofReal (Real.exp (-(lam * y) / c) / 2) •
      ((ProbabilityTheory.expMeasure (lam / c)).map (x + ·)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (jfn z)) := by
    rw [expMeasure_map_add_left (lam / c) x, ← withDensity_smul]
    · congr 1; ext z
      simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity :
        0 ≤ Real.exp (-(lam * y) / c) / 2)]
      congr 1
      dsimp only [jfn]; split_ifs
      · rw [show -(lam * y / c) - (lam / c) * (z - x) =
          -(lam * y) / c + -(lam / c * (z - x)) by ring, Real.exp_add]; ring
      · ring
    · exact ENNReal.measurable_ofReal.comp (Measurable.ite
        (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const)
  rw [planarStripLowerExitMeasure_zero_eq_add_smooth hL hc hlam x hy0 hyL, hsmooth, hjump_meas,
    ← withDensity_add_left hm_smooth]
  congr 1; ext z
  have hjnn : 0 ≤ jfn z := by dsimp only [jfn]; split_ifs <;> positivity
  simp only [Pi.add_apply, stripLowerDensity0_def]
  exact (ENNReal.ofReal_add (nonneg_stripLowerSmoothDensity0 hL hc hlam x hy0 hyL z) hjnn).symm

/-- Radon–Nikodym density recovery (`\label{smville}` for `j = 2`):
`u₂(x, y; dz) = stripLowerDensity2(x, y; z) dz`. -/
theorem planarStripLowerExitMeasure_two_eq_withDensity {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    planarStripLowerExitMeasure L c lam x y 2 =
      volume.withDensity (fun z ↦ ENNReal.ofReal (stripLowerDensity2 L c lam x y z)) := by
  have hsmooth : planarStripLowerExitSmoothMeasure2 L c lam x y =
      volume.withDensity
        (fun z ↦ ENNReal.ofReal (stripLowerSmoothDensity2 L c lam x y z)) := by
    have : IsFiniteMeasure (planarStripLowerExitSmoothMeasure2 L c lam x y) :=
      isFiniteMeasure_smooth2 hc hlam L x y
    rw [Measure.eq_withDensity_charFunDensity (integrable_charFun_smooth2 hc hlam x hy0 hyL)]
    congr 1; ext z; rw [stripLowerSmoothDensity2_eq_charFunDensity hL hc hlam x hy0 hyL z]
  have hm_smooth : Measurable
      (fun z ↦ ENNReal.ofReal (stripLowerSmoothDensity2 L c lam x y z)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_stripLowerSmoothDensity2 hL hc hlam x hy0 hyL).measurable
  let jfn : ℝ → ℝ := fun z ↦
    if z < x then (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (x - z)) else 0
  have hjump_meas : ENNReal.ofReal (Real.exp (-(lam * y) / c) / 2) •
      (((ProbabilityTheory.expMeasure (lam / c)).map Neg.neg).map (x + ·)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (jfn z)) := by
    rw [expMeasure_map_neg_map_add_left (lam / c) x, ← withDensity_smul]
    · congr 1; ext z
      simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity :
        0 ≤ Real.exp (-(lam * y) / c) / 2)]
      congr 1
      dsimp only [jfn]; split_ifs
      · rw [show -(lam * y / c) - (lam / c) * (x - z) =
          -(lam * y) / c + -(lam / c * (x - z)) by ring, Real.exp_add]; ring
      · ring
    · exact ENNReal.measurable_ofReal.comp (Measurable.ite
        (measurableSet_lt measurable_id measurable_const) (by fun_prop) measurable_const)
  rw [planarStripLowerExitMeasure_two_eq_add_smooth hL hc hlam x hy0 hyL, hsmooth, hjump_meas,
    ← withDensity_add_left hm_smooth]
  congr 1; ext z
  have hjnn : 0 ≤ jfn z := by dsimp only [jfn]; split_ifs <;> positivity
  simp only [Pi.add_apply, stripLowerDensity2_def]
  exact (ENNReal.ofReal_add (nonneg_stripLowerSmoothDensity2 hL hc hlam x hy0 hyL z) hjnn).symm

theorem integrable_stripLowerDensity0 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    Integrable (stripLowerDensity0 L c lam x y) volume := by
  have hm : Measurable (stripLowerDensity0 L c lam x y) := by
    rw [show stripLowerDensity0 L c lam x y = fun z ↦
        stripLowerSmoothDensity0 L c lam x y z +
          if x < z then (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (z - x)) else 0
      from funext (stripLowerDensity0_def L c lam x y)]
    exact (continuous_stripLowerSmoothDensity0 hL hc hlam x hy0 hyL).measurable.add
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (by fun_prop) measurable_const)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun z ↦ (‖stripLowerDensity0 L c lam x y z‖ₑ : ℝ≥0∞)) =
      fun z ↦ ENNReal.ofReal (stripLowerDensity0 L c lam x y z) := by
    ext z; exact Real.eNorm_of_nonneg (nonneg_stripLowerDensity0 hL hc hlam x hy0 hyL z)
  rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← planarStripLowerExitMeasure_zero_eq_withDensity hL hc hlam x hy0 hyL]
  exact measure_lt_top _ _

theorem integrable_stripLowerDensity2 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    Integrable (stripLowerDensity2 L c lam x y) volume := by
  have hm : Measurable (stripLowerDensity2 L c lam x y) := by
    rw [show stripLowerDensity2 L c lam x y = fun z ↦
        stripLowerSmoothDensity2 L c lam x y z +
          if z < x then (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (x - z)) else 0
      from funext (stripLowerDensity2_def L c lam x y)]
    exact (continuous_stripLowerSmoothDensity2 hL hc hlam x hy0 hyL).measurable.add
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (by fun_prop) measurable_const)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun z ↦ (‖stripLowerDensity2 L c lam x y z‖ₑ : ℝ≥0∞)) =
      fun z ↦ ENNReal.ofReal (stripLowerDensity2 L c lam x y z) := by
    ext z; exact Real.eNorm_of_nonneg (nonneg_stripLowerDensity2 hL hc hlam x hy0 hyL z)
  rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← planarStripLowerExitMeasure_two_eq_withDensity hL hc hlam x hy0 hyL]
  exact measure_lt_top _ _

theorem planarStripLowerExitMeasure_zero_real_apply_eq_integral {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (planarStripLowerExitMeasure L c lam x y 0).real B =
      ∫ z in B, stripLowerDensity0 L c lam x y z := by
  rw [measureReal_def, planarStripLowerExitMeasure_zero_eq_withDensity hL hc hlam x hy0 hyL,
    withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_stripLowerDensity0 hL hc hlam x hy0 hyL).integrableOn
      (Eventually.of_forall fun z ↦ nonneg_stripLowerDensity0 hL hc hlam x hy0 hyL z),
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦
      nonneg_stripLowerDensity0 hL hc hlam x hy0 hyL z)]

theorem planarStripLowerExitMeasure_two_real_apply_eq_integral {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (planarStripLowerExitMeasure L c lam x y 2).real B =
      ∫ z in B, stripLowerDensity2 L c lam x y z := by
  rw [measureReal_def, planarStripLowerExitMeasure_two_eq_withDensity hL hc hlam x hy0 hyL,
    withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_stripLowerDensity2 hL hc hlam x hy0 hyL).integrableOn
      (Eventually.of_forall fun z ↦ nonneg_stripLowerDensity2 hL hc hlam x hy0 hyL z),
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦
      nonneg_stripLowerDensity2 hL hc hlam x hy0 hyL z)]

/-- Singular atom + continuous-density integral law on measurable `B ⊆ ℝ` for `j = 3`
(`\label{singularexplicit}`, `\label{doubleintegral}`). -/
theorem planarStripLowerExitMeasure_three_real_apply_eq_integral {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (planarStripLowerExitMeasure L c lam x y 3).real B =
      B.indicator (fun _ ↦ Real.exp (-(lam * y) / c)) x +
        (1 - Real.exp (-(lam * y) / c)) * ∫ z in B, stripLowerDensity3Cont L c lam x y z := by
  have h1m : 0 ≤ 1 - Real.exp (-(lam * y) / c) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hlam hy0)) hc).le
  have hdirac_fin : ENNReal.ofReal (Real.exp (-(lam * y) / c)) * B.indicator 1 x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases hx : x ∈ B <;> simp [hx])
  rw [measureReal_def, planarStripLowerExitMeasure_three_eq_add hc hlam x hy0 hyL,
    add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add hdirac_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h1m, ← measureReal_def,
    planarStripLowerExitContMeasure_real_apply_eq_integral hc hlam x hy0 hyL hB]
  congr 1
  by_cases hx : x ∈ B <;> simp [hx]

/-- Double-integral exit probability identity (`\label{doubleintegral}`, L625) for `j = 0`:
`p₀(x, y) = ∫_{-∞}^{∞} u₀(x, y; z) dz`. -/
theorem planarStripLowerProb_zero_eq_integral_density {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    planarStripLowerProb L c lam 0 x y = ∫ z : ℝ, stripLowerDensity0 L c lam x y z := by
  rw [← planarStripLowerExitMeasure_univ,
    planarStripLowerExitMeasure_zero_real_apply_eq_integral hL hc hlam x hy0 hyL MeasurableSet.univ,
    setIntegral_univ]

/-- Double-integral exit probability identity (`\label{doubleintegral}`, L625) for `j = 2`:
`p₂(x, y) = ∫_{-∞}^{∞} u₂(x, y; z) dz`. -/
theorem planarStripLowerProb_two_eq_integral_density {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    planarStripLowerProb L c lam 2 x y = ∫ z : ℝ, stripLowerDensity2 L c lam x y z := by
  rw [← planarStripLowerExitMeasure_univ,
    planarStripLowerExitMeasure_two_real_apply_eq_integral hL hc hlam x hy0 hyL MeasurableSet.univ,
    setIntegral_univ]

/-- Transferred lower-boundary exit-point density law for any `IsPlanarOrthogonalProcess`
starting at `(x, y)` in rightward direction `d₀`. -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_integral_density_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ} {x y c lam L : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y 0 c lam) (hL : 0 < L)
    (hy0 : 0 < y) (hyL : y ≤ L) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω |
      X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω ∈ B ∧
      Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω = 0} =
      ∫ z in B, stripLowerDensity0 L c lam x y z :=
  (h.probReal_strip_lower_exit_mem_eq L hB).trans
    (planarStripLowerExitMeasure_zero_real_apply_eq_integral hL h.2.1 h.2.2.1 x hy0 hyL hB)

/-- Transferred lower-boundary exit-point density law for any `IsPlanarOrthogonalProcess`
starting at `(x, y)` in leftward direction `d₂`. -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_integral_density_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ} {x y c lam L : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y 2 c lam) (hL : 0 < L)
    (hy0 : 0 < y) (hyL : y ≤ L) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω |
      X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω ∈ B ∧
      Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω = 0} =
      ∫ z in B, stripLowerDensity2 L c lam x y z :=
  (h.probReal_strip_lower_exit_mem_eq L hB).trans
    (planarStripLowerExitMeasure_two_real_apply_eq_integral hL h.2.1 h.2.2.1 x hy0 hyL hB)

/-- Transferred lower-boundary exit-point density law (singular atom + continuous component) for
any `IsPlanarOrthogonalProcess` starting at `(x, y)` in downward direction `d₃`. -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_integral_density_three
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ} {x y c lam L : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y 3 c lam)
    (hy0 : 0 < y) (hyL : y ≤ L) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω |
      X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω ∈ B ∧
      Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω = 0} =
      B.indicator (fun _ ↦ Real.exp (-(lam * y) / c)) x +
        (1 - Real.exp (-(lam * y) / c)) * ∫ z in B, stripLowerDensity3Cont L c lam x y z :=
  (h.probReal_strip_lower_exit_mem_eq L hB).trans
    (planarStripLowerExitMeasure_three_real_apply_eq_integral h.2.1 h.2.2.1 x hy0 hyL hB)

end StripSmoothAndJumpDensities

end Papers.arxiv_2605_05430

end
