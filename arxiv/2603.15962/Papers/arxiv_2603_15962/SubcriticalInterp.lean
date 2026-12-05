module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Papers.arxiv_2603_15962.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2603_15962.LebesgueBounds
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Subcritical `L^∞` Bounds and Rearrangement Interpolation

Sections 6.2 and 6.3 of Ana Čolović and Xinyu Gao, *Notes on Bilinear Bessel Potentials*
(`arXiv:2603.15962v1`), proved under standard Lean axioms:

1. **Subcritical `L^p × L^q → L^∞` boundedness** (Section 6.2): for `0 < s < dim E` and `1 ≤ p,
q ≤ ∞` with
   `1 / p + 1 / q < s / dim E`, Hölder's inequality with `1 / t = 1 / p + 1 / q` and conjugate
   `t' < dim E / (dim E - s)` yields `G_s ∈ L^{t'}` and uniform `L^∞` bounds for
   `eBilinearBesselPotential` and `bilinearBesselPotential`.
2. **Rearrangement interpolation** (Section 6.3): splitting the
   decreasing rearrangement `h*` at `t₀ = (M₁ / M₂) ^ (1 / r₁ - 1 / r₂)⁻¹` yields `L^{r_θ, α}`
   bounds from `L^{r₁}` and `L^{r₂, ∞}` for `0 < r₁ < r₂ ≤ ∞`, `0 < θ < 1`, and `0 < α ≤ ∞`.
3. **Unconditional subcritical-prism corollary**: combining Section 6.2 (`L^∞`), `LebesgueBounds`
   (`L^{r₁}`), and Section 6.3 (`r₂ = ∞`) yields unconditional `L^p × L^q → L^{r, α}` and `L^r`
   bounds on `0 < 1 / r < 1 / p + 1 / q < s / dim E`.

## Main declarations

* `eBilinearBesselPotential_le_eLpNorm_besselKernel_mul`,
  `eLpNorm_eBilinearBesselPotential_top_le_of_subcritical`,
  `exists_eLpNorm_bilinearBesselPotential_top_le_of_isSubcriticalLinftyExponent`,
  `memLp_top_bilinearBesselPotential_of_isSubcriticalLinftyExponent`.
* `decreasingRearrangement_enorm_le_eLorentzNorm_top_mul`,
  `exists_eLorentzNorm_le_of_eLpNorm_le_of_eLorentzNorm_top_le`,
  `exists_eLorentzNorm_le_const_mul_rpow_of_bounds`,
  `exists_eLorentzNorm_bilinearBesselPotential_interp_le`.
* `exists_eLorentzNorm_bilinearBesselPotential_le_of_subcritical`,
  `memLorentz_bilinearBesselPotential_of_subcritical`,
  `exists_eLpNorm_bilinearBesselPotential_le_of_subcritical`,
  `memLp_bilinearBesselPotential_of_subcritical`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  Section 6.2, `\label{eq:subcritical-Linfty}` (lines 727–767);
  Section 6.3, `\label{lem:interp-LPLQ}` (lines 771–909).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

/-! ### Section 6.2: Subcritical `L^p × L^q → L^∞` Bounds -/

section SubcriticalLinfty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma inv_add_inv_lt_one_of_subcritical {d s : ℝ} (hs : 0 < s) (hsd : s < d)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hpq : IsSubcriticalLinftyExponent d s p q) :
    p⁻¹ + q⁻¹ < 1 ∧ (p⁻¹ + q⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal := by
  have hp_inv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp1).ne'
  have hq_inv_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq1).ne'
  have hpq_top : p⁻¹ + q⁻¹ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hp_inv_top, hq_inv_top⟩
  have hpq_toReal : (p⁻¹ + q⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal :=
    ENNReal.toReal_add hp_inv_top hq_inv_top
  have hlt : (p⁻¹ + q⁻¹).toReal < 1 :=
    hpq_toReal ▸ ((isSubcriticalLinftyExponent_iff d s p q).mp hpq).trans
      ((div_lt_one (hs.trans hsd)).mpr hsd)
  exact ⟨(ENNReal.toReal_lt_toReal hpq_top ENNReal.one_ne_top).mp (by simpa using hlt),
    hpq_toReal⟩

private lemma eLpNorm_besselKernel_subcritical_lt_top {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq : IsSubcriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q) :
    eLpNorm (besselKernel s : E → ℝ) (1 - (p⁻¹ + q⁻¹))⁻¹ volume < ∞ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨hpq_lt_one, hpq_toReal⟩ := inv_add_inv_lt_one_of_subcritical hs hsd hp1 hq1 hpq
  set t' : ℝ≥0∞ := (1 - (p⁻¹ + q⁻¹))⁻¹
  have ht'1 : 1 ≤ t' := ENNReal.one_le_inv.mpr tsub_le_self
  have ht'top : t' ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hpq_lt_one).ne'
  have ht'toReal : t'.toReal < d / (d - s) := by
    have h1 : (1 - (p⁻¹ + q⁻¹)).toReal = 1 - ((p⁻¹).toReal + (q⁻¹).toReal) := by
      rw [ENNReal.toReal_sub_of_le hpq_lt_one.le ENNReal.one_ne_top, ENNReal.toReal_one,
        hpq_toReal]
    have hden : 0 < 1 - s / d := sub_pos.mpr ((div_lt_one (hs.trans hsd)).mpr hsd)
    have hlt_den : 1 - s / d < 1 - ((p⁻¹).toReal + (q⁻¹).toReal) :=
      sub_lt_sub_left ((isSubcriticalLinftyExponent_iff d s p q).mp hpq) 1
    rw [ENNReal.toReal_inv, h1]
    calc (1 - ((p⁻¹).toReal + (q⁻¹).toReal))⁻¹
        < (1 - s / d)⁻¹ := inv_strictAnti₀ hden hlt_den
      _ = d / (d - s) := by field_simp [(hs.trans hsd).ne', (sub_pos.mpr hsd).ne']
  exact (memLp_besselKernel_of_lt hs hsd ht'1 ht'top ht'toReal).eLpNorm_lt_top

/-- **Pointwise subcritical `L^∞` estimate:** for `0 < s`,
`1 ≤ p, q ≤ ∞` with `p⁻¹ + q⁻¹ ≤ 1`, and a.e.-measurable `f, g : E → ℝ≥0∞`,
`𝒥_s^+(f, g)(x) ≤ ‖G_s‖_{L^{t'}} ‖f‖_{L^p} ‖g‖_{L^q}` at every `x : E`, where
`t' = (1 - (p⁻¹ + q⁻¹))⁻¹`. -/
theorem eBilinearBesselPotential_le_eLpNorm_besselKernel_mul {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} (hpq : p⁻¹ + q⁻¹ ≤ 1) {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) (x : E) :
    eBilinearBesselPotential s f g x ≤
      eLpNorm (besselKernel s : E → ℝ) (1 - (p⁻¹ + q⁻¹))⁻¹ volume *
        eLpNorm f p volume * eLpNorm g q volume := by
  set t : ℝ≥0∞ := (p⁻¹ + q⁻¹)⁻¹
  set t' : ℝ≥0∞ := (1 - (p⁻¹ + q⁻¹))⁻¹
  have : ENNReal.HolderTriple p q t := ⟨(inv_inv _).symm⟩
  have : ENNReal.HolderTriple t' t 1 := ⟨by
    rw [inv_inv, inv_inv, inv_one, tsub_add_cancel_of_le hpq]⟩
  have hmp_sub : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hmp_add : MeasurePreserving (fun y : E ↦ x + y) volume volume :=
    measurePreserving_add_left volume x
  set K : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (besselKernel s y)
  set fx : E → ℝ≥0∞ := fun y ↦ f (x - y)
  set gx : E → ℝ≥0∞ := fun y ↦ g (x + y)
  have hK_ae : AEMeasurable K volume :=
    (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal
  have hfx_ae : AEMeasurable fx volume :=
    hf.comp_quasiMeasurePreserving hmp_sub.quasiMeasurePreserving
  have hgx_ae : AEMeasurable gx volume :=
    hg.comp_quasiMeasurePreserving hmp_add.quasiMeasurePreserving
  have hK_norm : eLpNorm K t' volume ≤ eLpNorm (besselKernel s : E → ℝ) t' volume :=
    eLpNorm_mono_eNorm hK_ae.aestronglyMeasurable fun y ↦ by
      rw [eNorm_eq_self, Real.eNorm_eq_ofReal (besselKernel_nonneg hs y)]
  have hfx_norm : eLpNorm fx p volume = eLpNorm f p volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp_sub
  have hgx_norm : eLpNorm gx q volume = eLpNorm g q volume :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hmp_add
  have hprod_ae : AEStronglyMeasurable (K * (fx * gx)) volume :=
    (hK_ae.mul (hfx_ae.mul hgx_ae)).aestronglyMeasurable
  calc eBilinearBesselPotential s f g x
      = ∫⁻ y : E, ‖(K * (fx * gx)) y‖ₑ := by
        rw [eBilinearBesselPotential_def]
        refine lintegral_congr fun y ↦ ?_
        simp only [Pi.mul_apply, eNorm_eq_self, K, fx, gx, mul_assoc]
    _ = eLpNorm (K * (fx * gx)) 1 volume := (eLpNorm_one_eq_lintegral_eNorm hprod_ae).symm
    _ ≤ eLpNorm K t' volume * eLpNorm (fx * gx) t volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal hK_ae.aestronglyMeasurable
          (hfx_ae.mul hgx_ae).aestronglyMeasurable
    _ ≤ eLpNorm (besselKernel s : E → ℝ) t' volume * (eLpNorm fx p volume * eLpNorm gx q volume) :=
        mul_le_mul' hK_norm (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
          hfx_ae.aestronglyMeasurable hgx_ae.aestronglyMeasurable)
    _ = eLpNorm (besselKernel s : E → ℝ) t' volume * eLpNorm f p volume * eLpNorm g q volume := by
        rw [hfx_norm, hgx_norm, mul_assoc]

/-- **Subcritical `L^∞` bound for `eBilinearBesselPotential`:**
for `0 < s < dim E`, `1 ≤ p, q ≤ ∞` with `IsSubcriticalLinftyExponent (dim E) s p q`, and
a.e.-measurable `f, g : E → ℝ≥0∞`,
`‖𝒥_s^+(f, g)‖_{L^∞} ≤ ‖G_s‖_{L^{t'}} ‖f‖_{L^p} ‖g‖_{L^q}`. -/
theorem eLpNorm_eBilinearBesselPotential_top_le_of_subcritical {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq : IsSubcriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    eLpNorm (eBilinearBesselPotential s f g) ∞ volume ≤
      eLpNorm (besselKernel s : E → ℝ) (1 - (p⁻¹ + q⁻¹))⁻¹ volume *
        eLpNorm f p volume * eLpNorm g q volume := by
  have hpq_le : p⁻¹ + q⁻¹ ≤ 1 := (inv_add_inv_lt_one_of_subcritical hs hsd hp1 hq1 hpq).1.le
  rw [eLpNorm_exponent_top (aemeasurable_eBilinearBesselPotential hs hf hg).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
  simpa only [eNorm_eq_self] using
    eBilinearBesselPotential_le_eLpNorm_besselKernel_mul hs hpq_le hf hg x

/-- **Subcritical `L^p × L^q → L^∞` boundedness (Lemma 6.3):** for `0 < s < dim E` and `1 ≤ p, q
≤ ∞` satisfying
`IsSubcriticalLinftyExponent (dim E) s p q`, there exists `C > 0` such that
`‖𝒥_s(f, g)‖_{L^∞} ≤ C ‖f‖_{L^p} ‖g‖_{L^q}` for all a.e. strongly measurable `f, g : E → ℝ`. -/
theorem exists_eLpNorm_bilinearBesselPotential_top_le_of_isSubcriticalLinftyExponent
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq : IsSubcriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBesselPotential s f g) ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  set t' : ℝ≥0∞ := (1 - (p⁻¹ + q⁻¹))⁻¹
  have hker_lt : eLpNorm (besselKernel s : E → ℝ) t' volume < ∞ :=
    eLpNorm_besselKernel_subcritical_lt_top hs hsd hp1 hq1 hpq
  set C : ℝ := max (eLpNorm (besselKernel s : E → ℝ) t' volume).toReal 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hker_le : eLpNorm (besselKernel s : E → ℝ) t' volume ≤ ENNReal.ofReal C := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hker_lt.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine ⟨C, hC_pos, fun f g hf hg ↦ ?_⟩
  have hmono : eLpNorm (bilinearBesselPotential s f g) ∞ volume ≤
      eLpNorm (eBilinearBesselPotential s (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ)) ∞ volume :=
    eLpNorm_mono_eNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg) fun x ↦ by
      simpa using enorm_bilinearBesselPotential_le_eBilinearBesselPotential hs f g x
  refine hmono.trans ((eLpNorm_eBilinearBesselPotential_top_le_of_subcritical hs hsd hp1 hq1 hpq
    hf.eNorm hg.eNorm).trans ?_)
  rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg]
  exact mul_le_mul' (mul_le_mul' hker_le le_rfl) le_rfl

/-- **`L^∞` membership in the subcritical triangle:**
for `0 < s < dim E`, `1 ≤ p, q ≤ ∞` with `IsSubcriticalLinftyExponent (dim E) s p q`,
`f ∈ L^p(E)`, and `g ∈ L^q(E)`, we have `𝒥_s(f, g) ∈ L^∞(E)`. -/
theorem memLp_top_bilinearBesselPotential_of_isSubcriticalLinftyExponent
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq : IsSubcriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bilinearBesselPotential s f g) ∞ volume := by
  obtain ⟨C, _, hbound⟩ :=
    exists_eLpNorm_bilinearBesselPotential_top_le_of_isSubcriticalLinftyExponent
      (E := E) hs hsd hp1 hq1 hpq
  exact memLp_iff.mpr <| (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
      (memLp_iff.mp hg)

end SubcriticalLinfty

/-! ### Section 6.3: Rearrangement Interpolation Between `L^{r₁}` and `L^{r₂, ∞}` -/

section RearrangementInterpolation

/-- **Chebyshev rearrangement bound (unified for `0 < r < ∞` and `r = ∞`):** for any
`r ≠ 0` and `t > 0`, `h*(t) ≤ ‖h‖_{L^{r, ∞}} * t ^ (-1 / r)`. -/
theorem decreasingRearrangement_enorm_le_eLorentzNorm_top_mul {X F : Type*} [MeasurableSpace X]
    [ENorm F] (h : X → F) {r : ℝ≥0∞} (hr0 : r ≠ 0) {t : ℝ} (ht : 0 < t) (μ : Measure X) :
    μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
      eLorentzNorm h r ∞ μ * ENNReal.ofReal (t ^ (-(r⁻¹).toReal)) := by
  rcases eq_or_ne r ∞ with rfl | hrtop
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
      mul_one, eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNormEssSup_eq_essSup_eNorm]
    exact μ.decreasingRearrangement_le_essSup (‖h ·‖ₑ) t
  · have hsup : ENNReal.ofReal t ^ (r⁻¹).toReal * μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
        eLorentzNorm h r ∞ μ := by
      rw [eLorentzNorm_top_right h hr0 μ]
      exact le_iSup₂_of_le t (mem_Ioi.mpr ht) le_rfl
    have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (t ^ (-(r⁻¹).toReal)))) hsup
    have hcancel : ENNReal.ofReal (t ^ (-(r⁻¹).toReal)) * ENNReal.ofReal t ^ (r⁻¹).toReal = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, mul_comm] at hmul
    exact hmul

/-- **Chebyshev rearrangement bound from `L^r` (`0 < r < ∞`):** for a.e. strongly measurable
`h : X → F` and `t > 0`, `h*(t) ≤ ‖h‖_{L^r} * t ^ (-1 / r)`. -/
theorem decreasingRearrangement_enorm_le_eLpNorm_mul {X F : Type*} [MeasurableSpace X]
    [TopologicalSpace F] [ContinuousENorm F] (μ : Measure X) {h : X → F}
    (hh : AEStronglyMeasurable h μ) {r : ℝ≥0∞} (hr0 : r ≠ 0) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
      eLpNorm h r μ * ENNReal.ofReal (t ^ (-(r⁻¹).toReal)) :=
  (decreasingRearrangement_enorm_le_eLorentzNorm_top_mul h hr0 ht μ).trans
    (mul_le_mul' ((eLorentzNorm_top_right_le_same h r μ).trans_eq
      (eLorentzNorm_same_eq_eLpNorm hh r)) le_rfl)

private lemma eLorentzNorm_eq_zero_of_decreasingRearrangement_eqOn {X F : Type*}
    [MeasurableSpace X] [ENorm F] {h : X → F} {r α : ℝ≥0∞} (hr0 : r ≠ 0) (hα0 : α ≠ 0)
    (μ : Measure X) (hz : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖h ·‖ₑ) t = 0) :
    eLorentzNorm h r α μ = 0 := by
  rcases eq_or_ne α ∞ with rfl | hαtop
  · rw [eLorentzNorm_top_right h hr0 μ]
    exact le_antisymm (iSup₂_le fun t ht ↦ by simp [hz t ht]) bot_le
  · have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
    have hα_inv : 0 < (α⁻¹).toReal := ENNReal.toReal_inv α ▸ inv_pos.mpr hα_pos
    rw [eLorentzNorm_eq_lintegral_rpow h hr0 hα0 hαtop μ]
    have hint : ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (r⁻¹).toReal * μ.decreasingRearrangement (‖h ·‖ₑ) s) ^ α.toReal *
          (ENNReal.ofReal s)⁻¹ = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun s hs ↦ by
        simp [hz s hs, ENNReal.zero_rpow_of_pos hα_pos]]
      simp
    rw [hint, ENNReal.zero_rpow_of_pos hα_inv]

private lemma interp_rpow_balance {m₁ m₂ a₁ a₂ a_θ θ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdiff : 0 < a₁ - a₂) (hrθ : a_θ = (1 - θ) * a₁ + θ * a₂) :
    let t₀ := (m₁ / m₂) ^ (a₁ - a₂)⁻¹
    0 < t₀ ∧ m₂ * t₀ ^ (a_θ - a₂) = m₁ ^ (1 - θ) * m₂ ^ θ ∧
      m₁ * t₀ ^ (a_θ - a₁) = m₁ ^ (1 - θ) * m₂ ^ θ := by
  intro t₀
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (div_pos hm₁ hm₂) _
  have ht₀_pow : t₀ ^ (a₁ - a₂) = m₁ / m₂ :=
    Real.rpow_inv_rpow (div_pos hm₁ hm₂).le hdiff.ne'
  refine ⟨ht₀_pos, ?_, ?_⟩
  · calc m₂ * t₀ ^ (a_θ - a₂)
        = m₂ * t₀ ^ ((a₁ - a₂) * (1 - θ)) := by rw [show a_θ - a₂ = (a₁ - a₂) * (1 - θ) by
            rw [hrθ]; ring]
      _ = m₂ * (m₁ / m₂) ^ (1 - θ) := by rw [Real.rpow_mul ht₀_pos.le, ht₀_pow]
      _ = m₁ ^ (1 - θ) * (m₂ ^ (1 : ℝ) * m₂ ^ (-(1 - θ))) := by
          rw [Real.div_rpow hm₁.le hm₂.le, div_eq_mul_inv, ← Real.rpow_neg hm₂.le,
            Real.rpow_one]; ring
      _ = m₁ ^ (1 - θ) * m₂ ^ θ := by
          rw [← Real.rpow_add hm₂, show (1 : ℝ) + -(1 - θ) = θ by ring]
  · calc m₁ * t₀ ^ (a_θ - a₁)
        = m₁ * t₀ ^ ((a₁ - a₂) * (-θ)) := by rw [show a_θ - a₁ = (a₁ - a₂) * (-θ) by
            rw [hrθ]; ring]
      _ = m₁ * (m₁ / m₂) ^ (-θ) := by rw [Real.rpow_mul ht₀_pos.le, ht₀_pow]
      _ = (m₁ ^ (1 : ℝ) * m₁ ^ (-θ)) * m₂ ^ θ := by
          rw [Real.div_rpow hm₁.le hm₂.le, Real.rpow_neg hm₁.le, Real.rpow_neg hm₂.le,
            div_eq_mul_inv, inv_inv, Real.rpow_one]; ring
      _ = m₁ ^ (1 - θ) * m₂ ^ θ := by
          rw [← Real.rpow_add hm₁, show (1 : ℝ) + -θ = 1 - θ by ring]

private lemma eLorentzNorm_interp_finite_pos {X F : Type*} [MeasurableSpace X] [ENorm F]
    (μ : Measure X) (h : X → F) {r_θ α : ℝ≥0∞} {a₁ a₂ a_θ θ m₁ m₂ t₀ : ℝ}
    (hrθ0 : r_θ ≠ 0) (haθ : a_θ = (r_θ⁻¹).toReal) (hα0 : α ≠ 0) (hαtop : α ≠ ∞)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ht₀ : 0 < t₀)
    (hd₁ : 0 < a₁ - a_θ) (hd₂ : 0 < a_θ - a₂)
    (hbal₁ : m₁ * t₀ ^ (a_θ - a₁) = m₁ ^ (1 - θ) * m₂ ^ θ)
    (hbal₂ : m₂ * t₀ ^ (a_θ - a₂) = m₁ ^ (1 - θ) * m₂ ^ θ)
    (hpt₁ : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ a_θ * μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
      ENNReal.ofReal (m₁ * t ^ (a_θ - a₁)))
    (hpt₂ : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ a_θ * μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
      ENNReal.ofReal (m₂ * t ^ (a_θ - a₂))) :
    eLorentzNorm h r_θ α μ ≤
      ENNReal.ofReal (((α.toReal * (a_θ - a₂))⁻¹ + (α.toReal * (a₁ - a_θ))⁻¹) ^ (α.toReal)⁻¹) *
        ENNReal.ofReal (m₁ ^ (1 - θ) * m₂ ^ θ) := by
  have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  have hα_inv : 0 < (α⁻¹).toReal := ENNReal.toReal_inv α ▸ inv_pos.mpr hα_pos
  set q : ℝ := α.toReal
  set Ff : ℝ → ℝ≥0∞ := fun t ↦
    (ENNReal.ofReal t ^ a_θ * μ.decreasingRearrangement (‖h ·‖ₑ) t) ^ q * (ENNReal.ofReal t)⁻¹
  have hmono : ∀ (S : Set ℝ) (m b : ℝ), MeasurableSet S → 0 < m →
      (∀ t ∈ S, 0 < t ∧ ENNReal.ofReal t ^ a_θ * μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
        ENNReal.ofReal (m * t ^ b)) →
      ∫⁻ t in S, Ff t ≤ ENNReal.ofReal (m ^ q) * ∫⁻ t in S, ENNReal.ofReal (t ^ (q * b - 1)) := by
    intro S m b hS hm hpt
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hS fun t htS ↦ ?_
    obtain ⟨ht0, hle⟩ := hpt t htS
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hle hα_pos.le) le_rfl).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos ht0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hm.le (by positivity), ← Real.rpow_mul ht0.le, ← Real.rpow_neg_one,
      mul_assoc, ← Real.rpow_add ht0]
    congr 2; ring
  have hIoo : ∫⁻ t in Ioo 0 t₀, Ff t ≤
      ENNReal.ofReal ((q * (a_θ - a₂))⁻¹ * (m₁ ^ (1 - θ) * m₂ ^ θ) ^ q) := by
    refine (hmono (Ioo 0 t₀) m₂ (a_θ - a₂) measurableSet_Ioo hm₂
      fun t ht ↦ ⟨ht.1, hpt₂ t ht.1⟩).trans_eq ?_
    rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith [mul_pos hα_pos hd₂]) ht₀.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [sub_add_cancel, ← hbal₂, Real.mul_rpow hm₂.le (by positivity), ← Real.rpow_mul ht₀.le,
      show t₀ ^ (q * (a_θ - a₂)) = t₀ ^ ((a_θ - a₂) * q) by rw [mul_comm]]
    field_simp [hα_pos.ne', hd₂.ne']
  have hIoi : ∫⁻ t in Ioi t₀, Ff t ≤
      ENNReal.ofReal ((q * (a₁ - a_θ))⁻¹ * (m₁ ^ (1 - θ) * m₂ ^ θ) ^ q) := by
    refine (hmono (Ioi t₀) m₁ (a_θ - a₁) measurableSet_Ioi hm₁
      fun t ht ↦ ⟨ht₀.trans ht, hpt₁ t (ht₀.trans ht)⟩).trans_eq ?_
    rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith [mul_pos hα_pos hd₁]) ht₀,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [sub_add_cancel, ← hbal₁, Real.mul_rpow hm₁.le (by positivity), ← Real.rpow_mul ht₀.le,
      show t₀ ^ (q * (a_θ - a₁)) = t₀ ^ ((a_θ - a₁) * q) by rw [mul_comm]]
    have hdiff : a_θ - a₁ ≠ 0 := by linarith
    field_simp [hα_pos.ne', hdiff]; ring
  have hsplit_set : Ioi (0 : ℝ) = Ioo 0 t₀ ∪ Ici t₀ := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun ht ↦ (lt_or_ge t t₀).imp (fun hlt ↦ ⟨ht, hlt⟩) id,
      fun hu ↦ hu.elim And.left ht₀.trans_le⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) t₀) (Ici t₀) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_ge hx2
  have hsum : ∫⁻ t in Ioi (0 : ℝ), Ff t ≤
      ENNReal.ofReal (((q * (a_θ - a₂))⁻¹ + (q * (a₁ - a_θ))⁻¹) *
        (m₁ ^ (1 - θ) * m₂ ^ θ) ^ q) := by
    rw [hsplit_set, lintegral_union measurableSet_Ici hdisj, setLIntegral_congr Ioi_ae_eq_Ici.symm]
    refine (add_le_add hIoo hIoi).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [eLorentzNorm_eq_lintegral_rpow h hrθ0 hα0 hαtop μ, ← haθ]
  refine (ENNReal.rpow_le_rpow hsum hα_inv.le).trans_eq ?_
  have hK_pos : 0 < (q * (a_θ - a₂))⁻¹ + (q * (a₁ - a_θ))⁻¹ := by positivity
  rw [ENNReal.ofReal_mul hK_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hα_inv.le,
    ENNReal.ofReal_rpow_of_pos hK_pos, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_mul (by positivity), ENNReal.toReal_inv, mul_inv_cancel₀ hα_pos.ne',
    Real.rpow_one]

/-- **General rearrangement interpolation:** for `0 < r₁ < r₂ ≤ ∞`,
`0 < θ < 1`, `0 < α ≤ ∞`, and `(r_θ⁻¹).toReal = (1 - θ) * (r₁⁻¹).toReal + θ * (r₂⁻¹).toReal`,
there exists a constant `C > 0` depending only on `r₁, r₂, θ, α` such that every a.e. strongly
measurable `h : X → F` with `‖h‖_{L^{r₁}} ≤ M₁` and `‖h‖_{L^{r₂, ∞}} ≤ M₂` satisfies
`‖h‖_{L^{r_θ, α}} ≤ ofReal C * M₁ ^ (1 - θ) * M₂ ^ θ`. -/
theorem exists_eLorentzNorm_le_of_eLpNorm_le_of_eLorentzNorm_top_le
    {X F : Type*} [MeasurableSpace X] [TopologicalSpace F] [ContinuousENorm F] (μ : Measure X)
    {r₁ r₂ r_θ α : ℝ≥0∞} {θ : ℝ} (hr₁0 : r₁ ≠ 0) (hr₁₂ : r₁ < r₂)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα0 : α ≠ 0)
    (hrθ : (r_θ⁻¹).toReal = (1 - θ) * (r₁⁻¹).toReal + θ * (r₂⁻¹).toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : X → F) (M₁ M₂ : ℝ≥0∞),
      AEStronglyMeasurable h μ → eLpNorm h r₁ μ ≤ M₁ → eLorentzNorm h r₂ ∞ μ ≤ M₂ →
      eLorentzNorm h r_θ α μ ≤ ENNReal.ofReal C * M₁ ^ (1 - θ) * M₂ ^ θ := by
  have hr₁top : r₁ ≠ ∞ := hr₁₂.ne_top
  have hr₂0 : r₂ ≠ 0 := (pos_iff_ne_zero.mpr hr₁0 |>.trans hr₁₂).ne'
  have hr₁_pos : 0 < r₁.toReal := ENNReal.toReal_pos hr₁0 hr₁top
  set a₁ : ℝ := (r₁⁻¹).toReal
  set a₂ : ℝ := (r₂⁻¹).toReal
  set a_θ : ℝ := (r_θ⁻¹).toReal
  have ha₁_pos : 0 < a₁ := by simp [a₁, ENNReal.toReal_inv, hr₁_pos]
  have ha₂_lt_a₁ : a₂ < a₁ := by
    rcases eq_or_ne r₂ ∞ with rfl | hr₂top
    · simpa [a₂] using ha₁_pos
    · have hr₁₂_real : r₁.toReal < r₂.toReal := (ENNReal.toReal_lt_toReal hr₁top hr₂top).mpr hr₁₂
      simpa [a₁, a₂, ENNReal.toReal_inv] using inv_strictAnti₀ hr₁_pos hr₁₂_real
  have hdiff_pos : 0 < a₁ - a₂ := sub_pos.mpr ha₂_lt_a₁
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have haθ_pos : 0 < a_θ := by
    rw [hrθ]
    exact add_pos_of_pos_of_nonneg (mul_pos h1θ_pos ha₁_pos)
      (mul_nonneg hθ0.le ENNReal.toReal_nonneg)
  have hrθ0 : r_θ ≠ 0 := fun h ↦ by simp [a_θ, h] at haθ_pos
  have haθ_sub2_pos : 0 < a_θ - a₂ := by rw [hrθ]; nlinarith
  have ha₁_subθ_pos : 0 < a₁ - a_θ := by rw [hrθ]; nlinarith
  set C : ℝ := if h : α = ∞ then 1 else
    ((α.toReal * (a_θ - a₂))⁻¹ + (α.toReal * (a₁ - a_θ))⁻¹) ^ (α.toReal)⁻¹
  have hC_pos : 0 < C := by
    by_cases hαtop : α = ∞
    · simp [C, hαtop]
    · have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
      have hK_pos : 0 < (α.toReal * (a_θ - a₂))⁻¹ + (α.toReal * (a₁ - a_θ))⁻¹ := by positivity
      simp only [C, hαtop, ↓reduceDIte]
      exact Real.rpow_pos_of_pos hK_pos _
  refine ⟨C, hC_pos, fun h M₁ M₂ hh hM₁ hM₂ ↦ ?_⟩
  rcases eq_or_ne M₁ 0 with rfl | hM₁0
  · have hzero : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖h ·‖ₑ) t = 0 := fun t ht ↦ by
      simpa using (decreasingRearrangement_enorm_le_eLpNorm_mul μ hh hr₁0 ht).trans
        (mul_le_mul' hM₁ le_rfl)
    simp [eLorentzNorm_eq_zero_of_decreasingRearrangement_eqOn hrθ0 hα0 μ hzero, h1θ_pos]
  rcases eq_or_ne M₂ 0 with rfl | hM₂0
  · have hzero : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖h ·‖ₑ) t = 0 := fun t ht ↦ by
      simpa using (decreasingRearrangement_enorm_le_eLorentzNorm_top_mul h hr₂0 ht μ).trans
        (mul_le_mul' hM₂ le_rfl)
    simp [eLorentzNorm_eq_zero_of_decreasingRearrangement_eqOn hrθ0 hα0 μ hzero, hθ0]
  rcases eq_or_ne M₁ ∞ with rfl | hM₁top
  · have hM₂_pow : M₂ ^ θ ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hM₂0, hθ0.not_gt]
    rw [ENNReal.top_rpow_of_pos h1θ_pos, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne',
      ENNReal.top_mul hM₂_pow]
    exact le_top
  rcases eq_or_ne M₂ ∞ with rfl | hM₂top
  · have hM₁_pow : ENNReal.ofReal C * M₁ ^ (1 - θ) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hM₁0, h1θ_pos.not_gt, hC_pos]
    rw [ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top hM₁_pow]
    exact le_top
  set m₁ : ℝ := M₁.toReal; set m₂ : ℝ := M₂.toReal
  have hm₁_pos : 0 < m₁ := ENNReal.toReal_pos hM₁0 hM₁top
  have hm₂_pos : 0 < m₂ := ENNReal.toReal_pos hM₂0 hM₂top
  have hm₁_eq : M₁ = ENNReal.ofReal m₁ := (ENNReal.ofReal_toReal hM₁top).symm
  have hm₂_eq : M₂ = ENNReal.ofReal m₂ := (ENNReal.ofReal_toReal hM₂top).symm
  obtain ⟨ht₀_pos, hm₂_t₀, hm₁_t₀⟩ := interp_rpow_balance hm₁_pos hm₂_pos hdiff_pos hrθ
  set t₀ : ℝ := (m₁ / m₂) ^ (a₁ - a₂)⁻¹
  have hpt : ∀ {M : ℝ≥0∞} {m a : ℝ}, 0 < m → M = ENNReal.ofReal m →
      (∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
        M * ENNReal.ofReal (t ^ (-a))) →
      ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ a_θ * μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
        ENNReal.ofReal (m * t ^ (a_θ - a)) := by
    intro M m a hm hMeq hbd t ht
    refine (mul_le_mul' le_rfl (hbd t ht)).trans_eq ?_
    rw [hMeq, ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_left_comm, ← Real.rpow_add ht, sub_eq_add_neg]
  have hpt₁ : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ a_θ * μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
      ENNReal.ofReal (m₁ * t ^ (a_θ - a₁)) :=
    hpt hm₁_pos hm₁_eq fun t ht ↦
      (decreasingRearrangement_enorm_le_eLpNorm_mul μ hh hr₁0 ht).trans (mul_le_mul' hM₁ le_rfl)
  have hpt₂ : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ a_θ * μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
      ENNReal.ofReal (m₂ * t ^ (a_θ - a₂)) :=
    hpt hm₂_pos hm₂_eq fun t ht ↦
      (decreasingRearrangement_enorm_le_eLorentzNorm_top_mul h hr₂0 ht μ).trans
        (mul_le_mul' hM₂ le_rfl)
  have hM_prod : ENNReal.ofReal (m₁ ^ (1 - θ) * m₂ ^ θ) = M₁ ^ (1 - θ) * M₂ ^ θ := by
    rw [hm₁_eq, hm₂_eq, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_pos hm₁_pos, ENNReal.ofReal_rpow_of_pos hm₂_pos]
  by_cases hαtop : α = ∞
  · subst hαtop
    simp only [C, ↓reduceDIte, ENNReal.ofReal_one, one_mul, ← hM_prod]
    rw [eLorentzNorm_top_right h hrθ0 μ]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    rcases le_or_gt t t₀ with htt₀ | ht₀t
    · refine (hpt₂ t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← hm₂_t₀]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.le htt₀ haθ_sub2_pos.le) hm₂_pos.le
    · refine (hpt₁ t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← hm₁_t₀]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht₀_pos ht₀t.le (by linarith : a_θ - a₁ ≤ 0)) hm₁_pos.le
  · refine (eLorentzNorm_interp_finite_pos μ h hrθ0 rfl hα0 hαtop hm₁_pos hm₂_pos ht₀_pos
      ha₁_subθ_pos haθ_sub2_pos hm₁_t₀ hm₂_t₀ hpt₁ hpt₂).trans_eq ?_
    dsimp only [C, a_θ]
    simp only [hαtop, ↓reduceDIte, hM_prod, mul_assoc]

/-- **Multiplier rearrangement interpolation:** version of
`exists_eLorentzNorm_le_of_eLpNorm_le_of_eLorentzNorm_top_le` factoring a shared `ℝ≥0∞` scale
`N` out of `(ofReal A * N) ^ (1 - θ) * (ofReal B * N) ^ θ`. -/
theorem exists_eLorentzNorm_le_const_mul_rpow_of_bounds
    {X F : Type*} [MeasurableSpace X] [TopologicalSpace F] [ContinuousENorm F] (μ : Measure X)
    {r₁ r₂ r_θ α : ℝ≥0∞} {θ : ℝ} (hr₁0 : r₁ ≠ 0) (hr₁₂ : r₁ < r₂)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα0 : α ≠ 0)
    (hrθ : (r_θ⁻¹).toReal = (1 - θ) * (r₁⁻¹).toReal + θ * (r₂⁻¹).toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B : ℝ}, 0 < A → 0 < B → ∀ (h : X → F) (N : ℝ≥0∞),
      AEStronglyMeasurable h μ →
      eLpNorm h r₁ μ ≤ ENNReal.ofReal A * N →
      eLorentzNorm h r₂ ∞ μ ≤ ENNReal.ofReal B * N →
      eLorentzNorm h r_θ α μ ≤ ENNReal.ofReal (C * A ^ (1 - θ) * B ^ θ) * N := by
  obtain ⟨C, hC, hinterp⟩ :=
    exists_eLorentzNorm_le_of_eLpNorm_le_of_eLorentzNorm_top_le (F := F) μ
      hr₁0 hr₁₂ hθ0 hθ1 hα0 hrθ
  refine ⟨C, hC, fun {A B} hA hB h N hh hM₁ hM₂ ↦ ?_⟩
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  refine (hinterp h (ENNReal.ofReal A * N) (ENNReal.ofReal B * N) hh hM₁ hM₂).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ.le, ENNReal.mul_rpow_of_nonneg _ _ hθ0.le,
    ENNReal.ofReal_rpow_of_pos hA, ENNReal.ofReal_rpow_of_pos hB,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hN : N ^ (1 - θ) * N ^ θ = N := by
    rw [← ENNReal.rpow_add_of_nonneg (1 - θ) θ h1θ.le hθ0.le, sub_add_cancel, ENNReal.rpow_one]
  calc ENNReal.ofReal C * (ENNReal.ofReal (A ^ (1 - θ)) * N ^ (1 - θ)) *
        (ENNReal.ofReal (B ^ θ) * N ^ θ)
      = ENNReal.ofReal C * ENNReal.ofReal (A ^ (1 - θ)) * ENNReal.ofReal (B ^ θ) *
          (N ^ (1 - θ) * N ^ θ) := by ring
    _ = ENNReal.ofReal C * ENNReal.ofReal (A ^ (1 - θ)) * ENNReal.ofReal (B ^ θ) * N := by
        rw [hN]

/-- **Bilinear Bessel potential rearrangement interpolation (Section 6.3):** if `𝒥_s` maps `L^p
× L^q` boundedly into `L^{r₁}` with constant `A`
and into `L^{r₂, ∞}` with constant `B` (`0 < r₁ < r₂ ≤ ∞`), then `𝒥_s` maps `L^p × L^q`
boundedly into `L^{r_θ, α}` with constant `C * A ^ (1 - θ) * B ^ θ`. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_interp_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) {p q r₁ r₂ r_θ α : ℝ≥0∞} {θ : ℝ}
    (hr₁0 : r₁ ≠ 0) (hr₁₂ : r₁ < r₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα0 : α ≠ 0)
    (hrθ : (r_θ⁻¹).toReal = (1 - θ) * (r₁⁻¹).toReal + θ * (r₂⁻¹).toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B : ℝ}, 0 < A → 0 < B → ∀ (f g : E → ℝ),
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBesselPotential s f g) r₁ volume ≤
        ENNReal.ofReal A * eLpNorm f p volume * eLpNorm g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r₂ ∞ volume ≤
        ENNReal.ofReal B * eLpNorm f p volume * eLpNorm g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r_θ α volume ≤
        ENNReal.ofReal (C * A ^ (1 - θ) * B ^ θ) * eLpNorm f p volume * eLpNorm g q volume := by
  obtain ⟨C, hC, hinterp⟩ :=
    exists_eLorentzNorm_le_const_mul_rpow_of_bounds (volume : Measure E) (F := ℝ)
      hr₁0 hr₁₂ hθ0 hθ1 hα0 hrθ
  refine ⟨C, hC, fun {A B} hA hB f g hf hg h₁ h₂ ↦ ?_⟩
  rw [mul_assoc (ENNReal.ofReal (C * A ^ (1 - θ) * B ^ θ))]
  exact hinterp hA hB (bilinearBesselPotential s f g) (eLpNorm f p volume * eLpNorm g q volume)
    (aestronglyMeasurable_bilinearBesselPotential hs hf hg)
    (by simpa only [mul_assoc] using h₁) (by simpa only [mul_assoc] using h₂)

end RearrangementInterpolation

/-! ### Unconditional Subcritical-Prism Corollaries -/

section SubcriticalPrism

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unconditional subcritical-prism Lorentz bound:** for `0 < s < dim E`, `1 ≤ p, q ≤ ∞` with
`IsSubcriticalLinftyExponent (dim E) s p q`, `0 < r < ∞` with
`(r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal`, and `0 < α ≤ ∞`, `𝒥_s` maps
`L^p(E) × L^q(E) → L^{r, α}(E)` boundedly. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_le_of_subcritical
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {p q r α : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq_sub : IsSubcriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (hr_lt : (r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal)
    (hα0 : α ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hr_inv_pos : 0 < (r⁻¹).toReal := by rw [ENNReal.toReal_inv]; exact inv_pos.mpr hr_pos
  have hpq_pos : 0 < (p⁻¹).toReal + (q⁻¹).toReal := hr_inv_pos.trans hr_lt
  set r₁ : ℝ≥0∞ := (p⁻¹ + q⁻¹)⁻¹
  have hp_inv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp1).ne'
  have hq_inv_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq1).ne'
  have hpq_top : p⁻¹ + q⁻¹ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hp_inv_top, hq_inv_top⟩
  have hpq_ne0 : p⁻¹ + q⁻¹ ≠ 0 := fun h0 ↦ by
    have hto := ENNReal.toReal_add hp_inv_top hq_inv_top
    rw [h0, ENNReal.toReal_zero] at hto
    linarith
  have hr₁0 : r₁ ≠ 0 := ENNReal.inv_ne_zero.mpr hpq_top
  have hr₁top : r₁ ≠ ∞ := ENNReal.inv_ne_top.mpr hpq_ne0
  have hr₁_lt_top : r₁ < ∞ := lt_top_iff_ne_top.mpr hr₁top
  have hr₁_leb : IsLebesgueExponent p q r₁ := by
    rw [isLebesgueExponent_iff, inv_inv, ENNReal.toReal_add hp_inv_top hq_inv_top]
  obtain ⟨A, hA, hbound₁⟩ :=
    exists_eLpNorm_bilinearBesselPotential_le_of_isLebesgueExponent
      (E := E) hs hsd hp1 hq1 hr₁0 hr₁_leb
  obtain ⟨B, hB, hbound₂⟩ :=
    exists_eLpNorm_bilinearBesselPotential_top_le_of_isSubcriticalLinftyExponent
      (E := E) hs hsd hp1 hq1 hpq_sub
  set θ : ℝ := 1 - (r⁻¹).toReal / ((p⁻¹).toReal + (q⁻¹).toReal)
  have hdiv_lt : (r⁻¹).toReal / ((p⁻¹).toReal + (q⁻¹).toReal) < 1 :=
    (div_lt_one hpq_pos).mpr hr_lt
  have hdiv_pos : 0 < (r⁻¹).toReal / ((p⁻¹).toReal + (q⁻¹).toReal) :=
    div_pos hr_inv_pos hpq_pos
  have hθ0 : 0 < θ := sub_pos.mpr hdiv_lt
  have hθ1 : θ < 1 := sub_lt_self 1 hdiv_pos
  have hrθ : (r⁻¹).toReal = (1 - θ) * (r₁⁻¹).toReal + θ * ((∞ : ℝ≥0∞)⁻¹).toReal := by
    have hr₁_inv : (r₁⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal := by
      rw [inv_inv, ENNReal.toReal_add hp_inv_top hq_inv_top]
    simp only [θ, hr₁_inv, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero]
    rw [sub_sub_cancel, div_mul_cancel₀ _ hpq_pos.ne']
  obtain ⟨C, hC, hinterp⟩ :=
    exists_eLorentzNorm_bilinearBesselPotential_interp_le
      (E := E) hs (p := p) (q := q) hr₁0 hr₁_lt_top hθ0 hθ1 hα0 hrθ
  refine ⟨C * A ^ (1 - θ) * B ^ θ, by positivity, fun f g hf hg ↦ ?_⟩
  refine hinterp hA hB f g hf hg (hbound₁ f g hf hg) ?_
  rw [eLorentzNorm_top_top_eq_eLpNormEssSup,
    ← eLpNorm_exponent_top (aestronglyMeasurable_bilinearBesselPotential hs hf hg)]
  exact hbound₂ f g hf hg

/-- **Unconditional subcritical-prism `MemLorentz` membership:** for `0 < s < dim E`,
`1 ≤ p, q ≤ ∞` with `IsSubcriticalLinftyExponent (dim E) s p q`, `0 < r < ∞` with
`(r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal`, and `0 < α ≤ ∞`, `f ∈ L^p(E)` and `g ∈ L^q(E)`
imply `𝒥_s(f, g) ∈ L^{r, α}(E)`. -/
theorem memLorentz_bilinearBesselPotential_of_subcritical
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {p q r α : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq_sub : IsSubcriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (hr_lt : (r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal)
    (hα0 : α ≠ 0) {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLorentz (bilinearBesselPotential s f g) r α volume := by
  obtain ⟨C, _, hbound⟩ :=
    exists_eLorentzNorm_bilinearBesselPotential_le_of_subcritical
      (E := E) hs hsd hp1 hq1 hpq_sub hr0 hrtop hr_lt hα0
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearBesselPotential hs
    hf.aestronglyMeasurable hg.aestronglyMeasurable, ?_⟩
  exact (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
      (memLp_iff.mp hg)

/-- **Unconditional subcritical-prism strong `L^r` bound (`α = r`):** for `0 < s < dim E`,
`1 ≤ p, q ≤ ∞` with `IsSubcriticalLinftyExponent (dim E) s p q`, and `0 < r < ∞` with
`(r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal`, `𝒥_s` maps `L^p(E) × L^q(E) → L^r(E)` boundedly. -/
theorem exists_eLpNorm_bilinearBesselPotential_le_of_subcritical
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq_sub : IsSubcriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (hr_lt : (r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_eLorentzNorm_bilinearBesselPotential_le_of_subcritical
      (E := E) hs hsd hp1 hq1 hpq_sub hr0 hrtop hr_lt hr0
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [← eLorentzNorm_same_eq_eLpNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg) r]
  exact hbound f g hf hg

/-- **Unconditional subcritical-prism `MemLp` membership (`α = r`):** for `0 < s < dim E`,
`1 ≤ p, q ≤ ∞` with `IsSubcriticalLinftyExponent (dim E) s p q`, and `0 < r < ∞` with
`(r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal`, `f ∈ L^p(E)` and `g ∈ L^q(E)` imply
`𝒥_s(f, g) ∈ L^r(E)`. -/
theorem memLp_bilinearBesselPotential_of_subcritical
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq_sub : IsSubcriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q)
    (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (hr_lt : (r⁻¹).toReal < (p⁻¹).toReal + (q⁻¹).toReal)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bilinearBesselPotential s f g) r volume :=
  (memLorentz_same_iff_memLp (bilinearBesselPotential s f g) r volume).mp
    (memLorentz_bilinearBesselPotential_of_subcritical hs hsd hp1 hq1 hpq_sub hr0 hrtop hr_lt hr0
      hf hg)

end SubcriticalPrism

end Papers.arxiv_2603_15962
