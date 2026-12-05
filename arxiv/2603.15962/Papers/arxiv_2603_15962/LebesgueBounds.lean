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
public import Papers.arxiv_2603_15962.DyadicBallAvg

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Strong-Type Lebesgue Bounds for Bilinear Bessel Potentials

Section 4 ("Strong-Type Lebesgue Bounds") of Ana Čolović and Xinyu Gao,
*Notes on Bilinear Bessel Potentials* (`arXiv:2603.15962v1`):

1. **General measure-kernel bilinear operators and Grafakos–Soria boundedness**
   (Section 4.1): for any finite Borel measure `μ` on `E × E` and
   `1 / p + 1 / q = 1 / r ≤ 1`, `bilinearMeasureConv μ` maps `L^p(E) × L^q(E)` into `L^r(E)` and
   `L^{r, ∞}(E)`.
2. **Banach-range strong-type bound** (Section 4.1): pushing forward
   `G_s(y) dy` along `y ↦ (y, -y)` yields `‖𝒥_s(f, g)‖_{L^r} ≤ ‖G_s‖_{L^1} ‖f‖_{L^p} ‖g‖_{L^q}`
   for `s > 0` whenever `1 / p + 1 / q = 1 / r ≤ 1`.
3. **Sub-`L^1` range and `L^1 × L^1 → L^{1/2}` endpoint** (Section 4.2): dyadic shell domination
   plus `DyadicBallAvg` bounds establish `L^p × L^q → L^r` for `1 ≤ p, q < ∞`, `r ≤ 1`.
4. **Full Lebesgue hyperplane `1 ≤ p, q ≤ ∞, 1 / p + 1 / q = 1 / r`** (Section 4.2): strong-type
   `L^p × L^q → L^r` boundedness, `MemLp` preservation, and a.e. integrability of the integrand.

## Main declarations

* `Papers.arxiv_2603_15962.bilinearMeasureConv`, `Papers.arxiv_2603_15962.eBilinearMeasureConv`,
  `Papers.arxiv_2603_15962.eLpNorm_bilinearMeasureConv_le`,
  `Papers.arxiv_2603_15962.eLorentzNorm_bilinearMeasureConv_top_le`,
  `Papers.arxiv_2603_15962.memLp_bilinearMeasureConv`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearMeasureConv_top`.
* `Papers.arxiv_2603_15962.eLpNorm_bilinearBesselPotential_le_of_le_one`,
  `Papers.arxiv_2603_15962.memLp_bilinearBesselPotential_of_le_one`.
* `Papers.arxiv_2603_15962.exists_eLpNorm_bilinearBesselPotential_one_one_oneHalf`,
  `Papers.arxiv_2603_15962.exists_eLpNorm_bilinearBesselPotential_le_of_isLebesgueExponent`,
  `Papers.arxiv_2603_15962.memLp_bilinearBesselPotential_of_isLebesgueExponent`,
  `Papers.arxiv_2603_15962.ae_integrable_bilinearBesselPotential`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * `\label{thm:grafakos-soria}`: `bilinearMeasureConv`, `eLpNorm_bilinearMeasureConv_le`,
    `eLorentzNorm_bilinearMeasureConv_top_le`, `memLp_bilinearMeasureConv`,
    `memLorentz_bilinearMeasureConv_top`.
  * `\label{cor:bessel-strong}`: `eLpNorm_bilinearBesselPotential_le_of_le_one`,
    `memLp_bilinearBesselPotential_of_le_one`.
  * Section 4.2 (lines 421–474): `exists_eLpNorm_bilinearBesselPotential_one_one_oneHalf`,
    `exists_eLpNorm_bilinearBesselPotential_le_of_isLebesgueExponent`,
    `memLp_bilinearBesselPotential_of_isLebesgueExponent`,
    `ae_integrable_bilinearBesselPotential`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Convolution ENNReal NNReal Real

/-! ### General Measure-Kernel Bilinear Convolution and Grafakos–Soria Boundedness -/

section MeasureConv

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- General **measure-kernel bilinear convolution operator**
`T_μ(f, g)(x) = ∫_{E × E} f(x - p.1) g(x - p.2) ∂μ(p)`. -/
def bilinearMeasureConv (μ : Measure (E × E)) (f g : E → ℝ) (x : E) : ℝ :=
  ∫ p : E × E, f (x - p.1) * g (x - p.2) ∂μ

/-- Definitional formula for `bilinearMeasureConv`. -/
theorem bilinearMeasureConv_def (μ : Measure (E × E)) (f g : E → ℝ) (x : E) :
    bilinearMeasureConv μ f g x = ∫ p : E × E, f (x - p.1) * g (x - p.2) ∂μ := by rfl

/-- Extended `ℝ≥0∞`-valued **measure-kernel bilinear convolution operator**
`T_μ^+(f, g)(x) = ∫⁻_{E × E} f(x - p.1) g(x - p.2) ∂μ(p)`. -/
def eBilinearMeasureConv (μ : Measure (E × E)) (f g : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ p : E × E, f (x - p.1) * g (x - p.2) ∂μ

/-- Definitional formula for `eBilinearMeasureConv`. -/
theorem eBilinearMeasureConv_def (μ : Measure (E × E)) (f g : E → ℝ≥0∞) (x : E) :
    eBilinearMeasureConv μ f g x = ∫⁻ p : E × E, f (x - p.1) * g (x - p.2) ∂μ := by rfl

/-- Extended norm domination `‖T_μ(f, g)(x)‖ₑ ≤ T_μ^+(‖f ·‖ₑ, ‖g ·‖ₑ)(x)`. -/
theorem enorm_bilinearMeasureConv_le_eBilinearMeasureConv (μ : Measure (E × E))
    (f g : E → ℝ) (x : E) :
    ‖bilinearMeasureConv μ f g x‖ₑ ≤
      eBilinearMeasureConv μ (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ) x := by
  rw [bilinearMeasureConv_def, eBilinearMeasureConv_def]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun _ ↦ by rw [eNorm_mul])

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

private lemma ae_ae_sub_sub_eq_of_sFinite {α : Type*} (μ : Measure (E × E)) [SFinite μ]
    {f₁ f₂ g₁ g₂ : E → α} (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    ∀ᵐ x : E ∂volume, ∀ᵐ p : E × E ∂μ,
      f₁ (x - p.1) = f₂ (x - p.1) ∧ g₁ (x - p.2) = g₂ (x - p.2) := by
  obtain ⟨Bf, hBf_sub, hBf_meas, hBf0⟩ := exists_measurable_superset_of_null hf
  obtain ⟨Bg, hBg_sub, hBg_meas, hBg0⟩ := exists_measurable_superset_of_null hg
  set S : Set (E × (E × E)) := {q | q.1 - q.2.1 ∈ Bf ∨ q.1 - q.2.2 ∈ Bg}
  have hS_meas : MeasurableSet S :=
    (hBf_meas.preimage (measurable_fst.sub (measurable_fst.comp measurable_snd))).union
      (hBg_meas.preimage (measurable_fst.sub (measurable_snd.comp measurable_snd)))
  have hS0 : (volume.prod μ) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    refine le_antisymm ((lintegral_mono fun p ↦ ?_).trans_eq lintegral_zero) bot_le
    have hsub : ((fun x : E ↦ (x, p)) ⁻¹' S) ⊆ ((· + (-p.1)) ⁻¹' Bf) ∪ ((· + (-p.2)) ⁻¹' Bg) := by
      rintro x (h1 | h2)
      · exact Or.inl (by simpa [sub_eq_add_neg] using h1)
      · exact Or.inr (by simpa [sub_eq_add_neg] using h2)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [measure_preimage_add_right, measure_preimage_add_right, hBf0, hBg0, add_zero]
  filter_upwards [(Measure.ae_prod_iff_ae_ae hS_meas.compl).mp (compl_mem_ae_iff.mpr hS0)]
    with x hx
  exact hx.mono fun _ hp ↦
    ⟨not_not.mp fun h1 ↦ hp (Or.inl (hBf_sub h1)), not_not.mp fun h2 ↦ hp (Or.inr (hBg_sub h2))⟩

/-- Almost-everywhere congruence of `bilinearMeasureConv` for s-finite `μ`. -/
theorem bilinearMeasureConv_congr_ae (μ : Measure (E × E)) [SFinite μ]
    {f₁ f₂ g₁ g₂ : E → ℝ} (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    bilinearMeasureConv μ f₁ g₁ =ᵐ[volume] bilinearMeasureConv μ f₂ g₂ := by
  filter_upwards [ae_ae_sub_sub_eq_of_sFinite μ hf hg] with x hx
  rw [bilinearMeasureConv_def, bilinearMeasureConv_def]
  exact integral_congr_ae (hx.mono fun _ hp ↦ by dsimp only; rw [hp.1, hp.2])

/-- Almost-everywhere congruence of `eBilinearMeasureConv` for s-finite `μ`. -/
theorem eBilinearMeasureConv_congr_ae (μ : Measure (E × E)) [SFinite μ]
    {f₁ f₂ g₁ g₂ : E → ℝ≥0∞} (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    eBilinearMeasureConv μ f₁ g₁ =ᵐ[volume] eBilinearMeasureConv μ f₂ g₂ := by
  filter_upwards [ae_ae_sub_sub_eq_of_sFinite μ hf hg] with x hx
  rw [eBilinearMeasureConv_def, eBilinearMeasureConv_def]
  exact lintegral_congr_ae (hx.mono fun _ hp ↦ by dsimp only; rw [hp.1, hp.2])

/-- Strong a.e.-measurability of `bilinearMeasureConv` for s-finite `μ`. -/
theorem aestronglyMeasurable_bilinearMeasureConv (μ : Measure (E × E)) [SFinite μ]
    {f g : E → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (bilinearMeasureConv μ f g) volume := by
  set f₀ := hf.mk f; set g₀ := hg.mk g
  have hmeas : StronglyMeasurable (bilinearMeasureConv μ f₀ g₀) := by
    rw [funext (bilinearMeasureConv_def μ f₀ g₀)]
    exact ((hf.stronglyMeasurable_mk.comp_measurable
      (measurable_fst.sub (measurable_fst.comp measurable_snd))).mul
      (hg.stronglyMeasurable_mk.comp_measurable
        (measurable_fst.sub (measurable_snd.comp measurable_snd)))).integral_prod_right'
  exact hmeas.aestronglyMeasurable.congr
    (bilinearMeasureConv_congr_ae μ hf.ae_eq_mk.symm hg.ae_eq_mk.symm)

/-- Almost-everywhere measurability of `eBilinearMeasureConv` for s-finite `μ`. -/
theorem aemeasurable_eBilinearMeasureConv (μ : Measure (E × E)) [SFinite μ]
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    AEMeasurable (eBilinearMeasureConv μ f g) volume := by
  set f₀ := hf.mk f; set g₀ := hg.mk g
  have hmeas : Measurable (eBilinearMeasureConv μ f₀ g₀) := by
    rw [funext (eBilinearMeasureConv_def μ f₀ g₀)]
    exact ((hf.measurable_mk.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))).mul
      (hg.measurable_mk.comp
        (measurable_fst.sub (measurable_snd.comp measurable_snd)))).lintegral_prod_right'
  exact hmeas.aemeasurable.congr
    (eBilinearMeasureConv_congr_ae μ hf.ae_eq_mk.symm hg.ae_eq_mk.symm)

/-- **Grafakos–Soria `L^p × L^q → L^r` inequality:** for any finite Borel measure `μ` on `E × E`
and `p⁻¹ + q⁻¹ = r⁻¹ ≤ 1`, `‖T_μ^+(f, g)‖_{L^r} ≤ μ(E × E) * ‖f‖_{L^p} * ‖g‖_{L^q}`. -/
theorem eLpNorm_eBilinearMeasureConv_le (μ : Measure (E × E)) [IsFiniteMeasure μ]
    {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr1 : r⁻¹ ≤ 1)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    eLpNorm (eBilinearMeasureConv μ f g) r volume ≤
      μ univ * eLpNorm f p volume * eLpNorm g q volume := by
  have hr_ge1 : 1 ≤ r := ENNReal.inv_le_one.mp hr1
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr_ge1).ne'
  rcases eq_or_ne r ∞ with rfl | hrtop
  · rcases add_eq_zero.mp (by simpa using hpqr : p⁻¹ + q⁻¹ = 0) with ⟨hp_inv, hq_inv⟩
    rcases ENNReal.inv_eq_zero.mp hp_inv with rfl; rcases ENNReal.inv_eq_zero.mp hq_inv with rfl
    set f₁ : E → ℝ≥0∞ := fun u ↦ min (f u) (eLpNorm f ∞ volume)
    set g₁ : E → ℝ≥0∞ := fun v ↦ min (g v) (eLpNorm g ∞ volume)
    have hf_eq : f =ᵐ[volume] f₁ :=
      (eLpNorm_exponent_top hf.aestronglyMeasurable ▸
        ae_le_eLpNormEssSup (f := f) (μ := volume)).mono fun _ hu ↦ (min_eq_left hu).symm
    have hg_eq : g =ᵐ[volume] g₁ :=
      (eLpNorm_exponent_top hg.aestronglyMeasurable ▸
        ae_le_eLpNormEssSup (f := g) (μ := volume)).mono fun _ hv ↦ (min_eq_left hv).symm
    rw [eLpNorm_congr_ae (eBilinearMeasureConv_congr_ae μ hf_eq hg_eq),
      eLpNorm_exponent_top (aemeasurable_eBilinearMeasureConv μ
        (hf.min aemeasurable_const) (hg.min aemeasurable_const)).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
    rw [eNorm_eq_self, eBilinearMeasureConv_def]
    calc ∫⁻ p : E × E, f₁ (x - p.1) * g₁ (x - p.2) ∂μ
        ≤ ∫⁻ _ : E × E, (eLpNorm f ∞ volume * eLpNorm g ∞ volume) ∂μ :=
          lintegral_mono fun _ ↦ mul_le_mul' (min_le_right _ _) (min_le_right _ _)
      _ = μ univ * eLpNorm f ∞ volume * eLpNorm g ∞ volume := by rw [lintegral_const]; ring
  · set f₀ := hf.mk f; set g₀ := hg.mk g
    rw [eLpNorm_congr_ae (eBilinearMeasureConv_congr_ae μ hf.ae_eq_mk hg.ae_eq_mk),
      eLpNorm_congr_ae hf.ae_eq_mk, eLpNorm_congr_ae hg.ae_eq_mk]
    have hf₀ : Measurable f₀ := hf.measurable_mk; have hg₀ : Measurable g₀ := hg.measurable_mk
    have hr_real : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr_ge1
    have hF_meas : Measurable (Function.uncurry fun (x : E) (p : E × E) ↦
        f₀ (x - p.1) * g₀ (x - p.2)) :=
      (hf₀.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))).mul
        (hg₀.comp (measurable_fst.sub (measurable_snd.comp measurable_snd)))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop
      (aemeasurable_eBilinearMeasureConv μ hf₀.aemeasurable hg₀.aemeasurable).aestronglyMeasurable]
    simp only [eNorm_eq_self, eBilinearMeasureConv_def]
    refine (TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure E)) (ν := μ)
      (f := fun x p ↦ f₀ (x - p.1) * g₀ (x - p.2)) hF_meas.aemeasurable hr_real).trans ?_
    have hht : ENNReal.HolderTriple p q r := ⟨hpqr⟩
    have hinner : ∀ x₀ : E × E,
        (∫⁻ x : E, (f₀ (x - x₀.1) * g₀ (x - x₀.2)) ^ r.toReal) ^ (1 / r.toReal) ≤
          eLpNorm f₀ p volume * eLpNorm g₀ q volume := fun x₀ ↦ by
      have hu : Measurable (fun x : E ↦ f₀ (x - x₀.1)) :=
        hf₀.comp (measurable_id.sub measurable_const)
      have hv : Measurable (fun x : E ↦ g₀ (x - x₀.2)) :=
        hg₀.comp (measurable_id.sub measurable_const)
      have hmp1 : MeasurePreserving (fun x : E ↦ x - x₀.1) volume volume := by
        simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-x₀.1)
      have hmp2 : MeasurePreserving (fun x : E ↦ x - x₀.2) volume volume := by
        simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-x₀.2)
      rw [show (∫⁻ x : E, (f₀ (x - x₀.1) * g₀ (x - x₀.2)) ^ r.toReal) ^ (1 / r.toReal) =
          eLpNorm ((fun x : E ↦ f₀ (x - x₀.1)) * (fun x : E ↦ g₀ (x - x₀.2))) r volume by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop (hu.mul hv).aestronglyMeasurable]
        simp [Pi.mul_apply]]
      refine (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := p) (q := q) (r := r)
        hu.aestronglyMeasurable hv.aestronglyMeasurable).trans_eq ?_
      change eLpNorm (f₀ ∘ fun x ↦ x - x₀.1) p volume *
        eLpNorm (g₀ ∘ fun x ↦ x - x₀.2) q volume = _
      rw [eLpNorm_comp_measurePreserving hf₀.aestronglyMeasurable hmp1,
        eLpNorm_comp_measurePreserving hg₀.aestronglyMeasurable hmp2]
    calc ∫⁻ x₀ : E × E,
          (∫⁻ x : E, (f₀ (x - x₀.1) * g₀ (x - x₀.2)) ^ r.toReal) ^ (1 / r.toReal) ∂μ
        ≤ ∫⁻ _ : E × E, (eLpNorm f₀ p volume * eLpNorm g₀ q volume) ∂μ := lintegral_mono hinner
      _ = μ univ * eLpNorm f₀ p volume * eLpNorm g₀ q volume := by rw [lintegral_const]; ring

/-- **Grafakos–Soria `L^p × L^q → L^r` bound** for real-valued inputs. -/
theorem eLpNorm_bilinearMeasureConv_le (μ : Measure (E × E)) [IsFiniteMeasure μ]
    {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr1 : r⁻¹ ≤ 1)
    {f g : E → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (bilinearMeasureConv μ f g) r volume ≤
      μ univ * eLpNorm f p volume * eLpNorm g q volume := by
  have hle : eLpNorm (bilinearMeasureConv μ f g) r volume ≤
      eLpNorm (eBilinearMeasureConv μ (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ)) r volume :=
    eLpNorm_mono_eNorm (aestronglyMeasurable_bilinearMeasureConv μ hf hg) fun x ↦ by
      simpa using enorm_bilinearMeasureConv_le_eBilinearMeasureConv μ f g x
  refine hle.trans ((eLpNorm_eBilinearMeasureConv_le μ hpqr hr1 hf.eNorm hg.eNorm).trans_eq ?_)
  rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg]

/-- **Grafakos–Soria `L^p × L^q → L^{r, ∞}` weak-type bound** for a finite Borel measure `μ`. -/
theorem eLorentzNorm_bilinearMeasureConv_top_le (μ : Measure (E × E)) [IsFiniteMeasure μ]
    {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr1 : r⁻¹ ≤ 1)
    {f g : E → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLorentzNorm (bilinearMeasureConv μ f g) r ∞ volume ≤
      μ univ * eLpNorm f p volume * eLpNorm g q volume :=
  ((eLorentzNorm_top_right_le_same _ r volume).trans_eq
    (eLorentzNorm_same_eq_eLpNorm (aestronglyMeasurable_bilinearMeasureConv μ hf hg) r)).trans
    (eLpNorm_bilinearMeasureConv_le μ hpqr hr1 hf hg)

/-- `MemLp` membership for `bilinearMeasureConv` when `p⁻¹ + q⁻¹ = r⁻¹ ≤ 1`. -/
theorem memLp_bilinearMeasureConv (μ : Measure (E × E)) [IsFiniteMeasure μ]
    {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr1 : r⁻¹ ≤ 1)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bilinearMeasureConv μ f g) r volume :=
  memLp_iff.mpr <| (eLpNorm_bilinearMeasureConv_le μ hpqr hr1
    hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (measure_lt_top μ univ) (memLp_iff.mp hf))
      (memLp_iff.mp hg)

/-- `MemLorentz` (`L^{r, ∞}`) membership for `bilinearMeasureConv` when `p⁻¹ + q⁻¹ = r⁻¹ ≤ 1`. -/
theorem memLorentz_bilinearMeasureConv_top (μ : Measure (E × E)) [IsFiniteMeasure μ]
    {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr1 : r⁻¹ ≤ 1)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLorentz (bilinearMeasureConv μ f g) r ∞ volume :=
  memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearMeasureConv μ
    hf.aestronglyMeasurable hg.aestronglyMeasurable,
    (eLorentzNorm_bilinearMeasureConv_top_le μ hpqr hr1
      hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt <|
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (measure_lt_top μ univ) (memLp_iff.mp hf))
        (memLp_iff.mp hg)⟩

/-! ### Banach-Range Strong-Type Bound for Bilinear Bessel Potentials (`r ≥ 1`) -/

private lemma eLpNorm_bilinearBesselPotential_le_eBilinear {s : ℝ} (hs : 0 < s) (r : ℝ≥0∞)
    {f g : E → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (bilinearBesselPotential s f g) r volume ≤
      eLpNorm (eBilinearBesselPotential s (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ)) r volume :=
  eLpNorm_mono_eNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg) fun x ↦ by
    simpa using enorm_bilinearBesselPotential_le_eBilinearBesselPotential hs f g x

/-- **Extended Banach-range strong-type bound:** for `s > 0` and `p⁻¹ + q⁻¹ = r⁻¹ ≤ 1`,
`‖𝒥_s^+(f, g)‖_{L^r} ≤ ‖G_s‖_{L^1} * ‖f‖_{L^p} * ‖g‖_{L^q}`. -/
theorem eLpNorm_eBilinearBesselPotential_le_of_le_one {s : ℝ} (hs : 0 < s)
    {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr1 : r⁻¹ ≤ 1)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    eLpNorm (eBilinearBesselPotential s f g) r volume ≤
      eLpNorm (besselKernel s : E → ℝ) 1 volume * eLpNorm f p volume * eLpNorm g q volume := by
  let w : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (besselKernel s y)
  have hw_ae : AEMeasurable w volume :=
    (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal
  let ν : Measure E := (volume : Measure E).withDensity w
  have hν_univ : ν univ = eLpNorm (besselKernel s : E → ℝ) 1 volume := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      eLpNorm_one_eq_lintegral_eNorm (integrable_besselKernel (E := E) hs).aestronglyMeasurable]
    exact lintegral_congr fun y ↦ (Real.eNorm_eq_ofReal (besselKernel_nonneg hs y)).symm
  have : IsFiniteMeasure ν :=
    ⟨by rw [hν_univ, eLpNorm_one_besselKernel (E := E) hs]; exact ENNReal.one_lt_top⟩
  let φ : E → E × E := fun y ↦ (y, -y)
  have hφ : Measurable φ := measurable_id.prodMk measurable_neg
  let μ : Measure (E × E) := ν.map φ
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν φ
  have hμ_univ : μ univ = eLpNorm (besselKernel s : E → ℝ) 1 volume := by
    rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, hν_univ]
  set f₀ := hf.mk f; set g₀ := hg.mk g
  rw [eLpNorm_congr_ae (eBilinearBesselPotential_congr_ae s hf.ae_eq_mk hg.ae_eq_mk),
    eLpNorm_congr_ae hf.ae_eq_mk, eLpNorm_congr_ae hg.ae_eq_mk]
  have hident : eBilinearBesselPotential s f₀ g₀ = eBilinearMeasureConv μ f₀ g₀ := by
    ext x
    have hprod_m : Measurable (fun q : E × E ↦ f₀ (x - q.1) * g₀ (x - q.2)) :=
      (hf.measurable_mk.comp (measurable_const.sub measurable_fst)).mul
        (hg.measurable_mk.comp (measurable_const.sub measurable_snd))
    dsimp only [μ, ν]
    rw [eBilinearMeasureConv_def, lintegral_map hprod_m hφ, eBilinearBesselPotential_def]
    change (∫⁻ y : E, ENNReal.ofReal (besselKernel s y) * f₀ (x - y) * g₀ (x + y)) =
      ∫⁻ y : E, ((fun q : E × E ↦ f₀ (x - q.1) * g₀ (x - q.2)) ∘ φ) y ∂(volume.withDensity w)
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_ae (hprod_m.comp hφ).aemeasurable]
    exact lintegral_congr fun y ↦ by
      dsimp only [Pi.mul_apply, Function.comp_apply, φ, w]; rw [sub_neg_eq_add, mul_assoc]
  rw [hident, ← hμ_univ]
  exact eLpNorm_eBilinearMeasureConv_le μ hpqr hr1
    hf.measurable_mk.aemeasurable hg.measurable_mk.aemeasurable

/-- **Banach-range strong-type bound:** for `s > 0` (in particular `0 < s < dim E`) and
`p⁻¹ + q⁻¹ = r⁻¹ ≤ 1`, `‖𝒥_s(f, g)‖_{L^r} ≤ ‖G_s‖_{L^1} * ‖f‖_{L^p} * ‖g‖_{L^q}`. -/
theorem eLpNorm_bilinearBesselPotential_le_of_le_one {s : ℝ} (hs : 0 < s)
    {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr1 : r⁻¹ ≤ 1)
    {f g : E → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (bilinearBesselPotential s f g) r volume ≤
      eLpNorm (besselKernel s : E → ℝ) 1 volume * eLpNorm f p volume * eLpNorm g q volume := by
  refine (eLpNorm_bilinearBesselPotential_le_eBilinear hs r hf hg).trans
    ((eLpNorm_eBilinearBesselPotential_le_of_le_one hs hpqr hr1 hf.eNorm hg.eNorm).trans_eq ?_)
  rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg]

/-- Weak-`L^r` (`L^{r, ∞}`) bound for `bilinearBesselPotential` when `p⁻¹ + q⁻¹ = r⁻¹ ≤ 1`. -/
theorem eLorentzNorm_bilinearBesselPotential_top_le_of_le_one {s : ℝ} (hs : 0 < s)
    {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr1 : r⁻¹ ≤ 1)
    {f g : E → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
      eLpNorm (besselKernel s : E → ℝ) 1 volume * eLpNorm f p volume * eLpNorm g q volume :=
  ((eLorentzNorm_top_right_le_same _ r volume).trans_eq
    (eLorentzNorm_same_eq_eLpNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg) r)).trans
    (eLpNorm_bilinearBesselPotential_le_of_le_one hs hpqr hr1 hf hg)

/-- `MemLp` strong-type boundedness of `bilinearBesselPotential` when `p⁻¹ + q⁻¹ = r⁻¹ ≤ 1`. -/
theorem memLp_bilinearBesselPotential_of_le_one {s : ℝ} (hs : 0 < s)
    {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr1 : r⁻¹ ≤ 1)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bilinearBesselPotential s f g) r volume := by
  rw [memLp_iff]
  refine (eLpNorm_bilinearBesselPotential_le_of_le_one hs hpqr hr1
    hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt ?_
  rw [eLpNorm_one_besselKernel (E := E) hs, one_mul]
  exact ENNReal.mul_lt_top (memLp_iff.mp hf) (memLp_iff.mp hg)

/-- `MemLorentz` (`L^{r, ∞}`) corollary for `bilinearBesselPotential` when `p⁻¹ + q⁻¹ = r⁻¹ ≤ 1`. -/
theorem memLorentz_bilinearBesselPotential_top_of_le_one {s : ℝ} (hs : 0 < s)
    {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr1 : r⁻¹ ≤ 1)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLorentz (bilinearBesselPotential s f g) r ∞ volume := by
  rw [memLorentz_iff]
  refine ⟨aestronglyMeasurable_bilinearBesselPotential hs
    hf.aestronglyMeasurable hg.aestronglyMeasurable, ?_⟩
  refine (eLorentzNorm_bilinearBesselPotential_top_le_of_le_one hs hpqr hr1
    hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt ?_
  rw [eLpNorm_one_besselKernel (E := E) hs, one_mul]
  exact ENNReal.mul_lt_top (memLp_iff.mp hf) (memLp_iff.mp hg)

end MeasureConv

/-! ### Sub-`L^1` Range, `L^1 × L^1 → L^{1/2}`, and Full Lebesgue Hyperplane -/

private lemma ennreal_tsum_rpow_le {ι : Type*} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (c : ι → ℝ≥0∞) :
    (∑' k : ι, c k) ^ θ ≤ ∑' k : ι, c k ^ θ := by
  have hfin : ∀ F : Finset ι, (∑ k ∈ F, c k) ^ θ ≤ ∑ k ∈ F, c k ^ θ := fun F ↦ by
    classical
    induction F using Finset.induction_on with
    | empty => simp [hθ0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hθ0.le hθ1).trans (add_le_add_right ih _)
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hθ0]
  exact iSup_le fun F ↦ (hfin F).trans (sum_le_tsum F)

private lemma exists_dyadic_shell {t : ℝ} (ht : 0 < t) :
    ∃ k : ℤ, (2 : ℝ) ^ (-k - 1 : ℝ) ≤ t ∧ t < (2 : ℝ) ^ (-k : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set m : ℤ := ⌊Real.log t / Real.log 2⌋
  refine ⟨-(m + 1), ?_, ?_⟩
  · rw [show (-(-(m + 1) : ℤ) - 1 : ℝ) = (m : ℝ) by push_cast; ring,
      Real.rpow_def_of_pos zero_lt_two, mul_comm, ← Real.exp_log ht]
    exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp (Int.floor_le _))
  · rw [show (-(-(m + 1) : ℤ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
      Real.rpow_def_of_pos zero_lt_two, mul_comm, ← Real.exp_log ht]
    exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _))

/-- For `1 ≤ p`, `1 ≤ q`, and `r ≠ 0`, the real-reciprocal condition `IsLebesgueExponent p q r` is
equivalent to the exact `ℝ≥0∞` reciprocal identity `p⁻¹ + q⁻¹ = r⁻¹` (including `p = q = r = ∞`). -/
theorem isLebesgueExponent_iff_inv_add_inv_eq {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hr0 : r ≠ 0) :
    IsLebesgueExponent p q r ↔ p⁻¹ + q⁻¹ = r⁻¹ := by
  have hp_inv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp1).ne'
  have hq_inv_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq1).ne'
  have hr_inv_top : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hr0
  have hpq_top : p⁻¹ + q⁻¹ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hp_inv_top, hq_inv_top⟩
  rw [isLebesgueExponent_iff, ← ENNReal.toReal_add hp_inv_top hq_inv_top,
    ENNReal.toReal_eq_toReal_iff' hr_inv_top hpq_top, eq_comm]

section SubOneAndHyperplane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eBilinearBesselPotential_le_tsum_eBilinearBallAvg {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (f g : E → ℝ≥0∞) (x : E),
      eBilinearBesselPotential s f g x ≤
        ∑' k : ℤ, ENNReal.ofReal (C₀ * dyadicBesselWeight (Module.finrank ℝ E : ℝ) s k) *
          eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp (hs.trans hsd))
  obtain ⟨C₁, hC₁, hriesz⟩ := exists_besselKernel_le_riesz (E := E) hs hsd
  obtain ⟨C₂, _, hexp⟩ := exists_besselKernel_le_exp (E := E) hs
  set C₀ : ℝ := max C₁ C₂
  have hC₀ : 0 < C₀ := lt_max_of_lt_left hC₁
  refine ⟨C₀, hC₀, fun f g x ↦ ?_⟩
  let A : ℤ → Set E := fun k ↦ {y : E | (2 : ℝ) ^ (-k - 1 : ℝ) ≤ ‖y‖ ∧ ‖y‖ < (2 : ℝ) ^ (-k : ℝ)}
  have hcover : ({0} : Set E)ᶜ ⊆ ⋃ k : ℤ, A k := fun y hy ↦
    let ⟨k, hk1, hk2⟩ := exists_dyadic_shell (norm_pos_iff.mpr hy); mem_iUnion.mpr ⟨k, hk1, hk2⟩
  have hae0 : ∀ᵐ y : E ∂volume, y ∈ ({0} : Set E)ᶜ :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : E))
  have hrestrict : (∫⁻ y : E, ENNReal.ofReal (besselKernel s y) * f (x - y) * g (x + y)) =
      ∫⁻ y in ({0} : Set E)ᶜ, ENNReal.ofReal (besselKernel s y) * f (x - y) * g (x + y) := by
    rw [Measure.restrict_eq_self_of_ae_mem hae0]
  rw [eBilinearBesselPotential_def, hrestrict]
  refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans ?_)
  refine Summable.tsum_le_tsum (fun k ↦ ?_) CompleteLattice.summable CompleteLattice.summable
  have hker_shell : ∀ y ∈ A k,
      besselKernel s y ≤ C₀ * dyadicBesselWeight d s k := fun y ⟨hy1, _⟩ ↦ by
    have hy_ne : y ≠ 0 := norm_pos_iff.mp ((Real.rpow_pos_of_pos zero_lt_two _).trans_le hy1)
    by_cases hk : 0 ≤ k
    · rw [dyadicBesselWeight_of_nonneg d s hk]
      have hrp : ‖y‖ ^ (s - d) ≤ ((2 : ℝ) ^ (-k - 1 : ℝ)) ^ (s - d) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _) hy1 (sub_neg.mpr hsd).le
      rw [← Real.rpow_mul zero_le_two,
        show (-k - 1 : ℝ) * (s - d) = ((k : ℝ) + 1) * (d - s) by ring] at hrp
      exact (hriesz y hy_ne).trans (mul_le_mul (le_max_left _ _) hrp (by positivity) hC₀.le)
    · rw [dyadicBesselWeight_of_neg d s (not_le.mp hk)]
      have hk_ge : (0 : ℝ) ≤ -k - 1 := by
        have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        linarith
      have hy_ge1 : 1 ≤ ‖y‖ :=
        ((Real.rpow_zero 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two hk_ge)).trans
          hy1
      have hexp_le : Real.exp (-‖y‖ / 2) ≤ Real.exp (-(2 : ℝ) ^ (-(k : ℝ)) / 4) := by
        apply Real.exp_le_exp.mpr
        have hpow : (2 : ℝ) ^ (-k - 1 : ℝ) = (2 : ℝ) ^ (-(k : ℝ)) / 2 := by
          rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg_one]; ring
        linarith
      exact (hexp y hy_ge1).trans (mul_le_mul (le_max_right _ _) hexp_le (by positivity) hC₀.le)
  have hsub_ball : A k ⊆ ball (0 : E) ((2 : ℝ) ^ (-(k : ℝ))) := fun y hy ↦ by simpa using hy.2
  calc ∫⁻ y in A k, ENNReal.ofReal (besselKernel s y) * f (x - y) * g (x + y)
      ≤ ∫⁻ y in A k,
          ENNReal.ofReal (C₀ * dyadicBesselWeight d s k) * (f (x - y) * g (x + y)) := by
        refine setLIntegral_mono' ((measurableSet_le measurable_const measurable_norm).inter
          (measurableSet_lt measurable_norm measurable_const)) fun y hy ↦ ?_
        rw [mul_assoc]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hker_shell y hy)) le_rfl
    _ ≤ ∫⁻ y in ball (0 : E) ((2 : ℝ) ^ (-(k : ℝ))),
          ENNReal.ofReal (C₀ * dyadicBesselWeight d s k) * (f (x - y) * g (x + y)) :=
        lintegral_mono_set hsub_ball
    _ = ENNReal.ofReal (C₀ * dyadicBesselWeight d s k) *
          eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eBilinearBallAvg_def]

/-- **Sub-`L^1` strong-type bound for `eBilinearBesselPotential` (`r ≤ 1`):**
for `0 < s < dim E`, `1 ≤ p, q < ∞`, `p⁻¹ + q⁻¹ = r⁻¹`, and `r ≤ 1`, there exists `C > 0`
such that `‖𝒥_s^+(f, g)‖_{L^r} ≤ ofReal C * ‖f‖_{L^p} * ‖g‖_{L^q}`. -/
theorem exists_eLpNorm_eBilinearBesselPotential_le_of_le_one_sub {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) (hq1 : 1 ≤ q) (hqtop : q ≠ ∞)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hr_le : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLpNorm (eBilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hr_inv_ne_top : r⁻¹ ≠ ∞ := hpqr ▸
    ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hp0, ENNReal.inv_ne_top.mpr hq0⟩
  have hr0 : r ≠ 0 := fun h ↦ hr_inv_ne_top (by simp [h])
  have hr_inv_ne0 : r⁻¹ ≠ 0 := hpqr ▸ add_ne_zero.mpr (.inl (ENNReal.inv_ne_zero.mpr hptop))
  have hrtop : r ≠ ∞ := fun h ↦ hr_inv_ne0 (by simp [h])
  set θ : ℝ := r.toReal
  have hθ0 : 0 < θ := ENNReal.toReal_pos hr0 hrtop
  have hθ1 : θ ≤ 1 := by simpa [θ] using ENNReal.toReal_mono ENNReal.one_ne_top hr_le
  obtain ⟨C₀, hC₀, hshell⟩ :=
    eBilinearBesselPotential_le_tsum_eBilinearBallAvg (E := E) hs hsd
  obtain ⟨C₁, hC₁, hball⟩ := exists_eLpNorm_eBilinearBallAvg_le (E := E)
    hp1 hptop hq1 hqtop hpqr hr_le
  let w : ℤ → ℝ := fun k ↦
    (C₀ * C₁) ^ θ * (dyadicBesselWeight d s k * (2 : ℝ) ^ (-(k : ℝ) * d)) ^ θ
  have hw_sum : Summable w :=
    (summable_dyadicBesselWeight_mul_rpow (d := d) hs hθ0).mul_left _
  have hw_nonneg : ∀ k : ℤ, 0 ≤ w k := fun k ↦ by
    dsimp only [w]; have := (dyadicBesselWeight_pos d s k).le; positivity
  have hw0_pos : 0 < w 0 := by
    dsimp only [w]; have := dyadicBesselWeight_pos d s 0; positivity
  set S : ℝ := ∑' k : ℤ, w k
  have hS_pos : 0 < S := lt_of_lt_of_le hw0_pos (hw_sum.le_tsum 0 fun k _ ↦ hw_nonneg k)
  refine ⟨S ^ (1 / θ), Real.rpow_pos_of_pos hS_pos _, fun f g hf hg ↦ ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop
    (aemeasurable_eBilinearBesselPotential hs hf hg).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  have hpt : ∀ x : E, (eBilinearBesselPotential s f g x) ^ θ ≤
      ∑' k : ℤ, ENNReal.ofReal (C₀ * dyadicBesselWeight d s k) ^ θ *
        (eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x) ^ θ := fun x ↦
    ((ENNReal.rpow_le_rpow (hshell f g x) hθ0.le).trans (ennreal_tsum_rpow_le hθ0 hθ1 _)).trans_eq
      (tsum_congr fun _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hθ0.le)
  have hmeas_term : ∀ k : ℤ, AEMeasurable
      (fun x : E ↦ ENNReal.ofReal (C₀ * dyadicBesselWeight d s k) ^ θ *
        (eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x) ^ θ) volume := fun _ ↦
    aemeasurable_const.mul ((aemeasurable_eBilinearBallAvg _ hf hg).pow_const θ)
  have hlin : ∫⁻ x : E, (eBilinearBesselPotential s f g x) ^ θ ≤
      ENNReal.ofReal S * (eLpNorm f p volume) ^ θ * (eLpNorm g q volume) ^ θ := by
    calc ∫⁻ x : E, (eBilinearBesselPotential s f g x) ^ θ
        ≤ ∑' k : ℤ, ∫⁻ x : E, ENNReal.ofReal (C₀ * dyadicBesselWeight d s k) ^ θ *
            (eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x) ^ θ :=
          (lintegral_mono hpt).trans_eq (lintegral_tsum hmeas_term)
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (w k) *
            ((eLpNorm f p volume) ^ θ * (eLpNorm g q volume) ^ θ) := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_)
            CompleteLattice.summable CompleteLattice.summable
          rw [lintegral_const_mul'' _ ((aemeasurable_eBilinearBallAvg _ hf hg).pow_const θ)]
          have hR_pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
          have hb := hball ((2 : ℝ) ^ (-(k : ℝ))) hR_pos f g hf hg
          have hBk_pow : (∫⁻ x : E, (eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x) ^ θ) =
              (eLpNorm (eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g) r volume) ^ θ := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop
                (aemeasurable_eBilinearBallAvg _ hf hg).aestronglyMeasurable,
              ← ENNReal.rpow_mul, one_div_mul_cancel hθ0.ne', ENNReal.rpow_one]
            simp [θ]
          rw [hBk_pow]
          have hb_pow : (eLpNorm (eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g) r volume) ^ θ ≤
              ENNReal.ofReal (C₁ * ((2 : ℝ) ^ (-(k : ℝ))) ^ d) ^ θ *
                ((eLpNorm f p volume) ^ θ * (eLpNorm g q volume) ^ θ) := by
            refine (ENNReal.rpow_le_rpow hb hθ0.le).trans_eq ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.mul_rpow_of_nonneg _ _ hθ0.le,
              mul_assoc]
          refine (mul_le_mul_of_nonneg_left hb_pow bot_le).trans_eq ?_
          rw [← mul_assoc]; congr 1
          have hdw := dyadicBesselWeight_pos d s k
          rw [ENNReal.ofReal_rpow_of_pos (mul_pos hC₀ hdw),
            ENNReal.ofReal_rpow_of_pos (mul_pos hC₁ (Real.rpow_pos_of_pos hR_pos d)),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [w]
          rw [← Real.rpow_mul zero_le_two, ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; ring
      _ = ENNReal.ofReal S * (eLpNorm f p volume) ^ θ * (eLpNorm g q volume) ^ θ := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_sum, mul_assoc]
  refine (ENNReal.rpow_le_rpow hlin (one_div_pos.mpr hθ0).le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hθ0).le,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hθ0).le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos hS_pos]

/-- **`L^1 × L^1 → L^{1/2}` boundedness of `bilinearBesselPotential` for `0 < s < dim E`.** -/
theorem exists_eLpNorm_bilinearBesselPotential_one_one_oneHalf {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBesselPotential s f g) (1 / 2) volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g 1 volume := by
  have hpqr : (1 : ℝ≥0∞)⁻¹ + (1 : ℝ≥0∞)⁻¹ = ((1 : ℝ≥0∞) / 2)⁻¹ := by
    rw [ENNReal.inv_div (.inl ENNReal.ofNat_ne_top) (.inl two_ne_zero)]; norm_num
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_eBilinearBesselPotential_le_of_le_one_sub (E := E) hs
    hsd le_rfl ENNReal.one_ne_top le_rfl ENNReal.one_ne_top hpqr
    (ENNReal.div_le_of_le_mul (by norm_num))
  refine ⟨C, hC, fun f g hf hg ↦ (eLpNorm_bilinearBesselPotential_le_eBilinear hs _ hf hg).trans ?_⟩
  exact (hbound _ _ hf.eNorm hg.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg])

/-- `MemLp` (`L^1 × L^1 → L^{1/2}`) boundedness of `bilinearBesselPotential` for `0 < s < dim E`. -/
theorem memLp_bilinearBesselPotential_one_one_oneHalf {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {f g : E → ℝ}
    (hf : MemLp f 1 volume) (hg : MemLp g 1 volume) :
    MemLp (bilinearBesselPotential s f g) (1 / 2) volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLpNorm_bilinearBesselPotential_one_one_oneHalf (E := E) hs hsd
  exact memLp_iff.mpr <| (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
      (memLp_iff.mp hg)

/-- **Extended full Lebesgue-hyperplane bound** (`1 ≤ p, q ≤ ∞`, `p⁻¹ + q⁻¹ = r⁻¹`). -/
theorem exists_eLpNorm_eBilinearBesselPotential_le_of_inv_add_inv_eq {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hpqr : p⁻¹ + q⁻¹ = r⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLpNorm (eBilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  rcases le_or_gt r⁻¹ 1 with hr1 | hr1
  · refine ⟨1, zero_lt_one, fun f g hf hg ↦ ?_⟩
    rw [ENNReal.ofReal_one, ← eLpNorm_one_besselKernel (E := E) hs]
    exact eLpNorm_eBilinearBesselPotential_le_of_le_one hs hpqr hr1 hf hg
  · have hptop : p ≠ ∞ := fun h ↦ hr1.not_ge (hpqr ▸ by simpa [h] using ENNReal.inv_le_one.mpr hq1)
    have hqtop : q ≠ ∞ := fun h ↦ hr1.not_ge (hpqr ▸ by simpa [h] using ENNReal.inv_le_one.mpr hp1)
    exact exists_eLpNorm_eBilinearBesselPotential_le_of_le_one_sub
      hs hsd hp1 hptop hq1 hqtop hpqr (ENNReal.one_le_inv.mp hr1.le)

/-- **Real full Lebesgue-hyperplane bound** (`1 ≤ p, q ≤ ∞`, `p⁻¹ + q⁻¹ = r⁻¹`). -/
theorem exists_eLpNorm_bilinearBesselPotential_le_of_inv_add_inv_eq {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hpqr : p⁻¹ + q⁻¹ = r⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_eBilinearBesselPotential_le_of_inv_add_inv_eq (E := E)
    hs hsd hp1 hq1 hpqr
  refine ⟨C, hC, fun f g hf hg ↦ (eLpNorm_bilinearBesselPotential_le_eBilinear hs r hf hg).trans ?_⟩
  exact (hbound _ _ hf.eNorm hg.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg])

/-- **Extended full Lebesgue-hyperplane bound** under `IsLebesgueExponent p q r`. -/
theorem exists_eLpNorm_eBilinearBesselPotential_le_of_isLebesgueExponent {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hr0 : r ≠ 0) (hpqr : IsLebesgueExponent p q r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLpNorm (eBilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume :=
  exists_eLpNorm_eBilinearBesselPotential_le_of_inv_add_inv_eq hs hsd hp1 hq1
    ((isLebesgueExponent_iff_inv_add_inv_eq hp1 hq1 hr0).mp hpqr)

/-- **Full Lebesgue-hyperplane strong-type bound** for `bilinearBesselPotential`. -/
theorem exists_eLpNorm_bilinearBesselPotential_le_of_isLebesgueExponent {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hr0 : r ≠ 0) (hpqr : IsLebesgueExponent p q r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume :=
  exists_eLpNorm_bilinearBesselPotential_le_of_inv_add_inv_eq hs hsd hp1 hq1
    ((isLebesgueExponent_iff_inv_add_inv_eq hp1 hq1 hr0).mp hpqr)

/-- `MemLp` boundedness of `bilinearBesselPotential` across the full Lebesgue hyperplane. -/
theorem memLp_bilinearBesselPotential_of_isLebesgueExponent {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hr0 : r ≠ 0) (hpqr : IsLebesgueExponent p q r)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bilinearBesselPotential s f g) r volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLpNorm_bilinearBesselPotential_le_of_isLebesgueExponent (E := E)
    hs hsd hp1 hq1 hr0 hpqr
  exact memLp_iff.mpr <| (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
      (memLp_iff.mp hg)

/-- **Almost-everywhere integrability of the bilinear Bessel potential integrand:**
for `0 < s < dim E`, `1 ≤ p, q ≤ ∞`, `f ∈ L^p(E)`, and `g ∈ L^q(E)`, for a.e. `x ∈ E` the map
`y ↦ G_s(y) f(x - y) g(x + y)` is Lebesgue integrable on `E`. -/
theorem ae_integrable_bilinearBesselPotential {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    ∀ᵐ x : E ∂volume,
      Integrable (fun y : E ↦ besselKernel s y * f (x - y) * g (x + y)) volume := by
  set r : ℝ≥0∞ := (p⁻¹ + q⁻¹)⁻¹
  have hpq_top : p⁻¹ + q⁻¹ ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp1).ne',
      ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq1).ne'⟩
  have hr0 : r ≠ 0 := ENNReal.inv_ne_zero.mpr hpq_top
  obtain ⟨C, _, hbound⟩ := exists_eLpNorm_eBilinearBesselPotential_le_of_inv_add_inv_eq (E := E)
    hs hsd hp1 hq1 (inv_inv (p⁻¹ + q⁻¹)).symm
  have hfa : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hga : AEStronglyMeasurable g volume := hg.aestronglyMeasurable
  set H : E → ℝ≥0∞ := eBilinearBesselPotential s (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ)
  have hH_ae : AEMeasurable H volume := aemeasurable_eBilinearBesselPotential hs hfa.eNorm hga.eNorm
  have hH_lp : eLpNorm H r volume < ∞ := by
    refine (hbound _ _ hfa.eNorm hga.eNorm).trans_lt ?_
    rw [eLpNorm_eNorm f hfa, eLpNorm_eNorm g hga]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
      (memLp_iff.mp hg)
  have hae_fin : ∀ᵐ x : E ∂volume, H x < ∞ := by
    rcases eq_or_ne r ∞ with hrtop | hrtop
    · rw [hrtop, eLpNorm_exponent_top hH_ae.aestronglyMeasurable] at hH_lp
      exact (ae_le_eLpNormEssSup (f := H) (μ := volume)).mono fun _ hx ↦ hx.trans_lt hH_lp
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hH_ae.aestronglyMeasurable] at hH_lp
      simp only [eNorm_eq_self] at hH_lp
      have hlin_lt : ∫⁻ x : E, H x ^ r.toReal < ∞ := by
        by_contra htop; rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr_pos)] at hH_lp
        exact lt_irrefl ∞ hH_lp
      filter_upwards [ae_lt_top' (hH_ae.pow_const r.toReal) hlin_lt.ne] with x hx
      by_contra hx_top; rw [not_lt, top_le_iff] at hx_top
      rw [hx_top, ENNReal.top_rpow_of_pos hr_pos] at hx
      exact lt_irrefl ∞ hx
  filter_upwards [hae_fin] with x hx
  have hmp_sub : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  refine ⟨(((integrable_besselKernel (E := E) hs).aestronglyMeasurable.mul
    (hfa.comp_quasiMeasurePreserving hmp_sub.quasiMeasurePreserving)).mul
    (hga.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume x).quasiMeasurePreserving)), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (∫⁻ y : E, ‖besselKernel s y * f (x - y) * g (x + y)‖ₑ) = H x := by
    dsimp only [H]; rw [eBilinearBesselPotential_def]
    exact lintegral_congr fun y ↦ by
      rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal (besselKernel_nonneg hs y)]
  rwa [heq]

end SubOneAndHyperplane

end Papers.arxiv_2603_15962
