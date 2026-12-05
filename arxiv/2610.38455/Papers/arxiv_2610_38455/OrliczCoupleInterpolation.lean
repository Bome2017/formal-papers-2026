module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Vali Siadat, Wilfredo Urbina-Romero,
   "Notes on Orlicz Spaces and Interpolation", arXiv:2610.38455,
   https://arxiv.org/abs/2610.38455v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrliczSobolev.BanachSpace
public import PaperLib.Analysis.Interpolation.OrliczCalderon
public import PaperLib.Analysis.Interpolation.SteinWeiss
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2610_38455.YoungBanach
public import TauCeti.Analysis.Normed.Interpolation.KFunctional
public import TauCeti.Analysis.Normed.Interpolation.RealMethod

import PaperLib.Analysis.Interpolation.OrliczStein

/-!
# Compatible Orlicz Couples, Peetre's $K$-Functional, and Real & Complex Orlicz Interpolation

Formalization of Section 3 (*Interpolation of Orlicz spaces*) and the first half of Section 4
(*Real and Complex Interpolation*, `OrliczSpacesVali.tex`, lines 651–705) of M. Vali Siadat &
Wilfredo Urbina-Romero, *Notes on Orlicz Spaces and Interpolation* (`arXiv:2610.38455`), on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `orliczAmbientEmbed`, `coeFn_orliczAmbientEmbed`, `orliczAmbientEmbed_injective`,
  `orliczCompatibleCouple`.
* `orliczKFunctional`, `orliczKFunctional_def`, `orliczKFunctional_eq_iInf`,
  `orliczKFunctional_eq_iInf_paperLuxemburgNorm`, `orliczKFunctional_nonneg`,
  `orliczKFunctional_mono`, `concaveOn_orliczKFunctional`.
* `orlicz_real_interpolation_complete`, `orlicz_real_interpolation_norm_map_le`,
  `memOrlicz_interpNFunction_of_ae_le`, `orlicz_calderon_lozanovskii_norm_le`.
* `interpNFunction_rpow_eq`, `orliczSpace_rpow_norm_eq_eLpNorm`,
  `orliczSpaceRpowLinearIsometryEquiv`.
* `complexInterpYoungInv_eq`, `isNFunction_complexInterpYoung`,
  `isPaperYoungFunction_complexInterpYoung`, `nFunctionInv_complexInterpYoung_eq`,
  `satisfiesDelta2_complexInterpYoung`, `orlicz_complex_stein_interpolation_le`.

## Source correspondence

Corresponds to `OrliczSpacesVali.tex` (Sections 3–4, lines 651–705):
* Orlicz couples and operator interpolation (`OrliczSpacesVali.tex:655-661`):
  `orliczAmbientEmbed`, `orliczCompatibleCouple`, `orlicz_real_interpolation_norm_map_le`.
* Peetre's $K$-functional (`OrliczSpacesVali.tex:665-670`): `orliczKFunctional`,
  `orliczKFunctional_eq_iInf`, `orliczKFunctional_nonneg`, `orliczKFunctional_mono`,
  `concaveOn_orliczKFunctional`.
* Intermediate Orlicz norm & classical `L^p` example (`OrliczSpacesVali.tex:672-685`):
  `orlicz_calderon_lozanovskii_norm_le`, `interpNFunction_rpow_eq`,
  `orliczSpace_rpow_norm_eq_eLpNorm`, `orliczSpaceRpowLinearIsometryEquiv`.
* Complex interpolation (`OrliczSpacesVali.tex:687-702`): `complexInterpYoungInv_eq`,
  `isNFunction_complexInterpYoung`, `nFunctionInv_complexInterpYoung_eq`,
  `satisfiesDelta2_complexInterpYoung`, `orlicz_complex_stein_interpolation_le`.

## Formalization Notes

* Line 668 prints `|f_0|{L^{\Phi_0}} + t |f_1|{L^{\Phi_1}}` (missing double norm bars and
  subscript braces), line 674 prints `(L^{\Phi_0}, L^{\Phi_1}){\theta,q}`, and line 689 prints
  `[L^{\Phi_0}, L^{\Phi_1}]\theta`. Formalized via canonical Luxemburg norms `‖f₀‖`, `‖f₁‖` and
  `TauCeti.CompatibleCouple` interpolation functors.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_38455

section CompatibleOrliczCouple

private lemma exists_linear_le_add_nFunction {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → t ≤ T + Φ t := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 hΦ.tendsto_div_atTop 1)
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun t ht ↦ ?_⟩
  rcases le_or_gt t (max M 1) with hle | hgt
  · linarith [hΦ.nonneg t]
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hgt.le)
    have ht_le : t ≤ Φ t := by
      simpa using (le_div_iff₀ ht_pos).1 (hM t ((le_max_left M 1).trans hgt.le))
    linarith [le_max_right M 1]

private def nFunctionGrowthConst (Φ : ℝ → ℝ) [hΦ : Fact (IsNFunction Φ)] : ℝ :=
  (exists_linear_le_add_nFunction hΦ.out).choose

private lemma nFunctionGrowthConst_pos (Φ : ℝ → ℝ) [hΦ : Fact (IsNFunction Φ)] :
    0 < nFunctionGrowthConst Φ := (exists_linear_le_add_nFunction hΦ.out).choose_spec.1

private lemma le_nFunctionGrowthConst_add (Φ : ℝ → ℝ) [hΦ : Fact (IsNFunction Φ)]
    {t : ℝ} (ht : 0 ≤ t) : t ≤ nFunctionGrowthConst Φ + Φ t :=
  (exists_linear_le_add_nFunction hΦ.out).choose_spec.2 t ht

private lemma eLpNorm_one_sigmaFiniteDensity_le {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {μ : Measure α} [SigmaFinite μ]
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 1 (μ.withDensity (sigmaFiniteDensity μ)) ≤
      ENNReal.ofReal (nFunctionGrowthConst Φ + 1) * eLuxemburgNorm (toYoungFunction Φ) f μ := by
  set ρ := sigmaFiniteDensity μ; set T := nFunctionGrowthConst Φ
  have hT_pos : 0 < T := nFunctionGrowthConst_pos Φ
  have hT1_pos : 0 < T + 1 := by linarith
  have hρ_meas : Measurable ρ := measurable_sigmaFiniteDensity μ
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.mono_ac (withDensity_absolutelyContinuous μ ρ)),
    lintegral_withDensity_eq_lintegral_mul₀ hρ_meas.aemeasurable hf.eNorm]
  simp only [Pi.mul_apply]
  set e := eLuxemburgNorm (toYoungFunction Φ) f μ
  rcases eq_or_ne e 0 with he0 | he0
  · have hf0 := (eLuxemburgNorm_eq_zero_iff hΦ.out.isYoungFunction hf).1 he0
    have hae0 : (fun x ↦ ρ x * ‖f x‖ₑ) =ᵐ[μ] fun _ ↦ 0 :=
      hf0.mono fun x hx ↦ by simp [← ofReal_norm, hx]
    rw [lintegral_congr_ae hae0, lintegral_zero]; exact zero_le
  rcases eq_or_ne e ∞ with hetop | hetop
  · rw [hetop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hT1_pos).ne']; exact le_top
  lift e to ℝ≥0 using hetop with c hc
  have hc_pos : 0 < c := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 he0)
  have hint := (eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction hf hc_pos).1 hc.symm.le
  have hpt : ∀ x, ρ x * ‖f x‖ₑ ≤
      (c : ℝ≥0∞) * (ENNReal.ofReal T * ρ x + toYoungFunction Φ (‖f x‖₊ / c)) := fun x ↦ by
    have hlin : ‖f x‖ ≤ (c : ℝ) * (T + Φ (‖f x‖ / (c : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left
        (le_nFunctionGrowthConst_add Φ (div_nonneg (norm_nonneg (f x)) c.coe_nonneg)) c.coe_nonneg
      rwa [mul_div_cancel₀ _ (NNReal.coe_pos.2 hc_pos).ne'] at h1
    have h_enorm : ‖f x‖ₑ ≤ (c : ℝ≥0∞) * (ENNReal.ofReal T + toYoungFunction Φ (‖f x‖₊ / c)) := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hlin).trans_eq (by
        rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_add hT_pos.le (hΦ.out.nonneg _), toYoungFunction_apply,
          NNReal.coe_div, coe_nnNorm])
    calc ρ x * ‖f x‖ₑ
        ≤ ρ x * ((c : ℝ≥0∞) * (ENNReal.ofReal T + toYoungFunction Φ (‖f x‖₊ / c))) :=
          mul_le_mul_of_nonneg_left h_enorm zero_le
      _ = (c : ℝ≥0∞) * (ENNReal.ofReal T * ρ x + ρ x * toYoungFunction Φ (‖f x‖₊ / c)) := by ring
      _ ≤ (c : ℝ≥0∞) * (ENNReal.ofReal T * ρ x + 1 * toYoungFunction Φ (‖f x‖₊ / c)) := by
          gcongr; exact sigmaFiniteDensity_le_one μ x
      _ = (c : ℝ≥0∞) * (ENNReal.ofReal T * ρ x + toYoungFunction Φ (‖f x‖₊ / c)) := by rw [one_mul]
  calc ∫⁻ x, ρ x * ‖f x‖ₑ ∂μ
      ≤ ∫⁻ x, (c : ℝ≥0∞) * (ENNReal.ofReal T * ρ x + toYoungFunction Φ (‖f x‖₊ / c)) ∂μ :=
        lintegral_mono hpt
    _ = (c : ℝ≥0∞) * (ENNReal.ofReal T * ∫⁻ x, ρ x ∂μ +
          ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_add_left (hρ_meas.const_mul _), lintegral_const_mul _ hρ_meas]
    _ ≤ (c : ℝ≥0∞) * (ENNReal.ofReal T * 1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (lintegral_sigmaFiniteDensity_le_one μ) zero_le) hint) zero_le
    _ = ENNReal.ofReal (T + 1) * (c : ℝ≥0∞) := by
        rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hT_pos.le zero_le_one, mul_comm]

private lemma memLp_one_sigmaFiniteDensity {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [SigmaFinite μ] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] (f : OrliczSpace E Φ μ) :
    MemLp (f : α → E) 1 (μ.withDensity (sigmaFiniteDensity μ)) :=
  (eLpNorm_one_sigmaFiniteDensity_le (OrliczSpace.aestronglyMeasurable f)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (OrliczSpace.eLuxemburgNorm_lt_top f))

/-- Canonical continuous linear embedding of `OrliczSpace E Φ μ` into the weighted integrable
ambient space `Lp E 1 (μ.withDensity (sigmaFiniteDensity μ))`. -/
def orliczAmbientEmbed {𝕜 α E : Type*} [NormedField 𝕜] [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {μ : Measure α} [SigmaFinite μ] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] :
    OrliczSpace E Φ μ →L[𝕜] Lp E 1 (μ.withDensity (sigmaFiniteDensity μ)) := by
  have hac : μ.withDensity (sigmaFiniteDensity μ) ≪ μ := withDensity_absolutelyContinuous μ _
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_one_sigmaFiniteDensity f).toLp (f : α → E)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_one_sigmaFiniteDensity (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_one_sigmaFiniteDensity f).toLp f)
            ((memLp_one_sigmaFiniteDensity g).toLp g),
          (memLp_one_sigmaFiniteDensity f).coeFn_toLp,
          (memLp_one_sigmaFiniteDensity g).coeFn_toLp,
          hac.ae_le (OrliczSpace.coeFn_add f g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_one_sigmaFiniteDensity (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_one_sigmaFiniteDensity f).toLp f),
          (memLp_one_sigmaFiniteDensity f).coeFn_toLp,
          hac.ae_le (OrliczSpace.coeFn_smul c f)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    (nFunctionGrowthConst Φ + 1) fun f ↦ by
      have hT1_nn : 0 ≤ nFunctionGrowthConst Φ + 1 := by linarith [nFunctionGrowthConst_pos Φ]
      change ‖(memLp_one_sigmaFiniteDensity f).toLp (f : α → E)‖ ≤
        (nFunctionGrowthConst Φ + 1) * ‖f‖
      rw [Lp.norm_def, OrliczSpace.norm_def, luxemburgNorm_def,
        eLpNorm_congr_ae (memLp_one_sigmaFiniteDensity f).coeFn_toLp,
        ← ENNReal.toReal_ofReal hT1_nn, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (OrliczSpace.eLuxemburgNorm_ne_top f))
        (eLpNorm_one_sigmaFiniteDensity_le (OrliczSpace.aestronglyMeasurable f))

/-- The ambient `L¹` representative of `orliczAmbientEmbed f` agrees `μ`-a.e. with `f`. -/
theorem coeFn_orliczAmbientEmbed {𝕜 α E : Type*} [NormedField 𝕜] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure α} [SigmaFinite μ]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] (f : OrliczSpace E Φ μ) :
    (orliczAmbientEmbed (𝕜 := 𝕜) f : α → E) =ᵐ[μ] (f : α → E) := by
  have hae : ∀ᵐ x ∂μ.withDensity (sigmaFiniteDensity μ), orliczAmbientEmbed (𝕜 := 𝕜) f x = f x :=
    (memLp_one_sigmaFiniteDensity f).coeFn_toLp
  rw [ae_withDensity_iff (measurable_sigmaFiniteDensity μ)] at hae
  exact hae.mono fun x hx ↦ hx (sigmaFiniteDensity_pos μ x).ne'

/-- Injectivity of `orliczAmbientEmbed`, deduced from `0 < sigmaFiniteDensity μ x`. -/
theorem orliczAmbientEmbed_injective {𝕜 α E : Type*} [NormedField 𝕜] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure α} [SigmaFinite μ]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] :
    Function.Injective (orliczAmbientEmbed (𝕜 := 𝕜) (E := E) (Φ := Φ) (μ := μ)) := fun f g hfg ↦
  OrliczSpace.ext <| by
    filter_upwards [coeFn_orliczAmbientEmbed (𝕜 := 𝕜) f,
      coeFn_orliczAmbientEmbed (𝕜 := 𝕜) g] with x hf hg
    rw [← hf, ← hg, hfg]

/-- The compatible Banach couple `(L^{Φ₀}(μ), L^{Φ₁}(μ))` of Bochner–Orlicz spaces over `𝕜`
embedded into `Lp E 1 (μ.withDensity (sigmaFiniteDensity μ))`. -/
def orliczCompatibleCouple (𝕜 : Type*) [NormedField 𝕜] {α : Type*} (E : Type*) [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (Φ₀ Φ₁ : ℝ → ℝ) [Fact (IsNFunction Φ₀)]
    [Fact (IsNFunction Φ₁)] (μ : Measure α) [SigmaFinite μ] :
    TauCeti.CompatibleCouple 𝕜 (OrliczSpace E Φ₀ μ) (OrliczSpace E Φ₁ μ)
      (Lp E 1 (μ.withDensity (sigmaFiniteDensity μ))) where
  embed₀ := orliczAmbientEmbed (𝕜 := 𝕜)
  embed₁ := orliczAmbientEmbed (𝕜 := 𝕜)
  embed₀_injective := orliczAmbientEmbed_injective (𝕜 := 𝕜)
  embed₁_injective := orliczAmbientEmbed_injective (𝕜 := 𝕜)

/-- First endpoint embedding of `orliczCompatibleCouple`. -/
@[simp] theorem orliczCompatibleCouple_embed₀ (𝕜 : Type*) [NormedField 𝕜] {α : Type*} (E : Type*)
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (Φ₀ Φ₁ : ℝ → ℝ)
    [Fact (IsNFunction Φ₀)] [Fact (IsNFunction Φ₁)] (μ : Measure α) [SigmaFinite μ] :
    (orliczCompatibleCouple 𝕜 E Φ₀ Φ₁ μ).embed₀ = orliczAmbientEmbed (𝕜 := 𝕜) := by rfl

/-- Second endpoint embedding of `orliczCompatibleCouple`. -/
@[simp] theorem orliczCompatibleCouple_embed₁ (𝕜 : Type*) [NormedField 𝕜] {α : Type*} (E : Type*)
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (Φ₀ Φ₁ : ℝ → ℝ)
    [Fact (IsNFunction Φ₀)] [Fact (IsNFunction Φ₁)] (μ : Measure α) [SigmaFinite μ] :
    (orliczCompatibleCouple 𝕜 E Φ₀ Φ₁ μ).embed₁ = orliczAmbientEmbed (𝕜 := 𝕜) := by rfl

end CompatibleOrliczCouple

section OrliczKFunctionalAndRealMethod

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Φ₀ Φ₁ : ℝ → ℝ} [Fact (IsNFunction Φ₀)] [Fact (IsNFunction Φ₁)]
  {μ : Measure α} [SigmaFinite μ]

/-- Peetre's $K$-functional `K(t, u; L^{Φ₀}, L^{Φ₁})` on `L^{Φ₀}(μ) + L^{Φ₁}(μ)`. -/
def orliczKFunctional (t : ℝ) (u : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).SumSpace) : ℝ :=
  (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).kFunctional t u

/-- Definitional unfolding of `orliczKFunctional`. -/
theorem orliczKFunctional_def (t : ℝ) (u : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).SumSpace) :
    orliczKFunctional t u = (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).kFunctional t u := by rfl

/-- Variational infimum `K(t, u; L^{Φ₀}, L^{Φ₁}) = inf_{u = f₀ + f₁} (‖f₀‖ + t * ‖f₁‖)` for
`t ≥ 0`. -/
theorem orliczKFunctional_eq_iInf {t : ℝ} (ht : 0 ≤ t)
    (u : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).SumSpace) :
    orliczKFunctional t u =
      ⨅ f : {f : OrliczSpace E Φ₀ μ × OrliczSpace E Φ₁ μ //
          (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).fstToSum f.1 +
            (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).sndToSum f.2 = u},
        ‖f.1.1‖ + t * ‖f.1.2‖ := by
  let C := orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ
  have hne : Nonempty {f : OrliczSpace E Φ₀ μ × OrliczSpace E Φ₁ μ //
      C.fstToSum f.1 + C.sndToSum f.2 = u} :=
    let ⟨f₀, f₁, hf⟩ := C.exists_fstToSum_add_sndToSum_eq u; ⟨⟨(f₀, f₁), hf⟩⟩
  have hbdd : BddBelow (range fun f : {f : OrliczSpace E Φ₀ μ × OrliczSpace E Φ₁ μ //
      C.fstToSum f.1 + C.sndToSum f.2 = u} ↦ ‖f.1.1‖ + t * ‖f.1.2‖) :=
    ⟨0, by rintro _ ⟨f, rfl⟩; positivity⟩
  exact le_antisymm (le_ciInf fun f ↦ TauCeti.CompatibleCouple.kFunctional_le ht f.2)
    ((TauCeti.CompatibleCouple.le_kFunctional_iff ht).2 fun f₀ f₁ hf ↦
      ciInf_le hbdd ⟨(f₀, f₁), hf⟩)

/-- Variational infimum for `orliczKFunctional` expressed via `paperLuxemburgNorm`. -/
theorem orliczKFunctional_eq_iInf_paperLuxemburgNorm {t : ℝ} (ht : 0 ≤ t)
    (u : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).SumSpace) :
    orliczKFunctional t u =
      ⨅ f : {f : OrliczSpace E Φ₀ μ × OrliczSpace E Φ₁ μ //
          (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).fstToSum f.1 +
            (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).sndToSum f.2 = u},
        paperLuxemburgNorm (toYoungFunction Φ₀) f.1.1 μ +
          t * paperLuxemburgNorm (toYoungFunction Φ₁) f.1.2 μ := by
  rw [orliczKFunctional_eq_iInf ht u]
  exact iInf_congr fun f ↦ by
    rw [paperLuxemburgNorm_toYoungFunction_eq_luxemburgNorm,
      paperLuxemburgNorm_toYoungFunction_eq_luxemburgNorm,
      OrliczSpace.norm_def, OrliczSpace.norm_def]

/-- Upper bound `orliczKFunctional t u ≤ ‖f₀‖ + t * ‖f₁‖` for `u = f₀ + f₁` and `t ≥ 0`. -/
theorem orliczKFunctional_le {t : ℝ} (ht : 0 ≤ t)
    {u : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).SumSpace}
    {f₀ : OrliczSpace E Φ₀ μ} {f₁ : OrliczSpace E Φ₁ μ}
    (h : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).fstToSum f₀ +
      (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).sndToSum f₁ = u) :
    orliczKFunctional t u ≤ ‖f₀‖ + t * ‖f₁‖ :=
  TauCeti.CompatibleCouple.kFunctional_le ht h

/-- Nonnegativity of `orliczKFunctional t u` for `t ≥ 0`. -/
theorem orliczKFunctional_nonneg {t : ℝ} (ht : 0 ≤ t)
    (u : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).SumSpace) : 0 ≤ orliczKFunctional t u :=
  TauCeti.CompatibleCouple.kFunctional_nonneg ht

/-- Monotonicity of `t ↦ orliczKFunctional t u` on `[0, ∞)`. -/
theorem orliczKFunctional_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (u : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).SumSpace) :
    orliczKFunctional s u ≤ orliczKFunctional t u :=
  TauCeti.CompatibleCouple.kFunctional_mono hs hst u

/-- Concavity of `t ↦ orliczKFunctional t u` on `[0, ∞)`. -/
theorem concaveOn_orliczKFunctional (u : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).SumSpace) :
    ConcaveOn ℝ (Ici 0) (fun t ↦ orliczKFunctional t u) :=
  TauCeti.CompatibleCouple.concaveOn_kFunctional u

/-- Completeness of the real $K$-method space `(L^{Φ₀}(μ), L^{Φ₁}(μ))_{θ,q}` (`1 ≤ q`). -/
theorem orlicz_real_interpolation_complete [CompleteSpace E] (θ : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    CompleteSpace ((orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).KMethodSpace θ q) := inferInstance

/-- Exact real interpolation of linear operators between compatible Orlicz couples: endpoint
operator bounds `M₀, M₁ > 0` yield the intermediate bound `M₀ ^ (1 - θ) * M₁ ^ θ` on
`(L^{Φ₀}(μ), L^{Φ₁}(μ))_{θ,q}`. -/
theorem orlicz_real_interpolation_norm_map_le {β F : Type*} [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ₀ Ψ₁ : ℝ → ℝ}
    [Fact (IsNFunction Ψ₀)] [Fact (IsNFunction Ψ₁)] {ν : Measure β} [SigmaFinite ν]
    {θ : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (T : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).SumSpace →ₗ[ℝ]
      (orliczCompatibleCouple ℝ F Ψ₀ Ψ₁ ν).SumSpace)
    {T₀ : OrliczSpace E Φ₀ μ →L[ℝ] OrliczSpace F Ψ₀ ν}
    {T₁ : OrliczSpace E Φ₁ μ →L[ℝ] OrliczSpace F Ψ₁ ν}
    (hT₀ : ∀ f, T ((orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).fstToSum f) =
      (orliczCompatibleCouple ℝ F Ψ₀ Ψ₁ ν).fstToSum (T₀ f))
    (hT₁ : ∀ f, T ((orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).sndToSum f) =
      (orliczCompatibleCouple ℝ F Ψ₀ Ψ₁ ν).sndToSum (T₁ f))
    {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖)
    (u : (orliczCompatibleCouple ℝ E Φ₀ Φ₁ μ).KMethodSpace θ q) :
    ‖TauCeti.CompatibleCouple.KMethodSpace.map T hT₀ hT₁ u‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ :=
  TauCeti.CompatibleCouple.KMethodSpace.norm_map_le T hT₀ hT₁ hM₀ hM₁ h₀ h₁ u

end OrliczKFunctionalAndRealMethod

section CalderonLozanovskiiAndLpBridge

/-- Pointwise geometric domination `‖f x‖ ≤ ‖f₀ x‖ ^ (1 - θ) * ‖f₁ x‖ ^ θ` places `f` into
`MemOrlicz` for `interpNFunction Φ₀ Φ₁ θ`. -/
theorem memOrlicz_interpNFunction_of_ae_le {α E E₀ E₁ : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] [NormedAddCommGroup E₀] [NormedAddCommGroup E₁]
    {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)] [hΦ₁ : Fact (IsNFunction Φ₁)]
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ)
    (f₀ : OrliczSpace E₀ Φ₀ μ) (f₁ : OrliczSpace E₁ Φ₁ μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f₀ x‖ ^ (1 - θ) * ‖f₁ x‖ ^ θ) :
    MemOrlicz (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ :=
  memOrlicz_iff.2 ⟨hf, (eLuxemburgNorm_interpNFunction_le_two_mul hΦ₀.out hΦ₁.out hθ hf
    (OrliczSpace.aestronglyMeasurable f₀) (OrliczSpace.aestronglyMeasurable f₁) hfg).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hθ.2) (OrliczSpace.eLuxemburgNorm_ne_top f₀)))
      (ENNReal.rpow_lt_top_of_nonneg hθ.1 (OrliczSpace.eLuxemburgNorm_ne_top f₁))⟩

/-- Calderón–Lozanovskii Luxemburg-norm domination on `OrliczSpace`:
`luxemburgNorm (interpNFunction Φ₀ Φ₁ θ) f μ ≤ 2 * ‖f₀‖ ^ (1 - θ) * ‖f₁‖ ^ θ` when
`‖f x‖ ≤ ‖f₀ x‖ ^ (1 - θ) * ‖f₁ x‖ ^ θ` `μ`-a.e. -/
theorem orlicz_calderon_lozanovskii_norm_le {α E E₀ E₁ : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] [NormedAddCommGroup E₀] [NormedAddCommGroup E₁]
    {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)] [hΦ₁ : Fact (IsNFunction Φ₁)]
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ)
    (f₀ : OrliczSpace E₀ Φ₀ μ) (f₁ : OrliczSpace E₁ Φ₁ μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f₀ x‖ ^ (1 - θ) * ‖f₁ x‖ ^ θ) :
    luxemburgNorm (interpNFunction Φ₀ Φ₁ θ) f μ ≤ 2 * ‖f₀‖ ^ (1 - θ) * ‖f₁‖ ^ θ := by
  simpa only [OrliczSpace.norm_def] using
    luxemburgNorm_interpNFunction_le_two_mul hΦ₀.out hΦ₁.out hθ hf
      (OrliczSpace.memOrlicz f₀) (OrliczSpace.memOrlicz f₁) hfg

/-- Classical power interpolation formula: for `1 < p₀, p₁` and `θ ∈ [0, 1]`,
`interpNFunction (|·|^{p₀}) (|·|^{p₁}) θ t = |t| ^ ((1 - θ) / p₀ + θ / p₁)⁻¹`. -/
theorem interpNFunction_rpow_eq {p₀ p₁ θ : ℝ} (hp₀ : 1 < p₀) (hp₁ : 1 < p₁)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    interpNFunction (fun s ↦ |s| ^ p₀) (fun s ↦ |s| ^ p₁) θ t =
      |t| ^ ((1 - θ) / p₀ + θ / p₁)⁻¹ :=
  MeasureTheory.interpNFunction_rpow hp₀ hp₁ hθ t

/-- Exact norm coincidence between `toYoungFunction (|·|^p)` (`1 < p`) and `eLpNorm`. -/
theorem orliczSpace_rpow_norm_eq_eLpNorm {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {p : ℝ} (hp : 1 < p) {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm (toYoungFunction (fun t : ℝ ↦ |t| ^ p)) f μ = eLpNorm f (ENNReal.ofReal p) μ :=
  MeasureTheory.eLuxemburgNorm_rpow_eq_eLpNorm hp.le hf

/-- Linear isometric identification `OrliczSpace E (|·|^p) μ ≃ₗᵢ[ℝ] Lp E p μ` for `1 < p`. -/
def orliczSpaceRpowLinearIsometryEquiv {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 1 < p) [Fact (IsNFunction (fun t : ℝ ↦ |t| ^ p))]
    [Fact (1 ≤ ENNReal.ofReal p)] (μ : Measure α) :
    OrliczSpace E (fun t : ℝ ↦ |t| ^ p) μ ≃ₗᵢ[ℝ] Lp E (ENNReal.ofReal p) μ := by
  have hmem : ∀ u : α →ₘ[μ] E,
      u ∈ OrliczSpace E (fun t : ℝ ↦ |t| ^ p) μ ↔ u ∈ Lp E (ENNReal.ofReal p) μ := fun u ↦ by
    rw [OrliczSpace.mem_iff, Lp.mem_Lp_iff_eLpNorm_lt_top,
      orliczSpace_rpow_norm_eq_eLpNorm hp u.aestronglyMeasurable]
  exact
    { toFun := fun f ↦ ⟨f.1, (hmem f.1).1 f.2⟩
      invFun := fun g ↦ ⟨g.1, (hmem g.1).2 g.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      norm_map' := fun f ↦ by
        rw [Lp.norm_def, OrliczSpace.norm_def, luxemburgNorm_def]
        exact congrArg ENNReal.toReal
          (orliczSpace_rpow_norm_eq_eLpNorm hp (OrliczSpace.aestronglyMeasurable f)).symm }

end CalderonLozanovskiiAndLpBridge

section ComplexOrliczInterpolation

/-- For `t > 0`,
`interpNFunctionInv Φ₀ Φ₁ θ t = (nFunctionInv Φ₀ t) ^ (1 - θ) * (nFunctionInv Φ₁ t) ^ θ`. -/
theorem complexInterpYoungInv_eq (Φ₀ Φ₁ : ℝ → ℝ) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    interpNFunctionInv Φ₀ Φ₁ θ t = (nFunctionInv Φ₀ t) ^ (1 - θ) * (nFunctionInv Φ₁ t) ^ θ :=
  interpNFunctionInv_of_pos Φ₀ Φ₁ θ ht

/-- Stability of $N$-functions under geometric-inverse complex interpolation. -/
theorem isNFunction_complexInterpYoung {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsNFunction (interpNFunction Φ₀ Φ₁ θ) :=
  hΦ₀.isNFunction_interpNFunction hΦ₁ hθ

/-- The interpolated $N$-function `interpNFunction Φ₀ Φ₁ θ` satisfies `IsPaperYoungFunction`. -/
theorem isPaperYoungFunction_complexInterpYoung {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsPaperYoungFunction (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) :=
  isPaperYoungFunction_toYoungFunction (isNFunction_complexInterpYoung hΦ₀ hΦ₁ hθ)

/-- Exact right-inverse relation `Φ⁻¹(t) = (Φ₀⁻¹(t))^{1-θ} (Φ₁⁻¹(t))^θ` for `t > 0` and
`Φ = interpNFunction Φ₀ Φ₁ θ`. -/
theorem nFunctionInv_complexInterpYoung_eq {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    nFunctionInv (interpNFunction Φ₀ Φ₁ θ) t =
      (nFunctionInv Φ₀ t) ^ (1 - θ) * (nFunctionInv Φ₁ t) ^ θ := by
  rw [hΦ₀.nFunctionInv_interpNFunction hΦ₁ hθ t, complexInterpYoungInv_eq Φ₀ Φ₁ θ ht]

/-- Preservation of the global `Δ₂`-condition under geometric-inverse complex interpolation. -/
theorem satisfiesDelta2_complexInterpYoung {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hΔ₀ : SatisfiesDelta2 (toYoungFunction Φ₀)) (hΔ₁ : SatisfiesDelta2 (toYoungFunction Φ₁)) :
    SatisfiesDelta2 (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) := by
  have hΦθ := isNFunction_complexInterpYoung hΦ₀ hΦ₁ hθ
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := (satisfiesDelta2_toYoungFunction_iff hΦ₀).1 hΔ₀
  obtain ⟨K₁, _, hK₁⟩ := (satisfiesDelta2_toYoungFunction_iff hΦ₁).1 hΔ₁
  set K := max K₀ K₁
  have hK_pos : 0 < K := lt_of_lt_of_le hK₀_pos (le_max_left K₀ K₁)
  refine (satisfiesDelta2_toYoungFunction_iff hΦθ).2 ⟨K, hK_pos, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht_ne; · simp
  set u := interpNFunction Φ₀ Φ₁ θ t
  have hu_pos : 0 < u := hΦθ.pos_of_ne_zero ht_ne
  have hKu_pos : 0 < K * u := mul_pos hK_pos hu_pos
  have hinv : ∀ {Ψ : ℝ → ℝ} {C : ℝ}, IsNFunction Ψ → C ≤ K →
      (∀ s, Ψ (2 * s) ≤ C * Ψ s) → 2 * nFunctionInv Ψ u ≤ nFunctionInv Ψ (K * u) :=
    fun {Ψ C} hΨ hCK hΨΔ ↦ by
      have h1 : Ψ (2 * nFunctionInv Ψ u) ≤ K * u := calc
        Ψ (2 * nFunctionInv Ψ u) ≤ C * Ψ (nFunctionInv Ψ u) := hΨΔ _
        _ = C * u := by rw [hΨ.apply_nFunctionInv hu_pos.le]
        _ ≤ K * u := mul_le_mul_of_nonneg_right hCK hu_pos.le
      have h2 := hΨ.strictMonoOn_nFunctionInv.monotoneOn (hΨ.nonneg _) hKu_pos.le h1
      rwa [hΨ.nFunctionInv_apply,
        abs_of_nonneg (mul_nonneg zero_le_two (hΨ.nFunctionInv_nonneg u))] at h2
  have h2t_le : 2 * |t| ≤ interpNFunctionInv Φ₀ Φ₁ θ (K * u) := by
    rw [← hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hθ t,
      interpNFunctionInv_of_pos _ _ _ hu_pos, interpNFunctionInv_of_pos _ _ _ hKu_pos]
    have h2pow : (2 : ℝ) = (2 : ℝ) ^ (1 - θ) * (2 : ℝ) ^ θ := by
      rw [← Real.rpow_add zero_lt_two, sub_add_cancel, Real.rpow_one]
    calc 2 * ((nFunctionInv Φ₀ u) ^ (1 - θ) * (nFunctionInv Φ₁ u) ^ θ)
        = (2 * nFunctionInv Φ₀ u) ^ (1 - θ) * (2 * nFunctionInv Φ₁ u) ^ θ := by
          nth_rw 1 [h2pow]
          rw [Real.mul_rpow zero_le_two (hΦ₀.nFunctionInv_nonneg u),
            Real.mul_rpow zero_le_two (hΦ₁.nFunctionInv_nonneg u)]; ring
      _ ≤ (nFunctionInv Φ₀ (K * u)) ^ (1 - θ) * (nFunctionInv Φ₁ (K * u)) ^ θ :=
          mul_le_mul
            (Real.rpow_le_rpow (mul_nonneg zero_le_two (hΦ₀.nFunctionInv_nonneg u))
              (hinv hΦ₀ (le_max_left _ _) hK₀) (sub_nonneg.2 hθ.2))
            (Real.rpow_le_rpow (mul_nonneg zero_le_two (hΦ₁.nFunctionInv_nonneg u))
              (hinv hΦ₁ (le_max_right _ _) hK₁) hθ.1)
            (Real.rpow_nonneg (mul_nonneg zero_le_two (hΦ₁.nFunctionInv_nonneg u)) _)
            (Real.rpow_nonneg (hΦ₀.nFunctionInv_nonneg _) _)
  have happly := hΦθ.strictMonoOn_Ici.monotoneOn (mul_nonneg zero_le_two (abs_nonneg t))
    (hΦ₀.interpNFunctionInv_nonneg hΦ₁ θ (K * u)) h2t_le
  rw [hΦ₀.interpNFunction_interpNFunctionInv hΦ₁ hθ hKu_pos.le] at happly
  rwa [← hΦθ.abs (2 * t), abs_mul, abs_of_pos zero_lt_two]

/-- Voigt's Orlicz–Stein complex interpolation bound for analytic operator families on `Lp ℂ 2`. -/
theorem orlicz_complex_stein_interpolation_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {Φ₀ Φ₁ Ψ₀ Ψ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    (hΨ₀ : IsNFunction Ψ₀) (hΨ₁ : IsNFunction Ψ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν))
    {a M₀ M₁ : ℝ} (ha₀ : 0 ≤ a) (haπ : a < Real.pi) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hcont : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      ContinuousOn (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      DifferentiableOn ℂ (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalStrip 0 1))
    (hgrow : ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ A * Real.exp (C * Real.exp (a * |z.im|)))
    (h₀ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLuxemburgNorm (toYoungFunction Ψ₀) (T (Complex.I * t) f) ν ≤
        ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) f μ)
    (h₁ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLuxemburgNorm (toYoungFunction Ψ₁) (T (1 + Complex.I * t) f) ν ≤
        ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) f μ)
    (f : Lp ℂ 2 μ) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ)) (T θ f) ν ≤
      4 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ :=
  TauCeti.orliczStein_clm_eLuxemburgNorm_le hΦ₀ hΦ₁ hΨ₀ hΨ₁ hθ T ha₀ haπ hM₀ hM₁
    hcont hdiff hgrow h₀ h₁ f

end ComplexOrliczInterpolation

end Papers.arxiv_2610_38455
