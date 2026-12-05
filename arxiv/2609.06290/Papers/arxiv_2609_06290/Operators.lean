module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "The entropy production is not
   always monotone for the Kac equation", arXiv:2609.06290v1,
   https://arxiv.org/abs/2609.06290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06290.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Analytic Properties of the Kac Operators

Rotation invariance, $L^1$ bounds, mild/Duhamel equivalence, Lemma 2.1, weak form (`eq:weak`),
$H$-theorem (`eq:h-theorem`), and scaling laws (`arXiv:2609.06290v1`: L125–132, `lem:gain`,
L246–247, `eq:weak`, `eq:h-theorem`). Formalization notes: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_06290
open Filter InformationTheory MeasureTheory Real Set
open scoped NNReal Topology Interval

/-! ### 1. Rotation measure preservation and $L^1$ operator bounds -/
/-- Post-collisional rotation $(v, v_*) \mapsto (v', v_*')$ on $\mathbb{R}^2$. -/
def kacRotEquiv (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (kacVel' p.1 p.2 θ, kacVelStar' p.1 p.2 θ)
  invFun p := (kacVel' p.1 p.2 (-θ), kacVelStar' p.1 p.2 (-θ))
  map_add' _ _ := by ext <;> simp [kacVel'_apply, kacVelStar'_apply] <;> ring
  map_smul' _ _ := by ext <;> simp [kacVel'_apply, kacVelStar'_apply] <;> ring
  left_inv p := by ext <;> simp [kacVel'_inv_comp, kacVelStar'_inv_comp]
  right_inv p := by
    ext
    · simpa only [neg_neg] using kacVel'_inv_comp p.1 p.2 (-θ)
    · simpa only [neg_neg] using kacVelStar'_inv_comp p.1 p.2 (-θ)
@[simp] theorem kacRotEquiv_apply (θ : ℝ) (p : ℝ × ℝ) :
    kacRotEquiv θ p = (kacVel' p.1 p.2 θ, kacVelStar' p.1 p.2 θ) := by rw [kacRotEquiv]; rfl
theorem kacRotEquiv_symm_eq (θ : ℝ) : (kacRotEquiv θ).symm = kacRotEquiv (-θ) := by ext <;> rfl
theorem kacRotEquiv_symm_apply (θ : ℝ) (p : ℝ × ℝ) : (kacRotEquiv θ).symm p =
    (kacVel' p.1 p.2 (-θ), kacVelStar' p.1 p.2 (-θ)) := by
  rw [kacRotEquiv_symm_eq, kacRotEquiv_apply]
private theorem kacRotEquiv_measEmb (θ : ℝ) : MeasurableEmbedding (kacRotEquiv θ) :=
  (kacRotEquiv θ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

/-- The post-collisional rotation preserves Lebesgue measure on $\mathbb{R}^2$. -/
theorem measurePreserving_kacRot (θ : ℝ) :
    MeasurePreserving (kacRotEquiv θ) (volume : Measure (ℝ × ℝ)) volume := by
  refine ⟨(kacRotEquiv θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).continuous_of_finiteDimensional.measurable, ?_⟩
  have hdet : LinearMap.det (kacRotEquiv θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, kacRotEquiv_apply, kacVel'_apply, kacVelStar'_apply]
    linarith [cos_sq_add_sin_sq θ]
  simpa [Module.Basis.addHaar_finTwoProd, hdet] using
    Measure.map_linearMap_addHaar_eq_smul_addHaar (Module.Basis.finTwoProd ℝ).addHaar
      (f := (kacRotEquiv θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) (by rw [hdet]; exact one_ne_zero)
private theorem integral_kacRot_comp (G : ℝ × ℝ → ℝ) (θ : ℝ) :
    (∫ p : ℝ × ℝ, G (kacVel' p.1 p.2 θ, kacVelStar' p.1 p.2 θ)) = ∫ q : ℝ × ℝ, G q := by
  simpa only [Function.comp_def, kacRotEquiv_apply] using
    (measurePreserving_kacRot θ).integral_comp (kacRotEquiv_measEmb θ) G

/-- Embed an integrable function $f : \mathbb{R} \to \mathbb{R}$ into $L^1(\mathbb{R})$. -/
def toL1 (f : ℝ → ℝ) : Lp ℝ 1 (volume : Measure ℝ) :=
  @dite _ (Integrable f volume) (Classical.propDecidable _)
    (fun h ↦ (memLp_one_iff_integrable.mpr h).toLp f) (fun _ ↦ 0)
theorem toL1_def : toL1 = fun f : ℝ → ℝ ↦
    @dite _ (Integrable f volume) (Classical.propDecidable _)
      (fun h ↦ (memLp_one_iff_integrable.mpr h).toLp f) (fun _ ↦ 0) := by ext f; rw [toL1]
theorem toL1_of_integrable {f : ℝ → ℝ} (hf : Integrable f volume) :
    toL1 f = (memLp_one_iff_integrable.mpr hf).toLp f := by rw [toL1]; split_ifs; rfl
theorem toL1_of_not_integrable {f : ℝ → ℝ} (hf : ¬ Integrable f volume) : toL1 f = 0 := by
  rw [toL1]; split_ifs; rfl
theorem toL1_coeFn {f : ℝ → ℝ} (hf : Integrable f volume) : (toL1 f : ℝ → ℝ) =ᵐ[volume] f := by
  rw [toL1_of_integrable hf]; exact MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hf)
theorem norm_toL1 {f : ℝ → ℝ} (hf : Integrable f volume) : ‖toL1 f‖ = ∫ v : ℝ, |f v| := by
  rw [L1.norm_eq_integral_norm]; exact integral_congr_ae
    ((toL1_coeFn hf).mono fun _ hv ↦ by dsimp only; rw [hv, Real.norm_eq_abs])
theorem toL1_coeFn_self (u : Lp ℝ 1 (volume : Measure ℝ)) : toL1 (u : ℝ → ℝ) = u := by
  rw [toL1_of_integrable (L1.integrable_coeFn u), Lp.toLp_coeFn]
theorem toL1_add {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    toL1 (f + g) = toL1 f + toL1 g := by
  rw [toL1_of_integrable (hf.add hg), toL1_of_integrable hf, toL1_of_integrable hg,
    MemLp.toLp_add]
theorem toL1_smul (c : ℝ) {f : ℝ → ℝ} (hf : Integrable f volume) : toL1 (c • f) = c • toL1 f := by
  rw [toL1_of_integrable (hf.smul c), toL1_of_integrable hf, MemLp.toLp_const_smul]
theorem toL1_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) : toL1 f = toL1 g := by
  by_cases hf : Integrable f volume
  · rw [toL1_of_integrable hf, toL1_of_integrable (hf.congr hfg)]
    exact Lp.ext ((MemLp.coeFn_toLp _).trans (hfg.trans (MemLp.coeFn_toLp _).symm))
  · rw [toL1_of_not_integrable hf, toL1_of_not_integrable fun h ↦ hf (h.congr hfg.symm)]
private abbrev μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
private abbrev L1R := Lp ℝ 1 (volume : Measure ℝ)
private abbrev kacProd (g h : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  g (kacVel' z.2.1 z.2.2 z.1) * h (kacVelStar' z.2.1 z.2.2 z.1)
private abbrev mkF {f : ℝ → ℝ} (hf : Integrable f volume) : ℝ → ℝ := hf.aestronglyMeasurable.mk f
private theorem finite_μθ : IsFiniteMeasure μθ := ⟨by
  rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
private theorem kacVel'_meas : Measurable (fun z : ℝ × ℝ × ℝ ↦ kacVel' z.2.1 z.2.2 z.1) :=
  Continuous.measurable (by simp_rw [kacVel'_def]; fun_prop)
private theorem kacVelStar'_meas : Measurable fun z : ℝ × ℝ × ℝ ↦ kacVelStar' z.2.1 z.2.2 z.1 :=
  Continuous.measurable (by simp_rw [kacVelStar'_def]; fun_prop)
private def prodSwapAssocEquiv : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ := MeasurableEquiv.prodAssoc.symm.trans
  ((MeasurableEquiv.prodComm.prodCongr (.refl ℝ)).trans MeasurableEquiv.prodAssoc)
private theorem measurePreserving_prodSwapAssoc (μ : Measure ℝ) [SFinite μ] : MeasurePreserving
    prodSwapAssocEquiv (volume.prod (μ.prod volume)) (μ.prod (volume.prod volume)) :=
  (measurePreserving_prodAssoc μ volume volume).comp ((Measure.measurePreserving_swap.prod
    (.id volume)).comp (measurePreserving_prodAssoc volume μ volume).symm)
private theorem kacRot_ae_not_mem_of_null {N : Set ℝ} (hN : MeasurableSet N) (hv : volume N = 0) :
    ∀ᵐ v ∂volume, ∀ᵐ θ ∂μθ,
      ∀ᵐ vStar ∂volume, kacVel' v vStar θ ∉ N ∧ kacVelStar' v vStar θ ∉ N := by
  have : IsFiniteMeasure μθ := finite_μθ
  let S := {z : ℝ × ℝ × ℝ | kacVel' z.2.1 z.2.2 z.1 ∈ N ∨ kacVelStar' z.2.1 z.2.2 z.1 ∈ N}
  have hS : MeasurableSet S := (hN.preimage kacVel'_meas).union (hN.preimage kacVelStar'_meas)
  have hae : ∀ᵐ x ∂(volume.prod (μθ.prod volume)), x ∉ prodSwapAssocEquiv ⁻¹' S := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq, (measurePreserving_prodSwapAssoc
      μθ).measure_preimage hS.nullMeasurableSet, ← Measure.volume_eq_prod, Measure.prod_apply hS]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun θ ↦ ?_); dsimp only [Pi.zero_apply]
    rw [show Prod.mk θ ⁻¹' S = (kacRotEquiv θ) ⁻¹' (N ×ˢ univ ∪ univ ×ˢ N) by ext p; simp [S,
      kacRotEquiv_apply], (measurePreserving_kacRot θ).measure_preimage ((hN.prod .univ).union
      (MeasurableSet.univ.prod hN)).nullMeasurableSet]
    exact le_zero_iff.mp ((measure_union_le _ _).trans (by simp [Measure.volume_eq_prod, hv]))
  exact (Measure.ae_ae_of_ae_prod hae).mono fun _ hv ↦ (Measure.ae_ae_of_ae_prod hv).mono
    fun _ hθ ↦ hθ.mono fun _ hvs ↦ not_or.mp hvs

/-- Changing `g` and `h` on Lebesgue null sets preserves `kacGain g h` a.e. -/
theorem kacGain_ae_eq_of_ae_eq {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hg : g₁ =ᵐ[volume] g₂) (hh : h₁ =ᵐ[volume] h₂) : kacGain g₁ h₁ =ᵐ[volume] kacGain g₂ h₂ := by
  obtain ⟨N₁, hN₁s, hN₁m, hN₁v⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  obtain ⟨N₂, hN₂s, hN₂m, hN₂v⟩ := exists_measurable_superset_of_null (ae_iff.mp hh)
  filter_upwards [kacRot_ae_not_mem_of_null (hN₁m.union hN₂m) (measure_union_null hN₁v hN₂v)]
    with v hv
  rw [kacGain_apply, kacGain_apply, angularAvg_apply, angularAvg_apply]; congr 1
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  refine integral_congr_ae (hv.mono fun θ hθ ↦ integral_congr_ae (hθ.mono fun vStar hvs ↦ ?_))
  dsimp only; rw [not_not.mp fun h ↦ hvs.1 (.inl (hN₁s h)),
    not_not.mp fun h ↦ hvs.2 (.inr (hN₂s h))]
private theorem kacGain_slice_int_norm {g₀ h₀ : ℝ → ℝ} (hg : Integrable g₀ volume)
    (hh : Integrable h₀ volume) (θ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ kacProd g₀ h₀ (θ, p)) (volume.prod volume) ∧
      ∫ p : ℝ × ℝ, |kacProd g₀ h₀ (θ, p)| ∂(volume.prod volume) =
        (∫ v, |g₀ v|) * (∫ v, |h₀ v|) := by
  have hp0 : Integrable (fun p : ℝ × ℝ ↦ g₀ p.1 * h₀ p.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hg.mul_prod hh
  refine ⟨(((measurePreserving_kacRot θ).integrable_comp_emb (kacRotEquiv_measEmb θ)).mpr
    hp0).congr (ae_of_all _ fun p ↦ by simp [kacRotEquiv_apply]), ?_⟩
  simp_rw [← Measure.volume_eq_prod, abs_mul]
  rw [integral_kacRot_comp (fun p : ℝ × ℝ ↦ |g₀ p.1| * |h₀ p.2|) θ, Measure.volume_eq_prod,
    integral_prod_mul (fun v ↦ |g₀ v|) (fun vStar ↦ |h₀ vStar|)]
private theorem kacGain_meas_slices {g h : ℝ → ℝ} (hg : Integrable g volume)
    (hh : Integrable h volume) :
    Integrable (fun z : (ℝ × ℝ) × ℝ ↦ kacProd (mkF hg) (mkF hh) (z.1.1, z.1.2, z.2))
      ((μθ.prod volume).prod volume) ∧
      (∀ᵐ v ∂volume, Integrable (fun θ ↦ ∫ vStar, kacProd (mkF hg) (mkF hh) (θ, v, vStar)) μθ ∧
        ∀ᵐ θ ∂μθ, Integrable (fun vStar ↦ kacProd (mkF hg) (mkF hh) (θ, v, vStar)) volume) := by
  have : IsFiniteMeasure μθ := finite_μθ
  have hg₀ := hg.congr hg.aestronglyMeasurable.ae_eq_mk
  have hh₀ := hh.congr hh.aestronglyMeasurable.ae_eq_mk
  have hΦ_m : Measurable (kacProd (mkF hg) (mkF hh)) :=
    (hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp kacVel'_meas).mul
      (hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp kacVelStar'_meas)
  have hΦ_int : Integrable (kacProd (mkF hg) (mkF hh)) (μθ.prod (volume.prod volume)) :=
    (integrable_prod_iff hΦ_m.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun θ ↦ (kacGain_slice_int_norm hg₀ hh₀ θ).1, (integrable_const
        ((∫ v, |mkF hg v|) * ∫ v, |mkF hh v|)).congr (ae_of_all _ fun θ ↦ by
        simp_rw [Real.norm_eq_abs]; exact (kacGain_slice_int_norm hg₀ hh₀ θ).2.symm)⟩
  have hΦ_assoc := ((measurePreserving_prodAssoc μθ volume volume).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hΦ_int
  exact ⟨hΦ_assoc, hΦ_assoc.integral_prod_left.prod_left_ae.and
    ((((measurePreserving_prodSwapAssoc μθ).integrable_comp_emb
      prodSwapAssocEquiv.measurableEmbedding).mpr hΦ_int).prod_right_ae.mono
      fun _ hv ↦ hv.prod_right_ae)⟩
private theorem kacGain_integrable_and_norm {g h : ℝ → ℝ} (hg : Integrable g volume)
    (hh : Integrable h volume) : Integrable (kacGain g h) volume ∧
      ∫ v : ℝ, |kacGain g h v| ≤ (∫ v : ℝ, |g v|) * (∫ v : ℝ, |h v|) := by
  have : IsFiniteMeasure μθ := finite_μθ
  have hg₀ := hg.aestronglyMeasurable.ae_eq_mk; have hh₀ := hh.aestronglyMeasurable.ae_eq_mk
  have hΦ_assoc := (kacGain_meas_slices hg hh).1; have hF_int := hΦ_assoc.integral_prod_left
  have hkac_eq (v : ℝ) : kacGain (mkF hg) (mkF hh) v = (2 * π)⁻¹ * ∫ θ,
      (∫ vStar, kacProd (mkF hg) (mkF hh) (θ, v, vStar)) ∂μθ := by
    rw [kacGain_apply, angularAvg_apply, intervalIntegral.integral_of_le (by positivity)]
  have hkac_int0 : Integrable (kacGain (mkF hg) (mkF hh)) volume :=
    (hF_int.integral_prod_right.const_mul (2 * π)⁻¹).congr (ae_of_all _ fun v ↦ (hkac_eq v).symm)
  have hae := kacGain_ae_eq_of_ae_eq hg₀ hh₀; refine ⟨hkac_int0.congr hae.symm, ?_⟩
  have hF_abs_int : Integrable (Function.uncurry fun θ v : ℝ ↦
      ∫ vStar, |kacProd (mkF hg) (mkF hh) (θ, v, vStar)|) (μθ.prod volume) :=
    (by simpa only [Real.norm_eq_abs] using hΦ_assoc.norm : Integrable (fun z : (ℝ × ℝ) × ℝ ↦
      |kacProd (mkF hg) (mkF hh) (z.1.1, z.1.2, z.2)|) _).integral_prod_left
  have hc {f₁ f₂ : ℝ → ℝ} (h : f₁ =ᵐ[volume] f₂) : (∫ v, |f₁ v|) = ∫ v, |f₂ v| :=
    integral_congr_ae (h.mono fun _ hv ↦ congrArg abs hv)
  rw [hc hae, hc hg₀, hc hh₀]
  calc ∫ v, |kacGain (mkF hg) (mkF hh) v|
      ≤ (2 * π)⁻¹ * ∫ v, ∫ θ, (∫ vStar, |kacProd (mkF hg) (mkF hh) (θ, v, vStar)|) ∂μθ := by
        rw [← integral_const_mul]
        refine integral_mono_ae hkac_int0.abs (hF_abs_int.integral_prod_right.const_mul _) ?_
        filter_upwards [hF_int.prod_left_ae, hF_abs_int.prod_left_ae] with v hv hvabs
        rw [hkac_eq v, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (integral_mono_ae
          (μ := μθ) hv.abs hvabs (ae_of_all _ fun _ ↦ abs_integral_le_integral_abs)))
          (by positivity)
    _ = (∫ v, |mkF hg v|) * ∫ v, |mkF hh v| := by
        rw [← integral_integral_swap hF_abs_int]; simp_rw [fun θ ↦
          let h := kacGain_slice_int_norm (hg.congr hg₀) (hh.congr hh₀) θ
          (integral_prod _ h.1.abs).symm.trans h.2, integral_const, smul_eq_mul, Measure.real_def,
          show volume.restrict (Ioc (0 : ℝ) (2 * π)) univ = ENNReal.ofReal (2 * π) by
            simp [Real.volume_Ioc, sub_zero],
          ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π)]
        dsimp only [mkF]; field_simp [pi_ne_zero]

/-- `kacGain g h` is integrable whenever `g` and `h` are integrable. -/
theorem integrable_kacGain {g h : ℝ → ℝ} (hg : Integrable g volume) (hh : Integrable h volume) :
    Integrable (kacGain g h) volume := (kacGain_integrable_and_norm hg hh).1
/-- $L^1$ bound $\|P(g, h)\|_{L^1} \le \|g\|_{L^1}\|h\|_{L^1}$. -/
theorem integral_abs_kacGain_le {g h : ℝ → ℝ} (hg : Integrable g volume)
    (hh : Integrable h volume) :
    ∫ v : ℝ, |kacGain g h v| ≤ (∫ v : ℝ, |g v|) * (∫ v : ℝ, |h v|) :=
  (kacGain_integrable_and_norm hg hh).2
private theorem kacGain_theta_periodic (g h : ℝ → ℝ) (v : ℝ) : Function.Periodic
    (fun θ ↦ ∫ vStar, g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ)) (2 * π) :=
  fun θ ↦ by dsimp only; congr 1; ext vStar; rw [kacVel'_periodic, kacVelStar'_periodic]

/-- General symmetry of the Kac gain operator: $P(g, h) = P(h, g)$. -/
theorem kacGain_comm (g h : ℝ → ℝ) (v : ℝ) : kacGain g h v = kacGain h g v := by
  rw [kacGain_apply, kacGain_apply]; have hper := kacGain_theta_periodic g h v
  rw [← angularAvg_add_right hper (π / 2), ← angularAvg_neg_theta
    (fun θ ↦ by simpa only [add_right_comm] using hper (θ + π / 2))]
  refine angularAvg_congr fun θ _ ↦ ?_
  rw [← integral_neg_eq_self (fun vStar ↦ h (kacVel' v vStar θ) * g (kacVelStar' v vStar θ))]
  congr 1; ext vStar
  simp only [kacVel'_apply, kacVelStar'_apply, neg_add_eq_sub, cos_pi_div_two_sub,
    sin_pi_div_two_sub, neg_mul, sub_neg_eq_add]; rw [sub_eq_add_neg, mul_comm]
private theorem toL1_kacGain_add_left (u₁ u₂ w : L1R) :
    toL1 (kacGain ((u₁ + u₂ : L1R) : ℝ → ℝ) (w : ℝ → ℝ)) =
      toL1 (kacGain (u₁ : ℝ → ℝ) (w : ℝ → ℝ)) + toL1 (kacGain (u₂ : ℝ → ℝ) (w : ℝ → ℝ)) := by
  have hg₁ := L1.integrable_coeFn u₁; have hg₂ := L1.integrable_coeFn u₂
  have hh := L1.integrable_coeFn w
  have hlin : kacGain (mkF hg₁ + mkF hg₂) (mkF hh) =ᵐ[volume]
      kacGain (mkF hg₁) (mkF hh) + kacGain (mkF hg₂) (mkF hh) := by
    filter_upwards [(kacGain_meas_slices hg₁ hh).2, (kacGain_meas_slices hg₂ hh).2] with
      v ⟨hv1F, hv1⟩ ⟨hv2F, hv2⟩
    rw [Pi.add_apply, kacGain_apply, kacGain_apply, kacGain_apply, angularAvg_apply,
      angularAvg_apply, angularAvg_apply]
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    rw [integral_congr_ae ((hv1.and hv2).mono fun θ ⟨h1, h2⟩ ↦ by
      simp_rw [Pi.add_apply, add_mul]; exact integral_add h1 h2), integral_add hv1F hv2F, mul_add]
  have m₁ := hg₁.aestronglyMeasurable.ae_eq_mk; have m₂ := hg₂.aestronglyMeasurable.ae_eq_mk
  have mh := hh.aestronglyMeasurable.ae_eq_mk
  refine (toL1_congr_ae ?_).trans
    (toL1_add (integrable_kacGain hg₁ hh) (integrable_kacGain hg₂ hh))
  filter_upwards [kacGain_ae_eq_of_ae_eq (Lp.coeFn_add u₁ u₂) .rfl,
    kacGain_ae_eq_of_ae_eq (m₁.add m₂) mh, hlin, kacGain_ae_eq_of_ae_eq m₁ mh,
    kacGain_ae_eq_of_ae_eq m₂ mh] with v h0 hL hl hR1 hR2
  rw [h0, hL, hl, Pi.add_apply, Pi.add_apply, ← hR1, ← hR2]
private theorem toL1_kacGain_smul_left (c : ℝ) (u w : L1R) :
    toL1 (kacGain ((c • u : L1R) : ℝ → ℝ) (w : ℝ → ℝ)) =
      c • toL1 (kacGain (u : ℝ → ℝ) (w : ℝ → ℝ)) := by
  refine (toL1_congr_ae (kacGain_ae_eq_of_ae_eq (Lp.coeFn_smul c u) .rfl)).trans ?_
  rw [show kacGain (c • (u : ℝ → ℝ)) (w : ℝ → ℝ) = c • kacGain (u : ℝ → ℝ) (w : ℝ → ℝ) from
    funext fun v ↦ by simp only [Pi.smul_apply, smul_eq_mul, kacGain_apply, mul_assoc,
      integral_const_mul, angularAvg_const_mul] ]
  exact toL1_smul c (integrable_kacGain (L1.integrable_coeFn u) (L1.integrable_coeFn w))
private theorem norm_toL1_kacGain_le (u w : L1R) :
    ‖toL1 (kacGain (u : ℝ → ℝ) (w : ℝ → ℝ))‖ ≤ ‖u‖ * ‖w‖ := by
  rw [norm_toL1 (integrable_kacGain (L1.integrable_coeFn u) (L1.integrable_coeFn w)),
    L1.norm_eq_integral_norm u, L1.norm_eq_integral_norm w]; simp_rw [Real.norm_eq_abs]
  exact integral_abs_kacGain_le (L1.integrable_coeFn u) (L1.integrable_coeFn w)

/-- Continuous bilinear Kac gain operator on $L^1(\mathbb{R})$. -/
def kacGainLp : Lp ℝ 1 (volume : Measure ℝ) →L[ℝ]
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun w ↦ toL1 (kacGain (u : ℝ → ℝ) (w : ℝ → ℝ))
          map_add' := fun w₁ w₂ ↦ by
            simp_rw [funext (kacGain_comm (u : ℝ → ℝ) _)]; exact toL1_kacGain_add_left w₁ w₂ u
          map_smul' := fun c w ↦ by
            simp_rw [RingHom.id_apply, funext (kacGain_comm (u : ℝ → ℝ) _)]
            rw [toL1_kacGain_smul_left, funext (kacGain_comm _ (u : ℝ → ℝ))] }
      map_add' := fun u₁ u₂ ↦ by ext1 w; exact toL1_kacGain_add_left u₁ u₂ w
      map_smul' := fun c u ↦ by ext1 w; exact toL1_kacGain_smul_left c u w }
    1 fun u w ↦ by rw [one_mul]; exact norm_toL1_kacGain_le u w
theorem kacGainLp_apply_eq_toL1 (u w : Lp ℝ 1 (volume : Measure ℝ)) :
    kacGainLp u w = toL1 (kacGain (u : ℝ → ℝ) (w : ℝ → ℝ)) := by rw [kacGainLp]; rfl
theorem kacGainLp_apply_ae (u w : Lp ℝ 1 (volume : Measure ℝ)) :
    (kacGainLp u w : ℝ → ℝ) =ᵐ[volume] kacGain (u : ℝ → ℝ) (w : ℝ → ℝ) := by
  rw [kacGainLp_apply_eq_toL1]
  exact toL1_coeFn (integrable_kacGain (L1.integrable_coeFn u) (L1.integrable_coeFn w))
theorem norm_kacGainLp_le (u w : Lp ℝ 1 (volume : Measure ℝ)) :
    ‖kacGainLp u w‖ ≤ ‖u‖ * ‖w‖ := by rw [kacGainLp_apply_eq_toL1]; exact norm_toL1_kacGain_le u w
theorem kacGainLp_toL1 {g h : ℝ → ℝ} (hg : Integrable g volume) (hh : Integrable h volume) :
    kacGainLp (toL1 g) (toL1 h) = toL1 (kacGain g h) := by
  rw [kacGainLp_apply_eq_toL1]
  exact toL1_congr_ae (kacGain_ae_eq_of_ae_eq (toL1_coeFn hg) (toL1_coeFn hh))
theorem kacGainLp_toL1_ae {g h : ℝ → ℝ} (hg : Integrable g volume) (hh : Integrable h volume) :
    (kacGainLp (toL1 g) (toL1 h) : ℝ → ℝ) =ᵐ[volume] kacGain g h := by
  rw [kacGainLp_toL1 hg hh]; exact toL1_coeFn (integrable_kacGain hg hh)
private theorem abs_integral_coeFn_le_norm (u : L1R) : |∫ v : ℝ, u v| ≤ ‖u‖ := by
  rw [L1.norm_eq_integral_norm]; simpa only [Real.norm_eq_abs] using abs_integral_le_integral_abs

/-- Kac collision operator on $L^1(\mathbb{R})$. -/
def kacCollisionLp (u w : Lp ℝ 1 (volume : Measure ℝ)) : Lp ℝ 1 (volume : Measure ℝ) :=
  kacGainLp u w - (∫ v : ℝ, w v) • u
theorem kacCollisionLp_def : kacCollisionLp = fun u w : Lp ℝ 1 (volume : Measure ℝ) ↦
    kacGainLp u w - (∫ v : ℝ, w v) • u := by ext u w; rw [kacCollisionLp]
theorem kacCollisionLp_apply (u w : Lp ℝ 1 (volume : Measure ℝ)) :
    kacCollisionLp u w = kacGainLp u w - (∫ v : ℝ, w v) • u := by rw [kacCollisionLp]
theorem continuous_kacCollisionLp : Continuous (fun p : Lp ℝ 1 (volume : Measure ℝ) ×
    Lp ℝ 1 (volume : Measure ℝ) ↦ kacCollisionLp p.1 p.2) := by
  simp_rw [kacCollisionLp_def]
  exact kacGainLp.continuous₂.sub ((continuous_integral.comp continuous_snd).smul continuous_fst)
theorem norm_kacCollisionLp_sub_le {u₁ u₂ : Lp ℝ 1 (volume : Measure ℝ)}
    (hu₁ : ‖u₁‖ ≤ 1) (hu₂ : ‖u₂‖ ≤ 1) :
    ‖kacCollisionLp u₁ u₁ - kacCollisionLp u₂ u₂‖ ≤ 4 * ‖u₁ - u₂‖ := by
  rw [show kacCollisionLp u₁ u₁ - kacCollisionLp u₂ u₂ = kacGainLp u₁ (u₁ - u₂) +
      kacGainLp (u₁ - u₂) u₂ - ((∫ v : ℝ, (u₁ v - u₂ v)) • u₁ + (∫ v : ℝ, u₂ v) • (u₁ - u₂)) by
    rw [kacCollisionLp_apply, kacCollisionLp_apply, map_sub, map_sub, sub_apply,
      integral_sub (L1.integrable_coeFn u₁) (L1.integrable_coeFn u₂)]
    simp only [sub_smul, smul_sub]; abel]
  have h1 := (norm_kacGainLp_le u₁ (u₁ - u₂)).trans (mul_le_of_le_one_left (norm_nonneg _) hu₁)
  have h2 := (norm_kacGainLp_le (u₁ - u₂) u₂).trans (mul_le_of_le_one_right (norm_nonneg _) hu₂)
  have h3 : ‖(∫ v : ℝ, (u₁ v - u₂ v)) • u₁‖ ≤ ‖u₁ - u₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, integral_congr_ae (show (fun v : ℝ ↦ u₁ v - u₂ v) =ᵐ[volume]
      ((u₁ - u₂ : L1R) : ℝ → ℝ) from (Lp.coeFn_sub u₁ u₂).symm)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu₁).trans (abs_integral_coeFn_le_norm _)
  have h4 := (norm_smul (∫ v : ℝ, u₂ v) (u₁ - u₂)).trans_le (mul_le_of_le_one_left (norm_nonneg _)
    (Real.norm_eq_abs _ ▸ (abs_integral_coeFn_le_norm u₂).trans hu₂))
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
    (by linarith)

/-- Mild $L^1(\mathbb{R})$ solution predicate for $\partial_t f = Q(f, f)$ on $[0, \infty)$. -/
def IsKacMildSolution (f₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, Integrable (f t) volume) ∧ ContinuousOn (fun t ↦ toL1 (f t)) (Ici 0) ∧
    (∀ t ≥ 0, toL1 (f t) =
      toL1 f₀ + ∫ τ in (0 : ℝ)..t, kacCollisionLp (toL1 (f τ)) (toL1 (f τ)))
theorem isKacMildSolution_def (f₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : IsKacMildSolution f₀ f ↔
    (∀ t ≥ 0, Integrable (f t) volume) ∧ ContinuousOn (fun t ↦ toL1 (f t)) (Ici 0) ∧
      (∀ t ≥ 0, toL1 (f t) = toL1 f₀ + ∫ τ in (0 : ℝ)..t, kacCollisionLp (toL1 (f τ))
        (toL1 (f τ))) := by rw [IsKacMildSolution]
theorem isKacMildSolution_iff {f₀ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} : IsKacMildSolution f₀ f ↔
    (∀ t ≥ 0, Integrable (f t) volume) ∧ ContinuousOn (fun t ↦ toL1 (f t)) (Ici 0) ∧
      (∀ t ≥ 0, toL1 (f t) = toL1 f₀ + ∫ τ in (0 : ℝ)..t, kacCollisionLp (toL1 (f τ))
        (toL1 (f τ))) := isKacMildSolution_def f₀ f
private theorem mild_iff_duhamel_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u P : ℝ → E} {u₀ : E}
    (hu_cont : ContinuousOn u (Ici 0)) (hP_cont : ContinuousOn P (Ici 0)) :
    (∀ t ≥ 0, u t = u₀ + ∫ τ in (0 : ℝ)..t, (P τ - u τ)) ↔
      (∀ t ≥ 0, u t = exp (-t) • u₀ + ∫ τ in (0 : ℝ)..t, exp (τ - t) • P τ) := by
  have hQ_cont : ContinuousOn (fun τ ↦ P τ - u τ) (Ici 0) := hP_cont.sub hu_cont
  have hEP_cont : ContinuousOn (fun τ ↦ exp τ • P τ) (Ici 0) :=
    continuous_exp.continuousOn.smul hP_cont
  have hInt {g : ℝ → E} {t : ℝ} (hg : ContinuousOn g (Ici 0)) (ht : 0 ≤ t) :
      IntervalIntegrable g volume 0 t :=
    (hg.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hDuh (t : ℝ) : exp (-t) • u₀ + ∫ τ in (0 : ℝ)..t, exp (τ - t) • P τ =
      exp (-t) • (u₀ + ∫ τ in (0 : ℝ)..t, exp τ • P τ) := by
    simp_rw [smul_add, ← intervalIntegral.integral_smul, smul_smul, ← exp_add, neg_add_eq_sub]
  have hStep {g₁ g₂ : ℝ → E} (hg₁ : ContinuousOn g₁ (Ici 0)) (hg₂ : ContinuousOn g₂ (Ici 0))
      (c t : ℝ) (ht : 0 ≤ t) (hder : ∀ s ∈ Ioo 0 t,
        exp (c * s) • (c • (u₀ + ∫ τ in (0 : ℝ)..s, g₁ τ) + g₁ s) = g₂ s) :
      exp (c * t) • (u₀ + ∫ τ in (0 : ℝ)..t, g₁ τ) = u₀ + ∫ τ in (0 : ℝ)..t, g₂ τ := by
    refine eq_add_of_sub_eq' ?_
    have hFc : ContinuousOn (fun s ↦ exp (c * s) • (u₀ + ∫ τ in (0 : ℝ)..s, g₁ τ)) (Icc 0 t) :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        (continuousOn_const.add (uIcc_of_le ht ▸
          intervalIntegral.continuousOn_primitive_interval' (hInt hg₁ ht) left_mem_uIcc))
    simpa only [mul_zero, exp_zero, one_smul, intervalIntegral.integral_same, add_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hFc (fun s hs ↦
        ((((hasDerivAt_id s).const_mul c).exp.smul ((intervalIntegral.integral_hasDerivAt_right
          (hInt hg₁ hs.1.le) ((hg₁.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter
          isOpen_Ioi _ hs.1) (hg₁.continuousAt (Ici_mem_nhds hs.1))).const_add u₀)).congr_deriv
          (by rw [id_eq, mul_one, ← hder s hs]; module))) (hInt hg₂ ht)).symm
  refine ⟨fun hmild t ht ↦ ?_, fun hduh t ht ↦ ?_⟩
  · rw [hDuh]; have h := hStep hQ_cont hEP_cont 1 t ht fun s hs ↦ by
      rw [one_mul, one_smul, ← hmild s hs.1.le]; module
    rw [one_mul, ← hmild t ht] at h
    rw [← h, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
  · have h := hStep hEP_cont hQ_cont (-1) t ht fun s hs ↦ by
      rw [neg_one_mul, smul_add, neg_smul, one_smul, smul_neg, ← hDuh, ← hduh s hs.1.le,
        smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]; module
    rwa [neg_one_mul, ← hDuh, ← hduh t ht] at h

/-- Equivalence between the integral mild formulation and Duhamel's formula
for unit-mass $L^1(\mathbb{R})$ paths. -/
theorem isKacMildSolution_iff_duhamel {f₀ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf_int : ∀ t ≥ 0, Integrable (f t) volume)
    (hf_cont : ContinuousOn (fun t ↦ toL1 (f t)) (Ici 0))
    (hf_mass : ∀ t ≥ 0, ∫ v : ℝ, f t v = 1) :
    (∀ t ≥ 0, toL1 (f t) =
        toL1 f₀ + ∫ τ in (0 : ℝ)..t, kacCollisionLp (toL1 (f τ)) (toL1 (f τ))) ↔
      (∀ t ≥ 0, toL1 (f t) = exp (-t) • toL1 f₀ +
        ∫ τ in (0 : ℝ)..t, exp (τ - t) • kacGainLp (toL1 (f τ)) (toL1 (f τ))) := by
  let u : ℝ → L1R := fun t ↦ toL1 (f t); let P : ℝ → L1R := fun t ↦ kacGainLp (u t) (u t)
  have hQ_rew (t : ℝ) (ht : 0 ≤ t) : (∫ τ in (0 : ℝ)..t, kacCollisionLp (u τ) (u τ)) =
      ∫ τ in (0 : ℝ)..t, (P τ - u τ) := intervalIntegral.integral_congr fun τ hτ ↦ by
    rw [uIcc_of_le ht] at hτ; rw [kacCollisionLp_apply,
      integral_congr_ae (toL1_coeFn (hf_int τ hτ.1)), hf_mass τ hτ.1, one_smul]
  have hvec := mild_iff_duhamel_vec (u₀ := toL1 f₀) hf_cont
    ((continuousOn_const (c := kacGainLp)).clm_apply hf_cont |>.clm_apply hf_cont)
  exact ⟨fun h t ht ↦ hvec.mp (fun s hs ↦ by rw [← hQ_rew s hs]; exact h s hs) t ht,
    fun h t ht ↦ by rw [hQ_rew t ht]; exact hvec.mpr h t ht⟩

/-! ### 2. Gaussian gain identity and symmetry (Lemma 2.1) -/
private theorem kac_temp_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    0 < a * cos θ ^ 2 + b * sin θ ^ 2 := by
  have := lt_min ha hb; nlinarith [cos_sq_add_sin_sq θ, sq_nonneg (cos θ), sq_nonneg (sin θ),
    min_le_left a b, min_le_right a b]
private theorem gaussian_exponent_complete_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (v vStar θ : ℝ) :
    (kacVel' v vStar θ) ^ 2 / (2 * a) + (kacVelStar' v vStar θ) ^ 2 / (2 * b) =
      v ^ 2 / (2 * (a * cos θ ^ 2 + b * sin θ ^ 2)) +
        ((a * cos θ ^ 2 + b * sin θ ^ 2) / (2 * a * b)) *
          (vStar + v * sin θ * cos θ * (a - b) / (a * cos θ ^ 2 + b * sin θ ^ 2)) ^ 2 := by
  have hc := kac_temp_pos ha hb θ; generalize hc_eq : a * cos θ ^ 2 + b * sin θ ^ 2 = c at hc ⊢
  rw [kacVel'_apply, kacVelStar'_apply]; field_simp [ha.ne', hb.ne', hc.ne']; rw [← hc_eq]
  have h1 : (cos θ ^ 2 + sin θ ^ 2) ^ 2 = 1 := by rw [cos_sq_add_sin_sq]; norm_num
  linear_combination v ^ 2 * a * b * h1

/-- Lemma 2.1 (Gaussian convolution step):
$\int M_a(v') M_b(v_*')\,dv_* = M_{a\cos^2\theta + b\sin^2\theta}(v)$. -/
theorem integral_kacVel'_isotropicGaussianPDF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v θ : ℝ) :
    ∫ vStar : ℝ, isotropicGaussianPDF a (kacVel' v vStar θ) *
        isotropicGaussianPDF b (kacVelStar' v vStar θ) =
      isotropicGaussianPDF (a * cos θ ^ 2 + b * sin θ ^ 2) v := by
  set c := a * cos θ ^ 2 + b * sin θ ^ 2; have hc := kac_temp_pos ha hb θ
  set k := c / (2 * a * b); set s := v * sin θ * cos θ * (a - b) / c
  have hexp (vStar : ℝ) : -(kacVel' v vStar θ) ^ 2 / (2 * a) +
      -(kacVelStar' v vStar θ) ^ 2 / (2 * b) = -v ^ 2 / (2 * c) + -k * (vStar + s) ^ 2 := by
    have h := gaussian_exponent_complete_square ha hb v vStar θ
    simp only [neg_div] at h ⊢; linarith
  simp_rw [isotropicGaussianPDF_real_apply ha, isotropicGaussianPDF_real_apply hb,
    mul_mul_mul_comm, ← exp_add, hexp, exp_add, ← mul_assoc]
  rw [integral_const_mul, integral_add_right_eq_self (fun u : ℝ ↦ exp (-k * u ^ 2)) s,
    integral_gaussian k, isotropicGaussianPDF_real_apply hc, mul_assoc _ _ (√_),
    mul_comm (exp _) _, ← mul_assoc]
  congr 1; refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  simp only [mul_pow, inv_pow]; repeat rw [sq_sqrt (by positivity)]
  dsimp only [c, k]; field_simp [pi_ne_zero, ha.ne', hb.ne', hc.ne']

/-- Lemma 2.1 (`lem:gain`, `\eqref{eq:gain}`):
$P(M_a, M_b) = \langle M_{a\cos^2\theta + b\sin^2\theta}\rangle_\theta$. -/
theorem kacGain_isotropicGaussianPDF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : ℝ) :
    kacGain (isotropicGaussianPDF a) (isotropicGaussianPDF b) v =
      angularAvg fun θ ↦ isotropicGaussianPDF (a * cos θ ^ 2 + b * sin θ ^ 2) v := by
  rw [kacGain_apply]
  exact angularAvg_congr fun θ _ ↦ integral_kacVel'_isotropicGaussianPDF ha hb v θ

/-- Steady-state identity $Q(M_a, M_a) = 0$ for every temperature $a > 0$. -/
theorem kacCollision_isotropicGaussianPDF_self {a : ℝ} (ha : 0 < a) (v : ℝ) :
    kacCollision (isotropicGaussianPDF a) (isotropicGaussianPDF a) v = 0 := by
  rw [kacCollision_apply]
  simp_rw [isotropicGaussianPDF_real_apply ha, show ∀ x y : ℝ,
      (√(2 * π * a))⁻¹ * exp (-x ^ 2 / (2 * a)) * ((√(2 * π * a))⁻¹ * exp (-y ^ 2 / (2 * a))) =
        (√(2 * π * a))⁻¹ * (√(2 * π * a))⁻¹ * exp (-(x ^ 2 + y ^ 2) / (2 * a)) from fun x y ↦
      by rw [mul_mul_mul_comm, ← exp_add]; congr 2; ring,
    kacVel'_sq_add_kacVelStar'_sq, sub_self, integral_zero, angularAvg_zero]

/-! ### 3. Weak form (`eq:weak`) and $H$-theorem (`eq:h-theorem`) -/
private theorem integrable_Ioc_sub_left_of_periodic {α : Type*} [NormedAddCommGroup α]
    {F : ℝ × ℝ × ℝ → α} (hper : ∀ θ (p : ℝ × ℝ), F (θ + 2 * π, p) = F (θ, p))
    (hF : Integrable F (μθ.prod volume)) :
    Integrable (fun z : ℝ × ℝ × ℝ ↦ F (-z.1, z.2)) (μθ.prod volume) := by
  have : IsFiniteMeasure μθ := finite_μθ
  have hmp : MeasurePreserving (fun θ : ℝ ↦ 2 * π - θ) μθ μθ := by
    have h := (Measure.measurePreserving_sub_left volume (2 * π)).restrict_preimage_emb
      (Homeomorph.subLeft (2 * π)).measurableEmbedding (Ioc (0 : ℝ) (2 * π))
    rwa [show (fun θ : ℝ ↦ 2 * π - θ) ⁻¹' Ioc (0 : ℝ) (2 * π) = Ico (0 : ℝ) (2 * π) by
      ext θ; simp, Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
  refine (((hmp.prod (.id volume)).integrable_comp_emb ((Homeomorph.subLeft (2 * π)
    ).toMeasurableEquiv.prodCongr (.refl (ℝ × ℝ))).measurableEmbedding).mpr hF).congr
    (ae_of_all _ fun z ↦ by
      change F (2 * π - z.1, z.2) = _; rw [show 2 * π - z.1 = -z.1 + 2 * π by ring, hper])
private theorem kacRot_prod_integrable_of_neg {G : ℝ × ℝ × ℝ → ℝ} (hG_m : Measurable G)
    (hper : ∀ θ (p : ℝ × ℝ), G (θ + 2 * π, p) = G (θ, p)) (hG : Integrable G (μθ.prod volume)) :
    Integrable (fun z : ℝ × ℝ × ℝ ↦ G (-z.1, kacRotEquiv z.1 z.2)) (μθ.prod volume) := by
  have : IsFiniteMeasure μθ := finite_μθ; have hneg := integrable_Ioc_sub_left_of_periodic hper hG
  have hm : Measurable (fun z : ℝ × ℝ × ℝ ↦ G (-z.1, kacRotEquiv z.1 z.2)) :=
    hG_m.comp (measurable_fst.neg.prodMk (kacVel'_meas.prodMk kacVelStar'_meas))
  refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.eNorm.aemeasurable]
  simp_rw [← Measure.volume_eq_prod, fun θ : ℝ ↦ (measurePreserving_kacRot θ).lintegral_comp_emb
    (kacRotEquiv_measEmb θ) (fun q ↦ ‖G (-θ, q)‖ₑ)]
  rw [← lintegral_prod _ hneg.aestronglyMeasurable.eNorm]; exact hneg.2
private theorem angularAvg_integral_neg_theta {F : ℝ × ℝ × ℝ → ℝ}
    (hper : ∀ θ (p : ℝ × ℝ), F (θ + 2 * π, p) = F (θ, p)) :
    angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, F (-θ, p)) = angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, F (θ, p)) :=
  angularAvg_neg_theta (a := fun θ ↦ ∫ p : ℝ × ℝ, F (θ, p)) fun θ ↦ by simp_rw [hper]
private theorem angularAvg_integral_kacRot_neg {G : ℝ × ℝ × ℝ → ℝ}
    (hper : ∀ θ (p : ℝ × ℝ), G (θ + 2 * π, p) = G (θ, p)) :
    angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, G (-θ, kacRotEquiv θ p)) =
      angularAvg (fun θ ↦ ∫ q : ℝ × ℝ, G (θ, q)) := by
  simp_rw [kacRotEquiv_apply, fun θ ↦ integral_kacRot_comp (fun q : ℝ × ℝ ↦ G (-θ, q)) θ]
  exact angularAvg_integral_neg_theta hper
private theorem angularAvg_integral_sub {F G : ℝ × ℝ × ℝ → ℝ}
    (hF : Integrable F (μθ.prod volume)) (hG : Integrable G (μθ.prod volume)) :
    angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, (F (θ, p) - G (θ, p))) =
      angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, F (θ, p)) -
        angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, G (θ, p)) := by
  have hae : (fun θ ↦ ∫ p : ℝ × ℝ, (F (θ, p) - G (θ, p))) =ᵐ[μθ]
      fun θ ↦ (∫ p : ℝ × ℝ, F (θ, p)) - ∫ p : ℝ × ℝ, G (θ, p) :=
    (hF.prod_right_ae.and hG.prod_right_ae).mono fun _ ⟨h1, h2⟩ ↦ integral_sub h1 h2
  simp_rw [angularAvg_apply, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  rw [integral_congr_ae hae, integral_sub hF.integral_prod_left hG.integral_prod_left, mul_sub]

/-- Weak formulation `\eqref{eq:weak}` of the Kac collision operator. -/
theorem integral_kacCollision_mul {g h φ : ℝ → ℝ}
    (hg : Measurable g) (hh : Measurable h) (hφ : Measurable φ)
    (hint₀ : Integrable (fun p : ℝ × ℝ ↦ g p.1 * h p.2 * φ p.1) volume)
    (hint₁ : Integrable (fun z : ℝ × ℝ × ℝ ↦ g z.2.1 * h z.2.2 * φ (kacVel' z.2.1 z.2.2 z.1))
      ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume)) :
    ∫ v : ℝ, kacCollision g h v * φ v =
      angularAvg fun θ ↦ ∫ p : ℝ × ℝ, g p.1 * h p.2 * (φ (kacVel' p.1 p.2 θ) - φ p.1) := by
  have : IsFiniteMeasure μθ := finite_μθ
  let F₀ (z : ℝ × ℝ × ℝ) := g z.2.1 * h z.2.2 * φ (kacVel' z.2.1 z.2.2 z.1)
  let Φ (z : ℝ × ℝ × ℝ) := g (kacVel' z.2.1 z.2.2 z.1) * h (kacVelStar' z.2.1 z.2.2 z.1) * φ z.2.1
  let F₂ (z : ℝ × ℝ × ℝ) := g z.2.1 * h z.2.2 * φ z.2.1
  have hF₂ : Integrable F₂ (μθ.prod volume) := hint₀.comp_snd μθ
  have hF₀_per θ p : F₀ (θ + 2 * π, p) = F₀ (θ, p) := by dsimp [F₀]; rw [kacVel'_periodic]
  have hΦ : Integrable Φ (μθ.prod volume) :=
    (kacRot_prod_integrable_of_neg (((hg.comp (measurable_fst.comp measurable_snd)).mul
      (hh.comp (measurable_snd.comp measurable_snd))).mul (hφ.comp kacVel'_meas)) hF₀_per
      hint₁).congr (ae_of_all _ fun z ↦ by simp [kacRotEquiv_apply, Φ, kacVel'_inv_comp])
  let D (z : ℝ × ℝ × ℝ) := Φ z - F₂ z
  have hD : Integrable D (μθ.prod (volume.prod volume)) := by
    rw [← Measure.volume_eq_prod]; exact hΦ.sub hF₂
  have hD_F : Integrable (Function.uncurry fun θ v : ℝ ↦ ∫ vStar : ℝ, D (θ, (v, vStar)))
      (μθ.prod volume) := (((measurePreserving_prodAssoc μθ volume volume).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hD).integral_prod_left
  rw [show (∫ v : ℝ, kacCollision g h v * φ v) =
      (2 * π)⁻¹ * ∫ v : ℝ, ∫ θ, (∫ vStar, D (θ, (v, vStar))) ∂μθ by
      rw [← integral_const_mul]; congr 1; ext v
      simp_rw [D, Φ, F₂, ← sub_mul, integral_mul_const, kacCollision_apply, angularAvg_apply,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]; ring,
    ← integral_integral_swap hD_F, integral_congr_ae (hD.prod_right_ae.mono fun _ hθ ↦
      (integral_prod _ hθ).symm), ← Measure.volume_eq_prod,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π), ← angularAvg_apply,
    angularAvg_integral_sub hΦ hF₂]
  simp_rw [show ∀ θ p, Φ (θ, p) = F₀ (-θ, kacRotEquiv θ p) from fun θ p ↦ by
    simp [Φ, F₀, kacRotEquiv_apply, kacVel'_inv_comp] ]
  rw [angularAvg_integral_kacRot_neg hF₀_per, ← angularAvg_integral_sub hint₁ hF₂]
  exact angularAvg_congr fun θ _ ↦ congrArg (integral volume)
    (funext fun p ↦ by simp only [F₂]; ring)

/-- Symmetric entropy production identity (`\eqref{eq:h-theorem}`). -/
theorem kacEntropyProd_eq_symm {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ v, 0 < f v)
    (hint₀ : Integrable (fun p : ℝ × ℝ ↦ f p.1 * f p.2 * log (f p.1)) volume)
    (hint₁ : Integrable
      (fun z : ℝ × ℝ × ℝ ↦ f z.2.1 * f z.2.2 * log (f (kacVel' z.2.1 z.2.2 z.1)))
      ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume)) :
    kacEntropyProd f = (1 / 4 : ℝ) * angularAvg fun θ ↦ ∫ p : ℝ × ℝ,
        (f (kacVel' p.1 p.2 θ) * f (kacVelStar' p.1 p.2 θ) - f p.1 * f p.2) *
          log (f (kacVel' p.1 p.2 θ) * f (kacVelStar' p.1 p.2 θ) / (f p.1 * f p.2)) := by
  have : IsFiniteMeasure μθ := finite_μθ
  have hweak := integral_kacCollision_mul hf_meas hf_meas hf_meas.log hint₀ hint₁
  rw [← neg_eq_iff_eq_neg.mpr (kacEntropyProd_apply f)] at hweak
  let p0 (z : ℝ × ℝ × ℝ) := f z.2.1 * f z.2.2
  let p1 (z : ℝ × ℝ × ℝ) := f (kacVel' z.2.1 z.2.2 z.1) * f (kacVelStar' z.2.1 z.2.2 z.1)
  let A₁ (z : ℝ × ℝ × ℝ) := p0 z * (log (f (kacVel' z.2.1 z.2.2 z.1)) - log (f z.2.1))
  let A₂ (z : ℝ × ℝ × ℝ) := p0 z * (log (f (kacVelStar' z.2.1 z.2.2 z.1)) - log (f z.2.2))
  have hA₁_int : Integrable A₁ (μθ.prod volume) := (hint₁.sub (hint₀.comp_snd μθ)).congr
    (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply, A₁, p0]; ring)
  have hA₁_per θ p : A₁ (θ + 2 * π, p) = A₁ (θ, p) := by dsimp [A₁, p0]; rw [kacVel'_periodic]
  have hk_swap (θ v vStar : ℝ) : kacVel' vStar v (-θ) = kacVelStar' v vStar θ := by
    simp only [kacVel'_apply, kacVelStar'_apply, cos_neg, sin_neg]; ring
  have hA₂_int : Integrable A₂ (μθ.prod volume) := (((MeasurePreserving.id μθ).prod
    Measure.measurePreserving_swap |>.integrable_comp_emb ((MeasurableEquiv.refl ℝ).prodCongr
    MeasurableEquiv.prodComm).measurableEmbedding).mpr (integrable_Ioc_sub_left_of_periodic
    hA₁_per hA₁_int)).congr (ae_of_all _ fun z ↦ by simp [A₁, A₂, p0, hk_swap, mul_comm])
  let B₁ (z : ℝ × ℝ × ℝ) := p0 z * log (p1 z / p0 z)
  let B₂ (z : ℝ × ℝ × ℝ) := p1 z * log (p1 z / p0 z)
  have hB₁_eq z : B₁ z = A₁ z + A₂ z := by
    simp only [B₁, A₁, A₂, p0, p1, log_div (mul_pos (hf_pos _) (hf_pos _)).ne'
      (mul_pos (hf_pos _) (hf_pos _)).ne', log_mul (hf_pos _).ne' (hf_pos _).ne']; ring
  have hB₁_int : Integrable B₁ (μθ.prod volume) :=
    (hA₁_int.add hA₂_int).congr (ae_of_all _ fun z ↦ (hB₁_eq z).symm)
  have hJB₁ : angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, B₁ (θ, p)) = -2 * kacEntropyProd f := by
    have hA₂_eq θ : (∫ p : ℝ × ℝ, A₂ (θ, p)) = ∫ p : ℝ × ℝ, A₁ (-θ, p) := by
      have hc := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding (fun p : ℝ × ℝ ↦ A₁ (-θ, p))
      rw [← Measure.volume_eq_prod] at hc; rw [← hc]
      exact congrArg _ (funext fun p ↦ by simp [A₁, A₂, p0, hk_swap, mul_comm])
    simp_rw [show ∀ θ p, B₁ (θ, p) = A₁ (θ, p) - (-A₂) (θ, p) from fun θ p ↦ by simp [hB₁_eq] ]
    rw [angularAvg_integral_sub hA₁_int hA₂_int.neg]
    simp_rw [Pi.neg_apply, integral_neg, hA₂_eq]
    rw [angularAvg_neg, angularAvg_integral_neg_theta hA₁_per, hweak.symm]; ring
  have hB₁_per (θ : ℝ) (p : ℝ × ℝ) : B₁ (θ + 2 * π, p) = B₁ (θ, p) := by
    dsimp only [B₁, p0, p1]; rw [kacVel'_periodic, kacVelStar'_periodic]
  have hp0 : Measurable p0 := (hf_meas.comp (measurable_fst.comp measurable_snd)).mul
    (hf_meas.comp (measurable_snd.comp measurable_snd))
  have hB₁_m : Measurable B₁ := hp0.mul (measurable_log.comp
    (((hf_meas.comp kacVel'_meas).mul (hf_meas.comp kacVelStar'_meas)).div hp0))
  have hB_rot (θ : ℝ) (p : ℝ × ℝ) : -B₁ (-θ, kacRotEquiv θ p) = B₂ (θ, p) := by
    simp only [B₁, B₂, p0, p1, kacRotEquiv_apply, kacVel'_inv_comp, kacVelStar'_inv_comp,
      ← mul_neg, ← log_inv, inv_div]
  have hB₂_int : Integrable B₂ (μθ.prod volume) := ((kacRot_prod_integrable_of_neg hB₁_m
    hB₁_per hB₁_int).neg).congr (ae_of_all _ fun z ↦ hB_rot z.1 z.2)
  suffices hcomb : angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, (B₂ (θ, p) - B₁ (θ, p))) =
      4 * kacEntropyProd f by
    simp_rw [show ∀ θ p, B₂ (θ, p) - B₁ (θ, p) = (p1 (θ, p) - p0 (θ, p)) * log (p1 (θ, p) /
      p0 (θ, p)) from fun θ p ↦ by simp only [B₁, B₂]; ring] at hcomb; linarith
  rw [angularAvg_integral_sub hB₂_int hB₁_int]
  simp_rw [show ∀ θ p, B₂ (θ, p) = (-B₁) (-θ, kacRotEquiv θ p) from fun θ p ↦ (hB_rot θ p).symm]
  rw [angularAvg_integral_kacRot_neg fun θ p ↦ congrArg Neg.neg (hB₁_per θ p)]
  simp_rw [Pi.neg_apply, integral_neg]; rw [angularAvg_neg, hJB₁]; ring

/-- Nonnegativity of entropy production ($H$-theorem, `\eqref{eq:h-theorem}`): $D(f) \ge 0$. -/
theorem kacEntropyProd_nonneg {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ v, 0 < f v)
    (hint₀ : Integrable (fun p : ℝ × ℝ ↦ f p.1 * f p.2 * log (f p.1)) volume)
    (hint₁ : Integrable
      (fun z : ℝ × ℝ × ℝ ↦ f z.2.1 * f z.2.2 * log (f (kacVel' z.2.1 z.2.2 z.1)))
      ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume)) : 0 ≤ kacEntropyProd f := by
  rw [kacEntropyProd_eq_symm hf_meas hf_pos hint₀ hint₁]
  refine mul_nonneg (by positivity) (angularAvg_nonneg fun θ _ ↦ integral_nonneg fun p ↦ ?_)
  set a := f (kacVel' p.1 p.2 θ) * f (kacVelStar' p.1 p.2 θ); set b := f p.1 * f p.2
  have ha := mul_pos (hf_pos (kacVel' p.1 p.2 θ)) (hf_pos (kacVelStar' p.1 p.2 θ))
  have hb := mul_pos (hf_pos p.1) (hf_pos p.2)
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
      (log_nonpos (div_pos ha hb).le ((div_le_one hb).mpr hab))
  · exact mul_nonneg (sub_nonneg.mpr hba) (log_nonneg ((one_le_div hb).mpr hba))

/-! ### 4. Mass-preserving dilation scaling laws (Section 1, lines 125–132) -/
private theorem dilateDensity_real_apply {lam : ℝ} (hlam : 0 < lam) (f : ℝ → ℝ) (v : ℝ) :
    dilateDensity lam f v = lam * f (lam * v) := by
  rw [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul]
private theorem angularAvg_integral_dilate {lam : ℝ} (hlam : 0 < lam)
    {F G : ℝ → ℝ → ℝ} (hpt : ∀ θ vStar, F θ vStar = lam * (lam * G θ (lam * vStar))) :
    angularAvg (fun θ ↦ ∫ vStar, F θ vStar) = lam * angularAvg (fun θ ↦ ∫ wStar, G θ wStar) := by
  rw [← angularAvg_const_mul]; refine angularAvg_congr fun θ _ ↦ ?_
  simp_rw [hpt θ, integral_const_mul, Measure.integral_comp_mul_left (G θ) lam, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hlam)]; field_simp [hlam.ne']

/-- Gain operator scaling: $P(S_\lambda g, S_\lambda h) = S_\lambda P(g, h)$ ($\lambda > 0$). -/
theorem kacGain_dilateDensity {lam : ℝ} (hlam : 0 < lam) (g h : ℝ → ℝ) :
    kacGain (dilateDensity lam g) (dilateDensity lam h) = dilateDensity lam (kacGain g h) := by
  ext v; simp only [kacGain_apply, dilateDensity_real_apply hlam]
  exact angularAvg_integral_dilate hlam fun θ vStar ↦ by
    simp_rw [← kacVel'_smul, ← kacVelStar'_smul]; ring

/-- Collision operator scaling:
$Q(S_\lambda g, S_\lambda h) = S_\lambda Q(g, h)$ ($\lambda > 0$). -/
theorem kacCollision_dilateDensity {lam : ℝ} (hlam : 0 < lam) (g h : ℝ → ℝ) :
    kacCollision (dilateDensity lam g) (dilateDensity lam h) =
      dilateDensity lam (kacCollision g h) := by
  ext v; simp only [kacCollision_apply, dilateDensity_real_apply hlam]
  exact angularAvg_integral_dilate hlam fun θ vStar ↦ by
    simp_rw [← kacVel'_smul, ← kacVelStar'_smul]; ring

/-- Entropy production scaling invariance ($\lambda > 0$): $D(S_\lambda f) = D(f)$. -/
theorem kacEntropyProd_dilateDensity {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hQ_int : Integrable (kacCollision f f) volume)
    (hQ_mass : ∫ v : ℝ, kacCollision f f v = 0)
    (hQlog_int : Integrable (fun v : ℝ ↦ kacCollision f f v * log (f v)) volume) :
    kacEntropyProd (dilateDensity lam f) = kacEntropyProd f := by
  rw [kacEntropyProd_apply, kacEntropyProd_apply, kacCollision_dilateDensity hlam,
    show (fun v ↦ dilateDensity lam (kacCollision f f) v * log (dilateDensity lam f v)) =
      fun v ↦ log lam * (lam * kacCollision f f (lam * v)) +
        lam * (kacCollision f f (lam * v) * log (f (lam * v))) from funext fun v ↦ by
      simp only [dilateDensity_real_apply hlam, log_mul hlam.ne' (hf_pos _).ne']; ring,
    integral_add (((hQ_int.comp_mul_left' hlam.ne').const_mul lam).const_mul (log lam))
      ((hQlog_int.comp_mul_left' hlam.ne').const_mul lam)]
  simp_rw [integral_const_mul, Measure.integral_comp_mul_left (kacCollision f f) lam,
    Measure.integral_comp_mul_left (fun w ↦ kacCollision f f w * log (f w)) lam,
    smul_eq_mul, abs_of_pos (inv_pos.mpr hlam), hQ_mass]; field_simp [hlam.ne']; ring
private theorem integrable_dilateDensity_iff {lam : ℝ} (hlam : 0 < lam) (f : ℝ → ℝ) :
    Integrable (dilateDensity lam f) volume ↔ Integrable f volume := by
  rw [show dilateDensity lam f = fun v ↦ lam * f (lam * v) from funext
    (dilateDensity_real_apply hlam f), integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hlam.ne'),
    integrable_comp_mul_left_iff f hlam.ne']
private theorem integrable_dilate_coeFn {lam : ℝ} (hlam : 0 < lam) (u : L1R) :
    Integrable (dilateDensity lam (u : ℝ → ℝ)) volume :=
  (integrable_dilateDensity_iff hlam (u : ℝ → ℝ)).mpr (L1.integrable_coeFn u)
private theorem dilateDensity_ae_comp {lam : ℝ} (hlam : 0 < lam) {g₁ g₂ : ℝ → ℝ}
    (hg : g₁ =ᵐ[volume] g₂) : dilateDensity lam g₁ =ᵐ[volume] dilateDensity lam g₂ :=
  ((Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hlam.ne').ae_eq_comp hg).mono
    fun _ hv ↦ by simp only [dilateDensity_real_apply hlam]; exact congrArg (lam * ·) hv
private def dilateL1 (lam : ℝ) (hlam : 0 < lam) : L1R →L[ℝ] L1R :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ toL1 (dilateDensity lam (u : ℝ → ℝ))
      map_add' := fun u₁ u₂ ↦ (toL1_congr_ae ((dilateDensity_ae_comp hlam (Lp.coeFn_add u₁ u₂)
        ).trans (ae_of_all _ fun v ↦ by
          simp only [Pi.add_apply, dilateDensity_real_apply hlam, mul_add]))).trans
        (toL1_add (integrable_dilate_coeFn hlam u₁) (integrable_dilate_coeFn hlam u₂))
      map_smul' := fun c u ↦ (toL1_congr_ae ((dilateDensity_ae_comp hlam (Lp.coeFn_smul c u)
        ).trans (ae_of_all _ fun v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, dilateDensity_real_apply hlam, mul_left_comm]
          ))).trans (toL1_smul c (integrable_dilate_coeFn hlam u)) }
    1 fun u ↦ by
      change ‖toL1 (dilateDensity lam (u : ℝ → ℝ))‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_toL1 (integrable_dilate_coeFn hlam u), L1.norm_eq_integral_norm]
      simp_rw [fun v ↦ show |dilateDensity lam (u : ℝ → ℝ) v| = lam * |u (lam * v)| by
        rw [dilateDensity_real_apply hlam, abs_mul, abs_of_pos hlam], integral_const_mul,
        Measure.integral_comp_mul_left (fun w ↦ |u w|) lam, smul_eq_mul,
        abs_of_pos (inv_pos.mpr hlam), Real.norm_eq_abs]; field_simp [hlam.ne']; exact le_rfl
private theorem dilateL1_toL1 {lam : ℝ} (hlam : 0 < lam) (g : ℝ → ℝ) :
    toL1 (dilateDensity lam g) = dilateL1 lam hlam (toL1 g) := by
  by_cases hg : Integrable g volume
  · exact toL1_congr_ae (dilateDensity_ae_comp hlam (toL1_coeFn hg).symm)
  · rw [toL1_of_not_integrable (by rwa [integrable_dilateDensity_iff hlam g]),
      toL1_of_not_integrable hg, map_zero]
private theorem dilateL1_kacCollisionLp {lam : ℝ} (hlam : 0 < lam) (u w : L1R) :
    kacCollisionLp (dilateL1 lam hlam u) (dilateL1 lam hlam w) =
      dilateL1 lam hlam (kacCollisionLp u w) := by
  have hD (x : L1R) : (dilateL1 lam hlam x : ℝ → ℝ) =ᵐ[volume] dilateDensity lam (x : ℝ → ℝ) :=
    toL1_coeFn (integrable_dilate_coeFn hlam x)
  rw [kacCollisionLp_apply, kacCollisionLp_apply, show kacGainLp (dilateL1 lam hlam u)
      (dilateL1 lam hlam w) = dilateL1 lam hlam (kacGainLp u w) by
    rw [kacGainLp_apply_eq_toL1, kacGainLp_apply_eq_toL1, ← dilateL1_toL1 hlam,
      ← kacGain_dilateDensity hlam]
    exact toL1_congr_ae (kacGain_ae_eq_of_ae_eq (hD u) (hD w)), map_sub, map_smul,
    integral_congr_ae (hD w), integral_dilateDensity hlam.ne']

/-- Spatial dilation invariance of mild solutions ($\lambda > 0$). -/
theorem isKacMildSolution_dilateDensity {lam : ℝ} (hlam : 0 < lam)
    {f₀ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} (hf : IsKacMildSolution f₀ f) :
    IsKacMildSolution (dilateDensity lam f₀) (fun t ↦ dilateDensity lam (f t)) := by
  rw [isKacMildSolution_iff] at hf ⊢; rcases hf with ⟨hf_int, hf_cont, hf_eq⟩
  refine ⟨fun t ht ↦ (integrable_dilateDensity_iff hlam (f t)).mpr (hf_int t ht), (by
    simp_rw [dilateL1_toL1 hlam]
    exact (dilateL1 lam hlam).continuous.comp_continuousOn hf_cont), fun t ht ↦ ?_⟩
  have hInt : IntervalIntegrable (fun τ ↦ kacCollisionLp (toL1 (f τ)) (toL1 (f τ))) volume 0 t :=
    ((continuous_kacCollisionLp.comp_continuousOn (hf_cont.prodMk hf_cont)).mono
      (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
  simp_rw [dilateL1_toL1 hlam, dilateL1_kacCollisionLp hlam]
  rw [hf_eq t ht, map_add, (dilateL1 lam hlam).intervalIntegral_comp_comm hInt]

end Papers.arxiv_2609_06290
