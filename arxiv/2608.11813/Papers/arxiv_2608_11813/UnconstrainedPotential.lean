module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11813.UnconstrainedBasic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Unconstrained Riesz Potential Estimates for Positive Orders (Proposition 2.1)

Formalizes the normalized inside (`‖y‖ < 1`), boundary (`‖y‖ = 1`), and outside
(`1 < ‖y‖`) Riesz potential identities and inequalities for `s ≠ 0` in Proposition 2.1
(`Prop_eq msr unconstrained`, lines 712–723 and 1050–1148) of *Confinement transitions in
half-space constrained Riesz gases* (`arXiv:2608.11813v1`).

## Source correspondence & errata

- `main.tex` (`arXiv:2608.11813v1`): Proposition 2.1
  (`Prop_eq msr unconstrained`, lines 712–723 and 1050–1148). Errata: None.
-/

public section

namespace Papers.arxiv_2608_11813

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private noncomputable abbrev Sph (d : ℕ) := Metric.sphere (0 : Euc d) 1
private noncomputable abbrev sphMeas (d : ℕ) : Measure (Sph d) :=
  (volume : Measure (Euc d)).toSphere

private noncomputable def robinConst (d : ℕ) (s : ℝ) : ℝ :=
  2 * Real.Gamma (s / 2 + 2) * Real.Gamma (((d : ℝ) - s) / 2) / (s * Real.Gamma ((d : ℝ) / 2))

private lemma euc_nontrivial {d : ℕ} (hd : 1 ≤ d) : Nontrivial (Euc d) :=
  Module.nontrivial_of_finrank_pos (by rwa [finrank_euclideanSpace_fin])

private lemma ae_ne_self {d : ℕ} (hd : 1 ≤ d) (y : Euc d) : ∀ᵐ x : Euc d ∂volume, x ≠ y := by
  have := euc_nontrivial hd; rw [ae_iff]
  convert (measure_singleton y : (volume : Measure (Euc d)) {y} = 0) using 2; ext x; simp

private lemma ae_norm_ne_one {d : ℕ} (hd : 1 ≤ d) : ∀ᵐ x : Euc d ∂volume, ‖x‖ ≠ 1 := by
  have := euc_nontrivial hd; rw [ae_iff]
  convert Measure.addHaar_sphere (volume : Measure (Euc d)) 0 1 using 2
  ext x; simp [Metric.sphere, dist_zero_right]

private lemma toSphere_real_univ (d : ℕ) :
    (sphMeas d).real univ = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]

private lemma sqrt_pi_pow (d : ℕ) : (Real.sqrt Real.pi) ^ d = Real.pi ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring

private lemma Ioo_split_zero_ae {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (Ioo a b : Set ℝ) =ᵐ[volume] Ioo a 0 ∪ Ioo 0 b := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun t ⟨ht, hn⟩ ↦ ?_) (measure_singleton 0), ?_⟩
  · rcases lt_trichotomy t 0 with h | rfl | h
    · exact absurd (Or.inl ⟨ht.1, h⟩) hn
    · rfl
    · exact absurd (Or.inr ⟨h, ht.2⟩) hn
  · rw [sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo le_rfl hb.le)
      (Ioo_subset_Ioo ha.le le_rfl))]; simp

private lemma integral_Ioo_bij {φ φ' : ℝ → ℝ} {s₁ s₂ : Set ℝ} (hs₁ : MeasurableSet s₁)
    (hd : ∀ x ∈ s₁, HasDerivWithinAt φ (φ' x) s₁ x) (hinj : InjOn φ s₁) (himg : φ '' s₁ = s₂)
    (g : ℝ → ℝ) :
    (IntegrableOn g s₂ ↔ IntegrableOn (fun x ↦ |φ' x| * g (φ x)) s₁) ∧
      ∫ y in s₂, g y = ∫ x in s₁, |φ' x| * g (φ x) :=
  ⟨by conv_lhs => rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul hs₁ hd hinj]
      simp only [smul_eq_mul],
   by rw [← himg, integral_image_eq_integral_abs_deriv_smul hs₁ hd hinj]; simp only [smul_eq_mul]⟩

private lemma integral_Ioo_sq (g : ℝ → ℝ) :
    (IntegrableOn g (Ioo 0 1) ↔ IntegrableOn (fun r ↦ (2 * r) * g (r ^ 2)) (Ioo 0 1)) ∧
      ∫ v in Ioo (0 : ℝ) 1, g v = ∫ r in Ioo (0 : ℝ) 1, (2 * r) * g (r ^ 2) := by
  have himg : (fun x : ℝ ↦ x ^ 2) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext v; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨sq_pos_of_pos hw.1, by nlinarith [hw.1, hw.2]⟩,
      fun ⟨h0, h1⟩ ↦ ⟨Real.sqrt v, ⟨Real.sqrt_pos.mpr h0,
        by simpa using Real.sqrt_lt_sqrt h0.le h1⟩, Real.sq_sqrt h0.le⟩⟩
  have hcon : (fun r ↦ |2 * r| * g (r ^ 2)) =ᵐ[volume.restrict (Ioo 0 1)]
      fun r ↦ (2 * r) * g (r ^ 2) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
      dsimp only; rw [abs_of_pos (by linarith [hr.1])]
  have hb := integral_Ioo_bij (φ' := fun r ↦ 2 * r) measurableSet_Ioo
    (fun r _ ↦ ((hasDerivAt_pow 2 r).congr_deriv (by push_cast; ring)).hasDerivWithinAt)
    (fun _ h₁ _ h₂ h ↦ (sq_eq_sq₀ h₁.1.le h₂.1.le).mp h) himg g
  exact ⟨hb.1.trans (integrable_congr hcon), hb.2.trans (integral_congr_ae hcon)⟩

private lemma integral_Ioo_neg (a b : ℝ) (f : ℝ → ℝ) :
    (IntegrableOn f (Ioo (-b) (-a)) ↔ IntegrableOn (fun t ↦ f (-t)) (Ioo a b)) ∧
      ∫ t in Ioo (-b) (-a), f t = ∫ t in Ioo a b, f (-t) := by
  have himg : (Neg.neg : ℝ → ℝ) '' Ioo a b = Ioo (-b) (-a) := by
    ext x; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩⟩
  simpa [abs_neg, abs_one, one_mul] using integral_Ioo_bij measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn himg f

private lemma integral_Ioo_mul_pos {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    (IntegrableOn f (Ioo 0 c) ↔ IntegrableOn (fun w ↦ c * f (c * w)) (Ioo 0 1)) ∧
      ∫ t in Ioo (0 : ℝ) c, f t = c * ∫ w in Ioo (0 : ℝ) 1, f (c * w) := by
  have himg : (fun x : ℝ ↦ c * x) '' Ioo (0 : ℝ) 1 = Ioo 0 c := by
    ext t; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨mul_pos hc hw.1, by nlinarith [hw.2]⟩,
      fun ⟨h0, h1⟩ ↦ ⟨t / c, ⟨div_pos h0 hc, (div_lt_one hc).mpr h1⟩, by field_simp [hc.ne']⟩⟩
  have hb := integral_Ioo_bij (φ' := fun _ ↦ c) measurableSet_Ioo
    (fun w _ ↦ (((hasDerivAt_id' w).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) himg f
  simpa only [abs_of_pos hc, integral_const_mul] using hb

private lemma rieszPotential_unconstrained_eq_coe_of_integrable {d : ℕ} (hd : 1 ≤ d)
    {s C : ℝ} {y : Euc d}
    (hint : Integrable (fun x ↦ rieszKernelReal s (x - y)) (unconstrainedMeasure d s C)) :
    rieszPotential s (unconstrainedMeasure d s C) y ≠ ⊤ ∧
      (rieszPotential s (unconstrainedMeasure d s C) y).toReal =
        ∫ x, rieszKernelReal s (x - y) ∂unconstrainedMeasure d s C := by
  have := euc_nontrivial hd; set μ := unconstrainedMeasure d s C
  have h0 : μ {y} = 0 := by
    rw [show μ = unconstrainedMeasure d s C from rfl, unconstrainedMeasure_def,
      withDensity_apply _ (measurableSet_singleton y)]
    exact setLIntegral_measure_zero _ _ (measure_singleton y)
  have htop : ∀ᵐ x ∂μ, rieszKernel s (x - y) ≠ ⊤ :=
    (ae_iff.mpr (by convert h0 using 2; ext x; simp : μ {x | ¬x ≠ y} = 0)).mono fun x hxy ↦
      (rieszKernel_of_ne_zero s (sub_ne_zero.mpr hxy)).symm ▸ EReal.coe_ne_top _
  have hcon : (fun x ↦ (rieszKernel s (x - y)).toReal) =ᵐ[μ] fun x ↦ rieszKernelReal s (x - y) :=
    htop.mono fun x hx ↦ by dsimp only; rw [rieszKernel_eq_coe_of_ne_top hx, EReal.toReal_coe]
  have heq : rieszPotential s μ y = ((∫ x, rieszKernelReal s (x - y) ∂μ : ℝ) : EReal) := by
    rw [rieszPotential_def, erealIntegral_of_integrable μ
      (ae_of_all _ fun _ ↦ rieszKernel_ne_bot _ _) htop (hint.congr hcon.symm),
      integral_congr_ae hcon]
  exact ⟨heq ▸ EReal.coe_ne_top _, by rw [heq, EReal.toReal_coe]⟩

private lemma sphere_neg_lintegral_eq {d : ℕ} {F : Sph d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u : Sph d, F (-u) ∂sphMeas d = ∫⁻ u : Sph d, F u ∂sphMeas d := by
  let T : Euc d ≃ₗᵢ[ℝ] Euc d := LinearIsometryEquiv.neg ℝ
  have hpres : ∀ x ∈ Sph d, T x ∈ Sph d := fun x hx ↦ by simpa [T] using hx
  change ∫⁻ u, F (Subtype.map T hpres u) ∂sphMeas d = _
  rw [← lintegral_map hF (T.continuous.measurable.subtype_map hpres),
    LinearIsometryEquiv.map_toSphere, T.measurePreserving.map_eq]

private lemma sphere_pair_potential_eq {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hs0 : s ≠ 0) (y : Euc d)
    (G : Sph d → ℝ) (hG_cont : Continuous G) (hG_nn : ∀ u, 0 ≤ G u)
    (hG_eq : ∫ u : Sph d, G u ∂sphMeas d =
      Real.Gamma (((d : ℝ) - s) / 2) * Real.Gamma (2 - ((d : ℝ) - s) / 2) *
        (1 - (s / (d : ℝ)) * ‖y‖ ^ 2) * (sphMeas d).real univ)
    (hpair : ∀ u : Sph d,
      let α : ℝ := ((d : ℝ) - s) / 2
      let ρ₀ : Euc d → ℝ := fun x ↦ if ‖x‖ < 1 then (1 - ‖x‖ ^ 2) ^ (1 - α) else 0
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * α - 1) * ρ₀ (y + t • (u : Euc d)))) +
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * α - 1) *
          ρ₀ (y + t • ((-u : Sph d) : Euc d)))) = ENNReal.ofReal (G u)) :
    rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y ≠ ⊤ ∧
      2 * (rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y).toReal +
          quadConst d s * ‖y‖ ^ 2 = robinConst d s := by
  have := euc_nontrivial hd; have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set C₀ := quadConst d s; have hC₀ : 0 < C₀ := quadConst_pos (by linarith) hs_high
  have hR1 : unconstrainedRadius d s C₀ = 1 := unconstrainedRadius_quadConst hC₀
  set μ := unconstrainedMeasure d s C₀
  have : IsProbabilityMeasure μ := isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high hC₀
  set α : ℝ := ((d : ℝ) - s) / 2
  set c₀ : ℝ := Real.Gamma (s / 2 + 2) / (Real.Gamma (2 - α) * (Real.sqrt Real.pi) ^ d)
  have hc₀_pos : 0 < c₀ := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by dsimp only [α]; linarith)) (by positivity))
  let ρ₀ : Euc d → ℝ := fun x ↦ if ‖x‖ < 1 then (1 - ‖x‖ ^ 2) ^ (1 - α) else 0
  have hρ₀_meas : Measurable ρ₀ := Measurable.ite
    (measurableSet_lt continuous_norm.measurable measurable_const) (by fun_prop) measurable_const
  let F : Sph d → ℝ≥0∞ := fun u ↦
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * α - 1) * ρ₀ (y + t • (u : Euc d)))
  have hF_meas : Measurable F := (((measurable_snd.pow_const _).mul (hρ₀_meas.comp
    (measurable_const.add (measurable_snd.smul (continuous_subtype_val.measurable.comp
      measurable_fst))))).ennreal_ofReal).lintegral_prod_right'
  have hlint_F : ∫⁻ u : Sph d, F u ∂sphMeas d =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ u : Sph d, G u ∂sphMeas d) := by
    have h2 : (2 : ℝ≥0∞) * ∫⁻ u, F u ∂sphMeas d = ENNReal.ofReal (∫ u, G u ∂sphMeas d) := by
      rw [two_mul]; conv_lhs => rhs; rw [← sphere_neg_lintegral_eq hF_meas]
      rw [← lintegral_add_left hF_meas _, lintegral_congr hpair,
        ofReal_integral_eq_lintegral_ofReal hG_cont.integrable_toSphere (ae_of_all _ hG_nn)]
    rw [← one_mul (∫⁻ u, F u ∂sphMeas d), show (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) * 2 by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num,
      mul_assoc, h2, ← ENNReal.ofReal_mul (by norm_num)]
  have hm_rp : Measurable (fun x : Euc d ↦ ‖x - y‖ ^ (-s)) :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable).pow_const _
  have hm_d : Measurable (fun x : Euc d ↦ ENNReal.ofReal (unconstrainedDensity d s C₀ x)) :=
    (measurable_unconstrainedDensity d s C₀).ennreal_ofReal
  have hlint_dens : ∫⁻ x : Euc d,
      ENNReal.ofReal (unconstrainedDensity d s C₀ x) * ENNReal.ofReal (‖x - y‖ ^ (-s)) =
      ENNReal.ofReal (c₀ * ((1 / 2 : ℝ) * ∫ u : Sph d, G u ∂sphMeas d)) := by
    have hae_eq : (fun x : Euc d ↦ ENNReal.ofReal (unconstrainedDensity d s C₀ x) *
          ENNReal.ofReal (‖x - y‖ ^ (-s))) =ᵐ[volume]
        fun x : Euc d ↦ ENNReal.ofReal c₀ * ENNReal.ofReal (‖x - y‖ ^ (-s) * ρ₀ x) :=
      (ae_norm_ne_one hd).mono fun x hne ↦ by
        dsimp only
        rw [← ENNReal.ofReal_mul (unconstrainedDensity_nonneg hd hs_low hs_high hC₀ x),
          ← ENNReal.ofReal_mul hc₀_pos.le, unconstrainedDensity_def, hR1]
        dsimp only [ρ₀, α]; rcases lt_trichotomy ‖x‖ 1 with hx | hx | hx
        · simp only [hx.le, ↓reduceIte, hx, one_pow, div_one, mul_one]; congr 1; ring
        · exact absurd hx hne
        · simp only [not_le.mpr hx, not_lt.mpr hx.le, ↓reduceIte, zero_mul, mul_zero]
    have htrans : ∫⁻ x : Euc d, ENNReal.ofReal (‖x - y‖ ^ (-s) * ρ₀ x) =
        ∫⁻ z : Euc d, ENNReal.ofReal (‖z‖ ^ (-s) * ρ₀ (y + z)) := by
      rw [← (measurePreserving_add_left (volume : Measure (Euc d)) y).lintegral_comp_emb
        (Homeomorph.addLeft y).measurableEmbedding]
      exact lintegral_congr fun z ↦ by simp [add_sub_cancel_left]
    have hrad : ∀ u : Sph d, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d - 1)) *
            ENNReal.ofReal (‖t • (u : Euc d)‖ ^ (-s) * ρ₀ (y + t • (u : Euc d))) =
          F u := fun u ↦ setLIntegral_congr_fun measurableSet_Ioi fun t (ht0 : 0 < t) ↦ by
      have htn : ‖t • (u : Euc d)‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_of_mem_sphere u, mul_one]
      have htp : t ^ (d - 1) * t ^ (-s) = t ^ (2 * α - 1) := by
        rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht0, Nat.cast_sub hd, Nat.cast_one]
        congr 1; dsimp only [α]; ring
      rw [← ENNReal.ofReal_mul (pow_nonneg ht0.le _), htn, ← mul_assoc, htp]
    have hmul_meas : Measurable (fun x : Euc d ↦ ENNReal.ofReal (‖x - y‖ ^ (-s) * ρ₀ x)) :=
      (hm_rp.mul hρ₀_meas).ennreal_ofReal
    have hmul_meas' : Measurable (fun z : Euc d ↦ ENNReal.ofReal (‖z‖ ^ (-s) * ρ₀ (y + z))) :=
      ((continuous_norm.measurable.pow_const (-s)).mul
        (hρ₀_meas.comp (measurable_const.add measurable_id))).ennreal_ofReal
    rw [lintegral_congr_ae hae_eq, lintegral_const_mul (ENNReal.ofReal c₀) hmul_meas, htrans,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmul_meas',
      finrank_euclideanSpace_fin]
    simp_rw [hrad, hlint_F]; rw [← ENNReal.ofReal_mul hc₀_pos.le]
  have h_int_rp : Integrable (fun x : Euc d ↦ ‖x - y‖ ^ (-s)) μ := by
    refine ⟨hm_rp.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun x : Euc d ↦ ‖‖x - y‖ ^ (-s)‖ₑ) =
        fun x ↦ ENNReal.ofReal (‖x - y‖ ^ (-s)) from funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)],
      show μ = unconstrainedMeasure d s C₀ from rfl, unconstrainedMeasure_def,
      lintegral_withDensity_eq_lintegral_mul volume hm_d hm_rp.ennreal_ofReal]
    exact lt_of_eq_of_lt hlint_dens ENNReal.ofReal_lt_top
  obtain ⟨hpot_nt, hpot_eq⟩ := rieszPotential_unconstrained_eq_coe_of_integrable hd
    ((h_int_rp.const_mul (1 / s)).congr
      (ae_of_all _ fun x ↦ (rieszKernelReal_of_ne_zero hs0 _).symm))
  refine ⟨hpot_nt, ?_⟩
  have hrp_val : ∫ x : Euc d, ‖x - y‖ ^ (-s) ∂μ =
      c₀ * ((1 / 2 : ℝ) * ∫ u : Sph d, G u ∂sphMeas d) := by
    have hof : ENNReal.ofReal (∫ x : Euc d, ‖x - y‖ ^ (-s) ∂μ) =
        ENNReal.ofReal (c₀ * ((1 / 2 : ℝ) * ∫ u : Sph d, G u ∂sphMeas d)) := by
      rw [ofReal_integral_eq_lintegral_ofReal h_int_rp
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _),
        show μ = unconstrainedMeasure d s C₀ from rfl, unconstrainedMeasure_def,
        lintegral_withDensity_eq_lintegral_mul volume hm_d hm_rp.ennreal_ofReal]
      simpa only [Pi.mul_apply] using hlint_dens
    have hof' := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_ofReal (mul_nonneg hc₀_pos.le (mul_nonneg (by norm_num)
        (integral_nonneg hG_nn)))] at hof'
  have hker_val :
      ∫ x : Euc d, rieszKernelReal s (x - y) ∂μ = (1 / s) * ∫ x, ‖x - y‖ ^ (-s) ∂μ := by
    rw [show (fun x ↦ rieszKernelReal s (x - y)) = fun x ↦ (1 / s) * ‖x - y‖ ^ (-s) from
      funext fun x ↦ rieszKernelReal_of_ne_zero hs0 _, integral_const_mul]
  rw [hpot_eq, hker_val, hrp_val, hG_eq, toSphere_real_univ]
  dsimp only [c₀, C₀, robinConst]
  rw [quadConst_def, sqrt_pi_pow, Real.Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0),
    show ((d : ℝ) - s) / 2 = α from rfl]
  have hGd_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2α_ne : Real.Gamma (2 - α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by dsimp only [α]; linarith)).ne'
  have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hs0, hGd_ne, hG2α_ne, hpi_ne, (by positivity : (d : ℝ) ≠ 0)]; ring

/-! ### Section 1: Chord Möbius Identity and Inside Potential (`‖y‖ < 1`) -/

private lemma chord_mobius_half_fold {α u₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hu₀ : |u₀| < 1) :
    IntegrableOn (fun w : ℝ ↦
        |w| ^ (2 * α - 1) * (1 - w ^ 2) ^ (1 - α) * (1 + u₀ * w) ^ (-3 : ℝ)) (Ioo (-1) 1) ∧
      ∫ w in Ioo (-1 : ℝ) 1,
          |w| ^ (2 * α - 1) * (1 - w ^ 2) ^ (1 - α) * (1 + u₀ * w) ^ (-3 : ℝ) =
        Real.Gamma α * Real.Gamma (2 - α) * (1 - u₀ ^ 2) ^ (-α - 1) *
          (1 + (2 * α - 1) * u₀ ^ 2) := by
  have hbeta_int : IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) * (1 - v) ^ (1 - α)) (Ioo 0 1) := by
    simpa only [show (2 - α) - 1 = 1 - α by ring] using
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := α) (b := 2 - α)).mpr
        ⟨hα0, by linarith⟩
  let Φ : ℝ → ℝ := fun v ↦
    (1 - u₀ * Real.sqrt v) ^ (-3 : ℝ) + (1 + u₀ * Real.sqrt v) ^ (-3 : ℝ)
  have h1u0 : 0 < 1 - |u₀| := sub_pos.mpr hu₀
  have hv_int : IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) * (1 - v) ^ (1 - α) * Φ v) (Ioo 0 1) := by
    refine Integrable.mono' (hbeta_int.const_mul (2 * (1 - |u₀|) ^ (-3 : ℝ)))
      (hbeta_int.aestronglyMeasurable.mul (by fun_prop : Measurable Φ).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v ⟨hv0, hv1⟩
    have habs : |u₀ * Real.sqrt v| ≤ |u₀| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
      exact mul_le_of_le_one_right (abs_nonneg u₀)
        (by simpa using (Real.sqrt_lt_sqrt hv0.le hv1).le)
    have hle1 : 1 - |u₀| ≤ 1 - u₀ * Real.sqrt v := by linarith [(abs_le.mp habs).2]
    have hle2 : 1 - |u₀| ≤ 1 + u₀ * Real.sqrt v := by linarith [(abs_le.mp habs).1]
    have h1 := Real.rpow_le_rpow_of_nonpos h1u0 hle1 (by norm_num : (-3 : ℝ) ≤ 0)
    have h2 := Real.rpow_le_rpow_of_nonpos h1u0 hle2 (by norm_num : (-3 : ℝ) ≤ 0)
    have hv_nn : 0 ≤ v ^ (α - 1) * (1 - v) ^ (1 - α) :=
      mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.rpow_nonneg (by linarith) _)
    have hΦ : Φ v ≤ 2 * (1 - |u₀|) ^ (-3 : ℝ) := by dsimp only [Φ]; linarith
    rw [norm_mul, Real.norm_of_nonneg hv_nn, Real.norm_of_nonneg
      (add_nonneg (Real.rpow_nonneg (h1u0.le.trans hle1) _)
        (Real.rpow_nonneg (h1u0.le.trans hle2) _))]
    exact (mul_le_mul_of_nonneg_left hΦ hv_nn).trans_eq (mul_comm _ _)
  have hjac : ∀ w ∈ Ioo (0 : ℝ) 1,
      (2 * w) * ((w ^ 2) ^ (α - 1) * (1 - w ^ 2) ^ (1 - α) * Φ (w ^ 2)) =
        2 * (w ^ (2 * α - 1) * (1 - w ^ 2) ^ (1 - α) *
          ((1 - u₀ * w) ^ (-3 : ℝ) + (1 + u₀ * w) ^ (-3 : ℝ))) := fun w hw ↦ by
    have hpow : (w ^ 2) ^ (α - 1) = w ^ (2 * α - 2) := by
      rw [← Real.rpow_natCast w 2, ← Real.rpow_mul hw.1.le]; congr 1; push_cast; ring
    have hwp : w * w ^ (2 * α - 2) = w ^ (2 * α - 1) := by
      nth_rw 1 [← Real.rpow_one w]; rw [← Real.rpow_add hw.1]; congr 1; ring
    dsimp only [Φ]; rw [hpow, Real.sqrt_sq hw.1.le]
    linear_combination
      2 * (1 - w ^ 2) ^ (1 - α) * ((1 - u₀ * w) ^ (-3 : ℝ) + (1 + u₀ * w) ^ (-3 : ℝ)) * hwp
  have hpos_int : IntegrableOn (fun w : ℝ ↦ w ^ (2 * α - 1) * (1 - w ^ 2) ^ (1 - α) *
      ((1 - u₀ * w) ^ (-3 : ℝ) + (1 + u₀ * w) ^ (-3 : ℝ))) (Ioo 0 1) :=
    (((integral_Ioo_sq _).1.mp hv_int).const_mul (1 / 2)).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun w hw ↦ by dsimp only; rw [hjac w hw]; ring)
  have hpos_val : ∫ w in Ioo (0 : ℝ) 1, w ^ (2 * α - 1) * (1 - w ^ 2) ^ (1 - α) *
        ((1 - u₀ * w) ^ (-3 : ℝ) + (1 + u₀ * w) ^ (-3 : ℝ)) =
      Real.Gamma α * Real.Gamma (2 - α) * (1 - u₀ ^ 2) ^ (-α - 1) *
        (1 + (2 * α - 1) * u₀ ^ 2) := by
    have himg := (integral_Ioo_sq (fun v ↦ v ^ (α - 1) * (1 - v) ^ (1 - α) * Φ v)).2
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      chord_mobius_beta_integral hα0 hα2 hu₀,
      setIntegral_congr_fun measurableSet_Ioo hjac, integral_const_mul] at himg
    linarith
  let fpos : ℝ → ℝ := fun w ↦ |w| ^ (2 * α - 1) * (1 - w ^ 2) ^ (1 - α) * (1 + u₀ * w) ^ (-3 : ℝ)
  let fneg : ℝ → ℝ := fun w ↦ |w| ^ (2 * α - 1) * (1 - w ^ 2) ^ (1 - α) * (1 - u₀ * w) ^ (-3 : ℝ)
  have hf_sum : IntegrableOn (fun w : ℝ ↦ fneg w + fpos w) (Ioo 0 1) := hpos_int.congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun w hw ↦ by
      dsimp only [fpos, fneg]; rw [abs_of_pos hw.1]; ring)
  have h01_fpos : IntegrableOn fpos (Ioo 0 1) := by
    refine Integrable.mono' hf_sum (by fun_prop : Measurable fpos).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have h1u : |u₀ * w| < 1 := by
      rw [abs_mul, abs_of_pos hw.1]
      exact (mul_le_of_le_one_right (abs_nonneg u₀) hw.2.le).trans_lt hu₀
    have hp : 0 ≤ fpos w := mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (by nlinarith [hw.1, hw.2]) _))
      (Real.rpow_nonneg (by linarith [(abs_lt.mp h1u).1]) _)
    have hn : 0 ≤ fneg w := mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (by nlinarith [hw.1, hw.2]) _))
      (Real.rpow_nonneg (by linarith [(abs_lt.mp h1u).2]) _)
    rw [Real.norm_of_nonneg hp]; dsimp only [fpos, fneg]; linarith
  have h01_fneg : IntegrableOn fneg (Ioo 0 1) := (hf_sum.sub h01_fpos).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun w _ ↦ by
      dsimp only [Pi.sub_apply, fpos, fneg]; ring)
  have hneg_eq : (fun t : ℝ ↦ fpos (-t)) = fneg := funext fun t ↦ by
    simp only [fpos, fneg, abs_neg, neg_sq, mul_neg, ← sub_eq_add_neg]
  have hm10_int : IntegrableOn fpos (Ioo (-1) 0) := by
    simpa only [neg_zero] using (integral_Ioo_neg 0 1 fpos).1.mpr (hneg_eq.symm ▸ h01_fneg)
  have hm10_val : ∫ w in Ioo (-1 : ℝ) 0, fpos w = ∫ w in Ioo (0 : ℝ) 1, fneg w := by
    simpa [neg_zero, hneg_eq] using (integral_Ioo_neg 0 1 fpos).2
  have hsplit := Ioo_split_zero_ae (by norm_num : (-1 : ℝ) < 0) zero_lt_one
  refine ⟨(hm10_int.union h01_fpos).congr_set_ae hsplit, ?_⟩
  rw [setIntegral_congr_set hsplit, setIntegral_union (disjoint_left.mpr fun w h1 h2 ↦
    by linarith [h1.2, h2.1]) measurableSet_Ioo hm10_int h01_fpos, hm10_val,
    ← integral_add h01_fneg h01_fpos, ← hpos_val]
  exact setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by
    dsimp only [Pi.add_apply, fneg, fpos]; rw [abs_of_pos hw.1]; ring

private lemma chord_integral_unit_eq {α u₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hu₀ : |u₀| < 1) :
    IntegrableOn (fun x : ℝ ↦ |x - u₀| ^ (2 * α - 1) * (1 - x ^ 2) ^ (1 - α)) (Ioo (-1) 1) ∧
      ∫ x in Ioo (-1 : ℝ) 1, |x - u₀| ^ (2 * α - 1) * (1 - x ^ 2) ^ (1 - α) =
        Real.Gamma α * Real.Gamma (2 - α) * (1 + (2 * α - 1) * u₀ ^ 2) := by
  let ψ : ℝ → ℝ := fun w ↦ (w + u₀) / (1 + u₀ * w)
  have h1u0_sq : 0 < 1 - u₀ ^ 2 := by
    have : u₀ ^ 2 < 1 := by simpa [sq_abs] using (by nlinarith [abs_nonneg u₀] : |u₀| ^ 2 < 1)
    linarith
  have hden_pos : ∀ w ∈ Ioo (-1 : ℝ) 1, 0 < 1 + u₀ * w := fun w hw ↦ by
    have h1 : |u₀ * w| < 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg u₀)
        (abs_lt.mpr ⟨hw.1, hw.2⟩ : |w| < 1).le).trans_lt hu₀
    linarith [(abs_lt.mp h1).1]
  have hψ_deriv : ∀ w ∈ Ioo (-1 : ℝ) 1,
      HasDerivWithinAt ψ ((1 - u₀ ^ 2) / (1 + u₀ * w) ^ 2) (Ioo (-1) 1) w := fun w hw ↦ by
    have hd := (hden_pos w hw).ne'
    exact ((((hasDerivAt_id' w).add_const u₀).div (((hasDerivAt_id' w).const_mul u₀).const_add 1)
      hd).congr_deriv (by field_simp [hd]; ring)).hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioo (-1) 1) := fun w₁ hw₁ w₂ hw₂ h ↦ by
    have h1 := (div_eq_div_iff (hden_pos w₁ hw₁).ne' (hden_pos w₂ hw₂).ne').mp h
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith : (1 - u₀ ^ 2) * (w₁ - w₂) = 0)).resolve_left h1u0_sq.ne')
  have hψ_img : ψ '' Ioo (-1 : ℝ) 1 = Ioo (-1) 1 := by
    ext x; simp only [mem_image, mem_Ioo, ψ]; constructor
    · rintro ⟨w, hw, rfl⟩; have hd := hden_pos w hw
      exact ⟨(lt_div_iff₀ hd).mpr (by nlinarith [hw.1, (abs_lt.mp hu₀).1, (abs_lt.mp hu₀).2]),
        (div_lt_iff₀ hd).mpr (by nlinarith [hw.2, (abs_lt.mp hu₀).1, (abs_lt.mp hu₀).2])⟩
    · intro hx
      have h1 : |u₀ * x| < 1 := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg u₀)
          (abs_lt.mpr ⟨hx.1, hx.2⟩ : |x| < 1).le).trans_lt hu₀
      have hd : 0 < 1 - u₀ * x := by linarith [(abs_lt.mp h1).2]
      refine ⟨(x - u₀) / (1 - u₀ * x), ⟨(lt_div_iff₀ hd).mpr (by nlinarith [hx.1,
        (abs_lt.mp hu₀).1, (abs_lt.mp hu₀).2]), (div_lt_iff₀ hd).mpr (by nlinarith [hx.2,
        (abs_lt.mp hu₀).1, (abs_lt.mp hu₀).2])⟩, ?_⟩
      have hnum : (x - u₀) / (1 - u₀ * x) + u₀ = (1 - u₀ ^ 2) * x / (1 - u₀ * x) := by
        rw [div_add' _ _ _ hd.ne']; congr 1; ring
      have hden : 1 + u₀ * ((x - u₀) / (1 - u₀ * x)) = (1 - u₀ ^ 2) / (1 - u₀ * x) := by
        rw [mul_div_assoc', add_div' _ _ _ hd.ne']; congr 1; ring
      rw [hnum, hden, div_div_div_cancel_right₀ hd.ne', mul_div_cancel_left₀ _ h1u0_sq.ne']
  have hjac : ∀ w ∈ Ioo (-1 : ℝ) 1,
      |(1 - u₀ ^ 2) / (1 + u₀ * w) ^ 2| * (|ψ w - u₀| ^ (2 * α - 1) * (1 - (ψ w) ^ 2) ^ (1 - α)) =
        (1 - u₀ ^ 2) ^ (α + 1) *
          (|w| ^ (2 * α - 1) * (1 - w ^ 2) ^ (1 - α) * (1 + u₀ * w) ^ (-3 : ℝ)) := fun w hw ↦ by
    have hd := hden_pos w hw; have hd' : 1 + w * u₀ ≠ 0 := by linarith
    have h1w2 : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
    have hder : |(1 - u₀ ^ 2) / (1 + u₀ * w) ^ 2| = (1 - u₀ ^ 2) * (1 + u₀ * w) ^ (-2 : ℝ) := by
      rw [abs_of_pos (div_pos h1u0_sq (sq_pos_of_pos hd)), div_eq_mul_inv,
        ← Real.rpow_two (1 + u₀ * w), ← Real.rpow_neg hd.le]
    have hp1 : |ψ w - u₀| ^ (2 * α - 1) =
        (1 - u₀ ^ 2) ^ (2 * α - 1) * (1 + u₀ * w) ^ (-(2 * α - 1)) * |w| ^ (2 * α - 1) := by
      rw [show ψ w - u₀ = ((1 - u₀ ^ 2) / (1 + u₀ * w)) * w by
          dsimp only [ψ]; field_simp [hd.ne', hd']; ring,
        abs_mul, abs_of_pos (div_pos h1u0_sq hd),
        Real.mul_rpow (div_pos h1u0_sq hd).le (abs_nonneg w),
        Real.div_rpow h1u0_sq.le hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le]
    have hp2 : (1 - (ψ w) ^ 2) ^ (1 - α) =
        (1 - u₀ ^ 2) ^ (1 - α) * (1 - w ^ 2) ^ (1 - α) * (1 + u₀ * w) ^ (-2 * (1 - α)) := by
      rw [show 1 - (ψ w) ^ 2 = (1 - u₀ ^ 2) * (1 - w ^ 2) / (1 + u₀ * w) ^ 2 by
          dsimp only [ψ]; field_simp [hd.ne', hd']; ring,
        Real.div_rpow (mul_pos h1u0_sq h1w2).le (sq_nonneg _), Real.mul_rpow h1u0_sq.le h1w2.le,
        div_eq_mul_inv, ← Real.rpow_neg (sq_nonneg _), ← Real.rpow_natCast (1 + u₀ * w) 2,
        ← Real.rpow_mul hd.le]
      congr 2; push_cast; ring
    have hc1 : (1 - u₀ ^ 2) * (1 - u₀ ^ 2) ^ (2 * α - 1) * (1 - u₀ ^ 2) ^ (1 - α) =
        (1 - u₀ ^ 2) ^ (α + 1) := by
      nth_rw 1 [← Real.rpow_one (1 - u₀ ^ 2)]
      rw [← Real.rpow_add h1u0_sq, ← Real.rpow_add h1u0_sq]; congr 1; ring
    have hc2 : (1 + u₀ * w) ^ (-2 : ℝ) * (1 + u₀ * w) ^ (-(2 * α - 1)) *
        (1 + u₀ * w) ^ (-2 * (1 - α)) = (1 + u₀ * w) ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hd, ← Real.rpow_add hd]; congr 1; ring
    rw [hder, hp1, hp2]
    linear_combination (|w| ^ (2 * α - 1) * (1 - w ^ 2) ^ (1 - α)) *
      (hc1 * (1 + u₀ * w) ^ (-3 : ℝ) + (1 - u₀ ^ 2) * (1 - u₀ ^ 2) ^ (2 * α - 1) *
        (1 - u₀ ^ 2) ^ (1 - α) * hc2)
  obtain ⟨hint_w, hval_w⟩ := chord_mobius_half_fold hα0 hα2 hu₀
  obtain ⟨hbij_int, hbij_val⟩ := integral_Ioo_bij measurableSet_Ioo hψ_deriv hψ_inj hψ_img
    (fun x : ℝ ↦ |x - u₀| ^ (2 * α - 1) * (1 - x ^ 2) ^ (1 - α))
  refine ⟨hbij_int.mpr ((hint_w.const_mul ((1 - u₀ ^ 2) ^ (α + 1))).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun w hw ↦ (hjac w hw).symm)), ?_⟩
  rw [hbij_val, setIntegral_congr_fun measurableSet_Ioo hjac, integral_const_mul, hval_w]
  have hc_pow : (1 - u₀ ^ 2) ^ (α + 1) * (1 - u₀ ^ 2) ^ (-α - 1) = 1 := by
    rw [← Real.rpow_add h1u0_sq, show α + 1 + (-α - 1) = 0 by ring, Real.rpow_zero]
  linear_combination Real.Gamma α * Real.Gamma (2 - α) * (1 + (2 * α - 1) * u₀ ^ 2) * hc_pow

private lemma chord_integral_shifted_eq {α b r : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hr : |b| < r) :
    IntegrableOn (fun t : ℝ ↦ |t| ^ (2 * α - 1) * (r ^ 2 - (t + b) ^ 2) ^ (1 - α))
        (Ioo (-r - b) (r - b)) ∧
      ∫ t in Ioo (-r - b) (r - b), |t| ^ (2 * α - 1) * (r ^ 2 - (t + b) ^ 2) ^ (1 - α) =
        Real.Gamma α * Real.Gamma (2 - α) * (r ^ 2 + (2 * α - 1) * b ^ 2) := by
  have hr_pos : 0 < r := (abs_nonneg b).trans_lt hr
  let u₀ := b / r; have hu₀ : |u₀| < 1 := by rwa [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
  let φ : ℝ → ℝ := fun t ↦ (t + b) / r
  have hφ_deriv : ∀ t ∈ Ioo (-r - b) (r - b), HasDerivWithinAt φ r⁻¹ (Ioo (-r - b) (r - b)) t :=
    fun t _ ↦ (((hasDerivAt_id' t).add_const b).div_const r).congr_deriv
      (by ring) |>.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo (-r - b) (r - b)) := fun _ _ _ _ h ↦ by
    linarith [mul_right_cancel₀ hr_pos.ne' ((div_eq_div_iff hr_pos.ne' hr_pos.ne').mp h)]
  have hφ_img : φ '' Ioo (-r - b) (r - b) = Ioo (-1) 1 := by
    ext x; simp only [mem_image, mem_Ioo, φ]; constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨(lt_div_iff₀ hr_pos).mpr (by linarith), (div_lt_iff₀ hr_pos).mpr (by linarith)⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨r * x - b, ⟨by nlinarith, by nlinarith⟩, by field_simp [hr_pos.ne']; ring⟩
  have hjac : ∀ t ∈ Ioo (-r - b) (r - b),
      |r⁻¹| * (|φ t - u₀| ^ (2 * α - 1) * (1 - (φ t) ^ 2) ^ (1 - α)) =
        r ^ (-2 : ℝ) * (|t| ^ (2 * α - 1) * (r ^ 2 - (t + b) ^ 2) ^ (1 - α)) := fun t ht ↦ by
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hrt : 0 < r ^ 2 - (t + b) ^ 2 := by nlinarith [ht.1, ht.2]
    have hp1 : |φ t - u₀| ^ (2 * α - 1) = r ^ (-(2 * α - 1)) * |t| ^ (2 * α - 1) := by
      rw [show φ t - u₀ = r⁻¹ * t by dsimp only [φ, u₀]; field_simp [hr_pos.ne']; ring,
        abs_mul, abs_of_pos (inv_pos.mpr hr_pos), Real.mul_rpow (inv_pos.mpr hr_pos).le
        (abs_nonneg t), ← Real.rpow_neg_one, ← Real.rpow_mul hr_pos.le]; congr 2; ring
    have hp2 : (1 - (φ t) ^ 2) ^ (1 - α) =
        r ^ (-2 * (1 - α)) * (r ^ 2 - (t + b) ^ 2) ^ (1 - α) := by
      rw [show 1 - (φ t) ^ 2 = (r ^ 2)⁻¹ * (r ^ 2 - (t + b) ^ 2) by
          dsimp only [φ]; field_simp [hr_pos.ne'],
        Real.mul_rpow (inv_pos.mpr hr2_pos).le hrt.le, ← Real.rpow_neg_one (r ^ 2),
        ← Real.rpow_mul hr2_pos.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]
      congr 2; push_cast; ring
    have hc : r ^ (-1 : ℝ) * r ^ (-(2 * α - 1)) * r ^ (-2 * (1 - α)) = r ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
    rw [abs_of_pos (inv_pos.mpr hr_pos), ← Real.rpow_neg_one, hp1, hp2]
    linear_combination (|t| ^ (2 * α - 1) * (r ^ 2 - (t + b) ^ 2) ^ (1 - α)) * hc
  have hr2_inv : r ^ 2 * r ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_two r, ← Real.rpow_add hr_pos, show (2 : ℝ) + -2 = 0 by ring, Real.rpow_zero]
  obtain ⟨hint_x, hval_x⟩ := chord_integral_unit_eq hα0 hα2 hu₀
  obtain ⟨hbij_int, hbij_val⟩ := integral_Ioo_bij measurableSet_Ioo hφ_deriv hφ_inj hφ_img
    (fun x : ℝ ↦ |x - u₀| ^ (2 * α - 1) * (1 - x ^ 2) ^ (1 - α))
  refine ⟨((hbij_int.mp hint_x).const_mul (r ^ 2)).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      dsimp only; rw [hjac t ht, ← mul_assoc, hr2_inv, one_mul]), ?_⟩
  rw [hbij_val, setIntegral_congr_fun measurableSet_Ioo hjac, integral_const_mul] at hval_x
  have hmul := congrArg (r ^ 2 * ·) hval_x.symm
  rw [← mul_assoc (r ^ 2) (r ^ (-2 : ℝ)), hr2_inv, one_mul] at hmul
  have halg : r ^ 2 * (1 + (2 * α - 1) * u₀ ^ 2) = r ^ 2 + (2 * α - 1) * b ^ 2 := by
    dsimp only [u₀]; field_simp [hr_pos.ne']
  rw [← hmul, mul_left_comm, halg]

/-- Normalized inside potential formula (`‖y‖ < 1`, `s ≠ 0`, `C = quadConst d s`):
`rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y ≠ ⊤` and
`2 * U_s(y) + C_{d,s} ‖y‖^2 = 2 Γ(s/2 + 2) Γ((d - s)/2) / (s Γ(d/2))`. -/
theorem rieszPotential_unconstrained_eq_of_norm_lt_one {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hs0 : s ≠ 0) {y : EuclideanSpace ℝ (Fin d)}
    (hy : ‖y‖ < 1) :
    rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y ≠ ⊤ ∧
      2 * (rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y).toReal +
          quadConst d s * ‖y‖ ^ 2 =
        2 * Real.Gamma (s / 2 + 2) * Real.Gamma (((d : ℝ) - s) / 2) /
          (s * Real.Gamma ((d : ℝ) / 2)) := by
  set α : ℝ := ((d : ℝ) - s) / 2
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα2 : α < 2 := by dsimp only [α]; linarith
  let G : Metric.sphere (0 : Euc d) 1 → ℝ := fun u ↦
    Real.Gamma α * Real.Gamma (2 - α) * (1 - ‖y‖ ^ 2 + ((d : ℝ) - s) * ⟪y, (u : Euc d)⟫ ^ 2)
  have hG_nn : ∀ u, 0 ≤ G u := fun u ↦ by
    have := Real.Gamma_pos_of_pos hα0; have := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - α)
    have : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have : 0 ≤ (d : ℝ) - s := by linarith
    dsimp only [G]; positivity
  have hG_eq : ∫ u : Metric.sphere (0 : Euc d) 1, G u ∂(volume : Measure (Euc d)).toSphere =
      Real.Gamma α * Real.Gamma (2 - α) * (1 - (s / (d : ℝ)) * ‖y‖ ^ 2) *
        (volume : Measure (Euc d)).toSphere.real univ := by
    have h2 : Integrable (fun u : Metric.sphere (0 : Euc d) 1 ↦
        ((d : ℝ) - s) * ⟪y, (u : Euc d)⟫ ^ 2) (volume : Measure (Euc d)).toSphere :=
      ((continuous_const.inner continuous_subtype_val).pow 2).integrable_toSphere.const_mul _
    simp_rw [G, integral_const_mul, integral_add continuous_const.integrable_toSphere h2,
      integral_const, smul_eq_mul, integral_const_mul, integral_toSphere_inner_sq hd y]
    field_simp [(by positivity : (d : ℝ) ≠ 0)]; ring
  refine sphere_pair_potential_eq hd hs_low hs_high hs0 y G (by fun_prop) hG_nn hG_eq fun u ↦ ?_
  dsimp only; set b := ⟪y, (u : Euc d)⟫; set r := Real.sqrt (1 - ‖y‖ ^ 2 + b ^ 2)
  have h1y2 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hr_sq : r ^ 2 = 1 - ‖y‖ ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr_b : |b| < r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
  have hray : ∀ (v : Metric.sphere (0 : Euc d) 1) (bv : ℝ), ⟪y, (v : Euc d)⟫ = bv → |bv| = |b| →
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * α - 1) *
          if ‖y + t • (v : Euc d)‖ < 1 then (1 - ‖y + t • (v : Euc d)‖ ^ 2) ^ (1 - α) else 0)) =
        ENNReal.ofReal (∫ t in Ioo (0 : ℝ) (r - bv),
          |t| ^ (2 * α - 1) * (r ^ 2 - (t + bv) ^ 2) ^ (1 - α)) ∧
        IntegrableOn (fun t : ℝ ↦ |t| ^ (2 * α - 1) * (r ^ 2 - (t + bv) ^ 2) ^ (1 - α))
          (Ioo 0 (r - bv)) := fun v bv hbv habs ↦ by
    have hrv_b : |bv| < r := habs ▸ hr_b
    have hr_eq : r ^ 2 = 1 - ‖y‖ ^ 2 + bv ^ 2 := by rw [hr_sq, ← sq_abs b, ← habs, sq_abs]
    have hnorm_sq : ∀ t : ℝ, ‖y + t • (v : Euc d)‖ ^ 2 = ‖y‖ ^ 2 + 2 * bv * t + t ^ 2 :=
      fun t ↦ by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere v, mul_one,
          sq_abs, real_inner_smul_right, hbv]; ring
    have hmem : ∀ t : ℝ, 0 < t → (‖y + t • (v : Euc d)‖ < 1 ↔ t < r - bv) := fun t _ ↦ by
      rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnorm_sq t]; constructor
      · intro hlt
        have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith : (t + bv) ^ 2 < r ^ 2)
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.sqrt_nonneg _)] at h2
        linarith [(abs_lt.mp h2).2]
      · intro hlt; have : (t + bv) ^ 2 < r ^ 2 :=
          sq_lt_sq' (by linarith [(abs_lt.mp hrv_b).1]) (by linarith); linarith
    have hint : IntegrableOn (fun t : ℝ ↦ |t| ^ (2 * α - 1) * (r ^ 2 - (t + bv) ^ 2) ^ (1 - α))
        (Ioo 0 (r - bv)) := (chord_integral_shifted_eq hα0 hα2 hrv_b).1.mono_set
      (Ioo_subset_Ioo (by linarith [(abs_lt.mp hrv_b).1]) le_rfl)
    refine ⟨?_, hint⟩
    have hcongr : EqOn (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * α - 1) *
          if ‖y + t • (v : Euc d)‖ < 1 then (1 - ‖y + t • (v : Euc d)‖ ^ 2) ^ (1 - α) else 0))
        (fun t : ℝ ↦ (Ioo 0 (r - bv)).indicator (fun t ↦ ENNReal.ofReal
          (|t| ^ (2 * α - 1) * (r ^ 2 - (t + bv) ^ 2) ^ (1 - α))) t) (Ioi 0) :=
      fun t (ht0 : 0 < t) ↦ by
        by_cases hlt : ‖y + t • (v : Euc d)‖ < 1
        · have halg : 1 - ‖y + t • (v : Euc d)‖ ^ 2 = r ^ 2 - (t + bv) ^ 2 := by
            rw [hnorm_sq t, hr_eq]; ring
          simp only [hlt, ↓reduceIte, indicator_of_mem (show t ∈ Ioo 0 (r - bv) from
            ⟨ht0, (hmem t ht0).mp hlt⟩), abs_of_pos ht0, halg]
        · simp only [hlt, ↓reduceIte, mul_zero, ENNReal.ofReal_zero,
            indicator_of_notMem (fun h ↦ hlt ((hmem t ht0).mpr h.2) : t ∉ Ioo 0 (r - bv))]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, (abs_lt.mp hrv_b).1]) _)
  obtain ⟨hFu, hint_pos⟩ := hray u b rfl rfl
  obtain ⟨hFnu, _⟩ := hray (-u) (-b)
    (by change ⟪y, -(u : Euc d)⟫ = -b; rw [inner_neg_right]) (abs_neg b)
  rw [sub_neg_eq_add] at hFnu
  have hval_neg : ∫ t in Ioo (-r - b) 0, |t| ^ (2 * α - 1) * (r ^ 2 - (t + b) ^ 2) ^ (1 - α) =
      ∫ t in Ioo 0 (r + b), |t| ^ (2 * α - 1) * (r ^ 2 - (t + -b) ^ 2) ^ (1 - α) := by
    have h := (integral_Ioo_neg 0 (r + b)
      (fun t ↦ |t| ^ (2 * α - 1) * (r ^ 2 - (t + b) ^ 2) ^ (1 - α))).2
    rw [neg_zero, show -(r + b) = -r - b by ring] at h
    rw [h]; exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      simp only [abs_neg, show (-t + b) ^ 2 = (t + -b) ^ 2 by ring]
  have hint_neg : IntegrableOn (fun t : ℝ ↦ |t| ^ (2 * α - 1) * (r ^ 2 - (t + b) ^ 2) ^ (1 - α))
      (Ioo (-r - b) 0) := (chord_integral_shifted_eq hα0 hα2 hr_b).1.mono_set
    (Ioo_subset_Ioo le_rfl (sub_pos.mpr (abs_lt.mp hr_b).2).le)
  have hnn : ∀ c₁ c₂ : ℝ, -r - b ≤ c₁ → c₂ ≤ r - b →
      0 ≤ ∫ t in Ioo c₁ c₂, |t| ^ (2 * α - 1) * (r ^ 2 - (t + b) ^ 2) ^ (1 - α) :=
    fun _ _ h₁ h₂ ↦ setIntegral_nonneg measurableSet_Ioo fun t ht ↦ mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, h₁, h₂]) _)
  change (∫⁻ t in Ioi 0, _) + (∫⁻ t in Ioi 0, _) = _
  rw [show ((d : ℝ) - s) / 2 = α from rfl, hFu, hFnu, ← hval_neg,
    ← ENNReal.ofReal_add (hnn 0 (r - b) (by linarith [(abs_lt.mp hr_b).1]) le_rfl)
      (hnn (-r - b) 0 le_rfl (by linarith [(abs_lt.mp hr_b).2])),
    add_comm (∫ t in Ioo 0 _, _),
    ← setIntegral_union (disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Ioo hint_neg hint_pos,
    ← setIntegral_congr_set (Ioo_split_zero_ae (by linarith [(abs_lt.mp hr_b).1])
      (sub_pos.mpr (abs_lt.mp hr_b).2)), (chord_integral_shifted_eq hα0 hα2 hr_b).2, hr_sq]
  congr 1; dsimp only [G, α]; ring

/-! ### Section 2: Boundary Potential (`‖y‖ = 1`) -/

/-- Normalized boundary potential formula (`‖y‖ = 1`, `s ≠ 0`, `C = quadConst d s`):
`rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y ≠ ⊤` and
`2 * U_s(y) + C_{d,s} ‖y‖^2 = 2 Γ(s/2 + 2) Γ((d - s)/2) / (s Γ(d/2))`. -/
theorem rieszPotential_unconstrained_eq_of_norm_eq_one {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hs0 : s ≠ 0) {y : EuclideanSpace ℝ (Fin d)}
    (hy : ‖y‖ = 1) :
    rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y ≠ ⊤ ∧
      2 * (rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y).toReal +
          quadConst d s * ‖y‖ ^ 2 =
        2 * Real.Gamma (s / 2 + 2) * Real.Gamma (((d : ℝ) - s) / 2) /
          (s * Real.Gamma ((d : ℝ) / 2)) := by
  set α : ℝ := ((d : ℝ) - s) / 2
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα2 : α < 2 := by dsimp only [α]; linarith
  let G : Sph d → ℝ := fun u ↦
    Real.Gamma α * Real.Gamma (2 - α) * (2 * α * ⟪y, (u : Euc d)⟫ ^ 2)
  have hG_nn : ∀ u, 0 ≤ G u := fun u ↦ by
    have := Real.Gamma_pos_of_pos hα0; have := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - α)
    dsimp only [G]; positivity
  have hG_eq : ∫ u : Sph d, G u ∂sphMeas d =
      Real.Gamma α * Real.Gamma (2 - α) * (1 - (s / (d : ℝ)) * ‖y‖ ^ 2) *
        (sphMeas d).real univ := by
    simp_rw [G, integral_const_mul, integral_toSphere_inner_sq hd y, hy, one_pow]
    dsimp only [α]; field_simp [(by positivity : (d : ℝ) ≠ 0)]
  refine sphere_pair_potential_eq hd hs_low hs_high hs0 y G (by fun_prop) hG_nn hG_eq fun u ↦ ?_
  dsimp only
  have hray : ∀ v : Sph d,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * α - 1) *
          if ‖y + t • (v : Euc d)‖ < 1 then (1 - ‖y + t • (v : Euc d)‖ ^ 2) ^ (1 - α) else 0) =
        if ⟪y, (v : Euc d)⟫ < 0 then
          ENNReal.ofReal (Real.Gamma α * Real.Gamma (2 - α) * (2 * α * ⟪y, (v : Euc d)⟫ ^ 2))
        else 0 := fun v ↦ by
    set b := ⟪y, (v : Euc d)⟫
    have hnorm_sq : ∀ t : ℝ, ‖y + t • (v : Euc d)‖ ^ 2 = 1 + 2 * b * t + t ^ 2 := fun t ↦ by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere v, mul_one, sq_abs,
        real_inner_smul_right, hy, one_pow]; dsimp only [b]; ring
    split_ifs with hb
    · have hm2b : 0 < -2 * b := by linarith
      have hcongr : EqOn (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * α - 1) *
            if ‖y + t • (v : Euc d)‖ < 1 then (1 - ‖y + t • (v : Euc d)‖ ^ 2) ^ (1 - α) else 0))
          (fun t : ℝ ↦ (Ioo 0 (-2 * b)).indicator (fun t ↦ ENNReal.ofReal
            (t ^ (2 * α - 1) * (t * (-2 * b - t)) ^ (1 - α))) t) (Ioi 0) :=
        fun t (ht0 : 0 < t) ↦ by
          have hiff : ‖y + t • (v : Euc d)‖ < 1 ↔ t < -2 * b := by
            rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnorm_sq t]
            exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
          by_cases hlt : ‖y + t • (v : Euc d)‖ < 1
          · simp only [hlt, ↓reduceIte, indicator_of_mem (show t ∈ Ioo 0 (-2 * b) from
              ⟨ht0, hiff.mp hlt⟩), hnorm_sq t,
              show 1 - (1 + 2 * b * t + t ^ 2) = t * (-2 * b - t) by ring]
          · simp only [hlt, ↓reduceIte, mul_zero, ENNReal.ofReal_zero,
              indicator_of_notMem (fun h ↦ hlt (hiff.mpr h.2) : t ∉ Ioo 0 (-2 * b))]
      obtain ⟨hint_iff, hint_eq⟩ := integral_Ioo_mul_pos hm2b
        (fun t : ℝ ↦ t ^ (2 * α - 1) * (t * (-2 * b - t)) ^ (1 - α))
      have hscale : ∀ w ∈ Ioo (0 : ℝ) 1, (-2 * b) * ((-2 * b * w) ^ (2 * α - 1) *
            (-2 * b * w * (-2 * b - -2 * b * w)) ^ (1 - α)) =
          (4 * b ^ 2) * (w ^ α * (1 - w) ^ (1 - α)) := fun w ⟨hw0, hw1⟩ ↦ by
        have h1w : 0 < 1 - w := sub_pos.mpr hw1
        have hc : (-2 * b) * (-2 * b) ^ (2 * α - 1) * (-2 * b) ^ (2 * (1 - α)) = 4 * b ^ 2 := by
          nth_rw 1 [← Real.rpow_one (-2 * b)]
          rw [← Real.rpow_add hm2b, ← Real.rpow_add hm2b,
            show 1 + (2 * α - 1) + 2 * (1 - α) = ((2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]; ring
        have hwp : w ^ (2 * α - 1) * w ^ (1 - α) = w ^ α := by
          rw [← Real.rpow_add hw0]; congr 1; ring
        rw [Real.mul_rpow hm2b.le hw0.le,
          show -2 * b * w * (-2 * b - -2 * b * w) = (-2 * b) ^ 2 * (w * (1 - w)) by ring,
          Real.mul_rpow (sq_nonneg _) (mul_pos hw0 h1w).le, Real.mul_rpow hw0.le h1w.le,
          ← Real.rpow_natCast (-2 * b) 2, ← Real.rpow_mul hm2b.le]; push_cast
        linear_combination (w ^ α * (1 - w) ^ (1 - α)) * hc +
          ((-2 * b) * (-2 * b) ^ (2 * α - 1) * (-2 * b) ^ (2 * (1 - α))) * (1 - w) ^ (1 - α) * hwp
      have hw_fn : (fun w : ℝ ↦ w ^ α * (1 - w) ^ (1 - α)) =
          fun w ↦ w ^ ((α + 1) - 1) * (1 - w) ^ ((2 - α) - 1) :=
        funext fun w ↦ by congr 2 <;> ring
      have ht_int : IntegrableOn (fun t : ℝ ↦ t ^ (2 * α - 1) * (t * (-2 * b - t)) ^ (1 - α))
          (Ioo 0 (-2 * b)) := hint_iff.mpr (((hw_fn ▸
        (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := α + 1) (b := 2 - α)).mpr
          ⟨by linarith, by linarith⟩).const_mul (4 * b ^ 2)).congr
            ((ae_restrict_mem measurableSet_Ioo).mono fun w hw ↦ (hscale w hw).symm))
      have hval : ∫ t in Ioo 0 (-2 * b), t ^ (2 * α - 1) * (t * (-2 * b - t)) ^ (1 - α) =
          Real.Gamma α * Real.Gamma (2 - α) * (2 * α * b ^ 2) := by
        rw [hint_eq, ← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hscale,
          integral_const_mul, hw_fn, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one,
          TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith),
          ProbabilityTheory.beta, show α + 1 + (2 - α) = ((2 : ℕ) : ℝ) + 1 by push_cast; ring,
          Real.Gamma_nat_eq_factorial, Nat.factorial_two, Nat.cast_ofNat,
          Real.Gamma_add_one hα0.ne']; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self, ← hval]
      refine (ofReal_integral_eq_lintegral_ofReal ht_int ?_).symm
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) _)
    · have h0 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * α - 1) *
          if ‖y + t • (v : Euc d)‖ < 1 then (1 - ‖y + t • (v : Euc d)‖ ^ 2) ^ (1 - α) else 0) =
          0 := fun t (ht : 0 < t) ↦ by
        have hge : 1 ≤ ‖y + t • (v : Euc d)‖ ^ 2 := by rw [hnorm_sq t]; nlinarith [not_lt.mp hb, ht]
        simp [show ¬ ‖y + t • (v : Euc d)‖ < 1 from fun h ↦ by
          nlinarith [sq_lt_sq' (by linarith [norm_nonneg (y + t • (v : Euc d))]) h]]
      rw [setLIntegral_congr_fun measurableSet_Ioi h0]; simp
  have hneg_in : ⟪y, ((-u : Sph d) : Euc d)⟫ = -⟪y, (u : Euc d)⟫ := by
    change ⟪y, -(u : Euc d)⟫ = _; rw [inner_neg_right]
  change (∫⁻ t in Ioi 0, _) + (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (2 * α - 1) *
    if ‖y + t • ((-u : Sph d) : Euc d)‖ < 1 then _ else _)) = _
  rw [hray u, hray (-u), hneg_in, neg_sq]
  rcases lt_trichotomy ⟪y, (u : Euc d)⟫ 0 with hb | hb | hb
  · simp [hb, show ¬ -⟪y, (u : Euc d)⟫ < 0 by linarith, G]
  · simp [hb, G]
  · simp [show ¬ ⟪y, (u : Euc d)⟫ < 0 by linarith, show -⟪y, (u : Euc d)⟫ < 0 by linarith, G]

/-! ### Section 3: Outside Potential (`1 < ‖y‖`, `s ≠ 0`) -/

private lemma continuousOn_norm_smul_sub_rpow {d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    {y : Euc d} (hy : ρ < ‖y‖) :
    ContinuousOn (fun x : Euc d ↦ ‖ρ • x - y‖ ^ (-s)) (Sph d) := fun x hx ↦ by
  have hne : ‖ρ • x - y‖ ≠ 0 := fun h0 ↦ by
    have hn : ‖ρ • x‖ = ‖y‖ := by rw [sub_eq_zero.mp (norm_eq_zero.mp h0)]
    rw [norm_smul, Real.norm_of_nonneg hρ, mem_sphere_zero_iff_norm.mp hx, mul_one] at hn
    linarith
  exact ((((continuous_id.const_smul ρ).sub continuous_const).norm).continuousAt.rpow_const
    (Or.inl hne)).continuousWithinAt

private lemma integral_toSphere_lie_on {d : ℕ} (T : Euc d ≃ₗᵢ[ℝ] Euc d) {g : Euc d → ℝ}
    (hg : ContinuousOn g (Sph d)) :
    ∫ u : Sph d, g (T (u : Euc d)) ∂sphMeas d = ∫ u : Sph d, g (u : Euc d) ∂sphMeas d := by
  have hp : ∀ x ∈ Sph d, T x ∈ Sph d := fun x hx ↦ by simpa using hx
  have h := integral_map (T.continuous.measurable.subtype_map hp).aemeasurable
    (continuousOn_iff_continuous_domRestrict.mp hg).aestronglyMeasurable (μ := sphMeas d)
  rw [LinearIsometryEquiv.map_toSphere, T.measurePreserving.map_eq] at h; exact h.symm

private lemma integral_cos_pow_mul_one_sub_sin (n : ℕ) (s w : ℝ) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.cos θ ^ n * (1 - w * ((1 + Real.sin θ) / 2)) ^ (-s / 2) =
      (2 : ℝ) ^ n * ∫ v in (0 : ℝ)..1, v ^ (((n : ℝ) + 1) / 2 - 1) *
        (1 - v) ^ (((n : ℝ) + 1) / 2 - 1) * (1 - w * v) ^ (-s / 2) := by
  let φ : ℝ → ℝ := fun θ ↦ (1 + Real.sin θ) / 2
  have hφ_deriv : ∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      HasDerivWithinAt φ (Real.cos θ / 2) (Ioo (-Real.pi / 2) (Real.pi / 2)) θ := fun θ _ ↦
    ((((Real.hasDerivAt_sin θ).const_add 1).div_const 2).congr_deriv (by ring)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo (-Real.pi / 2) (Real.pi / 2)) := fun θ₁ h₁ θ₂ h₂ h ↦
    Real.strictMonoOn_sin.injOn ⟨by linarith [h₁.1], h₁.2.le⟩ ⟨by linarith [h₂.1], h₂.2.le⟩
      (by dsimp only [φ] at h; linarith)
  have hφ_img : φ '' Ioo (-Real.pi / 2) (Real.pi / 2) = Ioo 0 1 := by
    ext v; simp only [mem_image, mem_Ioo, φ]; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 := Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.1], hθ.2.le⟩ (by linarith [hθ.1])
      have h2 := Real.strictMonoOn_sin ⟨by linarith [hθ.1], hθ.2.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
      rw [Real.sin_neg, Real.sin_pi_div_two] at h1; rw [Real.sin_pi_div_two] at h2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hv0, hv1⟩
      refine ⟨Real.arcsin (2 * v - 1),
        ⟨by linarith [Real.neg_pi_div_two_lt_arcsin.mpr (by linarith : -1 < 2 * v - 1)],
          Real.arcsin_lt_pi_div_two.mpr (by linarith)⟩,
        by rw [Real.sin_arcsin (by linarith) (by linarith)]; ring⟩
  let a : ℝ := ((n : ℝ) + 1) / 2 - 1
  let f : ℝ → ℝ := fun v ↦ (2 : ℝ) ^ n * (v ^ a * (1 - v) ^ a * (1 - w * v) ^ (-s / 2))
  have hjac : ∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      |Real.cos θ / 2| * f (φ θ) = Real.cos θ ^ n * (1 - w * φ θ) ^ (-s / 2) := fun θ hθ ↦ by
    have hcos2 : 0 < Real.cos θ / 2 :=
      half_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩)
    have hφ_mem : φ θ ∈ Ioo (0 : ℝ) 1 := hφ_img ▸ mem_image_of_mem φ hθ
    have hsq : φ θ * (1 - φ θ) = (Real.cos θ / 2) ^ 2 := by
      have := Real.cos_sq' θ; dsimp only [φ]; linarith
    have hp : (φ θ) ^ a * (1 - φ θ) ^ a = (Real.cos θ / 2) ^ ((n : ℝ) - 1) := by
      rw [← Real.mul_rpow hφ_mem.1.le (sub_pos.mpr hφ_mem.2).le, hsq,
        ← Real.rpow_natCast (Real.cos θ / 2) 2, ← Real.rpow_mul hcos2.le]
      congr 1; dsimp only [a]; push_cast; ring
    have hpow : (Real.cos θ / 2) * (Real.cos θ / 2) ^ ((n : ℝ) - 1) =
        Real.cos θ ^ n / (2 : ℝ) ^ n := by
      nth_rw 1 [← Real.rpow_one (Real.cos θ / 2)]
      rw [← Real.rpow_add hcos2, show 1 + ((n : ℝ) - 1) = (n : ℝ) by ring,
        Real.rpow_natCast, div_pow]
    rw [abs_of_pos hcos2]; dsimp only [f]
    rw [show (Real.cos θ / 2) * ((2 : ℝ) ^ n * (φ θ ^ a * (1 - φ θ) ^ a *
        (1 - w * φ θ) ^ (-s / 2))) = (2 : ℝ) ^ n * ((Real.cos θ / 2) *
        (φ θ ^ a * (1 - φ θ) ^ a)) * (1 - w * φ θ) ^ (-s / 2) by ring, hp, hpow]
    field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
  have himg := (integral_Ioo_bij measurableSet_Ioo hφ_deriv hφ_inj hφ_img f).2
  rw [setIntegral_congr_fun measurableSet_Ioo hjac] at himg
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← himg]
  dsimp only [f]; rw [integral_const_mul]

private lemma integral_toSphere_norm_smul_sub_rpow {d : ℕ} (hd : 1 ≤ d) {s ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {y : Euc d} (hy : 1 < ‖y‖) :
    ∫ u : Sph d, ‖ρ • (u : Euc d) - y‖ ^ (-s) ∂sphMeas d =
      (sphMeas d).real univ * ‖y‖ ^ (-s) *
        ordinaryHypergeometric (s / 2) (1 - ((d : ℝ) - s) / 2) ((d : ℝ) / 2) ((ρ / ‖y‖) ^ 2) := by
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy
  set z : ℝ := ρ / ‖y‖; have hz0 : 0 < z := div_pos hρ0 hy_pos
  have hz1 : z < 1 := (div_lt_one hy_pos).mpr (hρ1.trans hy)
  have hg_cont : ContinuousOn (fun x : Euc d ↦ ‖ρ • x - y‖ ^ (-s)) (Sph d) :=
    continuousOn_norm_smul_sub_rpow hρ0.le (hρ1.trans hy)
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · have hneg := (integral_toSphere_lie_on (LinearIsometryEquiv.neg ℝ) hg_cont).symm
    have hna : ∀ x : Euc 1, (LinearIsometryEquiv.neg ℝ) x = -x := fun _ ↦ rfl
    simp_rw [hna] at hneg
    have hna1 : ∀ x : Euc 1, ‖x‖ = |x 0| := fun x ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
    have hpair : ∀ u : Sph 1, ‖ρ • (u : Euc 1) - y‖ ^ (-s) + ‖ρ • (-(u : Euc 1)) - y‖ ^ (-s) =
        2 * ‖y‖ ^ (-s) * ordinaryHypergeometric (s / 2) ((s + 1) / 2) (1 / 2) (z ^ 2) := by
      intro u
      have hu_pm : (u : Euc 1) 0 = 1 ∨ (u : Euc 1) 0 = -1 :=
        (abs_eq zero_le_one).mp ((hna1 (u : Euc 1)).symm.trans (norm_eq_of_mem_sphere u))
      have hy_pm : y 0 = ‖y‖ ∨ y 0 = -‖y‖ := (abs_eq (norm_nonneg y)).mp (hna1 y).symm
      have h1z : ‖y‖ * (1 - z) = ‖y‖ - ρ := by dsimp only [z]; field_simp [hy_pos.ne']
      have h2z : ‖y‖ * (1 + z) = ‖y‖ + ρ := by dsimp only [z]; field_simp [hy_pos.ne']
      have hsum : ‖ρ • (u : Euc 1) - y‖ ^ (-s) + ‖ρ • (-(u : Euc 1)) - y‖ ^ (-s) =
          ‖y‖ ^ (-s) * ((1 - z) ^ (-s) + (1 + z) ^ (-s)) := by
        rw [hna1, hna1]; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul, mul_add, ← Real.mul_rpow hy_pos.le (by linarith : 0 ≤ 1 - z),
          ← Real.mul_rpow hy_pos.le (by linarith : 0 ≤ 1 + z), h1z, h2z]
        rcases hu_pm with hu | hu <;> rcases hy_pm with hy0 | hy0 <;> rw [hu, hy0]
        · rw [show |ρ * 1 - ‖y‖| = ‖y‖ - ρ by rw [abs_of_neg (by linarith)]; ring,
            show |ρ * -1 - ‖y‖| = ‖y‖ + ρ by rw [abs_of_neg (by linarith)]; ring]
        · rw [show |ρ * 1 - -‖y‖| = ‖y‖ + ρ by rw [abs_of_pos (by linarith)]; ring,
            show |ρ * -1 - -‖y‖| = ‖y‖ - ρ by rw [abs_of_pos (by linarith)]; ring, add_comm]
        · rw [show |ρ * -1 - ‖y‖| = ‖y‖ + ρ by rw [abs_of_neg (by linarith)]; ring,
            show |ρ * - -1 - ‖y‖| = ‖y‖ - ρ by rw [abs_of_neg (by linarith)]; ring, add_comm]
        · rw [show |ρ * -1 - -‖y‖| = ‖y‖ - ρ by rw [abs_of_pos (by linarith)]; ring,
            show |ρ * - -1 - -‖y‖| = ‖y‖ + ρ by rw [abs_of_pos (by linarith)]; ring]
      rw [hsum, show (1 - z) ^ (-s) + (1 + z) ^ (-s) =
          2 * (((1 - z) ^ (-s) + (1 + z) ^ (-s)) / 2) by ring,
        even_one_sub_rpow_add_one_add_rpow s (by rw [abs_of_pos hz0]; exact hz1)]; ring
    have hint_ng : Integrable (fun u : Sph 1 ↦ ‖ρ • (-(u : Euc 1)) - y‖ ^ (-s)) (sphMeas 1) :=
      ((continuousOn_iff_continuous_domRestrict.mp hg_cont).comp
        (continuous_subtype_val.neg.subtype_mk fun u ↦ by simp)).integrable_toSphere
    have h2int : 2 * ∫ u : Sph 1, ‖ρ • (u : Euc 1) - y‖ ^ (-s) ∂sphMeas 1 =
        (2 * ‖y‖ ^ (-s) * ordinaryHypergeometric (s / 2) ((s + 1) / 2) (1 / 2) (z ^ 2)) *
          (sphMeas 1).real univ := by
      rw [two_mul]; conv_lhs => rhs; rw [hneg]
      rw [← integral_add hg_cont.integrable_toSphere hint_ng,
        integral_congr_ae (ae_of_all _ hpair), integral_const, smul_eq_mul, mul_comm]
    rw [show (1 : ℝ) - ((1 : ℕ) - s) / 2 = (s + 1) / 2 by push_cast; ring,
      show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num]; linarith
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    let eL : Euc (n + 2) := EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)
    have heL : ‖eL‖ = 1 := by simp [eL]
    let T := Submodule.reflection (ℝ ∙ (‖y‖ • eL - y))ᗮ
    have hTy : T (‖y‖ • eL) = y := Submodule.reflection_sub (by
      rw [norm_smul, Real.norm_of_nonneg hy_pos.le, heL, mul_one])
    have hsym : ∫ u : Sph (n + 2), ‖ρ • (u : Euc (n + 2)) - y‖ ^ (-s) ∂sphMeas (n + 2) =
        ∫ u : Sph (n + 2), ‖ρ • (u : Euc (n + 2)) - ‖y‖ • eL‖ ^ (-s) ∂sphMeas (n + 2) := by
      rw [← integral_toSphere_lie_on T hg_cont]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only; rw [show ρ • T (u : Euc (n + 2)) - y = T (ρ • (u : Euc (n + 2)) - ‖y‖ • eL)
          by rw [map_sub, map_smul, hTy], T.norm_map])
    let w : ℝ := 4 * z / (1 + z) ^ 2; have hw0 : 0 ≤ w := by positivity
    have hw1 : w < 1 := by
      rw [div_lt_one (sq_pos_of_pos (by linarith))]; nlinarith [sq_pos_of_pos (sub_pos.mpr hz1)]
    let φ : ℝ → ℝ := fun θ ↦
      ‖y‖ ^ (-s) * (1 + z) ^ (-s) * (1 - w * ((1 + Real.sin θ) / 2)) ^ (-s / 2)
    have hφ_eq : ∀ (η : Sph (n + 1)) (θ : ℝ),
        ‖ρ • (MeasureTheory.sphereSlice η θ : Euc (n + 2)) - ‖y‖ • eL‖ ^ (-s) = φ θ :=
      fun η θ ↦ by
        set u := (MeasureTheory.sphereSlice η θ : Euc (n + 2))
        have hin : ⟪u, eL⟫ = Real.sin θ := by
          dsimp only [eL]; rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
            star_trivial]; exact MeasureTheory.sphereSlice_last η θ
        have husq : ‖ρ • u - ‖y‖ • eL‖ ^ 2 =
            ‖y‖ ^ 2 * (1 + z) ^ 2 * (1 - w * ((1 + Real.sin θ) / 2)) := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hρ0.le, norm_smul,
            Real.norm_of_nonneg hy_pos.le, norm_eq_of_mem_sphere _, heL, mul_one, mul_one,
            real_inner_smul_left, real_inner_smul_right, hin]
          dsimp only [z, w]; field_simp [hy_pos.ne', (by linarith : 1 + z ≠ 0)]; ring
        have hpos2 : 0 < 1 - w * ((1 + Real.sin θ) / 2) := by
          have := Real.sin_le_one θ; have := Real.neg_one_le_sin θ; nlinarith
        have hnr : ‖ρ • u - ‖y‖ • eL‖ =
            (‖y‖ ^ 2 * (1 + z) ^ 2 * (1 - w * ((1 + Real.sin θ) / 2))) ^ (1 / 2 : ℝ) := by
          rw [← husq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
          push_cast; norm_num
        rw [hnr, ← Real.rpow_mul (mul_pos (by positivity) hpos2).le,
          Real.mul_rpow (by positivity) hpos2.le, Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
          ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_natCast (1 + z) 2, ← Real.rpow_mul hy_pos.le,
          ← Real.rpow_mul (by linarith : 0 ≤ 1 + z),
          show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * -s) = -s by push_cast; ring,
          show (1 / 2 : ℝ) * -s = -s / 2 by ring]
    have hg_cont' := continuousOn_norm_smul_sub_rpow (s := s) (y := ‖y‖ • eL) hρ0.le (by
      rw [norm_smul, Real.norm_of_nonneg hy_pos.le, heL, mul_one]; exact hρ1.trans hy)
    have hφ_int : IntervalIntegrable (fun θ ↦ Real.cos θ ^ n * φ θ)
        volume (-Real.pi / 2) (Real.pi / 2) :=
      Continuous.intervalIntegrable ((Real.continuous_cos.pow n).mul (continuous_const.mul
        (Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl (by
          have := Real.sin_le_one θ; have := Real.neg_one_le_sin θ; nlinarith)))) _ _
    have hred := MeasureTheory.integral_toSphere_fin_succ_comp n (f := fun _ ↦ (1 : ℝ)) (φ := φ)
      (continuousOn_iff_continuous_domRestrict.mp hg_cont').aestronglyMeasurable
      (integrable_const 1) hφ_int fun η θ _ ↦ by simpa using hφ_eq η θ
    simp only [integral_const, smul_eq_mul, mul_one, φ] at hred
    have h_pull : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ n *
        (‖y‖ ^ (-s) * (1 + z) ^ (-s) * (1 - w * ((1 + Real.sin θ) / 2)) ^ (-s / 2)) =
      (‖y‖ ^ (-s) * (1 + z) ^ (-s)) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.cos θ ^ n * (1 - w * ((1 + Real.sin θ) / 2)) ^ (-s / 2) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
    rw [h_pull] at hred
    change ∫ u : Sph (n + 2), ‖ρ • (u : Euc (n + 2)) - ‖y‖ • eL‖ ^ (-s) ∂sphMeas (n + 2) =
      _ at hred
    rw [hsym, hred, integral_cos_pow_mul_one_sub_sin n s w]
    set m : ℝ := ((n : ℝ) + 1) / 2; have hm : 0 < m := by dsimp only [m]; positivity
    have heul := Real.ordinaryHypergeometric_eq_euler_integral (s / 2) hm
      (by linarith : m < 2 * m) (by rwa [abs_of_nonneg hw0])
    rw [show 2 * m - m = m by ring] at heul
    have hGm_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
    have hGm12_ne : Real.Gamma (m + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2m_ne : Real.Gamma (2 * m) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hquad := ordinaryHypergeometric_quad_transform (s / 2) hm hz0.le hz1
    rw [show -(2 * (s / 2)) = -s by ring] at hquad
    have hm12 : ((n + 2 : ℕ) : ℝ) / 2 = m + 1 / 2 := by dsimp only [m]; push_cast; ring
    have hF_eq : (1 + z) ^ (-s) * ordinaryHypergeometric m (s / 2) (2 * m) w =
        ordinaryHypergeometric (s / 2) (1 - (((n + 2 : ℕ) : ℝ) - s) / 2) (m + 1 / 2) (z ^ 2) := by
      rw [ordinaryHypergeometric_symm m (s / 2) (2 * m) w]; dsimp only [w] at hquad ⊢
      rw [hquad, show s / 2 - m + 1 / 2 = 1 - (((n + 2 : ℕ) : ℝ) - s) / 2 by
          dsimp only [m]; push_cast; ring]
    have hc_eul : Real.Gamma m * Real.Gamma m / Real.Gamma (2 * m) *
        (Real.Gamma (2 * m) / (Real.Gamma m * Real.Gamma m)) = 1 := by
      field_simp [hG2m_ne, hGm_ne]
    rw [show ∫ v in (0 : ℝ)..1, v ^ (m - 1) * (1 - v) ^ (m - 1) * (1 - w * v) ^ (-s / 2) =
        Real.Gamma m * Real.Gamma m / Real.Gamma (2 * m) *
          ordinaryHypergeometric m (s / 2) (2 * m) w by
        rw [show (-s / 2 : ℝ) = -(s / 2) by ring, heul, ← mul_assoc, hc_eul, one_mul],
      toSphere_real_univ (n + 1), toSphere_real_univ (n + 2),
      show ((n + 1 : ℕ) : ℝ) / 2 = m by push_cast; rfl, hm12,
      Real.rpow_add Real.pi_pos, ← Real.sqrt_eq_rpow]
    calc _ = ‖y‖ ^ (-s) * ((1 + z) ^ (-s) * ordinaryHypergeometric m (s / 2) (2 * m) w) *
            ((2 : ℝ) ^ n * (Real.Gamma m * Real.Gamma m / Real.Gamma (2 * m)) *
              (2 * Real.pi ^ m / Real.Gamma m)) := by ring
      _ = _ := by
        rw [hF_eq, Real.Gamma_two_mul_eq m, show (2 : ℝ) ^ (2 * m - 1) = (2 : ℝ) ^ n by
          rw [show 2 * m - 1 = (n : ℝ) by dsimp only [m]; ring, Real.rpow_natCast],
          Real.Gamma_one_half_eq]
        field_simp [hGm_ne, hGm12_ne, hsqrt_ne]

private lemma norm_sub_rpow_le_closedBall {d : ℕ} {s : ℝ} {x y : Euc d}
    (hx : x ∈ Metric.closedBall (0 : Euc d) 1) (hy : 1 < ‖y‖) :
    ‖x - y‖ ^ (-s) ≤ max ((‖y‖ - 1) ^ (-s)) ((‖y‖ + 1) ^ (-s)) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hlo : 0 < ‖y‖ - 1 := sub_pos.mpr hy
  have hlo' : ‖y‖ - 1 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le y x, norm_sub_rev y x]
  have hhi : ‖x - y‖ ≤ ‖y‖ + 1 := (norm_sub_le x y).trans (by linarith)
  rcases le_total (-s) 0 with hsp | hsp
  · exact (Real.rpow_le_rpow_of_nonpos hlo hlo' hsp).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow (hlo.trans_le hlo').le hhi hsp).trans (le_max_right _ _)

/-- Finiteness and Bochner-integral representation of `rieszPotential` for `1 < ‖y‖`. -/
theorem rieszPotential_unconstrained_ne_top_of_norm_gt_one {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d)
    {y : EuclideanSpace ℝ (Fin d)} (hy : 1 < ‖y‖) :
    let μ := unconstrainedMeasure d s (quadConst d s)
    rieszPotential s μ y ≠ ⊤ ∧ Integrable (fun x ↦ rieszKernelReal s (x - y)) μ ∧
      (rieszPotential s μ y).toReal = ∫ x, rieszKernelReal s (x - y) ∂μ := by
  intro μ; have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hC₀ : 0 < quadConst d s := quadConst_pos (by linarith) hs_high
  have hR1 : unconstrainedRadius d s (quadConst d s) = 1 := unconstrainedRadius_quadConst hC₀
  have := isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high hC₀
  have hae : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : Euc d) 1 := by
    rw [ae_iff]; convert unconstrainedMeasure_support_subset d s (quadConst d s) using 2
    ext x; simp [hR1]
  have hy1 : 0 < ‖y‖ - 1 := sub_pos.mpr hy
  have hbd_ae : ∀ᵐ x ∂μ, ‖rieszKernelReal s (x - y)‖ ≤
      max (|Real.log (‖y‖ - 1)|) (|Real.log (‖y‖ + 1)|) +
        |s|⁻¹ * max ((‖y‖ - 1) ^ (-s)) ((‖y‖ + 1) ^ (-s)) := hae.mono fun x hx ↦ by
    have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hlo : ‖y‖ - 1 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le y x, norm_sub_rev y x]
    have hhi : ‖x - y‖ ≤ ‖y‖ + 1 := (norm_sub_le x y).trans (by linarith)
    rw [rieszKernelReal_def]; split_ifs with hs0
    · rw [Real.norm_eq_abs, abs_neg]
      have h1 := Real.log_le_log hy1 hlo; have h2 := Real.log_le_log (hy1.trans_le hlo) hhi
      have h3 : |Real.log ‖x - y‖| ≤ max (|Real.log (‖y‖ - 1)|) (|Real.log (‖y‖ + 1)|) :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (‖y‖ - 1)),
            le_max_left (|Real.log (‖y‖ - 1)|) (|Real.log (‖y‖ + 1)|)],
          by linarith [le_abs_self (Real.log (‖y‖ + 1)),
            le_max_right (|Real.log (‖y‖ - 1)|) (|Real.log (‖y‖ + 1)|)]⟩
      have : 0 ≤ |s|⁻¹ * max ((‖y‖ - 1) ^ (-s)) ((‖y‖ + 1) ^ (-s)) := mul_nonneg
        (inv_nonneg.mpr (abs_nonneg _)) (le_max_of_le_left (Real.rpow_nonneg hy1.le _))
      linarith
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_one,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_div]
      have h5 := mul_le_mul_of_nonneg_left (norm_sub_rpow_le_closedBall (s := s) hx hy)
        (inv_nonneg.mpr (abs_nonneg s))
      linarith [le_max_left (|Real.log (‖y‖ - 1)|) (|Real.log (‖y‖ + 1)|),
        abs_nonneg (Real.log (‖y‖ - 1))]
  have hint : Integrable (fun x ↦ rieszKernelReal s (x - y)) μ :=
    (integrable_const _).mono' ((measurable_rieszKernelReal s).comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable hbd_ae
  obtain ⟨hnt, hcoe⟩ := rieszPotential_unconstrained_eq_coe_of_integrable hd hint
  exact ⟨hnt, hint, hcoe⟩

private lemma rieszPotential_unconstrained_outside_eq {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hs0 : s ≠ 0) {y : Euc d} (hy : 1 < ‖y‖) :
    rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y ≠ ⊤ ∧
      2 * (rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y).toReal =
        (2 / s) * (‖y‖ ^ (-2 : ℝ)) ^ (s / 2) *
          ordinaryHypergeometric (s / 2) (1 - ((d : ℝ) - s) / 2) (s / 2 + 2)
            (‖y‖ ^ (-2 : ℝ)) := by
  have := euc_nontrivial hd; have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set C₀ := quadConst d s; have hC₀ : 0 < C₀ := quadConst_pos (by linarith) hs_high
  have hR1 : unconstrainedRadius d s C₀ = 1 := unconstrainedRadius_quadConst hC₀
  set μ := unconstrainedMeasure d s C₀
  have := isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high hC₀
  obtain ⟨hpot_nt, _, hpot_eq⟩ :=
    rieszPotential_unconstrained_ne_top_of_norm_gt_one hd hs_low hs_high hy
  refine ⟨hpot_nt, ?_⟩
  have hcball_int : IntegrableOn (fun x : Euc d ↦
      unconstrainedDensity d s C₀ x * ‖x - y‖ ^ (-s)) (Metric.closedBall 0 1) :=
    ((integrable_unconstrainedDensity hd hs_low hs_high hC₀).integrableOn.const_mul _).mono'
      (((measurable_unconstrainedDensity d s C₀).mul (by fun_prop)).aestronglyMeasurable.restrict)
      ((ae_restrict_mem measurableSet_closedBall).mono fun x hx ↦ by
        have hdn := unconstrainedDensity_nonneg hd hs_low hs_high hC₀ x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          mul_comm, abs_of_nonneg hdn]
        exact mul_le_mul_of_nonneg_right (norm_sub_rpow_le_closedBall hx hy) hdn)
  have hcompl : ∀ x ∉ Metric.closedBall (0 : Euc d) 1,
      unconstrainedDensity d s C₀ x * ‖x - y‖ ^ (-s) = 0 := fun x hx ↦ by
    have hnot : ¬ ‖x‖ ≤ unconstrainedRadius d s C₀ := by
      rw [hR1]; simpa [Metric.mem_closedBall, dist_zero_right] using hx
    simp [unconstrainedDensity_def, hnot]
  have hae_ball : (Metric.closedBall (0 : Euc d) 1 : Set (Euc d)) =ᵐ[volume] Metric.ball 0 1 := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_)
      (Measure.addHaar_sphere (volume : Measure (Euc d)) 0 1),
      measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ absurd (Metric.ball_subset_closedBall hx1) hx2)
        measure_empty⟩
    rw [Metric.mem_closedBall] at hx1; rw [Metric.mem_ball] at hx2; rw [Metric.mem_sphere]
    linarith
  have hwd : ∫ x, ‖x - y‖ ^ (-s) ∂μ =
      ∫ x in Metric.ball (0 : Euc d) 1, unconstrainedDensity d s C₀ x * ‖x - y‖ ^ (-s) := by
    rw [show μ = unconstrainedMeasure d s C₀ from rfl, unconstrainedMeasure_def,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_unconstrainedDensity d s C₀).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    calc _ = ∫ x, unconstrainedDensity d s C₀ x * ‖x - y‖ ^ (-s) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only; rw [ENNReal.toReal_ofReal (unconstrainedDensity_nonneg hd hs_low hs_high
              hC₀ x), smul_eq_mul])
      _ = ∫ x in Metric.closedBall (0 : Euc d) 1,
            unconstrainedDensity d s C₀ x * ‖x - y‖ ^ (-s) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
      _ = _ := setIntegral_congr_set hae_ball
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo
    (hcball_int.mono_set Metric.ball_subset_closedBall), finrank_euclideanSpace_fin] at hwd
  set α : ℝ := ((d : ℝ) - s) / 2
  set c₀ : ℝ := Real.Gamma (s / 2 + 2) / (Real.Gamma (2 - α) * (Real.sqrt Real.pi) ^ d)
  have hcongr_ρ : EqOn (fun ρ : ℝ ↦ ρ ^ (d - 1) • ∫ u : Sph d,
        unconstrainedDensity d s C₀ (ρ • (u : Euc d)) * ‖ρ • (u : Euc d) - y‖ ^ (-s) ∂sphMeas d)
      (fun ρ : ℝ ↦ (c₀ * (sphMeas d).real univ * ‖y‖ ^ (-s)) *
        (ρ ^ (d - 1) * (1 - ρ ^ 2) ^ (1 - α) * ordinaryHypergeometric (s / 2) (1 - α)
          ((d : ℝ) / 2) (‖y‖ ^ (-2 : ℝ) * ρ ^ 2))) (Ioo 0 1) := fun ρ ⟨hρ0, hρ1⟩ ↦ by
    have hdens_eq : ∀ u : Sph d,
        unconstrainedDensity d s C₀ (ρ • (u : Euc d)) = c₀ * (1 - ρ ^ 2) ^ (1 - α) := fun u ↦ by
      have hn : ‖ρ • (u : Euc d)‖ = ρ := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere u, mul_one]
      rw [unconstrainedDensity_def, hR1, hn]
      simp only [hρ1.le, ↓reduceIte, one_pow, div_one, mul_one]; dsimp only [c₀, α]
    simp_rw [hdens_eq, integral_const_mul, integral_toSphere_norm_smul_sub_rpow hd hρ0 hρ1 hy,
      smul_eq_mul]
    rw [show (ρ / ‖y‖) ^ 2 = ‖y‖ ^ (-2 : ℝ) * ρ ^ 2 by
      rw [div_pow, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]; ring]
    dsimp only [α]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr_ρ, integral_const_mul] at hwd
  let g : ℝ → ℝ := fun v ↦ v ^ ((d : ℝ) / 2 - 1) * (1 - v) ^ ((2 - α) - 1) *
    ordinaryHypergeometric (s / 2) (1 - α) ((d : ℝ) / 2) (‖y‖ ^ (-2 : ℝ) * v)
  have hjac : ∀ ρ ∈ Ioo (0 : ℝ) 1, (2 * ρ) * g (ρ ^ 2) =
      2 * (ρ ^ (d - 1) * (1 - ρ ^ 2) ^ (1 - α) * ordinaryHypergeometric (s / 2) (1 - α)
        ((d : ℝ) / 2) (‖y‖ ^ (-2 : ℝ) * ρ ^ 2)) := fun ρ ⟨hρ0, _⟩ ↦ by
    have hpow : (ρ ^ 2) ^ ((d : ℝ) / 2 - 1) = ρ ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ0.le]; congr 1; push_cast; ring
    have hrp : ρ * ρ ^ ((d : ℝ) - 2) = ρ ^ (d - 1) := by
      rw [← Real.rpow_natCast ρ (d - 1), Nat.cast_sub hd, Nat.cast_one]
      nth_rw 1 [← Real.rpow_one ρ]; rw [← Real.rpow_add hρ0]; congr 1; ring
    dsimp only [g]; rw [hpow, show (2 - α) - 1 = 1 - α by ring]
    linear_combination 2 * (1 - ρ ^ 2) ^ (1 - α) *
      ordinaryHypergeometric (s / 2) (1 - α) ((d : ℝ) / 2) (‖y‖ ^ (-2 : ℝ) * ρ ^ 2) * hrp
  have himg := (integral_Ioo_sq g).2
  rw [setIntegral_congr_fun measurableSet_Ioo hjac, integral_const_mul] at himg
  have ht_pos : 0 < ‖y‖ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hbeta := integral_beta_ordinaryHypergeometric_mul_unit (s / 2) (1 - α)
    (p := (d : ℝ) / 2) (q := 2 - α) (by positivity) (by dsimp only [α]; linarith)
    (by rw [abs_of_pos ht_pos]; exact Real.rpow_lt_one_of_one_lt_of_neg hy (by norm_num))
  have hGd_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2a_ne : Real.Gamma (2 - α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by dsimp only [α]; linarith)).ne'
  have hGs_ne : Real.Gamma (s / 2 + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hg_val : ∫ v in Ioo (0 : ℝ) 1, g v = ProbabilityTheory.beta ((d : ℝ) / 2) (2 - α) *
      ordinaryHypergeometric (s / 2) (1 - α) (s / 2 + 2) (‖y‖ ^ (-2 : ℝ)) := by
    have h2 : (d : ℝ) / 2 + (2 - α) = s / 2 + 2 := by dsimp only [α]; ring
    have hbp_ne : ProbabilityTheory.beta ((d : ℝ) / 2) (2 - α) ≠ 0 := by
      rw [ProbabilityTheory.beta, h2]; exact div_ne_zero (mul_ne_zero hGd_ne hG2a_ne) hGs_ne
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [g] at hbeta ⊢; rw [h2] at hbeta
    rw [← hbeta, ← mul_assoc, mul_inv_cancel₀ hbp_ne, one_mul]
  have hker_eq : ∫ x, rieszKernelReal s (x - y) ∂μ = (1 / s) * ∫ x, ‖x - y‖ ^ (-s) ∂μ := by
    rw [show (fun x ↦ rieszKernelReal s (x - y)) = fun x ↦ (1 / s) * ‖x - y‖ ^ (-s) from
      funext fun x ↦ rieszKernelReal_of_ne_zero hs0 _, integral_const_mul]
  rw [hpot_eq, hker_eq, hwd, show ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ (d - 1) * (1 - ρ ^ 2) ^ (1 - α) *
      ordinaryHypergeometric (s / 2) (1 - α) ((d : ℝ) / 2) (‖y‖ ^ (-2 : ℝ) * ρ ^ 2) =
    (1 / 2) * ∫ v in Ioo (0 : ℝ) 1, g v by linarith, hg_val, toSphere_real_univ,
    ProbabilityTheory.beta, show (d : ℝ) / 2 + (2 - α) = s / 2 + 2 by dsimp only [α]; ring,
    show (‖y‖ ^ (-2 : ℝ)) ^ (s / 2) = ‖y‖ ^ (-s) by
      rw [← Real.rpow_mul (by linarith)]; congr 1; ring]
  dsimp only [c₀]; rw [sqrt_pi_pow]
  set g1 := Real.Gamma (s / 2 + 2); set g2 := Real.Gamma (2 - α)
  set g3 := Real.Gamma ((d : ℝ) / 2)
  have hg1 : g1 ≠ 0 := hGs_ne; have hg2 : g2 ≠ 0 := hG2a_ne; have hg3 : g3 ≠ 0 := hGd_ne
  field_simp [hs0, hg1, hg2, hg3, hpi_ne]

/-- Normalized outside potential inequality (`1 < ‖y‖`, `s ≠ 0`, `C = quadConst d s`):
`rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y ≠ ⊤` and
`robinConst d s < 2 * U_s(y) + C_{d,s} ‖y‖^2`. -/
theorem rieszPotential_unconstrained_gt_of_norm_gt_one {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hs0 : s ≠ 0) {y : EuclideanSpace ℝ (Fin d)}
    (hy : 1 < ‖y‖) :
    rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y ≠ ⊤ ∧
      2 * Real.Gamma (s / 2 + 2) * Real.Gamma (((d : ℝ) - s) / 2) /
          (s * Real.Gamma ((d : ℝ) / 2)) <
        2 * (rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y).toReal +
          quadConst d s * ‖y‖ ^ 2 := by
  obtain ⟨hpot_nt, hpot_eq⟩ := rieszPotential_unconstrained_outside_eq hd hs_low hs_high hs0 hy
  refine ⟨hpot_nt, ?_⟩; change robinConst d s < _; rw [hpot_eq]
  set t : ℝ := ‖y‖ ^ (-2 : ℝ); have ht0 : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg hy (by norm_num)
  have ht_inv : t⁻¹ = ‖y‖ ^ 2 := by
    rw [show t = ‖y‖ ^ (-((2 : ℕ) : ℝ)) from rfl, Real.rpow_neg (by linarith),
      Real.rpow_natCast, inv_inv]
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  by_cases hsd2 : s = (d : ℝ) - 2
  · subst hsd2
    have hF_one : ordinaryHypergeometric (((d : ℝ) - 2) / 2)
        (1 - ((d : ℝ) - ((d : ℝ) - 2)) / 2) (((d : ℝ) - 2) / 2 + 2) t = 1 := by
      rw [show 1 - ((d : ℝ) - ((d : ℝ) - 2)) / 2 = -((0 : ℕ) : ℝ) by ring,
        ordinaryHypergeometric_symm, Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum]
      simp [ordinaryHypergeometricCoefficient]
    have hrob : robinConst d ((d : ℝ) - 2) = (d : ℝ) / ((d : ℝ) - 2) := by
      dsimp only [robinConst]
      rw [show ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 by ring, Real.Gamma_one, mul_one,
        show ((d : ℝ) - 2) / 2 + 2 = (d : ℝ) / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
      field_simp [hs0, (Real.Gamma_pos_of_pos (by positivity)).ne']
    rw [quadConst_coulomb, hF_one, hrob, ← ht_inv, one_mul, mul_one]
    rcases Nat.lt_trichotomy d 2 with hd2 | rfl | hd2
    · obtain rfl : d = 1 := by omega
      have hsq : t⁻¹ = (t ^ (-1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le,
          show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one]
      have hgt : 1 < t ^ (-1 / 2 : ℝ) :=
        Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht0 ht1 (by norm_num)
      rw [show (((1 : ℕ) : ℝ) - 2) / 2 = -1 / 2 by norm_num]; norm_num
      rw [hsq]; nlinarith [sq_pos_of_pos (sub_pos.mpr hgt)]
    · exact absurd (by norm_num) hs0
    · have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd2
      let φ : ℝ → ℝ := fun x ↦ (2 / ((d : ℝ) - 2)) * x ^ (((d : ℝ) - 2) / 2) + x⁻¹
      let φ' : ℝ → ℝ := fun x ↦ x ^ (((d : ℝ) - 4) / 2) - x ^ (-2 : ℝ)
      have hφ1 : φ 1 = (d : ℝ) / ((d : ℝ) - 2) := by
        dsimp only [φ]; rw [Real.one_rpow, inv_one]; field_simp [hs0]; ring
      have hφ_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt φ (φ' x) x := fun x hx ↦ by
        refine (((Real.hasDerivAt_rpow_const (p := ((d : ℝ) - 2) / 2)
          (Or.inl hx.1.ne')).const_mul (2 / ((d : ℝ) - 2))).add
          (hasDerivAt_inv hx.1.ne')).congr_deriv ?_
        have h2 : -(x ^ 2)⁻¹ = -x ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.1.le,
            Real.rpow_natCast]
        dsimp only [φ']; rw [show ((d : ℝ) - 2) / 2 - 1 = ((d : ℝ) - 4) / 2 by ring, h2]
        field_simp [(by linarith : (d : ℝ) - 2 ≠ 0)]; ring
      have hφ_cont : ContinuousOn φ (Icc t 1) := fun x hx ↦
        (((Real.continuousAt_rpow_const x (((d : ℝ) - 2) / 2)
          (Or.inl (ht0.trans_le hx.1).ne')).const_mul _).add
          (continuousAt_inv₀ (ht0.trans_le hx.1).ne')).continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' ht1 hφ_cont
        fun x hx ↦ hφ_deriv x ⟨ht0.trans hx.1, hx.2⟩
      have hξ_neg : φ' ξ < 0 := by
        have := Real.rpow_lt_rpow_of_exponent_gt (ht0.trans hξ.1) hξ.2
          (by linarith : (-2 : ℝ) < ((d : ℝ) - 4) / 2)
        dsimp only [φ']; linarith
      rw [hφ1, eq_div_iff (sub_pos.mpr ht1).ne'] at hslope
      have := mul_neg_of_neg_of_pos hξ_neg (sub_pos.mpr ht1)
      dsimp only [φ] at hslope; linarith
  · set α : ℝ := ((d : ℝ) - s) / 2
    have hα0 : 0 < α := by dsimp only [α]; linarith
    have hα32 : α < 3 / 2 := by dsimp only [α]; linarith
    have hα1 : α ≠ 1 := fun h ↦ hsd2 (by dsimp only [α] at h; linarith)
    have hc_nat : ∀ n : ℕ, (s / 2 + 2) + n ≠ 0 := fun n ↦ by
      have : -2 < s := by linarith
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcab : ∀ k : ℤ, (s / 2 + 2) - (s / 2) - (1 - α) ≠ k := fun k hk ↦ by
      have hk_eq : (k : ℝ) = α + 1 := by linarith
      have hk1 : (1 : ℤ) < k := by exact_mod_cast (by linarith : (1 : ℝ) < k)
      have hk3 : k < 3 := by exact_mod_cast (by linarith : (k : ℝ) < 3)
      obtain rfl : k = 2 := by omega
      exact hα1 (by push_cast at hk_eq; linarith)
    have hconn := Real.ordinaryHypergeometric_connection_one_sub hc_nat hcab ⟨ht0, ht1⟩
    have hc_negα : ∀ n : ℕ, -α + n ≠ 0 := fun n h ↦ by
      rcases n with _ | _ | n
      · simp only [Nat.cast_zero, add_zero] at h; linarith
      · exact hα1 (by push_cast at h; linarith)
      · have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
        linarith
    have h1t_abs : |1 - t| < 1 := by rw [abs_of_pos (sub_pos.mpr ht1)]; linarith
    have heul := Real.ordinaryHypergeometric_euler_transform (s / 2) (1 - α) hc_negα h1t_abs
    rw [show (1 : ℝ) - (1 - t) = t by ring, show -α - s / 2 - (1 - α) = -s / 2 - 1 by ring,
      show -α - s / 2 = -(d : ℝ) / 2 by dsimp only [α]; ring,
      show -α - (1 - α) = -((1 : ℕ) : ℝ) by ring,
      ordinaryHypergeometric_symm (-(d : ℝ) / 2) (-((1 : ℕ) : ℝ)) (-α) (1 - t),
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum] at heul
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ordinaryHypergeometricCoefficient, Nat.factorial_zero, Nat.cast_one, inv_one,
      ascPochhammer_zero, Polynomial.eval_one, pow_zero, mul_one, one_mul, Nat.factorial_one,
      ascPochhammer_one, Polynomial.eval_X, pow_one] at heul
    have ht_pow : t ^ (s / 2) * t ^ (-s / 2 - 1) = t⁻¹ := by
      rw [← Real.rpow_add ht0, show s / 2 + (-s / 2 - 1) = -1 by ring, Real.rpow_neg_one]
    have hGα1 := Real.Gamma_add_one hα0.ne'
    have hGd1 := Real.Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0)
    have hG_s2 := Real.Gamma_add_one (div_ne_zero hs0 two_ne_zero)
    have hG_mα : Real.Gamma (-α) = (-α - 1) * Real.Gamma (-α - 1) := by
      simpa [show (-α - 1) + 1 = -α by ring] using Real.Gamma_add_one (by linarith : -α - 1 ≠ 0)
    have hG_1mα : Real.Gamma (1 - α) = α * (α + 1) * Real.Gamma (-α - 1) := by
      rw [show 1 - α = -α + 1 by ring, Real.Gamma_add_one (by linarith : -α ≠ 0), hG_mα]; ring
    have hGd_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGmα1_ne : Real.Gamma (-α - 1) ≠ 0 := Real.Gamma_ne_zero fun n h ↦ by
      have hn1 : 1 < n := by exact_mod_cast (by linarith : (1 : ℝ) < n)
      have hn3 : n < 3 := by exact_mod_cast (by linarith : (n : ℝ) < 3)
      obtain rfl : n = 2 := by omega
      exact hα1 (by push_cast at h; linarith)
    have hGs_ne : Real.Gamma (s / 2) ≠ 0 := Real.Gamma_ne_zero fun n h ↦ by
      have : -2 < s := by linarith
      cases n with
      | zero => simp only [Nat.cast_zero, neg_zero] at h; exact hs0 (by linarith)
      | succ n => push_cast at h; linarith [Nat.cast_nonneg (α := ℝ) n]
    set F1 := ordinaryHypergeometric (s / 2) (1 - α) (s / 2 + (1 - α) - (s / 2 + 2) + 1) (1 - t)
    set F2 := ordinaryHypergeometric (s / 2 + 2 - s / 2) (s / 2 + 2 - (1 - α))
      (s / 2 + 2 - s / 2 - (1 - α) + 1) (1 - t)
    set c1 := Real.Gamma (s / 2 + 2) * Real.Gamma (s / 2 + 2 - s / 2 - (1 - α)) /
      (Real.Gamma (s / 2 + 2 - s / 2) * Real.Gamma (s / 2 + 2 - (1 - α)))
    set c2 := Real.Gamma (s / 2 + 2) * Real.Gamma (s / 2 + (1 - α) - (s / 2 + 2)) /
      (Real.Gamma (s / 2) * Real.Gamma (1 - α))
    have hterm1 : (2 / s) * t ^ (s / 2) * (c1 * F1) + quadConst d s * ‖y‖ ^ 2 =
        robinConst d s := by
      have hc1_eq : c1 = Real.Gamma (s / 2 + 2) * (α * Real.Gamma α) /
          ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2)) := by
        dsimp only [c1]
        rw [show s / 2 + 2 - s / 2 - (1 - α) = α + 1 by ring, show s / 2 + 2 - s / 2 = 2 by ring,
          show s / 2 + 2 - (1 - α) = (d : ℝ) / 2 + 1 by dsimp only [α]; ring,
          Real.Gamma_two, hGα1, hGd1, one_mul]
      have hF1_eq : F1 = t ^ (-s / 2 - 1) * (1 - (d : ℝ) / (2 * α) * (1 - t)) := by
        dsimp only [F1]; rw [show s / 2 + (1 - α) - (s / 2 + 2) + 1 = -α by ring, heul]
        congr 1; field_simp [hα0.ne']; ring
      have halg : 1 - (d : ℝ) / (2 * α) * (1 - t) = ((d : ℝ) * t - s) / (2 * α) := by
        rw [show (2 : ℝ) * α = (d : ℝ) - s by dsimp only [α]; ring]
        field_simp [(by linarith : (d : ℝ) - s ≠ 0)]; ring
      rw [hc1_eq, hF1_eq, halg, ← ht_inv, quadConst_def]; dsimp only [robinConst]
      rw [show ((d : ℝ) - s) / 2 = α from rfl, hGd1,
        show (2 / s) * t ^ (s / 2) * (Real.Gamma (s / 2 + 2) * (α * Real.Gamma α) /
            ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2)) *
            (t ^ (-s / 2 - 1) * (((d : ℝ) * t - s) / (2 * α)))) =
          (2 / s) * (Real.Gamma (s / 2 + 2) * (α * Real.Gamma α) /
            ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2))) *
            (t ^ (s / 2) * t ^ (-s / 2 - 1)) * (((d : ℝ) * t - s) / (2 * α)) by ring, ht_pow]
      field_simp [hs0, hα0.ne', (by positivity : (d : ℝ) ≠ 0), hGd_ne, ht0.ne']; ring
    have hF2_pos : 0 < F2 := by
      dsimp only [F2]
      rw [show s / 2 + 2 - s / 2 = 2 by ring,
        show s / 2 + 2 - (1 - α) = (d : ℝ) / 2 + 1 by dsimp only [α]; ring,
        show (2 : ℝ) - (1 - α) + 1 = α + 2 by ring]
      have hsum := hasSum_ordinaryHypergeometric (2 : ℝ) ((d : ℝ) / 2 + 1) (α + 2)
        (by rw [Real.norm_eq_abs]; exact h1t_abs)
      have hle := sum_le_hasSum ({0} : Finset ℕ) (fun n _ ↦ by
        have := (ascPochhammer_pos n (2 : ℝ) two_pos).le
        have := (ascPochhammer_pos n ((d : ℝ) / 2 + 1) (by positivity)).le
        have := (ascPochhammer_pos n (α + 2) (by positivity)).le
        have := (sub_pos.mpr ht1).le
        simp only [ordinaryHypergeometricCoefficient]; positivity) hsum
      rw [Finset.sum_singleton, show ordinaryHypergeometricCoefficient 2 ((d : ℝ) / 2 + 1)
        (α + 2) 0 * (1 - t) ^ 0 = 1 by simp [ordinaryHypergeometricCoefficient]] at hle
      exact lt_of_lt_of_le zero_lt_one hle
    have hcoef_pos : 0 < (2 / s) * c2 := by
      have hcoef : (2 / s) * c2 =
          Real.Gamma (s / 2 + 2) / (Real.Gamma (s / 2 + 1) * α * (α + 1)) := by
        dsimp only [c2]; rw [show s / 2 + (1 - α) - (s / 2 + 2) = -α - 1 by ring, hG_s2, hG_1mα]
        field_simp [hs0, hGs_ne, hGmα1_ne, hα0.ne', (by linarith : α + 1 ≠ 0)]
      rw [hcoef]; exact div_pos (Real.Gamma_pos_of_pos (by linarith))
        (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) hα0) (by linarith))
    have hterm2_pos : 0 < (2 / s) * t ^ (s / 2) *
        ((1 - t) ^ (s / 2 + 2 - s / 2 - (1 - α)) * c2 * F2) := by
      rw [show (2 / s) * t ^ (s / 2) * ((1 - t) ^ (s / 2 + 2 - s / 2 - (1 - α)) * c2 * F2) =
        ((2 / s) * c2) * (t ^ (s / 2) * (1 - t) ^ (s / 2 + 2 - s / 2 - (1 - α)) * F2) by ring]
      exact mul_pos hcoef_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos ht0 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr ht1) _)) hF2_pos)
    rw [show 1 - ((d : ℝ) - s) / 2 = 1 - α from rfl, hconn, mul_add]; linarith


end Papers.arxiv_2608_11813
