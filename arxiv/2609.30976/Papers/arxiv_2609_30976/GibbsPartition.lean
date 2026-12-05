module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Frédéric
   Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha, Nozah Mba Frankel,
   "Geometric Dissipation Structures and the Koszul Form", arXiv:2609.30976,
   https://arxiv.org/abs/2609.30976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.30976/README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Papers.arxiv_2609_30976.KoszulLegendre
public import Papers.arxiv_2609_30976.UpperHalfPlaneMomentMap

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Poincaré-Measure Partition Function, Covariant Gibbs Density, and Shannon Entropy

Under standard Lean axioms, this module formalizes the integral partition function, covariant
Gibbs density, mean momentum expectation, Shannon entropy, and verified errata counterexamples
for Section 3 (`\label{tho1}`, lines 756–823) and Section 4 (line 854) of Prosper Rosaire Mama
Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha, and Nozah
Mba Frankel, *"Geometric Dissipation Structures and the Koszul Form"* (`arXiv:2609.30976v1`),
on the Poincaré upper half-plane `ℍ` equipped with `volume = dx dy / y²`.

## Main declarations

* Poincaré-measure Fubini bridge: `integrable_upperHalfPlane_iff_iterated`,
  `integral_upperHalfPlane_eq_iterated`, `not_integrable_const_one_upperHalfPlane`.
* Partition functions & upper-nappe divergence: `scaledPartitionFn`, `partitionFn`,
  `halfPartitionFn`, `not_integrable_exp_neg_momentMap_basis_zero`,
  `not_integrable_partitionFn_upperCone_witness`, `integrable_exp_neg_scaled_momentMap`,
  `scaledPartitionFn_eq`, `partitionFn_eq`, `neg_log_partitionFn`, `halfPartitionFn_eq`,
  `neg_log_halfPartitionFn`, `scaledPartitionFn_sl2Adjoint`, `partitionFn_sl2Adjoint`,
  `halfPartitionFn_sl2Adjoint`.
* Covariant Gibbs densities & Eq. (5) erratum: `gibbsDensity`, `halfGibbsDensity`,
  `halfGibbsDensity_of_koszulLegendreInv`, `gibbsDensity_of_partitionKoszulLegendreInv`,
  `paperClaimedGibbsDensity`, `paperClaimedHalfGibbsDensity`,
  `integral_paperClaimedGibbsDensity_ne_one`, `integral_paperClaimedHalfGibbsDensity_ne_one`.
* Momentum expectations, Shannon entropy & headline theorem:
  `integrable_scaled_momentMap_mul_exp`, `integral_scaled_momentMap_mul_exp`,
  `integral_momentMap_mul_gibbsDensity`, `integral_half_momentMap_mul_halfGibbsDensity`,
  `shannonEntropy`, `shannonEntropy_halfGibbsDensity`, `shannonEntropy_gibbsDensity`,
  `shannonEntropy_halfGibbsDensity_ne_one_sub_koszulPotential`, `koszul_gibbs_thermodynamics`.

## Source correspondence & errata

`Manuscript1.tex` (`arXiv:2609.30976v1`, Section 3 `\label{tho1}`, lines 756–823, and Section 4
line 854). Counterexamples verify and repair: (1) divergence on `koszulUpperCone ⊂ koszulCone`
(convergence holds on `koszulLowerCone`), (2) normalization failure of Equation (5) for both
`paperClaimedGibbsDensity` and `paperClaimedHalfGibbsDensity`, and (3) `S = 1 - Φ(β)` vs
`S = Φ*(Θ(β)) = ⟨Θ(β), β⟩ - Φ(β)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_30976

open Filter Function Matrix MeasureTheory Module Set Topology
open scoped ENNReal MatrixGroups NNReal Topology UpperHalfPlane

local notation "sl2R" => LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

/-! ### 1. Poincaré-measure Fubini bridge and infinite total volume -/

private def uhpToProd (z : ℍ) : ℝ × ℝ := (z.re, z.im)
private def uhpOfProd (p : ℝ × ℝ) : ℍ :=
  if h : 0 < p.2 then ⟨⟨p.1, p.2⟩, h⟩ else ⟨Complex.I, by simp⟩
private theorem uhpToProd_eq_comp :
    uhpToProd = Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe := funext fun _ ↦ rfl
private theorem measurableEmbedding_uhpToProd : MeasurableEmbedding uhpToProd :=
  uhpToProd_eq_comp ▸ Complex.measurableEquivRealProd.measurableEmbedding.comp
    UpperHalfPlane.measurableEmbedding_coe
private theorem range_uhpToProd : Set.range uhpToProd = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
  ext ⟨x, y⟩
  simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and, uhpToProd]
  exact ⟨fun ⟨z, hz⟩ ↦ by have hy : z.im = y := congrArg Prod.snd hz; simpa [hy] using z.im_pos,
    fun hy ↦ ⟨⟨⟨x, y⟩, hy⟩, rfl⟩⟩
private theorem uhpOfProd_uhpToProd (z : ℍ) : uhpOfProd (uhpToProd z) = z := by
  apply UpperHalfPlane.ext; apply Complex.ext <;> simp [uhpOfProd, uhpToProd, z.im_pos]
private theorem uhpToProd_uhpOfProd {p : ℝ × ℝ} (hp : 0 < p.2) : uhpToProd (uhpOfProd p) = p := by
  rcases p with ⟨x, y⟩; simp [uhpOfProd, uhpToProd, hp]
private theorem map_uhpToProd_comap_coe :
    Measure.map uhpToProd ((volume : Measure ℂ).comap UpperHalfPlane.coe) =
      (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
  rw [uhpToProd_eq_comp, ← Measure.map_map Complex.measurableEquivRealProd.measurable
    UpperHalfPlane.measurable_coe, UpperHalfPlane.measurableEmbedding_coe.map_comap]
  have hmp := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (Complex.measurableEquivRealProd '' Set.range UpperHalfPlane.coe)
  rw [Complex.measurableEquivRealProd.injective.preimage_image _] at hmp
  rw [hmp.map_eq, ← Set.range_comp, ← uhpToProd_eq_comp, range_uhpToProd, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ]
private theorem poincare_density_continuous :
    Continuous (fun z : ℍ ↦ (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) :=
  (continuous_const.div₀
    (show Continuous (fun z : ℍ ↦ NNReal.mk z.im z.im_pos.le) from
      (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).subtype_mk _)
    fun z ↦ (show (0 : ℝ≥0) < NNReal.mk z.im z.im_pos.le from z.im_pos).ne').pow 2
private theorem poincare_density_coe (z : ℍ) :
    (((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) = (z.im ^ 2)⁻¹ := by
  simp [one_div, inv_pow]
private theorem comap_coe_ac_volume :
    (volume : Measure ℂ).comap UpperHalfPlane.coe ≪ (volume : Measure ℍ) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have hmeas : Measurable (fun z : ℍ ↦
      (((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp poincare_density_continuous).measurable
  rw [UpperHalfPlane.volume_def, withDensity_apply _ hs, lintegral_eq_zero_iff hmeas] at h0
  change ∀ᵐ z ∂(((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict s),
    (((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞) = 0 at h0
  rw [ae_iff] at h0
  have hset : {z : ℍ | ¬(((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞) = 0} =
      Set.univ := by
    ext z; simp only [Set.mem_univ, iff_true]
    exact (ENNReal.coe_pos.mpr
      (pow_pos (div_pos zero_lt_one (show (0 : ℝ≥0) < _ from z.im_pos)) 2)).ne'
  rw [hset, Measure.restrict_apply_univ] at h0; exact h0
private theorem poincare_integrable_iff_prod (f : ℍ → ℝ) :
    Integrable f (volume : Measure ℍ) ↔
      Integrable (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * f (uhpOfProd p))
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
  rw [UpperHalfPlane.volume_def,
    integrable_withDensity_iff_integrable_coe_smul poincare_density_continuous.measurable]
  simp only [poincare_density_coe, smul_eq_mul]
  rw [← map_uhpToProd_comap_coe, measurableEmbedding_uhpToProd.integrable_map_iff]
  exact integrable_congr (Filter.Eventually.of_forall fun z ↦ by
    dsimp only [Function.comp_apply]; rw [uhpOfProd_uhpToProd]; rfl)
private theorem prod_ae_eq_of_eq {f : ℍ → ℝ} {g : ℝ → ℝ → ℝ}
    (hfg : ∀ z : ℍ, f z = g z.re z.im) :
    (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * f (uhpOfProd p)) =ᵐ[
      (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))]
      (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * g p.1 p.2) := by
  have hsnd : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))), 0 < p.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
    exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioi
  filter_upwards [hsnd] with p hp
  have h1 : (uhpOfProd p).re = p.1 := congrArg Prod.fst (uhpToProd_uhpOfProd hp)
  have h2 : (uhpOfProd p).im = p.2 := congrArg Prod.snd (uhpToProd_uhpOfProd hp)
  rw [hfg, h1, h2]

/-- Fubini integrability criterion on `(ℍ, dx dy / y²)` for `f z = g z.re z.im`. -/
theorem integrable_upperHalfPlane_iff_iterated {f : ℍ → ℝ} {g : ℝ → ℝ → ℝ}
    (hfg : ∀ z : ℍ, f z = g z.re z.im) (hf : AEStronglyMeasurable f volume) :
    Integrable f volume ↔
      (∀ᵐ y ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))),
        Integrable (fun x : ℝ ↦ g x y)) ∧
      IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹ * ∫ x : ℝ, ‖g x y‖) (Set.Ioi (0 : ℝ)) := by
  have hmeas_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * g p.1 p.2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
    have h0 : AEStronglyMeasurable (fun z : ℍ ↦ (z.im ^ 2)⁻¹ * f z)
        ((volume : Measure ℂ).comap UpperHalfPlane.coe) :=
      (((Complex.continuous_im.comp UpperHalfPlane.continuous_coe).pow 2).inv₀
        (fun z ↦ pow_ne_zero 2 z.im_ne_zero)).aestronglyMeasurable.mul
        (hf.mono_ac comap_coe_ac_volume)
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * f (uhpOfProd p))
        (Measure.map uhpToProd ((volume : Measure ℂ).comap UpperHalfPlane.coe)) := by
      rw [measurableEmbedding_uhpToProd.aestronglyMeasurable_map_iff]
      exact h0.congr (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [Function.comp_apply]; rw [uhpOfProd_uhpToProd]; rfl)
    rw [map_uhpToProd_comap_coe] at h1; exact h1.congr (prod_ae_eq_of_eq hfg)
  rw [poincare_integrable_iff_prod, integrable_congr (prod_ae_eq_of_eq hfg),
    integrable_prod_iff' hmeas_prod]
  refine and_congr (eventually_congr ?_) (integrable_congr ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hy.ne'))) (fun x ↦ g x y)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    simp only [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg y)), integral_const_mul]

/-- Fubini iterated integral formula on `(ℍ, dx dy / y²)`. -/
theorem integral_upperHalfPlane_eq_iterated {f : ℍ → ℝ} {g : ℝ → ℝ → ℝ}
    (hfg : ∀ z : ℍ, f z = g z.re z.im) (hf : Integrable f volume) :
    ∫ z : ℍ, f z = ∫ y in Set.Ioi (0 : ℝ), (y ^ 2)⁻¹ * ∫ x : ℝ, g x y := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * g p.1 p.2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) :=
    (integrable_congr (prod_ae_eq_of_eq hfg)).mp ((poincare_integrable_iff_prod f).mp hf)
  have hmeas : Measurable (fun z : ℍ ↦
      (((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp poincare_density_continuous).measurable
  have hint : ∫ z : ℍ, f z = ∫ p : ℝ × ℝ, (p.2 ^ 2)⁻¹ * f (uhpOfProd p)
      ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
    rw [UpperHalfPlane.volume_def, integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]
    simp only [ENNReal.coe_toReal, poincare_density_coe, smul_eq_mul]
    rw [← map_uhpToProd_comap_coe, measurableEmbedding_uhpToProd.integral_map]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [uhpOfProd_uhpToProd]; rfl)
  rw [hint, integral_congr_ae (prod_ae_eq_of_eq hfg), integral_prod_symm _ hprod]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ integral_const_mul (y ^ 2)⁻¹ _)

/-- The constant function `1` is not integrable on `(ℍ, dx dy / y²)` (infinite total volume). -/
theorem not_integrable_const_one_upperHalfPlane : ¬Integrable (fun _ : ℍ ↦ (1 : ℝ)) volume := by
  intro h
  have h1 := ((integrable_upperHalfPlane_iff_iterated (g := fun _ _ ↦ (1 : ℝ))
    (fun _ ↦ rfl) h.aestronglyMeasurable).mp h).1
  have hne : (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) ≠ 0 := fun h0 ↦ by
    have hm : ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) (Set.Ioc 0 1) = 0 := by simp [h0]
    rw [Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_Ioc] at hm; norm_num at hm
  have : NeZero ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := ⟨hne⟩
  rcases h1.exists with ⟨_, hint⟩
  exact (integrable_const_iff.mp hint).elim (by norm_num) fun hfin ↦ by
    simpa using hfin.measure_univ_lt_top

/-! ### 2. 1D Gaussian moments, Cauchy–Schlömilch identity, and `y ↦ u` bridge -/

private theorem integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) :=
  (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
  let F : ℝ → ℝ := fun x ↦ -(1 / (2 * b)) * x * Real.exp (-b * x ^ 2)
  let F' : ℝ → ℝ := fun x ↦ (x ^ 2 - 1 / (2 * b)) * Real.exp (-b * x ^ 2)
  have hderiv (x : ℝ) : HasDerivAt F (F' x) x := by
    have h1 := (hasDerivAt_id x).const_mul (-(1 / (2 * b)))
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-b * t ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x :=
      (by simpa using (hasDerivAt_pow 2 x).const_mul (-b) :
        HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-b * (2 * x)) x).exp
    convert (by simpa using h1 : HasDerivAt (fun t ↦ -(1 / (2 * b)) * t) _ x).mul h2 using 1
    simp only [F']; field_simp [hb.ne']; ring
  have hF_int : Integrable F :=
    ((integrable_mul_exp_neg_mul_sq hb).const_mul (-(1 / (2 * b)))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [F, mul_assoc])
  have hF'_int : Integrable F' := ((integrable_sq_mul_exp_neg_mul_sq hb).sub
    ((integrable_exp_neg_mul_sq hb).const_mul (1 / (2 * b)))).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [F']; ring)
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), F' x = 0 := by
    simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ ↦ hderiv x)
      hF'_int.integrableOn (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
        (fun x _ ↦ hderiv x) hF'_int.integrableOn hF_int.integrableOn)
  have hIoi_eq : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      (1 / (2 * b)) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * x ^ 2) := by
    have hsplit : ∫ x in Set.Ioi (0 : ℝ), F' x =
        (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2)) -
        (1 / (2 * b)) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * x ^ 2) := by
      rw [← integral_const_mul, ← integral_sub (integrable_sq_mul_exp_neg_mul_sq hb).integrableOn
        ((integrable_exp_neg_mul_sq hb).const_mul (1 / (2 * b))).integrableOn]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [F']; ring)
    linarith
  have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (integrable_sq_mul_exp_neg_mul_sq hb)
  have hneg : ∫ x in Set.Iic (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) := by
    have h1 := integral_comp_neg_Iic (c := (0 : ℝ)) (f := fun x ↦ x ^ 2 * Real.exp (-b * x ^ 2))
    simpa using h1
  rw [Set.compl_Ioi, hneg] at hsplit
  rw [show ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) =
    2 * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) by linarith,
    hIoi_eq, integral_gaussian_Ioi]; ring

private theorem cauchy_schlomilch_inv_sq {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg_int : Integrable g) (hg_nonneg : ∀ w, 0 ≤ g w) (hg_even : ∀ w, g (-w) = g w) :
    IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹ * g (u - a / u)) (Set.Ioi (0 : ℝ)) ∧
      ∫ u in Set.Ioi (0 : ℝ), (u ^ 2)⁻¹ * g (u - a / u) = (1 / (2 * a)) * ∫ w : ℝ, g w := by
  let φ : ℝ → ℝ := fun u ↦ u - a / u; let φ' : ℝ → ℝ := fun u ↦ 1 + a / u ^ 2
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext w; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true, φ]
    let u := (w + Real.sqrt (w ^ 2 + 4 * a)) / 2
    have hsq : Real.sqrt (w ^ 2 + 4 * a) ^ 2 = w ^ 2 + 4 * a :=
      Real.sq_sqrt (by nlinarith [sq_nonneg w])
    have hu : 0 < u := by
      have hlt : |w| < Real.sqrt (w ^ 2 + 4 * a) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
      dsimp only [u]; linarith [(abs_lt.mp hlt).1]
    refine ⟨u, hu, ?_⟩; field_simp [hu.ne']; dsimp only [u]; nlinarith [hsq]
  have hφ_inj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro u hu v hv huv; simp only [Set.mem_Ioi] at hu hv; dsimp only [φ] at huv
    have h1 : (u - v) * (1 + a / (u * v)) = 0 := by
      have : u - a / u - (v - a / v) = 0 := sub_eq_zero.mpr huv
      field_simp [hu.ne', hv.ne'] at this ⊢; linarith
    have hpos : 0 < 1 + a / (u * v) := by positivity
    rcases mul_eq_zero.mp h1 with h | h <;> linarith
  have hφ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Set.Ioi (0 : ℝ)) u :=
    fun u hu ↦ ((hasDerivAt_id u).sub (by simpa [div_eq_mul_inv] using
      (hasDerivAt_inv (Set.mem_Ioi.mp hu).ne').const_mul a :
        HasDerivAt (fun t : ℝ ↦ a / t) (-(a / u ^ 2)) u) |>.congr_deriv
      (by dsimp only [φ']; ring)).hasDerivWithinAt
  have hφ_pt (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
      |φ' u| • g (φ u) = (1 + a / u ^ 2) * g (u - a / u) := by
    have hu0 : 0 < u := hu
    simp only [smul_eq_mul, abs_of_nonneg (show 0 ≤ φ' u by dsimp only [φ']; positivity)]; rfl
  have hφ_int : IntegrableOn (fun u : ℝ ↦ (1 + a / u ^ 2) * g (u - a / u)) (Set.Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hφ_deriv hφ_inj g).mp (by rw [hφ_img]; exact hg_int.integrableOn)) hφ_pt measurableSet_Ioi
  have hφ_val : ∫ u in Set.Ioi (0 : ℝ), (1 + a / u ^ 2) * g (u - a / u) = ∫ w : ℝ, g w := by
    have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g
    rw [hφ_img, Measure.restrict_univ] at h1
    rw [h1]; exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (hφ_pt u hu).symm
  have h1_int : IntegrableOn (fun u : ℝ ↦ g (u - a / u)) (Set.Ioi (0 : ℝ)) := by
    have hfac : AEStronglyMeasurable (fun u : ℝ ↦ (1 + a / u ^ 2)⁻¹)
        ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
      (measurable_const.add
        (measurable_const.div (measurable_id.pow_const 2))).inv.aestronglyMeasurable
    refine hφ_int.mono' ((hfac.mul hφ_int.aestronglyMeasurable).congr ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact inv_mul_cancel_left₀ (by have : 0 < u := hu; positivity) (g (u - a / u))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu; rw [Real.norm_of_nonneg (hg_nonneg _)]
      nlinarith [div_pos ha (sq_pos_of_pos hu0), hg_nonneg (u - a / u)]
  have h2_int : IntegrableOn (fun u : ℝ ↦ (a / u ^ 2) * g (u - a / u)) (Set.Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (hφ_int.sub h1_int) (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  have hsymm : ∫ u in Set.Ioi (0 : ℝ), g (u - a / u) =
      ∫ u in Set.Ioi (0 : ℝ), (a / u ^ 2) * g (u - a / u) := by
    let ψ : ℝ → ℝ := fun t ↦ a / t
    have hψ_img : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioi, ψ]
      exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ div_pos ha ht, fun hu ↦ ⟨a / u, div_pos ha hu, by field_simp⟩⟩
    have hψ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (-(a / t ^ 2)) (Set.Ioi (0 : ℝ)) t :=
      fun t ht ↦ by simpa [ψ, div_eq_mul_inv] using
        ((hasDerivAt_inv (Set.mem_Ioi.mp ht).ne').const_mul a).hasDerivWithinAt
    have hψ_inj : Set.InjOn ψ (Set.Ioi (0 : ℝ)) := fun t₁ ht₁ t₂ ht₂ h ↦ by
      simp only [Set.mem_Ioi] at ht₁ ht₂; dsimp only [ψ] at h
      have := congrArg (· * (t₁ * t₂)) h; field_simp [ht₁.ne', ht₂.ne'] at this; nlinarith
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hψ_deriv hψ_inj (fun u ↦ g (u - a / u))
    rw [hψ_img] at hchg; rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have harg : a / t - a / (a / t) = -(t - a / t) := by field_simp [ha.ne', ht0.ne']; ring
    simp only [smul_eq_mul, abs_neg, abs_of_pos (div_pos ha (sq_pos_of_pos ht0)), ψ, harg, hg_even]
  have hsum : ∫ u in Set.Ioi (0 : ℝ), (1 + a / u ^ 2) * g (u - a / u) =
      (∫ u in Set.Ioi (0 : ℝ), g (u - a / u)) +
      (∫ u in Set.Ioi (0 : ℝ), (a / u ^ 2) * g (u - a / u)) := by
    rw [← integral_add h1_int h2_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  refine ⟨IntegrableOn.congr_fun (h2_int.const_mul a⁻¹) (fun _ _ ↦ by field_simp [ha.ne'])
    measurableSet_Ioi, ?_⟩
  have hmul : ∫ u in Set.Ioi (0 : ℝ), (a / u ^ 2) * g (u - a / u) =
      a * ∫ u in Set.Ioi (0 : ℝ), (u ^ 2)⁻¹ * g (u - a / u) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have h2a : 2 * (a * ∫ u in Set.Ioi (0 : ℝ), (u ^ 2)⁻¹ * g (u - a / u)) = ∫ w : ℝ, g w := by
    linarith [hφ_val, hsum, hsymm, hmul]
  field_simp [ha.ne'] at h2a ⊢; linarith

private theorem uhp_quad_eval {f : ℍ → ℝ} {g : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hfg : ∀ z : ℍ, f z = g z.re z.im) (hf_meas : AEStronglyMeasurable f volume)
    (hg_nonneg : ∀ y : ℝ, 0 < y → ∀ x : ℝ, 0 ≤ g x y)
    (hg_int : ∀ y : ℝ, 0 < y → Integrable (fun x : ℝ ↦ g x y))
    (hg_val : ∀ y : ℝ, 0 < y → ∫ x : ℝ, g x y = Real.sqrt (Real.pi / K) * Real.sqrt y * h y)
    (hu_int : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹ * h (u ^ 2 / K)) (Set.Ioi (0 : ℝ))) :
    Integrable f volume ∧
      ∫ z : ℍ, f z =
        2 * Real.sqrt Real.pi * ∫ u in Set.Ioi (0 : ℝ), (u ^ 2)⁻¹ * h (u ^ 2 / K) := by
  let ψ : ℝ → ℝ := fun u ↦ u ^ 2 / K
  have hψ_img : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, ψ]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ div_pos (sq_pos_of_pos hu) hK, fun hy ↦
      ⟨Real.sqrt (K * y), Real.sqrt_pos.mpr (mul_pos hK hy),
        by rw [Real.sq_sqrt (mul_pos hK hy).le]; field_simp [hK.ne']⟩⟩
  have hψ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (2 * u / K) (Set.Ioi (0 : ℝ)) u :=
    fun u _ ↦ by
      simpa [ψ] using ((hasDerivAt_pow 2 u).div_const K).hasDerivWithinAt (s := Set.Ioi 0)
  have hψ_inj : Set.InjOn ψ (Set.Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    simp only [Set.mem_Ioi] at hu₁ hu₂; dsimp only [ψ] at heq
    have := congrArg (· * K) heq; field_simp [hK.ne'] at this; nlinarith
  have hpt (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
      |2 * u / K| • (((ψ u) ^ 2)⁻¹ * Real.sqrt (ψ u) * h (ψ u)) =
        (2 * Real.sqrt K) * ((u ^ 2)⁻¹ * h (u ^ 2 / K)) := by
    have hu0 : 0 < u := hu
    have hsqrt : Real.sqrt (u ^ 2 / K) = u / Real.sqrt K := by
      rw [Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu0.le]
    simp only [smul_eq_mul, abs_of_pos (div_pos (mul_pos zero_lt_two hu0) hK), ψ, hsqrt]
    field_simp [hu0.ne', hK.ne', (Real.sqrt_pos.mpr hK).ne']; rw [Real.sq_sqrt hK.le]
  have hy_int : IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹ * Real.sqrt y * h y) (Set.Ioi (0 : ℝ)) := by
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hψ_deriv hψ_inj (fun y ↦ (y ^ 2)⁻¹ * Real.sqrt y * h y)
    rw [hψ_img] at hiff
    exact hiff.mpr (IntegrableOn.congr_fun (hu_int.const_mul (2 * Real.sqrt K))
      (fun u hu ↦ (hpt u hu).symm) measurableSet_Ioi)
  have hint : Integrable f volume := by
    rw [integrable_upperHalfPlane_iff_iterated hfg hf_meas]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hg_int y hy,
      IntegrableOn.congr_fun (hy_int.const_mul (Real.sqrt (Real.pi / K))) (fun y hy ↦ ?_)
        measurableSet_Ioi⟩
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      Real.norm_of_nonneg (hg_nonneg y hy x)), hg_val y hy]; ring
  refine ⟨hint, ?_⟩
  rw [integral_upperHalfPlane_eq_iterated hfg hint]
  have hy_eq : ∫ y in Set.Ioi (0 : ℝ), (y ^ 2)⁻¹ * ∫ x : ℝ, g x y =
      Real.sqrt (Real.pi / K) * ∫ y in Set.Ioi (0 : ℝ), (y ^ 2)⁻¹ * Real.sqrt y * h y := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [hg_val y hy]; ring
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hψ_deriv hψ_inj (fun y ↦ (y ^ 2)⁻¹ * Real.sqrt y * h y)
  rw [hψ_img] at hchg
  rw [hy_eq, hchg, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    Real.sqrt_div Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr hK).ne']

/-! ### 3. Partition function, upper-nappe divergence, and `SL(2, ℝ)`-invariance -/

/-- Scaled Poincaré-measure partition function `χ_c(β) = ∫_ℍ exp(-c ⟨J(z), β⟩) dλ(z)`. -/
def scaledPartitionFn (c : ℝ) (β : sl2R) : ℝ :=
  ∫ z : ℍ, Real.exp (-c * upperHalfPlaneMomentMap z β)
theorem scaledPartitionFn_def :
    scaledPartitionFn = fun c β ↦ ∫ z : ℍ, Real.exp (-c * upperHalfPlaneMomentMap z β) := (rfl)
@[simp] theorem scaledPartitionFn_apply (c : ℝ) (β : sl2R) :
    scaledPartitionFn c β = ∫ z : ℍ, Real.exp (-c * upperHalfPlaneMomentMap z β) := (rfl)

/-- Unscaled partition function `∫_ℍ exp(-⟨J(z), β⟩) dλ(z)`. -/
def partitionFn (β : sl2R) : ℝ := scaledPartitionFn 1 β
theorem partitionFn_def : partitionFn = fun β ↦ scaledPartitionFn 1 β := (rfl)
@[simp] theorem partitionFn_apply (β : sl2R) : partitionFn β = scaledPartitionFn 1 β := (rfl)

/-- Half-scaled partition function `χ(β) = ∫_ℍ exp(-(1/2) ⟨J(z), β⟩) dλ(z)`. -/
def halfPartitionFn (β : sl2R) : ℝ := scaledPartitionFn (1 / 2) β
theorem halfPartitionFn_def : halfPartitionFn = fun β ↦ scaledPartitionFn (1 / 2) β := (rfl)
@[simp] theorem halfPartitionFn_apply (β : sl2R) :
    halfPartitionFn β = scaledPartitionFn (1 / 2) β := (rfl)

/-- Erratum #1 (divergence on `Ω₊`): at `β = α₁ ∈ koszulUpperCone`, `exp(-c ⟨J(z), α₁⟩) ≥ 1`
everywhere on `ℍ`, so the partition integrand is non-integrable for every `c > 0`. -/
theorem not_integrable_exp_neg_momentMap_basis_zero {c : ℝ} (hc : 0 < c) :
    ¬Integrable (fun z : ℍ ↦ Real.exp (-c * upperHalfPlaneMomentMap z (sl2BasisVec 0))) volume := by
  intro hint; apply not_integrable_const_one_upperHalfPlane
  refine hint.mono' aestronglyMeasurable_const (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [upperHalfPlaneMomentMap_basis_zero, Real.norm_eq_abs, abs_one]
  exact Real.one_le_exp (by nlinarith [momentCoord₁_lt_zero z])

/-- Upper-nappe divergence witness on `koszulUpperCone ⊂ koszulCone` for `c = 1` and `c = 1/2`. -/
theorem not_integrable_partitionFn_upperCone_witness :
    ∃ β ∈ koszulUpperCone,
      ¬Integrable (fun z : ℍ ↦ Real.exp (-upperHalfPlaneMomentMap z β)) volume ∧
      ¬Integrable (fun z : ℍ ↦ Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z β)) volume := by
  refine ⟨sl2BasisVec 0, sl2BasisVec_zero_mem_koszulUpperCone, ?_,
    not_integrable_exp_neg_momentMap_basis_zero (by norm_num)⟩
  simpa using not_integrable_exp_neg_momentMap_basis_zero one_pos

private theorem lowerCone_quad_pos {β : sl2R} (hβ : β ∈ koszulLowerCone) : 0 < sl2ConeQuad β :=
  (mem_koszulLowerCone_iff.mp hβ).1
private theorem lowerCone_mem_cone {β : sl2R} (hβ : β ∈ koszulLowerCone) : β ∈ koszulCone :=
  mem_koszulCone_iff.mpr (lowerCone_quad_pos hβ)
private theorem dualLowerCone_mem_dualCone {Q : Dual ℝ sl2R} (hQ : Q ∈ koszulDualLowerCone) :
    Q ∈ koszulDualCone := mem_koszulDualCone_iff.mpr (mem_koszulDualLowerCone_iff.mp hQ).1
private theorem lowerCone_sub_pos {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    0 < sl2CoordEquiv β 2 - sl2CoordEquiv β 0 := by
  rcases mem_koszulLowerCone_iff.mp hβ with ⟨hq, h0⟩; rw [sl2ConeQuad_apply] at hq
  nlinarith [sq_nonneg (sl2CoordEquiv β 1), sq_nonneg (sl2CoordEquiv β 2 - sl2CoordEquiv β 0),
    sq_nonneg (sl2CoordEquiv β 2 + sl2CoordEquiv β 0)]
private theorem momentMap_eq_quad_over_im {β : sl2R} (hβ : β ∈ koszulLowerCone) (z : ℍ) :
    upperHalfPlaneMomentMap z β =
      ((sl2CoordEquiv β 2 - sl2CoordEquiv β 0) / z.im) *
        (z.re - sl2CoordEquiv β 1 / (sl2CoordEquiv β 2 - sl2CoordEquiv β 0)) ^ 2 +
      (sl2CoordEquiv β 2 - sl2CoordEquiv β 0) * z.im +
      sl2ConeQuad β / ((sl2CoordEquiv β 2 - sl2CoordEquiv β 0) * z.im) := by
  have hA : sl2CoordEquiv β 2 - sl2CoordEquiv β 0 ≠ 0 := (lowerCone_sub_pos hβ).ne'
  rw [upperHalfPlaneMomentMap_apply, momentCoord₁_apply, momentCoord₂_apply, momentCoord₃_apply,
    sl2ConeQuad_apply]
  simp only [← sl2CoordEquiv_apply]; field_simp [hA, z.im_ne_zero]; ring

private theorem exp_and_moment_eval {c : ℝ} (hc : 0 < c) {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    (Integrable (fun z : ℍ ↦ Real.exp (-c * upperHalfPlaneMomentMap z β)) volume ∧
      scaledPartitionFn c β =
        Real.pi * Real.exp (-2 * c * Real.sqrt (sl2ConeQuad β)) /
          (c * Real.sqrt (sl2ConeQuad β))) ∧
    (Integrable (fun z : ℍ ↦
        (c * upperHalfPlaneMomentMap z β) * Real.exp (-c * upperHalfPlaneMomentMap z β)) volume ∧
      ∫ z : ℍ, (c * upperHalfPlaneMomentMap z β) * Real.exp (-c * upperHalfPlaneMomentMap z β) =
        Real.pi * Real.exp (-2 * c * Real.sqrt (sl2ConeQuad β)) /
          (c * Real.sqrt (sl2ConeQuad β)) * (2 * c * Real.sqrt (sl2ConeQuad β) + 1)) := by
  set A := sl2CoordEquiv β 2 - sl2CoordEquiv β 0; set B := sl2CoordEquiv β 1; set q := sl2ConeQuad β
  have hA : 0 < A := lowerCone_sub_pos hβ; have hq : 0 < q := lowerCone_quad_pos hβ
  set K := c * A; have hK : 0 < K := mul_pos hc hA
  set a := c * Real.sqrt q; have ha : 0 < a := mul_pos hc (Real.sqrt_pos.mpr hq)
  have hqK : c * q / A = a ^ 2 / K := by
    dsimp only [a, K]; field_simp [hc.ne', hA.ne']; nlinarith [Real.sq_sqrt hq.le]
  let E : ℝ → ℝ → ℝ := fun x y ↦ (K / y) * (x - B / A) ^ 2 + (K * y + (a ^ 2 / K) / y)
  have hE (z : ℍ) : c * upperHalfPlaneMomentMap z β = E z.re z.im := by
    rw [momentMap_eq_quad_over_im hβ z]; dsimp only [E]
    change c * (A / z.im * (z.re - B / A) ^ 2 + A * z.im + q / (A * z.im)) = _
    have h1 : c * (q / (A * z.im)) = (a ^ 2 / K) / z.im := by rw [← hqK]; ring
    rw [mul_add, mul_add, h1]; dsimp only [K]; ring
  have hcont_exp : Continuous (fun z : ℍ ↦ Real.exp (-c * upperHalfPlaneMomentMap z β)) :=
    Real.continuous_exp.comp (continuous_const.mul (contMDiff_upperHalfPlaneMomentMap β).continuous)
  have hcs1 := cauchy_schlomilch_inv_sq ha (g := fun w : ℝ ↦ Real.exp (-w ^ 2))
    ((integrable_exp_neg_mul_sq one_pos).congr (Filter.Eventually.of_forall fun _ ↦ by simp))
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ by simp)
  have hcs2 := cauchy_schlomilch_inv_sq ha (g := fun w : ℝ ↦ w ^ 2 * Real.exp (-w ^ 2))
    ((integrable_sq_mul_exp_neg_mul_sq one_pos).congr (Filter.Eventually.of_forall fun _ ↦ by simp))
    (fun w ↦ mul_nonneg (sq_nonneg w) (Real.exp_pos _).le) (fun _ ↦ by simp)
  have hpoly_u (u : ℝ) (hu : 0 < u) :
      K * (u ^ 2 / K) + (a ^ 2 / K) / (u ^ 2 / K) = 2 * a + (u - a / u) ^ 2 := by
    field_simp [hK.ne', hu.ne']; ring
  have hsqrt_div (y : ℝ) (hy : 0 < y) :
      Real.sqrt (Real.pi / (K / y)) = Real.sqrt (Real.pi / K) * Real.sqrt y := by
    rw [show Real.pi / (K / y) = (Real.pi / K) * y by field_simp [hK.ne', hy.ne'],
      Real.sqrt_mul (div_nonneg Real.pi_pos.le hK.le)]
  have hgauss1 : ∫ w : ℝ, Real.exp (-w ^ 2) = Real.sqrt Real.pi := by
    simpa [one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hgauss2 : ∫ w : ℝ, w ^ 2 * Real.exp (-w ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa [one_mul, div_one] using integral_sq_mul_exp_neg_mul_sq one_pos
  constructor
  · let g₁ : ℝ → ℝ → ℝ := fun x y ↦
      Real.exp (-(K * y + (a ^ 2 / K) / y)) * Real.exp (-(K / y) * (x - B / A) ^ 2)
    let h₁ : ℝ → ℝ := fun y ↦ Real.exp (-(K * y + (a ^ 2 / K) / y))
    have hu₁ (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) : (u ^ 2)⁻¹ * h₁ (u ^ 2 / K) =
        Real.exp (-2 * a) * ((u ^ 2)⁻¹ * Real.exp (-(u - a / u) ^ 2)) := by
      dsimp only [h₁]; rw [hpoly_u u hu, neg_add, Real.exp_add]; ring
    have hres := uhp_quad_eval (g := g₁) (h := h₁) hK
      (fun z ↦ by rw [neg_mul, hE z]; dsimp only [g₁, E]; rw [neg_add, Real.exp_add]; ring)
      hcont_exp.aestronglyMeasurable
      (fun _ _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (fun y hy ↦ ((integrable_exp_neg_mul_sq (div_pos hK hy)).comp_sub_right (B / A)).const_mul _)
      (fun y hy ↦ by
        dsimp only [g₁, h₁]
        rw [integral_const_mul,
          integral_sub_right_eq_self (f := fun x ↦ Real.exp (-(K / y) * x ^ 2)) (B / A),
          integral_gaussian, hsqrt_div y hy]; ring)
      (IntegrableOn.congr_fun (hcs1.1.const_mul (Real.exp (-2 * a)))
        (fun u hu ↦ (hu₁ u hu).symm) measurableSet_Ioi)
    refine ⟨hres.1, ?_⟩
    rw [scaledPartitionFn_apply, hres.2, setIntegral_congr_fun measurableSet_Ioi hu₁,
      integral_const_mul, hcs1.2, hgauss1]
    dsimp only [a]; field_simp [hc.ne', (Real.sqrt_pos.mpr hq).ne']
    exact Real.sq_sqrt Real.pi_pos.le
  · let g₂ : ℝ → ℝ → ℝ := fun x y ↦ E x y * Real.exp (-E x y)
    let h₂ : ℝ → ℝ := fun y ↦
      ((1 / 2 : ℝ) + K * y + (a ^ 2 / K) / y) * Real.exp (-(K * y + (a ^ 2 / K) / y))
    have hgx_eq (y x : ℝ) :
        g₂ x y = Real.exp (-(K * y + (a ^ 2 / K) / y)) *
          ((K / y) * ((x - B / A) ^ 2 * Real.exp (-(K / y) * (x - B / A) ^ 2)) +
            (K * y + (a ^ 2 / K) / y) * Real.exp (-(K / y) * (x - B / A) ^ 2)) := by
      dsimp only [g₂, E]; rw [neg_add, Real.exp_add]; ring
    have hu₂ (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) : (u ^ 2)⁻¹ * h₂ (u ^ 2 / K) = Real.exp (-2 * a) *
        (((1 / 2 : ℝ) + 2 * a) * ((u ^ 2)⁻¹ * Real.exp (-(u - a / u) ^ 2)) +
          (u ^ 2)⁻¹ * ((u - a / u) ^ 2 * Real.exp (-(u - a / u) ^ 2))) := by
      dsimp only [h₂]; have hp := hpoly_u u hu
      have hp2 : (1 / 2 : ℝ) + K * (u ^ 2 / K) + (a ^ 2 / K) / (u ^ 2 / K) =
          (1 / 2 : ℝ) + 2 * a + (u - a / u) ^ 2 := by linarith
      rw [hp, neg_add, Real.exp_add, hp2]; ring
    have hu_int1 : IntegrableOn (fun u : ℝ ↦
        ((1 / 2 : ℝ) + 2 * a) * ((u ^ 2)⁻¹ * Real.exp (-(u - a / u) ^ 2))) (Set.Ioi (0 : ℝ)) :=
      hcs1.1.const_mul _
    have hres := uhp_quad_eval
      (f := fun z : ℍ ↦
        (c * upperHalfPlaneMomentMap z β) * Real.exp (-c * upperHalfPlaneMomentMap z β))
      (g := g₂) (h := h₂) hK (fun z ↦ by dsimp only [g₂]; rw [neg_mul, hE z])
      (((continuous_const.mul
        (contMDiff_upperHalfPlaneMomentMap β).continuous).mul hcont_exp).aestronglyMeasurable)
      (fun _ hy _ ↦ by dsimp only [g₂, E]; exact mul_nonneg (by positivity) (Real.exp_pos _).le)
      (fun y hy ↦ by
        have hb : 0 < K / y := div_pos hK hy
        exact ((((integrable_sq_mul_exp_neg_mul_sq hb).comp_sub_right (B / A)).const_mul
          (K / y) |>.add (((integrable_exp_neg_mul_sq hb).comp_sub_right (B / A)).const_mul
            (K * y + (a ^ 2 / K) / y))).const_mul _).congr
          (Filter.Eventually.of_forall fun x ↦ (hgx_eq y x).symm))
      (fun y hy ↦ by
        have hb : 0 < K / y := div_pos hK hy
        have i1 := ((integrable_sq_mul_exp_neg_mul_sq hb).comp_sub_right (B / A)).const_mul (K / y)
        have i2 := ((integrable_exp_neg_mul_sq hb).comp_sub_right (B / A)).const_mul
          (K * y + (a ^ 2 / K) / y)
        have h0 : ∫ x : ℝ, g₂ x y = Real.exp (-(K * y + (a ^ 2 / K) / y)) *
            ((K / y) * (∫ x : ℝ, (x - B / A) ^ 2 * Real.exp (-(K / y) * (x - B / A) ^ 2)) +
              (K * y + (a ^ 2 / K) / y) * (∫ x : ℝ, Real.exp (-(K / y) * (x - B / A) ^ 2))) := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2,
            ← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hgx_eq y x)
        rw [h0,
          integral_sub_right_eq_self (f := fun x ↦ x ^ 2 * Real.exp (-(K / y) * x ^ 2)) (B / A),
          integral_sub_right_eq_self (f := fun x ↦ Real.exp (-(K / y) * x ^ 2)) (B / A),
          integral_sq_mul_exp_neg_mul_sq hb, integral_gaussian, hsqrt_div y hy]
        dsimp only [h₂]; field_simp [hb.ne']; ring)
      (IntegrableOn.congr_fun ((hu_int1.add hcs2.1).const_mul (Real.exp (-2 * a)))
        (fun u hu ↦ (hu₂ u hu).symm) measurableSet_Ioi)
    refine ⟨hres.1, ?_⟩
    rw [hres.2, setIntegral_congr_fun measurableSet_Ioi hu₂, integral_const_mul,
      integral_add hu_int1 hcs2.1, integral_const_mul, hcs1.2, hcs2.2, hgauss1, hgauss2]
    change 2 * Real.sqrt Real.pi * (Real.exp (-2 * a) * ((1 / 2 + 2 * a) *
        (1 / (2 * a) * Real.sqrt Real.pi) + 1 / (2 * a) * (Real.sqrt Real.pi / 2))) =
      Real.pi * Real.exp (-2 * c * Real.sqrt q) / (c * Real.sqrt q) * (2 * c * Real.sqrt q + 1)
    dsimp only [a]; field_simp [hc.ne', (Real.sqrt_pos.mpr hq).ne']
    rw [Real.sq_sqrt Real.pi_pos.le]; ring

/-- Integrability of `z ↦ exp(-c ⟨J(z), β⟩)` on `(ℍ, dx dy / y²)` for `c > 0`, `β ∈ Ω₋`. -/
theorem integrable_exp_neg_scaled_momentMap {c : ℝ} (hc : 0 < c) {β : sl2R}
    (hβ : β ∈ koszulLowerCone) :
    Integrable (fun z : ℍ ↦ Real.exp (-c * upperHalfPlaneMomentMap z β)) volume :=
  (exp_and_moment_eval hc hβ).1.1

/-- Exact closed-form evaluation of `scaledPartitionFn c β` on `koszulLowerCone`. -/
theorem scaledPartitionFn_eq {c : ℝ} (hc : 0 < c) {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    scaledPartitionFn c β =
      Real.pi * Real.exp (-2 * c * Real.sqrt (sl2ConeQuad β)) /
        (c * Real.sqrt (sl2ConeQuad β)) :=
  (exp_and_moment_eval hc hβ).1.2

theorem scaledPartitionFn_pos {c : ℝ} (hc : 0 < c) {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    0 < scaledPartitionFn c β := by
  rw [scaledPartitionFn_eq hc hβ]; have hq : 0 < sl2ConeQuad β := lowerCone_quad_pos hβ; positivity

/-- Exact unscaled partition function `∫_ℍ exp(-⟨J(z), β⟩) dλ(z) = π e^{-2 √q} / √q` on `Ω₋`. -/
theorem partitionFn_eq {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    partitionFn β = Real.pi * Real.exp (-2 * Real.sqrt (sl2ConeQuad β)) /
      Real.sqrt (sl2ConeQuad β) := by
  simpa [partitionFn_apply] using scaledPartitionFn_eq one_pos hβ

theorem partitionFn_pos {β : sl2R} (hβ : β ∈ koszulLowerCone) : 0 < partitionFn β :=
  scaledPartitionFn_pos one_pos hβ

/-- `-log (partitionFn β) = partitionKoszulPotential β` on `koszulLowerCone`. -/
theorem neg_log_partitionFn {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    -Real.log (partitionFn β) = partitionKoszulPotential β := by
  have hq : 0 < sl2ConeQuad β := lowerCone_quad_pos hβ
  have hsq : 0 < Real.sqrt (sl2ConeQuad β) := Real.sqrt_pos.mpr hq
  rw [partitionFn_eq hβ, partitionKoszulPotential_apply,
    Real.log_div (mul_pos Real.pi_pos (Real.exp_pos _)).ne' hsq.ne',
    Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_sqrt hq.le]; ring

/-- Exact half-scaled partition function `χ(β) = 2π e^{-√q} / √q` on `Ω₋` (`tho1`). -/
theorem halfPartitionFn_eq {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    halfPartitionFn β = 2 * Real.pi * Real.exp (-Real.sqrt (sl2ConeQuad β)) /
      Real.sqrt (sl2ConeQuad β) := by
  rw [halfPartitionFn_apply, scaledPartitionFn_eq (by norm_num : (0 : ℝ) < 1 / 2) hβ,
    show -2 * (1 / 2 : ℝ) * Real.sqrt (sl2ConeQuad β) = -Real.sqrt (sl2ConeQuad β) by ring]
  field_simp [(Real.sqrt_pos.mpr (lowerCone_quad_pos hβ)).ne']

theorem halfPartitionFn_pos {β : sl2R} (hβ : β ∈ koszulLowerCone) : 0 < halfPartitionFn β :=
  scaledPartitionFn_pos (by norm_num) hβ

/-- `-log (halfPartitionFn β) = koszulPotential 0 β` on `koszulLowerCone` (`tho1` at `C = 0`). -/
theorem neg_log_halfPartitionFn {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    -Real.log (halfPartitionFn β) = koszulPotential 0 β := by
  have hq : 0 < sl2ConeQuad β := lowerCone_quad_pos hβ
  have hsq : 0 < Real.sqrt (sl2ConeQuad β) := Real.sqrt_pos.mpr hq
  have h2pi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  rw [halfPartitionFn_eq hβ, koszulPotential_apply,
    Real.log_div (mul_pos h2pi (Real.exp_pos _)).ne' hsq.ne',
    Real.log_mul h2pi.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_sqrt hq.le]; ring

/-- `SL(2, ℝ)`-invariance of `scaledPartitionFn`, `partitionFn`, and `halfPartitionFn`. -/
theorem scaledPartitionFn_sl2Adjoint (g : SL(2, ℝ)) {c : ℝ} (hc : 0 < c) {β : sl2R}
    (hβ : β ∈ koszulLowerCone) :
    scaledPartitionFn c (sl2Adjoint g β) = scaledPartitionFn c β := by
  rw [scaledPartitionFn_eq hc (sl2Adjoint_mem_koszulLowerCone g hβ), scaledPartitionFn_eq hc hβ,
    sl2ConeQuad_sl2Adjoint]
theorem partitionFn_sl2Adjoint (g : SL(2, ℝ)) {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    partitionFn (sl2Adjoint g β) = partitionFn β :=
  scaledPartitionFn_sl2Adjoint g one_pos hβ
theorem halfPartitionFn_sl2Adjoint (g : SL(2, ℝ)) {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    halfPartitionFn (sl2Adjoint g β) = halfPartitionFn β :=
  scaledPartitionFn_sl2Adjoint g (by norm_num) hβ

/-! ### 4. Covariant Gibbs densities and Equation (5) erratum disproof -/

/-- Unscaled covariant Gibbs density `p(β, z) = exp(-⟨J(z), β⟩) / partitionFn β` on `ℍ`. -/
def gibbsDensity (β : sl2R) (z : ℍ) : ℝ :=
  Real.exp (-upperHalfPlaneMomentMap z β) / partitionFn β
theorem gibbsDensity_def :
    gibbsDensity = fun β z ↦ Real.exp (-upperHalfPlaneMomentMap z β) / partitionFn β := (rfl)
@[simp] theorem gibbsDensity_apply (β : sl2R) (z : ℍ) :
    gibbsDensity β z = Real.exp (-upperHalfPlaneMomentMap z β) / partitionFn β := (rfl)

/-- Half-scaled covariant Gibbs density `exp(-(1/2) ⟨J(z), β⟩) / halfPartitionFn β` on `ℍ`. -/
def halfGibbsDensity (β : sl2R) (z : ℍ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z β) / halfPartitionFn β
theorem halfGibbsDensity_def :
    halfGibbsDensity =
      fun β z ↦ Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z β) / halfPartitionFn β := (rfl)
@[simp] theorem halfGibbsDensity_apply (β : sl2R) (z : ℍ) :
    halfGibbsDensity β z =
      Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z β) / halfPartitionFn β := (rfl)

theorem gibbsDensity_pos {β : sl2R} (hβ : β ∈ koszulLowerCone) (z : ℍ) :
    0 < gibbsDensity β z := div_pos (Real.exp_pos _) (partitionFn_pos hβ)
theorem halfGibbsDensity_pos {β : sl2R} (hβ : β ∈ koszulLowerCone) (z : ℍ) :
    0 < halfGibbsDensity β z := div_pos (Real.exp_pos _) (halfPartitionFn_pos hβ)
theorem integrable_gibbsDensity {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    Integrable (gibbsDensity β) volume :=
  ((integrable_exp_neg_scaled_momentMap one_pos hβ).div_const (partitionFn β)).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [gibbsDensity_apply])
theorem integrable_halfGibbsDensity {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    Integrable (halfGibbsDensity β) volume :=
  (integrable_exp_neg_scaled_momentMap (by norm_num) hβ).div_const (halfPartitionFn β)
theorem integral_gibbsDensity {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    ∫ z : ℍ, gibbsDensity β z = 1 := by
  have h1 : ∫ z : ℍ, gibbsDensity β z = partitionFn β / partitionFn β := by
    simp only [gibbsDensity_apply, integral_div, partitionFn_apply, scaledPartitionFn_apply,
      neg_one_mul]
  rw [h1, div_self (partitionFn_pos hβ).ne']
theorem integral_halfGibbsDensity {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    ∫ z : ℍ, halfGibbsDensity β z = 1 := by
  have h1 : ∫ z : ℍ, halfGibbsDensity β z = halfPartitionFn β / halfPartitionFn β := by
    simp only [halfGibbsDensity_apply, integral_div, halfPartitionFn_apply, scaledPartitionFn_apply]
  rw [h1, div_self (halfPartitionFn_pos hβ).ne']

/-- Repaired closed-form Gibbs density in terms of `Q ∈ koszulDualLowerCone` and `Θ⁻¹(Q)`. -/
theorem halfGibbsDensity_of_koszulLegendreInv {Q : Dual ℝ sl2R} (hQ : Q ∈ koszulDualLowerCone)
    (z : ℍ) :
    halfGibbsDensity (koszulLegendreInv Q) z =
      (Real.sqrt (sl2ConeQuad (koszulLegendreInv Q)) *
          Real.exp (Q (koszulLegendreInv Q) - 1) / (2 * Real.pi)) *
        Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z (koszulLegendreInv Q)) := by
  set β := koszulLegendreInv Q
  have hβ : β ∈ koszulLowerCone := koszulLegendreInv_mem_koszulLowerCone hQ
  have hQβ : Q β = Real.sqrt (sl2ConeQuad β) + 1 := by
    rw [← koszulLegendreMap_koszulLegendreInv (dualLowerCone_mem_dualCone hQ)]
    exact koszulLegendreMap_self_apply (lowerCone_mem_cone hβ)
  rw [halfGibbsDensity_apply, halfPartitionFn_eq hβ, hQβ,
    show Real.sqrt (sl2ConeQuad β) + 1 - 1 = Real.sqrt (sl2ConeQuad β) by ring, Real.exp_neg]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (lowerCone_quad_pos hβ)).ne',
    (Real.exp_pos _).ne']

/-- Repaired closed-form unscaled Gibbs density in terms of `Q ∈ trueKoszulDualLowerCone`. -/
theorem gibbsDensity_of_partitionKoszulLegendreInv {Q : Dual ℝ sl2R}
    (hQ : Q ∈ trueKoszulDualLowerCone) (z : ℍ) :
    gibbsDensity (partitionKoszulLegendreInv Q) z =
      (Real.sqrt (sl2ConeQuad (partitionKoszulLegendreInv Q)) *
          Real.exp (Q (partitionKoszulLegendreInv Q) - 1) / Real.pi) *
        Real.exp (-upperHalfPlaneMomentMap z (partitionKoszulLegendreInv Q)) := by
  set β := partitionKoszulLegendreInv Q
  have hβ : β ∈ koszulLowerCone := partitionKoszulLegendreInv_mem_koszulLowerCone hQ
  have hQβ : Q β = 2 * Real.sqrt (sl2ConeQuad β) + 1 := by
    rw [← partitionKoszulLegendreMap_partitionKoszulLegendreInv hQ]
    exact partitionKoszulLegendreMap_self_apply (lowerCone_mem_cone hβ)
  rw [gibbsDensity_apply, partitionFn_eq hβ, hQβ,
    show 2 * Real.sqrt (sl2ConeQuad β) + 1 - 1 = 2 * Real.sqrt (sl2ConeQuad β) by ring,
    show -2 * Real.sqrt (sl2ConeQuad β) = -(2 * Real.sqrt (sl2ConeQuad β)) by ring]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (lowerCone_quad_pos hβ)).ne',
    (Real.exp_pos _).ne']
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Printed Equation (5) formula for the Gibbs density (`Manuscript1.tex:780`). -/
def paperClaimedGibbsDensity (Q : Dual ℝ sl2R) (z : ℍ) : ℝ :=
  (Real.exp (Q (koszulLegendreInv Q)) /
      (2 * Real.pi * Real.sqrt (sl2ConeQuad (koszulLegendreInv Q)))) *
    Real.exp (-upperHalfPlaneMomentMap z (koszulLegendreInv Q))
theorem paperClaimedGibbsDensity_def : paperClaimedGibbsDensity = fun Q z ↦
    (Real.exp (Q (koszulLegendreInv Q)) /
        (2 * Real.pi * Real.sqrt (sl2ConeQuad (koszulLegendreInv Q)))) *
      Real.exp (-upperHalfPlaneMomentMap z (koszulLegendreInv Q)) := (rfl)
@[simp] theorem paperClaimedGibbsDensity_apply (Q : Dual ℝ sl2R) (z : ℍ) :
    paperClaimedGibbsDensity Q z =
      (Real.exp (Q (koszulLegendreInv Q)) /
          (2 * Real.pi * Real.sqrt (sl2ConeQuad (koszulLegendreInv Q)))) *
        Real.exp (-upperHalfPlaneMomentMap z (koszulLegendreInv Q)) := (rfl)

/-- Half-exponent variant of the printed Equation (5) formula (`Manuscript1.tex:780`). -/
def paperClaimedHalfGibbsDensity (Q : Dual ℝ sl2R) (z : ℍ) : ℝ :=
  (Real.exp (Q (koszulLegendreInv Q)) /
      (2 * Real.pi * Real.sqrt (sl2ConeQuad (koszulLegendreInv Q)))) *
    Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z (koszulLegendreInv Q))
theorem paperClaimedHalfGibbsDensity_def : paperClaimedHalfGibbsDensity = fun Q z ↦
    (Real.exp (Q (koszulLegendreInv Q)) /
        (2 * Real.pi * Real.sqrt (sl2ConeQuad (koszulLegendreInv Q)))) *
      Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z (koszulLegendreInv Q)) := (rfl)
@[simp] theorem paperClaimedHalfGibbsDensity_apply (Q : Dual ℝ sl2R) (z : ℍ) :
    paperClaimedHalfGibbsDensity Q z =
      (Real.exp (Q (koszulLegendreInv Q)) /
          (2 * Real.pi * Real.sqrt (sl2ConeQuad (koszulLegendreInv Q)))) *
        Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z (koszulLegendreInv Q)) := (rfl)

/-- Exact total integral of `paperClaimedGibbsDensity (Θ β)` on `koszulLowerCone`. -/
theorem integral_paperClaimedGibbsDensity {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    ∫ z : ℍ, paperClaimedGibbsDensity (koszulLegendreMap β) z =
      Real.exp (1 - Real.sqrt (sl2ConeQuad β)) / (2 * sl2ConeQuad β) := by
  have hq : 0 < sl2ConeQuad β := lowerCone_quad_pos hβ
  have hpart : ∫ z : ℍ, Real.exp (-upperHalfPlaneMomentMap z β) = partitionFn β := by
    simp [partitionFn_apply, scaledPartitionFn_apply]
  simp only [paperClaimedGibbsDensity_apply,
    koszulLegendreInv_koszulLegendreMap (lowerCone_mem_cone hβ), integral_const_mul,
    koszulLegendreMap_self_apply (lowerCone_mem_cone hβ), hpart, partitionFn_eq hβ]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hq).ne', hq.ne']
  rw [← Real.exp_add, show Real.sqrt (sl2ConeQuad β) + 1 + -(Real.sqrt (sl2ConeQuad β) * 2) =
    1 - Real.sqrt (sl2ConeQuad β) by ring, Real.sq_sqrt hq.le, mul_comm]

/-- Exact total integral of `paperClaimedHalfGibbsDensity (Θ β)` on `koszulLowerCone`. -/
theorem integral_paperClaimedHalfGibbsDensity {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    ∫ z : ℍ, paperClaimedHalfGibbsDensity (koszulLegendreMap β) z =
      Real.exp 1 / sl2ConeQuad β := by
  have hq : 0 < sl2ConeQuad β := lowerCone_quad_pos hβ
  have hpart : ∫ z : ℍ, Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z β) =
      halfPartitionFn β := by simp [halfPartitionFn_apply, scaledPartitionFn_apply]
  simp only [paperClaimedHalfGibbsDensity_apply,
    koszulLegendreInv_koszulLegendreMap (lowerCone_mem_cone hβ), integral_const_mul,
    koszulLegendreMap_self_apply (lowerCone_mem_cone hβ), hpart, halfPartitionFn_eq hβ]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hq).ne', hq.ne']
  rw [← Real.exp_add, show Real.sqrt (sl2ConeQuad β) + 1 + -Real.sqrt (sl2ConeQuad β) = 1 by ring,
    Real.sq_sqrt hq.le, mul_comm]

private theorem sl2CoordEquiv_basis_zero (j : Fin 3) :
    sl2CoordEquiv (sl2BasisVec 0) j = if (0 : Fin 3) = j then 1 else 0 := by
  rw [sl2CoordEquiv_apply, slTracePairing_sl2BasisVec_sl2DualBasisVec]
private theorem sl2ConeQuad_neg_two_basis_zero : sl2ConeQuad ((-2 : ℝ) • sl2BasisVec 0) = 4 := by
  rw [sl2ConeQuad_smul, sl2ConeQuad_apply, sl2CoordEquiv_basis_zero, sl2CoordEquiv_basis_zero,
    sl2CoordEquiv_basis_zero]; norm_num
private theorem neg_two_smul_basis_zero_mem_lowerCone :
    ((-2 : ℝ) • sl2BasisVec 0) ∈ koszulLowerCone := by
  rw [mem_koszulLowerCone_iff, sl2ConeQuad_neg_two_basis_zero, map_smul, Pi.smul_apply,
    smul_eq_mul, sl2CoordEquiv_basis_zero]; norm_num

/-- Erratum #2 disproof of Eq. (5) (`Manuscript1.tex:780`): `paperClaimedGibbsDensity` fails to
integrate to `1` at `Q = Θ(-2 α₁) ∈ koszulDualLowerCone`. -/
theorem integral_paperClaimedGibbsDensity_ne_one :
    ∃ Q ∈ koszulDualLowerCone, ∫ z : ℍ, paperClaimedGibbsDensity Q z ≠ 1 := by
  let β : sl2R := (-2 : ℝ) • sl2BasisVec 0
  have hβ : β ∈ koszulLowerCone := neg_two_smul_basis_zero_mem_lowerCone
  refine ⟨koszulLegendreMap β, koszulLegendreMap_mem_koszulDualLowerCone hβ, ?_⟩
  rw [integral_paperClaimedGibbsDensity hβ, sl2ConeQuad_neg_two_basis_zero,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- Erratum #2 disproof of the half-exponent variant of Eq. (5) (`Manuscript1.tex:780`). -/
theorem integral_paperClaimedHalfGibbsDensity_ne_one :
    ∃ Q ∈ koszulDualLowerCone, ∫ z : ℍ, paperClaimedHalfGibbsDensity Q z ≠ 1 := by
  let β : sl2R := (-2 : ℝ) • sl2BasisVec 0
  have hβ : β ∈ koszulLowerCone := neg_two_smul_basis_zero_mem_lowerCone
  refine ⟨koszulLegendreMap β, koszulLegendreMap_mem_koszulDualLowerCone hβ, ?_⟩
  rw [integral_paperClaimedHalfGibbsDensity hβ, sl2ConeQuad_neg_two_basis_zero]
  linarith [lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)]

/-! ### 5. Mean momentum expectation, Shannon entropy, and headline theorem -/

/-- Integrability of `z ↦ (c ⟨J(z), β⟩) exp(-c ⟨J(z), β⟩)` on `ℍ` for `c > 0`, `β ∈ Ω₋`. -/
theorem integrable_scaled_momentMap_mul_exp {c : ℝ} (hc : 0 < c) {β : sl2R}
    (hβ : β ∈ koszulLowerCone) :
    Integrable (fun z : ℍ ↦
      (c * upperHalfPlaneMomentMap z β) * Real.exp (-c * upperHalfPlaneMomentMap z β)) volume :=
  (exp_and_moment_eval hc hβ).2.1

/-- Exact moment integral `∫_ℍ (c ⟨J(z), β⟩) exp(-c ⟨J(z), β⟩) dλ = χ_c(β) (2 c √q + 1)`. -/
theorem integral_scaled_momentMap_mul_exp {c : ℝ} (hc : 0 < c) {β : sl2R}
    (hβ : β ∈ koszulLowerCone) :
    ∫ z : ℍ, (c * upperHalfPlaneMomentMap z β) * Real.exp (-c * upperHalfPlaneMomentMap z β) =
      scaledPartitionFn c β * (2 * c * Real.sqrt (sl2ConeQuad β) + 1) := by
  rw [(exp_and_moment_eval hc hβ).2.2, scaledPartitionFn_eq hc hβ]

/-- Mean momentum expectation under `gibbsDensity β`: `𝔼[⟨J, β⟩] = ⟨Θ_part(β), β⟩ = 2 √q + 1`. -/
theorem integral_momentMap_mul_gibbsDensity {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    ∫ z : ℍ, upperHalfPlaneMomentMap z β * gibbsDensity β z =
      partitionKoszulLegendreMap β β := by
  have heq : ∫ z : ℍ, upperHalfPlaneMomentMap z β * gibbsDensity β z =
      (∫ z : ℍ, (1 * upperHalfPlaneMomentMap z β) *
        Real.exp (-1 * upperHalfPlaneMomentMap z β)) / partitionFn β := by
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [gibbsDensity_apply, mul_div_assoc])
  rw [heq, integral_scaled_momentMap_mul_exp one_pos hβ, ← partitionFn_apply,
    mul_div_cancel_left₀ _ (partitionFn_pos hβ).ne',
    partitionKoszulLegendreMap_self_apply (lowerCone_mem_cone hβ)]; ring

/-- Mean half-momentum expectation under `halfGibbsDensity β`: `𝔼[(1/2) ⟨J, β⟩] = ⟨Θ(β), β⟩`. -/
theorem integral_half_momentMap_mul_halfGibbsDensity {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    ∫ z : ℍ, ((1 / 2 : ℝ) * upperHalfPlaneMomentMap z β) * halfGibbsDensity β z =
      koszulLegendreMap β β := by
  have heq : ∫ z : ℍ, ((1 / 2 : ℝ) * upperHalfPlaneMomentMap z β) * halfGibbsDensity β z =
      (∫ z : ℍ, ((1 / 2 : ℝ) * upperHalfPlaneMomentMap z β) *
        Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z β)) / halfPartitionFn β := by
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [halfGibbsDensity_apply, mul_div_assoc])
  rw [heq, integral_scaled_momentMap_mul_exp (by norm_num : (0 : ℝ) < 1 / 2) hβ,
    ← halfPartitionFn_apply, mul_div_cancel_left₀ _ (halfPartitionFn_pos hβ).ne',
    koszulLegendreMap_self_apply (lowerCone_mem_cone hβ)]; ring

/-- Differential Shannon entropy `S(p) = -∫_ℍ p(z) log p(z) dλ(z)` on the Poincaré half-plane. -/
def shannonEntropy (p : ℍ → ℝ) : ℝ := -∫ z : ℍ, p z * Real.log (p z)
theorem shannonEntropy_def : shannonEntropy = fun p ↦ -∫ z : ℍ, p z * Real.log (p z) := (rfl)
@[simp] theorem shannonEntropy_apply (p : ℍ → ℝ) :
    shannonEntropy p = -∫ z : ℍ, p z * Real.log (p z) := (rfl)

private theorem shannonEntropy_scaled_gibbs {c : ℝ} (hc : 0 < c) {β : sl2R}
    (hβ : β ∈ koszulLowerCone) :
    shannonEntropy (fun z ↦ Real.exp (-c * upperHalfPlaneMomentMap z β) / scaledPartitionFn c β) =
      1 + Real.log (Real.pi / c) - (1 / 2 : ℝ) * Real.log (sl2ConeQuad β) := by
  set Z := scaledPartitionFn c β; have hZ : 0 < Z := scaledPartitionFn_pos hc hβ
  let p : ℍ → ℝ := fun z ↦ Real.exp (-c * upperHalfPlaneMomentMap z β) / Z
  have h1 : Integrable (fun z : ℍ ↦ -((c * upperHalfPlaneMomentMap z β) *
      Real.exp (-c * upperHalfPlaneMomentMap z β) / Z)) volume :=
    ((integrable_scaled_momentMap_mul_exp hc hβ).div_const Z).neg
  have h2 : Integrable (fun z : ℍ ↦ Real.log Z * p z) volume :=
    ((integrable_exp_neg_scaled_momentMap hc hβ).div_const Z).const_mul (Real.log Z)
  have hint_eq : ∫ z : ℍ, p z * Real.log (p z) =
      -(∫ z : ℍ, (c * upperHalfPlaneMomentMap z β) *
          Real.exp (-c * upperHalfPlaneMomentMap z β) / Z) -
        Real.log Z * ∫ z : ℍ, p z := by
    rw [← integral_const_mul, ← integral_neg, ← integral_sub h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [p]; rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring)
  have hp_int : ∫ z : ℍ, p z = 1 := by
    dsimp only [p]; rw [integral_div, ← scaledPartitionFn_apply, div_self hZ.ne']
  have hm_int : ∫ z : ℍ, (c * upperHalfPlaneMomentMap z β) *
      Real.exp (-c * upperHalfPlaneMomentMap z β) / Z = 2 * c * Real.sqrt (sl2ConeQuad β) + 1 := by
    rw [integral_div, integral_scaled_momentMap_mul_exp hc hβ, mul_div_cancel_left₀ _ hZ.ne']
  have hq : 0 < sl2ConeQuad β := lowerCone_quad_pos hβ
  have hsq : 0 < Real.sqrt (sl2ConeQuad β) := Real.sqrt_pos.mpr hq
  have hlogZ : Real.log Z = Real.log (Real.pi / c) - 2 * c * Real.sqrt (sl2ConeQuad β) -
      (1 / 2 : ℝ) * Real.log (sl2ConeQuad β) := by
    dsimp only [Z]
    rw [scaledPartitionFn_eq hc hβ,
      Real.log_div (mul_pos Real.pi_pos (Real.exp_pos _)).ne' (mul_pos hc hsq).ne',
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',
      Real.log_mul hc.ne' hsq.ne', Real.log_exp, Real.log_sqrt hq.le,
      Real.log_div Real.pi_pos.ne' hc.ne']; ring
  rw [shannonEntropy_apply, hint_eq, hp_int, hm_int, hlogZ]; ring

/-- Closed-form Shannon entropy of `halfGibbsDensity β`: `1 + log(2π) - (1/2) log q`. -/
theorem shannonEntropy_halfGibbsDensity_eq_log {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    shannonEntropy (halfGibbsDensity β) =
      1 + Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log (sl2ConeQuad β) := by
  have h := shannonEntropy_scaled_gibbs (by norm_num : (0 : ℝ) < 1 / 2) hβ
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at h
  have heq : (fun z : ℍ ↦ Real.exp (-(1 / 2 : ℝ) * upperHalfPlaneMomentMap z β) /
      scaledPartitionFn (1 / 2) β) = halfGibbsDensity β :=
    funext fun _ ↦ by simp [halfGibbsDensity_apply, halfPartitionFn_apply]
  rwa [heq] at h

/-- Shannon entropy of `halfGibbsDensity β` equals `Φ*(Θ(β))`. -/
theorem shannonEntropy_halfGibbsDensity {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    shannonEntropy (halfGibbsDensity β) = koszulConjugatePotential 0 (koszulLegendreMap β) := by
  rw [shannonEntropy_halfGibbsDensity_eq_log hβ, koszulConjugatePotential_apply,
    koszulLegendreInv_koszulLegendreMap (lowerCone_mem_cone hβ),
    koszulLegendreMap_self_apply (lowerCone_mem_cone hβ), koszulPotential_apply]; ring

/-- Closed-form Shannon entropy of `gibbsDensity β`: `1 + log π - (1/2) log q`. -/
theorem shannonEntropy_gibbsDensity {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    shannonEntropy (gibbsDensity β) =
      1 + Real.log Real.pi - (1 / 2 : ℝ) * Real.log (sl2ConeQuad β) := by
  have h := shannonEntropy_scaled_gibbs one_pos hβ
  have heq : (fun z : ℍ ↦ Real.exp (-1 * upperHalfPlaneMomentMap z β) / scaledPartitionFn 1 β) =
      gibbsDensity β := funext fun _ ↦ by simp [gibbsDensity_apply, partitionFn_apply]
  rw [heq, div_one] at h; exact h

/-- Erratum #3 disproof (`Manuscript1.tex:854`): `S(p_β) ≠ 1 - Φ(β)` at `β = -α₁ ∈ Ω₋`. -/
theorem shannonEntropy_halfGibbsDensity_ne_one_sub_koszulPotential :
    shannonEntropy (halfGibbsDensity (-sl2BasisVec 0)) ≠
      1 - koszulPotential 0 (-sl2BasisVec 0) := by
  have hβ : -sl2BasisVec 0 ∈ koszulLowerCone := neg_sl2BasisVec_zero_mem_koszulLowerCone
  rw [shannonEntropy_halfGibbsDensity_eq_log hβ, koszulPotential_apply]
  have hq : sl2ConeQuad (-sl2BasisVec 0) = 1 := by
    rw [sl2ConeQuad_neg, sl2ConeQuad_apply, sl2CoordEquiv_basis_zero, sl2CoordEquiv_basis_zero,
      sl2CoordEquiv_basis_zero]; norm_num
  rw [hq]; norm_num

/-- Headline theorem combining the repaired Section 3 (`\label{tho1}`) Gibbs thermodynamics on
`koszulLowerCone`: exact partition functions, `SL(2, ℝ)`-invariance, normalized covariant Gibbs
densities, mean momentum expectations, and Shannon entropies. -/
theorem koszul_gibbs_thermodynamics {β : sl2R} (hβ : β ∈ koszulLowerCone) :
    halfPartitionFn β = 2 * Real.pi * Real.exp (-Real.sqrt (sl2ConeQuad β)) /
        Real.sqrt (sl2ConeQuad β) ∧
      -Real.log (halfPartitionFn β) = koszulPotential 0 β ∧
      partitionFn β = Real.pi * Real.exp (-2 * Real.sqrt (sl2ConeQuad β)) /
        Real.sqrt (sl2ConeQuad β) ∧
      -Real.log (partitionFn β) = partitionKoszulPotential β ∧
      (∀ g : SL(2, ℝ), halfPartitionFn (sl2Adjoint g β) = halfPartitionFn β) ∧
      (∫ z : ℍ, halfGibbsDensity β z = 1) ∧
      (∫ z : ℍ, gibbsDensity β z = 1) ∧
      (∫ z : ℍ, ((1 / 2 : ℝ) * upperHalfPlaneMomentMap z β) * halfGibbsDensity β z =
        koszulLegendreMap β β) ∧
      (∫ z : ℍ, upperHalfPlaneMomentMap z β * gibbsDensity β z =
        partitionKoszulLegendreMap β β) ∧
      shannonEntropy (halfGibbsDensity β) = koszulConjugatePotential 0 (koszulLegendreMap β) ∧
      shannonEntropy (gibbsDensity β) =
        1 + Real.log Real.pi - (1 / 2 : ℝ) * Real.log (sl2ConeQuad β) :=
  ⟨halfPartitionFn_eq hβ, neg_log_halfPartitionFn hβ, partitionFn_eq hβ, neg_log_partitionFn hβ,
    fun g ↦ halfPartitionFn_sl2Adjoint g hβ, integral_halfGibbsDensity hβ,
    integral_gibbsDensity hβ, integral_half_momentMap_mul_halfGibbsDensity hβ,
    integral_momentMap_mul_gibbsDensity hβ, shannonEntropy_halfGibbsDensity hβ,
    shannonEntropy_gibbsDensity hβ⟩

end Papers.arxiv_2609_30976
end
end
