module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harris K. Armeniakos, Petros S. Bithas,
   Athanasios G. Kanatas, Harpreet S. Dhillon, "Joint Communication and Sensing in Aerial
   Corridors: A Novel Stochastic Geometry Framework", arXiv:2610.01359 (v1),
   https://arxiv.org/abs/2610.01359. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Density
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2610_01359.Defs

import PaperLib.MeasureTheory.Integral.SphericalCoordinates
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Density

/-!
# Corridor Cylinder Geometry, Spherical Coordinates, and Uniform Point Selection

This module proves the cylinder volume formula, establishes the 3D physics spherical
change-of-variables formulas for `sphToCart`, derives Lemma 1 and Appendix A (joint spherical PDF
on `corridorCylinder L R`, its total integral `1`, and `HasLaw`/`HasPDF` for spherical coordinates),
and proves exchangeability and independence of a uniformly chosen tracked UE and the remaining
`n` UEs from an i.i.d. 3D binomial point process of `n + 1` points, verified under standard Lean
axioms.

## Source correspondence

* Sec. II.A (`main_v2.tex:163`): `volume_corridorCylinder`, `volume_corridorCylinder_pos`,
  `volume_corridorCylinder_ne_top`, `isProbabilityMeasure_corridorUniformMeasure`,
  `ae_mem_corridorCylinder`, `ae_ne_zero_corridorUniformMeasure`,
  `ae_sphCoords_mem_corridorUniformMeasure`.
* Sec. II.D.1 (`main_v2.tex:195`): `trackedPoint`, `remainingPoints`,
  `hasLaw_tracked_and_remaining_pi`, `iIndepFun_tracked_and_remaining`, `hasLaw_trackedPoint`,
  `hasLaw_remainingPoints`, `indepFun_trackedPoint_remainingPoints`,
  `tracked_and_remaining_of_uniform`.
* Sec. III Lemma 1 & App. A (`main_v2.tex:221-225, 347-356`): `lintegral_eq_sphToCart`,
  `integral_eq_sphToCart`, `corridorUniform_lintegral_eq_spherical`,
  `corridorUniform_integral_eq_spherical`, `corridorUniform_integral_eq_spherical_raw`,
  `integral_corridorSphericalPDF_eq_one`, `integral_corridorSphericalPDF_raw_eq_one`,
  `corridorSphericalLaw`, `hasLaw_sphCoords_corridorUniform`, `hasPDF_sphCoords_corridorUniform`.

## Formalization Notes

* `r_max(θ, φ)` (`main_v2.tex:225`) has zero denominators on a null set of angles;
  `corridorUniform_integral_eq_spherical` uses the guarded bound `cylinderMaxRadius`, and
  `corridorUniform_integral_eq_spherical_raw` and `integral_corridorSphericalPDF_raw_eq_one`
  recover the exact raw expression `cylinderMaxRadiusRaw` via a.e. equality.
-/

public section

namespace Papers.arxiv_2610_01359

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Corridor Cylinder Volume & Uniform Probability Measure -/

private def cylinderSplitEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private lemma measurePreserving_cylinderSplitEquiv :
    MeasurePreserving cylinderSplitEquiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      volume volume := by
    have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
    change MeasurePreserving (Prod.map id (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) volume volume
    rw [Measure.volume_eq_prod]
    exact hp
  exact h3.comp (h2.comp h1)

private lemma cylinderSplitEquiv_preimage (L : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    cylinderSplitEquiv ⁻¹'
        (Set.Icc (-L / 2) (L / 2) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) =
      corridorCylinder L R := by
  ext w
  rw [Set.mem_preimage, Set.mem_prod, mem_corridorCylinder_iff, Metric.mem_closedBall,
    dist_zero_right]
  have hfst : (cylinderSplitEquiv w).1 = w 0 := rfl
  have hsnd : ‖(cylinderSplitEquiv w).2‖ ^ 2 = w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  rw [hfst, ← sq_le_sq₀ (norm_nonneg _) hR, hsnd]

/-- Volume of the finite corridor cylinder `C(L, R)` equals `ENNReal.ofReal (π R² L)`. -/
theorem volume_corridorCylinder {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    volume (corridorCylinder L R) = ENNReal.ofReal (corridorVolume L R) := by
  have hs : MeasurableSet
      (Set.Icc (-L / 2) (L / 2) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    measurableSet_Icc.prod measurableSet_closedBall
  rw [← cylinderSplitEquiv_preimage L hR,
    measurePreserving_cylinderSplitEquiv.measure_preimage hs.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    EuclideanSpace.volume_closedBall_fin_two]
  have hsub : L / 2 - -L / 2 = L := by ring
  rw [hsub, sq, ← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (mul_nonneg hR hR),
    ← ENNReal.ofReal_mul hL, corridorVolume_def]
  congr 1; ring

/-- For positive `L` and `R`, the corridor cylinder has strictly positive volume. -/
theorem volume_corridorCylinder_pos {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    0 < volume (corridorCylinder L R) := by
  rw [volume_corridorCylinder hL.le hR.le]
  exact ENNReal.ofReal_pos.mpr (corridorVolume_pos hL hR)

/-- The corridor cylinder has finite volume for all `L` and `R`. -/
theorem volume_corridorCylinder_ne_top (L R : ℝ) : volume (corridorCylinder L R) ≠ ⊤ :=
  (isCompact_corridorCylinder L R).measure_lt_top.ne

/-- For positive `L` and `R`, `corridorUniformMeasure L R` is a probability measure. -/
theorem isProbabilityMeasure_corridorUniformMeasure {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    IsProbabilityMeasure (corridorUniformMeasure L R) := by
  rw [corridorUniformMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (volume_corridorCylinder_pos hL hR).ne' (volume_corridorCylinder_ne_top L R)

/-- Almost every point under `corridorUniformMeasure L R` lies in `corridorCylinder L R`. -/
theorem ae_mem_corridorCylinder (L R : ℝ) :
    ∀ᵐ w ∂corridorUniformMeasure L R, w ∈ corridorCylinder L R := by
  rw [corridorUniformMeasure_def]
  exact ProbabilityTheory.ae_cond_mem (measurableSet_corridorCylinder L R)

private lemma volume_coord_eq_zero_euclid (j : Fin 3) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) {w | w j = 0} = 0 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have he : {w : EuclideanSpace ℝ (Fin 3) | w j = 0} = e ⁻¹' {x : Fin 3 → ℝ | x j = 0} := by
    ext w; rfl
  have hm : MeasurableSet ({x : Fin 3 → ℝ | x j = 0}) :=
    (measurableSet_singleton 0).preimage (measurable_pi_apply j)
  rw [he, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
    hm.nullMeasurableSet]
  have hpi : ({x : Fin 3 → ℝ | x j = 0}) =
      Set.univ.pi (Function.update (fun _ : Fin 3 ↦ (Set.univ : Set ℝ)) j {0}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hij : i = j
      · subst hij; simpa using h
      · simp [hij]
    · intro h; simpa using h j
  rw [hpi]
  change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- Almost every point under `corridorUniformMeasure L R` is nonzero. -/
theorem ae_ne_zero_corridorUniformMeasure (L R : ℝ) :
    ∀ᵐ w ∂corridorUniformMeasure L R, w ≠ 0 := by
  have hac : corridorUniformMeasure L R ≪ volume := by
    rw [corridorUniformMeasure_def]; exact ProbabilityTheory.cond_absolutelyContinuous
  have h0 : volume ({0} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := measure_singleton 0
  exact ae_iff.mpr (by simpa using hac h0)

/-- Almost surely under `corridorUniformMeasure L R`, the spherical coordinates lie in the
interior domain where `cylinderMaxRadius` agrees with `cylinderMaxRadiusRaw`. -/
theorem ae_sphCoords_mem_corridorUniformMeasure {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    ∀ᵐ w ∂corridorUniformMeasure L R,
      sphPolar w ∈ Set.Ioo 0 Real.pi ∧
        sphAzimuth w ∈ Set.Ioo (-Real.pi) Real.pi ∧
        0 < sphRadius w ∧
        sphRadius w ≤ cylinderMaxRadius L R (sphPolar w) (sphAzimuth w) ∧
        Real.sin (sphPolar w) * Real.cos (sphAzimuth w) ≠ 0 ∧
        (Real.sin (sphPolar w) * Real.cos (sphAzimuth w)) ^ 2 < 1 := by
  have hac : corridorUniformMeasure L R ≪ volume := by
    rw [corridorUniformMeasure_def]; exact ProbabilityTheory.cond_absolutelyContinuous
  have hw0 : ∀ᵐ w ∂corridorUniformMeasure L R, w 0 ≠ 0 :=
    ae_iff.mpr (by simpa using hac (volume_coord_eq_zero_euclid 0))
  have hw1 : ∀ᵐ w ∂corridorUniformMeasure L R, w 1 ≠ 0 :=
    ae_iff.mpr (by simpa using hac (volume_coord_eq_zero_euclid 1))
  filter_upwards [ae_mem_corridorCylinder L R, hw0, hw1] with w hwmem hw0' hw1'
  have hpol : sphPolar w ∈ Set.Ioo 0 Real.pi := sphPolar_mem_Ioo (Or.inl hw0')
  have hazi : sphAzimuth w ∈ Set.Ioo (-Real.pi) Real.pi := sphAzimuth_mem_Ioo (Or.inl hw1')
  have hwne : w ≠ 0 := fun h ↦ hw0' (by simp [h])
  have hrad : 0 < sphRadius w := by rw [sphRadius_def]; exact norm_pos_iff.mpr hwne
  have hinv := sphToCart_inverse w
  have hmem_cart : sphToCart (sphRadius w) (sphPolar w) (sphAzimuth w) ∈ corridorCylinder L R := by
    simpa [hinv] using hwmem
  have hrle : sphRadius w ≤ cylinderMaxRadius L R (sphPolar w) (sphAzimuth w) :=
    (sphToCart_mem_corridorCylinder_iff hL.le hR.le hrad.le (sphPolar w) (sphAzimuth w)).mp
      hmem_cart
  have hw0_eq : w 0 = sphRadius w * (Real.sin (sphPolar w) * Real.cos (sphAzimuth w)) := by
    calc w 0 = (sphToCart (sphRadius w) (sphPolar w) (sphAzimuth w)) 0 := by rw [hinv]
      _ = sphRadius w * Real.sin (sphPolar w) * Real.cos (sphAzimuth w) := sphToCart_zero _ _ _
      _ = sphRadius w * (Real.sin (sphPolar w) * Real.cos (sphAzimuth w)) := by ring
  have hsc0 : Real.sin (sphPolar w) * Real.cos (sphAzimuth w) ≠ 0 := by
    intro hzero; apply hw0'; rw [hw0_eq, hzero, mul_zero]
  have hw12_eq : w 1 ^ 2 + w 2 ^ 2 =
      sphRadius w ^ 2 * (1 - (Real.sin (sphPolar w) * Real.cos (sphAzimuth w)) ^ 2) := by
    have h1 : w 1 = sphRadius w * Real.sin (sphPolar w) * Real.sin (sphAzimuth w) := by
      conv_lhs => rw [← hinv]
      exact sphToCart_one _ _ _
    have h2 : w 2 = sphRadius w * Real.cos (sphPolar w) := by
      conv_lhs => rw [← hinv]
      exact sphToCart_two _ _ _
    rw [h1, h2]
    have hs1 : Real.sin (sphAzimuth w) ^ 2 = 1 - Real.cos (sphAzimuth w) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (sphAzimuth w)]
    have hs2 : Real.cos (sphPolar w) ^ 2 = 1 - Real.sin (sphPolar w) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (sphPolar w)]
    calc (sphRadius w * Real.sin (sphPolar w) * Real.sin (sphAzimuth w)) ^ 2 +
          (sphRadius w * Real.cos (sphPolar w)) ^ 2
        = sphRadius w ^ 2 *
            (Real.sin (sphPolar w) ^ 2 * (1 - Real.cos (sphAzimuth w) ^ 2) +
              (1 - Real.sin (sphPolar w) ^ 2)) := by
          rw [← hs1, ← hs2]; ring
      _ = sphRadius w ^ 2 * (1 - (Real.sin (sphPolar w) * Real.cos (sphAzimuth w)) ^ 2) := by
          ring
  have hw12_pos : 0 < w 1 ^ 2 + w 2 ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hw1') (sq_nonneg _)
  have hsub_pos : 0 < 1 - (Real.sin (sphPolar w) * Real.cos (sphAzimuth w)) ^ 2 := by
    rw [hw12_eq] at hw12_pos
    exact pos_of_mul_pos_right hw12_pos (sq_nonneg _)
  exact ⟨hpol, hazi, hrad, hrle, hsc0, by linarith⟩

/-! ### 2. 3D Physics Spherical Change of Variables -/

private def coordPerm : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2 ![v 1, v 2, v 0]
  invFun v := WithLp.toLp 2 ![v 2, v 0, v 1]
  left_inv v := by ext j; fin_cases j <;> rfl
  right_inv v := by ext j; fin_cases j <;> rfl
  map_add' x y := by ext j; fin_cases j <;> simp
  map_smul' c x := by ext j; fin_cases j <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    congr 1
    change x 1 ^ 2 + x 2 ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring

private lemma coordPerm_sphericalCoord (r : ℝ) (ω : Fin 2 → ℝ) :
    coordPerm (sphericalCoord 3 r ω) = sphToCart r (ω 0) (ω 1) := by
  have h0 : sphericalDir 3 ω 0 = Real.cos (ω 0) := sphericalDir_zero (d := 3) (by omega) ω
  have h1 : sphericalDir 3 ω 1 = Real.sin (ω 0) * Real.cos (ω 1) := by
    have hlt : (1 : Fin 3).1 + 1 < 3 := by decide
    rw [sphericalDir_apply_of_lt ω (j := 1) hlt]
    have hidx : (⟨(1 : Fin 3).1, by omega⟩ : Fin 2) = 1 := rfl
    have hIio : Finset.Iio (1 : Fin 2) = {0} := by ext i; fin_cases i <;> decide
    rw [hidx, hIio, Finset.prod_singleton]
  have h2 : sphericalDir 3 ω 2 = Real.sin (ω 0) * Real.sin (ω 1) := by
    have hlast : (2 : Fin 3) = ⟨3 - 1, by omega⟩ := rfl
    rw [hlast, sphericalDir_apply_last (d := 3) (by omega) ω, Fin.prod_univ_two]
  ext j
  fin_cases j
  · change (sphericalCoord 3 r ω) 1 = sphToCart r (ω 0) (ω 1) 0
    simp only [sphericalCoord_apply, h1, sphToCart_zero]; ring
  · change (sphericalCoord 3 r ω) 2 = sphToCart r (ω 0) (ω 1) 1
    simp only [sphericalCoord_apply, h2, sphToCart_one]; ring
  · change (sphericalCoord 3 r ω) 0 = sphToCart r (ω 0) (ω 1) 2
    simp only [sphericalCoord_apply, h0, sphToCart_two]

private lemma sphericalJacobian_three (ω : Fin 2 → ℝ) :
    sphericalJacobian 3 ω = Real.sin (ω 0) := by
  rw [sphericalJacobian_def, Fin.prod_univ_one]; simp

private def boxPairEquiv : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ))

private lemma measurePreserving_boxPairEquiv : MeasurePreserving boxPairEquiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0)
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ))
      volume volume := by
    have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
    change MeasurePreserving (Prod.map id (MeasurableEquiv.funUnique (Fin 1) ℝ)) volume volume
    rw [Measure.volume_eq_prod]
    exact hp
  exact h2.comp h1

private lemma boxPairEquiv_preimage :
    boxPairEquiv ⁻¹' (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) = sphericalBox 3 := by
  ext ω
  rw [Set.mem_preimage, Set.mem_prod, mem_sphericalBox, Fin.forall_fin_two]
  have he : boxPairEquiv ω = (ω 0, ω 1) := rfl
  rw [he]
  have h0 : (0 : Fin 2).1 + 1 < 3 - 1 := by decide
  have h1 : ¬ ((1 : Fin 2).1 + 1 < 3 - 1) := by decide
  simp only [h0, h1, ↓reduceIte]

private lemma sphToCart_periodic_azimuth (r θ φ : ℝ) :
    sphToCart r θ (φ + 2 * Real.pi) = sphToCart r θ φ := by
  ext j; fin_cases j <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma lintegral_Icc_two_pi_eq_Icc_neg_pi_pi (g : ℝ → ℝ≥0∞)
    (hper : ∀ φ, g (φ + 2 * Real.pi) = g φ) :
    ∫⁻ φ in Set.Icc 0 (2 * Real.pi), g φ = ∫⁻ φ in Set.Icc (-Real.pi) Real.pi, g φ := by
  rw [Measure.restrict_congr_set
      (Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)).symm,
    Measure.restrict_congr_set
      (Ioc_ae_eq_Icc (μ := volume) (a := -Real.pi) (b := Real.pi)).symm]
  have hsplit1 : Set.Ioc (0 : ℝ) (2 * Real.pi) =
      Set.Ioc 0 Real.pi ∪ Set.Ioc Real.pi (2 * Real.pi) :=
    (Set.Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
  have hsplit2 : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) Real.pi_pos.le).symm
  rw [hsplit1, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
    hsplit2, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
  congr 1
  let t : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (2 * Real.pi)
  have ht_mp : MeasurePreserving t volume volume :=
    measurePreserving_add_right volume (2 * Real.pi)
  have hpre : t ⁻¹' Set.Ioc Real.pi (2 * Real.pi) = Set.Ioc (-Real.pi) 0 := by
    ext φ; simp only [t, Set.mem_preimage, MeasurableEquiv.coe_addRight, Set.mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith
  have h1 := ht_mp.setLIntegral_comp_preimage_emb t.measurableEmbedding g
    (Set.Ioc Real.pi (2 * Real.pi))
  rw [hpre] at h1
  rw [← h1]
  refine setLIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
  exact hper φ

/-- Lebesgue (`lintegral`) spherical change-of-variables formula in physics coordinates `(r, θ, φ)`
for `sphToCart`. -/
theorem lintegral_eq_sphToCart (f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ w, f w =
      ∫⁻ θ in Set.Icc 0 Real.pi,
        ∫⁻ φ in Set.Icc (-Real.pi) Real.pi,
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ 2 * Real.sin θ) * f (sphToCart r θ φ) := by
  have hperm_mp : MeasurePreserving coordPerm volume volume := coordPerm.measurePreserving
  have hl1 : ∫⁻ w, f w = ∫⁻ x, (f ∘ coordPerm) x :=
    (hperm_mp.lintegral_comp_emb coordPerm.toHomeomorph.measurableEmbedding f).symm
  rw [hl1, lintegral_eq_spherical (d := 3) (by omega) _ (hf.comp coordPerm.continuous.measurable)]
  simp only [Function.comp_apply]
  have heq_box :
      (∫⁻ ω in sphericalBox 3,
        ENNReal.ofReal (sphericalJacobian 3 ω) *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) *
            f (coordPerm (sphericalCoord 3 r ω))) =
      ∫⁻ θ in Set.Icc 0 Real.pi, ∫⁻ φ in Set.Icc 0 (2 * Real.pi),
        ENNReal.ofReal (Real.sin θ) *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (sphToCart r θ φ) := by
    let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (Real.sin p.1) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (sphToCart r p.1 p.2)
    have hH : Measurable H := by
      have hmeas_inner : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
          ENNReal.ofReal (q.2 ^ 2) * f (sphToCart q.2 q.1.1 q.1.2)) :=
        (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).mul
          (hf.comp (measurable_sphToCart.comp (measurable_snd.prodMk
            ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))))
      exact (ENNReal.measurable_ofReal.comp
        (Real.continuous_sin.measurable.comp measurable_fst)).mul
        (hmeas_inner.lintegral_prod_right')
    have hpre := measurePreserving_boxPairEquiv.setLIntegral_comp_preimage_emb
      boxPairEquiv.measurableEmbedding H (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi))
    rw [boxPairEquiv_preimage] at hpre
    have hbox_congr :
        (∫⁻ ω in sphericalBox 3,
          ENNReal.ofReal (sphericalJacobian 3 ω) *
            ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) *
              f (coordPerm (sphericalCoord 3 r ω))) =
        ∫⁻ ω in sphericalBox 3, H (boxPairEquiv ω) := by
      refine setLIntegral_congr_fun (measurableSet_sphericalBox 3) fun ω _ ↦ ?_
      simp only [H, sphericalJacobian_three, coordPerm_sphericalCoord]
      rfl
    rw [hbox_congr, hpre, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod H hH.aemeasurable]
  rw [heq_box]
  refine setLIntegral_congr_fun measurableSet_Icc fun θ hθ ↦ ?_
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hshift :
      (∫⁻ φ in Set.Icc 0 (2 * Real.pi),
        ENNReal.ofReal (Real.sin θ) *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (sphToCart r θ φ)) =
      ∫⁻ φ in Set.Icc (-Real.pi) Real.pi,
        ENNReal.ofReal (Real.sin θ) *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (sphToCart r θ φ) := by
    refine lintegral_Icc_two_pi_eq_Icc_neg_pi_pi _ fun φ ↦ ?_
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [sphToCart_periodic_azimuth]
  rw [hshift]
  refine setLIntegral_congr_fun measurableSet_Icc fun φ _ ↦ ?_
  have hmeas_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2) * f (sphToCart r θ φ)) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul
      (hf.comp (measurable_sphToCart.comp
        (measurable_id.prodMk (measurable_const.prodMk measurable_const))))
  rw [← lintegral_const_mul _ hmeas_r]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hsin_nn, mul_comm (Real.sin θ) (r ^ 2)]

private def sphProdBaseMeasure : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Set.Icc 0 Real.pi)).prod
    ((volume.restrict (Set.Icc (-Real.pi) Real.pi)).prod (volume.restrict (Set.Ioi (0 : ℝ))))

private def sphProdWeight (p : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (p.2.2 ^ 2 * Real.sin p.1)

private def sphProdMeasure : Measure (ℝ × ℝ × ℝ) :=
  sphProdBaseMeasure.withDensity sphProdWeight

private lemma measurable_sphProdWeight : Measurable sphProdWeight :=
  ENNReal.measurable_ofReal.comp (((measurable_snd.comp measurable_snd).pow_const 2).mul
    (Real.continuous_sin.measurable.comp measurable_fst))

private lemma map_sphToCart_sphProdMeasure :
    Measure.map (fun p : ℝ × ℝ × ℝ ↦ sphToCart p.2.2 p.1 p.2.1) sphProdMeasure = volume := by
  have hmeas_map : Measurable (fun p : ℝ × ℝ × ℝ ↦ sphToCart p.2.2 p.1 p.2.1) :=
    measurable_sphToCart.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  ext s hs
  rw [Measure.map_apply hmeas_map hs, sphProdMeasure,
    withDensity_apply _ (hmeas_map hs), ← lintegral_indicator (hmeas_map hs)]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_one.indicator hs
  have hprod_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦
      sphProdWeight p * g (sphToCart p.2.2 p.1 p.2.1)) :=
    measurable_sphProdWeight.mul (hg.comp hmeas_map)
  have h1 :
      (∫⁻ p, ((fun p : ℝ × ℝ × ℝ ↦ sphToCart p.2.2 p.1 p.2.1) ⁻¹' s).indicator sphProdWeight p
        ∂sphProdBaseMeasure) =
      ∫⁻ p, sphProdWeight p * g (sphToCart p.2.2 p.1 p.2.1) ∂sphProdBaseMeasure := by
    refine lintegral_congr fun p ↦ ?_
    by_cases hmem : sphToCart p.2.2 p.1 p.2.1 ∈ s <;> simp [g, hmem]
  rw [h1, sphProdBaseMeasure, lintegral_prod _ hprod_meas.aemeasurable]
  have h2 :
      (∫⁻ θ in Set.Icc 0 Real.pi,
        ∫⁻ q : ℝ × ℝ, sphProdWeight (θ, q) * g (sphToCart q.2 θ q.1)
          ∂((volume.restrict (Set.Icc (-Real.pi) Real.pi)).prod
            (volume.restrict (Set.Ioi (0 : ℝ))))) =
      ∫⁻ θ in Set.Icc 0 Real.pi,
        ∫⁻ φ in Set.Icc (-Real.pi) Real.pi,
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ 2 * Real.sin θ) * g (sphToCart r θ φ) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
    have hq_meas : Measurable (fun q : ℝ × ℝ ↦
        sphProdWeight (θ, q) * g (sphToCart q.2 θ q.1)) :=
      hprod_meas.comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod _ hq_meas.aemeasurable
  rw [h2, ← lintegral_eq_sphToCart g hg, lintegral_indicator_one hs]

/-- Bochner spherical change-of-variables formula in physics coordinates `(r, θ, φ)` for
`sphToCart`. -/
theorem integral_eq_sphToCart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Integrable f) :
    ∫ w, f w =
      ∫ θ in Set.Icc 0 Real.pi,
        ∫ φ in Set.Icc (-Real.pi) Real.pi,
          ∫ r in Set.Ioi (0 : ℝ), (r ^ 2 * Real.sin θ) • f (sphToCart r θ φ) := by
  have hmeas_map : Measurable (fun p : ℝ × ℝ × ℝ ↦ sphToCart p.2.2 p.1 p.2.1) :=
    measurable_sphToCart.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hmap := map_sphToCart_sphProdMeasure
  have hf_map_ae : AEStronglyMeasurable f
      (Measure.map (fun p : ℝ × ℝ × ℝ ↦ sphToCart p.2.2 p.1 p.2.1) sphProdMeasure) := by
    rw [hmap]; exact hf.aestronglyMeasurable
  have hf_map : Integrable (fun p : ℝ × ℝ × ℝ ↦ f (sphToCart p.2.2 p.1 p.2.1))
      sphProdMeasure :=
    (integrable_map_measure hf_map_ae hmeas_map.aemeasurable).mp (by rwa [hmap])
  have hae_dom : ∀ᵐ p : ℝ × ℝ × ℝ ∂sphProdBaseMeasure,
      p.1 ∈ Set.Icc 0 Real.pi ∧ p.2.1 ∈ Set.Icc (-Real.pi) Real.pi ∧
        p.2.2 ∈ Set.Ioi (0 : ℝ) := by
    have hs : MeasurableSet
        (Set.Icc 0 Real.pi ×ˢ (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ))) :=
      measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ioi)
    have hmem : ∀ᵐ p : ℝ × ℝ × ℝ ∂sphProdBaseMeasure,
        p ∈ Set.Icc 0 Real.pi ×ˢ (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ)) := by
      rw [sphProdBaseMeasure, Measure.prod_restrict, Measure.prod_restrict]
      exact ae_restrict_mem hs
    filter_upwards [hmem] with p hp
    exact ⟨hp.1, hp.2.1, hp.2.2⟩
  have hf_prod : Integrable (fun p : ℝ × ℝ × ℝ ↦
      (p.2.2 ^ 2 * Real.sin p.1) • f (sphToCart p.2.2 p.1 p.2.1)) sphProdBaseMeasure := by
    refine ((integrable_withDensity_iff_integrable_smul' measurable_sphProdWeight
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hf_map).congr ?_
    filter_upwards [hae_dom] with p hp
    simp only [sphProdWeight]
    rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc hp.1))]
  have hint_eq :
      ∫ w, f w =
        ∫ p : ℝ × ℝ × ℝ, (p.2.2 ^ 2 * Real.sin p.1) • f (sphToCart p.2.2 p.1 p.2.1)
          ∂sphProdBaseMeasure := by
    calc ∫ w, f w
        = ∫ p : ℝ × ℝ × ℝ, f (sphToCart p.2.2 p.1 p.2.1) ∂sphProdMeasure := by
            have h := integral_map hmeas_map.aemeasurable hf_map_ae; rwa [hmap] at h
      _ = ∫ p : ℝ × ℝ × ℝ, (sphProdWeight p).toReal • f (sphToCart p.2.2 p.1 p.2.1)
            ∂sphProdBaseMeasure :=
            integral_withDensity_eq_integral_toReal_smul measurable_sphProdWeight
              (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _
      _ = ∫ p : ℝ × ℝ × ℝ, (p.2.2 ^ 2 * Real.sin p.1) • f (sphToCart p.2.2 p.1 p.2.1)
            ∂sphProdBaseMeasure := by
            refine integral_congr_ae ?_
            filter_upwards [hae_dom] with p hp
            simp only [sphProdWeight]
            rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc hp.1))]
  rw [hint_eq, sphProdBaseMeasure, integral_prod _ hf_prod]
  refine integral_congr_ae ?_
  filter_upwards [hf_prod.prod_right_ae] with θ hθint
  exact integral_prod _ hθint

/-! ### 3. Lemma 1 & Appendix A: Joint Spherical PDF on the Corridor Cylinder -/

/-- Lebesgue spherical integral formula under the uniform spatial law `corridorUniformMeasure L R`.
-/
theorem corridorUniform_lintegral_eq_spherical {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ w, f w ∂corridorUniformMeasure L R =
      ∫⁻ θ in Set.Icc 0 Real.pi,
        ∫⁻ φ in Set.Icc (-Real.pi) Real.pi,
          ∫⁻ r in Set.Icc 0 (cylinderMaxRadius L R θ φ),
            ENNReal.ofReal (corridorSphericalPDF L R r θ φ) * f (sphToCart r θ φ) := by
  have hV : 0 < corridorVolume L R := corridorVolume_pos hL hR
  rw [corridorUniformMeasure_def, ProbabilityTheory.cond, lintegral_smul_measure,
    volume_corridorCylinder hL.le hR.le, ← ENNReal.ofReal_inv_of_pos hV,
    ← lintegral_indicator (measurableSet_corridorCylinder L R),
    lintegral_eq_sphToCart _ (hf.indicator (measurableSet_corridorCylinder L R))]
  have hmeas_θ : Measurable (fun θ : ℝ ↦
      ∫⁻ φ in Set.Icc (-Real.pi) Real.pi,
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ 2 * Real.sin θ) *
            (corridorCylinder L R).indicator f (sphToCart r θ φ)) := by
    refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.sin p.1) *
        (corridorCylinder L R).indicator f (sphToCart r p.1 p.2)) ?_
    refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (q.2 ^ 2 * Real.sin q.1.1) *
        (corridorCylinder L R).indicator f (sphToCart q.2 q.1.1 q.1.2)) ?_
    exact (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const 2).mul
      (Real.continuous_sin.measurable.comp (measurable_fst.comp measurable_fst)))).mul
      ((hf.indicator (measurableSet_corridorCylinder L R)).comp
        (measurable_sphToCart.comp (measurable_snd.prodMk
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))))
  rw [smul_eq_mul, ← lintegral_const_mul _ hmeas_θ]
  refine setLIntegral_congr_fun measurableSet_Icc fun θ hθ ↦ ?_
  have hmeas_φ : Measurable (fun φ : ℝ ↦
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 2 * Real.sin θ) *
          (corridorCylinder L R).indicator f (sphToCart r θ φ)) := by
    refine Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ ↦
      ENNReal.ofReal (q.2 ^ 2 * Real.sin θ) *
        (corridorCylinder L R).indicator f (sphToCart q.2 θ q.1)) ?_
    exact (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const 2).mul
      measurable_const)).mul ((hf.indicator (measurableSet_corridorCylinder L R)).comp
        (measurable_sphToCart.comp
          (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))))
  rw [← lintegral_const_mul _ hmeas_φ]
  refine setLIntegral_congr_fun measurableSet_Icc fun φ _ ↦ ?_
  have hmeas_r : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (r ^ 2 * Real.sin θ) *
        (corridorCylinder L R).indicator f (sphToCart r θ φ)) :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).mul measurable_const)).mul
      ((hf.indicator (measurableSet_corridorCylinder L R)).comp
        (measurable_sphToCart.comp
          (measurable_id.prodMk (measurable_const.prodMk measurable_const))))
  rw [← lintegral_const_mul _ hmeas_r]
  have hind_eq :
      (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (corridorVolume L R)⁻¹ *
          (ENNReal.ofReal (r ^ 2 * Real.sin θ) *
            (corridorCylinder L R).indicator f (sphToCart r θ φ))) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        (Set.Iic (cylinderMaxRadius L R θ φ)).indicator
          (fun r ↦ ENNReal.ofReal (corridorSphericalPDF L R r θ φ) * f (sphToCart r θ φ)) r := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hmem : sphToCart r θ φ ∈ corridorCylinder L R ↔ r ≤ cylinderMaxRadius L R θ φ :=
      sphToCart_mem_corridorCylinder_iff hL.le hR.le hr.le θ φ
    by_cases hrle : r ≤ cylinderMaxRadius L R θ φ
    · have hmc : sphToCart r θ φ ∈ corridorCylinder L R := hmem.mpr hrle
      rw [Set.indicator_of_mem hmc, Set.indicator_of_mem hrle, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hV.le), corridorSphericalPDF_def, div_eq_inv_mul]
    · have hnmc : sphToCart r θ φ ∉ corridorCylinder L R := fun h ↦ hrle (hmem.mp h)
      rw [Set.indicator_of_notMem hnmc, Set.indicator_of_notMem hrle, mul_zero, mul_zero]
  rw [hind_eq, setLIntegral_indicator measurableSet_Iic]
  have hinter : Set.Iic (cylinderMaxRadius L R θ φ) ∩ Set.Ioi (0 : ℝ) =
      Set.Ioc 0 (cylinderMaxRadius L R θ φ) := by
    ext r; simp [Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc, and_comm]
  rw [hinter, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Bochner spherical integral formula under the uniform spatial law `corridorUniformMeasure L R`.
-/
theorem corridorUniform_integral_eq_spherical {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Integrable f (corridorUniformMeasure L R)) :
    ∫ w, f w ∂corridorUniformMeasure L R =
      ∫ θ in Set.Icc 0 Real.pi,
        ∫ φ in Set.Icc (-Real.pi) Real.pi,
          ∫ r in Set.Icc 0 (cylinderMaxRadius L R θ φ),
            corridorSphericalPDF L R r θ φ • f (sphToCart r θ φ) := by
  have hV : 0 < corridorVolume L R := corridorVolume_pos hL hR
  have hvol_pos : (ENNReal.ofReal (corridorVolume L R))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hvol_top : (ENNReal.ofReal (corridorVolume L R))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hV).ne'
  rw [corridorUniformMeasure_def, ProbabilityTheory.cond,
    volume_corridorCylinder hL.le hR.le] at hf ⊢
  have hf_on : IntegrableOn f (corridorCylinder L R) volume :=
    (integrable_smul_measure hvol_pos hvol_top).mp hf
  have hf_ind : Integrable ((corridorCylinder L R).indicator f) volume :=
    (integrable_indicator_iff (measurableSet_corridorCylinder L R)).mpr hf_on
  rw [integral_smul_measure, ← ENNReal.ofReal_inv_of_pos hV,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hV.le),
    ← integral_indicator (measurableSet_corridorCylinder L R),
    integral_eq_sphToCart hf_ind]
  simp_rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Icc fun φ _ ↦ ?_
  have hind_eq :
      (∫ r in Set.Ioi (0 : ℝ), (corridorVolume L R)⁻¹ •
        ((r ^ 2 * Real.sin θ) • (corridorCylinder L R).indicator f (sphToCart r θ φ))) =
      ∫ r in Set.Ioi (0 : ℝ),
        (Set.Iic (cylinderMaxRadius L R θ φ)).indicator
          (fun r ↦ corridorSphericalPDF L R r θ φ • f (sphToCart r θ φ)) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hmem : sphToCart r θ φ ∈ corridorCylinder L R ↔ r ≤ cylinderMaxRadius L R θ φ :=
      sphToCart_mem_corridorCylinder_iff hL.le hR.le hr.le θ φ
    by_cases hrle : r ≤ cylinderMaxRadius L R θ φ
    · have hmc : sphToCart r θ φ ∈ corridorCylinder L R := hmem.mpr hrle
      rw [Set.indicator_of_mem hmc, Set.indicator_of_mem hrle, smul_smul,
        corridorSphericalPDF_def, div_eq_inv_mul]
    · have hnmc : sphToCart r θ φ ∉ corridorCylinder L R := fun h ↦ hrle (hmem.mp h)
      rw [Set.indicator_of_notMem hnmc, Set.indicator_of_notMem hrle, smul_zero, smul_zero]
  rw [hind_eq, setIntegral_indicator measurableSet_Iic]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iic (cylinderMaxRadius L R θ φ) =
      Set.Ioc 0 (cylinderMaxRadius L R θ φ) := by
    ext r; simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
  rw [hinter, ← integral_Icc_eq_integral_Ioc]

private lemma ae_cylinderMaxRadius_eq_raw (L R : ℝ) :
    ∀ᵐ θ ∂volume.restrict (Set.Icc 0 Real.pi),
      ∀ᵐ φ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        cylinderMaxRadius L R θ φ = cylinderMaxRadiusRaw L R θ φ := by
  have hθ_null : (volume : Measure ℝ) {0, Real.pi / 2, Real.pi} = 0 :=
    (Set.Finite.measure_zero (by simp) volume)
  have hφ_null : (volume : Measure ℝ) {-Real.pi / 2, Real.pi / 2} = 0 :=
    (Set.Finite.measure_zero (by simp) volume)
  have hθ_ae : ∀ᵐ θ ∂volume.restrict (Set.Icc 0 Real.pi),
      θ ∈ Set.Icc 0 Real.pi ∧ θ ≠ 0 ∧ θ ≠ Real.pi / 2 ∧ θ ≠ Real.pi := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hθ_set : {θ : ℝ | ¬ θ ∉ ({0, Real.pi / 2, Real.pi} : Set ℝ)} =
        {0, Real.pi / 2, Real.pi} := by
      ext x; simp only [Set.mem_ofPred_eq, not_not]
    have havoid : ∀ᵐ θ : ℝ ∂volume, θ ∉ ({0, Real.pi / 2, Real.pi} : Set ℝ) :=
      ae_iff.mpr (by rwa [hθ_set])
    filter_upwards [havoid] with θ hθ hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hθ
    exact ⟨hmem, hθ.1, hθ.2.1, hθ.2.2⟩
  have hφ_ae : ∀ᵐ φ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      φ ∈ Set.Icc (-Real.pi) Real.pi ∧ φ ≠ -Real.pi / 2 ∧ φ ≠ Real.pi / 2 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hφ_set : {φ : ℝ | ¬ φ ∉ ({-Real.pi / 2, Real.pi / 2} : Set ℝ)} =
        {-Real.pi / 2, Real.pi / 2} := by
      ext x; simp only [Set.mem_ofPred_eq, not_not]
    have havoid : ∀ᵐ φ : ℝ ∂volume, φ ∉ ({-Real.pi / 2, Real.pi / 2} : Set ℝ) :=
      ae_iff.mpr (by rwa [hφ_set])
    filter_upwards [havoid] with φ hφ hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hφ
    exact ⟨hmem, hφ.1, hφ.2⟩
  filter_upwards [hθ_ae] with θ ⟨hθ_mem, hθ0, hθpi2, hθpi⟩
  filter_upwards [hφ_ae] with φ ⟨hφ_mem, hφnpi2, hφpi2⟩
  have hθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ_mem.1 (Ne.symm hθ0))
      (lt_of_le_of_ne hθ_mem.2 hθpi)
  have hθ_lt1 : Real.sin θ < 1 := by
    refine lt_of_le_of_ne (Real.sin_le_one θ) fun hsin1 ↦ hθpi2 ?_
    have hsin_sq : Real.sin θ ^ 2 = 1 := by rw [hsin1, one_pow]
    have hcos_sq : Real.cos θ ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hcos0 : Real.cos θ = 0 := sq_eq_zero_iff.mp hcos_sq
    calc θ = Real.arccos (Real.cos θ) := (Real.arccos_cos hθ_mem.1 hθ_mem.2).symm
      _ = Real.arccos 0 := by rw [hcos0]
      _ = Real.pi / 2 := Real.arccos_zero
  have hφ_cos0 : Real.cos φ ≠ 0 := by
    intro hcos0
    by_cases hnonneg : 0 ≤ φ
    · apply hφpi2
      calc φ = Real.arccos (Real.cos φ) := (Real.arccos_cos hnonneg hφ_mem.2).symm
        _ = Real.arccos 0 := by rw [hcos0]
        _ = Real.pi / 2 := Real.arccos_zero
    · have hneg : 0 ≤ -φ := by linarith
      have hle_pi : -φ ≤ Real.pi := by linarith [hφ_mem.1]
      apply hφnpi2
      have hneg_eq : -φ = Real.pi / 2 := by
        calc -φ = Real.arccos (Real.cos (-φ)) := (Real.arccos_cos hneg hle_pi).symm
          _ = Real.arccos (Real.cos φ) := by rw [Real.cos_neg]
          _ = Real.arccos 0 := by rw [hcos0]
          _ = Real.pi / 2 := Real.arccos_zero
      linarith
  have hsc_ne : Real.sin θ * Real.cos φ ≠ 0 := mul_ne_zero hθ_pos.ne' hφ_cos0
  have hsc_sq : (Real.sin θ * Real.cos φ) ^ 2 < 1 := by
    have hsin_sq : Real.sin θ ^ 2 < 1 := by nlinarith [hθ_pos, hθ_lt1]
    have hcos_sq : Real.cos φ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.sin φ)]
    calc (Real.sin θ * Real.cos φ) ^ 2 = Real.sin θ ^ 2 * Real.cos φ ^ 2 := by ring
      _ ≤ Real.sin θ ^ 2 * 1 := mul_le_mul_of_nonneg_left hcos_sq (sq_nonneg _)
      _ < 1 := by linarith
  exact cylinderMaxRadius_eq_raw hsc_ne hsc_sq

/-- Bochner spherical integral formula under `corridorUniformMeasure L R` using the unguarded
radial upper bound `cylinderMaxRadiusRaw`. -/
theorem corridorUniform_integral_eq_spherical_raw {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Integrable f (corridorUniformMeasure L R)) :
    ∫ w, f w ∂corridorUniformMeasure L R =
      ∫ θ in Set.Icc 0 Real.pi,
        ∫ φ in Set.Icc (-Real.pi) Real.pi,
          ∫ r in Set.Icc 0 (cylinderMaxRadiusRaw L R θ φ),
            corridorSphericalPDF L R r θ φ • f (sphToCart r θ φ) := by
  rw [corridorUniform_integral_eq_spherical hL hR hf]
  refine integral_congr_ae ?_
  filter_upwards [ae_cylinderMaxRadius_eq_raw L R] with θ hθ
  refine integral_congr_ae ?_
  filter_upwards [hθ] with φ hφ
  rw [hφ]

/-- Total integral of the joint spherical PDF over the corridor domain with `cylinderMaxRadius`
equals `1`. -/
theorem integral_corridorSphericalPDF_eq_one {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    (∫ θ in Set.Icc 0 Real.pi,
      ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadius L R θ φ), corridorSphericalPDF L R r θ φ) = 1 := by
  have _ : IsProbabilityMeasure (corridorUniformMeasure L R) :=
    isProbabilityMeasure_corridorUniformMeasure hL hR
  have h := corridorUniform_integral_eq_spherical hL hR
    (integrable_const (1 : ℝ) : Integrable (fun _ ↦ (1 : ℝ)) (corridorUniformMeasure L R))
  simpa using h.symm

/-- Total integral of the joint spherical PDF over the corridor domain with `cylinderMaxRadiusRaw`
equals `1`. -/
theorem integral_corridorSphericalPDF_raw_eq_one {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    (∫ θ in Set.Icc 0 Real.pi,
      ∫ φ in Set.Icc (-Real.pi) Real.pi,
        ∫ r in Set.Icc 0 (cylinderMaxRadiusRaw L R θ φ), corridorSphericalPDF L R r θ φ) = 1 := by
  have _ : IsProbabilityMeasure (corridorUniformMeasure L R) :=
    isProbabilityMeasure_corridorUniformMeasure hL hR
  have h := corridorUniform_integral_eq_spherical_raw hL hR
    (integrable_const (1 : ℝ) : Integrable (fun _ ↦ (1 : ℝ)) (corridorUniformMeasure L R))
  simpa using h.symm

/-- Joint spherical probability law of `(r, θ, φ)` for a uniformly distributed point in the
corridor cylinder `corridorCylinder L R`. -/
def corridorSphericalLaw (L R : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ × ℝ ↦
    if p.2.1 ∈ Set.Icc 0 Real.pi ∧ p.2.2 ∈ Set.Icc (-Real.pi) Real.pi ∧
        p.1 ∈ Set.Icc 0 (cylinderMaxRadius L R p.2.1 p.2.2) then
      ENNReal.ofReal (corridorSphericalPDF L R p.1 p.2.1 p.2.2)
    else 0

theorem corridorSphericalLaw_def (L R : ℝ) :
    corridorSphericalLaw L R =
      volume.withDensity fun p : ℝ × ℝ × ℝ ↦
        if p.2.1 ∈ Set.Icc 0 Real.pi ∧ p.2.2 ∈ Set.Icc (-Real.pi) Real.pi ∧
            p.1 ∈ Set.Icc 0 (cylinderMaxRadius L R p.2.1 p.2.2) then
          ENNReal.ofReal (corridorSphericalPDF L R p.1 p.2.1 p.2.2)
        else 0 := by
  simp only [corridorSphericalLaw]

private lemma measurable_corridorSphericalDensity (L R : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ ↦
      if p.2.1 ∈ Set.Icc 0 Real.pi ∧ p.2.2 ∈ Set.Icc (-Real.pi) Real.pi ∧
          p.1 ∈ Set.Icc 0 (cylinderMaxRadius L R p.2.1 p.2.2) then
        ENNReal.ofReal (corridorSphericalPDF L R p.1 p.2.1 p.2.2)
      else 0) := by
  classical
  have hs1 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ∈ Set.Icc 0 Real.pi} :=
    measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)
  have hs2 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 ∈ Set.Icc (-Real.pi) Real.pi} :=
    measurableSet_Icc.preimage (measurable_snd.comp measurable_snd)
  have hs3 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ∈ Set.Icc 0 (cylinderMaxRadius L R p.2.1 p.2.2)} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst ((measurable_cylinderMaxRadius L R).comp measurable_snd))
  exact Measurable.ite (hs1.inter (hs2.inter hs3))
    (ENNReal.measurable_ofReal.comp (measurable_corridorSphericalPDF L R)) measurable_const

/-- Pushforward law of spherical coordinates `(sphRadius w, sphPolar w, sphAzimuth w)` under
`corridorUniformMeasure L R` equals `corridorSphericalLaw L R`. -/
theorem hasLaw_sphCoords_corridorUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {w : Ω → EuclideanSpace ℝ (Fin 3)}
    (hw : HasLaw w (corridorUniformMeasure L R) P) :
    HasLaw (fun ω ↦ (sphRadius (w ω), sphPolar (w ω), sphAzimuth (w ω)))
      (corridorSphericalLaw L R) P := by
  let coordMap : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ :=
    fun v ↦ (sphRadius v, sphPolar v, sphAzimuth v)
  have hcoord_meas : Measurable coordMap :=
    measurable_sphRadius.prodMk (measurable_sphPolar.prodMk measurable_sphAzimuth)
  have hlaw_id : HasLaw coordMap (corridorSphericalLaw L R) (corridorUniformMeasure L R) := by
    refine ⟨hcoord_meas.aemeasurable, ?_⟩
    ext s hs
    have hind : (coordMap ⁻¹' s).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) =
        fun v ↦ s.indicator 1 (coordMap v) := by
      ext v; by_cases hv : coordMap v ∈ s <;> simp [hv]
    have hf_ind : Measurable (fun v ↦ s.indicator (1 : (ℝ × ℝ × ℝ) → ℝ≥0∞) (coordMap v)) :=
      (measurable_one.indicator hs).comp hcoord_meas
    rw [Measure.map_apply hcoord_meas hs, ← lintegral_indicator_one (hs.preimage hcoord_meas),
      hind, corridorUniform_lintegral_eq_spherical hL hR _ hf_ind]
    have hleft_eq :
        (∫⁻ θ in Set.Icc 0 Real.pi,
          ∫⁻ φ in Set.Icc (-Real.pi) Real.pi,
            ∫⁻ r in Set.Icc 0 (cylinderMaxRadius L R θ φ),
              ENNReal.ofReal (corridorSphericalPDF L R r θ φ) *
                s.indicator 1 (coordMap (sphToCart r θ φ))) =
        ∫⁻ θ in Set.Icc 0 Real.pi,
          ∫⁻ φ in Set.Icc (-Real.pi) Real.pi,
            ∫⁻ r in Set.Icc 0 (cylinderMaxRadius L R θ φ),
              ENNReal.ofReal (corridorSphericalPDF L R r θ φ) * s.indicator 1 (r, θ, φ) := by
      rw [Measure.restrict_congr_set
        (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := Real.pi)).symm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      rw [Measure.restrict_congr_set
        (Ioc_ae_eq_Icc (μ := volume) (a := -Real.pi) (b := Real.pi)).symm]
      refine setLIntegral_congr_fun measurableSet_Ioc fun φ hφ ↦ ?_
      rw [Measure.restrict_congr_set
        (Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := cylinderMaxRadius L R θ φ)).symm]
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hcm : coordMap (sphToCart r θ φ) = (r, θ, φ) := by
        simp only [coordMap, sphRadius_sphToCart hr.1.le,
          sphPolar_sphToCart hr.1 ⟨hθ.1.le, hθ.2.le⟩, sphAzimuth_sphToCart hr.1 hθ hφ]
      rw [hcm]
    rw [hleft_eq, corridorSphericalLaw_def, withDensity_apply _ hs, ← lintegral_indicator hs]
    let d : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
      if p.2.1 ∈ Set.Icc 0 Real.pi ∧ p.2.2 ∈ Set.Icc (-Real.pi) Real.pi ∧
          p.1 ∈ Set.Icc 0 (cylinderMaxRadius L R p.2.1 p.2.2) then
        ENNReal.ofReal (corridorSphericalPDF L R p.1 p.2.1 p.2.2)
      else 0
    have hd_meas : Measurable d := measurable_corridorSphericalDensity L R
    have hprod_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ d p * s.indicator 1 p) :=
      hd_meas.mul (measurable_one.indicator hs)
    have hrhs_ind : (∫⁻ p : ℝ × ℝ × ℝ, s.indicator d p) =
        ∫⁻ p : ℝ × ℝ × ℝ, d p * s.indicator 1 p := by
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : p ∈ s <;> simp [hp]
    have hrhs_eq :
        (∫⁻ p : ℝ × ℝ × ℝ, s.indicator d p) =
        ∫⁻ θ : ℝ, ∫⁻ φ : ℝ, ∫⁻ r : ℝ, d (r, θ, φ) * s.indicator 1 (r, θ, φ) := by
      calc (∫⁻ p : ℝ × ℝ × ℝ, s.indicator d p)
          = ∫⁻ p : ℝ × ℝ × ℝ, d p * s.indicator 1 p := hrhs_ind
        _ = ∫⁻ r : ℝ, ∫⁻ q : ℝ × ℝ, d (r, q) * s.indicator 1 (r, q) := by
            rw [Measure.volume_eq_prod]
            exact lintegral_prod _ hprod_meas.aemeasurable
        _ = ∫⁻ q : ℝ × ℝ, ∫⁻ r : ℝ, d (r, q) * s.indicator 1 (r, q) := by
            rw [Measure.volume_eq_prod]
            exact lintegral_lintegral_swap hprod_meas.aemeasurable
        _ = ∫⁻ θ : ℝ, ∫⁻ φ : ℝ, ∫⁻ r : ℝ, d (r, θ, φ) * s.indicator 1 (r, θ, φ) := by
            rw [Measure.volume_eq_prod]
            have hq : Measurable (fun q : ℝ × ℝ ↦ ∫⁻ r : ℝ, d (r, q) * s.indicator 1 (r, q)) :=
              hprod_meas.lintegral_prod_left'
            exact lintegral_prod _ hq.aemeasurable
    rw [hrhs_eq]
    have hθ_eq :
        (∫⁻ θ : ℝ, ∫⁻ φ : ℝ, ∫⁻ r : ℝ, d (r, θ, φ) * s.indicator 1 (r, θ, φ)) =
        ∫⁻ θ in Set.Icc 0 Real.pi,
          ∫⁻ φ in Set.Icc (-Real.pi) Real.pi,
            ∫⁻ r in Set.Icc 0 (cylinderMaxRadius L R θ φ),
              ENNReal.ofReal (corridorSphericalPDF L R r θ φ) * s.indicator 1 (r, θ, φ) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθ : θ ∈ Set.Icc 0 Real.pi
      · rw [Set.indicator_of_mem hθ, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun φ ↦ ?_
        by_cases hφ : φ ∈ Set.Icc (-Real.pi) Real.pi
        · rw [Set.indicator_of_mem hφ, ← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun r ↦ ?_
          by_cases hr : r ∈ Set.Icc 0 (cylinderMaxRadius L R θ φ)
          · rw [Set.indicator_of_mem hr]
            dsimp only [d]
            rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hθ, hφ, hr⟩ hnot]
          · rw [Set.indicator_of_notMem hr]
            dsimp only [d]
            rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem.2.2 hr, zero_mul]
        · rw [Set.indicator_of_notMem hφ]
          refine (lintegral_eq_zero_iff ?_).mpr ?_
          · exact hprod_meas.comp
              (measurable_id.prodMk (measurable_const.prodMk measurable_const))
          · exact Filter.Eventually.of_forall fun r ↦ by
              dsimp only [d]
              rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem.2.1 hφ, zero_mul]; rfl
      · rw [Set.indicator_of_notMem hθ]
        refine (lintegral_eq_zero_iff ?_).mpr ?_
        · exact (hprod_meas.comp
            (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).lintegral_prod_right'
        · refine Filter.Eventually.of_forall fun φ ↦ (lintegral_eq_zero_iff ?_).mpr ?_
          · exact hprod_meas.comp
              (measurable_id.prodMk (measurable_const.prodMk measurable_const))
          · exact Filter.Eventually.of_forall fun r ↦ by
              dsimp only [d]
              rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem.1 hθ, zero_mul]; rfl
    exact hθ_eq.symm
  exact hlaw_id.comp hw

/-- Spherical coordinates `(sphRadius (w ω), sphPolar (w ω), sphAzimuth (w ω))` of a uniformly
distributed point in `corridorCylinder L R` admit a probability density with respect to Lebesgue
measure on `ℝ × ℝ × ℝ`. -/
theorem hasPDF_sphCoords_corridorUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {w : Ω → EuclideanSpace ℝ (Fin 3)}
    (hw : HasLaw w (corridorUniformMeasure L R) P) :
    HasPDF (fun ω ↦ (sphRadius (w ω), sphPolar (w ω), sphAzimuth (w ω))) P := by
  have hlaw := hasLaw_sphCoords_corridorUniform hL hR hw
  rw [corridorSphericalLaw_def] at hlaw
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_corridorSphericalDensity L R).aemeasurable hlaw

/-! ### 4. Uniform Tracked-UE Selection from 3D BPP -/

/-- Randomly selected tracked UE location `W (K ω) ω` from `n + 1` points `W`. -/
def trackedPoint {Ω : Type*} {n : ℕ} (W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (K : Ω → Fin (n + 1)) (ω : Ω) : EuclideanSpace ℝ (Fin 3) :=
  W (K ω) ω

theorem trackedPoint_def {Ω : Type*} {n : ℕ}
    (W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)) (K : Ω → Fin (n + 1)) (ω : Ω) :
    trackedPoint W K ω = W (K ω) ω := by
  simp only [trackedPoint]

theorem measurable_trackedPoint {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)} {K : Ω → Fin (n + 1)}
    (hW : ∀ j, Measurable (W j)) (hK : Measurable K) :
    Measurable (trackedPoint W K) := by
  intro s hs
  have heq : trackedPoint W K ⁻¹' s = ⋃ j : Fin (n + 1), (K ⁻¹' {j}) ∩ (W j ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, trackedPoint_def, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨K ω, rfl, h⟩
    · rintro ⟨j, rfl, h⟩; exact h
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦
    ((measurableSet_singleton j).preimage hK).inter (hs.preimage (hW j))

theorem aemeasurable_trackedPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)} {K : Ω → Fin (n + 1)}
    (hW : ∀ j, AEMeasurable (W j) P) (hK : AEMeasurable K P) :
    AEMeasurable (trackedPoint W K) P := by
  refine ⟨trackedPoint (fun j ↦ (hW j).mk (W j)) (hK.mk K),
    measurable_trackedPoint (fun j ↦ (hW j).measurable_mk) hK.measurable_mk, ?_⟩
  have hW_ae : ∀ᵐ ω ∂P, ∀ j, W j ω = (hW j).mk (W j) ω :=
    ae_all_iff.mpr fun j ↦ (hW j).ae_eq_mk
  filter_upwards [hW_ae, hK.ae_eq_mk] with ω hWω hKω
  simp only [trackedPoint_def, hKω, hWω]

/-- Remaining `n` non-tracked UE locations `W ((K ω).succAbove i) ω` indexed by `i : Fin n`. -/
def remainingPoints {Ω : Type*} {n : ℕ} (W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3))
    (K : Ω → Fin (n + 1)) (i : Fin n) (ω : Ω) : EuclideanSpace ℝ (Fin 3) :=
  W ((K ω).succAbove i) ω

theorem remainingPoints_def {Ω : Type*} {n : ℕ}
    (W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)) (K : Ω → Fin (n + 1)) (i : Fin n) (ω : Ω) :
    remainingPoints W K i ω = W ((K ω).succAbove i) ω := by
  simp only [remainingPoints]

theorem measurable_remainingPoints {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)} {K : Ω → Fin (n + 1)}
    (hW : ∀ j, Measurable (W j)) (hK : Measurable K) (i : Fin n) :
    Measurable (remainingPoints W K i) := by
  intro s hs
  have heq : remainingPoints W K i ⁻¹' s =
      ⋃ k : Fin (n + 1), (K ⁻¹' {k}) ∩ (W (k.succAbove i) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, remainingPoints_def, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨K ω, rfl, h⟩
    · rintro ⟨k, rfl, h⟩; exact h
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    ((measurableSet_singleton k).preimage hK).inter (hs.preimage (hW (k.succAbove i)))

theorem aemeasurable_remainingPoints {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)} {K : Ω → Fin (n + 1)}
    (hW : ∀ j, AEMeasurable (W j) P) (hK : AEMeasurable K P) (i : Fin n) :
    AEMeasurable (remainingPoints W K i) P := by
  refine ⟨remainingPoints (fun j ↦ (hW j).mk (W j)) (hK.mk K) i,
    measurable_remainingPoints (fun j ↦ (hW j).measurable_mk) hK.measurable_mk i, ?_⟩
  have hW_ae : ∀ᵐ ω ∂P, ∀ j, W j ω = (hW j).mk (W j) ω :=
    ae_all_iff.mpr fun j ↦ (hW j).ae_eq_mk
  filter_upwards [hW_ae, hK.ae_eq_mk] with ω hWω hKω
  simp only [remainingPoints_def, hKω, hWω]

private def finInsertPerm {n : ℕ} (k : Fin (n + 1)) :
    (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) ≃ᵐ (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ ↦ EuclideanSpace ℝ (Fin 3)) k).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ EuclideanSpace ℝ (Fin 3)) 0).symm

private lemma finInsertPerm_apply {n : ℕ} (k : Fin (n + 1))
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    finInsertPerm k w = Fin.cases (w k) (fun i ↦ w (k.succAbove i)) := by
  funext j
  induction j using Fin.cases with
  | zero =>
      simp only [finInsertPerm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_apply, Fin.insertNthEquiv_symm_apply, Fin.insertNth_apply_same,
        Fin.cases_zero]
  | succ i =>
      rw [finInsertPerm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_apply, Fin.insertNthEquiv_symm_apply]
      change Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) 0 (w k) (k.removeNth w)
          (Fin.succAbove 0 i) =
        Fin.cases (w k) (fun i ↦ w (k.succAbove i)) i.succ
      rw [Fin.insertNth_apply_succAbove, Fin.removeNth_apply, Fin.cases_succ]

private lemma measurePreserving_finInsertPerm {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {n : ℕ}
    (k : Fin (n + 1)) :
    MeasurePreserving (finInsertPerm k)
      (Measure.pi fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R)
      (Measure.pi fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R) := by
  have _ : IsProbabilityMeasure (corridorUniformMeasure L R) :=
    isProbabilityMeasure_corridorUniformMeasure hL hR
  have hk := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R) k
  have h0 := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R) 0).symm
  exact h0.comp hk

/-- Joint law of the tracked UE and remaining `n` UEs is the `(n + 1)`-fold product of
`corridorUniformMeasure L R`. -/
theorem hasLaw_tracked_and_remaining_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {n : ℕ}
    (W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)) (K : Ω → Fin (n + 1))
    (hWind : iIndepFun W P) (hW : ∀ j, HasLaw (W j) (corridorUniformMeasure L R) P)
    (hK : AEMeasurable K P) (hKW : K ⟂ᵢ[P] (fun ω j ↦ W j ω)) :
    HasLaw (fun ω ↦ Fin.cases (trackedPoint W K ω) (fun i ↦ remainingPoints W K i ω))
      (Measure.pi fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R) P := by
  have _ : IsProbabilityMeasure (corridorUniformMeasure L R) :=
    isProbabilityMeasure_corridorUniformMeasure hL hR
  have _ : IsProbabilityMeasure P := hWind.isProbabilityMeasure
  let Z : Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun ω ↦ Fin.cases (trackedPoint W K ω) (fun i ↦ remainingPoints W K i ω)
  have hZ_ae : AEMeasurable Z P := by
    refine aemeasurable_pi_iff.mpr fun j ↦ ?_
    induction j using Fin.cases with
    | zero => exact aemeasurable_trackedPoint (fun j ↦ (hW j).aemeasurable) hK
    | succ i => exact aemeasurable_remainingPoints (fun j ↦ (hW j).aemeasurable) hK i
  refine ⟨hZ_ae, ?_⟩
  let W' : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3) := fun j ↦ (hW j).aemeasurable.mk (W j)
  let K' : Ω → Fin (n + 1) := hK.mk K
  let Z' : Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun ω ↦ Fin.cases (trackedPoint W' K' ω) (fun i ↦ remainingPoints W' K' i ω)
  have hW_ae : (fun ω j ↦ W j ω) =ᵐ[P] (fun ω j ↦ W' j ω) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).aemeasurable.ae_eq_mk] with ω hω
    funext j; exact hω j
  have hZ_eq : Z =ᵐ[P] Z' := by
    filter_upwards [hW_ae, hK.ae_eq_mk] with ω hWω hKω
    funext j
    induction j using Fin.cases with
    | zero =>
        simp only [Z, Z', Fin.cases_zero, trackedPoint_def]
        rw [hKω]; exact congrFun hWω (K' ω)
    | succ i =>
        simp only [Z, Z', Fin.cases_succ, remainingPoints_def]
        rw [hKω]; exact congrFun hWω ((K' ω).succAbove i)
  have hW_pi : P.map (fun ω j ↦ W' j ω) =
      Measure.pi fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R := by
    rw [← Measure.map_congr hW_ae]
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hW j).aemeasurable)).mp hWind]
    congr 1; funext j; exact (hW j).map_eq
  have hKW' : K' ⟂ᵢ[P] (fun ω j ↦ W' j ω) := hKW.congr hK.ae_eq_mk hW_ae
  have hW'_meas : Measurable (fun ω j ↦ W' j ω) :=
    measurable_pi_iff.mpr fun j ↦ (hW j).aemeasurable.measurable_mk
  have hK'_meas : Measurable K' := hK.measurable_mk
  have hZ'_meas : Measurable Z' := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    induction j using Fin.cases with
    | zero => exact measurable_trackedPoint (fun j ↦ (hW j).aemeasurable.measurable_mk) hK'_meas
    | succ i =>
        exact measurable_remainingPoints (fun j ↦ (hW j).aemeasurable.measurable_mk) hK'_meas i
  rw [Measure.map_congr hZ_eq]
  ext s hs
  rw [Measure.map_apply hZ'_meas hs]
  have hdecomp : Z' ⁻¹' s =
      ⋃ k : Fin (n + 1), (K' ⁻¹' {k}) ∩ ((fun ω j ↦ W' j ω) ⁻¹' (finInsertPerm k ⁻¹' s)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hω
      refine ⟨K' ω, rfl, ?_⟩
      rwa [finInsertPerm_apply]
    · rintro ⟨k, rfl, hω⟩
      rwa [finInsertPerm_apply] at hω
  have hdisj : Pairwise (Function.onFun Disjoint
      fun k : Fin (n + 1) ↦ (K' ⁻¹' {k}) ∩ ((fun ω j ↦ W' j ω) ⁻¹' (finInsertPerm k ⁻¹' s))) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hm_piece : ∀ k : Fin (n + 1),
      MeasurableSet ((K' ⁻¹' {k}) ∩ ((fun ω j ↦ W' j ω) ⁻¹' (finInsertPerm k ⁻¹' s))) :=
    fun k ↦ ((measurableSet_singleton k).preimage hK'_meas).inter
      ((hs.preimage (finInsertPerm k).measurable).preimage hW'_meas)
  rw [hdecomp, measure_iUnion hdisj hm_piece, tsum_fintype]
  have hterm : ∀ k : Fin (n + 1),
      P ((K' ⁻¹' {k}) ∩ ((fun ω j ↦ W' j ω) ⁻¹' (finInsertPerm k ⁻¹' s))) =
      P (K' ⁻¹' {k}) * (Measure.pi fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R) s := by
    intro k
    rw [hKW'.measure_inter_preimage_eq_mul {k} (finInsertPerm k ⁻¹' s)
      (measurableSet_singleton k) (hs.preimage (finInsertPerm k).measurable),
      ← Measure.map_apply hW'_meas (hs.preimage (finInsertPerm k).measurable), hW_pi,
      (measurePreserving_finInsertPerm hL hR k).measure_preimage hs.nullMeasurableSet]
  simp_rw [hterm, ← Finset.sum_mul]
  have hKdisj : (↑(Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint
      fun k : Fin (n + 1) ↦ K' ⁻¹' {k} := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hKuniv : (⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), K' ⁻¹' {k}) = Set.univ := by
    ext ω; simp
  have hsumK : (∑ k : Fin (n + 1), P (K' ⁻¹' {k})) = 1 := by
    rw [← measure_biUnion_finset hKdisj fun k _ ↦ (measurableSet_singleton k).preimage hK'_meas,
      hKuniv, measure_univ]
  rw [hsumK, one_mul]

/-- The tracked UE and the remaining `n` UEs form an independent family. -/
theorem iIndepFun_tracked_and_remaining {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {n : ℕ}
    (W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)) (K : Ω → Fin (n + 1))
    (hWind : iIndepFun W P) (hW : ∀ j, HasLaw (W j) (corridorUniformMeasure L R) P)
    (hK : AEMeasurable K P) (hKW : K ⟂ᵢ[P] (fun ω j ↦ W j ω)) :
    iIndepFun
      (Fin.cases (motive := fun _ ↦ Ω → EuclideanSpace ℝ (Fin 3))
        (trackedPoint W K) (remainingPoints W K)) P := by
  have _ : IsProbabilityMeasure (corridorUniformMeasure L R) :=
    isProbabilityMeasure_corridorUniformMeasure hL hR
  have _ : IsProbabilityMeasure P := hWind.isProbabilityMeasure
  have hpi := hasLaw_tracked_and_remaining_pi hL hR W K hWind hW hK hKW
  have hae : ∀ j : Fin (n + 1), AEMeasurable
      (Fin.cases (motive := fun _ ↦ Ω → EuclideanSpace ℝ (Fin 3))
        (trackedPoint W K) (remainingPoints W K) j) P := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simp only [Fin.cases_zero]
      exact aemeasurable_trackedPoint (fun j ↦ (hW j).aemeasurable) hK
    · simp only [Fin.cases_succ]
      exact aemeasurable_remainingPoints (fun j ↦ (hW j).aemeasurable) hK i
  rw [iIndepFun_iff_map_fun_eq_pi_map hae]
  have hmap :
      Measure.map (fun ω j ↦
        Fin.cases (motive := fun _ ↦ Ω → EuclideanSpace ℝ (Fin 3))
          (trackedPoint W K) (remainingPoints W K) j ω) P =
      Measure.pi fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R := by
    convert hpi.map_eq using 2
    funext ω j
    cases j using Fin.cases <;> rfl
  rw [hmap]
  congr 1; funext j
  have heval :
      Measure.map (Fin.cases (motive := fun _ ↦ Ω → EuclideanSpace ℝ (Fin 3))
        (trackedPoint W K) (remainingPoints W K) j) P =
      corridorUniformMeasure L R := by
    have hcomp :
        Fin.cases (motive := fun _ ↦ Ω → EuclideanSpace ℝ (Fin 3))
          (trackedPoint W K) (remainingPoints W K) j =
        Function.eval j ∘
          (fun ω ↦ (Fin.cases (trackedPoint W K ω) (fun i ↦ remainingPoints W K i ω) :
            Fin (n + 1) → EuclideanSpace ℝ (Fin 3))) := by
      funext ω
      cases j using Fin.cases <;> rfl
    rw [hcomp]
    exact ((measurePreserving_eval (fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R) j).hasLaw.comp
      hpi).map_eq
  exact heval.symm

/-- The tracked UE has marginal law `corridorUniformMeasure L R`. -/
theorem hasLaw_trackedPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {n : ℕ}
    (W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)) (K : Ω → Fin (n + 1))
    (hWind : iIndepFun W P) (hW : ∀ j, HasLaw (W j) (corridorUniformMeasure L R) P)
    (hK : AEMeasurable K P) (hKW : K ⟂ᵢ[P] (fun ω j ↦ W j ω)) :
    HasLaw (trackedPoint W K) (corridorUniformMeasure L R) P := by
  have _ : IsProbabilityMeasure (corridorUniformMeasure L R) :=
    isProbabilityMeasure_corridorUniformMeasure hL hR
  have hpi := hasLaw_tracked_and_remaining_pi hL hR W K hWind hW hK hKW
  have hcomp : trackedPoint W K =
      Function.eval 0 ∘
        (fun ω ↦ (Fin.cases (trackedPoint W K ω) (fun i ↦ remainingPoints W K i ω) :
          Fin (n + 1) → EuclideanSpace ℝ (Fin 3))) := by
    funext ω; rfl
  rw [hcomp]
  exact (measurePreserving_eval (fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R) 0).hasLaw.comp
    hpi

/-- Each remaining UE `remainingPoints W K i` has marginal law `corridorUniformMeasure L R`. -/
theorem hasLaw_remainingPoints {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {n : ℕ}
    (W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)) (K : Ω → Fin (n + 1))
    (hWind : iIndepFun W P) (hW : ∀ j, HasLaw (W j) (corridorUniformMeasure L R) P)
    (hK : AEMeasurable K P) (hKW : K ⟂ᵢ[P] (fun ω j ↦ W j ω)) (i : Fin n) :
    HasLaw (remainingPoints W K i) (corridorUniformMeasure L R) P := by
  have _ : IsProbabilityMeasure (corridorUniformMeasure L R) :=
    isProbabilityMeasure_corridorUniformMeasure hL hR
  have hpi := hasLaw_tracked_and_remaining_pi hL hR W K hWind hW hK hKW
  have hcomp : remainingPoints W K i =
      Function.eval i.succ ∘
        (fun ω ↦ (Fin.cases (trackedPoint W K ω) (fun j ↦ remainingPoints W K j ω) :
          Fin (n + 1) → EuclideanSpace ℝ (Fin 3))) := by
    funext ω; rfl
  rw [hcomp]
  exact (measurePreserving_eval (fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R)
    i.succ).hasLaw.comp hpi

/-- The tracked UE location is independent of the tuple of remaining `n` UE locations. -/
theorem indepFun_trackedPoint_remainingPoints {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {n : ℕ}
    (W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)) (K : Ω → Fin (n + 1))
    (hWind : iIndepFun W P) (hW : ∀ j, HasLaw (W j) (corridorUniformMeasure L R) P)
    (hK : AEMeasurable K P) (hKW : K ⟂ᵢ[P] (fun ω j ↦ W j ω)) :
    trackedPoint W K ⟂ᵢ[P] (fun ω i ↦ remainingPoints W K i ω) := by
  have _ : IsProbabilityMeasure (corridorUniformMeasure L R) :=
    isProbabilityMeasure_corridorUniformMeasure hL hR
  have _ : IsProbabilityMeasure P := hWind.isProbabilityMeasure
  have hpi := hasLaw_tracked_and_remaining_pi hL hR W K hWind hW hK hKW
  have hae_t : AEMeasurable (trackedPoint W K) P :=
    aemeasurable_trackedPoint (fun j ↦ (hW j).aemeasurable) hK
  have hae_r : AEMeasurable (fun ω i ↦ remainingPoints W K i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦
      aemeasurable_remainingPoints (fun j ↦ (hW j).aemeasurable) hK i
  rw [indepFun_iff_map_prod_eq_prod_map_map hae_t hae_r]
  have hmp0 := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R) 0
  have hpair_comp :
      (fun ω ↦ (trackedPoint W K ω, fun i ↦ remainingPoints W K i ω)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ EuclideanSpace ℝ (Fin 3)) 0) ∘
        (fun ω ↦ Fin.cases (trackedPoint W K ω) (fun i ↦ remainingPoints W K i ω)) := by
    funext ω; exact Prod.ext rfl (by funext i; rfl)
  have hpair_law :
      HasLaw (fun ω ↦ (trackedPoint W K ω, fun i ↦ remainingPoints W K i ω))
        ((corridorUniformMeasure L R).prod
          (Measure.pi fun _ : Fin n ↦ corridorUniformMeasure L R)) P := by
    rw [hpair_comp]
    exact hmp0.hasLaw.comp hpi
  have hrem_law :
      HasLaw (fun ω i ↦ remainingPoints W K i ω)
        (Measure.pi fun _ : Fin n ↦ corridorUniformMeasure L R) P :=
    MeasureTheory.measurePreserving_snd.hasLaw.comp hpair_law
  rw [hpair_law.map_eq, (hasLaw_trackedPoint hL hR W K hWind hW hK hKW).map_eq, hrem_law.map_eq]

/-- Corollary for a uniformly selected tracked UE index `K ~ uniformOn Set.univ`: all five
independence and distributional properties hold simultaneously. -/
theorem tracked_and_remaining_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {n : ℕ}
    (W : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin 3)) (K : Ω → Fin (n + 1))
    (hWind : iIndepFun W P) (hW : ∀ j, HasLaw (W j) (corridorUniformMeasure L R) P)
    (hK : HasLaw K (uniformOn Set.univ) P) (hKW : K ⟂ᵢ[P] (fun ω j ↦ W j ω)) :
    HasLaw (fun ω ↦ Fin.cases (trackedPoint W K ω) (fun i ↦ remainingPoints W K i ω))
        (Measure.pi fun _ : Fin (n + 1) ↦ corridorUniformMeasure L R) P ∧
      iIndepFun
        (Fin.cases (motive := fun _ ↦ Ω → EuclideanSpace ℝ (Fin 3))
          (trackedPoint W K) (remainingPoints W K)) P ∧
      HasLaw (trackedPoint W K) (corridorUniformMeasure L R) P ∧
      (∀ i : Fin n, HasLaw (remainingPoints W K i) (corridorUniformMeasure L R) P) ∧
      trackedPoint W K ⟂ᵢ[P] (fun ω i ↦ remainingPoints W K i ω) :=
  ⟨hasLaw_tracked_and_remaining_pi hL hR W K hWind hW hK.aemeasurable hKW,
    iIndepFun_tracked_and_remaining hL hR W K hWind hW hK.aemeasurable hKW,
    hasLaw_trackedPoint hL hR W K hWind hW hK.aemeasurable hKW,
    hasLaw_remainingPoints hL hR W K hWind hW hK.aemeasurable hKW,
    indepFun_trackedPoint_remainingPoints hL hR W K hWind hW hK.aemeasurable hKW⟩

end

end Papers.arxiv_2610_01359

end
