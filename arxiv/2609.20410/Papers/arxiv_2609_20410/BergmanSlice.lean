module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20410.BergmanGeometry
public import Papers.arxiv_2609_20410.Entropy
public import Papers.arxiv_2609_20410.Hypergeometric
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Papers.arxiv_2609_20410.CircleMaxEnt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Complex Spherical Measure, Busemann Function, and Slice Integral Lemmas

This module defines the normalized spherical probability measure on
`Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1`, the Bergman ball Busemann potential `β_ξ(z)` and
its Möbius cocycle and unitary invariance laws, the hypergeometric partition function `Z(λ, r²)`,
the `m = 1` circular slice integral, and quadrant Beta–Gaussian hypergeometric slice identities
from Section 2.3.2 of Vladimir Jacimovic's preprint *Maximum Entropy Probability Distributions on
Spheres with Fixed Mean Busemann Function and Holomorphic-Information-Geometric Model of Cognition*
(`arXiv:2609.20410v1`).

## Main declarations

* `Papers.arxiv_2609_20410.complexSphereProbMeasure`,
  `Papers.arxiv_2609_20410.complexSphereProbMeasure_def`, and
  `Papers.arxiv_2609_20410.instIsProbabilityMeasureComplexSphere`: normalized uniform probability
  measure on `Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1`.
* `Papers.arxiv_2609_20410.bergmanBusemann`, `Papers.arxiv_2609_20410.bergmanBusemann_def`,
  `Papers.arxiv_2609_20410.bergmanBusemann_zero`,
  `Papers.arxiv_2609_20410.bergmanBusemann_linearIsometryEquiv`,
  `Papers.arxiv_2609_20410.bergmanBusemann_bergmanMobius`,
  `Papers.arxiv_2609_20410.continuous_bergmanBusemann`, and
  `Papers.arxiv_2609_20410.exp_mul_bergmanBusemann`: Busemann potential on the Bergman ball,
  unitary invariance, Möbius cocycle law, continuity, and Boltzmann weight formula.
* `Papers.arxiv_2609_20410.bergmanNormConst`, `Papers.arxiv_2609_20410.bergmanNormConst_def`,
  and `Papers.arxiv_2609_20410.bergmanNormConst_canonical_eq_one`: hypergeometric normalizing
  constant `Z(λ, r²) = (1 - r²) ^ λ * ₂F₁ λ λ m r²` and canonical normalization `Z(m, r²) = 1`.
* `Papers.arxiv_2609_20410.integral_exp_bergmanBusemann_one_radial`,
  `Papers.arxiv_2609_20410.integral_quadrant_twoF1`,
  `Papers.arxiv_2609_20410.integrableOn_quadrant_twoF1`, and
  `Papers.arxiv_2609_20410.integral_sphere_complex_kernel`: `m = 1` complex circle slice
  evaluation and quadrant Beta–Gaussian hypergeometric integral identities for the inductive
  dimensional reduction.

## Source correspondence

* `Manuscript.tex`, Section 2.3.2, equations `\label{Busemann_Bergman}` and
  `\label{normalizing_constant_Bergman}` (lines 493-526).
-/

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2609_20410

/-! ### Normalized spherical measure, Busemann energy, and slice integration helpers -/

section BergmanSlice

/-- Normalized uniform probability measure on the complex unit sphere
`Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1` (`dσ(ξ)` in `arXiv:2609.20410v1`). -/
noncomputable def complexSphereProbMeasure (m : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :=
  ENNReal.ofReal ((volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere.real Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere

/-- Unfolding lemma for `complexSphereProbMeasure`. -/
theorem complexSphereProbMeasure_def (m : ℕ) :
    complexSphereProbMeasure m =
      ENNReal.ofReal ((volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere.real Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere :=
  rfl

/-- `complexSphereProbMeasure m` is a probability measure for every `m ≥ 1`. -/
instance instIsProbabilityMeasureComplexSphere (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (complexSphereProbMeasure m) where
  measure_univ := by
    have hne : (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere ≠ 0 :=
      volume.toSphere_ne_zero
    have huniv_ne_zero : (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere Set.univ ≠ 0 :=
      fun h ↦ hne (Measure.measure_univ_eq_zero.mp h)
    have huniv_ne_top : (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere Set.univ ≠ ⊤ :=
      measure_ne_top _ _
    have hpos : 0 < (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere.real Set.univ :=
      ENNReal.toReal_pos huniv_ne_zero huniv_ne_top
    rw [complexSphereProbMeasure, smul_apply, smul_eq_mul,
      ← ENNReal.ofReal_toReal huniv_ne_top, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      ← Measure.real_def, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- The Busemann function on the Bergman ball (equation `\label{Busemann_Bergman}`, eq. (498)):
`β_ξ(z) = Real.log ((1 - ‖z‖²) / Complex.normSq (1 - ⟪z, ξ⟫_ℂ))`. -/
noncomputable def bergmanBusemann {m : ℕ} (xi z : EuclideanSpace ℂ (Fin m)) : ℝ :=
  Real.log ((1 - ‖z‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z xi))

/-- Unfolding lemma for `bergmanBusemann`. -/
theorem bergmanBusemann_def {m : ℕ} (xi z : EuclideanSpace ℂ (Fin m)) :
    bergmanBusemann xi z =
      Real.log ((1 - ‖z‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z xi)) :=
  rfl

@[simp]
lemma bergmanBusemann_zero {m : ℕ} (xi : EuclideanSpace ℂ (Fin m)) :
    bergmanBusemann xi (0 : EuclideanSpace ℂ (Fin m)) = 0 := by
  simp [bergmanBusemann]

/-- Unitary invariance of `bergmanBusemann`. -/
theorem bergmanBusemann_linearIsometryEquiv {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
    (xi z : EuclideanSpace ℂ (Fin m)) :
    bergmanBusemann (U xi) (U z) = bergmanBusemann xi z := by
  simp [bergmanBusemann, U.inner_map_map, U.norm_map]

/-- Busemann cocycle law under Bergman Möbius automorphisms:
`β_{m_a(ξ)}(m_a(z)) = β_ξ(z) - β_ξ(a)` for `a, z ∈ Metric.ball 0 1` and `ξ ∈ Metric.sphere 0 1`. -/
theorem bergmanBusemann_bergmanMobius {m : ℕ} {a z xi : EuclideanSpace ℂ (Fin m)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hxi : xi ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    bergmanBusemann (bergmanMobius a xi) (bergmanMobius a z) =
      bergmanBusemann xi z - bergmanBusemann xi a := by
  have haz_mem := bergmanMobius_mem_ball ha hz
  have haxi_mem := bergmanMobius_mem_sphere ha hxi
  rw [Metric.mem_ball, dist_zero_right] at ha hz haz_mem
  rw [Metric.mem_sphere, dist_zero_right] at hxi haxi_mem
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hzxi_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ z xi) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hxi.le)
  have haxi_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ a xi) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero ha hxi.le)
  have haz_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ a z) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero ha hz.le)
  have hnum_pos :
      0 < Complex.normSq (1 - @inner ℂ _ _ (bergmanMobius a z) (bergmanMobius a xi)) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero haz_mem haxi_mem.le)
  have hratio :
      (1 - ‖bergmanMobius a z‖ ^ 2) /
          Complex.normSq (1 - @inner ℂ _ _ (bergmanMobius a z) (bergmanMobius a xi)) =
        ((1 - ‖z‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z xi)) /
          ((1 - ‖a‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ a xi)) := by
    rw [one_sub_norm_sq_bergmanMobius ha hz.le,
      normSq_one_sub_inner_bergmanMobius ha hz.le hxi.le]
    field_simp [ha_pos.ne', hz_pos.ne', hzxi_pos.ne', haxi_pos.ne', haz_pos.ne', hnum_pos.ne']
  simp only [bergmanBusemann, hratio]
  rw [Real.log_div (div_pos hz_pos hzxi_pos).ne' (div_pos ha_pos haxi_pos).ne']

/-- Continuity of `ξ ↦ bergmanBusemann ξ z` on the unit sphere for `z ∈ Metric.ball 0 1`. -/
lemma continuous_bergmanBusemann {m : ℕ} {z : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1) :
    Continuous
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦ bergmanBusemann xi.1 z) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hinner : Continuous
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        @inner ℂ (EuclideanSpace ℂ (Fin m)) _ z xi.1) :=
    Continuous.inner continuous_const
      (continuous_subtype_val :
        Continuous fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦ xi.1)
  have hden : Continuous
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        Complex.normSq (1 - @inner ℂ _ _ z xi.1)) :=
    Complex.continuous_normSq.comp
      ((continuous_const (X := Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1)).sub hinner)
  have hquot : Continuous
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        (1 - ‖z‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z xi.1)) :=
    (continuous_const (X := Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1)).div hden fun xi ↦ by
      have hxi : ‖xi.1‖ = 1 := by simp
      exact (Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hxi.le)).ne'
  refine Real.continuousOn_log.comp_continuous hquot ?_
  intro xi
  have hxi : ‖xi.1‖ = 1 := by simp
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : 0 < Complex.normSq (1 - @inner ℂ _ _ z xi.1) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hxi.le)
  exact (div_pos h1 h2).ne'

/-- Pointwise Boltzmann weight identity:
`Real.exp (lam * bergmanBusemann xi z) = ((1 - ‖z‖²) / Complex.normSq (1 - ⟪z, xi⟫_ℂ)) ^ lam`. -/
lemma exp_mul_bergmanBusemann {m : ℕ} (lam : ℝ) {z xi : EuclideanSpace ℂ (Fin m)}
    (hz : ‖z‖ < 1) (hxi : ‖xi‖ = 1) :
    Real.exp (lam * bergmanBusemann xi z) =
      ((1 - ‖z‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z xi)) ^ lam := by
  have hpos : 0 < (1 - ‖z‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z xi) :=
    div_pos (by nlinarith [norm_nonneg z])
      (Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hxi.le))
  rw [bergmanBusemann, mul_comm, Real.exp_mul, Real.exp_log hpos]

/-- Hypergeometric normalizing constant `Z(λ, r²)` on the Bergman sphere
(equation `\label{normalizing_constant_Bergman}`, eq. (524)):
`Z(λ, r²) = (1 - r²) ^ λ * ₂F₁ λ λ m r²`. -/
noncomputable def bergmanNormConst (m : ℕ) (lam rSq : ℝ) : ℝ :=
  (1 - rSq) ^ lam * ₂F₁ lam lam (m : ℝ) rSq

/-- Unfolding lemma for `bergmanNormConst`. -/
theorem bergmanNormConst_def (m : ℕ) (lam rSq : ℝ) :
    bergmanNormConst m lam rSq = (1 - rSq) ^ lam * ₂F₁ lam lam (m : ℝ) rSq :=
  rfl

/-- At the canonical scale `λ = m` (`1 ≤ m`, `rSq < 1`), the normalized partition function
`bergmanNormConst m m rSq` equals `1`. -/
theorem bergmanNormConst_canonical_eq_one {m : ℕ} (hm : 1 ≤ m) {rSq : ℝ}
    (hr0 : 0 ≤ rSq) (hr1 : rSq < 1) :
    bergmanNormConst m (m : ℝ) rSq = 1 := by
  have habs : |rSq| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
  have h1r : 0 < 1 - rSq := by linarith
  rw [bergmanNormConst, twoF1_bergman_canonical m hm rSq habs, Real.rpow_neg h1r.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos h1r _).ne']

/-- Homeomorphism between unit spheres induced by an `ℝ`-linear isometry equivalence. -/
def sphereLinearIsometryEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₁] [NormedSpace ℝ E₂]
    (L : E₁ ≃ₗᵢ[ℝ] E₂) :
    Metric.sphere (0 : E₁) 1 ≃ₜ Metric.sphere (0 : E₂) 1 where
  toFun xi := ⟨L xi.1, by simp [L.norm_map]⟩
  invFun xi := ⟨L.symm xi.1, by simp [L.symm.norm_map]⟩
  left_inv xi := Subtype.ext (L.symm_apply_apply xi.1)
  right_inv xi := Subtype.ext (L.apply_symm_apply xi.1)
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
lemma sphereLinearIsometryEquiv_apply_coe {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₁] [NormedSpace ℝ E₂]
    (L : E₁ ≃ₗᵢ[ℝ] E₂) (xi : Metric.sphere (0 : E₁) 1) :
    (sphereLinearIsometryEquiv L xi).1 = L xi.1 := rfl

/-- Restriction of scalars of a `ℂ`-linear isometry equivalence to an `ℝ`-linear isometry
equivalence. -/
noncomputable def restrictScalarsRealLi {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₁] [NormedSpace ℂ E₂]
    (L : E₁ ≃ₗᵢ[ℂ] E₂) : E₁ ≃ₗᵢ[ℝ] E₂ where
  toLinearEquiv := L.toLinearEquiv.restrictScalars ℝ
  norm_map' := L.norm_map'

@[simp]
lemma restrictScalarsRealLi_apply {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₁] [NormedSpace ℂ E₂]
    (L : E₁ ≃ₗᵢ[ℂ] E₂) (x : E₁) :
    restrictScalarsRealLi L x = L x := rfl

private lemma measurePreserving_sphereLinearIsometryEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereLinearIsometryEquiv L)
      (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  refine ⟨(sphereLinearIsometryEquiv L).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereLinearIsometryEquiv L).measurable hs,
    (volume : Measure E).toSphere_apply' ((sphereLinearIsometryEquiv L).measurable hs),
    (volume : Measure E).toSphere_apply' hs]
  congr 1
  have hset :
      Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ((sphereLinearIsometryEquiv L) ⁻¹' s)) =
        L ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨⟨y, hy1⟩, hys, rfl⟩, rfl⟩
      have hLy1 : L y ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, L.norm_map]
        rwa [Metric.mem_sphere, dist_zero_right] at hy1
      exact ⟨r, hr, L y, ⟨⟨L y, hLy1⟩, hys, rfl⟩, (L.map_smul r y).symm⟩
    · rintro ⟨r, hr, _, ⟨⟨w, hw1⟩, hws, rfl⟩, hLx⟩
      have hLw1 : L.symm w ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, L.symm.norm_map]
        rwa [Metric.mem_sphere, dist_zero_right] at hw1
      refine ⟨r, hr, L.symm w, ⟨⟨L.symm w, hLw1⟩, ?_, rfl⟩, ?_⟩
      · have heq : sphereLinearIsometryEquiv L ⟨L.symm w, hLw1⟩ = ⟨w, hw1⟩ :=
          Subtype.ext (L.apply_symm_apply w)
        rw [Set.mem_preimage, heq]
        exact hws
      · have h1 := congr_arg L.symm hLx
        rw [L.symm.map_smul, L.symm_apply_apply] at h1
        exact h1
  rw [hset, (L.measurePreserving).measure_preimage_emb L.toHomeomorph.measurableEmbedding]

/-- Unitary invariance of `complexSphereProbMeasure m`. -/
lemma measurePreserving_complexSphereProbMeasure (m : ℕ)
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    MeasurePreserving (sphereLinearIsometryEquiv (restrictScalarsRealLi U))
      (complexSphereProbMeasure m) (complexSphereProbMeasure m) :=
  (measurePreserving_sphereLinearIsometryEquiv (restrictScalarsRealLi U)).smul_measure _

/-- Existence of a unitary map rotating any vector `z : EuclideanSpace ℂ (Fin m)` (`1 ≤ m`)
to `‖z‖ • e₀`. -/
lemma exists_unitary_map_eq_smul_single {m : ℕ} (hm : 1 ≤ m)
    (z : EuclideanSpace ℂ (Fin m)) :
    ∃ U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m),
      U z = ‖z‖ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℂ) := by
  let i₀ : Fin m := ⟨0, hm⟩
  by_cases hz0 : z = 0
  · subst hz0
    exact ⟨LinearIsometryEquiv.refl ℂ _, by simp⟩
  · have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    let u : EuclideanSpace ℂ (Fin m) := ((‖z‖ : ℂ)⁻¹) • z
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hznorm]
    let s : Set (Fin m) := {i₀}
    let v : Fin m → EuclideanSpace ℂ (Fin m) := fun _ ↦ u
    have hv : Orthonormal ℂ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]
      intro ⟨i, hi⟩ ⟨j, hj⟩
      have hij : i = j := by
        simp only [s, Set.mem_singleton_iff] at hi hj
        rw [hi, hj]
      subst hij
      simp [v, inner_self_eq_norm_sq_to_K, hu_norm]
    have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = Fintype.card (Fin m) := by
      simp
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
    refine ⟨b.repr, ?_⟩
    have hbi0 : b i₀ = u := hb i₀ (Set.mem_singleton i₀)
    have hru : b.repr u = EuclideanSpace.single i₀ (1 : ℂ) := by
      rw [← hbi0, b.repr_self]
    have hzu : z = (‖z‖ : ℂ) • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hznorm), one_smul]
    calc
      b.repr z = b.repr ((‖z‖ : ℂ) • u) := congr_arg b.repr hzu
      _ = (‖z‖ : ℂ) • b.repr u := b.repr.map_smul _ _
      _ = ‖z‖ • EuclideanSpace.single i₀ (1 : ℂ) := by
          simp [hru]

private noncomputable def phaseRotOne (φ : ℝ) :
    EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1) where
  toFun x := Complex.exp (Complex.I * φ) • x
  invFun x := Complex.exp (-Complex.I * φ) • x
  left_inv x := by
    dsimp only
    rw [smul_smul, ← Complex.exp_add]
    have h0 : -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  right_inv x := by
    dsimp only
    rw [smul_smul, ← Complex.exp_add]
    have h0 : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  map_add' x y := smul_add _ x y
  map_smul' c x := smul_comm _ c x
  norm_map' x := by
    change ‖Complex.exp (Complex.I * φ) • x‖ = ‖x‖
    rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]

private lemma complex_normSq_one_sub_mul_cexp (r θ : ℝ) :
    Complex.normSq (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) =
      1 + r ^ 2 - 2 * r * Real.cos θ := by
  have hexp : Complex.exp (Complex.I * θ) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, Complex.normSq_apply]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, mul_zero,
    sub_zero, zero_mul, sub_im, one_im, mul_im, add_im, I_im, mul_one, zero_add]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Base-case `m = 1` radial Busemann exponential integral on `complexSphereProbMeasure 1`. -/
lemma integral_exp_bergmanBusemann_one_radial (lam : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1,
        Real.exp (lam * bergmanBusemann xi.1
          (r • EuclideanSpace.single 0 (1 : ℂ))) ∂(complexSphereProbMeasure 1) =
      bergmanNormConst 1 lam (r ^ 2) := by
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [PiLp.norm_single, norm_one]
  have hre₀_lt : ‖r • e₀‖ < 1 := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr0]
    exact hr1
  have hre₀_mem : r • e₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
    rwa [Metric.mem_ball, dist_zero_right]
  let C : ℝ := ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1,
    Real.exp (lam * bergmanBusemann xi.1 (r • e₀)) ∂(complexSphereProbMeasure 1)
  have hrot : ∀ φ : ℝ,
      C = ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1,
        Real.exp (lam * bergmanBusemann
          (Complex.exp (Complex.I * φ) • xi.1) (r • e₀)) ∂(complexSphereProbMeasure 1) := by
    intro φ
    have hmp := measurePreserving_complexSphereProbMeasure 1 (phaseRotOne φ)
    let Φ₁ := sphereLinearIsometryEquiv (restrictScalarsRealLi (phaseRotOne φ))
    have hemb : MeasurableEmbedding Φ₁ := Φ₁.measurableEmbedding
    have h_eq :
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
          Real.exp (lam * bergmanBusemann
            ((sphereLinearIsometryEquiv (restrictScalarsRealLi (phaseRotOne φ)) xi).1)
            (r • e₀))) =
        fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
          Real.exp (lam * bergmanBusemann (Complex.exp (Complex.I * φ) • xi.1) (r • e₀)) := by
      ext xi
      rw [sphereLinearIsometryEquiv_apply_coe, restrictScalarsRealLi_apply]
      rfl
    rw [← h_eq]
    exact (hmp.integral_comp hemb
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
        Real.exp (lam * bergmanBusemann xi.1 (r • e₀)))).symm
  have hpt : ∀ (φ : ℝ) (xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1),
      Real.exp (lam * bergmanBusemann (Complex.exp (Complex.I * φ) • xi.1) (r • e₀)) =
        (1 - r ^ 2) ^ lam *
          (1 + r ^ 2 - 2 * r * Real.cos (φ - (-(xi.1 0).arg))) ^ (-lam) := by
    intro φ xi
    have hxi1 : ‖Complex.exp (Complex.I * φ) • xi.1‖ = 1 := by
      have hxi0 : ‖xi.1‖ = 1 := by simp
      rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul, hxi0]
    have hxi0_norm : ‖xi.1 0‖ = 1 := by
      have hsq : ‖xi.1‖ ^ 2 = ‖xi.1 0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp
      have hxi0 : ‖xi.1‖ = 1 := by simp
      rw [hxi0, one_pow] at hsq
      nlinarith [norm_nonneg (xi.1 0)]
    have hw_polar : xi.1 0 = Complex.exp (Complex.I * (xi.1 0).arg) := by
      have h := Complex.norm_mul_exp_arg_mul_I (xi.1 0)
      rw [hxi0_norm, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h.symm
    have hinner :
        @inner ℂ _ _ (r • e₀) (Complex.exp (Complex.I * φ) • xi.1) =
          (r : ℂ) * Complex.exp (Complex.I * ((φ - (-(xi.1 0).arg) : ℝ) : ℂ)) := by
      calc
        @inner ℂ _ _ (r • e₀) (Complex.exp (Complex.I * φ) • xi.1)
          = (r : ℂ) * (Complex.exp (Complex.I * φ) * xi.1 0) := by
              rw [PiLp.inner_apply]
              simp [e₀, mul_comm]
        _ = (r : ℂ) * (Complex.exp (Complex.I * φ) *
              Complex.exp (Complex.I * (xi.1 0).arg)) := by
              conv_lhs => rw [hw_polar]
        _ = (r : ℂ) * Complex.exp (Complex.I * ((φ - (-(xi.1 0).arg) : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
    have hnorm_re0 : ‖r • e₀‖ ^ 2 = r ^ 2 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr0]
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    have hden : 0 < 1 + r ^ 2 - 2 * r * Real.cos (φ - (-(xi.1 0).arg)) :=
      circlePoissonDenom_pos hr0 hr1 _
    rw [exp_mul_bergmanBusemann lam hre₀_lt hxi1, hnorm_re0, hinner,
      complex_normSq_one_sub_mul_cexp, Real.div_rpow h1r.le hden.le,
      Real.rpow_neg hden.le, div_eq_mul_inv]
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let μS : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1) := complexSphereProbMeasure 1
  have h_joint_cont :
      Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
        Real.exp (lam * bergmanBusemann
          (Complex.exp (Complex.I * p.1) • p.2.1) (r • e₀))) := by
    have hrot_cont :
        Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
          Complex.exp (Complex.I * p.1) • p.2.1) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).comp
        continuous_fst |>.smul (continuous_subtype_val.comp continuous_snd)
    have hden_cont :
        Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
          Complex.normSq (1 - @inner ℂ _ _ (r • e₀)
            (Complex.exp (Complex.I * p.1) • p.2.1))) :=
      Complex.continuous_normSq.comp
        (continuous_const.sub (Continuous.inner continuous_const hrot_cont))
    have hquot_cont :
        Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
          (1 - ‖r • e₀‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ (r • e₀)
            (Complex.exp (Complex.I * p.1) • p.2.1))) :=
      continuous_const.div hden_cont fun p ↦ by
        have hp1 : ‖Complex.exp (Complex.I * p.1) • p.2.1‖ = 1 := by
          have hp2 : ‖p.2.1‖ = 1 := by simp
          rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul, hp2]
        exact (Complex.normSq_pos.mpr (one_sub_inner_ne_zero hre₀_lt hp1.le)).ne'
    have hbus_cont :
        Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
          bergmanBusemann (Complex.exp (Complex.I * p.1) • p.2.1) (r • e₀)) := by
      refine Real.continuousOn_log.comp_continuous hquot_cont fun p ↦ ?_
      have hp1 : ‖Complex.exp (Complex.I * p.1) • p.2.1‖ = 1 := by
        have hp2 : ‖p.2.1‖ = 1 := by simp
        rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul, hp2]
      have h1 : 0 < 1 - ‖r • e₀‖ ^ 2 := by nlinarith [norm_nonneg (r • e₀)]
      have h2 : 0 < Complex.normSq (1 - @inner ℂ _ _ (r • e₀)
          (Complex.exp (Complex.I * p.1) • p.2.1)) :=
        Complex.normSq_pos.mpr (one_sub_inner_ne_zero hre₀_lt hp1.le)
      exact (div_pos h1 h2).ne'
    exact Real.continuous_exp.comp (continuous_const.mul hbus_cont)
  have h_joint_int :
      Integrable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
        Real.exp (lam * bergmanBusemann
          (Complex.exp (Complex.I * p.1) • p.2.1) (r • e₀))) (μI.prod μS) := by
    have hcompact : IsCompact
        ((Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1))) :=
      isCompact_Icc.prod isCompact_univ
    have hsub : (Set.Ioc (0 : ℝ) (2 * Real.pi)) ×ˢ
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1)) ⊆
        (Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1)) :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl
    have h_on_icc : IntegrableOn
        (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
          Real.exp (lam * bergmanBusemann
            (Complex.exp (Complex.I * p.1) • p.2.1) (r • e₀)))
        ((Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1)))
        (volume.prod μS) :=
      h_joint_cont.continuousOn.integrableOn_compact hcompact
    have h_prod_eq : μI.prod μS =
        (volume.prod μS).restrict
          ((Set.Ioc (0 : ℝ) (2 * Real.pi)) ×ˢ
            (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1))) := by
      dsimp only [μI]
      rw [← Measure.restrict_univ (μ := μS), Measure.prod_restrict, Measure.restrict_univ]
    rw [Integrable, h_prod_eq]
    exact h_on_icc.mono_set hsub
  have h_swap := integral_integral_swap
    (f := fun (φ : ℝ) (xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1) ↦
      Real.exp (lam * bergmanBusemann (Complex.exp (Complex.I * φ) • xi.1) (r • e₀)))
    h_joint_int
  have h_lhs :
      ∫ φ, ∫ xi, Real.exp (lam * bergmanBusemann
        (Complex.exp (Complex.I * φ) • xi.1) (r • e₀)) ∂μS ∂μI =
      (2 * Real.pi) * C := by
    have h_fn :
        (fun φ : ℝ ↦ ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1,
          Real.exp (lam * bergmanBusemann
            (Complex.exp (Complex.I * φ) • xi.1) (r • e₀)) ∂μS) =
        fun _ : ℝ ↦ C := by
      ext φ
      exact (hrot φ).symm
    rw [h_fn, integral_const]
    simp only [μI, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi), smul_eq_mul]
  have h_rhs :
      ∫ xi, ∫ φ, Real.exp (lam * bergmanBusemann
        (Complex.exp (Complex.I * φ) • xi.1) (r • e₀)) ∂μI ∂μS =
      (2 * Real.pi) * bergmanNormConst 1 lam (r ^ 2) := by
    have h_inner : ∀ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1,
        (∫ φ, Real.exp (lam * bergmanBusemann
          (Complex.exp (Complex.I * φ) • xi.1) (r • e₀)) ∂μI) =
        (2 * Real.pi) * bergmanNormConst 1 lam (r ^ 2) := by
      intro xi
      have h_eq : (∫ φ, Real.exp (lam * bergmanBusemann
          (Complex.exp (Complex.I * φ) • xi.1) (r • e₀)) ∂μI) =
          ∫ φ in (0 : ℝ)..2 * Real.pi,
            (1 - r ^ 2) ^ lam *
              (1 + r ^ 2 - 2 * r * Real.cos (φ - (-(xi.1 0).arg))) ^ (-lam) := by
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ hpt φ xi
      rw [h_eq, intervalIntegral.integral_const_mul,
        integral_circle_kernel_eq_twoF1 hr0 hr1 lam (-(xi.1 0).arg), bergmanNormConst]
      simp only [Nat.cast_one]
      ring
    have h_fn2 :
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
          ∫ φ, Real.exp (lam * bergmanBusemann
            (Complex.exp (Complex.I * φ) • xi.1) (r • e₀)) ∂μI) =
        fun _ ↦ (2 * Real.pi) * bergmanNormConst 1 lam (r ^ 2) :=
      funext h_inner
    rw [h_fn2, integral_const]
    simp [μS]
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ h2pi_ne (h_lhs.symm.trans (h_swap.trans h_rhs))

private lemma integral_cos_pow_mul_sin_pow (n k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi / 2,
        Real.cos θ ^ (2 * n + 1) * Real.sin θ ^ (2 * k + 1) =
      (n.factorial : ℝ) / (2 * (ascPochhammer ℝ (n + 1)).eval ((k : ℝ) + 1)) := by
  induction n generalizing k with
  | zero =>
    have hden : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (2 * k + 2) / ((2 * k + 2 : ℕ) : ℝ))
          (Real.cos θ * Real.sin θ ^ (2 * k + 1)) θ := by
      intro θ _
      have h1 := (Real.hasDerivAt_sin θ).pow (2 * k + 2)
      have h2 := h1.div_const ((2 * k + 2 : ℕ) : ℝ)
      convert h2 using 1
      rw [hpow]
      field_simp [hden]
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Real.cos θ * Real.sin θ ^ (2 * k + 1)) volume 0 (Real.pi / 2) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
    simp only [Nat.mul_zero, Nat.zero_add, pow_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Real.sin_pi_div_two, one_pow, Real.sin_zero,
      zero_pow (by omega : 2 * k + 2 ≠ 0), zero_div, sub_zero,
      Nat.factorial_zero, Nat.cast_one, ascPochhammer_one, Polynomial.eval_X]
    push_cast
    ring
  | succ n ih =>
    let u : ℝ → ℝ := fun θ ↦ Real.cos θ ^ (2 * n + 2)
    let u' : ℝ → ℝ := fun θ ↦
      -(((2 * n + 2 : ℕ) : ℝ) * Real.cos θ ^ (2 * n + 1) * Real.sin θ)
    let v : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (2 * k + 2) / ((2 * k + 2 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun θ ↦ Real.cos θ * Real.sin θ ^ (2 * k + 1)
    have hden : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow_n : 2 * n + 2 - 1 = 2 * n + 1 := by omega
    have hpow_k : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    have hu : ∀ θ ∈ Set.uIoo (0 : ℝ) (Real.pi / 2), HasDerivAt u (u' θ) θ := by
      intro θ _
      convert (Real.hasDerivAt_cos θ).pow (2 * n + 2) using 1
      dsimp only [u']
      rw [hpow_n]
      ring
    have hv : ∀ θ ∈ Set.uIoo (0 : ℝ) (Real.pi / 2), HasDerivAt v (v' θ) θ := by
      intro θ _
      have h1 := ((Real.hasDerivAt_sin θ).pow (2 * k + 2)).div_const ((2 * k + 2 : ℕ) : ℝ)
      convert h1 using 1
      dsimp only [v']
      rw [hpow_k]
      field_simp [hden]
    have hu_cont : ContinuousOn u (Set.uIcc 0 (Real.pi / 2)) := by fun_prop
    have hv_cont : ContinuousOn v (Set.uIcc 0 (Real.pi / 2)) := by fun_prop
    have hu'_int : IntervalIntegrable u' volume 0 (Real.pi / 2) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
    have hv'_int : IntervalIntegrable v' volume 0 (Real.pi / 2) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu hv hu'_int hv'_int
    have h_lhs_eq :
        (fun θ : ℝ ↦ u θ * v' θ) =
          fun θ : ℝ ↦ Real.cos θ ^ (2 * (n + 1) + 1) * Real.sin θ ^ (2 * k + 1) := by
      ext θ
      dsimp only [u, v']
      have hp : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
      rw [hp, pow_succ]
      ring
    have h_rhs_eq :
        (fun θ : ℝ ↦ u' θ * v θ) =
          fun θ : ℝ ↦ -(((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
            (Real.cos θ ^ (2 * n + 1) * Real.sin θ ^ (2 * (k + 1) + 1)) := by
      ext θ
      dsimp only [u', v]
      have hp : 2 * (k + 1) + 1 = 1 + (2 * k + 2) := by omega
      have hc1 : ((2 * n + 2 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      have hc2 : ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hp, pow_add, pow_one, hc1, hc2]
      field_simp [hk1]
      ring
    have hub : u (Real.pi / 2) = 0 := by
      dsimp only [u]
      rw [Real.cos_pi_div_two, zero_pow (by omega : 2 * n + 2 ≠ 0)]
    have hva : v 0 = 0 := by
      dsimp only [v]
      rw [Real.sin_zero, zero_pow (by omega : 2 * k + 2 ≠ 0), zero_div]
    have hpoch_lhs :
        (ascPochhammer ℝ (n + 1 + 1)).eval ((k : ℝ) + 1) =
          ((k : ℝ) + 1) * (ascPochhammer ℝ (n + 1)).eval ((k : ℝ) + 1 + 1) := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [← h_lhs_eq, hibp, hub, hva, zero_mul, mul_zero, sub_self, zero_sub, h_rhs_eq,
      intervalIntegral.integral_const_mul, ih (k + 1), Nat.factorial_succ, Nat.cast_mul,
      hpoch_lhs, hcast_k]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hpoch_ne : (ascPochhammer ℝ (n + 1)).eval ((k : ℝ) + 1 + 1) ≠ 0 :=
      (ascPochhammer_pos (n + 1) ((k : ℝ) + 1 + 1) (by positivity)).ne'
    field_simp [hk1, hpoch_ne]

private lemma quadrantBetaGaussianIntegral (n k : ℕ) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        p.1 * p.2 ^ (2 * k + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
          (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) ^ n =
      (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * k + 3) * Real.exp (-ρ ^ 2)) *
        ((n.factorial : ℝ) / (2 * (ascPochhammer ℝ (n + 1)).eval ((k : ℝ) + 1))) := by
  let Q : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let R : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)
  have hQ_meas : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioi
  have hR_meas : MeasurableSet R := measurableSet_Ioi.prod measurableSet_Ioo
  let f : ℝ × ℝ → ℝ := fun q ↦
    q.1 * q.2 ^ (2 * k + 1) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) *
      (q.1 ^ 2 / (q.1 ^ 2 + q.2 ^ 2)) ^ n
  rw [← integral_indicator hQ_meas, ← integral_comp_polarCoord_symm (Q.indicator f)]
  have hR_sub : R ⊆ polarCoord.target := by
    intro q hq
    refine ⟨hq.1, ⟨?_, ?_⟩⟩
    · linarith [Real.pi_pos, hq.2.1]
    · linarith [Real.pi_pos, hq.2.2]
  have h_on_target :
      Set.EqOn (fun q : ℝ × ℝ ↦ q.1 • (Q.indicator f) (polarCoord.symm q))
        (R.indicator fun q : ℝ × ℝ ↦
          (q.1 ^ (2 * k + 3) * Real.exp (-q.1 ^ 2)) *
            (Real.cos q.2 ^ (2 * n + 1) * Real.sin q.2 ^ (2 * k + 1)))
        polarCoord.target := by
    intro q hq
    have hρ : 0 < q.1 := hq.1
    have hθ_pi : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq.2
    have hmem_iff : polarCoord.symm q ∈ Q ↔ q ∈ R := by
      simp only [polarCoord_symm_apply, Q, R, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo,
        mul_pos_iff_of_pos_left hρ, hρ, true_and]
      constructor
      · rintro ⟨hcos, hsin⟩
        have hθ_pos : 0 < q.2 := by
          by_contra hle
          push Not at hle
          have hsin_le : Real.sin q.2 ≤ 0 :=
            Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hθ_pi.1.le
          linarith
        have hθ_lt : q.2 < Real.pi / 2 := by
          by_contra hge
          push Not at hge
          have hcos_le : Real.cos q.2 ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos, hθ_pi.2])
          linarith
        exact ⟨hθ_pos, hθ_lt⟩
      · rintro ⟨hθ_pos, hθ_lt⟩
        refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩,
          Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])⟩
    by_cases hqR : q ∈ R
    · have hqQ : (q.1 * Real.cos q.2, q.1 * Real.sin q.2) ∈ Q := by
        simpa only [polarCoord_symm_apply] using hmem_iff.mpr hqR
      simp only [polarCoord_symm_apply, Set.indicator_of_mem hqQ, Set.indicator_of_mem hqR,
        smul_eq_mul, f]
      have hpyth :
          (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
        calc
          (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 =
              q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
          _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hρ_ne : q.1 ≠ 0 := hρ.ne'
      rw [hpyth]
      have hquot : (q.1 * Real.cos q.2) ^ 2 / q.1 ^ 2 = Real.cos q.2 ^ 2 := by
        field_simp [hρ_ne]
      rw [hquot, ← pow_mul]
      have hp1 : 2 * k + 3 = 1 + 1 + (2 * k + 1) := by omega
      have hp2 : 2 * n + 1 = 1 + 2 * n := by omega
      rw [hp1, hp2, pow_add q.1 (1 + 1), pow_add q.1 1 1, pow_add (Real.cos q.2) 1 (2 * n)]
      simp only [pow_one]
      ring
    · have hqQ : (q.1 * Real.cos q.2, q.1 * Real.sin q.2) ∉ Q := by
        intro h
        exact hqR (hmem_iff.mp (by simpa only [polarCoord_symm_apply] using h))
      simp only [polarCoord_symm_apply, Set.indicator_of_notMem hqQ, Set.indicator_of_notMem hqR,
        smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h_on_target,
    setIntegral_indicator hR_meas, Set.inter_eq_right.mpr hR_sub]
  dsimp only [R]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul
      (fun ρ : ℝ ↦ ρ ^ (2 * k + 3) * Real.exp (-ρ ^ 2))
      (fun θ : ℝ ↦ Real.cos θ ^ (2 * n + 1) * Real.sin θ ^ (2 * k + 1)),
    integral_Ioc_eq_integral_Ioo.symm,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    integral_cos_pow_mul_sin_pow n k]

private lemma integrable_quadrant_weight (k : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ (2 * k + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s ^ 2)) (Set.Ioi (0 : ℝ)) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one (by norm_num : (-1 : ℝ) < 1)
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (2 * k + 1) * Real.exp (-t ^ 2)) (Set.Ioi (0 : ℝ)) := by
    have hs : (-1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]
    convert integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hs using 2 with t
    rw [Real.rpow_natCast, neg_one_mul]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  convert h1.mul_prod h2 using 2 with p
  rw [neg_add, Real.exp_add]
  ring

private lemma summable_twoF1_diag_one_abs (lam : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      |((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval lam * (ascPochhammer ℝ n).eval lam *
        ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹)| * (r ^ 2) ^ n) := by
  let a : ℕ → ℝ := fun n ↦
    |((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval lam * (ascPochhammer ℝ n).eval lam *
      ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹)| * (r ^ 2) ^ n
  change Summable a
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by dsimp only [a]; positivity
  by_cases hr_eq0 : r = 0
  · subst hr_eq0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [a, hn]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq0)
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    let q : ℝ := (1 + r ^ 2) / 2
    have hq_pos : 0 < q := by dsimp only [q]; linarith
    have hq_lt : q < 1 := by dsimp only [q]; linarith
    have hr2_lt_q : r ^ 2 < q := by dsimp only [q]; linarith
    have hq_div_gt : 1 < q / r ^ 2 := (one_lt_div hr2_pos).mpr hr2_lt_q
    let δ : ℝ := Real.sqrt (q / r ^ 2) - 1
    have hδ_pos : 0 < δ := by
      have h1 : (1 : ℝ) ^ 2 < q / r ^ 2 := by simpa using hq_div_gt
      have h2 : (1 : ℝ) < Real.sqrt (q / r ^ 2) := by simpa using Real.lt_sqrt_of_sq_lt h1
      exact sub_pos.mpr h2
    obtain ⟨N, hN⟩ := exists_nat_ge (|lam| / δ)
    have hN' : |lam| ≤ δ * (N : ℝ) := by
      have h := (div_le_iff₀ hδ_pos).mp hN
      linarith [mul_comm (N : ℝ) δ]
    have ha_succ : ∀ n : ℕ, N ≤ n → a (n + 1) ≤ q * a n := by
      intro n hn
      have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h_eq_mul :
          a (n + 1) = ((|lam + (n : ℝ)| / ((n : ℝ) + 1)) ^ 2 * r ^ 2) * a n := by
        dsimp only [a]
        rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_eval_one, ascPochhammer_eval_one,
          Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_right, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, pow_succ',
          mul_inv_rev]
        simp only [abs_mul, abs_inv, Nat.abs_cast, div_eq_mul_inv]
        push_cast
        ring
      have h_num_le : |lam + (n : ℝ)| ≤ (1 + δ) * ((n : ℝ) + 1) := by
        calc
          |lam + (n : ℝ)| ≤ |lam| + |(n : ℝ)| := abs_add_le _ _
          _ = |lam| + (n : ℝ) := by rw [Nat.abs_cast]
          _ ≤ δ * (N : ℝ) + (n : ℝ) := by linarith
          _ ≤ δ * ((n : ℝ) + 1) + ((n : ℝ) + 1) := by nlinarith
          _ = (1 + δ) * ((n : ℝ) + 1) := by ring
      have h_div_le : |lam + (n : ℝ)| / ((n : ℝ) + 1) ≤ Real.sqrt (q / r ^ 2) := by
        rw [div_le_iff₀ hn1_pos]
        have h1d : 1 + δ = Real.sqrt (q / r ^ 2) := by dsimp only [δ]; ring
        rwa [h1d] at h_num_le
      have h_sq_le : (|lam + (n : ℝ)| / ((n : ℝ) + 1)) ^ 2 ≤ q / r ^ 2 := by
        calc
          (|lam + (n : ℝ)| / ((n : ℝ) + 1)) ^ 2
            ≤ (Real.sqrt (q / r ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h_div_le 2
          _ = q / r ^ 2 := Real.sq_sqrt (by positivity)
      have h_ratio_le : (|lam + (n : ℝ)| / ((n : ℝ) + 1)) ^ 2 * r ^ 2 ≤ q := by
        calc
          (|lam + (n : ℝ)| / ((n : ℝ) + 1)) ^ 2 * r ^ 2
            ≤ (q / r ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right h_sq_le hr2_pos.le
          _ = q := div_mul_cancel₀ q hr2_pos.ne'
      rw [h_eq_mul]
      exact mul_le_mul_of_nonneg_right h_ratio_le (ha_nn n)
    have h_ind : ∀ m : ℕ, a (N + m) ≤ q ^ m * a N := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc
          a (N + (m + 1)) = a ((N + m) + 1) := by ring_nf
          _ ≤ q * a (N + m) := ha_succ (N + m) (Nat.le_add_right N m)
          _ ≤ q * (q ^ m * a N) := mul_le_mul_of_nonneg_left ih hq_pos.le
          _ = q ^ (m + 1) * a N := by rw [pow_succ']; ring
    have hgeom : Summable (fun m : ℕ ↦ q ^ m * a N) :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_right (a N)
    have hshift : Summable (fun m : ℕ ↦ a (m + N)) := by
      refine Summable.of_nonneg_of_le (fun m ↦ ha_nn _) (fun m ↦ ?_) hgeom
      rw [Nat.add_comm]
      exact h_ind m
    exact (summable_nat_add_iff N).mp hshift

/-- Quadrant Beta–Gaussian hypergeometric integral evaluating
`∫_{(0,∞)^2} s t^{2k+1} exp(-(s^2+t^2)) ₂F₁(λ, λ; 1; r^2 s^2 / (s^2+t^2)) ds dt`. -/
lemma integral_quadrant_twoF1 (lam : ℝ) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        p.1 * p.2 ^ (2 * k + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
          ₂F₁ lam lam 1 (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) =
      ((∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * k + 3) * Real.exp (-ρ ^ 2)) /
        (2 * ((k : ℝ) + 1))) * ₂F₁ lam lam ((k + 2 : ℕ) : ℝ) (r ^ 2) := by
  let Q : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let μQ : Measure (ℝ × ℝ) := volume.restrict Q
  let w : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 ^ (2 * k + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))
  let c : ℕ → ℝ := fun n ↦
    (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval lam * (ascPochhammer ℝ n).eval lam *
      ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    w p * (c n * (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) ^ n)
  let M : ℕ → ℝ × ℝ → ℝ := fun n p ↦ (|c n| * (r ^ 2) ^ n) * w p
  have hw_int : Integrable w μQ := integrable_quadrant_weight k
  have hc_sum : Summable (fun n : ℕ ↦ |c n| * (r ^ 2) ^ n) :=
    summable_twoF1_diag_one_abs lam hr0 hr1
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μQ := fun n ↦
    (by dsimp only [F, w]; measurability : Measurable (F n)).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ p ∂μQ, ‖F n p‖ ≤ M n p := by
    intro n
    rw [ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
    refine Filter.Eventually.of_forall fun p hp ↦ ?_
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hw_nn : 0 ≤ w p := by dsimp only [w]; positivity
    have hq_nn : 0 ≤ p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) := by positivity
    have hq_le : p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [sq_nonneg p.2]
    have hpow_le : (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) ^ n ≤ (r ^ 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (sq_nonneg r) hq_le) n
    dsimp only [F, M]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, abs_mul,
      abs_of_nonneg (pow_nonneg (mul_nonneg (sq_nonneg r) hq_nn) n)]
    calc
      w p * (|c n| * (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) ^ n)
        ≤ w p * (|c n| * (r ^ 2) ^ n) := by gcongr
      _ = (|c n| * (r ^ 2) ^ n) * w p := mul_comm _ _
  have hM_sum : ∀ᵐ p ∂μQ, Summable (fun n : ℕ ↦ M n p) :=
    Filter.Eventually.of_forall fun p ↦ hc_sum.mul_right (w p)
  have hM_int : Integrable (fun p : ℝ × ℝ ↦ ∑' n : ℕ, M n p) μQ := by
    have hrew : (fun p : ℝ × ℝ ↦ ∑' n : ℕ, M n p) =
        fun p ↦ (∑' n : ℕ, |c n| * (r ^ 2) ^ n) * w p := by
      ext p
      exact tsum_mul_right
    rw [hrew]
    exact hw_int.const_mul _
  have hF_lim : ∀ᵐ p ∂μQ, HasSum (fun n : ℕ ↦ F n p)
      (w p * ₂F₁ lam lam 1 (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)))) := by
    rw [ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
    refine Filter.Eventually.of_forall fun p hp ↦ ?_
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hq_nn : 0 ≤ p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) := by positivity
    have hq_le : p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [sq_nonneg p.2]
    have h_summable_x : Summable (fun n : ℕ ↦
        c n * (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) ^ n) := by
      refine Summable.of_norm_bounded hc_sum fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg (mul_nonneg (sq_nonneg r) hq_nn) n)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (sq_nonneg r) hq_nn)
          (mul_le_of_le_one_right (sq_nonneg r) hq_le) n)
        (abs_nonneg _)
    rw [twoF1_apply_eq_tsum]
    exact (h_summable_x.hasSum).mul_left (w p)
  have hdom := hasSum_integral_of_dominated_convergence M hF_meas hF_bound hM_sum hM_int hF_lim
  change ∫ p, w p * ₂F₁ lam lam 1 (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) ∂μQ = _
  rw [← hdom.tsum_eq, twoF1_apply_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h_term :
      ∫ p, F n p ∂μQ =
        (c n * (r ^ 2) ^ n) *
          ∫ p in Q, w p * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) ^ n := by
    have hrew :
        F n = fun p ↦ (c n * (r ^ 2) ^ n) * (w p * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) ^ n) := by
      ext p
      dsimp only [F]
      rw [mul_pow]
      ring
    rw [hrew, integral_const_mul]
  rw [h_term, quadrantBetaGaussianIntegral n k]
  dsimp only [c]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk1_ne : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have hpoch_ne : (ascPochhammer ℝ n).eval ((k + 2 : ℕ) : ℝ) ≠ 0 :=
    (ascPochhammer_pos n ((k + 2 : ℕ) : ℝ) (by positivity)).ne'
  have hpoch_succ :
      (ascPochhammer ℝ (n + 1)).eval ((k : ℝ) + 1) =
        ((k : ℝ) + 1) * (ascPochhammer ℝ n).eval ((k + 2 : ℕ) : ℝ) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hcast : ((k : ℝ) + 1 + 1) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
  rw [ascPochhammer_eval_one, hpoch_succ]
  field_simp [hfac_ne, hk1_ne, hpoch_ne]

/-- Integrability on `(0, ∞)^2` of the quadrant Beta–Gaussian hypergeometric integrand. -/
lemma integrableOn_quadrant_twoF1 (lam : ℝ) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        p.1 * p.2 ^ (2 * k + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
          ₂F₁ lam lam 1 (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  let Q : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let μQ : Measure (ℝ × ℝ) := volume.restrict Q
  let w : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 ^ (2 * k + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))
  let c : ℕ → ℝ := fun n ↦
    (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval lam * (ascPochhammer ℝ n).eval lam *
      ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹
  let M : ℕ → ℝ × ℝ → ℝ := fun n p ↦ (|c n| * (r ^ 2) ^ n) * w p
  have hw_int : Integrable w μQ := integrable_quadrant_weight k
  have hc_sum : Summable (fun n : ℕ ↦ |c n| * (r ^ 2) ^ n) :=
    summable_twoF1_diag_one_abs lam hr0 hr1
  have hM_int : Integrable (fun p : ℝ × ℝ ↦ ∑' n : ℕ, M n p) μQ := by
    have hrew : (fun p : ℝ × ℝ ↦ ∑' n : ℕ, M n p) =
        fun p ↦ (∑' n : ℕ, |c n| * (r ^ 2) ^ n) * w p := by
      ext p
      exact tsum_mul_right
    rw [hrew]
    exact hw_int.const_mul _
  have h_meas : Measurable
      (fun p : ℝ × ℝ ↦
        p.1 * p.2 ^ (2 * k + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
          ₂F₁ lam lam 1 (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)))) := by
    have h2f1_meas : Measurable
        (fun p : ℝ × ℝ ↦ ₂F₁ lam lam 1 (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)))) := by
      have hrew :
          (fun p : ℝ × ℝ ↦ ₂F₁ lam lam 1 (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)))) =
          fun p ↦ ∑' n : ℕ, c n * (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) ^ n := by
        ext p
        rw [twoF1_apply_eq_tsum]
      rw [hrew]
      refine Measurable.tsum fun n ↦ ?_
      measurability
    exact (by measurability : Measurable w).mul h2f1_meas
  refine hM_int.mono' h_meas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
  refine Filter.Eventually.of_forall fun p hp ↦ ?_
  have hp1 : 0 < p.1 := hp.1
  have hp2 : 0 < p.2 := hp.2
  have hw_nn : 0 ≤ w p := by dsimp only [w]; positivity
  have hq_nn : 0 ≤ p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) := by positivity
  have hq_le : p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [sq_nonneg p.2]
  have h_term_le : ∀ n : ℕ,
      |c n * (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) ^ n| ≤ |c n| * (r ^ 2) ^ n := by
    intro n
    rw [abs_mul, abs_of_nonneg (pow_nonneg (mul_nonneg (sq_nonneg r) hq_nn) n)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (sq_nonneg r) hq_nn)
        (mul_le_of_le_one_right (sq_nonneg r) hq_le) n)
      (abs_nonneg _)
  have h_summable_x : Summable (fun n : ℕ ↦
      c n * (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) ^ n) :=
    Summable.of_norm_bounded hc_sum fun n ↦ by rw [Real.norm_eq_abs]; exact h_term_le n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, twoF1_apply_eq_tsum, ← Real.norm_eq_abs]
  calc
    w p * ‖∑' n : ℕ, c n * (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) ^ n‖
      ≤ w p * ∑' n : ℕ, ‖c n * (r ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) ^ n‖ := by
        gcongr
        exact norm_tsum_le_tsum_norm h_summable_x.norm
    _ ≤ w p * ∑' n : ℕ, |c n| * (r ^ 2) ^ n := by
        refine mul_le_mul_of_nonneg_left
          (h_summable_x.norm.tsum_le_tsum (fun n ↦ ?_) hc_sum) hw_nn
        rw [Real.norm_eq_abs]
        exact h_term_le n
    _ = ∑' n : ℕ, M n p := by
        dsimp only [M]
        rw [tsum_mul_right, mul_comm]

/-- Orthogonal `ℂ`-linear isometry equivalence splitting off the `0`-th coordinate of
`EuclideanSpace ℂ (Fin (k + 2))`. -/
noncomputable def splitFinSucc (k : ℕ) :
    EuclideanSpace ℂ (Fin (k + 2)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × EuclideanSpace ℂ (Fin (k + 1))) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin (k + 1) ↦ x j.succ)
  invFun p := WithLp.toLp 2 (Fin.cases (WithLp.ofLp p).1 (fun j ↦ (WithLp.ofLp p).2 j))
  left_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective
    ext <;> simp
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    ext <;> simp
  norm_map' x := by
    have hsq :
        ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin (k + 1) ↦ x j.succ)‖ ^ 2 =
          ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
      conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp
    have h1 :
        ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin (k + 1) ↦ x j.succ)‖ = ‖x‖ := by
      nlinarith [norm_nonneg
        (WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin (k + 1) ↦ x j.succ)), norm_nonneg x]
    exact h1

@[simp]
lemma splitFinSucc_apply (k : ℕ) (x : EuclideanSpace ℂ (Fin (k + 2))) :
    splitFinSucc k x =
      WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin (k + 1) ↦ x j.succ) :=
  rfl

private noncomputable def complexToFinOne : ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1) where
  toFun w := WithLp.toLp 2 fun _ : Fin 1 ↦ w
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by
    ext i
    fin_cases i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' w := by
    have hsq : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ w : EuclideanSpace ℂ (Fin 1))‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    have h1 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ w : EuclideanSpace ℂ (Fin 1))‖ = ‖w‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 fun _ : Fin 1 ↦ w : EuclideanSpace ℂ (Fin 1)),
        norm_nonneg w]
    exact h1

private lemma complexToFinOne_apply (w : ℂ) (i : Fin 1) : complexToFinOne w i = w := rfl

/-- Spherical slice integral over `Metric.sphere (0 : ℂ) 1` evaluated via
`bergmanNormConst 1 lam (ρ ^ 2)`. -/
lemma integral_sphere_complex_kernel (lam : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ u : Metric.sphere (0 : ℂ) 1,
        ((1 - ρ ^ 2) / Complex.normSq (1 - (ρ : ℂ) * u.1)) ^ lam
          ∂((volume : Measure ℂ).toSphere) =
      (volume : Measure ℂ).toSphere.real Set.univ * bergmanNormConst 1 lam (ρ ^ 2) := by
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
  let L₁ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1) := restrictScalarsRealLi complexToFinOne
  have hmp_lin : MeasurePreserving (sphereLinearIsometryEquiv L₁)
      (volume : Measure ℂ).toSphere (volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere := by
    have hmp0 := L₁.measurePreserving
    refine ⟨(sphereLinearIsometryEquiv L₁).measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (sphereLinearIsometryEquiv L₁).measurable hs,
      (volume : Measure ℂ).toSphere_apply' ((sphereLinearIsometryEquiv L₁).measurable hs),
      (volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere_apply' hs, L₁.finrank_eq]
    congr 1
    have hset :
        Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ((sphereLinearIsometryEquiv L₁) ⁻¹' s)) =
          L₁ ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      constructor
      · rintro ⟨r, hr, _, ⟨⟨y, hy1⟩, hys, rfl⟩, rfl⟩
        have hLy1 : L₁ y ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, L₁.norm_map]
          rwa [Metric.mem_sphere, dist_zero_right] at hy1
        exact ⟨r, hr, L₁ y, ⟨⟨L₁ y, hLy1⟩, hys, rfl⟩, (L₁.map_smul r y).symm⟩
      · rintro ⟨r, hr, _, ⟨⟨w, hw1⟩, hws, rfl⟩, hLx⟩
        have hLw1 : L₁.symm w ∈ Metric.sphere (0 : ℂ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, L₁.symm.norm_map]
          rwa [Metric.mem_sphere, dist_zero_right] at hw1
        refine ⟨r, hr, L₁.symm w, ⟨⟨L₁.symm w, hLw1⟩, ?_, rfl⟩, ?_⟩
        · have heq : sphereLinearIsometryEquiv L₁ ⟨L₁.symm w, hLw1⟩ = ⟨w, hw1⟩ :=
            Subtype.ext (L₁.apply_symm_apply w)
          rw [Set.mem_preimage, heq]
          exact hws
        · have h1 := congr_arg L₁.symm hLx
          rw [L₁.symm.map_smul, L₁.symm_apply_apply] at h1
          exact h1
    rw [hset, hmp0.measure_preimage_emb L₁.toHomeomorph.measurableEmbedding]
  have huniv_eq :
      (volume : Measure ℂ).toSphere.real Set.univ =
        (volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere.real Set.univ := by
    rw [Measure.real_def, Measure.real_def, ← hmp_lin.map_eq,
      Measure.map_apply (sphereLinearIsometryEquiv L₁).measurable MeasurableSet.univ,
      Set.preimage_univ]
  have h1 := integral_exp_bergmanBusemann_one_radial lam hρ0 hρ1
  have hnn_inv : 0 ≤ ((volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere.real Set.univ)⁻¹ :=
    inv_nonneg.mpr ENNReal.toReal_nonneg
  rw [complexSphereProbMeasure, integral_smul_measure, ENNReal.toReal_ofReal hnn_inv,
    smul_eq_mul] at h1
  have hpos_univ : 0 < (volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere.real Set.univ := by
    have hne : (volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere ≠ 0 :=
      volume.toSphere_ne_zero
    exact ENNReal.toReal_pos (fun h ↦ hne (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)
  have h_one_sphere :
      ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1,
          Real.exp (lam * bergmanBusemann xi.1 (ρ • e₀))
            ∂((volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere) =
        (volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere.real Set.univ *
          bergmanNormConst 1 lam (ρ ^ 2) := by
    calc
      _ = (volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere.real Set.univ *
            ((volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere.real Set.univ)⁻¹ *
            ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1,
              Real.exp (lam * bergmanBusemann xi.1 (ρ • e₀))
                ∂((volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere) := by
          rw [mul_inv_cancel₀ hpos_univ.ne', one_mul]
      _ = (volume : Measure (EuclideanSpace ℂ (Fin 1))).toSphere.real Set.univ *
            bergmanNormConst 1 lam (ρ ^ 2) := by
          rw [mul_assoc, h1]
  have hemb_lin : MeasurableEmbedding (sphereLinearIsometryEquiv L₁) :=
    (sphereLinearIsometryEquiv L₁).measurableEmbedding
  have h_pullback := hmp_lin.integral_comp hemb_lin
    (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ↦
      Real.exp (lam * bergmanBusemann xi.1 (ρ • e₀)))
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [PiLp.norm_single, norm_one]
  have hre₀_lt : ‖ρ • e₀‖ < 1 := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hρ0]
    exact hρ1
  have hnorm_re₀ : ‖ρ • e₀‖ ^ 2 = ρ ^ 2 := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hρ0]
  have h_congr :
      (fun u : Metric.sphere (0 : ℂ) 1 ↦
        ((1 - ρ ^ 2) / Complex.normSq (1 - (ρ : ℂ) * u.1)) ^ lam) =
      fun u : Metric.sphere (0 : ℂ) 1 ↦
        Real.exp (lam * bergmanBusemann
          ((sphereLinearIsometryEquiv L₁ u).1) (ρ • e₀)) := by
    ext u
    have hu1 : ‖(sphereLinearIsometryEquiv L₁ u).1‖ = 1 := by simp
    rw [exp_mul_bergmanBusemann lam hre₀_lt hu1, hnorm_re₀]
    congr 2
    have hinner :
        @inner ℂ _ _ (ρ • e₀) ((sphereLinearIsometryEquiv L₁ u).1) = (ρ : ℂ) * u.1 := by
      rw [sphereLinearIsometryEquiv_apply_coe, restrictScalarsRealLi_apply, PiLp.inner_apply]
      simp [e₀, complexToFinOne_apply, mul_comm]
    rw [hinner]
  rw [h_congr, h_pullback, h_one_sphere, huniv_eq]

end BergmanSlice

end Papers.arxiv_2609_20410
