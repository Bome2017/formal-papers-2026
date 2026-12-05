module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Borković, Michael H. Gfrerer,
   Roger A. Sauer, "A computational model for short-range van der Waals interactions between
   beams and shells", arXiv:2602.24076 (v1), https://arxiv.org/abs/2602.24076v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytical van der Waals Interaction Potentials: Half-Spaces and Plates

This module formalizes the geometric domains, `SE(3)` rigid-motion invariance, exact 3D
point--half-space Bochner integrals, 5D tilted disk--half-space Bochner integrals, and 5D tilted
disk--infinite-plate Bochner integrals for van der Waals (`m = 6`) beam-shell interactions in
three-dimensional Euclidean space from Borković, Gfrerer, and Sauer (`arXiv:2602.24076v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24076.halfSpace3D`, `infinitePlate3D`, `sphericalShell3D`, `diskParam`:
  canonical 3D geometric domains and 2D-to-3D rigid disk parameterization.
* `Papers.arxiv_2602_24076.volumeIntegral_inv_rpow_isometry_add`,
  `Papers.arxiv_2602_24076.volumeIntegral_inv_zpow_isometry_add`:
  rigid-motion (`SE(3)`) invariance of 3D inverse-power volume integrals.
* `Papers.arxiv_2602_24076.integral_halfSpace3D_inv_pow_six`:
  exact 3D Bochner integral of `‖x - y‖ ^ (-6 : ℤ)` over an arbitrary oriented half-space.
* `Papers.arxiv_2602_24076.diskHalfSpaceLaw6`,
  `Papers.arxiv_2602_24076.integral_disk_halfSpace3D_inv_pow_six`:
  closed-form tilted disk--half-space law and proof that it equals the 5D Bochner integral.
* `Papers.arxiv_2602_24076.diskPlateLaw6`,
  `Papers.arxiv_2602_24076.integral_infinitePlate3D_eq_sub`,
  `Papers.arxiv_2602_24076.integral_disk_infinitePlate3D_inv_pow_six`:
  disk--infinite-plate subtraction law and 5D Bochner integral identity.

## Source correspondence

* Section 4.1 (`beamshell03.tex:1210-1250`): tilted disk--half-space and disk--infinite-plate
  van der Waals interaction laws.
-/

public section

namespace Papers.arxiv_2602_24076

open MeasureTheory Measure Set Filter Real InnerProductSpace WithLp
open scoped Topology RealInnerProductSpace Interval

/-! ### Section 1: Geometric 3D Domains and `SE(3)`-Invariant Integral Reductions -/

/-- Closed half-space `{y ∈ ℝ³ | ⟪y - p₀, n_HS⟫ ≤ 0}` with boundary point `p₀` and outward normal
`n_HS`. -/
def halfSpace3D (p₀ n_HS : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ⟪y - p₀, n_HS⟫ ≤ 0}

theorem halfSpace3D_def (p₀ n_HS : EuclideanSpace ℝ (Fin 3)) :
    halfSpace3D p₀ n_HS = {y | ⟪y - p₀, n_HS⟫ ≤ 0} := by rfl

@[simp, grind =]
theorem mem_halfSpace3D (p₀ n_HS y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ halfSpace3D p₀ n_HS ↔ ⟪y - p₀, n_HS⟫ ≤ 0 := by rfl

/-- Infinite flat plate `{y ∈ ℝ³ | |⟪y - p₀, n_HS⟫| ≤ h / 2}` of thickness `h` centered at midplane
point `p₀` with unit normal `n_HS`. -/
def infinitePlate3D (p₀ n_HS : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | |⟪y - p₀, n_HS⟫| ≤ h / 2}

theorem infinitePlate3D_def (p₀ n_HS : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    infinitePlate3D p₀ n_HS h = {y | |⟪y - p₀, n_HS⟫| ≤ h / 2} := by rfl

@[simp, grind =]
theorem mem_infinitePlate3D (p₀ n_HS : EuclideanSpace ℝ (Fin 3)) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ infinitePlate3D p₀ n_HS h ↔ |⟪y - p₀, n_HS⟫| ≤ h / 2 := by rfl

/-- Spherical shell `{y ∈ ℝ³ | R_SS - h / 2 ≤ ‖y - c‖ ≤ R_SS + h / 2}` of midsurface radius `R_SS`
and thickness `h` centered at `c`. -/
def sphericalShell3D (c : EuclideanSpace ℝ (Fin 3)) (R_SS h : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | R_SS - h / 2 ≤ ‖y - c‖ ∧ ‖y - c‖ ≤ R_SS + h / 2}

theorem sphericalShell3D_def (c : EuclideanSpace ℝ (Fin 3)) (R_SS h : ℝ) :
    sphericalShell3D c R_SS h = {y | R_SS - h / 2 ≤ ‖y - c‖ ∧ ‖y - c‖ ≤ R_SS + h / 2} := by rfl

@[simp, grind =]
theorem mem_sphericalShell3D (c : EuclideanSpace ℝ (Fin 3)) (R_SS h : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ sphericalShell3D c R_SS h ↔ R_SS - h / 2 ≤ ‖y - c‖ ∧ ‖y - c‖ ≤ R_SS + h / 2 := by rfl

/-- Isometric embedding of a 2D parameter vector `u ∈ ℝ²` into a 3D plane with center `c_D` and
in-plane spanning vectors `e₁, e₂`. -/
noncomputable def diskParam (c_D e₁ e₂ : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  c_D + u 0 • e₁ + u 1 • e₂

theorem diskParam_def (c_D e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)) :
    diskParam c_D e₁ e₂ u = c_D + u 0 • e₁ + u 1 • e₂ := by rfl

@[simp, grind =]
theorem diskParam_apply (c_D e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)) :
    diskParam c_D e₁ e₂ u = c_D + u 0 • e₁ + u 1 • e₂ := by rfl

/-- Evaluating `diskParam` at the origin `0` of `ℝ²` yields the disk center `c_D`. -/
@[grind =]
theorem diskParam_zero (c_D e₁ e₂ : EuclideanSpace ℝ (Fin 3)) :
    diskParam c_D e₁ e₂ 0 = c_D := by
  simp [diskParam]

/-- Rigid-motion (`SE(3)`) measurable equivalence `z ↦ R z + t` on `ℝ³`. -/
private noncomputable def rigidMotionMeasurableEquiv
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (t : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  R.toHomeomorph.toMeasurableEquiv.trans (Homeomorph.addRight t).toMeasurableEquiv

private theorem rigidMotionMeasurableEquiv_apply
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (t z : EuclideanSpace ℝ (Fin 3)) :
    rigidMotionMeasurableEquiv R t z = R z + t := rfl

private theorem measurePreserving_rigidMotion
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (t : EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (rigidMotionMeasurableEquiv R t) volume volume :=
  R.measurePreserving.trans (measurePreserving_add_right volume t)

/-- `SE(3)` rigid-motion invariance of 3D Bochner volume integrals with real-power distance
kernels: applying a linear isometry `R` and translation `t` to both the query point `x` and the
integration domain `S` preserves the integral. -/
theorem volumeIntegral_inv_rpow_isometry_add
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (t x : EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3))) (m : ℝ) :
    (∫ y in (fun z ↦ R z + t) '' S, ‖(R x + t) - y‖ ^ (-m)) =
      ∫ z in S, ‖x - z‖ ^ (-m) := by
  let φ := rigidMotionMeasurableEquiv R t
  have hmp : MeasurePreserving φ volume volume := measurePreserving_rigidMotion R t
  have himg : (fun z ↦ R z + t) '' S = φ.symm ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change φ.symm (φ z) ∈ S
      simpa using hz
    · intro hy
      exact ⟨φ.symm y, hy, φ.apply_symm_apply y⟩
  have hfun : (fun z ↦ ‖(R x + t) - φ z‖ ^ (-m)) = fun z ↦ ‖x - z‖ ^ (-m) := by
    ext z
    have hsub : (R x + t) - φ z = R (x - z) := by
      change (R x + t) - (R z + t) = R (x - z)
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hsub, LinearIsometryEquiv.norm_map]
  rw [himg, ← hmp.setIntegral_preimage_emb φ.measurableEmbedding, hfun]
  have hpre : φ ⁻¹' (φ.symm ⁻¹' S) = S := by
    ext z
    simp
  rw [hpre]

/-- `SE(3)` rigid-motion invariance of 3D Bochner volume integrals with integer-power distance
kernels `‖x - y‖ ^ (-m : ℤ)`. -/
theorem volumeIntegral_inv_zpow_isometry_add
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (t x : EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3))) (m : ℤ) :
    (∫ y in (fun z ↦ R z + t) '' S, ‖(R x + t) - y‖ ^ (-m)) =
      ∫ z in S, ‖x - z‖ ^ (-m) := by
  let φ := rigidMotionMeasurableEquiv R t
  have hmp : MeasurePreserving φ volume volume := measurePreserving_rigidMotion R t
  have himg : (fun z ↦ R z + t) '' S = φ.symm ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change φ.symm (φ z) ∈ S
      simpa using hz
    · intro hy
      exact ⟨φ.symm y, hy, φ.apply_symm_apply y⟩
  have hfun : (fun z ↦ ‖(R x + t) - φ z‖ ^ (-m)) = fun z ↦ ‖x - z‖ ^ (-m) := by
    ext z
    have hsub : (R x + t) - φ z = R (x - z) := by
      change (R x + t) - (R z + t) = R (x - z)
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hsub, LinearIsometryEquiv.norm_map]
  rw [himg, ← hmp.setIntegral_preimage_emb φ.measurableEmbedding, hfun]
  have hpre : φ ⁻¹' (φ.symm ⁻¹' S) = S := by
    ext z
    simp
  rw [hpre]

/-- Extending any unit vector `n_HS ∈ ℝ³` to a linear isometric equivalence sending the third
standard basis vector `e₃` to `n_HS`. -/
private theorem exists_linearIsometryEquiv_single_two
    {n_HS : EuclideanSpace ℝ (Fin 3)} (hn : ‖n_HS‖ = 1) :
    ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      R (EuclideanSpace.single 2 1) = n_HS := by
  have hn0 : n_HS ≠ 0 := by
    intro h0
    simp [h0] at hn
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let bPerp : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ n_HS)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton 2 hn0
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![bPerp 0, bPerp 1, n_HS]
  have hperp0' : ⟪n_HS, (bPerp 0 : EuclideanSpace ℝ (Fin 3))⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self n_HS) (bPerp 0).2
  have hperp1' : ⟪n_HS, (bPerp 1 : EuclideanSpace ℝ (Fin 3))⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self n_HS) (bPerp 1).2
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪(bPerp 0 : EuclideanSpace ℝ (Fin 3)), bPerp 0⟫ = 1
      exact bPerp.inner_eq_one 0
    · change ⟪(bPerp 0 : EuclideanSpace ℝ (Fin 3)), bPerp 1⟫ = 0
      exact bPerp.inner_eq_zero (by decide)
    · change ⟪(bPerp 0 : EuclideanSpace ℝ (Fin 3)), n_HS⟫ = 0
      rwa [real_inner_comm]
    · change ⟪(bPerp 1 : EuclideanSpace ℝ (Fin 3)), bPerp 0⟫ = 0
      exact bPerp.inner_eq_zero (by decide)
    · change ⟪(bPerp 1 : EuclideanSpace ℝ (Fin 3)), bPerp 1⟫ = 1
      exact bPerp.inner_eq_one 1
    · change ⟪(bPerp 1 : EuclideanSpace ℝ (Fin 3)), n_HS⟫ = 0
      rwa [real_inner_comm]
    · exact hperp0'
    · exact hperp1'
    · change ⟪n_HS, n_HS⟫ = 1
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
  let B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis
      (by simpa using hv)
  refine ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).equiv B (Equiv.refl (Fin 3)), ?_⟩
  have h2 := (EuclideanSpace.basisFun (Fin 3) ℝ).equiv_apply_basis B (Equiv.refl (Fin 3)) 2
  simpa [B, v] using h2

/-- Measurable volume-preserving equivalence `ℝ³ ≃ᵐ (ℝ × ℝ) × ℝ` splitting coordinates `(0, 1)`
and `2`. -/
private noncomputable def euclidean3DEquivPlaneProd :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans <|
      (MeasurableEquiv.prodComm).trans <|
        MeasurableEquiv.prodCongr (MeasurableEquiv.finTwoArrow) (MeasurableEquiv.refl ℝ)

private theorem measurePreserving_euclidean3DEquivPlaneProd :
    MeasurePreserving euclidean3DEquivPlaneProd volume volume := by
  unfold euclidean3DEquivPlaneProd
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans ?_
  refine Measure.measurePreserving_swap.trans ?_
  exact MeasurePreserving.prod (volume_preserving_finTwoArrow ℝ) (MeasurePreserving.id volume)

private theorem euclidean3DEquivPlaneProd_symm_apply (p : (ℝ × ℝ) × ℝ) :
    euclidean3DEquivPlaneProd.symm p = toLp 2 ![p.1.1, p.1.2, p.2] := by
  ext i
  fin_cases i <;> rfl

private theorem norm_sq_toLp_three (a b c : ℝ) :
    ‖(toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [add_assoc]

/-! ### Section 2: Exact 3D Point–Half-Space, 5D Tilted Disk–Half-Space & Disk–Plate Laws -/

private theorem hasDerivAt_radial_inv_pow_six (c r : ℝ) (hc : 0 < c) :
    HasDerivAt (fun x : ℝ ↦ -((4 * (x ^ 2 + c ^ 2) ^ 2)⁻¹))
      (r * (r ^ 2 + c ^ 2) ^ (-3 : ℤ)) r := by
  have hpos : 0 < r ^ 2 + c ^ 2 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + c ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (c ^ 2)
  have hpow2 : HasDerivAt (fun x : ℝ ↦ 4 * (x ^ 2 + c ^ 2) ^ 2)
      (4 * (2 * (r ^ 2 + c ^ 2) ^ 1 * (2 * r))) r := by
    simpa using ((hsq.pow 2).const_mul 4)
  have hinv := (hpow2.inv (by positivity)).neg
  refine hinv.congr_deriv ?_
  rw [zpow_neg]
  change -(-(4 * (2 * (r ^ 2 + c ^ 2) ^ 1 * (2 * r))) / (4 * (r ^ 2 + c ^ 2) ^ 2) ^ 2) =
    r * ((r ^ 2 + c ^ 2) ^ 3)⁻¹
  field_simp [hpos.ne']
  ring

private theorem integral_Ioi_radial_inv_pow_six {c : ℝ} (hc : 0 < c) :
    ∫ r in Ioi (0 : ℝ), r * (r ^ 2 + c ^ 2) ^ (-3 : ℤ) = (4 * c ^ 4)⁻¹ := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -((4 * (x ^ 2 + c ^ 2) ^ 2)⁻¹))
        (r * (r ^ 2 + c ^ 2) ^ (-3 : ℤ)) r :=
    fun r _ ↦ hasDerivAt_radial_inv_pow_six c r hc
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * (r ^ 2 + c ^ 2) ^ (-3 : ℤ) := by
    intro r hr
    have hr0 : 0 ≤ r := hr.out.le
    positivity
  have htend : Tendsto (fun x : ℝ ↦ -((4 * (x ^ 2 + c ^ 2) ^ 2)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 4 * (x ^ 2 + c ^ 2) ^ 2) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) ?_
      exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_add tendsto_const_nhds)
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  ring

private theorem integral_plane_inv_pow_six (x₀ x₁ c : ℝ) (hc : 0 < c) :
    ∫ q : ℝ × ℝ, ((x₀ - q.1) ^ 2 + (x₁ - q.2) ^ 2 + c ^ 2) ^ (-3 : ℤ) =
      π / (2 * c ^ 4) := by
  have htrans :
      (∫ q : ℝ × ℝ, ((x₀ - q.1) ^ 2 + (x₁ - q.2) ^ 2 + c ^ 2) ^ (-3 : ℤ)) =
        ∫ q : ℝ × ℝ, (q.1 ^ 2 + q.2 ^ 2 + c ^ 2) ^ (-3 : ℤ) := by
    let e := (Homeomorph.subLeft (x₀, x₁)).toMeasurableEquiv
    have hmp : MeasurePreserving e volume volume :=
      Measure.measurePreserving_sub_left volume (x₀, x₁)
    rw [← hmp.integral_comp e.measurableEmbedding]
    congr 1 with q
    simp [e]
  rw [htrans, ← integral_comp_polarCoord_symm]
  have hcongr :
      (∫ p in polarCoord.target,
        p.1 • ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + c ^ 2) ^ (-3 : ℤ)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        (p.1 * (p.1 ^ 2 + c ^ 2) ^ (-3 : ℤ)) * (1 : ℝ) := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (isOpen_Ioi.prod isOpen_Ioo).measurableSet fun p _ ↦ ?_
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    have htrig : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
      calc (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2
        _ = p.1 ^ 2 * (cos p.2 ^ 2 + sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
    rw [htrig]
  rw [hcongr]
  have hprod :
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        (p.1 * (p.1 ^ 2 + c ^ 2) ^ (-3 : ℤ)) * (1 : ℝ)) =
      (∫ r in Ioi (0 : ℝ), r * (r ^ 2 + c ^ 2) ^ (-3 : ℤ)) *
        (∫ _ in Ioo (-π) π, (1 : ℝ)) :=
    setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun r : ℝ ↦ r * (r ^ 2 + c ^ 2) ^ (-3 : ℤ)) (fun _ : ℝ ↦ (1 : ℝ))
      (Ioi (0 : ℝ)) (Ioo (-π) π)
  rw [hprod, integral_Ioi_radial_inv_pow_six hc]
  simp only [MeasureTheory.integral_const, MeasurableSet.univ, measureReal_restrict_apply,
    univ_inter, Real.volume_real_Ioo, sub_neg_eq_add, smul_eq_mul, mul_one]
  rw [max_eq_left (by positivity : 0 ≤ π + π)]
  ring

private theorem integrable_plane_inv_pow_six (x₀ x₁ c : ℝ) (hc : 0 < c) :
    Integrable (fun q : ℝ × ℝ ↦ ((x₀ - q.1) ^ 2 + (x₁ - q.2) ^ 2 + c ^ 2) ^ (-3 : ℤ)) := by
  have hint := integral_plane_inv_pow_six x₀ x₁ c hc
  by_contra hnot
  have hzero : ∫ q : ℝ × ℝ, ((x₀ - q.1) ^ 2 + (x₁ - q.2) ^ 2 + c ^ 2) ^ (-3 : ℤ) = 0 :=
    integral_undef hnot
  have hpos : 0 < π / (2 * c ^ 4) := by positivity
  linarith

private theorem hasDerivAt_halfSpace_slice (z₀ z : ℝ) (hz : z ≤ 0) (hz₀ : 0 < z₀) :
    HasDerivAt (fun w : ℝ ↦ π / (6 * (z₀ - w) ^ 3)) (π / (2 * (z₀ - z) ^ 4)) z := by
  have hpos : 0 < z₀ - z := by linarith
  have hsub : HasDerivAt (fun w : ℝ ↦ z₀ - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub z₀
  have hpow : HasDerivAt (fun w : ℝ ↦ 6 * (z₀ - w) ^ 3)
      (6 * (3 * (z₀ - z) ^ 2 * (-1))) z := by
    simpa using (hsub.pow 3).const_mul 6
  refine ((hpow.inv (by positivity)).const_mul π).congr_deriv ?_
  field_simp [hpos.ne']
  ring

private theorem tendsto_halfSpace_slice_atBot (z₀ : ℝ) :
    Tendsto (fun w : ℝ ↦ π / (6 * (z₀ - w) ^ 3)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ ↦ 6 * (z₀ - w) ^ 3) atBot atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    refine (tendsto_pow_atTop (by decide : 3 ≠ 0) |>.comp (f := fun w : ℝ ↦ z₀ - w) ?_)
    have hsub : (fun w : ℝ ↦ z₀ - w) = fun w : ℝ ↦ z₀ + -w := by
      ext w
      ring
    rw [hsub]
    exact tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)

private theorem integrableOn_Iic_halfSpace_slice {z₀ : ℝ} (hz₀ : 0 < z₀) :
    IntegrableOn (fun z : ℝ ↦ π / (2 * (z₀ - z) ^ 4)) (Iic (0 : ℝ)) := by
  let negE := (Homeomorph.neg ℝ).toMeasurableEquiv
  have hmp : MeasurePreserving negE volume volume := Measure.measurePreserving_neg volume
  have hset : Iic (0 : ℝ) = negE.symm ⁻¹' Ici (0 : ℝ) := by
    ext z
    simp [negE]
  rw [hset, ← hmp.integrableOn_comp_preimage negE.measurableEmbedding]
  have hpre : negE ⁻¹' (negE.symm ⁻¹' Ici (0 : ℝ)) = Ici (0 : ℝ) := by
    ext z
    simp
  rw [hpre, integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_deriv_of_nonneg' (l := 0)
    (g := fun u : ℝ ↦ -(π / (6 * (z₀ + u) ^ 3)))
    (fun u hu ↦ ?_) (fun u hu ↦ ?_) ?_
  · have hu' : -u ≤ 0 := by linarith [show 0 ≤ u from hu]
    have hd := ((hasDerivAt_halfSpace_slice z₀ (-u) hu' hz₀).comp u (hasDerivAt_neg u)).neg
    have hfeq : (-(fun w ↦ π / (6 * (z₀ - w) ^ 3)) ∘ Neg.neg) =
        fun u : ℝ ↦ -(π / (6 * (z₀ + u) ^ 3)) := by
      ext v
      simp [sub_neg_eq_add]
    rw [hfeq] at hd
    simpa [negE, sub_neg_eq_add] using hd
  · dsimp only [Function.comp_apply]
    have hpos : 0 < z₀ - negE u := by
      change 0 < z₀ - -u
      linarith [hu.out]
    positivity
  · have ht := ((tendsto_halfSpace_slice_atBot z₀).comp tendsto_neg_atTop_atBot).neg
    have hfeq : (fun x : ℝ ↦ -(π / (6 * (z₀ - -x) ^ 3))) =
        fun u : ℝ ↦ -(π / (6 * (z₀ + u) ^ 3)) := by
      ext v
      simp [sub_neg_eq_add]
    simpa [hfeq] using ht

private theorem integral_Iic_halfSpace_slice {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ∫ z in Iic (0 : ℝ), π / (2 * (z₀ - z) ^ 4) = π / (6 * z₀ ^ 3) := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun z hz ↦ hasDerivAt_halfSpace_slice z₀ z hz hz₀)
    (integrableOn_Iic_halfSpace_slice hz₀)
    (tendsto_halfSpace_slice_atBot z₀)]
  simp

private theorem integral_canonical_halfSpace3D_inv_pow_six
    (x : EuclideanSpace ℝ (Fin 3)) (hx : 0 < x 2) :
    ∫ y in halfSpace3D 0 (EuclideanSpace.single 2 1), ‖x - y‖ ^ (-6 : ℤ) =
      π / (6 * (x 2) ^ 3) := by
  let ψ := euclidean3DEquivPlaneProd
  have hmp : MeasurePreserving ψ.symm volume volume :=
    measurePreserving_euclidean3DEquivPlaneProd.symm
  have hset : ψ.symm ⁻¹' halfSpace3D 0 (EuclideanSpace.single 2 1) =
      (univ : Set (ℝ × ℝ)) ×ˢ Iic (0 : ℝ) := by
    ext ⟨q, z⟩
    simp only [ψ, halfSpace3D, mem_preimage, mem_ofPred_eq, sub_zero,
      euclidean3DEquivPlaneProd_symm_apply, mem_prod, mem_univ, true_and, mem_Iic]
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    simp
  rw [← hmp.setIntegral_preimage_emb ψ.symm.measurableEmbedding, hset]
  have hkern : EqOn
      (fun p : (ℝ × ℝ) × ℝ ↦ ‖x - ψ.symm p‖ ^ (-6 : ℤ))
      (fun p : (ℝ × ℝ) × ℝ ↦
        ((x 0 - p.1.1) ^ 2 + (x 1 - p.1.2) ^ 2 + (x 2 - p.2) ^ 2) ^ (-3 : ℤ))
      ((univ : Set (ℝ × ℝ)) ×ˢ Iic (0 : ℝ)) := by
    intro ⟨q, z⟩ _
    have hdiff : x - ψ.symm (q, z) = toLp 2 ![x 0 - q.1, x 1 - q.2, x 2 - z] := by
      ext i
      fin_cases i <;> simp [ψ, euclidean3DEquivPlaneProd_symm_apply]
    have hnsq : ‖x - ψ.symm (q, z)‖ ^ 2 =
        (x 0 - q.1) ^ 2 + (x 1 - q.2) ^ 2 + (x 2 - z) ^ 2 := by
      rw [hdiff, norm_sq_toLp_three]
    calc ‖x - ψ.symm (q, z)‖ ^ (-6 : ℤ)
      _ = (‖x - ψ.symm (q, z)‖ ^ 2) ^ (-3 : ℤ) := by
        rw [← zpow_natCast ‖x - ψ.symm (q, z)‖ 2, ← zpow_mul]
        norm_num
      _ = ((x 0 - q.1) ^ 2 + (x 1 - q.2) ^ 2 + (x 2 - z) ^ 2) ^ (-3 : ℤ) := by rw [hnsq]
  rw [setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Iic) hkern]
  have hint_prod : IntegrableOn
      (fun p : (ℝ × ℝ) × ℝ ↦
        ((x 0 - p.1.1) ^ 2 + (x 1 - p.1.2) ^ 2 + (x 2 - p.2) ^ 2) ^ (-3 : ℤ))
      ((univ : Set (ℝ × ℝ)) ×ˢ Iic (0 : ℝ)) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, restrict_univ, integrable_prod_iff']
    · refine ⟨?_, ?_⟩
      · refine (ae_restrict_mem measurableSet_Iic).mono fun z hz ↦ ?_
        exact integrable_plane_inv_pow_six (x 0) (x 1) (x 2 - z)
          (by linarith [show z ≤ 0 from hz])
      · refine (integrableOn_Iic_halfSpace_slice hx).congr_fun (fun z hz ↦ ?_) measurableSet_Iic
        have hpos : 0 < x 2 - z := by linarith [show z ≤ 0 from hz]
        have hnn : ∀ q : ℝ × ℝ,
            0 ≤ ((x 0 - q.1) ^ 2 + (x 1 - q.2) ^ 2 + (x 2 - z) ^ 2) ^ (-3 : ℤ) :=
          fun _ ↦ by positivity
        simp_rw [Real.norm_of_nonneg (hnn _)]
        exact (integral_plane_inv_pow_six (x 0) (x 1) (x 2 - z) hpos).symm
    · have hbase : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
          ((x 0 - p.1.1) ^ 2 + (x 1 - p.1.2) ^ 2 + (x 2 - p.2) ^ 2) ^ 3) := by fun_prop
      have hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
          (((x 0 - p.1.1) ^ 2 + (x 1 - p.1.2) ^ 2 + (x 2 - p.2) ^ 2) ^ 3)⁻¹) :=
        hbase.measurable.inv
      exact hmeas.aestronglyMeasurable
  rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
  rw [show (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume from rfl]
  rw [← Measure.prod_restrict, integral_prod_symm _ hint_prod]
  simp only [setIntegral_univ]
  have hslice : ∀ z ∈ Iic (0 : ℝ),
      (∫ q : ℝ × ℝ, ((x 0 - q.1) ^ 2 + (x 1 - q.2) ^ 2 + (x 2 - z) ^ 2) ^ (-3 : ℤ)) =
        π / (2 * (x 2 - z) ^ 4) :=
    fun z hz ↦ integral_plane_inv_pow_six (x 0) (x 1) (x 2 - z) (by linarith [show z ≤ 0 from hz])
  rw [setIntegral_congr_fun measurableSet_Iic hslice, integral_Iic_halfSpace_slice hx]

/-- Exact 3D Bochner integral of the inverse-sixth-power van der Waals kernel over an arbitrary
oriented half-space `halfSpace3D p₀ n_HS` (`‖n_HS‖ = 1`) for any exterior point `x` at positive
signed distance `⟪x - p₀, n_HS⟫ > 0`. -/
theorem integral_halfSpace3D_inv_pow_six
    (p₀ n_HS x : EuclideanSpace ℝ (Fin 3)) (hn : ‖n_HS‖ = 1) (hx : 0 < ⟪x - p₀, n_HS⟫) :
    ∫ y in halfSpace3D p₀ n_HS, ‖x - y‖ ^ (-6 : ℤ) =
      π / (6 * ⟪x - p₀, n_HS⟫ ^ 3) := by
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_single_two hn
  have hS : halfSpace3D p₀ n_HS =
      (fun z ↦ R z + p₀) '' halfSpace3D 0 (EuclideanSpace.single 2 1) := by
    ext y
    constructor
    · intro hy
      refine ⟨R.symm (y - p₀), ?_, by simp⟩
      simp only [mem_halfSpace3D, sub_zero] at hy ⊢
      rw [← R.inner_map_map, R.apply_symm_apply, hR]
      exact hy
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_halfSpace3D, add_sub_cancel_right]
      rw [← hR, R.inner_map_map]
      simpa using hz
  let x' := R.symm (x - p₀)
  have hx_eq : x = R x' + p₀ := by simp [x']
  have hx'2 : x' 2 = ⟪x - p₀, n_HS⟫ := by
    calc x' 2 = ⟪x', EuclideanSpace.single 2 1⟫ := by
          rw [real_inner_comm, EuclideanSpace.inner_single_left]
          simp
      _ = ⟪R x', R (EuclideanSpace.single 2 1)⟫ := (R.inner_map_map _ _).symm
      _ = ⟪x - p₀, n_HS⟫ := by simp [x', hR]
  conv_lhs => rw [hS, hx_eq, volumeIntegral_inv_zpow_isometry_add]
  rw [integral_canonical_halfSpace3D_inv_pow_six x' (hx'2.symm ▸ hx), hx'2]

private theorem integrableOn_halfSpace3D_inv_pow_six
    {p₀ n_HS x : EuclideanSpace ℝ (Fin 3)} (hn : ‖n_HS‖ = 1) (hx : 0 < ⟪x - p₀, n_HS⟫) :
    IntegrableOn (fun y ↦ ‖x - y‖ ^ (-6 : ℤ)) (halfSpace3D p₀ n_HS) := by
  have hint := integral_halfSpace3D_inv_pow_six p₀ n_HS x hn hx
  by_contra hnot
  have hzero : ∫ y in halfSpace3D p₀ n_HS, ‖x - y‖ ^ (-6 : ℤ) = 0 :=
    integral_undef hnot
  have hpos : 0 < π / (6 * ⟪x - p₀, n_HS⟫ ^ 3) := by positivity
  linarith

/-- Smooth global angular phase `ψ(k, θ) = 2 * arctan((tan(θ / 2) + k) / √(1 - k ^ 2))` on
`[-π / 2, π / 2]` for `|k| < 1`, eliminating half-angle improper singularities at `±π / 2`. -/
private noncomputable def smoothAnglePhase (k θ : ℝ) : ℝ :=
  2 * arctan ((tan (θ / 2) + k) / √(1 - k ^ 2))

private theorem cos_half_pos_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (π / 2)) :
    0 < cos (θ / 2) := by
  apply cos_pos_of_mem_Ioo
  constructor <;> linarith [hθ.1, hθ.2, pi_pos]

private theorem hasDerivAt_smoothAnglePhase {k θ : ℝ} (hk : k ^ 2 < 1)
    (hθ : θ ∈ Icc (-(π / 2)) (π / 2)) :
    HasDerivAt (smoothAnglePhase k) (√(1 - k ^ 2) / (1 + k * sin θ)) θ := by
  have hs_sq : 0 < 1 - k ^ 2 := sub_pos.mpr hk
  have hs : 0 < √(1 - k ^ 2) := Real.sqrt_pos.mpr hs_sq
  have hc : 0 < cos (θ / 2) := cos_half_pos_of_mem_Icc hθ
  have hhalf : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have htan : HasDerivAt (fun x : ℝ ↦ tan (x / 2))
      ((1 / cos (θ / 2) ^ 2) * (1 / 2)) θ :=
    HasDerivAt.comp (h₂ := tan) θ (Real.hasDerivAt_tan hc.ne') hhalf
  have hlin : HasDerivAt (fun x : ℝ ↦ (tan (x / 2) + k) / √(1 - k ^ 2))
      (((1 / cos (θ / 2) ^ 2) * (1 / 2)) / √(1 - k ^ 2)) θ :=
    (htan.add_const k).div_const (√(1 - k ^ 2))
  have harc := (hlin.arctan).const_mul 2
  refine harc.congr_deriv ?_
  have hsin : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, sin_two_mul]
  have htan_def : tan (θ / 2) = sin (θ / 2) / cos (θ / 2) := tan_eq_sin_div_cos (θ / 2)
  have hsq_s : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hs_sq.le
  have hcos_sin : cos (θ / 2) ^ 2 + sin (θ / 2) ^ 2 = 1 := cos_sq_add_sin_sq (θ / 2)
  have h1k : 0 < 1 + k * sin θ := by
    have hmul : |k * sin θ| < 1 := by
      rw [abs_mul]
      have hk_lt : |k| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      nlinarith [abs_sin_le_one θ, abs_nonneg k, abs_nonneg (sin θ)]
    linarith [abs_lt.mp hmul]
  have hden_eq : 1 + ((tan (θ / 2) + k) / √(1 - k ^ 2)) ^ 2 =
      (1 + k * sin θ) / ((1 - k ^ 2) * cos (θ / 2) ^ 2) := by
    rw [htan_def, hsin, div_pow, hsq_s]
    field_simp [hc.ne', hs_sq.ne']
    linear_combination hcos_sin
  rw [hden_eq, one_div_div]
  have hfinal : 2 * ((1 - k ^ 2) * cos (θ / 2) ^ 2 / (1 + k * sin θ) *
      (1 / cos (θ / 2) ^ 2 * (1 / 2) / √(1 - k ^ 2))) * √(1 - k ^ 2) =
      (√(1 - k ^ 2) / (1 + k * sin θ)) * √(1 - k ^ 2) := by
    field_simp [hc.ne', hs.ne', h1k.ne']
    rw [hsq_s]
  exact mul_right_cancel₀ hs.ne' hfinal

private theorem smoothAnglePhase_sub_endpoints {k : ℝ} (hk : k ^ 2 < 1) :
    smoothAnglePhase k (π / 2) - smoothAnglePhase k (-(π / 2)) = π := by
  have hk1 : -1 < k := by nlinarith
  have hk2 : k < 1 := by nlinarith
  have h1k_pos : 0 < 1 + k := by linarith
  have hs_pos : 0 < √(1 - k ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hpos1 : 0 < (1 + k) / √(1 - k ^ 2) := div_pos h1k_pos hs_pos
  have hinv : ((1 - k) / √(1 - k ^ 2)) = ((1 + k) / √(1 - k ^ 2))⁻¹ := by
    rw [inv_div]
    have hsq : √(1 - k ^ 2) ^ 2 = (1 - k) * (1 + k) := by
      rw [Real.sq_sqrt (by linarith)]
      ring
    field_simp [hs_pos.ne', h1k_pos.ne']
    linarith
  simp only [smoothAnglePhase]
  rw [show (π / 2) / 2 = π / 4 by ring, show -(π / 2) / 2 = -(π / 4) by ring,
    tan_pi_div_four, tan_neg, tan_pi_div_four,
    show (-1 + k) / √(1 - k ^ 2) = -((1 - k) / √(1 - k ^ 2)) by ring,
    arctan_neg, hinv, arctan_inv_of_pos hpos1]
  ring

private theorem integral_cos_sq_div_one_add_mul_sin_cube {k : ℝ} (hk : k ^ 2 < 1) :
    ∫ θ in (-(π / 2))..(π / 2), cos θ ^ 2 / (1 + k * sin θ) ^ 3 =
      π / (2 * √(1 - k ^ 2) ^ 3) := by
  have hs_sq : 0 < 1 - k ^ 2 := sub_pos.mpr hk
  have hs : 0 < √(1 - k ^ 2) := Real.sqrt_pos.mpr hs_sq
  let F : ℝ → ℝ := fun θ ↦
    cos θ * (k + sin θ) / (2 * (1 - k ^ 2) * (1 + k * sin θ) ^ 2) +
      smoothAnglePhase k θ / (2 * √(1 - k ^ 2) ^ 3)
  have hderiv : ∀ θ ∈ uIcc (-(π / 2)) (π / 2),
      HasDerivAt F (cos θ ^ 2 / (1 + k * sin θ) ^ 3) θ := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [pi_pos])] at hθ
    have h1k : 0 < 1 + k * sin θ := by
      have hmul : |k * sin θ| < 1 := by
        rw [abs_mul]
        have hk_abs : |k| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        nlinarith [abs_sin_le_one θ, abs_nonneg k, abs_nonneg (sin θ)]
      linarith [abs_lt.mp hmul]
    have hnum : HasDerivAt (fun x : ℝ ↦ cos x * (k + sin x))
        (-sin θ * (k + sin θ) + cos θ * cos θ) θ :=
      (hasDerivAt_cos θ).mul ((hasDerivAt_sin θ).const_add k)
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * (1 - k ^ 2) * (1 + k * sin x) ^ 2)
        (2 * (1 - k ^ 2) * (2 * (1 + k * sin θ) ^ 1 * (k * cos θ))) θ := by
      simpa using (((((hasDerivAt_sin θ).const_mul k).const_add 1).pow 2).const_mul
        (2 * (1 - k ^ 2)))
    have hrat := hnum.div hden (by positivity)
    have hphase := (hasDerivAt_smoothAnglePhase hk hθ).div_const (2 * √(1 - k ^ 2) ^ 3)
    refine (hrat.add hphase).congr_deriv ?_
    have hsq_s : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hs_sq.le
    have hcs : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [cos_sq_add_sin_sq θ]
    have hphase_eq : √(1 - k ^ 2) / (1 + k * sin θ) / (2 * √(1 - k ^ 2) ^ 3) =
        (1 + k * sin θ) ^ 2 / (2 * (1 - k ^ 2) * (1 + k * sin θ) ^ 3) := by
      rw [div_div, show √(1 - k ^ 2) ^ 3 = √(1 - k ^ 2) * √(1 - k ^ 2) ^ 2 by ring, hsq_s]
      field_simp [hs.ne', hs_sq.ne', h1k.ne']
    have hrat_eq : ((-sin θ * (k + sin θ) + cos θ * cos θ) *
          (2 * (1 - k ^ 2) * (1 + k * sin θ) ^ 2) -
        cos θ * (k + sin θ) * (2 * (1 - k ^ 2) * (2 * (1 + k * sin θ) ^ 1 * (k * cos θ)))) /
        (2 * (1 - k ^ 2) * (1 + k * sin θ) ^ 2) ^ 2 =
        ((-sin θ * (k + sin θ) + cos θ ^ 2) * (1 + k * sin θ) -
          2 * k * cos θ ^ 2 * (k + sin θ)) / (2 * (1 - k ^ 2) * (1 + k * sin θ) ^ 3) := by
      field_simp [hs_sq.ne', h1k.ne']
    rw [hrat_eq, hphase_eq, ← add_div, div_eq_div_iff (by positivity) (by positivity)]
    rw [hcs]
    ring
  have hint : IntervalIntegrable (fun θ ↦ cos θ ^ 2 / (1 + k * sin θ) ^ 3)
      volume (-(π / 2)) (π / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith [pi_pos])]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ ↦ ?_
    have hmul : |k * sin θ| < 1 := by
      rw [abs_mul]
      have hk_abs : |k| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      nlinarith [abs_sin_le_one θ, abs_nonneg k, abs_nonneg (sin θ)]
    have h1k : 0 < 1 + k * sin θ := by linarith [abs_lt.mp hmul]
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, cos_pi_div_two, cos_neg, zero_mul, zero_div, zero_add]
  rw [← sub_div, smoothAnglePhase_sub_endpoints hk]

/-- Closed-form tilted disk--half-space van der Waals (`m = 6`) interaction law:
`Π_{D-HS}^6(d_HS, α) = (π^2 * R_B^2) / (6 * (d_HS^2 - R_B^2 * cos^2 α)^(3/2))`. -/
noncomputable def diskHalfSpaceLaw6 (R_B d_HS cosα : ℝ) : ℝ :=
  (π ^ 2 * R_B ^ 2) / (6 * (d_HS ^ 2 - R_B ^ 2 * cosα ^ 2) ^ ((3 : ℝ) / 2))

theorem diskHalfSpaceLaw6_def (R_B d_HS cosα : ℝ) :
    diskHalfSpaceLaw6 R_B d_HS cosα =
      (π ^ 2 * R_B ^ 2) / (6 * (d_HS ^ 2 - R_B ^ 2 * cosα ^ 2) ^ ((3 : ℝ) / 2)) := by rfl

@[simp, grind =]
theorem diskHalfSpaceLaw6_apply (R_B d_HS cosα : ℝ) :
    diskHalfSpaceLaw6 R_B d_HS cosα =
      (π ^ 2 * R_B ^ 2) / (6 * (d_HS ^ 2 - R_B ^ 2 * cosα ^ 2) ^ ((3 : ℝ) / 2)) := by rfl

/-- Gap-parameterized identity for `diskHalfSpaceLaw6` with `d_HS = g + R_B * cosα`. -/
theorem diskHalfSpaceLaw6_gap_eq (R_B g cosα : ℝ) :
    diskHalfSpaceLaw6 R_B (g + R_B * cosα) cosα =
      (π ^ 2 * R_B ^ 2) / (6 * (g ^ 2 + 2 * g * R_B * cosα) ^ ((3 : ℝ) / 2)) := by
  simp only [diskHalfSpaceLaw6_def]
  congr 3
  ring

private theorem rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = √x ^ 3 := by
  rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
    Real.rpow_mul hx, Real.rpow_natCast, Real.sqrt_eq_rpow]

private theorem integral_disk_chord_inv_cube
    {R_B d_HS cosα : ℝ} (hR : 0 < R_B) (hgap : R_B * |cosα| < d_HS) :
    ∫ u₀ in (-R_B)..R_B,
      2 * √(R_B ^ 2 - u₀ ^ 2) * (π / (6 * (d_HS + u₀ * cosα) ^ 3)) =
      diskHalfSpaceLaw6 R_B d_HS cosα := by
  have hd_pos : 0 < d_HS := by
    have : 0 ≤ R_B * |cosα| := by positivity
    linarith
  let k : ℝ := R_B * cosα / d_HS
  have hk_abs : |k| < 1 := by
    simp only [k, abs_div, abs_mul, abs_of_pos hR, abs_of_pos hd_pos]
    rwa [div_lt_one hd_pos]
  have hk_sq : k ^ 2 < 1 := by
    have := abs_lt.mp hk_abs
    nlinarith
  let φ : ℝ → ℝ := fun θ ↦ R_B * sin θ
  let φ' : ℝ → ℝ := fun θ ↦ R_B * cos θ
  let g : ℝ → ℝ := fun u₀ ↦ 2 * √(R_B ^ 2 - u₀ ^ 2) * (π / (6 * (d_HS + u₀ * cosα) ^ 3))
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := -(π / 2)) (b := π / 2) (f := φ) (f' := φ') (g := g)
    (fun θ _ ↦ (hasDerivAt_sin θ).const_mul R_B)
    (by fun_prop)
    (by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
      rintro u₀ ⟨θ, _, rfl⟩
      have hsin : |sin θ| ≤ 1 := abs_sin_le_one θ
      have hu : |R_B * sin θ * cosα| ≤ R_B * |cosα| := by
        rw [abs_mul, abs_mul, abs_of_pos hR]
        calc R_B * |sin θ| * |cosα| ≤ R_B * 1 * |cosα| := by gcongr
          _ = R_B * |cosα| := by ring
      have hpos : 0 < d_HS + R_B * sin θ * cosα := by linarith [abs_le.mp hu]
      positivity)
  have ha : φ (-(π / 2)) = -R_B := by simp [φ]
  have hb : φ (π / 2) = R_B := by simp [φ]
  rw [ha, hb] at hsub
  rw [← hsub]
  have hcongr : EqOn (fun θ ↦ (g ∘ φ) θ * φ' θ)
      (fun θ ↦ (π * R_B ^ 2 / (3 * d_HS ^ 3)) * (cos θ ^ 2 / (1 + k * sin θ) ^ 3))
      (uIcc (-(π / 2)) (π / 2)) := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [pi_pos])] at hθ
    have hcos_nn : 0 ≤ cos θ := cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
    have hsqrt : √(R_B ^ 2 - (R_B * sin θ) ^ 2) = R_B * cos θ := by
      have h1 : R_B ^ 2 - (R_B * sin θ) ^ 2 = (R_B * cos θ) ^ 2 := by
        have hcs : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [cos_sq_add_sin_sq θ]
        calc R_B ^ 2 - (R_B * sin θ) ^ 2 = R_B ^ 2 * (1 - sin θ ^ 2) := by ring
          _ = R_B ^ 2 * cos θ ^ 2 := by rw [hcs]
          _ = (R_B * cos θ) ^ 2 := by ring
      rw [h1, Real.sqrt_sq (by positivity)]
    simp only [Function.comp_apply, g, φ, φ', hsqrt]
    have hd_eq : d_HS + R_B * sin θ * cosα = d_HS * (1 + k * sin θ) := by
      simp only [k]
      field_simp [hd_pos.ne']
    rw [hd_eq]
    have h1k_pos : 0 < 1 + k * sin θ := by
      have hmul : |k * sin θ| < 1 := by
        rw [abs_mul]
        nlinarith [abs_lt.mp hk_abs, abs_sin_le_one θ, abs_nonneg k, abs_nonneg (sin θ)]
      linarith [abs_lt.mp hmul]
    field_simp [hd_pos.ne', h1k_pos.ne']
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_cos_sq_div_one_add_mul_sin_cube hk_sq]
  simp only [diskHalfSpaceLaw6_def]
  have hdiff_pos : 0 < d_HS ^ 2 - R_B ^ 2 * cosα ^ 2 := by
    have h1 : R_B * |cosα| ≥ 0 := by positivity
    have h2 : (R_B * |cosα|) ^ 2 < d_HS ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg h1, abs_of_pos hd_pos])
    rw [mul_pow, sq_abs] at h2
    linarith
  have h1k_eq : 1 - k ^ 2 = (d_HS ^ 2 - R_B ^ 2 * cosα ^ 2) / d_HS ^ 2 := by
    simp only [k]
    field_simp [hd_pos.ne']
  rw [rpow_three_halves_eq_sqrt_cube hdiff_pos.le, h1k_eq,
    Real.sqrt_div hdiff_pos.le, Real.sqrt_sq hd_pos.le]
  field_simp [hd_pos.ne', (Real.sqrt_pos.mpr hdiff_pos).ne']
  norm_num

/-- Measurable volume-preserving equivalence `ℝ² ≃ᵐ ℝ × ℝ`. -/
private noncomputable def euclidean2DEquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem measurePreserving_euclidean2DEquivProd :
    MeasurePreserving euclidean2DEquivProd volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

private theorem euclidean2DEquivProd_symm_apply (q : ℝ × ℝ) :
    euclidean2DEquivProd.symm q = toLp 2 ![q.1, q.2] := by
  ext i
  fin_cases i <;> rfl

/-- Integrating a function depending only on `u 0` over the 2D closed disk of radius `R_B > 0`
reduces to the 1D chord-weighted interval integral on `[-R_B, R_B]`. -/
private theorem integral_closedBall2D_fst
    {R_B : ℝ} (hR : 0 < R_B) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-R_B) R_B)) :
    ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_B, f (u 0) =
      ∫ u₀ in (-R_B)..R_B, 2 * √(R_B ^ 2 - u₀ ^ 2) * f u₀ := by
  let ψ := euclidean2DEquivProd
  have hmp : MeasurePreserving ψ.symm volume volume := measurePreserving_euclidean2DEquivProd.symm
  rw [← hmp.setIntegral_preimage_emb ψ.symm.measurableEmbedding]
  let S : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ R_B ^ 2}
  have hset : ψ.symm ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_B = S := by
    ext ⟨u₀, u₁⟩
    rw [mem_preimage, EuclideanSpace.closedBall_zero_eq R_B hR.le]
    simp [S, ψ, euclidean2DEquivProd_symm_apply, Fin.sum_univ_two]
  have hS_meas : MeasurableSet S :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hS_sub : S ⊆ Icc (-R_B) R_B ×ˢ Icc (-R_B) R_B := by
    rintro ⟨u₀, u₁⟩ (hu : u₀ ^ 2 + u₁ ^ 2 ≤ R_B ^ 2)
    exact ⟨abs_le_of_sq_le_sq' (by nlinarith) hR.le,
      abs_le_of_sq_le_sq' (by nlinarith) hR.le⟩
  rw [hset]
  have hfun : (fun q : ℝ × ℝ ↦ f ((ψ.symm q) 0)) = fun q : ℝ × ℝ ↦ f q.1 := by
    ext ⟨u₀, u₁⟩
    simp [ψ, euclidean2DEquivProd_symm_apply]
  rw [hfun, ← integral_indicator hS_meas]
  have hint_prod : Integrable (S.indicator (fun q : ℝ × ℝ ↦ f q.1)) (volume.prod volume) := by
    rw [show volume.prod volume = (volume : Measure (ℝ × ℝ)) from rfl,
      integrable_indicator_iff hS_meas]
    have hcont_rect : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1)
        (Icc (-R_B) R_B ×ˢ Icc (-R_B) R_B) :=
      hf.comp continuousOn_fst (fun _ hq ↦ hq.1)
    have hcompact : IsCompact (Icc (-R_B) R_B ×ˢ Icc (-R_B) R_B) :=
      isCompact_Icc.prod isCompact_Icc
    exact (hcont_rect.integrableOn_compact hcompact).mono_set hS_sub
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ hint_prod]
  have houter : ∫ u₀ : ℝ, ∫ u₁ : ℝ, S.indicator (fun q : ℝ × ℝ ↦ f q.1) (u₀, u₁) =
      ∫ u₀ in Icc (-R_B) R_B, 2 * √(R_B ^ 2 - u₀ ^ 2) * f u₀ := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1 with u₀
    by_cases hu₀ : u₀ ∈ Icc (-R_B) R_B
    · rw [indicator_of_mem hu₀]
      have hR_sub : 0 ≤ R_B ^ 2 - u₀ ^ 2 := by
        have hsq : u₀ ^ 2 ≤ R_B ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hR]; exact abs_le.mpr hu₀)
        linarith
      have hslice : (fun u₁ : ℝ ↦ S.indicator (fun q : ℝ × ℝ ↦ f q.1) (u₀, u₁)) =
          (Icc (-√(R_B ^ 2 - u₀ ^ 2)) (√(R_B ^ 2 - u₀ ^ 2))).indicator (fun _ ↦ f u₀) := by
        ext u₁
        have hmem : (u₀, u₁) ∈ S ↔ u₁ ∈ Icc (-√(R_B ^ 2 - u₀ ^ 2)) (√(R_B ^ 2 - u₀ ^ 2)) := by
          simp only [S, mem_ofPred_eq, mem_Icc]
          constructor
          · intro h
            exact abs_le_of_sq_le_sq' (by rw [Real.sq_sqrt hR_sub]; linarith) (Real.sqrt_nonneg _)
          · intro ⟨h1, h2⟩
            have hsq : u₁ ^ 2 ≤ √(R_B ^ 2 - u₀ ^ 2) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact abs_le.mpr ⟨h1, h2⟩)
            rw [Real.sq_sqrt hR_sub] at hsq
            linarith
        by_cases hm : (u₀, u₁) ∈ S
        · rw [indicator_of_mem hm, indicator_of_mem (hmem.mp hm)]
        · rw [indicator_of_notMem hm, indicator_of_notMem (mt hmem.mpr hm)]
      rw [hslice, integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg (R_B ^ 2 - u₀ ^ 2)]), smul_eq_mul]
      ring
    · rw [indicator_of_notMem hu₀]
      have hempty : ∀ u₁ : ℝ, (u₀, u₁) ∉ S := by
        intro u₁ hm
        exact hu₀ (hS_sub hm).1
      simp [indicator_of_notMem (hempty _)]
  rw [houter, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

private theorem orthonormal_frame_three
    {e₁ e₂ t : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ht : ‖t‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0) (he₁t : ⟪e₁, t⟫ = 0) (he₂t : ⟪e₂, t⟫ = 0) :
    Orthonormal ℝ ![e₁, e₂, t] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [he₁]
  · simp [he₁₂]
  · simp [he₁t]
  · simp [real_inner_comm, he₁₂]
  · simp [he₂]
  · simp [he₂t]
  · simp [real_inner_comm, he₁t]
  · simp [real_inner_comm, he₂t]
  · simp [ht]

/-- Exact 5D Bochner integral proof of the tilted disk--half-space van der Waals (`m = 6`) law:
for any 3D circular disk of radius `R_B > 0` with center `c_D`, orthonormal in-plane basis
`e₁, e₂`, and unit normal `t` orthogonal to `e₁, e₂`, and any half-space `halfSpace3D p₀ n_HS`
(`‖n_HS‖ = 1`) with signed centroid distance `d_HS = ⟪c_D - p₀, n_HS⟫` and tilt cosine
`cosα = √(1 - ⟪t, n_HS⟫ ^ 2)` satisfying `R_B * cosα < d_HS`, the 5D Bochner integral over the
disk and half-space equals `diskHalfSpaceLaw6 R_B d_HS cosα`. -/
theorem integral_disk_halfSpace3D_inv_pow_six
    (c_D e₁ e₂ t p₀ n_HS : EuclideanSpace ℝ (Fin 3)) (R_B : ℝ)
    (hR : 0 < R_B)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ht : ‖t‖ = 1) (hn : ‖n_HS‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0) (he₁t : ⟪e₁, t⟫ = 0) (he₂t : ⟪e₂, t⟫ = 0)
    (hgap : R_B * √(1 - ⟪t, n_HS⟫ ^ 2) < ⟪c_D - p₀, n_HS⟫) :
    (∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_B,
      ∫ y in halfSpace3D p₀ n_HS, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ)) =
      diskHalfSpaceLaw6 R_B ⟪c_D - p₀, n_HS⟫ (√(1 - ⟪t, n_HS⟫ ^ 2)) := by
  have hv := orthonormal_frame_three he₁ he₂ ht he₁₂ he₁t he₂t
  let B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis (by simpa using hv)
  have hB_sq : ⟪e₁, n_HS⟫ ^ 2 + ⟪e₂, n_HS⟫ ^ 2 + ⟪t, n_HS⟫ ^ 2 = 1 := by
    have hsum := B.sum_sq_inner_right n_HS
    rw [Fin.sum_univ_three, hn, one_pow] at hsum
    simpa [B] using hsum
  set a₁ := ⟪e₁, n_HS⟫
  set a₂ := ⟪e₂, n_HS⟫
  set cosα := √(1 - ⟪t, n_HS⟫ ^ 2)
  set d_HS := ⟪c_D - p₀, n_HS⟫
  have ha_sq : a₁ ^ 2 + a₂ ^ 2 = cosα ^ 2 := by
    have h1 : 0 ≤ 1 - ⟪t, n_HS⟫ ^ 2 := by linarith [sq_nonneg a₁, sq_nonneg a₂]
    rw [Real.sq_sqrt h1]
    linarith
  have hcosα_nn : 0 ≤ cosα := Real.sqrt_nonneg _
  have hdist : ∀ u : EuclideanSpace ℝ (Fin 2),
      ⟪diskParam c_D e₁ e₂ u - p₀, n_HS⟫ = d_HS + u 0 * a₁ + u 1 * a₂ := by
    intro u
    calc ⟪c_D + u 0 • e₁ + u 1 • e₂ - p₀, n_HS⟫
      _ = ⟪(c_D - p₀) + u 0 • e₁ + u 1 • e₂, n_HS⟫ := by
        congr 1; abel
      _ = d_HS + u 0 * a₁ + u 1 * a₂ := by
        simp [inner_add_left, inner_smul_left, d_HS, a₁, a₂]
  have hinner : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_B,
      (∫ y in halfSpace3D p₀ n_HS, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ)) =
        π / (6 * (d_HS + u 0 * a₁ + u 1 * a₂) ^ 3) := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu
    have hcs : |u 0 * a₁ + u 1 * a₂| ≤ R_B * cosα := by
      have hsq : (u 0 * a₁ + u 1 * a₂) ^ 2 ≤ (u 0 ^ 2 + u 1 ^ 2) * (a₁ ^ 2 + a₂ ^ 2) := by
        nlinarith [sq_nonneg (u 0 * a₂ - u 1 * a₁)]
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 ≤ R_B ^ 2 := by
        have hnsq : ‖u‖ ^ 2 ≤ R_B ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg u), abs_of_pos hR]; exact hu)
        simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hnsq
      have hprod_le : (u 0 * a₁ + u 1 * a₂) ^ 2 ≤ (R_B * cosα) ^ 2 := by
        calc (u 0 * a₁ + u 1 * a₂) ^ 2
          _ ≤ (u 0 ^ 2 + u 1 ^ 2) * cosα ^ 2 := by rwa [ha_sq] at hsq
          _ ≤ R_B ^ 2 * cosα ^ 2 := by gcongr
          _ = (R_B * cosα) ^ 2 := by ring
      exact abs_le.mpr (abs_le_of_sq_le_sq' hprod_le (by positivity))
    have hz_pos : 0 < ⟪diskParam c_D e₁ e₂ u - p₀, n_HS⟫ := by
      rw [hdist u]
      linarith [(abs_le.mp hcs).1]
    rw [integral_halfSpace3D_inv_pow_six p₀ n_HS _ hn hz_pos, hdist u]
  rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hinner]
  by_cases hcos0 : cosα = 0
  · have ha₁0 : a₁ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
    have ha₂0 : a₂ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
    simp only [ha₁0, ha₂0, mul_zero, add_zero]
    have hval := integral_disk_chord_inv_cube hR (cosα := 0)
      (by simpa [hcos0] using hgap)
    have hball := integral_closedBall2D_fst hR
      (f := fun _ ↦ π / (6 * d_HS ^ 3)) continuousOn_const
    simp only [mul_zero, add_zero] at hval
    rw [hball, hval, hcos0]
  · have hcos_pos : 0 < cosα := lt_of_le_of_ne hcosα_nn (Ne.symm hcos0)
    let w₁ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![a₁ / cosα, a₂ / cosα]
    let w₂ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![-a₂ / cosα, a₁ / cosα]
    have hw₁_norm : ‖w₁‖ = 1 := by
      have hsq : ‖w₁‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (a₁ / cosα) ^ 2 + (a₂ / cosα) ^ 2 = 1
        field_simp [hcos_pos.ne']
        exact ha_sq
      nlinarith [norm_nonneg w₁]
    have hw₂_norm : ‖w₂‖ = 1 := by
      have hsq : ‖w₂‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (-a₂ / cosα) ^ 2 + (a₁ / cosα) ^ 2 = 1
        field_simp [hcos_pos.ne']
        linarith [ha_sq]
      nlinarith [norm_nonneg w₂]
    have hw₁₂ : ⟪w₁, w₂⟫ = 0 := by
      simp only [w₁, w₂, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
        Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hw_orth : Orthonormal ℝ ![w₁, w₂] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j
      · simp [hw₁_norm]
      · simp [hw₁₂]
      · simp [real_inner_comm, hw₁₂]
      · simp [hw₂_norm]
    let B₂ : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (basisOfOrthonormalOfCardEqFinrank hw_orth (by simp)).toOrthonormalBasis
        (by simpa using hw_orth)
    let Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := B₂.repr.symm
    have hQ_mp : MeasurePreserving Q.toHomeomorph.toMeasurableEquiv volume volume :=
      Q.measurePreserving
    have hQ_ball : Q.toHomeomorph.toMeasurableEquiv ⁻¹'
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_B =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_B := by
      ext v
      simp
    rw [← hQ_mp.setIntegral_preimage_emb Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
      hQ_ball]
    have hQ_dot : ∀ v : EuclideanSpace ℝ (Fin 2),
        (Q v) 0 * a₁ + (Q v) 1 * a₂ = v 0 * cosα := by
      intro v
      have hsum : Q v = v 0 • w₁ + v 1 • w₂ := by
        have hs := B₂.sum_repr_symm v
        rw [Fin.sum_univ_two] at hs
        simp [Q, B₂, ← hs]
      have hv0 : (Q v) 0 = v 0 * (a₁ / cosα) + v 1 * (-a₂ / cosα) := by
        rw [hsum]; rfl
      have hv1 : (Q v) 1 = v 0 * (a₂ / cosα) + v 1 * (a₁ / cosα) := by
        rw [hsum]; rfl
      rw [hv0, hv1]
      field_simp [hcos_pos.ne']
      linear_combination v 0 * ha_sq
    have hcongr2 : EqOn
        (fun v : EuclideanSpace ℝ (Fin 2) ↦
          π / (6 * (d_HS + (Q.toHomeomorph.toMeasurableEquiv v) 0 * a₁ +
            (Q.toHomeomorph.toMeasurableEquiv v) 1 * a₂) ^ 3))
        (fun v : EuclideanSpace ℝ (Fin 2) ↦
          π / (6 * (d_HS + v 0 * cosα) ^ 3))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_B) := by
      intro v _
      change π / (6 * (d_HS + (Q v) 0 * a₁ + (Q v) 1 * a₂) ^ 3) =
        π / (6 * (d_HS + v 0 * cosα) ^ 3)
      simp only [add_assoc, hQ_dot v]
    rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hcongr2]
    have hball := integral_closedBall2D_fst hR
      (f := fun u₀ ↦ π / (6 * (d_HS + u₀ * cosα) ^ 3))
      (by
        refine ContinuousOn.div continuousOn_const (by fun_prop) fun u₀ hu₀ ↦ ?_
        have hu_abs : |u₀ * cosα| ≤ R_B * cosα := by
          rw [abs_mul, abs_of_nonneg hcosα_nn]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr hu₀) hcosα_nn
        have hpos : 0 < d_HS + u₀ * cosα := by linarith [(abs_le.mp hu_abs).1]
        positivity)
    rw [hball]
    exact integral_disk_chord_inv_cube hR (by rwa [abs_of_nonneg hcosα_nn])

/-- Closed-form tilted disk--infinite-plate van der Waals (`m = 6`) interaction law:
`Π_{D-PT}^6(d_PT, α, h) = Π_{D-HS}^6(d_PT - h / 2, α) - Π_{D-HS}^6(d_PT + h / 2, α)`. -/
noncomputable def diskPlateLaw6 (R_B d_PT cosα h : ℝ) : ℝ :=
  diskHalfSpaceLaw6 R_B (d_PT - h / 2) cosα - diskHalfSpaceLaw6 R_B (d_PT + h / 2) cosα

theorem diskPlateLaw6_def (R_B d_PT cosα h : ℝ) :
    diskPlateLaw6 R_B d_PT cosα h =
      diskHalfSpaceLaw6 R_B (d_PT - h / 2) cosα - diskHalfSpaceLaw6 R_B (d_PT + h / 2) cosα := by
  rfl

@[simp, grind =]
theorem diskPlateLaw6_apply (R_B d_PT cosα h : ℝ) :
    diskPlateLaw6 R_B d_PT cosα h =
      diskHalfSpaceLaw6 R_B (d_PT - h / 2) cosα - diskHalfSpaceLaw6 R_B (d_PT + h / 2) cosα := by
  rfl

/-- Measure-theoretic decomposition of an infinite flat plate of thickness `h > 0` as the set
difference of two parallel half-spaces (up to the null lower boundary plane). -/
theorem infinitePlate3D_ae_eq_halfSpace_sdiff
    (p₀ n_HS : EuclideanSpace ℝ (Fin 3)) {h : ℝ} (hn : ‖n_HS‖ = 1) (_hh : 0 < h) :
    infinitePlate3D p₀ n_HS h =ᵐ[volume]
      halfSpace3D (p₀ + (h / 2) • n_HS) n_HS \ halfSpace3D (p₀ - (h / 2) • n_HS) n_HS := by
  have hcalc_plus : ∀ y : EuclideanSpace ℝ (Fin 3),
      ⟪y - (p₀ + (h / 2) • n_HS), n_HS⟫ = ⟪y - p₀, n_HS⟫ - h / 2 := by
    intro y
    rw [show y - (p₀ + (h / 2) • n_HS) = (y - p₀) - (h / 2) • n_HS by abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  have hcalc_minus : ∀ y : EuclideanSpace ℝ (Fin 3),
      ⟪y - (p₀ - (h / 2) • n_HS), n_HS⟫ = ⟪y - p₀, n_HS⟫ + h / 2 := by
    intro y
    rw [show y - (p₀ - (h / 2) • n_HS) = (y - p₀) + (h / 2) • n_HS by abel,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {y | ⟪y - p₀, n_HS⟫ = -(h / 2)}
  have hsub1 : infinitePlate3D p₀ n_HS h \
      (halfSpace3D (p₀ + (h / 2) • n_HS) n_HS \ halfSpace3D (p₀ - (h / 2) • n_HS) n_HS) ⊆ H := by
    intro y hy
    simp only [Set.mem_sdiff, mem_infinitePlate3D, mem_halfSpace3D,
      hcalc_plus, hcalc_minus, abs_le, not_and, not_not] at hy
    simp only [H, mem_ofPred_eq]
    have h2 := hy.2 (by linarith [hy.1.2])
    linarith [hy.1.1]
  have hsub2 : (halfSpace3D (p₀ + (h / 2) • n_HS) n_HS \ halfSpace3D (p₀ - (h / 2) • n_HS) n_HS) \
      infinitePlate3D p₀ n_HS h ⊆ H := by
    intro y hy
    simp only [Set.mem_sdiff, mem_infinitePlate3D, mem_halfSpace3D,
      hcalc_plus, hcalc_minus, abs_le, not_and, not_le] at hy
    exfalso
    have h2 := hy.2 (by linarith [hy.1.2])
    linarith [hy.1.1]
  have hH_null : volume H = 0 := by
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := LinearMap.ker (innerₛₗ ℝ n_HS)
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      have hmem : n_HS ∈ K := htop ▸ Submodule.mem_top
      change ⟪n_HS, n_HS⟫ = 0 at hmem
      rw [real_inner_self_eq_norm_sq, hn, one_pow] at hmem
      norm_num at hmem
    have hH_sub : H ⊆
        (fun z ↦ z + -(p₀ - (h / 2) • n_HS)) ⁻¹' (K : Set (EuclideanSpace ℝ (Fin 3))) := by
      intro y (hy : ⟪y - p₀, n_HS⟫ = -(h / 2))
      change ⟪n_HS, y + -(p₀ - (h / 2) • n_HS)⟫ = 0
      rw [real_inner_comm, ← sub_eq_add_neg, hcalc_minus, hy]
      ring
    have htrans_null : volume ((fun z ↦ z + -(p₀ - (h / 2) • n_HS)) ⁻¹'
        (K : Set (EuclideanSpace ℝ (Fin 3)))) = 0 := by
      rw [measure_preimage_add_right]
      exact Measure.addHaar_submodule volume K hK_ne_top
    exact measure_mono_null hH_sub htrans_null
  exact ae_eq_set.mpr ⟨measure_mono_null hsub1 hH_null, measure_mono_null hsub2 hH_null⟩

/-- General-`m` 3D point--infinite-plate subtraction identity. -/
theorem integral_infinitePlate3D_eq_sub
    (p₀ n_HS x : EuclideanSpace ℝ (Fin 3)) {h m : ℝ}
    (hn : ‖n_HS‖ = 1) (hh : 0 < h)
    (hint : IntegrableOn (fun y ↦ ‖x - y‖ ^ (-m)) (halfSpace3D (p₀ + (h / 2) • n_HS) n_HS)) :
    ∫ y in infinitePlate3D p₀ n_HS h, ‖x - y‖ ^ (-m) =
      (∫ y in halfSpace3D (p₀ + (h / 2) • n_HS) n_HS, ‖x - y‖ ^ (-m)) -
        ∫ y in halfSpace3D (p₀ - (h / 2) • n_HS) n_HS, ‖x - y‖ ^ (-m) := by
  have hsub_hs : halfSpace3D (p₀ - (h / 2) • n_HS) n_HS ⊆
      halfSpace3D (p₀ + (h / 2) • n_HS) n_HS := by
    intro y hy
    simp only [mem_halfSpace3D] at hy ⊢
    have h1 : ⟪y - (p₀ - (h / 2) • n_HS), n_HS⟫ = ⟪y - p₀, n_HS⟫ + h / 2 := by
      rw [show y - (p₀ - (h / 2) • n_HS) = (y - p₀) + (h / 2) • n_HS by abel,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
      ring
    have h2 : ⟪y - (p₀ + (h / 2) • n_HS), n_HS⟫ = ⟪y - p₀, n_HS⟫ - h / 2 := by
      rw [show y - (p₀ + (h / 2) • n_HS) = (y - p₀) - (h / 2) • n_HS by abel,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
      ring
    linarith
  have hmeas_minus : MeasurableSet (halfSpace3D (p₀ - (h / 2) • n_HS) n_HS) :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [setIntegral_congr_set (infinitePlate3D_ae_eq_halfSpace_sdiff p₀ n_HS hn hh),
    setIntegral_sdiff hmeas_minus hint hsub_hs]

/-- Exact 5D Bochner integral proof of the tilted disk--infinite-plate van der Waals (`m = 6`)
interaction law. -/
theorem integral_disk_infinitePlate3D_inv_pow_six
    (c_D e₁ e₂ t p₀ n_HS : EuclideanSpace ℝ (Fin 3)) (R_B h : ℝ)
    (hR : 0 < R_B) (hh : 0 < h)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ht : ‖t‖ = 1) (hn : ‖n_HS‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0) (he₁t : ⟪e₁, t⟫ = 0) (he₂t : ⟪e₂, t⟫ = 0)
    (hgap : R_B * √(1 - ⟪t, n_HS⟫ ^ 2) + h / 2 < ⟪c_D - p₀, n_HS⟫) :
    (∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_B,
      ∫ y in infinitePlate3D p₀ n_HS h, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ)) =
      diskPlateLaw6 R_B ⟪c_D - p₀, n_HS⟫ (√(1 - ⟪t, n_HS⟫ ^ 2)) h := by
  let p_top := p₀ + (h / 2) • n_HS
  let p_bot := p₀ - (h / 2) • n_HS
  have hd_top : ∀ x : EuclideanSpace ℝ (Fin 3),
      ⟪x - p_top, n_HS⟫ = ⟪x - p₀, n_HS⟫ - h / 2 := by
    intro x
    rw [show x - p_top = (x - p₀) - (h / 2) • n_HS by simp [p_top]; abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  have hd_bot : ∀ x : EuclideanSpace ℝ (Fin 3),
      ⟪x - p_bot, n_HS⟫ = ⟪x - p₀, n_HS⟫ + h / 2 := by
    intro x
    rw [show x - p_bot = (x - p₀) + (h / 2) • n_HS by simp [p_bot]; abel,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  have hsub_hs : halfSpace3D p_bot n_HS ⊆ halfSpace3D p_top n_HS := by
    intro y hy
    simp only [mem_halfSpace3D, hd_bot, hd_top] at hy ⊢
    linarith
  have hmeas_bot : MeasurableSet (halfSpace3D p_bot n_HS) :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hv := orthonormal_frame_three he₁ he₂ ht he₁₂ he₁t he₂t
  let B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis (by simpa using hv)
  have hB_sq : ⟪e₁, n_HS⟫ ^ 2 + ⟪e₂, n_HS⟫ ^ 2 + ⟪t, n_HS⟫ ^ 2 = 1 := by
    have hsum := B.sum_sq_inner_right n_HS
    rw [Fin.sum_univ_three, hn, one_pow] at hsum
    simpa [B] using hsum
  have hpt : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_B,
      (∫ y in infinitePlate3D p₀ n_HS h, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ)) =
        (∫ y in halfSpace3D p_top n_HS, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ)) -
          ∫ y in halfSpace3D p_bot n_HS, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ) := by
    intro u hu
    have hu_norm : ‖u‖ ≤ R_B := mem_closedBall_zero_iff.mp hu
    have hcs_sq : (u 0 * ⟪e₁, n_HS⟫ + u 1 * ⟪e₂, n_HS⟫) ^ 2 ≤
        (R_B * √(1 - ⟪t, n_HS⟫ ^ 2)) ^ 2 := by
      have h1 : (u 0 * ⟪e₁, n_HS⟫ + u 1 * ⟪e₂, n_HS⟫) ^ 2 ≤
          (u 0 ^ 2 + u 1 ^ 2) * (⟪e₁, n_HS⟫ ^ 2 + ⟪e₂, n_HS⟫ ^ 2) := by
        nlinarith [sq_nonneg (u 0 * ⟪e₂, n_HS⟫ - u 1 * ⟪e₁, n_HS⟫)]
      have hu2 : u 0 ^ 2 + u 1 ^ 2 ≤ R_B ^ 2 := by
        have hnsq : ‖u‖ ^ 2 ≤ R_B ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg u), abs_of_pos hR]; exact hu_norm)
        simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hnsq
      have ha2 : ⟪e₁, n_HS⟫ ^ 2 + ⟪e₂, n_HS⟫ ^ 2 = √(1 - ⟪t, n_HS⟫ ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by linarith [sq_nonneg ⟪e₁, n_HS⟫, sq_nonneg ⟪e₂, n_HS⟫])]
        linarith
      calc (u 0 * ⟪e₁, n_HS⟫ + u 1 * ⟪e₂, n_HS⟫) ^ 2
        _ ≤ (u 0 ^ 2 + u 1 ^ 2) * √(1 - ⟪t, n_HS⟫ ^ 2) ^ 2 := by rwa [ha2] at h1
        _ ≤ R_B ^ 2 * √(1 - ⟪t, n_HS⟫ ^ 2) ^ 2 := by gcongr
        _ = (R_B * √(1 - ⟪t, n_HS⟫ ^ 2)) ^ 2 := by ring
    have hcs_ge : -(R_B * √(1 - ⟪t, n_HS⟫ ^ 2)) ≤ u 0 * ⟪e₁, n_HS⟫ + u 1 * ⟪e₂, n_HS⟫ :=
      (abs_le_of_sq_le_sq' hcs_sq (by positivity)).1
    have hz_top : 0 < ⟪diskParam c_D e₁ e₂ u - p_top, n_HS⟫ := by
      rw [hd_top, show diskParam c_D e₁ e₂ u - p₀ = (c_D - p₀) + u 0 • e₁ + u 1 • e₂ by
        simp [diskParam]; abel]
      simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
      linarith
    have hint_top := integrableOn_halfSpace3D_inv_pow_six hn hz_top
    rw [setIntegral_congr_set (infinitePlate3D_ae_eq_halfSpace_sdiff p₀ n_HS hn hh),
      setIntegral_sdiff hmeas_bot hint_top hsub_hs]
  rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hpt]
  -- Both half-space 3D integrals vary continuously over the compact 2D disk, hence are integrable
  have hint_u : ∀ p' : EuclideanSpace ℝ (Fin 3),
      R_B * √(1 - ⟪t, n_HS⟫ ^ 2) < ⟪c_D - p', n_HS⟫ →
      IntegrableOn (fun u ↦ ∫ y in halfSpace3D p' n_HS, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_B) := by
    intro p' hp'
    have hval := integral_disk_halfSpace3D_inv_pow_six c_D e₁ e₂ t p' n_HS R_B hR
      he₁ he₂ ht hn he₁₂ he₁t he₂t hp'
    by_contra hnot
    have hzero := integral_undef hnot
    rw [hval] at hzero
    simp only [diskHalfSpaceLaw6_def] at hzero
    have hd_pos : 0 < ⟪c_D - p', n_HS⟫ := by
      have : 0 ≤ R_B * √(1 - ⟪t, n_HS⟫ ^ 2) := by positivity
      linarith
    have hdiff_pos : 0 < ⟪c_D - p', n_HS⟫ ^ 2 - R_B ^ 2 * √(1 - ⟪t, n_HS⟫ ^ 2) ^ 2 := by
      have hsq : (R_B * √(1 - ⟪t, n_HS⟫ ^ 2)) ^ 2 < ⟪c_D - p', n_HS⟫ ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_of_pos hd_pos]; exact hp')
      linarith
    have hpos : 0 < (π ^ 2 * R_B ^ 2) /
        (6 * (⟪c_D - p', n_HS⟫ ^ 2 - R_B ^ 2 * √(1 - ⟪t, n_HS⟫ ^ 2) ^ 2) ^ ((3 : ℝ) / 2)) := by
      positivity
    linarith
  have hgap_top : R_B * √(1 - ⟪t, n_HS⟫ ^ 2) < ⟪c_D - p_top, n_HS⟫ := by
    rw [hd_top]; linarith
  have hgap_bot : R_B * √(1 - ⟪t, n_HS⟫ ^ 2) < ⟪c_D - p_bot, n_HS⟫ := by
    rw [hd_bot]; linarith
  rw [integral_sub (hint_u p_top hgap_top) (hint_u p_bot hgap_bot),
    integral_disk_halfSpace3D_inv_pow_six c_D e₁ e₂ t p_top n_HS R_B hR
      he₁ he₂ ht hn he₁₂ he₁t he₂t hgap_top,
    integral_disk_halfSpace3D_inv_pow_six c_D e₁ e₂ t p_bot n_HS R_B hR
      he₁ he₂ ht hn he₁₂ he₁t he₂t hgap_bot,
    hd_top, hd_bot, diskPlateLaw6_def]

end Papers.arxiv_2602_24076
