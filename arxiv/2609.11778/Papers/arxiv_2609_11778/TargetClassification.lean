module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.Sort
public import Papers.arxiv_2609_11778.SurfaceGeometries
public import Papers.arxiv_2609_11778.SurfaceIndicators

/-!
# Meridional Tabulation and Fast Target Classification

Tabulation of unit-density stresslet quadrature error indicators in reduced cylindrical target
coordinates $(\rho, \zeta)$, rotational equivariance of the stresslet smooth factor under
azimuthal frame rotation $B_\alpha$, bilinear cell interpolation and equatorial reflection lookup,
the frame-rotated meridional density modifier, the fast error indicator, and the tolerance-driven
fast target classifier, following Sections 3.4–3.5 and Algorithms 1–2 of Krantz, Matharu, and
Tornberg (`arXiv:2609.11778v1`) under standard Lean axioms.

## Main declarations
* `meridionalTarget`, `azimuthRot_targetAzimuth_eq_meridionalTarget`, `stressletSmoothBilinear`,
  `stressletSmoothBilinear_azimuthRot`, `stressletSmoothFactor_eq_meridionalBilinear`,
  `azimuthRotComplex`, `complexSurfaceParam_sub_ofReal`, `complexNormalVec_sub_ofReal`:
  representative meridional target $(\rho, 0, \zeta)$ and exact real/complex rotational
  equivariance of the stresslet smooth factor.
* `indicatorLogEntry`, `rpow_ten_indicatorLogEntry`, `rpow_ten_indicatorLogEntry_of_le`,
  `bilinearInterp`, `bilinearInterp_exact_bilinear`, `bilinearInterp_mem_Icc`, `evenZLookup`,
  `recoverPolarRootHalfPlane`, `recoverPolarRootHalfPlane_is_root`: floored base-10 logarithmic
  tabulation, bilinear cell interpolation, and equatorial $|\zeta|$ lookup symmetry.
* `localLinearInterpComplex`, `meridionalDensityModifier`, `meridionalDensityModifier_zero`,
  `meridionalDensityModifier_le_globalSup`, `meridionalDensityModifier_ofReal_le_max_norm`:
  local 1D complex linear density interpolation, frame-rotated meridional density modifier, and
  dominance by global supremum density scaling.
* `fastErrorIndicator`, `fastErrorIndicator_eq_collapsed_sum`,
  `stressletMaxIndicator_le_fastErrorIndicator`: fast error indicator and upper-bound soundness.
* `QuadratureRegime`, `classifyTarget`, `classifyTarget_upsampled_sound`,
  `classifyTarget_upsampled_minimal`, `classifyTarget_eq_specialQuadrature_iff`,
  `classifyTarget_mono_tol`, `classifyTarget_anti_indicator`,
  `classifyTarget_local_vs_global_modifier`: fast target classifier soundness, sorted
  cost-minimality, special-quadrature completeness, tolerance monotonicity, and sharpness of the
  local density modifier relative to global supremum scaling.

## Source correspondence
* `\label{ss:tabulation}`,
  `\label{alg:evaluate}` (`manuscript.tex:762-962`).
* `\label{ss:performance_precomputed_indicators}`, `\label{eq:capsule}`
  (`manuscript.tex:964-1040`).

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
open Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2609_11778

/-! ### Section 1: Representative Meridional Target and Rotational Equivariance -/

/-- Representative meridional target point $(\rho, 0, \zeta) \in \mathbb{R}^3$. -/
def meridionalTarget (ρ ζ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[ρ, 0, ζ]

theorem meridionalTarget_def (ρ ζ : ℝ) : meridionalTarget ρ ζ = !₂[ρ, 0, ζ] := rfl
@[simp, grind =] theorem meridionalTarget_apply_zero (ρ ζ : ℝ) : meridionalTarget ρ ζ 0 = ρ := rfl
@[simp, grind =] theorem meridionalTarget_apply_one (ρ ζ : ℝ) : meridionalTarget ρ ζ 1 = 0 := rfl
@[simp, grind =] theorem meridionalTarget_apply_two (ρ ζ : ℝ) : meridionalTarget ρ ζ 2 = ζ := rfl

/-- Cylindrical radius of `meridionalTarget ρ ζ` for $\rho \ge 0$. -/
@[simp, grind =] theorem cylRadius_meridionalTarget {ρ : ℝ} (hρ : 0 ≤ ρ) (ζ : ℝ) :
    cylRadius (meridionalTarget ρ ζ) = ρ := by
  rw [cylRadius_def, meridionalTarget_apply_zero, meridionalTarget_apply_one]
  simp [Real.sqrt_sq hρ]

/-- Cylindrical axial coordinate of `meridionalTarget ρ ζ`. -/
@[simp, grind =] theorem cylAxial_meridionalTarget (ρ ζ : ℝ) :
    cylAxial (meridionalTarget ρ ζ) = ζ := rfl

/-- Rotating any target $x \in \mathbb{R}^3$ by `targetAzimuth x` maps it to its representative
meridional target `meridionalTarget (cylRadius x) (cylAxial x)`. -/
theorem azimuthRot_targetAzimuth_eq_meridionalTarget
    (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthRot (targetAzimuth x) x = meridionalTarget (cylRadius x) (cylAxial x) := by
  rw [azimuthRot_targetAzimuth, meridionalTarget_def]

/-- Bilinear directional contraction $\sum_{i,j} u_i v_j f_{ij}(\vartheta, \varphi, x)$ of the
real smooth stresslet factor. -/
def stressletSmoothBilinear (a c : ℝ → ℝ) (ϑ φ : ℝ)
    (x u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * v j * stressletSmoothFactor a c ϑ φ x i j

theorem stressletSmoothBilinear_def (a c : ℝ → ℝ) (ϑ φ : ℝ)
    (x u v : EuclideanSpace ℝ (Fin 3)) :
    stressletSmoothBilinear a c ϑ φ x u v =
      ∑ i : Fin 3, ∑ j : Fin 3, u i * v j * stressletSmoothFactor a c ϑ φ x i j := rfl

/-- Inner-product representation of `stressletSmoothBilinear`. -/
theorem stressletSmoothBilinear_eq (a c : ℝ → ℝ) (ϑ φ : ℝ)
    (x u v : EuclideanSpace ℝ (Fin 3)) :
    stressletSmoothBilinear a c ϑ φ x u v =
      -6 * ⟪x - axisymmetricParam a c ϑ φ, u⟫ * ⟪x - axisymmetricParam a c ϑ φ, v⟫ *
        ⟪x - axisymmetricParam a c ϑ φ, axisymmetricNormalVec a c ϑ φ⟫ := by
  simp only [stressletSmoothBilinear_def, stressletSmoothFactor_eq_inner_normalVec,
    PiLp.inner_apply, Fin.sum_univ_three, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Evaluating `stressletSmoothBilinear` on canonical basis vectors `EuclideanSpace.single`
recovers `stressletSmoothFactor`. -/
@[simp, grind =] theorem stressletSmoothBilinear_single (a c : ℝ → ℝ) (ϑ φ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stressletSmoothBilinear a c ϑ φ x (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) = stressletSmoothFactor a c ϑ φ x i j := by
  fin_cases i <;> fin_cases j <;> simp [stressletSmoothBilinear_def]

/-- Exact rotational equivariance of `stressletSmoothBilinear` under azimuthal frame rotation. -/
theorem stressletSmoothBilinear_azimuthRot (α : ℝ) (a c : ℝ → ℝ) (ϑ φ : ℝ)
    (x u v : EuclideanSpace ℝ (Fin 3)) :
    stressletSmoothBilinear a c ϑ (φ - α) (azimuthRot α x) (azimuthRot α u) (azimuthRot α v) =
      stressletSmoothBilinear a c ϑ φ x u v := by
  have hsub : azimuthRot α x - axisymmetricParam a c ϑ (φ - α) =
      azimuthRot α (x - axisymmetricParam a c ϑ φ) := by
    rw [map_sub, azimuthRot_axisymmetricParam]
  rw [stressletSmoothBilinear_eq, stressletSmoothBilinear_eq, hsub,
    ← azimuthRot_axisymmetricNormalVec, (azimuthRot α).inner_map_map,
    (azimuthRot α).inner_map_map, (azimuthRot α).inner_map_map]

/-- Reduction of `stressletSmoothFactor` at an arbitrary target $x \in \mathbb{R}^3$ to
`meridionalTarget (cylRadius x) (cylAxial x)` with rotated coordinate directions. -/
theorem stressletSmoothFactor_eq_meridionalBilinear (a c : ℝ → ℝ) (ϑ φ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stressletSmoothFactor a c ϑ φ x i j =
      stressletSmoothBilinear a c ϑ (φ - targetAzimuth x)
        (meridionalTarget (cylRadius x) (cylAxial x))
        (azimuthRot (targetAzimuth x) (EuclideanSpace.single i (1 : ℝ)))
        (azimuthRot (targetAzimuth x) (EuclideanSpace.single j (1 : ℝ))) := by
  rw [← azimuthRot_targetAzimuth_eq_meridionalTarget, stressletSmoothBilinear_azimuthRot,
    stressletSmoothBilinear_single]

/-- Extension of the azimuthal frame rotation $B_\alpha$ to complex vectors in $\mathbb{C}^3$. -/
def azimuthRotComplex (α : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![v 0 * (Real.cos α : ℂ) + v 1 * (Real.sin α : ℂ),
    -v 0 * (Real.sin α : ℂ) + v 1 * (Real.cos α : ℂ),
    v 2]

theorem azimuthRotComplex_def (α : ℝ) (v : Fin 3 → ℂ) :
    azimuthRotComplex α v = ![v 0 * (Real.cos α : ℂ) + v 1 * (Real.sin α : ℂ),
      -v 0 * (Real.sin α : ℂ) + v 1 * (Real.cos α : ℂ), v 2] := rfl
@[simp, grind =] theorem azimuthRotComplex_apply_zero (α : ℝ) (v : Fin 3 → ℂ) :
    azimuthRotComplex α v 0 = v 0 * (Real.cos α : ℂ) + v 1 * (Real.sin α : ℂ) := rfl
@[simp, grind =] theorem azimuthRotComplex_apply_one (α : ℝ) (v : Fin 3 → ℂ) :
    azimuthRotComplex α v 1 = -v 0 * (Real.sin α : ℂ) + v 1 * (Real.cos α : ℂ) := rfl
@[simp, grind =] theorem azimuthRotComplex_apply_two (α : ℝ) (v : Fin 3 → ℂ) :
    azimuthRotComplex α v 2 = v 2 := rfl

/-- At $\alpha = 0$, `azimuthRotComplex` is the identity on $\mathbb{C}^3$. -/
@[simp, grind =] theorem azimuthRotComplex_zero (v : Fin 3 → ℂ) :
    azimuthRotComplex 0 v = v := by
  ext i; fin_cases i <;> simp

/-- Compatibility of `azimuthRotComplex` with `azimuthRot` on real vectors. -/
theorem azimuthRotComplex_ofReal (α : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    azimuthRotComplex α (fun k ↦ (u k : ℂ)) j = ((azimuthRot α u) j : ℂ) := by
  fin_cases j <;> simp

/-- Equivariance of `complexSurfaceParam` under real azimuthal shift
$\varphi \mapsto \varphi - \alpha$. -/
theorem complexSurfaceParam_sub_ofReal (aC cC : ℂ → ℂ) (ϑ φ : ℂ) (α : ℝ) :
    complexSurfaceParam aC cC ϑ (φ - (α : ℂ)) =
      azimuthRotComplex α (complexSurfaceParam aC cC ϑ φ) := by
  ext k; fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, complexSurfaceParam_apply_zero,
      complexSurfaceParam_apply_one, complexSurfaceParam_apply_two, azimuthRotComplex_apply_zero,
      azimuthRotComplex_apply_one, azimuthRotComplex_apply_two, Complex.cos_sub, Complex.sin_sub,
      Complex.ofReal_cos, Complex.ofReal_sin] <;> ring

/-- Equivariance of `complexNormalVec` under real azimuthal shift
$\varphi \mapsto \varphi - \alpha$. -/
theorem complexNormalVec_sub_ofReal (aC cC : ℂ → ℂ) (ϑ φ : ℂ) (α : ℝ) :
    complexNormalVec aC cC ϑ (φ - (α : ℂ)) =
      azimuthRotComplex α (complexNormalVec aC cC ϑ φ) := by
  ext k; fin_cases k <;> simp [complexNormalVec_def, Complex.cos_sub, Complex.sin_sub] <;> ring

private lemma sum_mul_azimuthRotComplex (α : ℝ) (z w : Fin 3 → ℂ) :
    ∑ k : Fin 3, azimuthRotComplex α z k * azimuthRotComplex α w k =
      ∑ k : Fin 3, z k * w k := by
  have hcs : ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  simp only [Fin.sum_univ_three, azimuthRotComplex_apply_zero, azimuthRotComplex_apply_one,
    azimuthRotComplex_apply_two]
  linear_combination (z 0 * w 0 + z 1 * w 1) * hcs

/-- Rotational equivariance of the complexified smooth stresslet numerator factor
`stressletSmoothFactorComplex` under azimuthal frame rotation $B_\alpha$. -/
theorem stressletSmoothFactorComplex_azimuthRot (α : ℝ) (aC cC : ℂ → ℂ) (ϑ φ : ℂ)
    (x u v : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, ∑ j : Fin 3, ((azimuthRot α u) i : ℂ) * ((azimuthRot α v) j : ℂ) *
      stressletSmoothFactorComplex aC cC ϑ (φ - (α : ℂ)) (azimuthRot α x) i j =
      ∑ i : Fin 3, ∑ j : Fin 3, (u i : ℂ) * (v j : ℂ) *
        stressletSmoothFactorComplex aC cC ϑ φ x i j := by
  let d : Fin 3 → ℂ := fun k ↦ (x k : ℂ) - complexSurfaceParam aC cC ϑ φ k
  have hd : ∀ k : Fin 3, ((azimuthRot α x) k : ℂ) -
      complexSurfaceParam aC cC ϑ (φ - (α : ℂ)) k = azimuthRotComplex α d k := fun k ↦ by
    rw [complexSurfaceParam_sub_ofReal]; fin_cases k <;> simp [d] <;> ring
  have hu := sum_mul_azimuthRotComplex α (fun i ↦ (u i : ℂ)) d
  have hv := sum_mul_azimuthRotComplex α (fun j ↦ (v j : ℂ)) d
  have hn := sum_mul_azimuthRotComplex α d (complexNormalVec aC cC ϑ φ)
  simp_rw [azimuthRotComplex_ofReal] at hu hv
  simp_rw [stressletSmoothFactorComplex_def, hd, complexNormalVec_sub_ofReal, hn]
  calc ∑ i : Fin 3, ∑ j : Fin 3, ((azimuthRot α u) i : ℂ) * ((azimuthRot α v) j : ℂ) *
        (-6 * azimuthRotComplex α d i * azimuthRotComplex α d j *
          ∑ k : Fin 3, d k * complexNormalVec aC cC ϑ φ k)
      = -6 * (∑ i : Fin 3, ((azimuthRot α u) i : ℂ) * azimuthRotComplex α d i) *
          (∑ j : Fin 3, ((azimuthRot α v) j : ℂ) * azimuthRotComplex α d j) *
          (∑ k : Fin 3, d k * complexNormalVec aC cC ϑ φ k) := by
        simp only [Fin.sum_univ_three]; ring
    _ = -6 * (∑ i : Fin 3, (u i : ℂ) * d i) * (∑ j : Fin 3, (v j : ℂ) * d j) *
          (∑ k : Fin 3, d k * complexNormalVec aC cC ϑ φ k) := by rw [hu, hv]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (u i : ℂ) * (v j : ℂ) *
          (-6 * d i * d j * ∑ k : Fin 3, d k * complexNormalVec aC cC ϑ φ k) := by
        simp only [Fin.sum_univ_three]; ring

/-- Unitary $\ell_2(\mathbb{C}^3)$ squared-norm preservation of `azimuthRotComplex`. -/
theorem sum_norm_sq_azimuthRotComplex (α : ℝ) (v : Fin 3 → ℂ) :
    ∑ k : Fin 3, ‖azimuthRotComplex α v k‖ ^ 2 = ∑ k : Fin 3, ‖v k‖ ^ 2 := by
  simp only [Fin.sum_univ_three, azimuthRotComplex_apply_zero, azimuthRotComplex_apply_one,
    azimuthRotComplex_apply_two, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination ((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2) *
    Real.cos_sq_add_sin_sq α

/-! ### Section 2: Base-10 Logarithmic Tabulation with Positive Floor -/

/-- Base-10 logarithmic table entry $\log_{10}(\max(\delta_{\mathrm{floor}}, E))$ guarding small
indicator values with a positive floor. -/
def indicatorLogEntry (δFloor val : ℝ) : ℝ := Real.logb 10 (max δFloor val)

theorem indicatorLogEntry_def (δFloor val : ℝ) :
    indicatorLogEntry δFloor val = Real.logb 10 (max δFloor val) := rfl
@[simp, grind =] theorem indicatorLogEntry_apply (δFloor val : ℝ) :
    indicatorLogEntry δFloor val = Real.logb 10 (max δFloor val) := rfl

private lemma rpow_ten_logb_ten {y : ℝ} (hy : 0 < y) : (10 : ℝ) ^ Real.logb 10 y = y := by
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne'
  rw [← Real.log_div_log, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
    mul_div_cancel₀ _ hlog10, Real.exp_log hy]

/-- Base-10 exponentiation of `indicatorLogEntry` recovers $\max(\delta_{\mathrm{floor}}, E)$
for any positive floor $\delta_{\mathrm{floor}} > 0$. -/
theorem rpow_ten_indicatorLogEntry {δFloor : ℝ} (hδ : 0 < δFloor) (val : ℝ) :
    (10 : ℝ) ^ indicatorLogEntry δFloor val = max δFloor val := by
  rw [indicatorLogEntry_def]; exact rpow_ten_logb_ten (lt_max_of_lt_left hδ)

/-- Exact recovery $10^{L} = E$ whenever the indicator exceeds the positive floor. -/
theorem rpow_ten_indicatorLogEntry_of_le {δFloor val : ℝ} (hδ : 0 < δFloor) (hle : δFloor ≤ val) :
    (10 : ℝ) ^ indicatorLogEntry δFloor val = val := by
  rw [rpow_ten_indicatorLogEntry hδ, max_eq_right hle]

/-- Monotonicity of `indicatorLogEntry` in the tabulated indicator value for
$\delta_{\mathrm{floor}} > 0$. -/
theorem indicatorLogEntry_mono {δFloor : ℝ} (hδ : 0 < δFloor) {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    indicatorLogEntry δFloor v₁ ≤ indicatorLogEntry δFloor v₂ := by
  rw [indicatorLogEntry_def, indicatorLogEntry_def, ← Real.log_div_log, ← Real.log_div_log]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (lt_max_of_lt_left hδ) (max_le_max_left δFloor hv))
    (Real.log_pos (by norm_num : (1 : ℝ) < 10)).le

/-! ### Section 3: Bilinear Cell Interpolation and Equatorial Lookup Symmetry -/

/-- Bilinear interpolant (and linear extrapolant) on the Cartesian cell
$[\rho_0, \rho_1] \times [\zeta_0, \zeta_1]$ with corner values
$(v_{00}, v_{10}, v_{01}, v_{11})$. -/
def bilinearInterp (ρ₀ ρ₁ ζ₀ ζ₁ v₀₀ v₁₀ v₀₁ v₁₁ ρ ζ : ℝ) : ℝ :=
  let s := (ρ - ρ₀) / (ρ₁ - ρ₀)
  let t := (ζ - ζ₀) / (ζ₁ - ζ₀)
  (1 - s) * (1 - t) * v₀₀ + s * (1 - t) * v₁₀ + (1 - s) * t * v₀₁ + s * t * v₁₁

theorem bilinearInterp_def (ρ₀ ρ₁ ζ₀ ζ₁ v₀₀ v₁₀ v₀₁ v₁₁ ρ ζ : ℝ) :
    bilinearInterp ρ₀ ρ₁ ζ₀ ζ₁ v₀₀ v₁₀ v₀₁ v₁₁ ρ ζ =
      let s := (ρ - ρ₀) / (ρ₁ - ρ₀)
      let t := (ζ - ζ₀) / (ζ₁ - ζ₀)
      (1 - s) * (1 - t) * v₀₀ + s * (1 - t) * v₁₀ + (1 - s) * t * v₀₁ + s * t * v₁₁ := rfl

/-- Exact reproduction of any bilinear polynomial $g(\rho, \zeta) = c_0 + c_1 \rho + c_2 \zeta +
c_3 \rho \zeta$ by `bilinearInterp` when $\rho_0 \ne \rho_1$ and $\zeta_0 \ne \zeta_1$. -/
theorem bilinearInterp_exact_bilinear {ρ₀ ρ₁ ζ₀ ζ₁ : ℝ} (hρ : ρ₀ ≠ ρ₁) (hζ : ζ₀ ≠ ζ₁)
    (c₀ c₁ c₂ c₃ ρ ζ : ℝ) :
    let g := fun r z ↦ c₀ + c₁ * r + c₂ * z + c₃ * r * z
    bilinearInterp ρ₀ ρ₁ ζ₀ ζ₁ (g ρ₀ ζ₀) (g ρ₁ ζ₀) (g ρ₀ ζ₁) (g ρ₁ ζ₁) ρ ζ = g ρ ζ := by
  have hρ' : ρ₁ - ρ₀ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hζ' : ζ₁ - ζ₀ ≠ 0 := sub_ne_zero.mpr hζ.symm
  dsimp only; rw [bilinearInterp_def]; dsimp only
  field_simp [hρ', hζ']; ring

/-- Corner exactness of `bilinearInterp` at $(\rho_0, \zeta_0)$, $(\rho_1, \zeta_0)$,
$(\rho_0, \zeta_1)$, and $(\rho_1, \zeta_1)$. -/
theorem bilinearInterp_corners {ρ₀ ρ₁ ζ₀ ζ₁ : ℝ} (hρ : ρ₀ ≠ ρ₁) (hζ : ζ₀ ≠ ζ₁)
    (v₀₀ v₁₀ v₀₁ v₁₁ : ℝ) :
    bilinearInterp ρ₀ ρ₁ ζ₀ ζ₁ v₀₀ v₁₀ v₀₁ v₁₁ ρ₀ ζ₀ = v₀₀ ∧
    bilinearInterp ρ₀ ρ₁ ζ₀ ζ₁ v₀₀ v₁₀ v₀₁ v₁₁ ρ₁ ζ₀ = v₁₀ ∧
    bilinearInterp ρ₀ ρ₁ ζ₀ ζ₁ v₀₀ v₁₀ v₀₁ v₁₁ ρ₀ ζ₁ = v₀₁ ∧
    bilinearInterp ρ₀ ρ₁ ζ₀ ζ₁ v₀₀ v₁₀ v₀₁ v₁₁ ρ₁ ζ₁ = v₁₁ := by
  have hρ' : ρ₁ - ρ₀ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hζ' : ζ₁ - ζ₀ ≠ 0 := sub_ne_zero.mpr hζ.symm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [bilinearInterp_def] <;> dsimp only <;>
    simp [div_self hρ', div_self hζ']

/-- Convex-combination bounds for `bilinearInterp` on
$[\rho_0, \rho_1] \times [\zeta_0, \zeta_1]$. -/
theorem bilinearInterp_mem_Icc {ρ₀ ρ₁ ζ₀ ζ₁ : ℝ} (hρ : ρ₀ < ρ₁) (hζ : ζ₀ < ζ₁)
    (v₀₀ v₁₀ v₀₁ v₁₁ : ℝ) {ρ ζ : ℝ} (hρ_mem : ρ ∈ Icc ρ₀ ρ₁) (hζ_mem : ζ ∈ Icc ζ₀ ζ₁) :
    bilinearInterp ρ₀ ρ₁ ζ₀ ζ₁ v₀₀ v₁₀ v₀₁ v₁₁ ρ ζ ∈
      Icc (min (min v₀₀ v₁₀) (min v₀₁ v₁₁)) (max (max v₀₀ v₁₀) (max v₀₁ v₁₁)) := by
  rw [bilinearInterp_def]; dsimp only
  set s := (ρ - ρ₀) / (ρ₁ - ρ₀)
  set t := (ζ - ζ₀) / (ζ₁ - ζ₀)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hρ_mem.1) (sub_pos.mpr hρ).le
  have hs1 : 0 ≤ 1 - s :=
    sub_nonneg.mpr ((div_le_one (sub_pos.mpr hρ)).mpr (by linarith [hρ_mem.2]))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hζ_mem.1) (sub_pos.mpr hζ).le
  have ht1 : 0 ≤ 1 - t :=
    sub_nonneg.mpr ((div_le_one (sub_pos.mpr hζ)).mpr (by linarith [hζ_mem.2]))
  have hw00 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg hs1 ht1
  have hw10 : 0 ≤ s * (1 - t) := mul_nonneg hs0 ht1
  have hw01 : 0 ≤ (1 - s) * t := mul_nonneg hs1 ht0
  have hw11 : 0 ≤ s * t := mul_nonneg hs0 ht0
  have hsum : (1 - s) * (1 - t) + s * (1 - t) + (1 - s) * t + s * t = 1 := by ring
  set m := min (min v₀₀ v₁₀) (min v₀₁ v₁₁)
  set M := max (max v₀₀ v₁₀) (max v₀₁ v₁₁)
  have hm00 : m ≤ v₀₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hm10 : m ≤ v₁₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hm01 : m ≤ v₀₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hm11 : m ≤ v₁₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hM00 : v₀₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM10 : v₁₀ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM01 : v₀₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM11 : v₁₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · calc m = ((1 - s) * (1 - t) + s * (1 - t) + (1 - s) * t + s * t) * m := by rw [hsum, one_mul]
      _ ≤ (1 - s) * (1 - t) * v₀₀ + s * (1 - t) * v₁₀ + (1 - s) * t * v₀₁ + s * t * v₁₁ := by
        nlinarith
  · calc (1 - s) * (1 - t) * v₀₀ + s * (1 - t) * v₁₀ + (1 - s) * t * v₀₁ + s * t * v₁₁
        ≤ ((1 - s) * (1 - t) + s * (1 - t) + (1 - s) * t + s * t) * M := by nlinarith
      _ = M := by rw [hsum, one_mul]

/-- Equatorial reflection-symmetric lookup $(\rho, \zeta) \mapsto T(\rho, |\zeta|)$. -/
def evenZLookup {α : Type*} (table : ℝ → ℝ → α) (ρ ζ : ℝ) : α := table ρ |ζ|

theorem evenZLookup_def {α : Type*} (table : ℝ → ℝ → α) (ρ ζ : ℝ) :
    evenZLookup table ρ ζ = table ρ |ζ| := rfl
@[simp, grind =] theorem evenZLookup_apply {α : Type*} (table : ℝ → ℝ → α) (ρ ζ : ℝ) :
    evenZLookup table ρ ζ = table ρ |ζ| := rfl
theorem evenZLookup_neg {α : Type*} (table : ℝ → ℝ → α) (ρ ζ : ℝ) :
    evenZLookup table ρ (-ζ) = evenZLookup table ρ ζ := by simp

/-- Recovery of the upper-half-plane polar root $\bar{\theta}_0 \in \mathbb{C}$ from a
nonnegative-$\zeta$ root table via $\pi - (\bar{\theta}_0)^*$ for $\zeta < 0$. -/
def recoverPolarRootHalfPlane (θPos : ℝ → ℝ → ℂ) (ρ ζ : ℝ) : ℂ :=
  if 0 ≤ ζ then θPos ρ |ζ| else (Real.pi : ℂ) - starRingEnd ℂ (θPos ρ |ζ|)

theorem recoverPolarRootHalfPlane_def (θPos : ℝ → ℝ → ℂ) (ρ ζ : ℝ) :
    recoverPolarRootHalfPlane θPos ρ ζ =
      if 0 ≤ ζ then θPos ρ |ζ| else (Real.pi : ℂ) - starRingEnd ℂ (θPos ρ |ζ|) := rfl

/-- On $\zeta \ge 0$, `recoverPolarRootHalfPlane` returns `θPos ρ ζ`. -/
theorem recoverPolarRootHalfPlane_of_nonneg (θPos : ℝ → ℝ → ℂ) (ρ : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    recoverPolarRootHalfPlane θPos ρ ζ = θPos ρ ζ := by
  rw [recoverPolarRootHalfPlane_def]; simp [hζ, abs_of_nonneg hζ]

/-- On $\zeta < 0$, `recoverPolarRootHalfPlane` returns $\pi$ minus the conjugate of
`θPos ρ (-ζ)`. -/
theorem recoverPolarRootHalfPlane_of_neg (θPos : ℝ → ℝ → ℂ) (ρ : ℝ) {ζ : ℝ} (hζ : ζ < 0) :
    recoverPolarRootHalfPlane θPos ρ ζ = (Real.pi : ℂ) - starRingEnd ℂ (θPos ρ (-ζ)) := by
  rw [recoverPolarRootHalfPlane_def]; simp [not_le.mpr hζ, abs_of_neg hζ]

/-- `recoverPolarRootHalfPlane` preserves the imaginary part across both hemispheres, keeping
upper-half-plane roots in the upper half-plane. -/
@[simp, grind =] theorem recoverPolarRootHalfPlane_im (θPos : ℝ → ℝ → ℂ) (ρ ζ : ℝ) :
    (recoverPolarRootHalfPlane θPos ρ ζ).im = (θPos ρ |ζ|).im := by
  rw [recoverPolarRootHalfPlane_def]; split_ifs <;> simp

/-- Exact polar-root soundness of `recoverPolarRootHalfPlane` for equatorially symmetric
complexified profiles: if `θPos ρ |ζ|` is a polar root at $(\rho, 0, |\zeta|)$, then
`recoverPolarRootHalfPlane θPos ρ ζ` is a polar root at $(\rho, 0, \zeta)$. -/
theorem recoverPolarRootHalfPlane_is_root {aC cC : ℂ → ℂ}
    (ha_sym : ∀ ϑ : ℂ, aC ((Real.pi : ℂ) - ϑ) = aC ϑ)
    (hc_sym : ∀ ϑ : ℂ, cC ((Real.pi : ℂ) - ϑ) = cC ϑ)
    (ha_conj : ∀ ϑ : ℂ, aC (starRingEnd ℂ ϑ) = starRingEnd ℂ (aC ϑ))
    (hc_conj : ∀ ϑ : ℂ, cC (starRingEnd ℂ ϑ) = starRingEnd ℂ (cC ϑ))
    (θPos : ℝ → ℝ → ℂ) (ρ ζ : ℝ)
    (hroot : polarSqDistComplex aC cC 0 (meridionalTarget ρ |ζ|) (θPos ρ |ζ|) = 0) :
    polarSqDistComplex aC cC 0 (meridionalTarget ρ ζ) (recoverPolarRootHalfPlane θPos ρ ζ) = 0 := by
  by_cases hζ : 0 ≤ ζ
  · rw [recoverPolarRootHalfPlane_of_nonneg θPos ρ hζ]
    simpa [abs_of_nonneg hζ] using hroot
  · have hζ' : ζ < 0 := lt_of_not_ge hζ
    rw [recoverPolarRootHalfPlane_of_neg θPos ρ hζ', ← abs_of_neg hζ']
    have htarget : meridionalTarget ρ ζ =
        !₂[(meridionalTarget ρ |ζ|) 0, (meridionalTarget ρ |ζ|) 1,
          -(meridionalTarget ρ |ζ|) 2] := by
      ext k; fin_cases k <;> simp [meridionalTarget_def, abs_of_neg hζ']
    rw [htarget]
    exact (polarSqDistComplex_pi_sub_conj_eq_zero_iff ha_sym hc_sym ha_conj hc_conj 0
      (meridionalTarget ρ |ζ|) (θPos ρ |ζ|)).mpr hroot

/-! ### Section 4: Local Density Interpolation and Meridional Density Modifier -/

/-- Local one-dimensional complex linear interpolant evaluating a grid vector density between real
nodes $t_0 \ne t_1$ at a complex root $w \in \mathbb{C}$. -/
def localLinearInterpComplex (t₀ t₁ : ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin 3))
    (w : ℂ) (j : Fin 3) : ℂ :=
  ((t₁ : ℂ) - w) / ((t₁ - t₀ : ℝ) : ℂ) * (v₀ j : ℂ) +
    (w - (t₀ : ℂ)) / ((t₁ - t₀ : ℝ) : ℂ) * (v₁ j : ℂ)

theorem localLinearInterpComplex_def (t₀ t₁ : ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin 3))
    (w : ℂ) (j : Fin 3) :
    localLinearInterpComplex t₀ t₁ v₀ v₁ w j =
      ((t₁ : ℂ) - w) / ((t₁ - t₀ : ℝ) : ℂ) * (v₀ j : ℂ) +
        (w - (t₀ : ℂ)) / ((t₁ - t₀ : ℝ) : ℂ) * (v₁ j : ℂ) := rfl

/-- Exactness of `localLinearInterpComplex` at the grid endpoints and on complex-affine vector
functions $w \mapsto a_j + b_j w$. -/
theorem localLinearInterpComplex_exact_affine {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁)
    (a b : EuclideanSpace ℝ (Fin 3)) (w : ℂ) (j : Fin 3) :
    let v := fun t : ℝ ↦ a + t • b
    localLinearInterpComplex t₀ t₁ (v t₀) (v t₁) w j = (a j : ℂ) + w * (b j : ℂ) := by
  have htC : ((t₁ - t₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht.symm)
  dsimp only; rw [localLinearInterpComplex_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  field_simp [htC]; push_cast; ring

/-- Frame-rotated meridional density modifier $\sigma_j^M(x) = \max(|(B_\alpha \boldsymbol{\sigma}
(\bar{\theta}, \bar{\phi}_0))_j|,
|(B_\alpha \boldsymbol{\sigma}(\bar{\theta}_0, \bar{\phi}))_j|)$. -/
def meridionalDensityModifier (α θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ)
    (σ : ℂ → ℂ → Fin 3 → ℂ) (j : Fin 3) : ℝ :=
  max ‖azimuthRotComplex α (σ (θb : ℂ) φb₀) j‖ ‖azimuthRotComplex α (σ θb₀ (φb : ℂ)) j‖

theorem meridionalDensityModifier_def (α θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ)
    (σ : ℂ → ℂ → Fin 3 → ℂ) (j : Fin 3) :
    meridionalDensityModifier α θb φb₀ θb₀ φb σ j =
      max ‖azimuthRotComplex α (σ (θb : ℂ) φb₀) j‖ ‖azimuthRotComplex α (σ θb₀ (φb : ℂ)) j‖ := rfl

/-- Nonnegativity of `meridionalDensityModifier`. -/
theorem meridionalDensityModifier_nonneg (α θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ)
    (σ : ℂ → ℂ → Fin 3 → ℂ) (j : Fin 3) :
    0 ≤ meridionalDensityModifier α θb φb₀ θb₀ φb σ j :=
  le_max_of_le_left (norm_nonneg _)

/-- On the reference meridian ($\alpha = 0$), `meridionalDensityModifier` agrees identically with
`stressletDensityModifier`. -/
@[simp, grind =] theorem meridionalDensityModifier_zero (θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ)
    (σ : ℂ → ℂ → Fin 3 → ℂ) (j : Fin 3) :
    meridionalDensityModifier 0 θb φb₀ θb₀ φb σ j =
      stressletDensityModifier θb φb₀ θb₀ φb σ j := by
  rw [meridionalDensityModifier_def, stressletDensityModifier_def, azimuthRotComplex_zero,
    azimuthRotComplex_zero]

private lemma norm_azimuthRotComplex_le_sqrt (α : ℝ) (v : Fin 3 → ℂ) (j : Fin 3) :
    ‖azimuthRotComplex α v j‖ ≤ Real.sqrt (∑ k : Fin 3, ‖v k‖ ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← sum_norm_sq_azimuthRotComplex α v]
  exact Finset.single_le_sum (f := fun k : Fin 3 ↦ ‖azimuthRotComplex α v k‖ ^ 2)
    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Unitary $\ell_2(\mathbb{C}^3)$ norm bound: for every target azimuth $\alpha$, any global bound
$M$ on the Euclidean norms of $\boldsymbol{\sigma}(\bar{\theta}, \bar{\phi}_0)$ and
$\boldsymbol{\sigma}(\bar{\theta}_0, \bar{\phi})$ dominates `meridionalDensityModifier`. -/
theorem meridionalDensityModifier_le_globalSup (α θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ)
    (σ : ℂ → ℂ → Fin 3 → ℂ) {M : ℝ}
    (hPhi : Real.sqrt (∑ k : Fin 3, ‖σ (θb : ℂ) φb₀ k‖ ^ 2) ≤ M)
    (hTheta : Real.sqrt (∑ k : Fin 3, ‖σ θb₀ (φb : ℂ) k‖ ^ 2) ≤ M) (j : Fin 3) :
    meridionalDensityModifier α θb φb₀ θb₀ φb σ j ≤ M := by
  rw [meridionalDensityModifier_def]
  exact max_le ((norm_azimuthRotComplex_le_sqrt α _ j).trans hPhi)
    ((norm_azimuthRotComplex_le_sqrt α _ j).trans hTheta)

/-- Real-vector specialization: when $\boldsymbol{\sigma}$ takes real values $u_\phi, u_\theta \in
\mathbb{R}^3$, `meridionalDensityModifier` is bounded by $\max(\|u_\phi\|, \|u_\theta\|)$ uniformly
in $\alpha$ and $j$. -/
theorem meridionalDensityModifier_ofReal_le_max_norm (α θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ)
    (σ : ℂ → ℂ → Fin 3 → ℂ) (uPhi uTheta : EuclideanSpace ℝ (Fin 3))
    (hPhi : ∀ k, σ (θb : ℂ) φb₀ k = (uPhi k : ℂ))
    (hTheta : ∀ k, σ θb₀ (φb : ℂ) k = (uTheta k : ℂ)) (j : Fin 3) :
    meridionalDensityModifier α θb φb₀ θb₀ φb σ j ≤ max ‖uPhi‖ ‖uTheta‖ := by
  rw [meridionalDensityModifier_def, funext hPhi, funext hTheta, azimuthRotComplex_ofReal,
    azimuthRotComplex_ofReal, Complex.norm_real, Complex.norm_real]
  have hb1 : ‖(azimuthRot α uPhi) j‖ ≤ ‖uPhi‖ := by
    simpa [(azimuthRot α).norm_map] using PiLp.norm_apply_le (azimuthRot α uPhi) j
  have hb2 : ‖(azimuthRot α uTheta) j‖ ≤ ‖uTheta‖ := by
    simpa [(azimuthRot α).norm_map] using PiLp.norm_apply_le (azimuthRot α uTheta) j
  exact max_le (hb1.trans (le_max_left _ _)) (hb2.trans (le_max_right _ _))

/-! ### Section 5: Fast Error Indicator -/

/-- Fast error indicator $E^\kappa[\boldsymbol{\sigma}](x) = \sum_{j=1}^3 \sigma_j^M(x)\,
10^{L_j^\kappa(\rho, \zeta)}$ combining the meridional density modifier with interpolated
logarithmic indicator tables. -/
def fastErrorIndicator (σMod logTable : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, σMod j * (10 : ℝ) ^ (logTable j)

theorem fastErrorIndicator_def (σMod logTable : Fin 3 → ℝ) :
    fastErrorIndicator σMod logTable = ∑ j : Fin 3, σMod j * (10 : ℝ) ^ (logTable j) := rfl
@[simp, grind =] theorem fastErrorIndicator_apply (σMod logTable : Fin 3 → ℝ) :
    fastErrorIndicator σMod logTable = ∑ j : Fin 3, σMod j * (10 : ℝ) ^ (logTable j) := rfl

/-- Nonnegativity of `fastErrorIndicator` whenever the density modifier is componentwise
nonnegative. -/
theorem fastErrorIndicator_nonneg {σMod : Fin 3 → ℝ} (hσ : ∀ j, 0 ≤ σMod j)
    (logTable : Fin 3 → ℝ) : 0 ≤ fastErrorIndicator σMod logTable :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hσ j) (Real.rpow_nonneg (by norm_num) _)

/-- Homogeneous scaling of `fastErrorIndicator` in the density modifier. -/
theorem fastErrorIndicator_smul (c : ℝ) (σMod logTable : Fin 3 → ℝ) :
    fastErrorIndicator (fun j ↦ c * σMod j) logTable = c * fastErrorIndicator σMod logTable := by
  simp only [fastErrorIndicator_def, Finset.mul_sum, mul_assoc]

/-- Monotonicity of `fastErrorIndicator` in both the density modifier and the log-indicator
table. -/
theorem fastErrorIndicator_mono {σ₁ σ₂ L₁ L₂ : Fin 3 → ℝ}
    (hσ_nonneg : ∀ j, 0 ≤ σ₁ j) (hσ : ∀ j, σ₁ j ≤ σ₂ j) (hL : ∀ j, L₁ j ≤ L₂ j) :
    fastErrorIndicator σ₁ L₁ ≤ fastErrorIndicator σ₂ L₂ := by
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul (hσ j) ?_ (Real.rpow_nonneg (by norm_num) _)
    ((hσ_nonneg j).trans (hσ j))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) (hL j)

/-- Exact recovery of the output-collapsed classification indicator from `fastErrorIndicator` on
the reference meridian ($\alpha = 0$) whenever $E_j \ge \delta_{\mathrm{floor}} > 0$. -/
theorem fastErrorIndicator_eq_collapsed_sum (nθ nφ : ℕ) (a c : ℝ → ℝ) (aC cC : ℂ → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ) (φ₀ ϑ₀ : ℝ → ℂ)
    (σ : ℂ → ℂ → Fin 3 → ℂ) {δFloor : ℝ} (hδ : 0 < δFloor)
    (hle : ∀ j : Fin 3,
      δFloor ≤ stressletCollapsedIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ j) :
    fastErrorIndicator (meridionalDensityModifier 0 θb φb₀ θb₀ φb σ)
      (fun j ↦ indicatorLogEntry δFloor
        (stressletCollapsedIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ j)) =
      ∑ j : Fin 3, stressletCollapsedIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ j *
        stressletDensityModifier θb φb₀ θb₀ φb σ j := by
  rw [fastErrorIndicator_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [meridionalDensityModifier_zero, rpow_ten_indicatorLogEntry_of_le hδ (hle j), mul_comm]

/-- Unconditional upper-bound soundness on the reference meridian ($\alpha = 0$): for any positive
floor $\delta_{\mathrm{floor}} > 0$, `fastErrorIndicator` dominates `stressletMaxIndicator` even
when components lie below the floor. -/
theorem stressletMaxIndicator_le_fastErrorIndicator (nθ nφ : ℕ) (a c : ℝ → ℝ) (aC cC : ℂ → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ) (φ₀ ϑ₀ : ℝ → ℂ)
    (σ : ℂ → ℂ → Fin 3 → ℂ) {δFloor : ℝ} (hδ : 0 < δFloor) :
    stressletMaxIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ σ ≤
      fastErrorIndicator (meridionalDensityModifier 0 θb φb₀ θb₀ φb σ)
        (fun j ↦ indicatorLogEntry δFloor
          (stressletCollapsedIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ j)) := by
  refine (stressletMaxIndicator_le_classificationIndicator
    nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ σ).trans ?_
  rw [fastErrorIndicator_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [meridionalDensityModifier_zero, rpow_ten_indicatorLogEntry hδ,
    mul_comm (stressletDensityModifier θb φb₀ θb₀ φb σ j)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (stressletDensityModifier_nonneg θb φb₀ θb₀ φb σ j)

/-! ### Section 6: Fast Target Classifier and Optimality Properties -/

/-- Quadrature regime selected by the fast target classifier: either tensor-product quadrature
with upsampling factor $\kappa$ (`upsampled κ`, with $\kappa = 1$ denoting the base rule) or
close-evaluation special quadrature (`specialQuadrature`). -/
inductive QuadratureRegime : Type
  | upsampled (κ : ℕ)
  | specialQuadrature
  deriving DecidableEq, Repr

/-- On-the-fly fast target classifier scanning admissible upsampling factors `kappas` in order and
selecting the first $\kappa$ satisfying $E(\kappa) \le \epsilon$, or falling back to
`specialQuadrature` if no admissible factor meets tolerance $\epsilon$. -/
def classifyTarget (kappas : List ℕ) (E : ℕ → ℝ) (ε : ℝ) : QuadratureRegime :=
  match kappas with
  | [] => .specialQuadrature
  | κ :: rest => if E κ ≤ ε then .upsampled κ else classifyTarget rest E ε

theorem classifyTarget_def (kappas : List ℕ) (E : ℕ → ℝ) (ε : ℝ) :
    classifyTarget kappas E ε = match kappas with
      | [] => .specialQuadrature
      | κ :: rest => if E κ ≤ ε then .upsampled κ else classifyTarget rest E ε := by
  cases kappas <;> rfl
@[simp, grind =] theorem classifyTarget_nil (E : ℕ → ℝ) (ε : ℝ) :
    classifyTarget [] E ε = .specialQuadrature := rfl
@[simp, grind =] theorem classifyTarget_cons (κ : ℕ) (rest : List ℕ) (E : ℕ → ℝ) (ε : ℝ) :
    classifyTarget (κ :: rest) E ε =
      if E κ ≤ ε then .upsampled κ else classifyTarget rest E ε := rfl

/-- Tolerance soundness: whenever `classifyTarget` assigns `upsampled κ`, $\kappa$ belongs to the
admissible list `kappas` and satisfies the error tolerance $E(\kappa) \le \epsilon$. -/
theorem classifyTarget_upsampled_sound {kappas : List ℕ} {E : ℕ → ℝ} {ε : ℝ} {κ : ℕ}
    (h : classifyTarget kappas E ε = .upsampled κ) : κ ∈ kappas ∧ E κ ≤ ε := by
  induction kappas with
  | nil => simp at h
  | cons a rest ih =>
    rw [classifyTarget_cons] at h
    split_ifs at h with ha
    · cases h; exact ⟨List.mem_cons_self, ha⟩
    · rcases ih h with ⟨hmem, hle⟩; exact ⟨List.mem_cons_of_mem a hmem, hle⟩

/-- Cost-minimality / optimality: when `kappas` is strictly increasing (`kappas.SortedLT`) and
`classifyTarget` selects `upsampled κ`, every smaller admissible factor $\kappa' < \kappa$
violates the tolerance ($\epsilon < E(\kappa')$). -/
theorem classifyTarget_upsampled_minimal {kappas : List ℕ} (hsort : kappas.SortedLT)
    {E : ℕ → ℝ} {ε : ℝ} {κ : ℕ} (h : classifyTarget kappas E ε = .upsampled κ)
    {κ' : ℕ} (hmem : κ' ∈ kappas) (hlt : κ' < κ) : ε < E κ' := by
  rw [List.sortedLT_iff_pairwise] at hsort
  induction kappas with
  | nil => simp at h
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    rw [classifyTarget_cons] at h
    split_ifs at h with ha
    · cases h
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (hsort.1 _ hrest) (not_lt_of_gt hlt)
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact lt_of_not_ge ha
      · exact ih hsort.2 h hrest

/-- Completeness of the special-quadrature fallback: `classifyTarget` returns `specialQuadrature`
if and only if every admissible upsampling factor exceeds the requested tolerance. -/
theorem classifyTarget_eq_specialQuadrature_iff (kappas : List ℕ) (E : ℕ → ℝ) (ε : ℝ) :
    classifyTarget kappas E ε = .specialQuadrature ↔ ∀ κ ∈ kappas, ε < E κ := by
  induction kappas with
  | nil => simp
  | cons a rest ih =>
    rw [classifyTarget_cons, List.forall_mem_cons]
    split_ifs with ha
    · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h.1 (not_lt_of_ge ha)⟩
    · exact ⟨fun h ↦ ⟨lt_of_not_ge ha, ih.mp h⟩, fun h ↦ ih.mpr h.2⟩

/-- Existence of an upsampled regime assignment is equivalent to existence of an admissible factor
meeting the tolerance. -/
theorem exists_classifyTarget_upsampled_iff (kappas : List ℕ) (E : ℕ → ℝ) (ε : ℝ) :
    (∃ κ, classifyTarget kappas E ε = .upsampled κ) ↔ ∃ κ ∈ kappas, E κ ≤ ε := by
  cases h : classifyTarget kappas E ε with
  | upsampled κ =>
    rcases classifyTarget_upsampled_sound h with ⟨hmem, hle⟩
    exact ⟨fun _ ↦ ⟨κ, hmem, hle⟩, fun _ ↦ ⟨κ, rfl⟩⟩
  | specialQuadrature =>
    have hall := (classifyTarget_eq_specialQuadrature_iff kappas E ε).mp h
    exact ⟨(fun ⟨_, hk⟩ ↦ by cases hk),
      fun ⟨κ, hmem, hle⟩ ↦ absurd (hall κ hmem) (not_lt_of_ge hle)⟩

/-- Tolerance monotonicity: relaxing the tolerance ($\epsilon_1 \le \epsilon_2$) on a sorted list
`kappas` preserves upsampled resolution with upsampling factor $\kappa_2 \le \kappa_1$. -/
theorem classifyTarget_mono_tol {kappas : List ℕ} (hsort : kappas.SortedLT)
    {E : ℕ → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {κ₁ : ℕ}
    (h₁ : classifyTarget kappas E ε₁ = .upsampled κ₁) :
    ∃ κ₂, classifyTarget kappas E ε₂ = .upsampled κ₂ ∧ κ₂ ≤ κ₁ := by
  rw [List.sortedLT_iff_pairwise] at hsort
  induction kappas with
  | nil => simp at h₁
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    rw [classifyTarget_cons] at h₁ ⊢
    split_ifs at h₁ with ha₁
    · cases h₁
      have hcond : E κ₁ ≤ ε₂ := ha₁.trans hε
      simp [hcond]
    · split_ifs with ha₂
      · exact ⟨a, rfl, (hsort.1 _ (classifyTarget_upsampled_sound h₁).1).le⟩
      · exact ih hsort.2 h₁

/-- Indicator anti-monotonicity: if $E_1(\kappa) \le E_2(\kappa)$ for all $\kappa \in \text{kappas}$
on a sorted list `kappas`, any target resolved by `upsampled κ₂` under $E_2$ is resolved under
$E_1$ with $\kappa_1 \le \kappa_2$. -/
theorem classifyTarget_anti_indicator {kappas : List ℕ} (hsort : kappas.SortedLT)
    {E₁ E₂ : ℕ → ℝ} (hE : ∀ κ ∈ kappas, E₁ κ ≤ E₂ κ) (ε : ℝ) {κ₂ : ℕ}
    (h₂ : classifyTarget kappas E₂ ε = .upsampled κ₂) :
    ∃ κ₁, classifyTarget kappas E₁ ε = .upsampled κ₁ ∧ κ₁ ≤ κ₂ := by
  rw [List.sortedLT_iff_pairwise] at hsort
  induction kappas with
  | nil => simp at h₂
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    rw [classifyTarget_cons] at h₂ ⊢
    split_ifs at h₂ with ha₂
    · cases h₂
      have hcond : E₁ κ₂ ≤ ε := (hE κ₂ List.mem_cons_self).trans ha₂
      simp [hcond]
    · split_ifs with ha₁
      · exact ⟨a, rfl, (hsort.1 _ (classifyTarget_upsampled_sound h₂).1).le⟩
      · exact ih hsort.2 (fun κ hmem ↦ hE κ (List.mem_cons_of_mem a hmem)) h₂

/-- Sharpness of the local meridional density modifier relative to conservative global supremum
scaling $M$: whenever global scaling resolves a target at factor $\kappa_{\mathrm{glob}}$, the
local modifier resolves it at $\kappa_{\mathrm{loc}} \le \kappa_{\mathrm{glob}}$, and whenever the
local modifier activates `specialQuadrature`, global scaling also activates `specialQuadrature`. -/
theorem classifyTarget_local_vs_global_modifier {kappas : List ℕ} (hsort : kappas.SortedLT)
    (α θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ) (σ : ℂ → ℂ → Fin 3 → ℂ) {M : ℝ}
    (hPhi : Real.sqrt (∑ k : Fin 3, ‖σ (θb : ℂ) φb₀ k‖ ^ 2) ≤ M)
    (hTheta : Real.sqrt (∑ k : Fin 3, ‖σ θb₀ (φb : ℂ) k‖ ^ 2) ≤ M)
    (logTable : ℕ → Fin 3 → ℝ) (ε : ℝ) :
    let Eloc := fun κ ↦
      fastErrorIndicator (meridionalDensityModifier α θb φb₀ θb₀ φb σ) (logTable κ)
    let Eglob := fun κ ↦ fastErrorIndicator (fun _ ↦ M) (logTable κ)
    (∀ κ₂, classifyTarget kappas Eglob ε = .upsampled κ₂ →
      ∃ κ₁, classifyTarget kappas Eloc ε = .upsampled κ₁ ∧ κ₁ ≤ κ₂) ∧
    (classifyTarget kappas Eloc ε = .specialQuadrature →
      classifyTarget kappas Eglob ε = .specialQuadrature) := by
  intro Eloc Eglob
  have hle : ∀ κ, Eloc κ ≤ Eglob κ := fun κ ↦
    fastErrorIndicator_mono (meridionalDensityModifier_nonneg α θb φb₀ θb₀ φb σ)
      (meridionalDensityModifier_le_globalSup α θb φb₀ θb₀ φb σ hPhi hTheta) fun _ ↦ le_rfl
  refine ⟨fun κ₂ h₂ ↦ classifyTarget_anti_indicator hsort (fun κ _ ↦ hle κ) ε h₂, fun hsp ↦ ?_⟩
  rw [classifyTarget_eq_specialQuadrature_iff] at hsp ⊢
  exact fun κ hmem ↦ (hsp κ hmem).trans_le (hle κ)

end Papers.arxiv_2609_11778
end
