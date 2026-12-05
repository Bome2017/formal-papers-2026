module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import Papers.arxiv_2605_13033.Definitions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Wulff Shape Map and Graphical Normal Correspondence

Homogeneous degree-one support extension, spherical gradient on `S²`, the Wulff shape map
`ξ(ν) = DF(ν) + F(ν)ν`, specialization to the isotropic energy `F ≡ 1` (yielding `S²`) and the
Dirichlet anisotropic energy `F(ν) = ν₃⁻¹ - ν₃` (yielding a paraboloid), and the signed normal
correspondence between implicit separable surfaces and local graphs, formalized in Lean with
standard axioms from Section 1 (lines 79–93, 105) and Remark 1.3(3) of Rafael López, *"Separable
surfaces that are critical points of the Dirichlet energy"* (`arXiv:2605.13033`).

## Main declarations
- `Papers.arxiv_2605_13033.supportExt1`, `Papers.arxiv_2605_13033.sphericalGrad`,
  `Papers.arxiv_2605_13033.wulffShapeMap`: homogeneous extension, tangential gradient on `S²`,
  and Wulff shape map with `_def` and `_apply` lemmas.
- `Papers.arxiv_2605_13033.wulffShapeMap_eq_sphericalGrad_add`: the Wulff shape identity
  `ξ(ν) = DF(ν) + F(ν)ν` for differentiable `F` at unit vectors `ν`.
- `Papers.arxiv_2605_13033.wulffShapeMap_isotropic`: the Wulff shape of `F ≡ 1` is `S²`.
- `Papers.arxiv_2605_13033.wulffShapeMap_dirichlet`: explicit coordinates and paraboloid
  equations for the Wulff shape of `F(ν) = ν₃⁻¹ - ν₃`.
- `Papers.arxiv_2605_13033.separableUnitNormal_eq_sign_smul_graphUpwardNormal`: signed unit
  normal correspondence between `separableUnitNormal` and `TauCeti.graphUpwardNormal`.

## Source correspondence
- `separable-harmonic-for-arxiv.tex`, Section 1 (lines 79–93, 105)
  and Remark 1.3(3) (line 161).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_13033

open InnerProductSpace Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Part 1: Homogeneous extension, spherical gradient, and Wulff shape map -/

section WulffMap

/-- Homogeneous degree-one radial extension `v ↦ ‖v‖ * F (‖v‖⁻¹ • v)` of
`F : EuclideanSpace ℝ (Fin 3) → ℝ`. -/
@[expose] noncomputable def supportExt1 (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖v‖ * F (‖v‖⁻¹ • v)

/-- Unfolding identity for `supportExt1`. -/
theorem supportExt1_def (F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    supportExt1 F = fun v ↦ ‖v‖ * F (‖v‖⁻¹ • v) := rfl

/-- Pointwise evaluation formula for `supportExt1`. -/
@[simp, grind =] theorem supportExt1_apply (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    supportExt1 F v = ‖v‖ * F (‖v‖⁻¹ • v) := rfl

/-- Positive degree-one homogeneity of `supportExt1 F`. -/
theorem supportExt1_smul_of_pos (F : EuclideanSpace ℝ (Fin 3) → ℝ) {t : ℝ} (ht : 0 < t)
    (v : EuclideanSpace ℝ (Fin 3)) :
    supportExt1 F (t • v) = t * supportExt1 F v := by
  simp only [supportExt1_apply, norm_smul, Real.norm_of_nonneg ht.le, mul_inv_rev, mul_smul]
  rw [inv_smul_smul₀ ht.ne', mul_assoc]

/-- Spherical (tangential) gradient `DF(ν) = ∇F(ν) - ⟪∇F(ν), ν⟫ ν` at `ν ∈ S²`. -/
@[expose] noncomputable def sphericalGrad (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∇ F ν - ⟪∇ F ν, ν⟫_ℝ • ν

/-- Unfolding identity for `sphericalGrad`. -/
theorem sphericalGrad_def (F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    sphericalGrad F = fun ν ↦ ∇ F ν - ⟪∇ F ν, ν⟫_ℝ • ν := rfl

/-- Pointwise evaluation formula for `sphericalGrad`. -/
@[simp, grind =] theorem sphericalGrad_apply (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : EuclideanSpace ℝ (Fin 3)) :
    sphericalGrad F ν = ∇ F ν - ⟪∇ F ν, ν⟫_ℝ • ν := rfl

/-- At any unit vector `ν`, `sphericalGrad F ν` is orthogonal to `ν`. -/
theorem inner_sphericalGrad_self (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    {ν : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν‖ = 1) :
    ⟪sphericalGrad F ν, ν⟫_ℝ = 0 := by
  simp only [sphericalGrad_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hν, one_pow, mul_one, sub_self]

/-- Wulff shape map `ξ(ν) = ∇(supportExt1 F)(ν)` associated with `F`. -/
@[expose] noncomputable def wulffShapeMap (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∇ (supportExt1 F) ν

/-- Unfolding identity for `wulffShapeMap`. -/
theorem wulffShapeMap_def (F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    wulffShapeMap F = fun ν ↦ ∇ (supportExt1 F) ν := rfl

/-- Pointwise evaluation formula for `wulffShapeMap`. -/
@[simp, grind =] theorem wulffShapeMap_apply (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : EuclideanSpace ℝ (Fin 3)) :
    wulffShapeMap F ν = ∇ (supportExt1 F) ν := rfl

/-- **Wulff shape formula**: for `F` differentiable at a unit vector `ν` (`‖ν‖ = 1`),
`wulffShapeMap F ν = sphericalGrad F ν + F ν • ν`. -/
theorem wulffShapeMap_eq_sphericalGrad_add {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ν : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F ν) (hν : ‖ν‖ = 1) :
    wulffShapeMap F ν = sphericalGrad F ν + F ν • ν := by
  have hν0 : ν ≠ 0 := fun h ↦ by simp [h] at hν
  have hn : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖) (innerSL ℝ ν) ν := by
    simpa [hν] using TauCeti.hasFDerivAt_norm_of_ne hν0
  have hr : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖⁻¹) (-innerSL ℝ ν) ν := by
    have hinv1 : HasFDerivAt (fun t : ℝ ↦ t⁻¹)
        (ContinuousLinearMap.toSpanSingleton ℝ (-(‖ν‖ ^ 2)⁻¹)) ‖ν‖ :=
      hasFDerivAt_inv (by simp [hν])
    refine (hinv1.comp ν hn).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [hν]
  have hu : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖⁻¹ • v)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + (-innerSL ℝ ν).smulRight ν) ν := by
    refine (hr.smul (hasFDerivAt_id ν)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [hν]
  have hF_at : HasFDerivAt F (innerSL ℝ (∇ F ν)) (‖ν‖⁻¹ • ν) := by
    rw [hν, inv_one, one_smul]
    exact hasGradientAt_iff_hasFDerivAt.mp hF.hasGradientAt
  have hFu : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ F (‖v‖⁻¹ • v))
      (innerSL ℝ (sphericalGrad F ν)) ν := by
    refine (HasFDerivAt.comp (g := F) (f := fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖⁻¹ • v)
      ν hF_at hu).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, neg_apply, innerSL_apply_apply, sphericalGrad_apply]
    rw [inner_add_right, inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hprod : HasFDerivAt (supportExt1 F)
      (innerSL ℝ (sphericalGrad F ν + F ν • ν)) ν := by
    rw [supportExt1_def]
    refine (hn.mul hFu).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hν, inv_one, one_smul]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [wulffShapeMap_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hprod).gradient

end WulffMap

/-! ### Part 2: Isotropic and Dirichlet Wulff shapes -/

section IsotropicAndDirichlet

/-- **Isotropic Wulff shape (`F ≡ 1`)**: for `F_iso := fun _ ↦ 1` and `‖ν‖ = 1`, the Wulff shape
map satisfies `wulffShapeMap F_iso ν = ν` and `‖wulffShapeMap F_iso ν‖ = 1` (the round sphere
`S²`). -/
theorem wulffShapeMap_isotropic {ν : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν‖ = 1) :
    let F_iso : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    wulffShapeMap F_iso ν = ν ∧ ‖wulffShapeMap F_iso ν‖ = 1 := by
  intro F_iso
  have hdiff : DifferentiableAt ℝ F_iso ν := differentiableAt_const 1
  have hgrad : ∇ F_iso ν = 0 := (hasGradientAt_const (c := (1 : ℝ)) (x := ν)).gradient
  have hsg : sphericalGrad F_iso ν = 0 := by rw [sphericalGrad_apply, hgrad]; simp
  have hxi : wulffShapeMap F_iso ν = ν := by
    rw [wulffShapeMap_eq_sphericalGrad_add hdiff hν, hsg, zero_add]
    simp [F_iso]
  exact ⟨hxi, by rw [hxi, hν]⟩

private theorem hasGradientAt_dirichletDensity {ν : EuclideanSpace ℝ (Fin 3)} (hν2 : ν 2 ≠ 0) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 2)⁻¹ - x 2)
      ((-(ν 2 ^ 2)⁻¹ - 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ν := by
  have hproj : HasGradientAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2)
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ν := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    have hL : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ν :=
      ContinuousLinearMap.hasFDerivAt _
    refine hL.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [EuclideanSpace.inner_single_left]
  exact HasDerivAt.comp_hasGradientAt (g := fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2)
    ((hasDerivAt_inv hν2).sub (hasDerivAt_id (ν 2))) hproj

/-- **Wulff shape of the Dirichlet energy**: for `F_dir := fun ν ↦ (ν 2)⁻¹ - ν 2`, whenever
`‖ν‖ = 1` and `ν 2 ≠ 0`, `wulffShapeMap F_dir ν` has coordinates
`(2 * ν₀ / ν₂, 2 * ν₁ / ν₂, -(ν₀² + ν₁²) / ν₂²)`, which satisfy the paraboloid equations
`ξ₂ = -(1 / 4) * (ξ₀² + ξ₁²)` and `(-ξ)₂ = (1 / 4) * ((-ξ)₀² + (-ξ)₁²)`. -/
theorem wulffShapeMap_dirichlet {ν : EuclideanSpace ℝ (Fin 3)}
    (hν : ‖ν‖ = 1) (hν2 : ν 2 ≠ 0) :
    let F_dir : EuclideanSpace ℝ (Fin 3) → ℝ := fun ν ↦ (ν 2)⁻¹ - ν 2
    let ξ := wulffShapeMap F_dir ν
    ξ = WithLp.toLp 2 ![2 * ν 0 / ν 2, 2 * ν 1 / ν 2, -((ν 0 ^ 2 + ν 1 ^ 2) / ν 2 ^ 2)] ∧
      ξ 2 = -(1 / 4) * (ξ 0 ^ 2 + ξ 1 ^ 2) ∧
      (-ξ) 2 = (1 / 4) * ((-ξ) 0 ^ 2 + (-ξ) 1 ^ 2) := by
  intro F_dir ξ
  have hgrad := hasGradientAt_dirichletDensity hν2
  have hnabla : ∇ F_dir ν = (-(ν 2 ^ 2)⁻¹ - 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    hgrad.gradient
  have hinner : ⟪∇ F_dir ν, ν⟫_ℝ = (-(ν 2 ^ 2)⁻¹ - 1) * ν 2 := by
    rw [hnabla, inner_smul_left, EuclideanSpace.inner_single_left]; simp
  have hnorm_sq : ν 0 ^ 2 + ν 1 ^ 2 = 1 - ν 2 ^ 2 := by
    have h1 : ‖ν‖ ^ 2 = 1 := by rw [hν, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
    linarith
  have hξ : ξ =
      WithLp.toLp 2 ![2 * ν 0 / ν 2, 2 * ν 1 / ν 2, -((ν 0 ^ 2 + ν 1 ^ 2) / ν 2 ^ 2)] := by
    dsimp only [ξ]
    rw [wulffShapeMap_eq_sphericalGrad_add hgrad.differentiableAt hν, sphericalGrad_apply,
      hinner, hnabla]
    ext i
    fin_cases i
    · simp; field_simp; ring
    · simp; field_simp; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, Matrix.cons_val]
      rw [hnorm_sq]; field_simp; ring
  refine ⟨hξ, ?_, ?_⟩
  · rw [hξ]; simp only [Matrix.cons_val]; ring
  · rw [hξ]; simp only [PiLp.neg_apply, Matrix.cons_val]; ring

end IsotropicAndDirichlet

/-! ### Part 3: Separable unit normal and graphical upward normal -/

section SeparableNormals

private theorem hasDerivAt_pt_coord (i : Fin 2) (x y : ℝ) :
    HasDerivAt (fun t ↦ pt (if i = 0 then t else x) (if i = 1 then t else y))
      (EuclideanSpace.single i (1 : ℝ)) (if i = 0 then x else y) := by
  fin_cases i
  · have hfun : (fun t ↦ pt t y) = fun t ↦ pt 0 y + t • EuclideanSpace.single 0 (1 : ℝ) := by
      ext t j; fin_cases j <;> simp
    simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, zero_ne_one]
    rw [hfun]
    simpa using
      ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (pt 0 y)
  · have hfun : (fun s ↦ pt x s) = fun s ↦ pt x 0 + s • EuclideanSpace.single 1 (1 : ℝ) := by
      ext s j; fin_cases j <;> simp
    simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [hfun]
    simpa using
      ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (pt x 0)

private theorem sign_div_abs_mul {a v : ℝ} (ha_ne : a ≠ 0) (hv_ne : v ≠ 0) :
    a / (|a| * v) = (if 0 < a then (1 : ℝ) else -1) * v⁻¹ := by
  by_cases ha : 0 < a
  · simp only [ha, ↓reduceIte]; rw [abs_of_pos ha]; field_simp
  · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha) ha_ne
    simp only [ha, ↓reduceIte]; rw [abs_of_neg ha_neg]; field_simp

/-- **Signed normal correspondence**: on a separable surface `f(x) + g(y) + h(z) = 0` locally
represented as a differentiable graph `z = φ(x, y)` with `h'(φ(x, y)) ≠ 0`, `separableUnitNormal`
coincides with `±TauCeti.graphUpwardNormal φ (pt x y)` according to the sign of `h'(φ(x, y))`. -/
theorem separableUnitNormal_eq_sign_smul_graphUpwardNormal
    {f g h : ℝ → ℝ} {I J K : Set ℝ} (hsep : IsSeparableFunctions f g h I J K)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ J) (hz : φ (pt x y) ∈ K)
    (hh' : deriv h (φ (pt x y)) ≠ 0) (hφ : DifferentiableAt ℝ φ (pt x y))
    (heq : ∀ᶠ q in 𝓝 (pt x y), f (q 0) + g (q 1) + h (φ q) = 0) :
    separableUnitNormal f g h x y (φ (pt x y)) =
      (if 0 < deriv h (φ (pt x y)) then (1 : ℝ) else -1) •
        TauCeti.graphUpwardNormal φ (pt x y) := by
  rw [isSeparableFunctions_iff] at hsep
  rcases hsep with ⟨hI, _, _, hJ, _, _, hK, _, _, hf, hg, hh⟩
  set p := pt x y
  set a := deriv h (φ p)
  set v := TauCeti.graphAreaElement φ p
  have hfd : HasDerivAt f (deriv f x) x :=
    ((hf.differentiableOn (by simp)).differentiableAt (hI.mem_nhds hx)).hasDerivAt
  have hgd : HasDerivAt g (deriv g y) y :=
    ((hg.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds hy)).hasDerivAt
  have hhd : HasDerivAt h a (φ p) :=
    ((hh.differentiableOn (by simp)).differentiableAt (hK.mem_nhds hz)).hasDerivAt
  have hptx : HasDerivAt (fun t ↦ pt t y) (EuclideanSpace.single 0 (1 : ℝ)) x := by
    simpa using hasDerivAt_pt_coord 0 x y
  have hpty : HasDerivAt (fun s ↦ pt x s) (EuclideanSpace.single 1 (1 : ℝ)) y := by
    simpa using hasDerivAt_pt_coord 1 x y
  have hφx : HasDerivAt (fun t ↦ φ (pt t y)) (pdX φ x y) x := by
    rw [pdX_eq_fderiv hφ]; exact hφ.hasFDerivAt.comp_hasDerivAt x hptx
  have hφy : HasDerivAt (fun s ↦ φ (pt x s)) (pdY φ x y) y := by
    rw [pdY_eq_fderiv hφ]; exact hφ.hasFDerivAt.comp_hasDerivAt y hpty
  have hevx : (fun t ↦ f t + g y + h (φ (pt t y))) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hptx.continuousAt.preimage_mem_nhds heq] with t ht; simpa using ht
  have hevy : (fun s ↦ f x + g s + h (φ (pt x s))) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hpty.continuousAt.preimage_mem_nhds heq] with s hs; simpa using hs
  have hfx : deriv f x = -(a * pdX φ x y) := by
    have hdx : HasDerivAt ((fun t ↦ f t + g y) + (h ∘ fun t ↦ φ (pt t y)))
        (deriv f x + a * pdX φ x y) x := (hfd.add_const (g y)).add (hhd.comp x hφx)
    have h0 : deriv (fun t ↦ f t + g y + h (φ (pt t y))) x = deriv f x + a * pdX φ x y := hdx.deriv
    rw [hevx.deriv_eq, Pi.zero_def, deriv_const'] at h0
    linarith
  have hgy : deriv g y = -(a * pdY φ x y) := by
    have hdy : HasDerivAt ((fun s ↦ f x + g s) + (h ∘ fun s ↦ φ (pt x s)))
        (deriv g y + a * pdY φ x y) y := (hgd.const_add (f x)).add (hhd.comp y hφy)
    have h0 : deriv (fun s ↦ f x + g s + h (φ (pt x s))) y = deriv g y + a * pdY φ x y := hdy.deriv
    rw [hevy.deriv_eq, Pi.zero_def, deriv_const'] at h0
    linarith
  have hden : √(deriv f x ^ 2 + deriv g y ^ 2 + deriv h (φ p) ^ 2) = |a| * v := by
    have hsq : deriv f x ^ 2 + deriv g y ^ 2 + a ^ 2 = a ^ 2 * v ^ 2 := by
      rw [hfx, hgy, show a ^ 2 * v ^ 2 = a ^ 2 * (1 + ‖∇ φ p‖ ^ 2) by
        rw [TauCeti.sq_graphAreaElement], norm_sq_gradient_pt hφ]
      ring
    change √(deriv f x ^ 2 + deriv g y ^ 2 + a ^ 2) = |a| * v
    rw [hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq (TauCeti.graphAreaElement_pos φ p).le]
  have hsgn := sign_div_abs_mul hh' (TauCeti.graphAreaElement_ne_zero φ p)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, separableUnitNormal_zero, PiLp.smul_apply, smul_eq_mul]
    rw [hden, hfx, show TauCeti.graphUpwardNormal φ p (0 : Fin 3) = -v⁻¹ * (∇ φ p) 0 from
      TauCeti.graphUpwardNormal_castSucc φ p 0, gradient_pt_zero hφ,
      show -(a * pdX φ x y) / (|a| * v) = (a / (|a| * v)) * (-pdX φ x y) by ring, hsgn]
    ring
  · simp only [Fin.mk_one, Fin.isValue, separableUnitNormal_one, PiLp.smul_apply, smul_eq_mul]
    rw [hden, hgy, show TauCeti.graphUpwardNormal φ p (1 : Fin 3) = -v⁻¹ * (∇ φ p) 1 from
      TauCeti.graphUpwardNormal_castSucc φ p 1, gradient_pt_one hφ,
      show -(a * pdY φ x y) / (|a| * v) = (a / (|a| * v)) * (-pdY φ x y) by ring, hsgn]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, separableUnitNormal_two, PiLp.smul_apply, smul_eq_mul]
    rw [hden, show TauCeti.graphUpwardNormal φ p (2 : Fin 3) = v⁻¹ from
      TauCeti.graphUpwardNormal_last φ p]
    exact hsgn

end SeparableNormals

end Papers.arxiv_2605_13033
