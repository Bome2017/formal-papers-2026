module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import PaperLib.Dynamics.Billiard.PlanarReflection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Planar Billiards, Confocal Ellipses, and Circle String Construction

This module formalizes the foundational planar billiard definitions and introductory geometric
results of Grigoriy Yakovlev, *"Mathematical Billiards"* (`arXiv:2608.07603`), corresponding to
Section 1 (Introduction, `main.tex` lines 37–112):

- **Complex–product bridge, optical reflection, and caustics**: canonical identifications
  `complexOfProd : ℝ × ℝ → ℂ` and `prodOfComplex : ℂ → ℝ × ℝ` linking `Dynamics.planarDot`,
  `Dynamics.planarDet`, `Dynamics.planarNormSq`, and `Dynamics.planarNorm` to complex arithmetic;
  the optical velocity reflection law `IsOpticalReflection` and unoriented tangent-line reflection
  `IsTangentLineReflection` built on `Dynamics.planarNormRefl`, equal-angle characterizations,
  and smooth regular caustic predicates `IsTangentToCurve`, `IsBilliardCausticAt`, and
  `IsCausticForCurve`.
- **The billiard property of the ellipse**: algebraic ellipse locus `ellipseSet`, confocal
  ellipses `AreConfocalEllipses`, outward normal `ellipseNormalVec` and tangent
  `ellipseTangentVec`, tangent lines `IsTangentLineToEllipse` with exact discriminant equation
  `isTangentLineToEllipse_iff`, the focal distance and bisector theorem `ellipse_focal_bisector`,
  the single-bounce confocal reflection theorem `billiard_property_of_ellipse`, and multi-bounce
  trajectory invariance `billiard_trajectory_ellipse_caustic`.
- **Circle string construction**: unit circle parameterization `unitCircleParam`, tangent line
  equation `unitCircle_tangent_iff`, $x$-axis intersection `unitCircle_tangent_xAxis_iff`,
  tangent segment length `tan t`, half-string reduction, and existence and uniqueness
  `existsUnique_circle_string_angle` of the caustic detachment angle `t ∈ (0, π / 2)` for
  every string length `L > 2π`.

## Main declarations

- `Papers.arxiv_2608_07603.complexOfProd`, `Papers.arxiv_2608_07603.prodOfComplex`,
  `Papers.arxiv_2608_07603.IsOpticalReflection`,
  `Papers.arxiv_2608_07603.IsTangentLineReflection`,
  `Papers.arxiv_2608_07603.IsTangentToCurve`,
  `Papers.arxiv_2608_07603.IsBilliardCausticAt`,
  `Papers.arxiv_2608_07603.IsCausticForCurve`.
- `Papers.arxiv_2608_07603.ellipseSet`, `Papers.arxiv_2608_07603.AreConfocalEllipses`,
  `Papers.arxiv_2608_07603.ellipseNormalVec`, `Papers.arxiv_2608_07603.ellipseTangentVec`,
  `Papers.arxiv_2608_07603.IsTangentLineToEllipse`,
  `Papers.arxiv_2608_07603.isTangentLineToEllipse_iff`,
  `Papers.arxiv_2608_07603.ellipse_focal_bisector`,
  `Papers.arxiv_2608_07603.billiard_property_of_ellipse`,
  `Papers.arxiv_2608_07603.billiard_trajectory_ellipse_caustic`.
- `Papers.arxiv_2608_07603.unitCircleParam`,
  `Papers.arxiv_2608_07603.unitCircle_tangent_iff`,
  `Papers.arxiv_2608_07603.unitCircle_tangent_xAxis_iff`,
  `Papers.arxiv_2608_07603.unitCircle_tangent_segment_dist`,
  `Papers.arxiv_2608_07603.unitCircle_half_string_iff`,
  `Papers.arxiv_2608_07603.existsUnique_circle_string_angle`.

## Source correspondence

Formalizes `main.tex` (Section 1, Introduction, lines 37–112):

- Planar billiard reflection law and caustic definition (lines 37–59).
- Focal property and Theorem (The billiard property of the ellipse) (lines 45–56).
- String construction for the unit circle (lines 83–112).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07603

/-! ### Complex–product bridge, optical reflection, and caustics -/

section PlanarBridgeAndCaustics

/-- Canonical identification $\mathbb{R} \times \mathbb{R} \to \mathbb{C}$, $(x, y) \mapsto
x + i y$. -/
def complexOfProd (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

/-- Definitional formula for `complexOfProd`. -/
lemma complexOfProd_def (p : ℝ × ℝ) : complexOfProd p = ⟨p.1, p.2⟩ := rfl

/-- Real part of `complexOfProd`. -/
@[simp, grind =]
lemma complexOfProd_re (p : ℝ × ℝ) : (complexOfProd p).re = p.1 := rfl

/-- Imaginary part of `complexOfProd`. -/
@[simp, grind =]
lemma complexOfProd_im (p : ℝ × ℝ) : (complexOfProd p).im = p.2 := rfl

/-- Canonical identification $\mathbb{C} \to \mathbb{R} \times \mathbb{R}$, $z \mapsto
(\mathrm{Re}\, z, \mathrm{Im}\, z)$. -/
def prodOfComplex (z : ℂ) : ℝ × ℝ := (z.re, z.im)

/-- Definitional formula for `prodOfComplex`. -/
lemma prodOfComplex_def (z : ℂ) : prodOfComplex z = (z.re, z.im) := rfl

/-- First coordinate of `prodOfComplex`. -/
@[simp, grind =]
lemma prodOfComplex_fst (z : ℂ) : (prodOfComplex z).1 = z.re := rfl

/-- Second coordinate of `prodOfComplex`. -/
@[simp, grind =]
lemma prodOfComplex_snd (z : ℂ) : (prodOfComplex z).2 = z.im := rfl

/-- `prodOfComplex` is a left inverse to `complexOfProd`. -/
@[simp]
lemma prodOfComplex_complexOfProd (p : ℝ × ℝ) : prodOfComplex (complexOfProd p) = p := rfl

/-- `complexOfProd` is a left inverse to `prodOfComplex`. -/
@[simp]
lemma complexOfProd_prodOfComplex (z : ℂ) : complexOfProd (prodOfComplex z) = z := rfl

/-- `complexOfProd` is injective. -/
lemma complexOfProd_injective : Function.Injective complexOfProd := by
  intro u v h
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

/-- `complexOfProd` maps `0` to `0`. -/
@[simp]
lemma complexOfProd_zero : complexOfProd 0 = 0 := rfl

/-- `complexOfProd p` vanishes if and only if `p = 0`. -/
@[simp]
lemma complexOfProd_eq_zero_iff {p : ℝ × ℝ} : complexOfProd p = 0 ↔ p = 0 :=
  ⟨fun h ↦ complexOfProd_injective (h.trans complexOfProd_zero.symm),
    fun h ↦ h.symm ▸ complexOfProd_zero⟩

/-- Additivity of `complexOfProd`. -/
@[simp]
lemma complexOfProd_add (u v : ℝ × ℝ) :
    complexOfProd (u + v) = complexOfProd u + complexOfProd v := rfl

/-- Subtraction equivariance of `complexOfProd`. -/
@[simp]
lemma complexOfProd_sub (u v : ℝ × ℝ) :
    complexOfProd (u - v) = complexOfProd u - complexOfProd v := rfl

/-- Negation equivariance of `complexOfProd`. -/
@[simp]
lemma complexOfProd_neg (u : ℝ × ℝ) : complexOfProd (-u) = -complexOfProd u := rfl

/-- Real scalar equivariance of `complexOfProd`. -/
@[simp]
lemma complexOfProd_smul (c : ℝ) (u : ℝ × ℝ) :
    complexOfProd (c • u) = (c : ℂ) * complexOfProd u := by
  apply Complex.ext <;> simp

/-- `Dynamics.planarDot u v` equals the real part of $\overline{\iota(u)} \iota(v)$. -/
lemma planarDot_eq_re_conj_mul (u v : ℝ × ℝ) :
    Dynamics.planarDot u v = (starRingEnd ℂ (complexOfProd u) * complexOfProd v).re := by
  simp only [Dynamics.planarDot_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    complexOfProd_re, complexOfProd_im]
  ring

/-- `Dynamics.planarDet u v` equals the imaginary part of $\overline{\iota(u)} \iota(v)$. -/
lemma planarDet_eq_im_conj_mul (u v : ℝ × ℝ) :
    Dynamics.planarDet u v = (starRingEnd ℂ (complexOfProd u) * complexOfProd v).im := by
  simp only [Dynamics.planarDet_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    complexOfProd_re, complexOfProd_im]
  ring

/-- `Dynamics.planarNormSq u` equals `Complex.normSq (complexOfProd u)`. -/
lemma planarNormSq_eq_complex_normSq (u : ℝ × ℝ) :
    Dynamics.planarNormSq u = Complex.normSq (complexOfProd u) := by
  simp only [Dynamics.planarNormSq_apply, Complex.normSq_apply, complexOfProd_re,
    complexOfProd_im]
  ring

/-- The complex norm `‖complexOfProd u‖` equals `Dynamics.planarNorm u`. -/
lemma norm_complexOfProd (u : ℝ × ℝ) : ‖complexOfProd u‖ = Dynamics.planarNorm u := by
  rw [Complex.norm_def, ← planarNormSq_eq_complex_normSq, Dynamics.planarNorm_apply,
    Dynamics.planarNormSq_apply]

/-- For nonzero $\tau$ and $v_1$, `Dynamics.planarNormRefl τ v₁` is nonzero. -/
lemma planarNormRefl_ne_zero {τ v₁ : ℝ × ℝ} (hτ : τ ≠ 0) (hv₁ : v₁ ≠ 0) :
    Dynamics.planarNormRefl τ v₁ ≠ 0 := by
  have hnorm : Dynamics.planarNorm (Dynamics.planarNormRefl τ v₁) = Dynamics.planarNorm v₁ :=
    Dynamics.planarNorm_planarNormRefl hτ v₁
  intro hzero
  rw [hzero, Dynamics.planarNorm_zero] at hnorm
  exact hv₁ (Dynamics.planarNorm_eq_zero_iff.mp hnorm.symm)

/-- Scaling a nonzero spanning tangent vector $\tau$ by $c \ne 0$ leaves `Dynamics.planarNormRefl`
unchanged. -/
lemma planarNormRefl_smul_left {c : ℝ} (hc : c ≠ 0) (τ v : ℝ × ℝ) :
    Dynamics.planarNormRefl (c • τ) v = Dynamics.planarNormRefl τ v := by
  have hsq : Dynamics.planarNormSq (c • τ) = c ^ 2 * Dynamics.planarNormSq τ := by
    simp only [Dynamics.planarNormSq_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hrefl : Dynamics.planarReflVec (c • τ) v = c ^ 2 • Dynamics.planarReflVec τ v := by
    ext <;> simp only [Dynamics.planarReflVec_fst, Dynamics.planarReflVec_snd, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Dynamics.planarDot_apply, Dynamics.planarNormSq_apply] <;> ring
  rw [Dynamics.planarNormRefl_def, Dynamics.planarNormRefl_def, hsq, hrefl, smul_smul]
  by_cases hτ : Dynamics.planarNormSq τ = 0
  · simp only [Dynamics.planarNormSq_apply, mul_inv_rev] at hτ ⊢
    rw [hτ]
    simp
  · congr 1
    field_simp [hc, hτ]

/-- Reflection across a nonzero tangent $\tau$ preserves the dot product with $\tau$:
$\langle \sigma_\tau(v_1), \tau \rangle = \langle v_1, \tau \rangle$. -/
theorem planarDot_planarNormRefl_self {τ v₁ : ℝ × ℝ} (hτ : τ ≠ 0) :
    Dynamics.planarDot (Dynamics.planarNormRefl τ v₁) τ = Dynamics.planarDot v₁ τ := by
  have hsq : τ.1 ^ 2 + τ.2 ^ 2 ≠ 0 := by
    simpa [Dynamics.planarNormSq_apply] using Dynamics.planarNormSq_eq_zero_iff.not.mpr hτ
  simp only [Dynamics.planarDot_apply, Dynamics.planarNormRefl_fst, Dynamics.planarNormRefl_snd,
    Dynamics.planarReflVec_fst, Dynamics.planarReflVec_snd, Dynamics.planarNormSq_apply]
  field_simp [hsq]
  ring

/-- Reflection across a nonzero tangent $\tau$ reverses the signed determinant with $\tau$:
$\det_2(\sigma_\tau(v_1), \tau) = -\det_2(v_1, \tau)$. -/
theorem planarDet_planarNormRefl_self {τ v₁ : ℝ × ℝ} (hτ : τ ≠ 0) :
    Dynamics.planarDet (Dynamics.planarNormRefl τ v₁) τ = -Dynamics.planarDet v₁ τ := by
  have hsq : τ.1 ^ 2 + τ.2 ^ 2 ≠ 0 := by
    simpa [Dynamics.planarNormSq_apply] using Dynamics.planarNormSq_eq_zero_iff.not.mpr hτ
  simp only [Dynamics.planarDet_apply, Dynamics.planarNormRefl_fst, Dynamics.planarNormRefl_snd,
    Dynamics.planarReflVec_fst, Dynamics.planarReflVec_snd, Dynamics.planarNormSq_apply]
  field_simp [hsq]
  ring

/-- Optical velocity reflection law across boundary tangent $\tau \in \mathbb{R}^2$: $\tau, v_1,
v_2 \ne 0$ and the outgoing direction $v_2$ is a positive scalar multiple of
`Dynamics.planarNormRefl τ v₁`. -/
def IsOpticalReflection (τ v₁ v₂ : ℝ × ℝ) : Prop :=
  τ ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ v₂ = c • Dynamics.planarNormRefl τ v₁

/-- Definitional expansion of `IsOpticalReflection`. -/
lemma isOpticalReflection_def (τ v₁ v₂ : ℝ × ℝ) :
    IsOpticalReflection τ v₁ v₂ =
      (τ ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ v₂ = c • Dynamics.planarNormRefl τ v₁) := rfl

/-- Characterization of `IsOpticalReflection`. -/
@[simp, grind =]
lemma isOpticalReflection_iff {τ v₁ v₂ : ℝ × ℝ} :
    IsOpticalReflection τ v₁ v₂ ↔
      τ ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ v₂ = c • Dynamics.planarNormRefl τ v₁ :=
  Iff.rfl

/-- Normalized reflection `Dynamics.planarNormRefl τ v₁` satisfies `IsOpticalReflection`. -/
lemma isOpticalReflection_planarNormRefl {τ v₁ : ℝ × ℝ} (hτ : τ ≠ 0) (hv₁ : v₁ ≠ 0) :
    IsOpticalReflection τ v₁ (Dynamics.planarNormRefl τ v₁) :=
  ⟨hτ, hv₁, planarNormRefl_ne_zero hτ hv₁, 1, one_pos, (one_smul _ _).symm⟩

/-- Characterization of `IsOpticalReflection` via equality of normalized unit directions. -/
theorem isOpticalReflection_iff_unit {τ v₁ v₂ : ℝ × ℝ} :
    IsOpticalReflection τ v₁ v₂ ↔
      τ ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
        (‖complexOfProd v₂‖⁻¹ : ℝ) • v₂ =
          Dynamics.planarNormRefl τ ((‖complexOfProd v₁‖⁻¹ : ℝ) • v₁) := by
  rw [isOpticalReflection_iff]
  refine and_congr_right fun hτ ↦ and_congr_right fun hv₁ ↦ and_congr_right fun hv₂ ↦ ?_
  have hn₁ : 0 < ‖complexOfProd v₁‖ := by
    rw [norm_complexOfProd]; exact Dynamics.planarNorm_pos_of_ne_zero hv₁
  have hn₂ : 0 < ‖complexOfProd v₂‖ := by
    rw [norm_complexOfProd]; exact Dynamics.planarNorm_pos_of_ne_zero hv₂
  rw [Dynamics.planarNormRefl_smul]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hnorm : ‖complexOfProd (c • Dynamics.planarNormRefl τ v₁)‖ =
        c * ‖complexOfProd v₁‖ := by
      rw [norm_complexOfProd, Dynamics.planarNorm_smul, abs_of_pos hc,
        Dynamics.planarNorm_planarNormRefl hτ, ← norm_complexOfProd]
    rw [hnorm, smul_smul]
    congr 1
    field_simp [hc.ne', hn₁.ne']
  · intro hunit
    refine ⟨‖complexOfProd v₂‖ / ‖complexOfProd v₁‖, div_pos hn₂ hn₁, ?_⟩
    have hscaled := congrArg (fun w : ℝ × ℝ ↦ ‖complexOfProd v₂‖ • w) hunit
    rw [smul_smul, mul_inv_cancel₀ hn₂.ne', one_smul, smul_smul] at hscaled
    rw [div_eq_mul_inv]
    exact hscaled

/-- Equivalence between `IsOpticalReflection` and `Dynamics.SatisfiesExteriorBisector`. -/
theorem isOpticalReflection_iff_satisfiesExteriorBisector {τ v₁ v₂ : ℝ × ℝ} :
    IsOpticalReflection τ v₁ v₂ ↔ Dynamics.SatisfiesExteriorBisector τ v₁ v₂ := by
  rw [isOpticalReflection_iff, Dynamics.satisfiesExteriorBisector_iff_planarNormRefl]
  refine and_congr_right fun hτ ↦ and_congr_right fun hv₁ ↦ and_congr_right fun hv₂ ↦ ?_
  have hn₁ : 0 < Dynamics.planarNorm v₁ := Dynamics.planarNorm_pos_of_ne_zero hv₁
  have hn₂ : 0 < Dynamics.planarNorm v₂ := Dynamics.planarNorm_pos_of_ne_zero hv₂
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Dynamics.planarNorm_smul, abs_of_pos hc, Dynamics.planarNorm_planarNormRefl hτ,
      smul_smul, mul_comm c]
  · intro heq
    refine ⟨Dynamics.planarNorm v₂ / Dynamics.planarNorm v₁, div_pos hn₂ hn₁, ?_⟩
    have hscaled := congrArg (fun w : ℝ × ℝ ↦ (Dynamics.planarNorm v₁)⁻¹ • w) heq
    simp only [smul_smul, inv_mul_cancel₀ hn₁.ne', one_smul] at hscaled
    rw [div_eq_mul_inv, mul_comm]
    exact hscaled.symm

/-- Equal-angle law for `IsOpticalReflection`: the unit outgoing and incoming directions have
equal inner products and opposite determinants with the boundary tangent $\tau$. -/
theorem IsOpticalReflection.equal_angle {τ v₁ v₂ : ℝ × ℝ} (h : IsOpticalReflection τ v₁ v₂) :
    Dynamics.planarDot ((‖complexOfProd v₂‖⁻¹ : ℝ) • v₂) τ =
        Dynamics.planarDot ((‖complexOfProd v₁‖⁻¹ : ℝ) • v₁) τ ∧
      Dynamics.planarDet ((‖complexOfProd v₂‖⁻¹ : ℝ) • v₂) τ =
        -Dynamics.planarDet ((‖complexOfProd v₁‖⁻¹ : ℝ) • v₁) τ := by
  obtain ⟨hτ, _, _, hunit⟩ := isOpticalReflection_iff_unit.mp h
  rw [hunit]
  exact ⟨planarDot_planarNormRefl_self hτ, planarDet_planarNormRefl_self hτ⟩

/-- Unoriented tangent-line reflection law across $\tau \in \mathbb{R}^2$: $\tau, v_1, v_2 \ne 0$
and $v_2$ is a nonzero scalar multiple of `Dynamics.planarNormRefl τ v₁`. -/
def IsTangentLineReflection (τ v₁ v₂ : ℝ × ℝ) : Prop :=
  τ ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ v₂ = c • Dynamics.planarNormRefl τ v₁

/-- Definitional expansion of `IsTangentLineReflection`. -/
lemma isTangentLineReflection_def (τ v₁ v₂ : ℝ × ℝ) :
    IsTangentLineReflection τ v₁ v₂ =
      (τ ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ v₂ = c • Dynamics.planarNormRefl τ v₁) :=
  rfl

/-- Characterization of `IsTangentLineReflection`. -/
@[simp, grind =]
lemma isTangentLineReflection_iff {τ v₁ v₂ : ℝ × ℝ} :
    IsTangentLineReflection τ v₁ v₂ ↔
      τ ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ v₂ = c • Dynamics.planarNormRefl τ v₁ :=
  Iff.rfl

/-- Every optical reflection is a tangent-line reflection. -/
lemma IsOpticalReflection.isTangentLineReflection {τ v₁ v₂ : ℝ × ℝ}
    (h : IsOpticalReflection τ v₁ v₂) : IsTangentLineReflection τ v₁ v₂ := by
  rcases h with ⟨hτ, hv₁, hv₂, c, hc, rfl⟩
  exact ⟨hτ, hv₁, hv₂, c, hc.ne', rfl⟩

/-- Equivalence between `IsTangentLineReflection` and `Dynamics.SatisfiesUnorientedLineSymmetry`. -/
theorem isTangentLineReflection_iff_satisfiesUnorientedLineSymmetry {τ v₁ v₂ : ℝ × ℝ} :
    IsTangentLineReflection τ v₁ v₂ ↔ Dynamics.SatisfiesUnorientedLineSymmetry τ v₁ v₂ := by
  rw [isTangentLineReflection_iff,
    Dynamics.satisfiesUnorientedLineSymmetry_iff_exterior_or_interior,
    ← isOpticalReflection_iff_satisfiesExteriorBisector,
    Dynamics.satisfiesInteriorBisector_iff_exterior_neg_right,
    ← isOpticalReflection_iff_satisfiesExteriorBisector, isOpticalReflection_iff,
    isOpticalReflection_iff]
  constructor
  · rintro ⟨hτ, hv₁, hv₂, c, hc, rfl⟩
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · right
      refine ⟨hτ, hv₁, neg_ne_zero.mpr hv₂, -c, neg_pos.mpr hcneg, ?_⟩
      rw [neg_smul]
    · left
      exact ⟨hτ, hv₁, hv₂, c, hcpos, rfl⟩
  · rintro (⟨hτ, hv₁, hv₂, c, hc, h⟩ | ⟨hτ, hv₁, hv₂, c, hc, h⟩)
    · exact ⟨hτ, hv₁, hv₂, c, hc.ne', h⟩
    · refine ⟨hτ, hv₁, neg_ne_zero.mp hv₂, -c, neg_ne_zero.mpr hc.ne', ?_⟩
      have h' := congrArg Neg.neg h
      simpa [neg_smul] using h'

/-- A line through `P` with direction `v ≠ 0` is tangent to a smooth regular curve `γ` on
parameter set `s` when there exists `t ∈ s` where `γ` is differentiable with nonzero derivative
`deriv γ t` parallel to `v` and `γ t` lies on `P + ℝ • v`. -/
def IsTangentToCurve (γ : ℝ → ℝ × ℝ) (s : Set ℝ) (P v : ℝ × ℝ) : Prop :=
  v ≠ 0 ∧ ∃ t ∈ s, DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧
    (∃ k : ℝ, γ t = P + k • v) ∧ Dynamics.planarDet (deriv γ t) v = 0

/-- Definitional expansion of `IsTangentToCurve`. -/
lemma isTangentToCurve_def (γ : ℝ → ℝ × ℝ) (s : Set ℝ) (P v : ℝ × ℝ) :
    IsTangentToCurve γ s P v =
      (v ≠ 0 ∧ ∃ t ∈ s, DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧
        (∃ k : ℝ, γ t = P + k • v) ∧ Dynamics.planarDet (deriv γ t) v = 0) := rfl

/-- Characterization of `IsTangentToCurve`. -/
@[simp, grind =]
lemma isTangentToCurve_iff {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {P v : ℝ × ℝ} :
    IsTangentToCurve γ s P v ↔
      v ≠ 0 ∧ ∃ t ∈ s, DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧
        (∃ k : ℝ, γ t = P + k • v) ∧ Dynamics.planarDet (deriv γ t) v = 0 := Iff.rfl

/-- Scaling a tangent direction by a nonzero real preserves `IsTangentToCurve`. -/
lemma IsTangentToCurve.smul {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {P v : ℝ × ℝ}
    (h : IsTangentToCurve γ s P v) {c : ℝ} (hc : c ≠ 0) :
    IsTangentToCurve γ s P (c • v) := by
  rcases h with ⟨hv, t, ht, hdiff, hd, ⟨k, hk⟩, hdet⟩
  refine ⟨smul_ne_zero hc hv, t, ht, hdiff, hd, ⟨k / c, ?_⟩, ?_⟩
  · rw [hk, smul_smul, div_mul_cancel₀ _ hc]
  · simp only [Dynamics.planarDet_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdet ⊢
    linear_combination c * hdet

/-- Moving `P` along the line direction `v` preserves `IsTangentToCurve`. -/
lemma IsTangentToCurve.translate_along {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {P Q v : ℝ × ℝ}
    (h : IsTangentToCurve γ s P v) {t : ℝ} (hQ : Q = P + t • v) :
    IsTangentToCurve γ s Q v := by
  rcases h with ⟨hv, u, hu, hdiff, hd, ⟨k, hk⟩, hdet⟩
  refine ⟨hv, u, hu, hdiff, hd, ⟨k - t, ?_⟩, hdet⟩
  rw [hk, hQ, sub_smul]
  abel

/-- A smooth regular curve `γ` on parameter domain `s` acts as a billiard caustic at boundary
point `P` with nonzero tangent vector `τ` when optical reflection across `τ` preserves tangency to
`γ`. -/
def IsBilliardCausticAt (γ : ℝ → ℝ × ℝ) (s : Set ℝ) (P τ : ℝ × ℝ) : Prop :=
  τ ≠ 0 ∧ ∀ v₁ : ℝ × ℝ, IsTangentToCurve γ s P v₁ →
    IsTangentToCurve γ s P (Dynamics.planarNormRefl τ v₁)

/-- Definitional expansion of `IsBilliardCausticAt`. -/
lemma isBilliardCausticAt_def (γ : ℝ → ℝ × ℝ) (s : Set ℝ) (P τ : ℝ × ℝ) :
    IsBilliardCausticAt γ s P τ =
      (τ ≠ 0 ∧ ∀ v₁ : ℝ × ℝ, IsTangentToCurve γ s P v₁ →
        IsTangentToCurve γ s P (Dynamics.planarNormRefl τ v₁)) := rfl

/-- Characterization of `IsBilliardCausticAt`. -/
@[simp, grind =]
lemma isBilliardCausticAt_iff {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {P τ : ℝ × ℝ} :
    IsBilliardCausticAt γ s P τ ↔
      τ ≠ 0 ∧ ∀ v₁ : ℝ × ℝ, IsTangentToCurve γ s P v₁ →
        IsTangentToCurve γ s P (Dynamics.planarNormRefl τ v₁) := Iff.rfl

/-- Under `IsBilliardCausticAt`, any tangent-line (hence optical) reflection preserves tangency to
the caustic curve `γ`. -/
lemma IsBilliardCausticAt.preserve_tangentLineReflection {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    {P τ v₁ v₂ : ℝ × ℝ} (hcaus : IsBilliardCausticAt γ s P τ) (hv₁ : IsTangentToCurve γ s P v₁)
    (hrefl : IsTangentLineReflection τ v₁ v₂) :
    IsTangentToCurve γ s P v₂ := by
  rcases hrefl with ⟨_, _, _, c, hc, rfl⟩
  exact (hcaus.2 v₁ hv₁).smul hc

/-- A smooth regular curve `γ` on `sγ` is a caustic for a billiard table boundary `Γ` on `sΓ`
when every regular boundary point `Γ u` (`u ∈ sΓ`) satisfies `IsBilliardCausticAt γ sγ (Γ u)
(deriv Γ u)`. -/
def IsCausticForCurve (Γ γ : ℝ → ℝ × ℝ) (sΓ sγ : Set ℝ) : Prop :=
  ∀ u ∈ sΓ, DifferentiableAt ℝ Γ u → deriv Γ u ≠ 0 → IsBilliardCausticAt γ sγ (Γ u) (deriv Γ u)

/-- Definitional expansion of `IsCausticForCurve`. -/
lemma isCausticForCurve_def (Γ γ : ℝ → ℝ × ℝ) (sΓ sγ : Set ℝ) :
    IsCausticForCurve Γ γ sΓ sγ =
      (∀ u ∈ sΓ, DifferentiableAt ℝ Γ u → deriv Γ u ≠ 0 →
        IsBilliardCausticAt γ sγ (Γ u) (deriv Γ u)) := rfl

/-- Characterization of `IsCausticForCurve`. -/
@[simp, grind =]
lemma isCausticForCurve_iff {Γ γ : ℝ → ℝ × ℝ} {sΓ sγ : Set ℝ} :
    IsCausticForCurve Γ γ sΓ sγ ↔
      ∀ u ∈ sΓ, DifferentiableAt ℝ Γ u → deriv Γ u ≠ 0 →
        IsBilliardCausticAt γ sγ (Γ u) (deriv Γ u) := Iff.rfl

/-- Multi-bounce caustic invariance: if `γ` is a caustic for `Γ` and a billiard trajectory with
collision parameters `u : ℕ → ℝ` and velocities `v : ℕ → ℝ × ℝ` touches `γ` initially, then every
subsequent segment remains tangent to `γ`. -/
theorem IsCausticForCurve.trajectory_tangent {Γ γ : ℝ → ℝ × ℝ} {sΓ sγ : Set ℝ}
    (hcaus : IsCausticForCurve Γ γ sΓ sγ) (u : ℕ → ℝ) (v : ℕ → ℝ × ℝ)
    (hu : ∀ n, u n ∈ sΓ ∧ DifferentiableAt ℝ Γ (u n) ∧ deriv Γ (u n) ≠ 0)
    (hseg : ∀ n, ∃ s : ℝ, Γ (u (n + 1)) = Γ (u n) + s • v n)
    (hrefl : ∀ n, IsOpticalReflection (deriv Γ (u (n + 1))) (v n) (v (n + 1)))
    (h0 : IsTangentToCurve γ sγ (Γ (u 0)) (v 0)) :
    ∀ n, IsTangentToCurve γ sγ (Γ (u n)) (v n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
    rcases hseg k with ⟨s, hs⟩
    rcases hu (k + 1) with ⟨hu_mem, hu_diff, hu_ne⟩
    exact (hcaus (u (k + 1)) hu_mem hu_diff hu_ne).preserve_tangentLineReflection
      (ih.translate_along hs) (hrefl k).isTangentLineReflection

/-- Non-vacuity and non-tautology mirror witnesses for `IsOpticalReflection` and
`IsTangentLineReflection`. -/
lemma opticalReflection_horizontalMirror_witness :
    IsOpticalReflection (1, 0) (1, -1) (1, 1) ∧
      IsTangentLineReflection (1, 0) (1, -1) (-1, -1) ∧
      ¬ IsOpticalReflection (1, 0) (1, -1) (-1, -1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isOpticalReflection_iff_satisfiesExteriorBisector]
    exact Dynamics.satisfiesExteriorBisector_horizontalMirror
  · rw [isTangentLineReflection_iff_satisfiesUnorientedLineSymmetry]
    exact Dynamics.satisfiesUnorientedLineSymmetry_horizontalMirror_neg
  · rw [isOpticalReflection_iff_satisfiesExteriorBisector]
    exact Dynamics.not_satisfiesExteriorBisector_horizontalMirror_neg

end PlanarBridgeAndCaustics

/-! ### The billiard property of the ellipse -/

section EllipseBilliard

/-- Standard axis-aligned ellipse locus $\{(x, y) \in \mathbb{R}^2 : x^2 / a^2 + y^2 / b^2 = 1\}$
with semiaxes $a, b$. -/
def ellipseSet (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 = 1}

/-- Membership characterization for `ellipseSet`. -/
@[simp, grind =]
lemma mem_ellipseSet_iff {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ ellipseSet a b ↔ p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 = 1 := Iff.rfl

/-- Two ellipses with semiaxes $(a_1, b_1)$ and $(a_2, b_2)$ are confocal when $0 < b_i \le a_i$
and they share the same focal parameter $a_1^2 - b_1^2 = a_2^2 - b_2^2$. -/
def AreConfocalEllipses (a₁ b₁ a₂ b₂ : ℝ) : Prop :=
  0 < b₁ ∧ b₁ ≤ a₁ ∧ 0 < b₂ ∧ b₂ ≤ a₂ ∧ a₁ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - b₂ ^ 2

/-- Definitional expansion of `AreConfocalEllipses`. -/
lemma areConfocalEllipses_def (a₁ b₁ a₂ b₂ : ℝ) :
    AreConfocalEllipses a₁ b₁ a₂ b₂ =
      (0 < b₁ ∧ b₁ ≤ a₁ ∧ 0 < b₂ ∧ b₂ ≤ a₂ ∧ a₁ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - b₂ ^ 2) := rfl

/-- Characterization of `AreConfocalEllipses`. -/
@[simp, grind =]
lemma areConfocalEllipses_iff {a₁ b₁ a₂ b₂ : ℝ} :
    AreConfocalEllipses a₁ b₁ a₂ b₂ ↔
      0 < b₁ ∧ b₁ ≤ a₁ ∧ 0 < b₂ ∧ b₂ ≤ a₂ ∧ a₁ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - b₂ ^ 2 := Iff.rfl

/-- Outward normal vector $(x / a^2, y / b^2)$ to the ellipse $x^2 / a^2 + y^2 / b^2 = 1$ at
$P = (x, y)$. -/
noncomputable def ellipseNormalVec (a b : ℝ) (P : ℝ × ℝ) : ℝ × ℝ :=
  (P.1 / a ^ 2, P.2 / b ^ 2)

/-- Definitional formula for `ellipseNormalVec`. -/
lemma ellipseNormalVec_def (a b : ℝ) (P : ℝ × ℝ) :
    ellipseNormalVec a b P = (P.1 / a ^ 2, P.2 / b ^ 2) := rfl

/-- First coordinate of `ellipseNormalVec`. -/
@[simp, grind =]
lemma ellipseNormalVec_fst (a b : ℝ) (P : ℝ × ℝ) :
    (ellipseNormalVec a b P).1 = P.1 / a ^ 2 := rfl

/-- Second coordinate of `ellipseNormalVec`. -/
@[simp, grind =]
lemma ellipseNormalVec_snd (a b : ℝ) (P : ℝ × ℝ) :
    (ellipseNormalVec a b P).2 = P.2 / b ^ 2 := rfl

/-- Tangent vector $(-y / b^2, x / a^2)$ to the ellipse $x^2 / a^2 + y^2 / b^2 = 1$ at
$P = (x, y)$. -/
noncomputable def ellipseTangentVec (a b : ℝ) (P : ℝ × ℝ) : ℝ × ℝ :=
  (-P.2 / b ^ 2, P.1 / a ^ 2)

/-- Definitional formula for `ellipseTangentVec`. -/
lemma ellipseTangentVec_def (a b : ℝ) (P : ℝ × ℝ) :
    ellipseTangentVec a b P = (-P.2 / b ^ 2, P.1 / a ^ 2) := rfl

/-- First coordinate of `ellipseTangentVec`. -/
@[simp, grind =]
lemma ellipseTangentVec_fst (a b : ℝ) (P : ℝ × ℝ) :
    (ellipseTangentVec a b P).1 = -P.2 / b ^ 2 := rfl

/-- Second coordinate of `ellipseTangentVec`. -/
@[simp, grind =]
lemma ellipseTangentVec_snd (a b : ℝ) (P : ℝ × ℝ) :
    (ellipseTangentVec a b P).2 = P.1 / a ^ 2 := rfl

/-- Orthogonality of `ellipseNormalVec` and `ellipseTangentVec`. -/
lemma planarDot_ellipseNormalVec_ellipseTangentVec (a b : ℝ) (P : ℝ × ℝ) :
    Dynamics.planarDot (ellipseNormalVec a b P) (ellipseTangentVec a b P) = 0 := by
  simp only [Dynamics.planarDot_apply, ellipseNormalVec_fst, ellipseNormalVec_snd,
    ellipseTangentVec_fst, ellipseTangentVec_snd]
  ring

/-- `ellipseNormalVec` is nonzero at every point of `ellipseSet a b` for `0 < a, 0 < b`. -/
lemma ellipseNormalVec_ne_zero {a b : ℝ} {P : ℝ × ℝ} (ha : 0 < a) (hb : 0 < b)
    (hP : P ∈ ellipseSet a b) : ellipseNormalVec a b P ≠ 0 := by
  intro hzero
  have h1 : P.1 / a ^ 2 = 0 := congrArg Prod.fst hzero
  have h2 : P.2 / b ^ 2 = 0 := congrArg Prod.snd hzero
  have hP1 : P.1 = 0 := (div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero 2 ha.ne')
  have hP2 : P.2 = 0 := (div_eq_zero_iff.mp h2).resolve_right (pow_ne_zero 2 hb.ne')
  rw [mem_ellipseSet_iff, hP1, hP2] at hP
  norm_num at hP

/-- `ellipseTangentVec` is nonzero at every point of `ellipseSet a b` for `0 < a, 0 < b`. -/
lemma ellipseTangentVec_ne_zero {a b : ℝ} {P : ℝ × ℝ} (ha : 0 < a) (hb : 0 < b)
    (hP : P ∈ ellipseSet a b) : ellipseTangentVec a b P ≠ 0 := by
  intro hzero
  have h1 : -P.2 / b ^ 2 = 0 := congrArg Prod.fst hzero
  have h2 : P.1 / a ^ 2 = 0 := congrArg Prod.snd hzero
  have hP1 : P.1 = 0 := (div_eq_zero_iff.mp h2).resolve_right (pow_ne_zero 2 ha.ne')
  have hP2 : P.2 = 0 :=
    neg_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero 2 hb.ne'))
  rw [mem_ellipseSet_iff, hP1, hP2] at hP
  norm_num at hP

/-- Reflection across `ellipseTangentVec a b P` reverses the inner product with
`ellipseNormalVec a b P`. -/
lemma planarDot_ellipseNormalVec_planarNormRefl {a b : ℝ} {P v : ℝ × ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP : P ∈ ellipseSet a b) :
    Dynamics.planarDot (ellipseNormalVec a b P)
        (Dynamics.planarNormRefl (ellipseTangentVec a b P) v) =
      -Dynamics.planarDot (ellipseNormalVec a b P) v := by
  have hdot_nt : Dynamics.planarDot (ellipseNormalVec a b P) (ellipseTangentVec a b P) = 0 :=
    planarDot_ellipseNormalVec_ellipseTangentVec a b P
  have hsq : Dynamics.planarNormSq (ellipseTangentVec a b P) ≠ 0 :=
    Dynamics.planarNormSq_eq_zero_iff.not.mpr (ellipseTangentVec_ne_zero ha hb hP)
  have hexp : Dynamics.planarDot (ellipseNormalVec a b P)
        (Dynamics.planarNormRefl (ellipseTangentVec a b P) v) =
      (Dynamics.planarNormSq (ellipseTangentVec a b P))⁻¹ *
        (2 * Dynamics.planarDot v (ellipseTangentVec a b P) *
          Dynamics.planarDot (ellipseNormalVec a b P) (ellipseTangentVec a b P) -
          Dynamics.planarNormSq (ellipseTangentVec a b P) *
          Dynamics.planarDot (ellipseNormalVec a b P) v) := by
    simp only [Dynamics.planarDot_apply, Dynamics.planarNormRefl_fst, Dynamics.planarNormRefl_snd,
      Dynamics.planarReflVec_fst, Dynamics.planarReflVec_snd]
    ring
  rw [hexp, hdot_nt, mul_zero, zero_sub, mul_neg, inv_mul_cancel_left₀ hsq]

/-- A line through `P` with nonzero direction `v` is tangent to the ellipse `ellipseSet a b`
when it intersects `ellipseSet a b` at a point `Q = P + t • v` where `v` is orthogonal to
`ellipseNormalVec a b Q`. -/
def IsTangentLineToEllipse (a b : ℝ) (P v : ℝ × ℝ) : Prop :=
  v ≠ 0 ∧ ∃ Q ∈ ellipseSet a b, ∃ t : ℝ, Q = P + t • v ∧
    Dynamics.planarDot (ellipseNormalVec a b Q) v = 0

/-- Definitional expansion of `IsTangentLineToEllipse`. -/
lemma isTangentLineToEllipse_def (a b : ℝ) (P v : ℝ × ℝ) :
    IsTangentLineToEllipse a b P v =
      (v ≠ 0 ∧ ∃ Q ∈ ellipseSet a b, ∃ t : ℝ, Q = P + t • v ∧
        Dynamics.planarDot (ellipseNormalVec a b Q) v = 0) := rfl

/-- Exact algebraic characterization of tangency to an axis-aligned ellipse: for `0 < a`, `0 < b`,
and `v ≠ 0`, the line `P + ℝ • v` is tangent to `ellipseSet a b` if and only if
`(P.1 * v.2 - P.2 * v.1)^2 = a^2 * v.2^2 + b^2 * v.1^2`. -/
theorem isTangentLineToEllipse_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P v : ℝ × ℝ}
    (hv : v ≠ 0) :
    IsTangentLineToEllipse a b P v ↔
      (P.1 * v.2 - P.2 * v.1) ^ 2 = a ^ 2 * v.2 ^ 2 + b ^ 2 * v.1 ^ 2 := by
  have hDpos : 0 < a ^ 2 * v.2 ^ 2 + b ^ 2 * v.1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : a ^ 2 * v.2 ^ 2 = 0 := by
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg v.2),
        mul_nonneg (sq_nonneg b) (sq_nonneg v.1)]
    have h2 : b ^ 2 * v.1 ^ 2 = 0 := by
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg v.2),
        mul_nonneg (sq_nonneg b) (sq_nonneg v.1)]
    have hv2 : v.2 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha.ne'))
    have hv1 : v.1 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hb.ne'))
    exact hv (Prod.ext hv1 hv2)
  have hdisc : ∀ t : ℝ,
      Dynamics.planarDot (ellipseNormalVec a b (P + t • v)) v = 0 →
      (P.1 + t * v.1) ^ 2 / a ^ 2 + (P.2 + t * v.2) ^ 2 / b ^ 2 - 1 =
        ((P.1 * v.2 - P.2 * v.1) ^ 2 - (a ^ 2 * v.2 ^ 2 + b ^ 2 * v.1 ^ 2)) /
          (a ^ 2 * v.2 ^ 2 + b ^ 2 * v.1 ^ 2) := by
    intro t hdot
    simp only [Dynamics.planarDot_apply, ellipseNormalVec_fst, ellipseNormalVec_snd, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdot
    have ht : t * (a ^ 2 * v.2 ^ 2 + b ^ 2 * v.1 ^ 2) =
        -(b ^ 2 * P.1 * v.1 + a ^ 2 * P.2 * v.2) := by
      field_simp [ha.ne', hb.ne'] at hdot
      linarith
    have ht_div : t = -(b ^ 2 * P.1 * v.1 + a ^ 2 * P.2 * v.2) /
        (a ^ 2 * v.2 ^ 2 + b ^ 2 * v.1 ^ 2) :=
      eq_div_of_mul_eq hDpos.ne' ht
    rw [ht_div]
    field_simp [ha.ne', hb.ne', hDpos.ne']
    ring
  constructor
  · rintro ⟨_, Q, hQ, t, rfl, hdot⟩
    have hzero : (P.1 + t * v.1) ^ 2 / a ^ 2 + (P.2 + t * v.2) ^ 2 / b ^ 2 - 1 = 0 := by
      rw [mem_ellipseSet_iff] at hQ
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hQ
      linarith
    have hq := hdisc t hdot
    rw [hzero] at hq
    rcases div_eq_zero_iff.mp hq.symm with hnum | hden
    · exact sub_eq_zero.mp hnum
    · exact absurd hden hDpos.ne'
  · intro heq
    let t := -(b ^ 2 * P.1 * v.1 + a ^ 2 * P.2 * v.2) / (a ^ 2 * v.2 ^ 2 + b ^ 2 * v.1 ^ 2)
    have hdot : Dynamics.planarDot (ellipseNormalVec a b (P + t • v)) v = 0 := by
      simp only [t, Dynamics.planarDot_apply, ellipseNormalVec_fst, ellipseNormalVec_snd,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [ha.ne', hb.ne', hDpos.ne']
      ring
    refine ⟨hv, P + t • v, ?_, t, rfl, hdot⟩
    have hq := hdisc t hdot
    rw [heq, sub_self, zero_div, sub_eq_zero] at hq
    simpa [mem_ellipseSet_iff] using hq

/-- Scaling `v` by a nonzero real preserves `IsTangentLineToEllipse`. -/
lemma IsTangentLineToEllipse.smul {a b : ℝ} {P v : ℝ × ℝ} (h : IsTangentLineToEllipse a b P v)
    {c : ℝ} (hc : c ≠ 0) : IsTangentLineToEllipse a b P (c • v) := by
  rcases h with ⟨hv, Q, hQ, t, hPQ, hdot⟩
  refine ⟨smul_ne_zero hc hv, Q, hQ, t / c, ?_, ?_⟩
  · rw [hPQ, smul_smul, div_mul_cancel₀ _ hc]
  · simp only [Dynamics.planarDot_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdot ⊢
    linear_combination c * hdot

/-- Translating `P` along `v` preserves `IsTangentLineToEllipse`. -/
lemma IsTangentLineToEllipse.translate_along {a b : ℝ} {P Q v : ℝ × ℝ}
    (h : IsTangentLineToEllipse a b P v) {s : ℝ} (hQ : Q = P + s • v) :
    IsTangentLineToEllipse a b Q v := by
  rcases h with ⟨hv, R, hR, t, hPR, hdot⟩
  refine ⟨hv, R, hR, t - s, ?_, hdot⟩
  rw [hPR, hQ, sub_smul]
  abel

/-- Standard trigonometric parameterization $t \mapsto (a \cos t, b \sin t)$ of the ellipse. -/
noncomputable def ellipseParam (a b t : ℝ) : ℝ × ℝ :=
  (a * Real.cos t, b * Real.sin t)

/-- Definitional formula for `ellipseParam`. -/
lemma ellipseParam_def (a b t : ℝ) :
    ellipseParam a b t = (a * Real.cos t, b * Real.sin t) := rfl

/-- Derivative of `ellipseParam a b` at `t`. -/
lemma hasDerivAt_ellipseParam (a b t : ℝ) :
    HasDerivAt (ellipseParam a b) (-a * Real.sin t, b * Real.cos t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * Real.cos s) (-a * Real.sin t) t := by
    convert (Real.hasDerivAt_cos t).const_mul a using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ b * Real.sin s) (b * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul b
  exact h1.prodMk h2

/-- Range of `ellipseParam a b` equals `ellipseSet a b` for `a ≠ 0` and `b ≠ 0`. -/
theorem range_ellipseParam {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Set.range (ellipseParam a b) = ellipseSet a b := by
  ext ⟨x, y⟩
  simp only [Set.mem_range, mem_ellipseSet_iff, ellipseParam_def, Prod.ext_iff]
  constructor
  · rintro ⟨t, rfl, rfl⟩
    rw [mul_pow, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha),
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hb), Real.cos_sq_add_sin_sq]
  · intro hxy
    have hsum : (x / a) ^ 2 + (y / b) ^ 2 = 1 := by
      have hmul : (x / a) ^ 2 + (y / b) ^ 2 = x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 := by ring
      rw [hmul, hxy]
    have hxle : x / a ≤ 1 := by nlinarith [sq_nonneg (y / b), sq_nonneg (x / a)]
    have hxge : -1 ≤ x / a := by nlinarith [sq_nonneg (y / b), sq_nonneg (x / a)]
    let t := if 0 ≤ y / b then Real.arccos (x / a) else -Real.arccos (x / a)
    have hcos : Real.cos t = x / a := by
      dsimp only [t]
      split_ifs <;> simp [Real.cos_arccos hxge hxle]
    have hsin_abs : Real.sin (Real.arccos (x / a)) = |y / b| := by
      rw [Real.sin_arccos]
      have h1 : 1 - (x / a) ^ 2 = (y / b) ^ 2 := by linarith
      rw [h1, Real.sqrt_sq_eq_abs]
    have hsin : Real.sin t = y / b := by
      dsimp only [t]
      split_ifs with hy
      · rw [hsin_abs, abs_of_nonneg hy]
      · rw [Real.sin_neg, hsin_abs, abs_of_neg (not_le.mp hy), neg_neg]
    refine ⟨t, ?_, ?_⟩
    · rw [hcos, mul_div_cancel₀ _ ha]
    · rw [hsin, mul_div_cancel₀ _ hb]

/-- Bridge equating `IsTangentLineToEllipse` with `IsTangentToCurve` along `ellipseParam`. -/
theorem isTangentLineToEllipse_iff_isTangentToCurve {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P v : ℝ × ℝ} :
    IsTangentLineToEllipse a b P v ↔ IsTangentToCurve (ellipseParam a b) Set.univ P v := by
  rw [isTangentLineToEllipse_def, isTangentToCurve_iff]
  refine and_congr_right fun _ ↦ ?_
  have hrng := range_ellipseParam ha.ne' hb.ne'
  have hrel : ∀ t : ℝ,
      a * Real.cos t / a ^ 2 * v.1 + b * Real.sin t / b ^ 2 * v.2 =
        -(((-a * Real.sin t * v.2 - b * Real.cos t * v.1)) / (a * b)) := by
    intro t
    field_simp [ha.ne', hb.ne']
    ring
  constructor
  · rintro ⟨Q, hQ, k, hPQ, hdot⟩
    have hQ' : Q ∈ Set.range (ellipseParam a b) := hrng.symm ▸ hQ
    rcases hQ' with ⟨t, rfl⟩
    have hderiv := hasDerivAt_ellipseParam a b t
    refine ⟨t, Set.mem_univ t, hderiv.differentiableAt, ?_, ⟨k, hPQ⟩, ?_⟩
    · rw [hderiv.deriv]
      intro hzero
      have h1 : -a * Real.sin t = 0 := congrArg Prod.fst hzero
      have h2 : b * Real.cos t = 0 := congrArg Prod.snd hzero
      have hs : Real.sin t = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd (neg_eq_zero.mp h) ha.ne'
        · exact h
      have hc : Real.cos t = 0 := (mul_eq_zero.mp h2).resolve_left hb.ne'
      have hsq := Real.cos_sq_add_sin_sq t
      rw [hs, hc] at hsq
      norm_num at hsq
    · rw [hderiv.deriv]
      simp only [Dynamics.planarDet_apply, Dynamics.planarDot_apply, ellipseNormalVec_fst,
        ellipseNormalVec_snd, ellipseParam_def] at hdot ⊢
      rw [hrel t, neg_eq_zero, div_eq_zero_iff] at hdot
      exact hdot.resolve_right (mul_pos ha hb).ne'
  · rintro ⟨t, _, _, _, ⟨k, hk⟩, hdet⟩
    rw [(hasDerivAt_ellipseParam a b t).deriv] at hdet
    refine ⟨ellipseParam a b t, hrng ▸ Set.mem_range_self t, k, hk, ?_⟩
    simp only [Dynamics.planarDet_apply, Dynamics.planarDot_apply, ellipseNormalVec_fst,
      ellipseNormalVec_snd, ellipseParam_def] at hdet ⊢
    rw [hrel t, hdet, zero_div, neg_zero]

/-- Positivity of the focal linear factors $a_1 \pm (c / a_1) P_1$ and $a_1^2 \pm c P_1$ for
$P \in \mathrm{ellipseSet}\,a_1\,b_1$ with $0 < b_1 \le a_1$ and $c = \sqrt{a_1^2 - b_1^2}$. -/
private lemma ellipse_focal_radii_pos {a₁ b₁ : ℝ} (hb : 0 < b₁) (hba : b₁ ≤ a₁)
    {P : ℝ × ℝ} (hP : P ∈ ellipseSet a₁ b₁) :
    let c := Real.sqrt (a₁ ^ 2 - b₁ ^ 2)
    0 < a₁ + (c / a₁) * P.1 ∧ 0 < a₁ - (c / a₁) * P.1 ∧
      0 < a₁ ^ 2 + c * P.1 ∧ 0 < a₁ ^ 2 - c * P.1 := by
  intro c
  have ha : 0 < a₁ := lt_of_lt_of_le hb hba
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = a₁ ^ 2 - b₁ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' (by linarith) hba))
  have hc_lt_a : c < a₁ := by nlinarith [sq_nonneg c, mul_pos hb hb, ha]
  have hP1_sq : P.1 ^ 2 ≤ a₁ ^ 2 := by
    have h1 : P.1 ^ 2 / a₁ ^ 2 ≤ 1 := by
      linarith [mem_ellipseSet_iff.mp hP, div_nonneg (sq_nonneg P.2) (sq_nonneg b₁)]
    exact (div_le_one (sq_pos_of_pos ha)).mp h1
  have hP1_abs : |P.1| ≤ a₁ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq ha.le]
    exact Real.sqrt_le_sqrt hP1_sq
  have hcp_bound : |(c / a₁) * P.1| < a₁ := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hc_nonneg ha.le)]
    calc (c / a₁) * |P.1| ≤ (c / a₁) * a₁ :=
          mul_le_mul_of_nonneg_left hP1_abs (div_nonneg hc_nonneg ha.le)
      _ = c := div_mul_cancel₀ c ha.ne'
      _ < a₁ := hc_lt_a
  have h1 : 0 < a₁ + (c / a₁) * P.1 := by linarith [(abs_lt.mp hcp_bound).1]
  have h2 : 0 < a₁ - (c / a₁) * P.1 := by linarith [(abs_lt.mp hcp_bound).2]
  have h3 : 0 < a₁ ^ 2 + c * P.1 := by
    have heq : a₁ ^ 2 + c * P.1 = a₁ * (a₁ + (c / a₁) * P.1) := by
      field_simp [ha.ne']
    rw [heq]
    exact mul_pos ha h1
  have h4 : 0 < a₁ ^ 2 - c * P.1 := by
    have heq : a₁ ^ 2 - c * P.1 = a₁ * (a₁ - (c / a₁) * P.1) := by
      field_simp [ha.ne']
    rw [heq]
    exact mul_pos ha h2
  exact ⟨h1, h2, h3, h4⟩

/-- Focal distances and normal-bisector identity for the ellipse: for $0 < b_1 \le a_1$,
$c = \sqrt{a_1^2 - b_1^2}$, foci $F_1 = (-c, 0)$ and $F_2 = (c, 0)$, and
$P \in \mathrm{ellipseSet}\,a_1\,b_1$, the focal radii equal $a_1 \pm \frac{c}{a_1} P_1$, and
the sum of the unit focal vectors is orthogonal to `ellipseTangentVec a₁ b₁ P` and explicitly
proportional to `ellipseNormalVec a₁ b₁ P`. -/
theorem ellipse_focal_bisector {a₁ b₁ : ℝ} (hb : 0 < b₁) (hba : b₁ ≤ a₁) {P : ℝ × ℝ}
    (hP : P ∈ ellipseSet a₁ b₁) :
    let c := Real.sqrt (a₁ ^ 2 - b₁ ^ 2)
    let F₁ : ℝ × ℝ := (-c, 0)
    let F₂ : ℝ × ℝ := (c, 0)
    Dynamics.planarNorm (P - F₁) = a₁ + (c / a₁) * P.1 ∧
    Dynamics.planarNorm (P - F₂) = a₁ - (c / a₁) * P.1 ∧
    Dynamics.planarDot
      ((1 / Dynamics.planarNorm (P - F₁)) • (P - F₁) +
        (1 / Dynamics.planarNorm (P - F₂)) • (P - F₂))
      (ellipseTangentVec a₁ b₁ P) = 0 ∧
    (1 / Dynamics.planarNorm (P - F₁)) • (P - F₁) +
        (1 / Dynamics.planarNorm (P - F₂)) • (P - F₂) =
      ((2 * a₁ * b₁ ^ 2) /
        (Dynamics.planarNorm (P - F₁) * Dynamics.planarNorm (P - F₂))) •
        ellipseNormalVec a₁ b₁ P := by
  intro c F₁ F₂
  have ha : 0 < a₁ := lt_of_lt_of_le hb hba
  have hc_sq : c ^ 2 = a₁ ^ 2 - b₁ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' (by linarith) hba))
  obtain ⟨hpos1, hpos2, hpos1', hpos2'⟩ := ellipse_focal_radii_pos hb hba hP
  have hP_eq : P.1 ^ 2 / a₁ ^ 2 + P.2 ^ 2 / b₁ ^ 2 = 1 := hP
  have hP2_sq : P.2 ^ 2 = b₁ ^ 2 * (1 - P.1 ^ 2 / a₁ ^ 2) := by
    field_simp [ha.ne', hb.ne'] at hP_eq ⊢
    linarith
  have hd1 : Dynamics.planarNorm (P - F₁) = a₁ + (c / a₁) * P.1 := by
    rw [Dynamics.planarNorm_apply]
    have heq : (P - F₁).1 ^ 2 + (P - F₁).2 ^ 2 = (a₁ + (c / a₁) * P.1) ^ 2 := by
      simp only [F₁, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add]
      rw [hP2_sq]
      have hreplace : b₁ ^ 2 = a₁ ^ 2 - c ^ 2 := by linarith
      rw [hreplace]
      field_simp [ha.ne']
      ring
    rw [heq, Real.sqrt_sq hpos1.le]
  have hd2 : Dynamics.planarNorm (P - F₂) = a₁ - (c / a₁) * P.1 := by
    rw [Dynamics.planarNorm_apply]
    have heq : (P - F₂).1 ^ 2 + (P - F₂).2 ^ 2 = (a₁ - (c / a₁) * P.1) ^ 2 := by
      simp only [F₂, Prod.fst_sub, Prod.snd_sub, sub_zero]
      rw [hP2_sq]
      have hreplace : b₁ ^ 2 = a₁ ^ 2 - c ^ 2 := by linarith
      rw [hreplace]
      field_simp [ha.ne']
      ring
    rw [heq, Real.sqrt_sq hpos2.le]
  have hr1 : a₁ + (c / a₁) * P.1 = (a₁ ^ 2 + c * P.1) / a₁ := by field_simp [ha.ne']
  have hr2 : a₁ - (c / a₁) * P.1 = (a₁ ^ 2 - c * P.1) / a₁ := by field_simp [ha.ne']
  have hvec : (1 / Dynamics.planarNorm (P - F₁)) • (P - F₁) +
        (1 / Dynamics.planarNorm (P - F₂)) • (P - F₂) =
      ((2 * a₁ * b₁ ^ 2) /
        (Dynamics.planarNorm (P - F₁) * Dynamics.planarNorm (P - F₂))) •
        ellipseNormalVec a₁ b₁ P := by
    rw [hd1, hd2, hr1, hr2]
    ext <;> simp only [F₁, F₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add, smul_eq_mul, ellipseNormalVec_fst,
      ellipseNormalVec_snd]
    · rw [one_div, one_div, inv_div, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_add_div _ _ hpos1'.ne' hpos2'.ne',
        div_mul_div_comm (a₁ ^ 2 + c * P.1) a₁ (a₁ ^ 2 - c * P.1) a₁,
        div_div_eq_mul_div, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hpos1'.ne' hpos2'.ne')
          (mul_ne_zero (mul_ne_zero hpos1'.ne' hpos2'.ne') (pow_ne_zero 2 ha.ne'))]
      linear_combination -(2 * a₁ ^ 3 * P.1 * (a₁ ^ 2 + c * P.1) * (a₁ ^ 2 - c * P.1)) * hc_sq
    · rw [one_div, one_div, inv_div, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_add_div _ _ hpos1'.ne' hpos2'.ne',
        div_mul_div_comm (a₁ ^ 2 + c * P.1) a₁ (a₁ ^ 2 - c * P.1) a₁,
        div_div_eq_mul_div, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hpos1'.ne' hpos2'.ne')
          (mul_ne_zero (mul_ne_zero hpos1'.ne' hpos2'.ne') (pow_ne_zero 2 hb.ne'))]
      ring
  refine ⟨hd1, hd2, ?_, hvec⟩
  rw [hvec]
  simp only [Dynamics.planarDot_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have horth := planarDot_ellipseNormalVec_ellipseTangentVec a₁ b₁ P
  simp only [Dynamics.planarDot_apply] at horth
  linear_combination
    ((2 * a₁ * b₁ ^ 2) / (Dynamics.planarNorm (P - F₁) * Dynamics.planarNorm (P - F₂))) * horth

/-- Focal-sum characterization of the ellipse: for $0 < b_1 \le a_1$ and
$c = \sqrt{a_1^2 - b_1^2}$, $P \in \mathrm{ellipseSet}\,a_1\,b_1$ if and only if
$\|P - (-c, 0)\|_2 + \|P - (c, 0)\|_2 = 2 a_1$. -/
theorem mem_ellipseSet_iff_focal_sum {a₁ b₁ : ℝ} (hb : 0 < b₁) (hba : b₁ ≤ a₁) (P : ℝ × ℝ) :
    P ∈ ellipseSet a₁ b₁ ↔
      Dynamics.planarNorm (P - (-Real.sqrt (a₁ ^ 2 - b₁ ^ 2), 0)) +
        Dynamics.planarNorm (P - (Real.sqrt (a₁ ^ 2 - b₁ ^ 2), 0)) = 2 * a₁ := by
  have ha : 0 < a₁ := lt_of_lt_of_le hb hba
  constructor
  · intro hP
    obtain ⟨hd1, hd2, _⟩ := ellipse_focal_bisector hb hba hP
    rw [hd1, hd2]
    ring
  · intro hsum
    let c := Real.sqrt (a₁ ^ 2 - b₁ ^ 2)
    let d₁ := Dynamics.planarNorm (P - (-c, 0))
    let d₂ := Dynamics.planarNorm (P - (c, 0))
    have hc_sq : c ^ 2 = a₁ ^ 2 - b₁ ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' (by linarith) hba))
    have hd1_sq : d₁ ^ 2 = (P.1 + c) ^ 2 + P.2 ^ 2 := by
      dsimp only [d₁]
      rw [Dynamics.planarNorm_apply, Real.sq_sqrt (by positivity)]
      simp [sub_neg_eq_add]
    have hd2_sq : d₂ ^ 2 = (P.1 - c) ^ 2 + P.2 ^ 2 := by
      dsimp only [d₂]
      rw [Dynamics.planarNorm_apply, Real.sq_sqrt (by positivity)]
      simp
    have hdiff : d₁ ^ 2 - d₂ ^ 2 = 4 * c * P.1 := by rw [hd1_sq, hd2_sq]; ring
    have hdiff2 : d₁ - d₂ = 2 * (c / a₁) * P.1 := by
      have hmul : (d₁ + d₂) * (d₁ - d₂) = 4 * c * P.1 := by linarith [hdiff]
      change d₁ + d₂ = 2 * a₁ at hsum
      rw [hsum] at hmul
      field_simp [ha.ne']
      linarith
    have hd1_val : d₁ = a₁ + (c / a₁) * P.1 := by
      change d₁ + d₂ = 2 * a₁ at hsum
      linarith
    have hquad : (a₁ + (c / a₁) * P.1) ^ 2 = (P.1 + c) ^ 2 + P.2 ^ 2 := by
      rw [← hd1_val, hd1_sq]
    rw [mem_ellipseSet_iff]
    field_simp [ha.ne', hb.ne']
    have hb_eq : b₁ ^ 2 = a₁ ^ 2 - c ^ 2 := by linarith
    rw [hb_eq]
    have hquad' : a₁ ^ 2 * (a₁ + (c / a₁) * P.1) ^ 2 = a₁ ^ 2 * ((P.1 + c) ^ 2 + P.2 ^ 2) :=
      congrArg (fun z : ℝ ↦ a₁ ^ 2 * z) hquad
    have hexp : a₁ ^ 2 * (a₁ + (c / a₁) * P.1) ^ 2 = (a₁ ^ 2 + c * P.1) ^ 2 := by
      field_simp [ha.ne']
    rw [hexp] at hquad'
    linarith [hquad']

/-- Focal optical reflection property: for $0 < b_1 \le a_1$, any ray from the left focus $F_1$ to
$P \in \mathrm{ellipseSet}\,a_1\,b_1$ reflects optically off the ellipse directly toward the right
focus $F_2$. -/
theorem ellipse_focal_optical_reflection {a₁ b₁ : ℝ} (hb : 0 < b₁) (hba : b₁ ≤ a₁) {P : ℝ × ℝ}
    (hP : P ∈ ellipseSet a₁ b₁) :
    let c := Real.sqrt (a₁ ^ 2 - b₁ ^ 2)
    IsOpticalReflection (ellipseTangentVec a₁ b₁ P) (P - (-c, 0)) ((c, 0) - P) := by
  intro c
  let F₁ : ℝ × ℝ := (-c, 0)
  let F₂ : ℝ × ℝ := (c, 0)
  have ha : 0 < a₁ := lt_of_lt_of_le hb hba
  obtain ⟨hd1, hd2, horth, _⟩ := ellipse_focal_bisector hb hba hP
  obtain ⟨hpos1_val, hpos2_val, hpos1', hpos2'⟩ := ellipse_focal_radii_pos hb hba hP
  have hτ : ellipseTangentVec a₁ b₁ P ≠ 0 := ellipseTangentVec_ne_zero ha hb hP
  have hpos1 : 0 < Dynamics.planarNorm (P - F₁) := by rw [hd1]; exact hpos1_val
  have hpos2 : 0 < Dynamics.planarNorm (P - F₂) := by rw [hd2]; exact hpos2_val
  have hne1 : P - F₁ ≠ 0 := Dynamics.planarNorm_pos_iff.mp hpos1
  have hne2 : F₂ - P ≠ 0 := by
    intro hzero
    exact (Dynamics.planarNorm_pos_iff.mp hpos2) (by rw [← neg_sub F₂ P, hzero, neg_zero])
  have hnorm2 : Dynamics.planarNorm (F₂ - P) = Dynamics.planarNorm (P - F₂) := by
    rw [← neg_sub P F₂, Dynamics.planarNorm_neg]
  rw [isOpticalReflection_iff_unit]
  refine ⟨hτ, hne1, hne2, ?_⟩
  rw [norm_complexOfProd, norm_complexOfProd, hnorm2]
  have hdot_u :
      Dynamics.planarDot ((Dynamics.planarNorm (P - F₁))⁻¹ • (P - F₁))
          (ellipseTangentVec a₁ b₁ P) =
        -Dynamics.planarDot ((Dynamics.planarNorm (P - F₂))⁻¹ • (P - F₂))
          (ellipseTangentVec a₁ b₁ P) := by
    simp only [Dynamics.planarDot_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, one_div] at horth ⊢
    linarith
  have hP_eq : P.1 ^ 2 / a₁ ^ 2 + P.2 ^ 2 / b₁ ^ 2 = 1 := hP
  have hmul : b₁ ^ 2 * P.1 ^ 2 + a₁ ^ 2 * P.2 ^ 2 = a₁ ^ 2 * b₁ ^ 2 := by
    field_simp [ha.ne', hb.ne'] at hP_eq; linarith
  have hdot_n1 :
      Dynamics.planarDot ((Dynamics.planarNorm (P - F₁))⁻¹ • (P - F₁))
          (ellipseNormalVec a₁ b₁ P) = 1 / a₁ := by
    simp only [Dynamics.planarDot_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      ellipseNormalVec_fst, ellipseNormalVec_snd, F₁, Prod.fst_sub, Prod.snd_sub, sub_zero,
      sub_neg_eq_add]
    rw [hd1, show a₁ + c / a₁ * P.1 = (a₁ ^ 2 + c * P.1) / a₁ by field_simp [ha.ne'],
      inv_div, div_mul_eq_mul_div, div_mul_div_comm, div_mul_eq_mul_div, div_mul_div_comm,
      div_add_div _ _ (mul_ne_zero hpos1'.ne' (pow_ne_zero 2 ha.ne'))
        (mul_ne_zero hpos1'.ne' (pow_ne_zero 2 hb.ne')),
      div_eq_div_iff
        (mul_ne_zero (mul_ne_zero hpos1'.ne' (pow_ne_zero 2 ha.ne'))
          (mul_ne_zero hpos1'.ne' (pow_ne_zero 2 hb.ne')))
        ha.ne']
    linear_combination a₁ ^ 2 * (a₁ ^ 2 + c * P.1) * hmul
  have hdot_n2 :
      Dynamics.planarDot ((Dynamics.planarNorm (P - F₂))⁻¹ • (P - F₂))
          (ellipseNormalVec a₁ b₁ P) = 1 / a₁ := by
    simp only [Dynamics.planarDot_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      ellipseNormalVec_fst, ellipseNormalVec_snd, F₂, Prod.fst_sub, Prod.snd_sub, sub_zero]
    rw [hd2, show a₁ - c / a₁ * P.1 = (a₁ ^ 2 - c * P.1) / a₁ by field_simp [ha.ne'],
      inv_div, div_mul_eq_mul_div, div_mul_div_comm, div_mul_eq_mul_div, div_mul_div_comm,
      div_add_div _ _ (mul_ne_zero hpos2'.ne' (pow_ne_zero 2 ha.ne'))
        (mul_ne_zero hpos2'.ne' (pow_ne_zero 2 hb.ne')),
      div_eq_div_iff
        (mul_ne_zero (mul_ne_zero hpos2'.ne' (pow_ne_zero 2 ha.ne'))
          (mul_ne_zero hpos2'.ne' (pow_ne_zero 2 hb.ne')))
        ha.ne']
    linear_combination a₁ ^ 2 * (a₁ ^ 2 - c * P.1) * hmul
  have hrefl_u :
      Dynamics.planarDot
          (Dynamics.planarNormRefl (ellipseTangentVec a₁ b₁ P)
            ((Dynamics.planarNorm (P - F₁))⁻¹ • (P - F₁)))
          (ellipseTangentVec a₁ b₁ P) =
        Dynamics.planarDot ((Dynamics.planarNorm (P - F₂))⁻¹ • (F₂ - P))
          (ellipseTangentVec a₁ b₁ P) := by
    rw [planarDot_planarNormRefl_self hτ, hdot_u]
    simp only [Dynamics.planarDot_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]
    ring
  have hrefl_n :
      Dynamics.planarDot
          (Dynamics.planarNormRefl (ellipseTangentVec a₁ b₁ P)
            ((Dynamics.planarNorm (P - F₁))⁻¹ • (P - F₁)))
          (ellipseNormalVec a₁ b₁ P) =
        Dynamics.planarDot ((Dynamics.planarNorm (P - F₂))⁻¹ • (F₂ - P))
          (ellipseNormalVec a₁ b₁ P) := by
    rw [Dynamics.planarDot_comm _ (ellipseNormalVec a₁ b₁ P),
      planarDot_ellipseNormalVec_planarNormRefl ha hb hP,
      Dynamics.planarDot_comm (ellipseNormalVec a₁ b₁ P), hdot_n1]
    have hneg : Dynamics.planarDot ((Dynamics.planarNorm (P - F₂))⁻¹ • (F₂ - P))
        (ellipseNormalVec a₁ b₁ P) = -(1 / a₁) := by
      rw [← hdot_n2]
      simp only [Dynamics.planarDot_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul]
      ring
    rw [hneg]
  let w := Dynamics.planarNormRefl (ellipseTangentVec a₁ b₁ P)
      ((Dynamics.planarNorm (P - F₁))⁻¹ • (P - F₁)) -
    (Dynamics.planarNorm (P - F₂))⁻¹ • (F₂ - P)
  have hwτ : Dynamics.planarDot w (ellipseTangentVec a₁ b₁ P) = 0 := by
    change Dynamics.planarDot (_ - _) _ = 0
    simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub] at hrefl_u ⊢
    linarith [hrefl_u]
  have hwn : Dynamics.planarDot w (ellipseNormalVec a₁ b₁ P) = 0 := by
    change Dynamics.planarDot (_ - _) _ = 0
    simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub] at hrefl_n ⊢
    linarith [hrefl_n]
  have hw1 : w.1 * (P.1 / a₁ ^ 2) + w.2 * (P.2 / b₁ ^ 2) = 0 := by
    simpa [ellipseNormalVec] using hwn
  have hw2 : w.1 * (-P.2 / b₁ ^ 2) + w.2 * (P.1 / a₁ ^ 2) = 0 := by
    simpa [ellipseTangentVec] using hwτ
  have hdet_nz : (P.1 / a₁ ^ 2) ^ 2 + (P.2 / b₁ ^ 2) ^ 2 ≠ 0 := by
    change Dynamics.planarNormSq (ellipseNormalVec a₁ b₁ P) ≠ 0
    exact Dynamics.planarNormSq_eq_zero_iff.not.mpr (ellipseNormalVec_ne_zero ha hb hP)
  have hw_zero : w = 0 := by
    ext
    · have : ((P.1 / a₁ ^ 2) ^ 2 + (P.2 / b₁ ^ 2) ^ 2) * w.1 = 0 := by
        linear_combination (P.1 / a₁ ^ 2) * hw1 - (P.2 / b₁ ^ 2) * hw2
      exact (mul_eq_zero.mp this).resolve_left hdet_nz
    · have : ((P.1 / a₁ ^ 2) ^ 2 + (P.2 / b₁ ^ 2) ^ 2) * w.2 = 0 := by
        linear_combination (P.2 / b₁ ^ 2) * hw1 + (P.1 / a₁ ^ 2) * hw2
      exact (mul_eq_zero.mp this).resolve_left hdet_nz
  exact (sub_eq_zero.mp hw_zero).symm

/-- Key confocal invariant: when `P ∈ ellipseSet a₁ b₁` and `a₁^2 - b₁^2 = a₂^2 - b₂^2`, the
tangent-discriminant `(P.1 * w.2 - P.2 * w.1)^2 - (a₂^2 * w.2^2 + b₂^2 * w.1^2)` equals
`(a₁^2 - a₂^2) * planarNormSq w - a₁^2 * b₁^2 * (planarDot (ellipseNormalVec a₁ b₁ P) w)^2`. -/
private lemma confocal_discriminant_identity {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0)
    {P : ℝ × ℝ} (hP : P ∈ ellipseSet a₁ b₁) (hconf : a₁ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - b₂ ^ 2)
    (w : ℝ × ℝ) :
    (P.1 * w.2 - P.2 * w.1) ^ 2 - (a₂ ^ 2 * w.2 ^ 2 + b₂ ^ 2 * w.1 ^ 2) =
      (a₁ ^ 2 - a₂ ^ 2) * Dynamics.planarNormSq w -
        a₁ ^ 2 * b₁ ^ 2 * Dynamics.planarDot (ellipseNormalVec a₁ b₁ P) w ^ 2 := by
  have hP_eq : P.1 ^ 2 / a₁ ^ 2 + P.2 ^ 2 / b₁ ^ 2 = 1 := hP
  have hP_mul : b₁ ^ 2 * P.1 ^ 2 + a₁ ^ 2 * P.2 ^ 2 = a₁ ^ 2 * b₁ ^ 2 := by
    field_simp [ha₁, hb₁] at hP_eq
    linarith
  have hb₂_eq : b₂ ^ 2 = b₁ ^ 2 - (a₁ ^ 2 - a₂ ^ 2) := by linarith
  simp only [Dynamics.planarNormSq_apply, Dynamics.planarDot_apply, ellipseNormalVec_fst,
    ellipseNormalVec_snd]
  rw [hb₂_eq]
  field_simp [ha₁, hb₁]
  linear_combination (w.2 ^ 2 * a₁ ^ 2 + w.1 ^ 2 * b₁ ^ 2) * hP_mul

/-- **Theorem (The billiard property of the ellipse)**: if a point moves along a tangent to a
confocal ellipse `(a₂, b₂)` and reflects off `(a₁, b₁)` at `P`, then the reflected velocity
`v' = Dynamics.planarNormRefl (ellipseTangentVec a₁ b₁ P) v` also lies along a tangent to the
confocal ellipse `(a₂, b₂)`. -/
theorem billiard_property_of_ellipse {a₁ b₁ a₂ b₂ : ℝ} (hconf : AreConfocalEllipses a₁ b₁ a₂ b₂)
    {P v : ℝ × ℝ} (hP : P ∈ ellipseSet a₁ b₁) (hv : v ≠ 0)
    (htan : IsTangentLineToEllipse a₂ b₂ P v) :
    let v' := Dynamics.planarNormRefl (ellipseTangentVec a₁ b₁ P) v
    v' ≠ 0 ∧ IsTangentLineToEllipse a₂ b₂ P v' := by
  rcases hconf with ⟨hb₁, hba₁, hb₂, hba₂, hcf⟩
  have ha₁ : 0 < a₁ := lt_of_lt_of_le hb₁ hba₁
  have ha₂ : 0 < a₂ := lt_of_lt_of_le hb₂ hba₂
  have hτ : ellipseTangentVec a₁ b₁ P ≠ 0 := ellipseTangentVec_ne_zero ha₁ hb₁ hP
  have hv' : Dynamics.planarNormRefl (ellipseTangentVec a₁ b₁ P) v ≠ 0 :=
    planarNormRefl_ne_zero hτ hv
  refine ⟨hv', ?_⟩
  rw [isTangentLineToEllipse_iff ha₂ hb₂ hv']
  have hv_eq := (isTangentLineToEllipse_iff ha₂ hb₂ hv).mp htan
  have hdisc1 := confocal_discriminant_identity ha₁.ne' hb₁.ne' hP hcf v
  have hdisc2 := confocal_discriminant_identity ha₁.ne' hb₁.ne' hP hcf
    (Dynamics.planarNormRefl (ellipseTangentVec a₁ b₁ P) v)
  have hnorm_eq :
      Dynamics.planarNormSq (Dynamics.planarNormRefl (ellipseTangentVec a₁ b₁ P) v) =
        Dynamics.planarNormSq v :=
    Dynamics.planarNormSq_planarNormRefl hτ v
  have hdot_eq :
      Dynamics.planarDot (ellipseNormalVec a₁ b₁ P)
          (Dynamics.planarNormRefl (ellipseTangentVec a₁ b₁ P) v) =
        -Dynamics.planarDot (ellipseNormalVec a₁ b₁ P) v :=
    planarDot_ellipseNormalVec_planarNormRefl ha₁ hb₁ hP
  rw [hnorm_eq, hdot_eq, neg_sq, ← hdisc1] at hdisc2
  linarith [hv_eq, hdisc2]

/-- Confocal ellipse caustic theorem: `ellipseParam a₂ b₂` is a billiard caustic for
`ellipseParam a₁ b₁` whenever `AreConfocalEllipses a₁ b₁ a₂ b₂`. -/
theorem isCausticForCurve_ellipse {a₁ b₁ a₂ b₂ : ℝ} (hconf : AreConfocalEllipses a₁ b₁ a₂ b₂) :
    IsCausticForCurve (ellipseParam a₁ b₁) (ellipseParam a₂ b₂) Set.univ Set.univ := by
  intro u _ _ hd
  rcases hconf with ⟨hb₁, hba₁, hb₂, hba₂, hcf⟩
  have ha₁ : 0 < a₁ := lt_of_lt_of_le hb₁ hba₁
  have ha₂ : 0 < a₂ := lt_of_lt_of_le hb₂ hba₂
  have hP : ellipseParam a₁ b₁ u ∈ ellipseSet a₁ b₁ := by
    rw [← range_ellipseParam ha₁.ne' hb₁.ne']
    exact Set.mem_range_self u
  have hderiv : deriv (ellipseParam a₁ b₁) u =
      (a₁ * b₁) • ellipseTangentVec a₁ b₁ (ellipseParam a₁ b₁ u) := by
    rw [(hasDerivAt_ellipseParam a₁ b₁ u).deriv]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ellipseTangentVec_fst,
      ellipseTangentVec_snd, ellipseParam_def]
    · field_simp [hb₁.ne']
    · field_simp [ha₁.ne']
  refine ⟨hd, fun v₁ hv₁ ↦ ?_⟩
  rw [← isTangentLineToEllipse_iff_isTangentToCurve ha₂ hb₂] at hv₁ ⊢
  rw [hderiv, planarNormRefl_smul_left (mul_pos ha₁ hb₁).ne']
  exact (billiard_property_of_ellipse ⟨hb₁, hba₁, hb₂, hba₂, hcf⟩ hP hv₁.1 hv₁).2

/-- Multi-bounce trajectory induction for confocal ellipses: if one segment of a billiard trajectory
in `ellipseSet a₁ b₁` is tangent to a confocal ellipse `ellipseSet a₂ b₂`, then all subsequent
segments remain tangent to `ellipseSet a₂ b₂`. -/
theorem billiard_trajectory_ellipse_caustic {a₁ b₁ a₂ b₂ : ℝ}
    (hconf : AreConfocalEllipses a₁ b₁ a₂ b₂) (P v : ℕ → ℝ × ℝ)
    (hP : ∀ n, P n ∈ ellipseSet a₁ b₁)
    (hseg : ∀ n, ∃ s : ℝ, P (n + 1) = P n + s • v n)
    (hrefl : ∀ n, IsOpticalReflection (ellipseTangentVec a₁ b₁ (P (n + 1))) (v n) (v (n + 1)))
    (h0 : IsTangentLineToEllipse a₂ b₂ (P 0) (v 0)) :
    ∀ n, v n ≠ 0 ∧ IsTangentLineToEllipse a₂ b₂ (P n) (v n) := by
  intro n
  induction n with
  | zero => exact ⟨h0.1, h0⟩
  | succ k ih =>
    rcases hseg k with ⟨s, hs⟩
    have htrans := ih.2.translate_along hs
    have hprop := billiard_property_of_ellipse hconf (hP (k + 1)) ih.1 htrans
    rcases hrefl k with ⟨_, _, hv_succ, c, hc, hvc⟩
    refine ⟨hv_succ, ?_⟩
    rw [hvc]
    exact hprop.2.smul hc.ne'

/-- Non-degenerate rational witness for confocal ellipses `(17/2, 5)` and `(15/2, 3)` at
`P = (34/5, 3)`, showing joint satisfiability of `AreConfocalEllipses` and `IsTangentLineToEllipse`
as well as non-tautology against the interior vertical direction `(0, 1)`. -/
lemma exists_confocal_billiard_witness :
    AreConfocalEllipses (17 / 2) 5 (15 / 2) 3 ∧
      ((34 / 5 : ℝ), (3 : ℝ)) ∈ ellipseSet (17 / 2) 5 ∧
      IsTangentLineToEllipse (15 / 2) 3 (34 / 5, 3) (1, 0) ∧
      ¬ IsTangentLineToEllipse (15 / 2) 3 (34 / 5, 3) (0, 1) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [mem_ellipseSet_iff]; norm_num
  · rw [isTangentLineToEllipse_iff (by norm_num) (by norm_num) (by simp)]
    norm_num
  · rw [isTangentLineToEllipse_iff (by norm_num) (by norm_num) (by simp)]
    norm_num

end EllipseBilliard

/-! ### Circle string construction -/

section CircleStringConstruction

/-- Standard trigonometric parameterization $t \mapsto (\cos t, \sin t)$ of the unit circle. -/
noncomputable def unitCircleParam (t : ℝ) : ℝ × ℝ :=
  (Real.cos t, Real.sin t)

/-- Definitional formula for `unitCircleParam`. -/
lemma unitCircleParam_def (t : ℝ) :
    unitCircleParam t = (Real.cos t, Real.sin t) := rfl

/-- First coordinate of `unitCircleParam`. -/
@[simp, grind =]
lemma unitCircleParam_fst (t : ℝ) : (unitCircleParam t).1 = Real.cos t := rfl

/-- Second coordinate of `unitCircleParam`. -/
@[simp, grind =]
lemma unitCircleParam_snd (t : ℝ) : (unitCircleParam t).2 = Real.sin t := rfl

/-- `unitCircleParam t` lies on the unit circle `ellipseSet 1 1`. -/
lemma unitCircleParam_mem_ellipseSet (t : ℝ) : unitCircleParam t ∈ ellipseSet 1 1 := by
  simp [mem_ellipseSet_iff, Real.cos_sq_add_sin_sq]

/-- Derivative of `unitCircleParam` at `t`. -/
lemma hasDerivAt_unitCircleParam (t : ℝ) :
    HasDerivAt unitCircleParam (-Real.sin t, Real.cos t) t := by
  have heq : unitCircleParam = ellipseParam 1 1 := by
    funext s
    simp [unitCircleParam, ellipseParam]
  rw [heq]
  simpa [neg_mul, one_mul] using hasDerivAt_ellipseParam 1 1 t

/-- Tangent line equation to the unit circle at parameter `t`:
`(x - cos t) cos t + (y - sin t) sin t = 0 ↔ x cos t + y sin t = 1`. -/
theorem unitCircle_tangent_iff (x y t : ℝ) :
    (x - Real.cos t) * Real.cos t + (y - Real.sin t) * Real.sin t = 0 ↔
      x * Real.cos t + y * Real.sin t = 1 := by
  have h : (x - Real.cos t) * Real.cos t + (y - Real.sin t) * Real.sin t =
      (x * Real.cos t + y * Real.sin t - 1) + (1 - (Real.cos t ^ 2 + Real.sin t ^ 2)) := by
    ring
  rw [h, Real.cos_sq_add_sin_sq t, sub_self, add_zero, sub_eq_zero]

/-- Determinant bridge for the unit-circle tangent equation:
`Dynamics.planarDet ((x, y) - unitCircleParam t) (deriv unitCircleParam t) = 0 ↔`
`x cos t + y sin t = 1`. -/
theorem unitCircle_planarDet_tangent_iff (x y t : ℝ) :
    Dynamics.planarDet ((x, y) - unitCircleParam t) (deriv unitCircleParam t) = 0 ↔
      x * Real.cos t + y * Real.sin t = 1 := by
  rw [(hasDerivAt_unitCircleParam t).deriv]
  simp only [Dynamics.planarDet_apply, Prod.fst_sub, Prod.snd_sub, unitCircleParam_fst,
    unitCircleParam_snd]
  have heq : (x - Real.cos t) * Real.cos t - (y - Real.sin t) * -Real.sin t =
      (x - Real.cos t) * Real.cos t + (y - Real.sin t) * Real.sin t := by ring
  rw [heq, unitCircle_tangent_iff]

/-- For `Real.cos t ≠ 0`, the unique intersection of the tangent line at `unitCircleParam t` with
the $x$-axis (`y = 0`) is `((Real.cos t)⁻¹, 0)`. -/
theorem unitCircle_tangent_xAxis_iff {t : ℝ} (hcos : Real.cos t ≠ 0) (p : ℝ × ℝ) :
    (p.1 * Real.cos t + p.2 * Real.sin t = 1 ∧ p.2 = 0) ↔ p = ((Real.cos t)⁻¹, 0) := by
  constructor
  · rintro ⟨htan, hy⟩
    rw [hy, zero_mul, add_zero] at htan
    ext
    · exact eq_inv_of_mul_eq_one_left htan
    · exact hy
  · intro hp
    rw [hp]
    exact ⟨by simp [inv_mul_cancel₀ hcos], rfl⟩

/-- For `t ∈ Set.Ioo 0 (Real.pi / 2)`, the Euclidean distance from `(cos t, sin t)` to the
$x$-axis intersection `((cos t)⁻¹, 0)` equals `tan t`. -/
theorem unitCircle_tangent_segment_dist {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sqrt ((Real.cos t - (Real.cos t)⁻¹) ^ 2 + Real.sin t ^ 2) = Real.tan t := by
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) ht.1, ht.2⟩
  have htan_nonneg : 0 ≤ Real.tan t := (Real.tan_pos_of_pos_of_lt_pi_div_two ht.1 ht.2).le
  have hsq : (Real.cos t - (Real.cos t)⁻¹) ^ 2 + Real.sin t ^ 2 = Real.tan t ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']
    have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
    rw [hcs]
    ring
  rw [hsq, Real.sqrt_sq htan_nonneg]

/-- Planar-norm version of `unitCircle_tangent_segment_dist`. -/
lemma planarNorm_unitCircle_sub_xAxis {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    Dynamics.planarNorm (unitCircleParam t - ((Real.cos t)⁻¹, 0)) = Real.tan t := by
  simpa [Dynamics.planarNorm_apply, unitCircleParam_fst, unitCircleParam_snd, sub_zero] using
    unitCircle_tangent_segment_dist ht

/-- Half-string reduction for the unit circle: for `t ∈ Set.Ioo 0 (Real.pi / 2)`,
`π - t + √((cos t - (cos t)⁻¹)^2 + sin^2 t) = L / 2` if and only if `tan t - t = L / 2 - π`. -/
theorem unitCircle_half_string_iff {t L : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.pi - t + Real.sqrt ((Real.cos t - (Real.cos t)⁻¹) ^ 2 + Real.sin t ^ 2) = L / 2 ↔
      Real.tan t - t = L / 2 - Real.pi := by
  rw [unitCircle_tangent_segment_dist ht]
  constructor <;> intro h <;> linarith

/-- The circle-string objective `t ↦ Real.tan t - t` is strictly increasing on `[0, π / 2)`. -/
lemma circleStringObj_strictMonoOn :
    StrictMonoOn (fun t : ℝ ↦ Real.tan t - t) (Set.Ico 0 (Real.pi / 2)) := by
  have hcos_pos : ∀ x ∈ Set.Ico 0 (Real.pi / 2), 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) hx.1, hx.2⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.tan t - t) (Set.Ico 0 (Real.pi / 2)) := by
    intro x hx
    have htan : ContinuousAt Real.tan x :=
      (Real.hasDerivAt_tan (hcos_pos x hx).ne').continuousAt
    exact (htan.sub continuousAt_id).continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x ↦ 1 / Real.cos x ^ 2 - 1)
    (convex_Ico 0 (Real.pi / 2)) hcont ?_ ?_
  · rw [interior_Ico]
    intro x hx
    have hder : HasDerivAt (fun t : ℝ ↦ Real.tan t - t) (1 / Real.cos x ^ 2 - 1) x :=
      (Real.hasDerivAt_tan (hcos_pos x ⟨hx.1.le, hx.2⟩).ne').sub (hasDerivAt_id x)
    exact hder.hasDerivWithinAt
  · rw [interior_Ico]
    intro x hx
    have hsin_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 (half_lt_self Real.pi_pos))
    have hcos_sq_lt : Real.cos x ^ 2 < 1 := by
      linarith [Real.cos_sq_add_sin_sq x, sq_pos_of_pos hsin_pos]
    have hcos_sq_pos : 0 < Real.cos x ^ 2 := sq_pos_of_pos (hcos_pos x ⟨hx.1.le, hx.2⟩)
    rw [sub_pos, one_lt_div hcos_sq_pos]
    exact hcos_sq_lt

/-- The circle-string objective `t ↦ Real.tan t - t` tends to `+∞` as `t → (π / 2)⁻`. -/
lemma circleStringObj_tendsto_atTop :
    Filter.Tendsto (fun t : ℝ ↦ Real.tan t - t) (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      Filter.atTop := by
  have hneg : Filter.Tendsto (fun t : ℝ ↦ -t) (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhds (-(Real.pi / 2))) :=
    continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [sub_eq_add_neg] using Real.tendsto_tan_pi_div_two.atTop_add hneg

/-- Existence and uniqueness of the unit-circle string angle: for every string length `L > 2π`,
there exists a unique `t ∈ Set.Ioo 0 (Real.pi / 2)` satisfying
`Real.tan t - t = L / 2 - Real.pi`. -/
theorem existsUnique_circle_string_angle {L : ℝ} (hL : 2 * Real.pi < L) :
    ∃! t : ℝ, t ∈ Set.Ioo 0 (Real.pi / 2) ∧ Real.tan t - t = L / 2 - Real.pi := by
  let f : ℝ → ℝ := fun t ↦ Real.tan t - t
  let y : ℝ := L / 2 - Real.pi
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hIoo_mem : ∀ᶠ t in nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)),
      t ∈ Set.Ioo 0 (Real.pi / 2) :=
    Ioo_mem_nhdsLT Real.pi_div_two_pos
  have hge_mem : ∀ᶠ t in nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)), y ≤ f t :=
    circleStringObj_tendsto_atTop.eventually (Filter.eventually_ge_atTop y)
  obtain ⟨b, hb_mem, hb_ge⟩ := (hIoo_mem.and hge_mem).exists
  have hb_pos : 0 < b := hb_mem.1
  have hb_lt : b < Real.pi / 2 := hb_mem.2
  have hcont : ContinuousOn f (Set.Icc 0 b) := by
    intro x hx
    have hcos_ne : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) hx.1,
        lt_of_le_of_lt hx.2 hb_lt⟩).ne'
    exact ((Real.hasDerivAt_tan hcos_ne).continuousAt.sub continuousAt_id).continuousWithinAt
  have hy_mem : y ∈ Set.Icc (f 0) (f b) := by
    refine ⟨?_, hb_ge⟩
    simp only [f, Real.tan_zero, sub_zero]
    exact hy_pos.le
  obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc hb_pos.le hcont hy_mem
  have ht_ne_zero : t ≠ 0 := by
    intro h0
    rw [h0] at ht_eq
    simp only [f, Real.tan_zero, sub_zero] at ht_eq
    linarith
  have ht_Ioo : t ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨lt_of_le_of_ne ht_Icc.1 (Ne.symm ht_ne_zero), lt_of_le_of_lt ht_Icc.2 hb_lt⟩
  refine ⟨t, ⟨ht_Ioo, ht_eq⟩, ?_⟩
  rintro s ⟨hs_Ioo, hs_eq⟩
  exact circleStringObj_strictMonoOn.injOn ⟨hs_Ioo.1.le, hs_Ioo.2⟩ ⟨ht_Ioo.1.le, ht_Ioo.2⟩
    (hs_eq.trans ht_eq.symm)

/-- Full geometric circle string construction: for every string length `L > 2π`, there is a unique
detachment angle `t ∈ (0, π / 2)` such that the tangent at `unitCircleParam t` intersects the
$x$-axis at `B = ((Real.cos t)⁻¹, 0)`, the half-string relation
`π - t + Dynamics.planarNorm (unitCircleParam t - B) = L / 2` holds, and `B` lies on the
concentric outer circle of radius `(Real.cos t)⁻¹`. -/
theorem existsUnique_circle_string_billiard {L : ℝ} (hL : 2 * Real.pi < L) :
    ∃! t : ℝ, t ∈ Set.Ioo 0 (Real.pi / 2) ∧
      let B : ℝ × ℝ := ((Real.cos t)⁻¹, 0)
      Real.pi - t + Dynamics.planarNorm (unitCircleParam t - B) = L / 2 ∧
      B.1 ^ 2 + B.2 ^ 2 = (Real.cos t)⁻¹ ^ 2 ∧
      B ∈ ellipseSet (Real.cos t)⁻¹ (Real.cos t)⁻¹ := by
  obtain ⟨t, ⟨ht_Ioo, ht_eq⟩, ht_uniq⟩ := existsUnique_circle_string_angle hL
  have hcos_ne : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) ht_Ioo.1, ht_Ioo.2⟩).ne'
  refine ⟨t, ⟨ht_Ioo, ?_, ?_, ?_⟩, ?_⟩
  · rw [planarNorm_unitCircle_sub_xAxis ht_Ioo]
    linarith [ht_eq]
  · simp
  · rw [mem_ellipseSet_iff]
    simp [hcos_ne]
  · rintro s ⟨hs_Ioo, hs_str, -⟩
    apply ht_uniq s ⟨hs_Ioo, ?_⟩
    rw [planarNorm_unitCircle_sub_xAxis hs_Ioo] at hs_str
    linarith

/-- Explicit benchmark verification for the circle string construction at `t = π / 4` and string
length `L = 2 + 3π / 2 > 2π`. -/
lemma circle_string_pi_div_four_witness :
    let L : ℝ := 2 + 3 * Real.pi / 2
    2 * Real.pi < L ∧
      Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) ∧
      Real.tan (Real.pi / 4) - Real.pi / 4 = L / 2 - Real.pi := by
  refine ⟨by linarith [Real.pi_lt_four], ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  rw [Real.tan_pi_div_four]
  ring

end CircleStringConstruction

end Papers.arxiv_2608_07603
