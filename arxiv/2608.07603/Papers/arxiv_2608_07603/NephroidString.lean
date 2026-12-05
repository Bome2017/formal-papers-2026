module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.NephroidConvexity
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Nephroid Tangent Intersections, String Length, and Complex / Real Rationality

Formalizes the tangent intersection point, closed-form string length, and complex and real
rational parameterizations for the convexified upper half of the nephroid in Grigoriy Yakovlev,
*"Mathematical Billiards"* (`arXiv:2608.07603`, lines 161–177):

- Tangent line characterization `nephroid_tangent_iff` and unique intersection
  `nephroidTangentPoint` with vector decomposition `nephroidTangentPoint_eq_add_unitTangent`.
- Upper-arc parameter domain `nephroidUpperDomain`, positivity of the intersection height
  `nephroidTangentY_pos`, exteriority `nephroidTangentPoint_notMem_halfRegion`, and positivity
  of the signed tangent segments `nephroidSignedSeg₁` and `nephroidSignedSeg₂`.
- Total string length `nephroidStringLength`, arc-length formula
  `nephroidStringLength_eq_arcLength`, closed form
  `16/3 + (16/3) cos((t₁ + t₂)/2) sin^3((t₂ - t₁)/2) / cos(t₂ - t₁) > 16/3`.
- Complex rationality `nephroidTangent_complex_rational` in `(e^{i t₁}, e^{i t₂})` and real
  half-angle rationality `nephroidTangent_and_string_real_rational` in
  `(tan(t₁/2), tan(t₂/2))`.

## Main declarations

- `Papers.arxiv_2608_07603.nephroid_tangent_iff`,
  `Papers.arxiv_2608_07603.nephroidTangentPoint`,
  `Papers.arxiv_2608_07603.nephroidTangentPoint_is_unique_intersection`,
  `Papers.arxiv_2608_07603.nephroidTangentPoint_eq_add_unitTangent`,
  `Papers.arxiv_2608_07603.nephroidTangentPoint_notMem_halfRegion`.
- `Papers.arxiv_2608_07603.nephroidUpperDomain`,
  `Papers.arxiv_2608_07603.nephroidSignedSeg₁`,
  `Papers.arxiv_2608_07603.nephroidSignedSeg₂`,
  `Papers.arxiv_2608_07603.nephroidStringLength`,
  `Papers.arxiv_2608_07603.nephroidStringLength_eq`,
  `Papers.arxiv_2608_07603.nephroidStringLength_gt`.
- `Papers.arxiv_2608_07603.nephroidTangent_complex_rational`,
  `Papers.arxiv_2608_07603.nephroidTangent_and_string_real_rational`,
  `Papers.arxiv_2608_07603.nephroidStringLength_real_rational_on_upperDomain`,
  `Papers.arxiv_2608_07603.exists_signs_nephroidStringLength_real_rational`.

## Source correspondence

Formalizes `main.tex` lines 161–177.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07603

section NephroidTangentAndRationality

/-- Tangent line equation to `nephroidParam` at $t \in (-\pi/2, \pi/2)$. -/
theorem nephroid_tangent_iff {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (p : ℝ × ℝ) :
    Dynamics.planarDet (deriv nephroidParam t) (p - nephroidParam t) = 0 ↔
      p.1 * Real.sin (2 * t) + p.2 * Real.cos (2 * t) = (4 / 3) * Real.cos t := by
  rw [deriv_nephroidParam, Dynamics.planarDet_apply]
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
  have hres := nephroid_tangent_residual_identity t t
  simp only [sub_self, Real.cos_zero, mul_zero, Real.sin_zero, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hres
  have hpt : (nephroidParam t).1 * Real.sin (2 * t) + (nephroidParam t).2 * Real.cos (2 * t) =
      (4 / 3) * Real.cos t := by linarith
  have hdet :
      2 * Real.cos t * Real.cos (2 * t) * (p - nephroidParam t).2 -
          (-2 * Real.cos t * Real.sin (2 * t)) * (p - nephroidParam t).1 =
        2 * Real.cos t *
          ((p.1 * Real.sin (2 * t) + p.2 * Real.cos (2 * t)) -
            ((nephroidParam t).1 * Real.sin (2 * t) + (nephroidParam t).2 * Real.cos (2 * t))) := by
    simp only [Prod.fst_sub, Prod.snd_sub]; ring
  rw [hdet, hpt, mul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) hcos.ne'), sub_eq_zero]

/-- Explicit $x$-coordinate of the intersection of the tangents to `nephroidParam` at $t_1, t_2$. -/
@[expose] noncomputable def nephroidTangentX (t₁ t₂ : ℝ) : ℝ :=
  (2 / 3) * (Real.cos (t₁ - 2 * t₂) - Real.cos (2 * t₁ - t₂) - Real.cos (2 * t₁ + t₂) +
    Real.cos (t₁ + 2 * t₂)) * (Real.sin (2 * (t₁ - t₂)))⁻¹

/-- Explicit $y$-coordinate of the intersection of the tangents to `nephroidParam` at $t_1, t_2$. -/
@[expose] noncomputable def nephroidTangentY (t₁ t₂ : ℝ) : ℝ :=
  (8 / 3) * (Real.sin t₁ - Real.sin t₂) * Real.cos t₁ * Real.cos t₂ *
    (Real.sin (2 * (t₁ - t₂)))⁻¹

/-- Intersection point of the tangents to `nephroidParam` at $t_1$ and $t_2$. -/
@[expose] noncomputable def nephroidTangentPoint (t₁ t₂ : ℝ) : ℝ × ℝ :=
  (nephroidTangentX t₁ t₂, nephroidTangentY t₁ t₂)

/-- Definitional formula for `nephroidTangentPoint`. -/
lemma nephroidTangentPoint_def (t₁ t₂ : ℝ) :
    nephroidTangentPoint t₁ t₂ = (nephroidTangentX t₁ t₂, nephroidTangentY t₁ t₂) := rfl

/-- Definitional formula for `nephroidTangentX`. -/
lemma nephroidTangentX_def (t₁ t₂ : ℝ) :
    nephroidTangentX t₁ t₂ =
      (2 / 3) * (Real.cos (t₁ - 2 * t₂) - Real.cos (2 * t₁ - t₂) - Real.cos (2 * t₁ + t₂) +
        Real.cos (t₁ + 2 * t₂)) * (Real.sin (2 * (t₁ - t₂)))⁻¹ := rfl

/-- Definitional formula for `nephroidTangentY`. -/
lemma nephroidTangentY_def (t₁ t₂ : ℝ) :
    nephroidTangentY t₁ t₂ =
      (8 / 3) * (Real.sin t₁ - Real.sin t₂) * Real.cos t₁ * Real.cos t₂ *
        (Real.sin (2 * (t₁ - t₂)))⁻¹ := rfl

/-- First coordinate of `nephroidTangentPoint`. -/
@[simp, grind =] lemma nephroidTangentPoint_fst (t₁ t₂ : ℝ) :
    (nephroidTangentPoint t₁ t₂).1 = nephroidTangentX t₁ t₂ := rfl

/-- Second coordinate of `nephroidTangentPoint`. -/
@[simp, grind =] lemma nephroidTangentPoint_snd (t₁ t₂ : ℝ) :
    (nephroidTangentPoint t₁ t₂).2 = nephroidTangentY t₁ t₂ := rfl

private lemma nephroidTangentX_mul_sin (t₁ t₂ : ℝ) (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    nephroidTangentX t₁ t₂ * Real.sin (2 * (t₁ - t₂)) =
      (4 / 3) * (Real.cos t₁ * Real.cos (2 * t₂) - Real.cos t₂ * Real.cos (2 * t₁)) := by
  dsimp only [nephroidTangentX]
  rw [mul_assoc, inv_mul_cancel₀ hsin, mul_one, Real.cos_sub, Real.cos_sub, Real.cos_add,
    Real.cos_add]; ring

private lemma nephroidTangentY_mul_sin (t₁ t₂ : ℝ) (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    nephroidTangentY t₁ t₂ * Real.sin (2 * (t₁ - t₂)) =
      (4 / 3) * (Real.sin (2 * t₁) * Real.cos t₂ - Real.sin (2 * t₂) * Real.cos t₁) := by
  dsimp only [nephroidTangentY]
  rw [mul_assoc, inv_mul_cancel₀ hsin, mul_one, Real.sin_two_mul, Real.sin_two_mul]; ring

private lemma nephroidTangentPoint_satisfies_lines {t₁ t₂ : ℝ}
    (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    nephroidTangentX t₁ t₂ * Real.sin (2 * t₁) +
        nephroidTangentY t₁ t₂ * Real.cos (2 * t₁) = (4 / 3) * Real.cos t₁ ∧
      nephroidTangentX t₁ t₂ * Real.sin (2 * t₂) +
        nephroidTangentY t₁ t₂ * Real.cos (2 * t₂) = (4 / 3) * Real.cos t₂ := by
  have hdet : Real.sin (2 * t₁) * Real.cos (2 * t₂) - Real.cos (2 * t₁) * Real.sin (2 * t₂) =
      Real.sin (2 * (t₁ - t₂)) := by
    rw [show 2 * (t₁ - t₂) = 2 * t₁ - 2 * t₂ by ring, Real.sin_sub]
  have hx0 := nephroidTangentX_mul_sin t₁ t₂ hsin
  have hy0 := nephroidTangentY_mul_sin t₁ t₂ hsin
  refine ⟨mul_right_cancel₀ hsin ?_, mul_right_cancel₀ hsin ?_⟩
  · linear_combination Real.sin (2 * t₁) * hx0 + Real.cos (2 * t₁) * hy0 +
      (4 / 3) * Real.cos t₁ * hdet
  · linear_combination Real.sin (2 * t₂) * hx0 + Real.cos (2 * t₂) * hy0 +
      (4 / 3) * Real.cos t₂ * hdet

/-- Uniqueness and existence of the tangent intersection `nephroidTangentPoint t₁ t₂`. -/
theorem nephroidTangentPoint_is_unique_intersection {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (ht₂ : t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) (p : ℝ × ℝ) :
    (Dynamics.planarDet (deriv nephroidParam t₁) (p - nephroidParam t₁) = 0 ∧
        Dynamics.planarDet (deriv nephroidParam t₂) (p - nephroidParam t₂) = 0) ↔
      p = nephroidTangentPoint t₁ t₂ := by
  rw [nephroid_tangent_iff ht₁, nephroid_tangent_iff ht₂]
  have hdet : Real.sin (2 * t₁) * Real.cos (2 * t₂) - Real.cos (2 * t₁) * Real.sin (2 * t₂) =
      Real.sin (2 * (t₁ - t₂)) := by
    rw [show 2 * (t₁ - t₂) = 2 * t₁ - 2 * t₂ by ring, Real.sin_sub]
  have hx0 := nephroidTangentX_mul_sin t₁ t₂ hsin
  have hy0 := nephroidTangentY_mul_sin t₁ t₂ hsin
  obtain ⟨heq1, heq2⟩ := nephroidTangentPoint_satisfies_lines hsin
  constructor
  · rintro ⟨h1, h2⟩; ext
    · rw [nephroidTangentPoint_fst]; refine mul_right_cancel₀ hsin ?_
      linear_combination Real.cos (2 * t₂) * h1 - Real.cos (2 * t₁) * h2 - p.1 * hdet - hx0
    · rw [nephroidTangentPoint_snd]; refine mul_right_cancel₀ hsin ?_
      linear_combination -Real.sin (2 * t₂) * h1 + Real.sin (2 * t₁) * h2 - p.2 * hdet - hy0
  · rintro rfl; exact ⟨heq1, heq2⟩

/-- Upper-arc parameter domain $-\pi/2 < t_1 < t_2 < \pi/2$ and $t_2 - t_1 < \pi/2$. -/
@[expose] def nephroidUpperDomain : Set (ℝ × ℝ) :=
  {q | -Real.pi / 2 < q.1 ∧ q.1 < q.2 ∧ q.2 < Real.pi / 2 ∧ q.2 - q.1 < Real.pi / 2}

/-- Membership characterization for `nephroidUpperDomain`. -/
@[simp, grind =] lemma mem_nephroidUpperDomain_iff {q : ℝ × ℝ} :
    q ∈ nephroidUpperDomain ↔
      -Real.pi / 2 < q.1 ∧ q.1 < q.2 ∧ q.2 < Real.pi / 2 ∧ q.2 - q.1 < Real.pi / 2 := Iff.rfl

private lemma sin_two_sub_pos_of_mem_nephroidUpperDomain {t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) : 0 < Real.sin (2 * (t₂ - t₁)) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.2.1]) (by linarith [hq.2.2.2])

/-- On `nephroidUpperDomain`, $\sin(2(t_1 - t_2))$ is nonzero. -/
lemma sin_two_sub_ne_zero_of_mem_nephroidUpperDomain {t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) : Real.sin (2 * (t₁ - t₂)) ≠ 0 := by
  have hpos := sin_two_sub_pos_of_mem_nephroidUpperDomain hq
  rw [show 2 * (t₁ - t₂) = -(2 * (t₂ - t₁)) by ring, Real.sin_neg]; linarith

/-- On `nephroidUpperDomain`, the intersection point has strictly positive $y$-coordinate. -/
theorem nephroidTangentY_pos {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    0 < nephroidTangentY t₁ t₂ := by
  have hpos := sin_two_sub_pos_of_mem_nephroidUpperDomain hq
  rcases hq with ⟨ht₁, h12, ht₂, _⟩
  have hsin_lt : Real.sin t₁ < Real.sin t₂ :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, ht₂.le⟩ h12
  have hcos1 : 0 < Real.cos t₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2 : 0 < Real.cos t₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht₂⟩
  dsimp only [nephroidTangentY]
  rw [show 2 * (t₁ - t₂) = -(2 * (t₂ - t₁)) by ring, Real.sin_neg, inv_neg]
  exact mul_pos_of_neg_of_neg (by nlinarith [mul_pos hcos1 hcos2])
    (neg_lt_zero.mpr (inv_pos.mpr hpos))

/-- Signed displacement of `nephroidTangentPoint t₁ t₂` from `nephroidParam t₁`. -/
@[expose] noncomputable def nephroidSignedSeg₁ (t₁ t₂ : ℝ) : ℝ :=
  (nephroidTangentPoint t₁ t₂ - nephroidParam t₁).1 * Real.cos (2 * t₁) -
    (nephroidTangentPoint t₁ t₂ - nephroidParam t₁).2 * Real.sin (2 * t₁)

/-- Signed displacement of `nephroidParam t₂` from `nephroidTangentPoint t₁ t₂`. -/
@[expose] noncomputable def nephroidSignedSeg₂ (t₁ t₂ : ℝ) : ℝ :=
  -((nephroidTangentPoint t₁ t₂ - nephroidParam t₂).1 * Real.cos (2 * t₂) -
    (nephroidTangentPoint t₁ t₂ - nephroidParam t₂).2 * Real.sin (2 * t₂))

/-- Definitional formula for `nephroidSignedSeg₁`. -/
lemma nephroidSignedSeg₁_def (t₁ t₂ : ℝ) :
    nephroidSignedSeg₁ t₁ t₂ =
      (nephroidTangentPoint t₁ t₂ - nephroidParam t₁).1 * Real.cos (2 * t₁) -
        (nephroidTangentPoint t₁ t₂ - nephroidParam t₁).2 * Real.sin (2 * t₁) := rfl

/-- Definitional formula for `nephroidSignedSeg₂`. -/
lemma nephroidSignedSeg₂_def (t₁ t₂ : ℝ) :
    nephroidSignedSeg₂ t₁ t₂ =
      -((nephroidTangentPoint t₁ t₂ - nephroidParam t₂).1 * Real.cos (2 * t₂) -
        (nephroidTangentPoint t₁ t₂ - nephroidParam t₂).2 * Real.sin (2 * t₂)) := rfl

/-- Vector decomposition of `nephroidTangentPoint t₁ t₂` along the unit tangent vectors
`(cos (2 * t₁), -sin (2 * t₁))` and `(cos (2 * t₂), -sin (2 * t₂))`. -/
theorem nephroidTangentPoint_eq_add_unitTangent {t₁ t₂ : ℝ}
    (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    nephroidTangentPoint t₁ t₂ =
        nephroidParam t₁ +
          nephroidSignedSeg₁ t₁ t₂ • (Real.cos (2 * t₁), -Real.sin (2 * t₁)) ∧
      nephroidTangentPoint t₁ t₂ =
        nephroidParam t₂ -
          nephroidSignedSeg₂ t₁ t₂ • (Real.cos (2 * t₂), -Real.sin (2 * t₂)) := by
  obtain ⟨heq1, heq2⟩ := nephroidTangentPoint_satisfies_lines hsin
  have hpt1 := nephroid_tangent_residual_identity t₁ t₁
  have hpt2 := nephroid_tangent_residual_identity t₂ t₂
  simp only [sub_self, Real.cos_zero, mul_zero, Real.sin_zero, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hpt1 hpt2
  have hnorm1 : ((nephroidTangentPoint t₁ t₂).1 - (nephroidParam t₁).1) * Real.sin (2 * t₁) +
      ((nephroidTangentPoint t₁ t₂).2 - (nephroidParam t₁).2) * Real.cos (2 * t₁) = 0 := by
    simp only [nephroidTangentPoint_fst, nephroidTangentPoint_snd]; linarith [heq1, hpt1]
  have hnorm2 : ((nephroidTangentPoint t₁ t₂).1 - (nephroidParam t₂).1) * Real.sin (2 * t₂) +
      ((nephroidTangentPoint t₁ t₂).2 - (nephroidParam t₂).2) * Real.cos (2 * t₂) = 0 := by
    simp only [nephroidTangentPoint_fst, nephroidTangentPoint_snd]; linarith [heq2, hpt2]
  have hs1 := nephroidSignedSeg₁_def t₁ t₂; simp only [Prod.fst_sub, Prod.snd_sub] at hs1
  have hs2 := nephroidSignedSeg₂_def t₁ t₂; simp only [Prod.fst_sub, Prod.snd_sub] at hs2
  constructor
  · ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination Real.sin (2 * t₁) * hnorm1 + Real.cos (2 * t₁) * hs1.symm -
        ((nephroidTangentPoint t₁ t₂).1 - (nephroidParam t₁).1) * Real.cos_sq_add_sin_sq (2 * t₁)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination Real.cos (2 * t₁) * hnorm1 - Real.sin (2 * t₁) * hs1.symm -
        ((nephroidTangentPoint t₁ t₂).2 - (nephroidParam t₁).2) * Real.cos_sq_add_sin_sq (2 * t₁)
  · ext
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      linear_combination Real.sin (2 * t₂) * hnorm2 - Real.cos (2 * t₂) * hs2.symm -
        ((nephroidTangentPoint t₁ t₂).1 - (nephroidParam t₂).1) * Real.cos_sq_add_sin_sq (2 * t₂)
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      linear_combination Real.cos (2 * t₂) * hnorm2 + Real.sin (2 * t₂) * hs2.symm -
        ((nephroidTangentPoint t₁ t₂).2 - (nephroidParam t₂).2) * Real.cos_sq_add_sin_sq (2 * t₂)

private lemma nephroidSignedSeg_sq_eq {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (ht₂ : t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    nephroidSignedSeg₁ t₁ t₂ ^ 2 =
        Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₁) ^ 2 ∧
      nephroidSignedSeg₂ t₁ t₂ ^ 2 =
        Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₂) ^ 2 := by
  have hmem := (nephroidTangentPoint_is_unique_intersection ht₁ ht₂ hsin
    (nephroidTangentPoint t₁ t₂)).mpr rfl
  rw [nephroid_tangent_iff ht₁, nephroid_tangent_iff ht₂] at hmem
  have hpt1 := nephroid_tangent_residual_identity t₁ t₁
  have hpt2 := nephroid_tangent_residual_identity t₂ t₂
  simp only [sub_self, Real.cos_zero, mul_zero, Real.sin_zero, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hpt1 hpt2
  have hnorm1 : (nephroidTangentPoint t₁ t₂ - nephroidParam t₁).1 * Real.sin (2 * t₁) +
      (nephroidTangentPoint t₁ t₂ - nephroidParam t₁).2 * Real.cos (2 * t₁) = 0 := by
    simp only [Prod.fst_sub, Prod.snd_sub]; linarith [hmem.1, hpt1]
  have hnorm2 : (nephroidTangentPoint t₁ t₂ - nephroidParam t₂).1 * Real.sin (2 * t₂) +
      (nephroidTangentPoint t₁ t₂ - nephroidParam t₂).2 * Real.cos (2 * t₂) = 0 := by
    simp only [Prod.fst_sub, Prod.snd_sub]; linarith [hmem.2, hpt2]
  have hnorm1_sq : ((nephroidTangentPoint t₁ t₂ - nephroidParam t₁).1 * Real.sin (2 * t₁) +
      (nephroidTangentPoint t₁ t₂ - nephroidParam t₁).2 * Real.cos (2 * t₁)) ^ 2 = 0 := by
    rw [hnorm1]; norm_num
  have hnorm2_sq : ((nephroidTangentPoint t₁ t₂ - nephroidParam t₂).1 * Real.sin (2 * t₂) +
      (nephroidTangentPoint t₁ t₂ - nephroidParam t₂).2 * Real.cos (2 * t₂)) ^ 2 = 0 := by
    rw [hnorm2]; norm_num
  constructor
  · rw [Dynamics.sq_planarNorm, nephroidSignedSeg₁_def]
    linear_combination ((nephroidTangentPoint t₁ t₂ - nephroidParam t₁).1 ^ 2 +
      (nephroidTangentPoint t₁ t₂ - nephroidParam t₁).2 ^ 2) * Real.cos_sq_add_sin_sq (2 * t₁) -
      hnorm1_sq
  · rw [Dynamics.sq_planarNorm, nephroidSignedSeg₂_def]
    linear_combination ((nephroidTangentPoint t₁ t₂ - nephroidParam t₂).1 ^ 2 +
      (nephroidTangentPoint t₁ t₂ - nephroidParam t₂).2 ^ 2) * Real.cos_sq_add_sin_sq (2 * t₂) -
      hnorm2_sq

private lemma nephroidSignedSeg_mul_sin_two_sub {t₁ t₂ : ℝ}
    (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    nephroidSignedSeg₁ t₁ t₂ * Real.sin (2 * (t₂ - t₁)) =
        (4 / 3) * (Real.cos t₂ * (1 - Real.cos (t₁ - t₂)) +
          Real.sin (t₁ - t₂) ^ 2 * Real.cos t₁) ∧
      nephroidSignedSeg₂ t₁ t₂ * Real.sin (2 * (t₂ - t₁)) =
        (4 / 3) * (Real.cos t₁ * (1 - Real.cos (t₁ - t₂)) +
          Real.sin (t₁ - t₂) ^ 2 * Real.cos t₂) := by
  obtain ⟨heq1, heq2⟩ := nephroidTangentPoint_satisfies_lines hsin
  obtain ⟨hu1, hu2⟩ := nephroidTangentPoint_eq_add_unitTangent hsin
  have hsin_diff : Real.sin (2 * (t₂ - t₁)) =
      Real.cos (2 * t₁) * Real.sin (2 * t₂) - Real.sin (2 * t₁) * Real.cos (2 * t₂) := by
    rw [show 2 * (t₂ - t₁) = 2 * t₂ - 2 * t₁ by ring, Real.sin_sub]; ring
  constructor
  · have hdx : nephroidTangentX t₁ t₂ =
        (nephroidParam t₁).1 + nephroidSignedSeg₁ t₁ t₂ * Real.cos (2 * t₁) := by
      simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hu1
    have hdy : nephroidTangentY t₁ t₂ =
        (nephroidParam t₁).2 - nephroidSignedSeg₁ t₁ t₂ * Real.sin (2 * t₁) := by
      simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul, sub_eq_add_neg] using congrArg Prod.snd hu1
    rw [hdx, hdy] at heq2
    rw [← nephroid_tangent_residual_identity t₂ t₁, hsin_diff]; linarith [heq2]
  · have hdx : nephroidTangentX t₁ t₂ =
        (nephroidParam t₂).1 - nephroidSignedSeg₂ t₁ t₂ * Real.cos (2 * t₂) := by
      simpa [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hu2
    have hdy : nephroidTangentY t₁ t₂ =
        (nephroidParam t₂).2 + nephroidSignedSeg₂ t₁ t₂ * Real.sin (2 * t₂) := by
      simpa [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, sub_neg_eq_add] using congrArg Prod.snd hu2
    rw [hdx, hdy] at heq1
    have hres2 := nephroid_tangent_residual_identity t₁ t₂
    rw [show t₂ - t₁ = -(t₁ - t₂) by ring, Real.cos_neg, Real.sin_neg, neg_sq] at hres2
    rw [← hres2, hsin_diff]; linarith [heq1]

private lemma nephroidSignedSeg_pos_of_upper {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    0 < nephroidSignedSeg₁ t₁ t₂ ∧ 0 < nephroidSignedSeg₂ t₁ t₂ := by
  have ht₁ : t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨hq.1, lt_trans hq.2.1 hq.2.2.1⟩
  have ht₂ : t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨lt_trans hq.1 hq.2.1, hq.2.2.1⟩
  obtain ⟨hm1, hm2⟩ := nephroidSignedSeg_mul_sin_two_sub
    (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)
  have hcos1 : 0 < Real.cos t₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₁.1], ht₁.2⟩
  have hcos2 : 0 < Real.cos t₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₂.1], ht₂.2⟩
  have hsin_sq : 0 < Real.sin (t₁ - t₂) ^ 2 := sq_pos_of_ne_zero (by
    rw [show t₁ - t₂ = -(t₂ - t₁) by ring, Real.sin_neg, neg_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.2.1])
      (by linarith [hq.2.2.2, Real.pi_pos])).ne')
  have h1c := sub_nonneg.mpr (Real.cos_le_one (t₁ - t₂))
  have hsin_pos := sin_two_sub_pos_of_mem_nephroidUpperDomain hq
  refine ⟨pos_of_mul_pos_left ?_ hsin_pos.le, pos_of_mul_pos_left ?_ hsin_pos.le⟩
  · rw [hm1]; nlinarith [mul_nonneg hcos2.le h1c, mul_pos hsin_sq hcos1]
  · rw [hm2]; nlinarith [mul_nonneg hcos1.le h1c, mul_pos hsin_sq hcos2]

/-- On `nephroidUpperDomain`, `nephroidSignedSeg₁` is strictly positive. -/
theorem nephroidSignedSeg₁_pos {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    0 < nephroidSignedSeg₁ t₁ t₂ := (nephroidSignedSeg_pos_of_upper hq).1

/-- On `nephroidUpperDomain`, `nephroidSignedSeg₂` is strictly positive. -/
theorem nephroidSignedSeg₂_pos {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    0 < nephroidSignedSeg₂ t₁ t₂ := (nephroidSignedSeg_pos_of_upper hq).2

/-- On `nephroidUpperDomain`, the tangent intersection point lies outside `nephroidHalfRegion`. -/
theorem nephroidTangentPoint_notMem_halfRegion {t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    nephroidTangentPoint t₁ t₂ ∉ nephroidHalfRegion := by
  intro hp
  have ht₁ : t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨hq.1, lt_trans hq.2.1 hq.2.2.1⟩
  have heq1 := (nephroidTangentPoint_satisfies_lines
    (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)).1
  have hpt : nephroidTangentPoint t₁ t₂ = nephroidParam t₁ :=
    (nephroidHalfRegion_tangent_strict ht₁ hp).2.mp heq1
  exact (nephroidSignedSeg₁_pos hq).ne' (by simp [nephroidSignedSeg₁_def, hpt])

/-- Exact signed formula for $r_1(t_1, t_2)$ on `nephroidUpperDomain`. -/
theorem planarNorm_nephroidTangent_sub_left {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₁) =
      nephroidSignedSeg₁ t₁ t₂ := by
  have hsq := (nephroidSignedSeg_sq_eq ⟨hq.1, lt_trans hq.2.1 hq.2.2.1⟩
    ⟨lt_trans hq.1 hq.2.1, hq.2.2.1⟩ (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)).1
  have hpos := nephroidSignedSeg₁_pos hq
  nlinarith [Dynamics.planarNorm_nonneg (nephroidTangentPoint t₁ t₂ - nephroidParam t₁)]

/-- Exact signed formula for $r_2(t_1, t_2)$ on `nephroidUpperDomain`. -/
theorem planarNorm_nephroidTangent_sub_right {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₂) =
      nephroidSignedSeg₂ t₁ t₂ := by
  have hsq := (nephroidSignedSeg_sq_eq ⟨hq.1, lt_trans hq.2.1 hq.2.2.1⟩
    ⟨lt_trans hq.1 hq.2.1, hq.2.2.1⟩ (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)).2
  have hpos := nephroidSignedSeg₂_pos hq
  nlinarith [Dynamics.planarNorm_nonneg (nephroidTangentPoint t₁ t₂ - nephroidParam t₂)]

/-- Total string length wrapped around the convexified upper half of the nephroid. -/
@[expose] noncomputable def nephroidStringLength (t₁ t₂ : ℝ) : ℝ :=
  (4 / 3) + (2 + 2 * Real.sin t₁) + (2 - 2 * Real.sin t₂) +
    Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₁) +
    Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₂)

/-- Definitional formula for `nephroidStringLength`. -/
lemma nephroidStringLength_def (t₁ t₂ : ℝ) :
    nephroidStringLength t₁ t₂ =
      (4 / 3) + (2 + 2 * Real.sin t₁) + (2 - 2 * Real.sin t₂) +
        Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₁) +
        Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₂) := rfl

/-- Arc-length integral expression for `nephroidStringLength` on `nephroidUpperDomain`. -/
theorem nephroidStringLength_eq_arcLength {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    nephroidStringLength t₁ t₂ =
      (4 / 3) +
        (∫ t in (-Real.pi / 2)..t₁, Dynamics.planarNorm (deriv nephroidParam t)) +
        (∫ t in t₂..(Real.pi / 2), Dynamics.planarNorm (deriv nephroidParam t)) +
        Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₁) +
        Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₂) := by
  have ha1 := nephroid_arcLength_eq le_rfl hq.1.le (lt_trans hq.2.1 hq.2.2.1).le
  have ha2 := nephroid_arcLength_eq (lt_trans hq.1 hq.2.1).le hq.2.2.1.le le_rfl
  have hs1 : Real.sin (-Real.pi / 2) = -1 := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  rw [hs1] at ha1; rw [Real.sin_pi_div_two] at ha2
  rw [nephroidStringLength_def, ha1, ha2]; ring

/-- Closed-form identity for `nephroidStringLength` on `nephroidUpperDomain`. -/
theorem nephroidStringLength_eq {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    nephroidStringLength t₁ t₂ =
      16 / 3 + (16 / 3) * Real.cos ((t₁ + t₂) / 2) *
        Real.sin ((t₂ - t₁) / 2) ^ 3 / Real.cos (t₂ - t₁) := by
  obtain ⟨hs1, hs2⟩ := nephroidSignedSeg_mul_sin_two_sub
    (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)
  rw [nephroidStringLength_def, planarNorm_nephroidTangent_sub_left hq,
    planarNorm_nephroidTangent_sub_right hq]
  let σ := (t₁ + t₂) / 2; let δ := (t₂ - t₁) / 2
  have h2δ : t₂ - t₁ = 2 * δ := by dsimp only [δ]; ring
  have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp only [δ]; linarith [hq.2.1]) (by dsimp only [δ]; linarith [hq.2.2.2, Real.pi_pos])
  have hcosδ_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp only [δ]; linarith [hq.2.1, Real.pi_pos],
     by dsimp only [δ]; linarith [hq.2.2.2, Real.pi_pos]⟩
  have hcos2δ_pos : 0 < Real.cos (2 * δ) := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp only [δ]; linarith [hq.2.1, Real.pi_pos], by dsimp only [δ]; linarith [hq.2.2.2]⟩
  have hsin4 : Real.sin (2 * (t₂ - t₁)) = 4 * Real.sin δ * Real.cos δ * Real.cos (2 * δ) := by
    rw [h2δ, show 2 * (2 * δ) = 2 * (2 * δ) by rfl, Real.sin_two_mul, Real.sin_two_mul]; ring
  have hcos_sum : Real.cos t₁ + Real.cos t₂ = 2 * Real.cos σ * Real.cos δ := by
    rw [show t₁ = σ - δ by dsimp only [σ, δ]; ring,
      show t₂ = σ + δ by dsimp only [σ, δ]; ring, Real.cos_sub, Real.cos_add]; ring
  have hsin_sub : Real.sin t₁ - Real.sin t₂ = -2 * Real.cos σ * Real.sin δ := by
    rw [show t₁ = σ - δ by dsimp only [σ, δ]; ring,
      show t₂ = σ + δ by dsimp only [σ, δ]; ring, Real.sin_sub, Real.sin_add]; ring
  have hcos2δ_id : Real.cos (2 * δ) = 1 - 2 * Real.sin δ ^ 2 := Real.cos_two_mul_eq_one_sub δ
  have hcsδ : Real.cos δ ^ 2 = 1 - Real.sin δ ^ 2 := by linarith [Real.cos_sq_add_sin_sq δ]
  have hr12 : nephroidSignedSeg₁ t₁ t₂ + nephroidSignedSeg₂ t₁ t₂ =
      (4 / 3) * Real.cos σ * Real.sin δ * (2 + Real.cos (2 * δ)) / Real.cos (2 * δ) := by
    rw [eq_div_iff hcos2δ_pos.ne']
    have hadd : (nephroidSignedSeg₁ t₁ t₂ + nephroidSignedSeg₂ t₁ t₂) *
        (4 * Real.sin δ * Real.cos δ * Real.cos (2 * δ)) =
        (4 / 3) * ((Real.cos t₁ + Real.cos t₂) *
          (1 - Real.cos (2 * δ) + Real.sin (2 * δ) ^ 2)) := by
      rw [← hsin4, add_mul, hs1, hs2, show t₁ - t₂ = -(2 * δ) by dsimp only [δ]; ring,
        Real.cos_neg, Real.sin_neg, neg_sq]; ring
    rw [hcos_sum, Real.sin_two_mul, mul_pow, mul_pow, hcos2δ_id, hcsδ] at hadd
    have hmul : (nephroidSignedSeg₁ t₁ t₂ + nephroidSignedSeg₂ t₁ t₂) * Real.cos (2 * δ) *
        (4 * Real.sin δ * Real.cos δ) =
        ((4 / 3) * Real.cos σ * Real.sin δ * (2 + Real.cos (2 * δ))) *
          (4 * Real.sin δ * Real.cos δ) := by rw [hcos2δ_id]; linear_combination hadd
    exact mul_right_cancel₀ (by positivity : 4 * Real.sin δ * Real.cos δ ≠ 0) hmul
  have heq_main : (4 / 3) + (2 + 2 * Real.sin t₁) + (2 - 2 * Real.sin t₂) +
      (nephroidSignedSeg₁ t₁ t₂ + nephroidSignedSeg₂ t₁ t₂) =
      16 / 3 + (16 / 3) * Real.cos σ * Real.sin δ ^ 3 / Real.cos (2 * δ) := by
    rw [hr12]; field_simp [hcos2δ_pos.ne']
    linear_combination 6 * Real.cos (2 * δ) * hsin_sub - (8 * Real.cos σ * Real.sin δ) * hcos2δ_id
  dsimp only [σ, δ] at heq_main; rw [← h2δ] at heq_main; linarith [heq_main]

/-- On `nephroidUpperDomain`, the string length is strictly greater than $16 / 3$. -/
theorem nephroidStringLength_gt {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    16 / 3 < nephroidStringLength t₁ t₂ := by
  rw [nephroidStringLength_eq hq]
  have hcos_mid : 0 < Real.cos ((t₁ + t₂) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1, hq.2.1], by linarith [hq.2.1, hq.2.2.1]⟩
  have hsin_half : 0 < Real.sin ((t₂ - t₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.2.1]) (by linarith [hq.2.2.2, Real.pi_pos])
  have hcos_diff : 0 < Real.cos (t₂ - t₁) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.2.1, Real.pi_pos], hq.2.2.2⟩
  linarith [show 0 < (16 / 3) * Real.cos ((t₁ + t₂) / 2) * Real.sin ((t₂ - t₁) / 2) ^ 3 /
    Real.cos (t₂ - t₁) by positivity]

/-- Explicit complex bivariate numerator polynomial for `nephroidTangentX`. -/
@[expose] noncomputable def nephroidTangentXPolyC : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((2 : ℂ) * Complex.I / 3) *
    (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 -
      MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 - MvPolynomial.X 1 ^ 3 -
      MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 3 - MvPolynomial.X 1 +
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 4 + MvPolynomial.X 0)

/-- Explicit complex bivariate numerator polynomial for `nephroidTangentY`. -/
@[expose] noncomputable def nephroidTangentYPolyC : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((2 : ℂ) / 3) * (MvPolynomial.X 0 - MvPolynomial.X 1) *
    (MvPolynomial.X 0 * MvPolynomial.X 1 + 1) * (MvPolynomial.X 0 ^ 2 + 1) *
    (MvPolynomial.X 1 ^ 2 + 1)

/-- Explicit complex denominator polynomial $z^4 - w^4$ for `nephroidTangentPoint`. -/
@[expose] noncomputable def nephroidTangentDenomC : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4

private lemma complex_cos_ofReal_exp (a : ℝ) :
    Complex.cos (a : ℂ) =
      (Complex.exp (Complex.I * a) + (Complex.exp (Complex.I * a))⁻¹) / 2 := by
  rw [Complex.cos, show -(a : ℂ) * Complex.I = -(Complex.I * a) by ring, Complex.exp_neg,
    mul_comm (a : ℂ) Complex.I]

private lemma complex_sin_ofReal_exp (a : ℝ) :
    Complex.sin (a : ℂ) =
      (Complex.exp (Complex.I * a) - (Complex.exp (Complex.I * a))⁻¹) / (2 * Complex.I) := by
  rw [Complex.sin, show -(a : ℂ) * Complex.I = -(Complex.I * a) by ring, Complex.exp_neg,
    mul_comm (a : ℂ) Complex.I,
    div_eq_div_iff (by norm_num) (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  linear_combination 2 * ((Complex.exp (Complex.I * a))⁻¹ - Complex.exp (Complex.I * a)) *
    Complex.I_sq

/-- **Complex rationality of `nephroidTangentPoint`** in $z = e^{i t_1}$, $w = e^{i t_2}$. -/
theorem nephroidTangent_complex_rational {t₁ t₂ : ℝ} (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    let z := Complex.exp (Complex.I * t₁)
    let w := Complex.exp (Complex.I * t₂)
    MvPolynomial.eval ![z, w] nephroidTangentDenomC ≠ 0 ∧
      (nephroidTangentX t₁ t₂ : ℂ) =
        MvPolynomial.eval ![z, w] nephroidTangentXPolyC /
          MvPolynomial.eval ![z, w] nephroidTangentDenomC ∧
      (nephroidTangentY t₁ t₂ : ℂ) =
        MvPolynomial.eval ![z, w] nephroidTangentYPolyC /
          MvPolynomial.eval ![z, w] nephroidTangentDenomC := by
  intro z w
  have hz : z ≠ 0 := Complex.exp_ne_zero _; have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hexp : ∀ a b : ℤ, Complex.exp (Complex.I * ((a * t₁ + b * t₂ : ℝ) : ℂ)) =
      z ^ a * w ^ b := fun a b ↦ by
    push_cast
    rw [mul_add, Complex.exp_add, show Complex.I * ((a : ℂ) * (t₁ : ℂ)) =
        (a : ℂ) * (Complex.I * (t₁ : ℂ)) by ring,
      show Complex.I * ((b : ℂ) * (t₂ : ℂ)) = (b : ℂ) * (Complex.I * (t₂ : ℂ)) by ring,
      Complex.exp_int_mul, Complex.exp_int_mul]
  have hcos_ab : ∀ a b : ℤ, Complex.cos ((a * t₁ + b * t₂ : ℝ) : ℂ) =
      (z ^ a * w ^ b + (z ^ a * w ^ b)⁻¹) / 2 := fun a b ↦ by rw [complex_cos_ofReal_exp, hexp]
  have hsin2 : Complex.sin (2 * ((t₁ : ℂ) - t₂)) =
      (z ^ 4 - w ^ 4) / (2 * Complex.I * z ^ 2 * w ^ 2) := by
    rw [show 2 * ((t₁ : ℂ) - t₂) = ((2 * (t₁ - t₂) : ℝ) : ℂ) by push_cast; ring,
      complex_sin_ofReal_exp, show (2 * (t₁ - t₂) : ℝ) = (2 : ℤ) * t₁ + (-2 : ℤ) * t₂ by ring,
      hexp 2 (-2), zpow_neg]
    field_simp [hz, hw, Complex.I_ne_zero]
  have hden : z ^ 4 - w ^ 4 ≠ 0 := fun h0 ↦ by
    have h0' : Complex.sin (2 * ((t₁ : ℂ) - t₂)) = 0 := by rw [hsin2, h0, zero_div]
    rw [show 2 * ((t₁ : ℂ) - t₂) = ((2 * (t₁ - t₂) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin] at h0'
    exact hsin (Complex.ofReal_eq_zero.mp h0')
  refine ⟨by simpa [nephroidTangentDenomC] using hden, ?_, ?_⟩
  · have hc1 : Complex.cos ((t₁ : ℂ) - 2 * t₂) = (z * w⁻¹ ^ 2 + z⁻¹ * w ^ 2) / 2 := by
      have h := hcos_ab 1 (-2)
      rw [show (t₁ : ℂ) - 2 * t₂ = (((1 : ℤ) * t₁ + (-2 : ℤ) * t₂ : ℝ) : ℂ) by push_cast; ring,
        h, zpow_one, zpow_neg]; field_simp [hz, hw]
    have hc2 : Complex.cos (2 * (t₁ : ℂ) - t₂) = (z ^ 2 * w⁻¹ + z⁻¹ ^ 2 * w) / 2 := by
      have h := hcos_ab 2 (-1)
      rw [show 2 * (t₁ : ℂ) - t₂ = (((2 : ℤ) * t₁ + (-1 : ℤ) * t₂ : ℝ) : ℂ) by push_cast; ring,
        h, zpow_neg, zpow_one]; field_simp [hz, hw]
    have hc3 : Complex.cos (2 * (t₁ : ℂ) + t₂) = (z ^ 2 * w + z⁻¹ ^ 2 * w⁻¹) / 2 := by
      have h := hcos_ab 2 1
      rw [show 2 * (t₁ : ℂ) + t₂ = (((2 : ℤ) * t₁ + (1 : ℤ) * t₂ : ℝ) : ℂ) by push_cast; ring,
        h, zpow_one]; field_simp [hz, hw]
    have hc4 : Complex.cos ((t₁ : ℂ) + 2 * t₂) = (z * w ^ 2 + z⁻¹ * w⁻¹ ^ 2) / 2 := by
      have h := hcos_ab 1 2
      rw [show (t₁ : ℂ) + 2 * t₂ = (((1 : ℤ) * t₁ + (2 : ℤ) * t₂ : ℝ) : ℂ) by push_cast; ring,
        h, zpow_one]; field_simp [hz, hw]
    simp only [nephroidTangentX, nephroidTangentXPolyC, nephroidTangentDenomC]
    push_cast; rw [hc1, hc2, hc3, hc4, hsin2]
    simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hz, hw, hden, Complex.I_ne_zero]; ring
  · simp only [nephroidTangentY, nephroidTangentYPolyC, nephroidTangentDenomC]
    push_cast
    rw [complex_sin_ofReal_exp t₁, complex_sin_ofReal_exp t₂, complex_cos_ofReal_exp t₁,
      complex_cos_ofReal_exp t₂, hsin2]
    simp only [map_mul, map_sub, map_add, map_pow, map_one, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hz, hw, hden, Complex.I_ne_zero]; ring

private noncomputable def ratDenom₁ : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.X 0 ^ 2
private noncomputable def ratDenom₂ : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.X 1 ^ 2
private noncomputable def ratSin₁ : MvPolynomial (Fin 2) ℝ := 2 * MvPolynomial.X 0
private noncomputable def ratCos₁ : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.X 0 ^ 2
private noncomputable def ratSin₂ : MvPolynomial (Fin 2) ℝ := 2 * MvPolynomial.X 1
private noncomputable def ratCos₂ : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.X 1 ^ 2
private noncomputable def ratSin2₁ : MvPolynomial (Fin 2) ℝ := 2 * ratSin₁ * ratCos₁
private noncomputable def ratCos2₁ : MvPolynomial (Fin 2) ℝ := ratCos₁ ^ 2 - ratSin₁ ^ 2
private noncomputable def ratSin2₂ : MvPolynomial (Fin 2) ℝ := 2 * ratSin₂ * ratCos₂
private noncomputable def ratCos2₂ : MvPolynomial (Fin 2) ℝ := ratCos₂ ^ 2 - ratSin₂ ^ 2
private noncomputable def ratDetPoly : MvPolynomial (Fin 2) ℝ :=
  ratSin2₁ * ratCos2₂ - ratCos2₁ * ratSin2₂

/-- Explicit real numerator polynomial for `nephroidTangentX` in `(tan(t₁/2), tan(t₂/2))`. -/
noncomputable def nephroidTangentXPolyR : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (4 / 3) * (ratCos₁ * ratDenom₁ * ratCos2₂ - ratCos₂ * ratDenom₂ * ratCos2₁)

/-- Explicit real numerator polynomial for `nephroidTangentY` in `(tan(t₁/2), tan(t₂/2))`. -/
noncomputable def nephroidTangentYPolyR : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (8 / 3) * (ratSin₁ * ratDenom₂ - ratSin₂ * ratDenom₁) * ratCos₁ * ratCos₂

/-- Explicit real denominator polynomial for `nephroidTangentPoint` in `(tan(t₁/2), tan(t₂/2))`. -/
noncomputable def nephroidTangentDenomR : MvPolynomial (Fin 2) ℝ := ratDetPoly

/-- Explicit real numerator polynomial for the signed string length branch `ε₁, ε₂`. -/
noncomputable def nephroidStringPolyR (ε₁ ε₂ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C 16 * ratDenom₁ ^ 2 * ratDenom₂ ^ 2 * ratDetPoly +
    MvPolynomial.C 6 * (ratSin₁ * ratDenom₂ - ratSin₂ * ratDenom₁) *
      ratDenom₁ * ratDenom₂ * ratDetPoly +
    MvPolynomial.C ε₁ *
      (MvPolynomial.C 3 * ratDenom₂ ^ 2 *
        (nephroidTangentXPolyR * ratCos2₁ - nephroidTangentYPolyR * ratSin2₁) +
       MvPolynomial.C 2 * ratSin₁ * ratDenom₁ * ratDenom₂ ^ 2 * ratDetPoly) -
    MvPolynomial.C ε₂ *
      (MvPolynomial.C 3 * ratDenom₁ ^ 2 *
        (nephroidTangentXPolyR * ratCos2₂ - nephroidTangentYPolyR * ratSin2₂) +
       MvPolynomial.C 2 * ratSin₂ * ratDenom₁ ^ 2 * ratDenom₂ * ratDetPoly)

/-- Explicit real denominator polynomial for the signed string length in half-angle tangents. -/
noncomputable def nephroidStringDenomR : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C 3 * ratDenom₁ ^ 2 * ratDenom₂ ^ 2 * ratDetPoly

private lemma half_angle_sin_cos {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    let u := Real.tan (t / 2)
    0 < 1 + u ^ 2 ∧
      Real.sin t = (2 * u) / (1 + u ^ 2) ∧ Real.cos t = (1 - u ^ 2) / (1 + u ^ 2) ∧
      Real.sin (2 * t) = (4 * u * (1 - u ^ 2)) / (1 + u ^ 2) ^ 2 ∧
      Real.cos (2 * t) = ((1 - u ^ 2) ^ 2 - (2 * u) ^ 2) / (1 + u ^ 2) ^ 2 := by
  intro u
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
  have hden : 0 < 1 + u ^ 2 := by positivity
  have hs := Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq t
  have hc := Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq t (by linarith)
  refine ⟨hden, hs, hc, ?_, ?_⟩
  · rw [Real.sin_two_mul, hs, hc]; field_simp [hden.ne']; ring
  · rw [Real.cos_two_mul', hc, hs]; field_simp [hden.ne']; ring

private lemma nephroidParam_tangent_dot_self (t : ℝ) :
    (nephroidParam t).1 * Real.cos (2 * t) - (nephroidParam t).2 * Real.sin (2 * t) =
      -(2 / 3) * Real.sin t := by
  simp only [nephroidParam_fst, nephroidParam_snd]
  have h1 : Real.sin t * Real.cos (2 * t) - Real.cos t * Real.sin (2 * t) = -Real.sin t := by
    rw [← Real.sin_neg, show -t = t - 2 * t by ring, Real.sin_sub]
  have h2 : Real.sin (3 * t) * Real.cos (2 * t) - Real.cos (3 * t) * Real.sin (2 * t) =
      Real.sin t := by
    conv_rhs => rw [show t = 3 * t - 2 * t by ring]
    exact (Real.sin_sub (3 * t) (2 * t)).symm
  linear_combination h1 + (1 / 3) * h2

private lemma nephroidTangent_and_string_real_rational_explicit (ε₁ ε₂ : ℝ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (ht₂ : t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    let u : Fin 2 → ℝ := ![Real.tan (t₁ / 2), Real.tan (t₂ / 2)]
    MvPolynomial.eval u nephroidTangentDenomR ≠ 0 ∧
      MvPolynomial.eval u nephroidStringDenomR ≠ 0 ∧
      nephroidTangentX t₁ t₂ =
        MvPolynomial.eval u nephroidTangentXPolyR / MvPolynomial.eval u nephroidTangentDenomR ∧
      nephroidTangentY t₁ t₂ =
        MvPolynomial.eval u nephroidTangentYPolyR / MvPolynomial.eval u nephroidTangentDenomR ∧
      (16 / 3) + 2 * (Real.sin t₁ - Real.sin t₂) +
          ε₁ * nephroidSignedSeg₁ t₁ t₂ + ε₂ * nephroidSignedSeg₂ t₁ t₂ =
        MvPolynomial.eval u (nephroidStringPolyR ε₁ ε₂) /
          MvPolynomial.eval u nephroidStringDenomR := by
  intro u
  obtain ⟨hd1, hs1, hc1, hs21, hc21⟩ := half_angle_sin_cos ht₁
  obtain ⟨hd2, hs2, hc2, hs22, hc22⟩ := half_angle_sin_cos ht₂
  set u₁ := Real.tan (t₁ / 2); set u₂ := Real.tan (t₂ / 2)
  have hu0 : u 0 = u₁ := rfl; have hu1 : u 1 = u₂ := rfl
  have hev_d1 : MvPolynomial.eval u ratDenom₁ = 1 + u₁ ^ 2 := by simp [ratDenom₁, hu0]
  have hev_d2 : MvPolynomial.eval u ratDenom₂ = 1 + u₂ ^ 2 := by simp [ratDenom₂, hu1]
  have hev_s1 : MvPolynomial.eval u ratSin₁ = 2 * u₁ := by simp [ratSin₁, hu0]
  have hev_c1 : MvPolynomial.eval u ratCos₁ = 1 - u₁ ^ 2 := by simp [ratCos₁, hu0]
  have hev_s2 : MvPolynomial.eval u ratSin₂ = 2 * u₂ := by simp [ratSin₂, hu1]
  have hev_c2 : MvPolynomial.eval u ratCos₂ = 1 - u₂ ^ 2 := by simp [ratCos₂, hu1]
  have hev_s21 : MvPolynomial.eval u ratSin2₁ = 4 * u₁ * (1 - u₁ ^ 2) := by
    simp only [ratSin2₁, map_mul, map_ofNat, hev_s1, hev_c1]; ring
  have hev_c21 : MvPolynomial.eval u ratCos2₁ = (1 - u₁ ^ 2) ^ 2 - (2 * u₁) ^ 2 := by
    simp only [ratCos2₁, map_sub, map_pow, hev_s1, hev_c1]
  have hev_s22 : MvPolynomial.eval u ratSin2₂ = 4 * u₂ * (1 - u₂ ^ 2) := by
    simp only [ratSin2₂, map_mul, map_ofNat, hev_s2, hev_c2]; ring
  have hev_c22 : MvPolynomial.eval u ratCos2₂ = (1 - u₂ ^ 2) ^ 2 - (2 * u₂) ^ 2 := by
    simp only [ratCos2₂, map_sub, map_pow, hev_s2, hev_c2]
  have hsin_diff : Real.sin (2 * (t₁ - t₂)) =
      MvPolynomial.eval u ratDetPoly / ((1 + u₁ ^ 2) ^ 2 * (1 + u₂ ^ 2) ^ 2) := by
    rw [show 2 * (t₁ - t₂) = 2 * t₁ - 2 * t₂ by ring, Real.sin_sub, hs21, hc21, hs22, hc22]
    simp only [ratDetPoly, map_sub, map_mul, hev_s21, hev_c22, hev_c21, hev_s22]
    field_simp [hd1.ne', hd2.ne']
  have hdet_ne : MvPolynomial.eval u ratDetPoly ≠ 0 := fun h0 ↦
    hsin (by rw [hsin_diff, h0, zero_div])
  have hdenR_ne : MvPolynomial.eval u nephroidTangentDenomR ≠ 0 := hdet_ne
  have hstrDen_ne : MvPolynomial.eval u nephroidStringDenomR ≠ 0 := by
    simp only [nephroidStringDenomR, map_mul, map_pow, MvPolynomial.eval_C, hev_d1, hev_d2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd1.ne'))
      (pow_ne_zero 2 hd2.ne')) hdet_ne
  have hx_eq : nephroidTangentX t₁ t₂ =
      MvPolynomial.eval u nephroidTangentXPolyR / MvPolynomial.eval u nephroidTangentDenomR := by
    have hx := nephroidTangentX_mul_sin t₁ t₂ hsin
    rw [hsin_diff, hc1, hc2, hc21, hc22] at hx
    refine eq_div_of_mul_eq hdenR_ne ?_
    simp only [nephroidTangentDenomR, nephroidTangentXPolyR, map_mul, map_sub, MvPolynomial.eval_C,
      hev_c1, hev_d1, hev_c22, hev_c2, hev_d2, hev_c21] at hx ⊢
    field_simp [hd1.ne', hd2.ne'] at hx; linear_combination (1 / 3) * hx
  have hy_eq : nephroidTangentY t₁ t₂ =
      MvPolynomial.eval u nephroidTangentYPolyR / MvPolynomial.eval u nephroidTangentDenomR := by
    have hy := nephroidTangentY_mul_sin t₁ t₂ hsin
    rw [hsin_diff, hc1, hc2, hs21, hs22] at hy
    refine eq_div_of_mul_eq hdenR_ne ?_
    simp only [nephroidTangentDenomR, nephroidTangentYPolyR, map_mul, map_sub, MvPolynomial.eval_C,
      hev_s1, hev_d2, hev_s2, hev_d1, hev_c1, hev_c2] at hy ⊢
    field_simp [hd1.ne', hd2.ne'] at hy; linear_combination (1 / 3) * hy
  have hs1_eq : nephroidSignedSeg₁ t₁ t₂ =
      (MvPolynomial.eval u nephroidTangentXPolyR * ((1 - u₁ ^ 2) ^ 2 - (2 * u₁) ^ 2) -
        MvPolynomial.eval u nephroidTangentYPolyR * (4 * u₁ * (1 - u₁ ^ 2))) /
          (MvPolynomial.eval u ratDetPoly * (1 + u₁ ^ 2) ^ 2) +
        (2 / 3) * (2 * u₁ / (1 + u₁ ^ 2)) := by
    rw [nephroidSignedSeg₁_def]
    simp only [Prod.fst_sub, Prod.snd_sub, nephroidTangentPoint_fst, nephroidTangentPoint_snd]
    have hsub : (nephroidTangentX t₁ t₂ - (nephroidParam t₁).1) * Real.cos (2 * t₁) -
        (nephroidTangentY t₁ t₂ - (nephroidParam t₁).2) * Real.sin (2 * t₁) =
        (nephroidTangentX t₁ t₂ * Real.cos (2 * t₁) - nephroidTangentY t₁ t₂ * Real.sin (2 * t₁)) -
          ((nephroidParam t₁).1 * Real.cos (2 * t₁) -
            (nephroidParam t₁).2 * Real.sin (2 * t₁)) := by ring
    rw [hsub, nephroidParam_tangent_dot_self, hx_eq, hy_eq, hc21, hs21, hs1]
    simp only [nephroidTangentDenomR]; field_simp [hdet_ne, hd1.ne']; ring
  have hs2_eq : nephroidSignedSeg₂ t₁ t₂ =
      -((MvPolynomial.eval u nephroidTangentXPolyR * ((1 - u₂ ^ 2) ^ 2 - (2 * u₂) ^ 2) -
        MvPolynomial.eval u nephroidTangentYPolyR * (4 * u₂ * (1 - u₂ ^ 2))) /
          (MvPolynomial.eval u ratDetPoly * (1 + u₂ ^ 2) ^ 2) +
        (2 / 3) * (2 * u₂ / (1 + u₂ ^ 2))) := by
    rw [nephroidSignedSeg₂_def]
    simp only [Prod.fst_sub, Prod.snd_sub, nephroidTangentPoint_fst, nephroidTangentPoint_snd]
    have hsub : -((nephroidTangentX t₁ t₂ - (nephroidParam t₂).1) * Real.cos (2 * t₂) -
        (nephroidTangentY t₁ t₂ - (nephroidParam t₂).2) * Real.sin (2 * t₂)) =
        -((nephroidTangentX t₁ t₂ * Real.cos (2 * t₂) -
            nephroidTangentY t₁ t₂ * Real.sin (2 * t₂)) -
          ((nephroidParam t₂).1 * Real.cos (2 * t₂) -
            (nephroidParam t₂).2 * Real.sin (2 * t₂))) := by ring
    rw [hsub, nephroidParam_tangent_dot_self, hx_eq, hy_eq, hc22, hs22, hs2]
    simp only [nephroidTangentDenomR]; field_simp [hdet_ne, hd2.ne']; ring
  refine ⟨hdenR_ne, hstrDen_ne, hx_eq, hy_eq, ?_⟩
  rw [hs1_eq, hs2_eq, hs1, hs2]
  simp only [nephroidStringPolyR, nephroidStringDenomR, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.eval_C, hev_d1, hev_d2, hev_s1, hev_s2, hev_c21, hev_s21, hev_c22, hev_s22]
  field_simp [hdet_ne, hd1.ne', hd2.ne']; ring

/-- **Real half-angle rationality**: for any branch weights `ε₁, ε₂ : ℝ`, the tangent
intersection coordinates and signed string length are rational in `![tan(t₁/2), tan(t₂/2)]`. -/
theorem nephroidTangent_and_string_real_rational (ε₁ ε₂ : ℝ) :
    ∃ PX QX PY QY PL QL : MvPolynomial (Fin 2) ℝ,
      ∀ t₁ t₂ : ℝ,
        t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) →
        t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) →
        Real.sin (2 * (t₁ - t₂)) ≠ 0 →
        let u : Fin 2 → ℝ := ![Real.tan (t₁ / 2), Real.tan (t₂ / 2)]
        MvPolynomial.eval u QX ≠ 0 ∧ MvPolynomial.eval u QY ≠ 0 ∧ MvPolynomial.eval u QL ≠ 0 ∧
          nephroidTangentX t₁ t₂ = MvPolynomial.eval u PX / MvPolynomial.eval u QX ∧
          nephroidTangentY t₁ t₂ = MvPolynomial.eval u PY / MvPolynomial.eval u QY ∧
          (16 / 3) + 2 * (Real.sin t₁ - Real.sin t₂) +
              ε₁ * nephroidSignedSeg₁ t₁ t₂ + ε₂ * nephroidSignedSeg₂ t₁ t₂ =
            MvPolynomial.eval u PL / MvPolynomial.eval u QL := by
  refine ⟨nephroidTangentXPolyR, nephroidTangentDenomR, nephroidTangentYPolyR,
    nephroidTangentDenomR, nephroidStringPolyR ε₁ ε₂, nephroidStringDenomR,
    fun t₁ t₂ ht₁ ht₂ hsin ↦ ?_⟩
  obtain ⟨hden, hstrDen, hx, hy, hstr⟩ :=
    nephroidTangent_and_string_real_rational_explicit ε₁ ε₂ ht₁ ht₂ hsin
  exact ⟨hden, hden, hstrDen, hx, hy, hstr⟩

/-- On `nephroidUpperDomain`, `nephroidStringLength t₁ t₂` equals the `(1, 1)` rational branch. -/
theorem nephroidStringLength_real_rational_on_upperDomain {t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    let u : Fin 2 → ℝ := ![Real.tan (t₁ / 2), Real.tan (t₂ / 2)]
    MvPolynomial.eval u nephroidStringDenomR ≠ 0 ∧
      nephroidStringLength t₁ t₂ =
        MvPolynomial.eval u (nephroidStringPolyR 1 1) /
          MvPolynomial.eval u nephroidStringDenomR := by
  obtain ⟨_, hstrDen, _, _, hstr⟩ := nephroidTangent_and_string_real_rational_explicit 1 1
    ⟨hq.1, lt_trans hq.2.1 hq.2.2.1⟩ ⟨lt_trans hq.1 hq.2.1, hq.2.2.1⟩
    (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)
  refine ⟨hstrDen, ?_⟩
  rw [nephroidStringLength_def, planarNorm_nephroidTangent_sub_left hq,
    planarNorm_nephroidTangent_sub_right hq]
  linarith [hstr]

/-- For every pair $t_1, t_2 \in (-\pi/2, \pi/2)$ with $\sin(2(t_1 - t_2)) \ne 0$, some sign
choice `(ε₁, ε₂) ∈ {-1, 1} × {-1, 1}` makes `nephroidStringLength t₁ t₂` match the explicit
rational function `eval u (nephroidStringPolyR ε₁ ε₂) / eval u nephroidStringDenomR`. -/
theorem exists_signs_nephroidStringLength_real_rational {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (ht₂ : t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    ∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∃ ε₂ ∈ ({-1, 1} : Set ℝ),
      let u : Fin 2 → ℝ := ![Real.tan (t₁ / 2), Real.tan (t₂ / 2)]
      MvPolynomial.eval u nephroidStringDenomR ≠ 0 ∧
        nephroidStringLength t₁ t₂ =
          MvPolynomial.eval u (nephroidStringPolyR ε₁ ε₂) /
            MvPolynomial.eval u nephroidStringDenomR := by
  obtain ⟨hsq1, hsq2⟩ := nephroidSignedSeg_sq_eq ht₁ ht₂ hsin
  have hbranch1 : ∃ ε₁ ∈ ({-1, 1} : Set ℝ),
      Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₁) =
        ε₁ * nephroidSignedSeg₁ t₁ t₂ := by
    have hdiff : (Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₁) -
        nephroidSignedSeg₁ t₁ t₂) *
        (Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₁) +
          nephroidSignedSeg₁ t₁ t₂) = 0 := by linarith [hsq1]
    rcases mul_eq_zero.mp hdiff with h | h
    · exact ⟨1, by simp, by linarith⟩
    · exact ⟨-1, by simp, by linarith⟩
  have hbranch2 : ∃ ε₂ ∈ ({-1, 1} : Set ℝ),
      Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₂) =
        ε₂ * nephroidSignedSeg₂ t₁ t₂ := by
    have hdiff : (Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₂) -
        nephroidSignedSeg₂ t₁ t₂) *
        (Dynamics.planarNorm (nephroidTangentPoint t₁ t₂ - nephroidParam t₂) +
          nephroidSignedSeg₂ t₁ t₂) = 0 := by linarith [hsq2]
    rcases mul_eq_zero.mp hdiff with h | h
    · exact ⟨1, by simp, by linarith⟩
    · exact ⟨-1, by simp, by linarith⟩
  rcases hbranch1 with ⟨ε₁, hε₁, hb1⟩; rcases hbranch2 with ⟨ε₂, hε₂, hb2⟩
  obtain ⟨_, hstrDen, _, _, hstr⟩ :=
    nephroidTangent_and_string_real_rational_explicit ε₁ ε₂ ht₁ ht₂ hsin
  refine ⟨ε₁, hε₁, ε₂, hε₂, hstrDen, ?_⟩
  rw [nephroidStringLength_def, hb1, hb2]; linarith [hstr]

/-- Witness check on `nephroidUpperDomain` at `(t₁, t₂) = (-π / 6, π / 6)`. -/
lemma nephroidUpperDomain_pi_div_six_witness :
    ((-Real.pi / 6 : ℝ), (Real.pi / 6 : ℝ)) ∈ nephroidUpperDomain ∧
      0 < nephroidTangentY (-Real.pi / 6) (Real.pi / 6) ∧
      16 / 3 < nephroidStringLength (-Real.pi / 6) (Real.pi / 6) := by
  have hmem : ((-Real.pi / 6 : ℝ), (Real.pi / 6 : ℝ)) ∈ nephroidUpperDomain := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith [Real.pi_pos]
  exact ⟨hmem, nephroidTangentY_pos hmem, nephroidStringLength_gt hmem⟩

end NephroidTangentAndRationality

end Papers.arxiv_2608_07603
