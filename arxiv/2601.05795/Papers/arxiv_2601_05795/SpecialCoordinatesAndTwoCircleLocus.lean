module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kurnosenko, "Apollonius problem in
   terms of oriented circles", arXiv:2601.05795, https://arxiv.org/abs/2601.05795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05795.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Special Coordinates and the Family of Circles Tangent to Two Given Oriented Circles

Common curvature elements of tangent oriented circles, coordinate formulas for circle inversion,
the special Euclidean coordinate system aligning a pair of oriented circles along their common
perpendicular, and the conic center locus and polar parametrization of the one-parameter family
of oriented circles tangent to two given ones, from Alexey Kurnosenko, *"Apollonius problem in
terms of oriented circles"* (`arXiv:2601.05795v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_05795.commonTangentPoint`, `commonTangentSin`, `commonTangentCos`,
  `commonTangentAngle`, `toOrientedCircle_commonTangentPoint`,
  `inter_eq_singleton_commonTangentPoint`: common point and common oriented tangent angle of two
  tangent oriented circles of distinct curvatures, reconstructing both circles as curvature
  elements at their unique point of tangency.
* `Papers.arxiv_2601_05795.invertIn_coeffs`, `invertIn_coeffs_iff`: component vector formula for
  inversion of an oriented circle in another oriented circle.
* `Papers.arxiv_2601_05795.specCircle1`, `specCircle2`, `initCircle1`, `initCircle2`, `specM1`,
  `specM2`, `specM0`, `specS`, `specPerpAngle`, `specRigidMotion`, `inversiveInvariant_specCoor`,
  `inversiveInvariant_commonPerp`, `specRigidMotion_initCircle1`, `specRigidMotion_initCircle2`:
  the special coordinate rigid motion mapping an arbitrary circle of nonzero curvature and any
  second oriented circle to `specCircle1 a₁` and `specCircle2 a₂ s` along their common
  perpendicular.
* `Papers.arxiv_2601_05795.twoCircleEccentricity`, `twoCircleFocalParam`,
  `twoCircle_center_conic_eq`, `twoCircle_center_conic_of_isTangent`,
  `twoCircle_center_of_eq_curvatures`: the focal-conic equation satisfied by centers of circles
  tangent to `specCircle1 a₁` and `specCircle2 a₂ x₂`, together with its degenerate line-pair
  specializations (`Q₁ = 0` and `a₂ = a₁` for distinct circles).
* `Papers.arxiv_2601_05795.locusP0`, `locusP1`, `locusPolarRadius`, `twoCircleLocus`,
  `isTangent_twoCircleLocus`, `twoCircleLocus_center`, `tangentPairPos`, `tangentPairNeg`,
  `isTangent_tangentPairPos`, `isTangent_tangentPairNeg`, `isTangent_returnSpecCoor_iff`: polar
  parametrization of the tangent circle family, explicit curvature-element families in the two
  tangent-pair subcases, and return to the original Euclidean coordinates.

## Source correspondence

* `ApolRE.tex` (`arXiv:2601.05795v1`):
  - Useful Formula 1 (common linear element of two tangent circles): lines 2760–2775.
  - Useful Formula 2 (circle inversion in `(a, b, c, d)` coordinates): lines 2779–2798.
  - Useful Formula 3 (common perpendicular, intersection parameter `s`, special coordinate system
    `\eqref{SpecCoor}`, and canonical pair `\eqref{K1K2new}`): lines 2803–2915.
  - Conic center locus, degenerate cases `Q₁ = 0` and `a₂ = a₁`, polar family `\eqref{Locus}`,
    tangent-pair family `{±l₀, 0, ∓π/2, a₀}`, and return to original coordinates:
    lines 2920–3022.

## Formalization Notes

* **Sign negation in Useful Formula 1 (`ApolRE.tex:2773–2774`, `arXiv:2601.05795v1`)**: The source
  writes `\cos\tau = (a_2 c_1 - a_1 c_2)/(a_2 - a_1)` and
  `\sin\tau = (a_1 b_2 - a_2 b_1)/(a_2 - a_1)` for the common linear element `{x, y, τ}` of two
  tangent oriented circles `C₁, C₂` (`a₁ ≠ a₂`). Under the paper's own curvature-element
  convention `[a, b, c, d] = [k₀, -k₀ x₀ + sin τ₀, -k₀ y₀ - cos τ₀, ...]` (`ApolRE.tex:760–762`),
  solving `bᵢ = -aᵢ x + sin τ` and `cᵢ = -aᵢ y - cos τ` yields the opposite signs
  `cos τ = (a₁ c₂ - a₂ c₁)/(a₂ - a₁)` and `sin τ = (a₂ b₁ - a₁ b₂)/(a₂ - a₁)`
  (`commonTangentCos`, `commonTangentSin`, `toOrientedCircle_commonTangentPoint`). Negating both
  `cos τ` and `sin τ` shifts `τ` by `π`, giving the tangent direction of the orientation-reversed
  circles `-C₁, -C₂` (`toOrientedCircle_neg_commonTangent_of_neg_trig`: pairing the negated angle
  with `-C₁.a, -C₂.a` produces `-C₁, -C₂`, whereas pairing it with `C₁.a` reflects a proper circle
  across `(x, y)` and reverses a line to `-C₁`).
* **Distinctness in the `a₂ = a₁` degenerate locus**
  (`ApolRE.tex:2976–2977`, `arXiv:2601.05795v1`): Eliminating `a₀` at `a₂ = a₁` yields
  `(a₁ x₂ - 1)² (2 a₁ X - a₁ x₂ + 1)² = 0` (`twoCircle_center_eq_curvatures_mul`). When `C₁ ≠ C₂`
  (`a₁ x₂ - 1 ≠ 0`), this cancels to `(2 a₁ X - a₁ x₂ + 1)² = 0`
  (`twoCircle_center_of_eq_curvatures`), whereas at `a₁ x₂ - 1 = 0` the two given circles coincide
  (`specCircle1_eq_specCircle2_iff`).
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2601_05795

open EuclideanGeometry OrientedCircle

private lemma euclid2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma euclid2_norm_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private lemma arg_sqrt_mul_sin_cos (x y : ℝ) :
    Real.sqrt (y ^ 2 + x ^ 2) * Real.sin (Complex.arg ⟨x, y⟩) = y ∧
      Real.sqrt (y ^ 2 + x ^ 2) * Real.cos (Complex.arg ⟨x, y⟩) = x := by
  let z : ℂ := ⟨x, y⟩
  have hz : ‖z‖ = Real.sqrt (y ^ 2 + x ^ 2) := by
    rw [← sq_eq_sq₀ (norm_nonneg z) (Real.sqrt_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      Real.sq_sqrt (by positivity)]
    dsimp [z]
    ring
  have hsin := Complex.norm_mul_sin_arg z
  have hcos := Complex.norm_mul_cos_arg z
  rw [hz] at hsin hcos
  exact ⟨hsin, hcos⟩

private lemma arg_sin_cos_of_unit {x y : ℝ} (h : y ^ 2 + x ^ 2 = 1) :
    Real.sin (Complex.arg ⟨x, y⟩) = y ∧ Real.cos (Complex.arg ⟨x, y⟩) = x := by
  obtain ⟨hs, hc⟩ := arg_sqrt_mul_sin_cos x y
  rw [h, Real.sqrt_one, one_mul] at hs hc
  exact ⟨hs, hc⟩

/-! ### Section 1: Useful Formula 1 — Common Curvature Element of Two Tangent Circles -/

section CommonTangentElement

/-- Common tangency point `((b₁ - b₂)/(a₂ - a₁), (c₁ - c₂)/(a₂ - a₁))` of two tangent oriented
circles with `a₁ ≠ a₂`. -/
def commonTangentPoint (C₁ C₂ : OrientedCircle) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(C₁.b - C₂.b) / (C₂.a - C₁.a), (C₁.c - C₂.c) / (C₂.a - C₁.a)]

theorem commonTangentPoint_def (C₁ C₂ : OrientedCircle) :
    commonTangentPoint C₁ C₂ =
      WithLp.toLp 2 ![(C₁.b - C₂.b) / (C₂.a - C₁.a), (C₁.c - C₂.c) / (C₂.a - C₁.a)] := by rfl

@[simp, grind =]
theorem commonTangentPoint_apply_zero (C₁ C₂ : OrientedCircle) :
    commonTangentPoint C₁ C₂ 0 = (C₁.b - C₂.b) / (C₂.a - C₁.a) := by rfl

@[simp, grind =]
theorem commonTangentPoint_apply_one (C₁ C₂ : OrientedCircle) :
    commonTangentPoint C₁ C₂ 1 = (C₁.c - C₂.c) / (C₂.a - C₁.a) := by rfl

/-- The common tangency point coincides with the similarity center `similarityCenter C₁ C₂`. -/
theorem commonTangentPoint_eq_similarityCenter (C₁ C₂ : OrientedCircle) :
    commonTangentPoint C₁ C₂ = similarityCenter C₁ C₂ := by
  apply euclid2_ext
  · rw [commonTangentPoint_apply_zero, similarityCenter_apply_zero, ← div_neg, neg_sub]
  · rw [commonTangentPoint_apply_one, similarityCenter_apply_one, ← div_neg, neg_sub]

/-- Sine `(a₂ b₁ - a₁ b₂)/(a₂ - a₁)` of the common oriented tangent angle of two tangent circles
with `a₁ ≠ a₂`. -/
def commonTangentSin (C₁ C₂ : OrientedCircle) : ℝ :=
  (C₂.a * C₁.b - C₁.a * C₂.b) / (C₂.a - C₁.a)

theorem commonTangentSin_def (C₁ C₂ : OrientedCircle) :
    commonTangentSin C₁ C₂ = (C₂.a * C₁.b - C₁.a * C₂.b) / (C₂.a - C₁.a) := by rfl

/-- Cosine `(a₁ c₂ - a₂ c₁)/(a₂ - a₁)` of the common oriented tangent angle of two tangent circles
with `a₁ ≠ a₂`. -/
def commonTangentCos (C₁ C₂ : OrientedCircle) : ℝ :=
  (C₁.a * C₂.c - C₂.a * C₁.c) / (C₂.a - C₁.a)

theorem commonTangentCos_def (C₁ C₂ : OrientedCircle) :
    commonTangentCos C₁ C₂ = (C₁.a * C₂.c - C₂.a * C₁.c) / (C₂.a - C₁.a) := by rfl

/-- Canonical common oriented tangent angle `arg(cos τ + i sin τ)` of two tangent circles with
`a₁ ≠ a₂`. -/
def commonTangentAngle (C₁ C₂ : OrientedCircle) : ℝ :=
  Complex.arg ⟨commonTangentCos C₁ C₂, commonTangentSin C₁ C₂⟩

theorem commonTangentAngle_def (C₁ C₂ : OrientedCircle) :
    commonTangentAngle C₁ C₂ = Complex.arg ⟨commonTangentCos C₁ C₂, commonTangentSin C₁ C₂⟩ := by
  rfl

/-- Unit-circle identity `sin² τ + cos² τ = 1` for `commonTangentSin` and `commonTangentCos` when
`IsTangent C₁ C₂` and `C₁.a ≠ C₂.a`. -/
theorem commonTangentSin_sq_add_commonTangentCos_sq {C₁ C₂ : OrientedCircle}
    (hT : IsTangent C₁ C₂) (hne : C₁.a ≠ C₂.a) :
    commonTangentSin C₁ C₂ ^ 2 + commonTangentCos C₁ C₂ ^ 2 = 1 := by
  have hdiff : C₂.a - C₁.a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hn₁ := C₁.norm_eq
  have hn₂ := C₂.norm_eq
  rw [isTangent_iff, inversiveInvariant_def] at hT
  rw [commonTangentSin_def, commonTangentCos_def]
  field_simp [hdiff]
  linear_combination C₂.a ^ 2 * hn₁ + C₁.a ^ 2 * hn₂ + 4 * C₁.a * C₂.a * hT

/-- Sine and cosine of `commonTangentAngle` equal `commonTangentSin` and `commonTangentCos`. -/
theorem sin_cos_commonTangentAngle {C₁ C₂ : OrientedCircle}
    (hT : IsTangent C₁ C₂) (hne : C₁.a ≠ C₂.a) :
    Real.sin (commonTangentAngle C₁ C₂) = commonTangentSin C₁ C₂ ∧
      Real.cos (commonTangentAngle C₁ C₂) = commonTangentCos C₁ C₂ := by
  rw [commonTangentAngle_def]
  exact arg_sin_cos_of_unit (commonTangentSin_sq_add_commonTangentCos_sq hT hne)

private lemma toOrientedCircle_commonTangentPoint_left_aux {C₁ C₂ : OrientedCircle} {τ : ℝ}
    (hT : IsTangent C₁ C₂) (hne : C₁.a ≠ C₂.a)
    (hsin : Real.sin τ = commonTangentSin C₁ C₂)
    (hcos : Real.cos τ = commonTangentCos C₁ C₂) :
    (CurvatureElement.mk (commonTangentPoint C₁ C₂) τ C₁.a).toOrientedCircle = C₁ := by
  have hdiff : C₂.a - C₁.a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hn₁ := C₁.norm_eq
  have hn₂ := C₂.norm_eq
  rw [isTangent_iff, inversiveInvariant_def] at hT
  rw [commonTangentSin_def] at hsin
  rw [commonTangentCos_def] at hcos
  apply ext_coeffs
  · simp
  · rw [CurvatureElement.toOrientedCircle_b, commonTangentPoint_apply_zero, hsin]
    dsimp
    field_simp [hdiff]
    ring
  · rw [CurvatureElement.toOrientedCircle_c, commonTangentPoint_apply_one, hcos]
    dsimp
    field_simp [hdiff]
    ring
  · rw [CurvatureElement.toOrientedCircle_d, commonTangentPoint_apply_zero,
      commonTangentPoint_apply_one, hsin, hcos]
    dsimp
    field_simp [hdiff]
    linear_combination (C₁.a - 2 * C₂.a) * hn₁ - C₁.a * hn₂ - 4 * C₂.a * hT

/-- Any angle `τ` with `sin τ = commonTangentSin C₁ C₂` and `cos τ = commonTangentCos C₁ C₂`
reconstructs both `C₁` and `C₂` from the common base point `commonTangentPoint C₁ C₂`. -/
theorem toOrientedCircle_commonTangentPoint {C₁ C₂ : OrientedCircle} {τ : ℝ}
    (hT : IsTangent C₁ C₂) (hne : C₁.a ≠ C₂.a)
    (hsin : Real.sin τ = commonTangentSin C₁ C₂)
    (hcos : Real.cos τ = commonTangentCos C₁ C₂) :
    (CurvatureElement.mk (commonTangentPoint C₁ C₂) τ C₁.a).toOrientedCircle = C₁ ∧
      (CurvatureElement.mk (commonTangentPoint C₁ C₂) τ C₂.a).toOrientedCircle = C₂ := by
  refine ⟨toOrientedCircle_commonTangentPoint_left_aux hT hne hsin hcos, ?_⟩
  have hd12 : C₁.a - C₂.a ≠ 0 := sub_ne_zero.mpr hne
  have hd21 : C₂.a - C₁.a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hswap_pt : commonTangentPoint C₂ C₁ = commonTangentPoint C₁ C₂ := by
    apply euclid2_ext
    · rw [commonTangentPoint_apply_zero, commonTangentPoint_apply_zero]
      field_simp [hd12, hd21]; ring
    · rw [commonTangentPoint_apply_one, commonTangentPoint_apply_one]
      field_simp [hd12, hd21]; ring
  have hsin' : Real.sin τ = commonTangentSin C₂ C₁ := by
    rw [hsin, commonTangentSin_def, commonTangentSin_def]
    field_simp [hd12, hd21]; ring
  have hcos' : Real.cos τ = commonTangentCos C₂ C₁ := by
    rw [hcos, commonTangentCos_def, commonTangentCos_def]
    field_simp [hd12, hd21]; ring
  rw [← hswap_pt]
  exact toOrientedCircle_commonTangentPoint_left_aux
    ((isTangent_comm C₁ C₂).mp hT) hne.symm hsin' hcos'

/-- Specialization of `toOrientedCircle_commonTangentPoint` to `commonTangentAngle C₁ C₂`. -/
theorem toOrientedCircle_commonTangentAngle {C₁ C₂ : OrientedCircle}
    (hT : IsTangent C₁ C₂) (hne : C₁.a ≠ C₂.a) :
    (CurvatureElement.mk (commonTangentPoint C₁ C₂)
        (commonTangentAngle C₁ C₂) C₁.a).toOrientedCircle = C₁ ∧
      (CurvatureElement.mk (commonTangentPoint C₁ C₂)
        (commonTangentAngle C₁ C₂) C₂.a).toOrientedCircle = C₂ := by
  obtain ⟨hsin, hcos⟩ := sin_cos_commonTangentAngle hT hne
  exact toOrientedCircle_commonTangentPoint hT hne hsin hcos

/-- When `IsTangent C₁ C₂` and `C₁.a ≠ C₂.a`, `commonTangentPoint C₁ C₂` lies on both circles. -/
theorem commonTangentPoint_mem_inter {C₁ C₂ : OrientedCircle}
    (hT : IsTangent C₁ C₂) (hne : C₁.a ≠ C₂.a) :
    commonTangentPoint C₁ C₂ ∈ (C₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩ C₂ := by
  obtain ⟨h₁, h₂⟩ := toOrientedCircle_commonTangentAngle hT hne
  have hb₁ := CurvatureElement.base_mem_toOrientedCircle
    ⟨commonTangentPoint C₁ C₂, commonTangentAngle C₁ C₂, C₁.a⟩
  have hb₂ := CurvatureElement.base_mem_toOrientedCircle
    ⟨commonTangentPoint C₁ C₂, commonTangentAngle C₁ C₂, C₂.a⟩
  rw [h₁] at hb₁
  rw [h₂] at hb₂
  exact ⟨mem_coe_iff.mpr hb₁, mem_coe_iff.mpr hb₂⟩

/-- Two tangent oriented circles of distinct curvatures intersect purely at
`commonTangentPoint C₁ C₂`. -/
theorem inter_eq_singleton_commonTangentPoint {C₁ C₂ : OrientedCircle}
    (hT : IsTangent C₁ C₂) (hne : C₁.a ≠ C₂.a) :
    (C₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩ C₂ = {commonTangentPoint C₁ C₂} := by
  ext q
  simp only [Set.mem_inter_iff, mem_coe_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq₁, hq₂⟩
    obtain ⟨h₁, h₂⟩ := toOrientedCircle_commonTangentAngle hT hne
    rw [← h₁, mem_iff_eval_eq_zero, CurvatureElement.toOrientedCircle_eval] at hq₁
    rw [← h₂, mem_iff_eval_eq_zero, CurvatureElement.toOrientedCircle_eval] at hq₂
    dsimp at hq₁ hq₂
    have hsub : (C₁.a - C₂.a) * dist q (commonTangentPoint C₁ C₂) ^ 2 = 0 := by
      linarith
    have hdist_sq : dist q (commonTangentPoint C₁ C₂) ^ 2 = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hdist_sq)
  · rintro rfl
    have hm := commonTangentPoint_mem_inter hT hne
    exact ⟨mem_coe_iff.mp hm.1, mem_coe_iff.mp hm.2⟩

/-- Using the negated sine and cosine formulas from the source text shifts the tangent angle by
`π` and therefore reconstructs the reversed circles `-C₁` and `-C₂` with negated curvatures. -/
theorem toOrientedCircle_neg_commonTangent_of_neg_trig {C₁ C₂ : OrientedCircle} {τ' : ℝ}
    (hT : IsTangent C₁ C₂) (hne : C₁.a ≠ C₂.a)
    (hsin : Real.sin τ' = -commonTangentSin C₁ C₂)
    (hcos : Real.cos τ' = -commonTangentCos C₁ C₂) :
    (CurvatureElement.mk (commonTangentPoint C₁ C₂) τ' (-C₁.a)).toOrientedCircle = -C₁ ∧
      (CurvatureElement.mk (commonTangentPoint C₁ C₂) τ' (-C₂.a)).toOrientedCircle = -C₂ := by
  have hsin_pi : Real.sin (τ' + π) = commonTangentSin C₁ C₂ := by
    rw [Real.sin_add_pi, hsin, neg_neg]
  have hcos_pi : Real.cos (τ' + π) = commonTangentCos C₁ C₂ := by
    rw [Real.cos_add_pi, hcos, neg_neg]
  obtain ⟨h₁, h₂⟩ := toOrientedCircle_commonTangentPoint hT hne hsin_pi hcos_pi
  have hrev₁ := CurvatureElement.reverse_toOrientedCircle
    ⟨commonTangentPoint C₁ C₂, τ' + π, C₁.a⟩
  have hrev₂ := CurvatureElement.reverse_toOrientedCircle
    ⟨commonTangentPoint C₁ C₂, τ' + π, C₂.a⟩
  rw [h₁] at hrev₁
  rw [h₂] at hrev₂
  rw [CurvatureElement.reverse_def] at hrev₁ hrev₂
  have hper (p : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
      (CurvatureElement.mk p (τ' + π + π) a).toOrientedCircle =
        (CurvatureElement.mk p τ' a).toOrientedCircle := by
    apply ext_coeffs <;> simp [Real.sin_add_pi, Real.cos_add_pi]
  rw [hper] at hrev₁
  rw [hper] at hrev₂
  exact ⟨hrev₁, hrev₂⟩

end CommonTangentElement

/-! ### Section 2: Useful Formula 2 — Circle Inversion in Component Form -/

section InversionFormula

/-- Component vector formula
`[a₂, b₂, c₂, d₂]ᵀ = 2(1 - 2 Q*)[a*, b*, c*, d*]ᵀ - [a₁, b₁, c₁, d₁]ᵀ` for inversion of `C₁` in
`Cstar`. -/
theorem invertIn_coeffs (Cstar C₁ : OrientedCircle) :
    (invertIn Cstar C₁).a = 2 * (1 - 2 * inversiveInvariant C₁ Cstar) * Cstar.a - C₁.a ∧
      (invertIn Cstar C₁).b = 2 * (1 - 2 * inversiveInvariant C₁ Cstar) * Cstar.b - C₁.b ∧
      (invertIn Cstar C₁).c = 2 * (1 - 2 * inversiveInvariant C₁ Cstar) * Cstar.c - C₁.c ∧
      (invertIn Cstar C₁).d = 2 * (1 - 2 * inversiveInvariant C₁ Cstar) * Cstar.d - C₁.d :=
  ⟨invertIn_a Cstar C₁, invertIn_b Cstar C₁, invertIn_c Cstar C₁, invertIn_d Cstar C₁⟩

/-- Equivalence between `C₂ = invertIn Cstar C₁` and the four component inversion formulas. -/
theorem invertIn_coeffs_iff (Cstar C₁ C₂ : OrientedCircle) :
    C₂ = invertIn Cstar C₁ ↔
      C₂.a = 2 * (1 - 2 * inversiveInvariant C₁ Cstar) * Cstar.a - C₁.a ∧
        C₂.b = 2 * (1 - 2 * inversiveInvariant C₁ Cstar) * Cstar.b - C₁.b ∧
        C₂.c = 2 * (1 - 2 * inversiveInvariant C₁ Cstar) * Cstar.c - C₁.c ∧
        C₂.d = 2 * (1 - 2 * inversiveInvariant C₁ Cstar) * Cstar.d - C₁.d := by
  constructor
  · rintro rfl
    exact invertIn_coeffs Cstar C₁
  · rintro ⟨ha, hb, hc, hd⟩
    exact ext_coeffs (ha.trans (invertIn_a Cstar C₁).symm)
      (hb.trans (invertIn_b Cstar C₁).symm)
      (hc.trans (invertIn_c Cstar C₁).symm)
      (hd.trans (invertIn_d Cstar C₁).symm)

end InversionFormula

/-! ### Section 3: Useful Formula 3 — Special Coordinate System -/

section SpecialCoordinates

/-- First canonical circle `{0, -a₁⁻¹, 0, a₁}` centered at the origin in special coordinates. -/
def specCircle1 (a₁ : ℝ) : OrientedCircle :=
  (CurvatureElement.mk (WithLp.toLp 2 ![0, -a₁⁻¹]) 0 a₁).toOrientedCircle

theorem specCircle1_def (a₁ : ℝ) :
    specCircle1 a₁ =
      (CurvatureElement.mk (WithLp.toLp 2 ![0, -a₁⁻¹]) 0 a₁).toOrientedCircle := by rfl

@[simp, grind =]
theorem specCircle1_a (a₁ : ℝ) : (specCircle1 a₁).a = a₁ := by
  rw [specCircle1_def, CurvatureElement.toOrientedCircle_a]

@[simp, grind =]
theorem specCircle1_b (a₁ : ℝ) : (specCircle1 a₁).b = 0 := by
  rw [specCircle1_def, CurvatureElement.toOrientedCircle_b]
  simp

theorem specCircle1_c {a₁ : ℝ} (ha₁ : a₁ ≠ 0) : (specCircle1 a₁).c = 0 := by
  rw [specCircle1_def, CurvatureElement.toOrientedCircle_c]
  simp [ha₁]

theorem specCircle1_d {a₁ : ℝ} (ha₁ : a₁ ≠ 0) : (specCircle1 a₁).d = -a₁⁻¹ := by
  rw [specCircle1_def, CurvatureElement.toOrientedCircle_d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_zero, Real.cos_zero]
  field_simp [ha₁]
  ring

theorem specCircle1_center {a₁ : ℝ} (ha₁ : a₁ ≠ 0) : (specCircle1 a₁).center = 0 := by
  apply euclid2_ext
  · rw [center_apply_zero, specCircle1_b]; simp
  · rw [center_apply_one, specCircle1_c ha₁]; simp

/-- Second canonical circle `{x₂, 0, π / 2, a₂}` orthogonal to the abscissa axis in special
coordinates. -/
def specCircle2 (a₂ x₂ : ℝ) : OrientedCircle :=
  (CurvatureElement.mk (WithLp.toLp 2 ![x₂, 0]) (π / 2) a₂).toOrientedCircle

theorem specCircle2_def (a₂ x₂ : ℝ) :
    specCircle2 a₂ x₂ =
      (CurvatureElement.mk (WithLp.toLp 2 ![x₂, 0]) (π / 2) a₂).toOrientedCircle := by rfl

@[simp, grind =]
theorem specCircle2_a (a₂ x₂ : ℝ) : (specCircle2 a₂ x₂).a = a₂ := by
  rw [specCircle2_def, CurvatureElement.toOrientedCircle_a]

@[simp, grind =]
theorem specCircle2_b (a₂ x₂ : ℝ) : (specCircle2 a₂ x₂).b = 1 - a₂ * x₂ := by
  rw [specCircle2_def, CurvatureElement.toOrientedCircle_b]
  simp
  ring

@[simp, grind =]
theorem specCircle2_c (a₂ x₂ : ℝ) : (specCircle2 a₂ x₂).c = 0 := by
  rw [specCircle2_def, CurvatureElement.toOrientedCircle_c]
  simp

@[simp, grind =]
theorem specCircle2_d (a₂ x₂ : ℝ) : (specCircle2 a₂ x₂).d = a₂ * x₂ ^ 2 - 2 * x₂ := by
  rw [specCircle2_def, CurvatureElement.toOrientedCircle_d]
  simp

theorem specCircle2_center {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (x₂ : ℝ) :
    (specCircle2 a₂ x₂).center = WithLp.toLp 2 ![x₂ - a₂⁻¹, 0] := by
  apply euclid2_ext
  · rw [center_apply_zero, specCircle2_a, specCircle2_b]
    change -((1 - a₂ * x₂) / a₂) = x₂ - a₂⁻¹
    field_simp [ha₂]
    ring
  · rw [center_apply_one, specCircle2_c]
    simp

/-- Inversive invariant `Q₁₂ = (a₁ x₂ - 1)(a₁ a₂ x₂ + a₂ - 2 a₁)/(4 a₁)` of the canonical pair
`specCircle1 a₁` and `specCircle2 a₂ x₂`. -/
theorem inversiveInvariant_specCoor {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (a₂ x₂ : ℝ) :
    inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) =
      (a₁ * x₂ - 1) * (a₁ * a₂ * x₂ + a₂ - 2 * a₁) / (4 * a₁) := by
  rw [inversiveInvariant_def, specCircle1_a, specCircle1_b, specCircle1_c ha₁, specCircle1_d ha₁,
    specCircle2_a, specCircle2_b, specCircle2_c, specCircle2_d]
  field_simp [ha₁]
  ring

/-- First circle `{f₁, g₁ - 1/a₁, 0, a₁}` in the original Euclidean coordinate system. -/
def initCircle1 (f₁ g₁ a₁ : ℝ) : OrientedCircle :=
  (CurvatureElement.mk (WithLp.toLp 2 ![f₁, g₁ - 1 / a₁]) 0 a₁).toOrientedCircle

theorem initCircle1_def (f₁ g₁ a₁ : ℝ) :
    initCircle1 f₁ g₁ a₁ =
      (CurvatureElement.mk (WithLp.toLp 2 ![f₁, g₁ - 1 / a₁]) 0 a₁).toOrientedCircle := by rfl

@[simp, grind =]
theorem initCircle1_a (f₁ g₁ a₁ : ℝ) : (initCircle1 f₁ g₁ a₁).a = a₁ := by
  rw [initCircle1_def, CurvatureElement.toOrientedCircle_a]

@[simp, grind =]
theorem initCircle1_b (f₁ g₁ a₁ : ℝ) : (initCircle1 f₁ g₁ a₁).b = -a₁ * f₁ := by
  rw [initCircle1_def, CurvatureElement.toOrientedCircle_b]
  simp

theorem initCircle1_c (f₁ g₁ : ℝ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0) :
    (initCircle1 f₁ g₁ a₁).c = -a₁ * g₁ := by
  rw [initCircle1_def, CurvatureElement.toOrientedCircle_c]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_zero]
  field_simp [ha₁]
  ring

theorem initCircle1_d (f₁ g₁ : ℝ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0) :
    (initCircle1 f₁ g₁ a₁).d = a₁ * (f₁ ^ 2 + g₁ ^ 2) - a₁⁻¹ := by
  rw [initCircle1_def, CurvatureElement.toOrientedCircle_d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_zero, Real.cos_zero]
  field_simp [ha₁]
  ring

theorem initCircle1_center (f₁ g₁ : ℝ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0) :
    (initCircle1 f₁ g₁ a₁).center = WithLp.toLp 2 ![f₁, g₁] := by
  apply euclid2_ext
  · rw [center_apply_zero, initCircle1_a, initCircle1_b]
    change -(-a₁ * f₁ / a₁) = f₁
    field_simp [ha₁]
  · rw [center_apply_one, initCircle1_a, initCircle1_c f₁ g₁ ha₁]
    change -(-a₁ * g₁ / a₁) = g₁
    field_simp [ha₁]

/-- Second circle `{-l₂ sin lam₂, l₂ cos lam₂, lam₂, a₂}` in the original Euclidean coordinate
system. -/
def initCircle2 (l₂ lam₂ a₂ : ℝ) : OrientedCircle :=
  (CurvatureElement.mk
    (WithLp.toLp 2 ![-l₂ * Real.sin lam₂, l₂ * Real.cos lam₂]) lam₂ a₂).toOrientedCircle

theorem initCircle2_def (l₂ lam₂ a₂ : ℝ) :
    initCircle2 l₂ lam₂ a₂ =
      (CurvatureElement.mk
        (WithLp.toLp 2 ![-l₂ * Real.sin lam₂, l₂ * Real.cos lam₂]) lam₂ a₂).toOrientedCircle := by
  rfl

@[simp, grind =]
theorem initCircle2_a (l₂ lam₂ a₂ : ℝ) : (initCircle2 l₂ lam₂ a₂).a = a₂ := by
  rw [initCircle2_def, CurvatureElement.toOrientedCircle_a]

@[simp, grind =]
theorem initCircle2_b (l₂ lam₂ a₂ : ℝ) :
    (initCircle2 l₂ lam₂ a₂).b = (a₂ * l₂ + 1) * Real.sin lam₂ := by
  rw [initCircle2_def, CurvatureElement.toOrientedCircle_b]
  simp
  ring

@[simp, grind =]
theorem initCircle2_c (l₂ lam₂ a₂ : ℝ) :
    (initCircle2 l₂ lam₂ a₂).c = -(a₂ * l₂ + 1) * Real.cos lam₂ := by
  rw [initCircle2_def, CurvatureElement.toOrientedCircle_c]
  simp
  ring

@[simp, grind =]
theorem initCircle2_d (l₂ lam₂ a₂ : ℝ) :
    (initCircle2 l₂ lam₂ a₂).d = l₂ * (a₂ * l₂ + 2) := by
  rw [initCircle2_def, CurvatureElement.toOrientedCircle_d]
  dsimp
  linear_combination (a₂ * l₂ ^ 2 + 2 * l₂) * Real.sin_sq_add_cos_sq lam₂

/-- Auxiliary ordinate direction component `m₁ = a₂ g₁ - (a₂ l₂ + 1) cos lam₂` of the common
perpendicular. -/
def specM1 (g₁ a₂ l₂ lam₂ : ℝ) : ℝ :=
  a₂ * g₁ - (a₂ * l₂ + 1) * Real.cos lam₂

theorem specM1_def (g₁ a₂ l₂ lam₂ : ℝ) :
    specM1 g₁ a₂ l₂ lam₂ = a₂ * g₁ - (a₂ * l₂ + 1) * Real.cos lam₂ := by rfl

/-- Auxiliary abscissa direction component `m₂ = a₂ f₁ + (a₂ l₂ + 1) sin lam₂` of the common
perpendicular. -/
def specM2 (f₁ a₂ l₂ lam₂ : ℝ) : ℝ :=
  a₂ * f₁ + (a₂ * l₂ + 1) * Real.sin lam₂

theorem specM2_def (f₁ a₂ l₂ lam₂ : ℝ) :
    specM2 f₁ a₂ l₂ lam₂ = a₂ * f₁ + (a₂ * l₂ + 1) * Real.sin lam₂ := by rfl

/-- Euclidean norm `m₀ = √(m₁² + m₂²)` of `(m₁, m₂)`. -/
def specM0 (f₁ g₁ a₂ l₂ lam₂ : ℝ) : ℝ :=
  Real.sqrt (specM1 g₁ a₂ l₂ lam₂ ^ 2 + specM2 f₁ a₂ l₂ lam₂ ^ 2)

theorem specM0_def (f₁ g₁ a₂ l₂ lam₂ : ℝ) :
    specM0 f₁ g₁ a₂ l₂ lam₂ = Real.sqrt (specM1 g₁ a₂ l₂ lam₂ ^ 2 + specM2 f₁ a₂ l₂ lam₂ ^ 2) :=
  by rfl

/-- Intersection parameter `s` along the common perpendicular from `(f₁, g₁)` to `initCircle2`,
regular across `a₂ = 0`. -/
def specS (f₁ g₁ a₂ l₂ lam₂ : ℝ) : ℝ :=
  (a₂ * (f₁ ^ 2 + g₁ ^ 2 - l₂ ^ 2) -
      2 * (f₁ * specM2 f₁ a₂ l₂ lam₂ + g₁ * specM1 g₁ a₂ l₂ lam₂ + l₂)) /
    (1 + specM0 f₁ g₁ a₂ l₂ lam₂)

theorem specS_def (f₁ g₁ a₂ l₂ lam₂ : ℝ) :
    specS f₁ g₁ a₂ l₂ lam₂ =
      (a₂ * (f₁ ^ 2 + g₁ ^ 2 - l₂ ^ 2) -
          2 * (f₁ * specM2 f₁ a₂ l₂ lam₂ + g₁ * specM1 g₁ a₂ l₂ lam₂ + l₂)) /
        (1 + specM0 f₁ g₁ a₂ l₂ lam₂) := by rfl

/-- Canonical angle `μ = arg(m₂ + i m₁)` of the common perpendicular. -/
def specPerpAngle (f₁ g₁ a₂ l₂ lam₂ : ℝ) : ℝ :=
  Complex.arg ⟨specM2 f₁ a₂ l₂ lam₂, specM1 g₁ a₂ l₂ lam₂⟩

theorem specPerpAngle_def (f₁ g₁ a₂ l₂ lam₂ : ℝ) :
    specPerpAngle f₁ g₁ a₂ l₂ lam₂ = Complex.arg ⟨specM2 f₁ a₂ l₂ lam₂, specM1 g₁ a₂ l₂ lam₂⟩ :=
  by rfl

/-- Direct rigid motion sending original coordinates `(x, y)` to special coordinates
`x' + i y' = ((x - f₁) + i(y - g₁)) e^{-i μ}`. -/
def specRigidMotion (f₁ g₁ μ : ℝ) (C : OrientedCircle) : OrientedCircle :=
  rigidMotion (-(planarRot (-μ) (WithLp.toLp 2 ![f₁, g₁]))) (-μ) C

theorem specRigidMotion_def (f₁ g₁ μ : ℝ) (C : OrientedCircle) :
    specRigidMotion f₁ g₁ μ C =
      rigidMotion (-(planarRot (-μ) (WithLp.toLp 2 ![f₁, g₁]))) (-μ) C := by rfl

/-- `specRigidMotion f₁ g₁ μ` and `rigidMotion ![f₁, g₁] μ` are mutually inverse on
`OrientedCircle`. -/
theorem rigidMotion_specRigidMotion (f₁ g₁ μ : ℝ) (C : OrientedCircle) :
    rigidMotion (WithLp.toLp 2 ![f₁, g₁]) μ (specRigidMotion f₁ g₁ μ C) = C := by
  rw [specRigidMotion_def, rigidMotion_rigidMotion, map_neg, planarRot_neg,
    LinearIsometryEquiv.apply_symm_apply, add_neg_cancel, neg_add_cancel, rigidMotion_zero_zero]

theorem specRigidMotion_rigidMotion (f₁ g₁ μ : ℝ) (C : OrientedCircle) :
    specRigidMotion f₁ g₁ μ (rigidMotion (WithLp.toLp 2 ![f₁, g₁]) μ C) = C := by
  rw [specRigidMotion_def, rigidMotion_rigidMotion, neg_add_cancel, add_neg_cancel,
    rigidMotion_zero_zero]

/-- Coordinate action of `specRigidMotion`: evaluating the transformed circle on
`planarRot (-μ) (p - ![f₁, g₁])` equals evaluating `C` on `p`. -/
theorem eval_specRigidMotion_apply (f₁ g₁ μ : ℝ) (C : OrientedCircle)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (specRigidMotion f₁ g₁ μ C).eval (planarRot (-μ) (p - WithLp.toLp 2 ![f₁, g₁])) =
      C.eval p := by
  rw [specRigidMotion_def]
  have hp : planarRot (-μ) (p - WithLp.toLp 2 ![f₁, g₁]) =
      -(planarRot (-μ) (WithLp.toLp 2 ![f₁, g₁])) + planarRot (-μ) p := by
    rw [map_sub, sub_eq_neg_add]
  rw [hp, eval_rigidMotion_apply]

theorem specM0_nonneg (f₁ g₁ a₂ l₂ lam₂ : ℝ) : 0 ≤ specM0 f₁ g₁ a₂ l₂ lam₂ := by
  rw [specM0_def]; exact Real.sqrt_nonneg _

theorem one_add_specM0_pos (f₁ g₁ a₂ l₂ lam₂ : ℝ) : 0 < 1 + specM0 f₁ g₁ a₂ l₂ lam₂ := by
  linarith [specM0_nonneg f₁ g₁ a₂ l₂ lam₂]

theorem specM0_sq (f₁ g₁ a₂ l₂ lam₂ : ℝ) :
    specM0 f₁ g₁ a₂ l₂ lam₂ ^ 2 = specM1 g₁ a₂ l₂ lam₂ ^ 2 + specM2 f₁ a₂ l₂ lam₂ ^ 2 := by
  rw [specM0_def, Real.sq_sqrt (by positivity)]

theorem specM0_eq_zero_iff (f₁ g₁ a₂ l₂ lam₂ : ℝ) :
    specM0 f₁ g₁ a₂ l₂ lam₂ = 0 ↔ specM1 g₁ a₂ l₂ lam₂ = 0 ∧ specM2 f₁ a₂ l₂ lam₂ = 0 := by
  constructor
  · intro h
    have hsq := specM0_sq f₁ g₁ a₂ l₂ lam₂
    rw [h, sq, mul_zero] at hsq
    exact ⟨by nlinarith [sq_nonneg (specM1 g₁ a₂ l₂ lam₂), sq_nonneg (specM2 f₁ a₂ l₂ lam₂)],
      by nlinarith [sq_nonneg (specM1 g₁ a₂ l₂ lam₂), sq_nonneg (specM2 f₁ a₂ l₂ lam₂)]⟩
  · rintro ⟨h1, h2⟩
    rw [specM0_def, h1, h2]; simp

private lemma eval_initCircle2_center1 (f₁ g₁ a₂ l₂ lam₂ : ℝ) :
    (initCircle2 l₂ lam₂ a₂).eval (WithLp.toLp 2 ![f₁, g₁]) =
      -(a₂ * (f₁ ^ 2 + g₁ ^ 2 - l₂ ^ 2) -
          2 * (f₁ * specM2 f₁ a₂ l₂ lam₂ + g₁ * specM1 g₁ a₂ l₂ lam₂ + l₂)) := by
  rw [eval_def, euclid2_norm_sq, initCircle2_a, initCircle2_b, initCircle2_c, initCircle2_d,
    specM1_def, specM2_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Algebraic identity `a₂ s = 1 - m₀`, valid for all `a₂` (including `a₂ = 0`). -/
theorem mul_specS_eq (f₁ g₁ a₂ l₂ lam₂ : ℝ) :
    a₂ * specS f₁ g₁ a₂ l₂ lam₂ = 1 - specM0 f₁ g₁ a₂ l₂ lam₂ := by
  have hpos : 1 + specM0 f₁ g₁ a₂ l₂ lam₂ ≠ 0 := (one_add_specM0_pos f₁ g₁ a₂ l₂ lam₂).ne'
  have hm0_sq := specM0_sq f₁ g₁ a₂ l₂ lam₂
  rw [specS_def]
  field_simp [hpos]
  rw [specM1_def, specM2_def] at hm0_sq ⊢
  linear_combination hm0_sq + (a₂ * l₂ + 1) ^ 2 * Real.sin_sq_add_cos_sq lam₂

/-- When `a₂ ≠ 0`, `s = (1 - m₀) / a₂`. -/
theorem specS_eq_of_ne_zero (f₁ g₁ : ℝ) {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (l₂ lam₂ : ℝ) :
    specS f₁ g₁ a₂ l₂ lam₂ = (1 - specM0 f₁ g₁ a₂ l₂ lam₂) / a₂ := by
  rw [eq_div_iff ha₂, mul_comm]
  exact mul_specS_eq f₁ g₁ a₂ l₂ lam₂

/-- Unconditional angle relation `m₀ sin μ = m₁ ∧ m₀ cos μ = m₂` for `μ = specPerpAngle`, valid
both in the generic case `m₀ ≠ 0` and in the concentric case `m₀ = 0`. -/
theorem specM0_mul_sin_cos_specPerpAngle (f₁ g₁ a₂ l₂ lam₂ : ℝ) :
    specM0 f₁ g₁ a₂ l₂ lam₂ * Real.sin (specPerpAngle f₁ g₁ a₂ l₂ lam₂) =
        specM1 g₁ a₂ l₂ lam₂ ∧
      specM0 f₁ g₁ a₂ l₂ lam₂ * Real.cos (specPerpAngle f₁ g₁ a₂ l₂ lam₂) =
        specM2 f₁ a₂ l₂ lam₂ := by
  rw [specM0_def, specPerpAngle_def]
  exact arg_sqrt_mul_sin_cos (specM2 f₁ a₂ l₂ lam₂) (specM1 g₁ a₂ l₂ lam₂)

/-- When `m₀ ≠ 0`, `sin (specPerpAngle) = m₁ / m₀` and `cos (specPerpAngle) = m₂ / m₀`. -/
theorem sin_cos_specPerpAngle_of_ne_zero {f₁ g₁ a₂ l₂ lam₂ : ℝ}
    (hm₀ : specM0 f₁ g₁ a₂ l₂ lam₂ ≠ 0) :
    Real.sin (specPerpAngle f₁ g₁ a₂ l₂ lam₂) = specM1 g₁ a₂ l₂ lam₂ / specM0 f₁ g₁ a₂ l₂ lam₂ ∧
      Real.cos (specPerpAngle f₁ g₁ a₂ l₂ lam₂) =
        specM2 f₁ a₂ l₂ lam₂ / specM0 f₁ g₁ a₂ l₂ lam₂ := by
  obtain ⟨hs, hc⟩ := specM0_mul_sin_cos_specPerpAngle f₁ g₁ a₂ l₂ lam₂
  exact ⟨(eq_div_iff hm₀).mpr (by linarith), (eq_div_iff hm₀).mpr (by linarith)⟩

/-- Common-perpendicular orthogonality `Q(K_⊥, C₁) = 1/2 ∧ Q(K_⊥, C₂) = 1/2` for any angle `μ`
satisfying `m₀ sin μ = m₁` and `m₀ cos μ = m₂` (hence for `sin μ = m₁/m₀, cos μ = m₂/m₀` when
`m₀ ≠ 0`, and for arbitrary `μ` when `m₀ = 0`). -/
theorem inversiveInvariant_commonPerp {f₁ g₁ a₁ a₂ l₂ lam₂ μ : ℝ} (ha₁ : a₁ ≠ 0)
    (hμ₁ : specM0 f₁ g₁ a₂ l₂ lam₂ * Real.sin μ = specM1 g₁ a₂ l₂ lam₂)
    (hμ₂ : specM0 f₁ g₁ a₂ l₂ lam₂ * Real.cos μ = specM2 f₁ a₂ l₂ lam₂) :
    let Cperp := ofLinePointAngle (WithLp.toLp 2 ![f₁, g₁]) μ
    inversiveInvariant Cperp (initCircle1 f₁ g₁ a₁) = 1 / 2 ∧
      inversiveInvariant Cperp (initCircle2 l₂ lam₂ a₂) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [inversiveInvariant_def, ofLinePointAngle_a, ofLinePointAngle_b, ofLinePointAngle_c,
      ofLinePointAngle_d, initCircle1_a, initCircle1_b, initCircle1_c f₁ g₁ ha₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [inversiveInvariant_def, ofLinePointAngle_a, ofLinePointAngle_b, ofLinePointAngle_c,
      ofLinePointAngle_d, initCircle2_a, initCircle2_b, initCircle2_c]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcross : specM2 f₁ a₂ l₂ lam₂ * Real.sin μ - specM1 g₁ a₂ l₂ lam₂ * Real.cos μ = 0 := by
      rw [← hμ₁, ← hμ₂]; ring
    rw [specM1_def, specM2_def] at hcross
    linarith

/-- Specialization of `inversiveInvariant_commonPerp` when `m₀ ≠ 0` and
`sin μ = m₁ / m₀, cos μ = m₂ / m₀`. -/
theorem inversiveInvariant_commonPerp_of_ne_zero {f₁ g₁ a₁ a₂ l₂ lam₂ μ : ℝ} (ha₁ : a₁ ≠ 0)
    (hm₀ : specM0 f₁ g₁ a₂ l₂ lam₂ ≠ 0)
    (hsin : Real.sin μ = specM1 g₁ a₂ l₂ lam₂ / specM0 f₁ g₁ a₂ l₂ lam₂)
    (hcos : Real.cos μ = specM2 f₁ a₂ l₂ lam₂ / specM0 f₁ g₁ a₂ l₂ lam₂) :
    let Cperp := ofLinePointAngle (WithLp.toLp 2 ![f₁, g₁]) μ
    inversiveInvariant Cperp (initCircle1 f₁ g₁ a₁) = 1 / 2 ∧
      inversiveInvariant Cperp (initCircle2 l₂ lam₂ a₂) = 1 / 2 :=
  inversiveInvariant_commonPerp ha₁
    (by rw [hsin, mul_div_cancel₀ _ hm₀]) (by rw [hcos, mul_div_cancel₀ _ hm₀])

/-- Specialization of `inversiveInvariant_commonPerp` when `m₀ = 0` (concentric case) with an
arbitrary angle `μ`. -/
theorem inversiveInvariant_commonPerp_of_eq_zero {f₁ g₁ a₁ a₂ l₂ lam₂ : ℝ} (ha₁ : a₁ ≠ 0)
    (hm₀ : specM0 f₁ g₁ a₂ l₂ lam₂ = 0) (μ : ℝ) :
    let Cperp := ofLinePointAngle (WithLp.toLp 2 ![f₁, g₁]) μ
    inversiveInvariant Cperp (initCircle1 f₁ g₁ a₁) = 1 / 2 ∧
      inversiveInvariant Cperp (initCircle2 l₂ lam₂ a₂) = 1 / 2 := by
  obtain ⟨hm₁, hm₂⟩ := (specM0_eq_zero_iff f₁ g₁ a₂ l₂ lam₂).mp hm₀
  exact inversiveInvariant_commonPerp ha₁ (by simp [hm₀, hm₁]) (by simp [hm₀, hm₂])

/-- Under `specRigidMotion f₁ g₁ μ`, `initCircle1 f₁ g₁ a₁` transforms to `specCircle1 a₁` for
every angle `μ`. -/
theorem specRigidMotion_initCircle1 (f₁ g₁ : ℝ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (μ : ℝ) :
    specRigidMotion f₁ g₁ μ (initCircle1 f₁ g₁ a₁) = specCircle1 a₁ := by
  rw [specRigidMotion_def]
  apply ext_coeffs
  · simp
  · rw [rigidMotion_b, initCircle1_a, initCircle1_b, initCircle1_c f₁ g₁ ha₁, specCircle1_b]
    simp [planarRot_apply_zero]
    ring
  · rw [rigidMotion_c, initCircle1_a, initCircle1_b, initCircle1_c f₁ g₁ ha₁, specCircle1_c ha₁]
    simp [planarRot_apply_one]
    ring
  · rw [rigidMotion_d, initCircle1_a, initCircle1_b, initCircle1_c f₁ g₁ ha₁,
      initCircle1_d f₁ g₁ ha₁, specCircle1_d ha₁]
    simp only [PiLp.neg_apply, planarRot_apply_zero, planarRot_apply_one, Real.cos_neg,
      Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -a₁ * (f₁ ^ 2 + g₁ ^ 2) * Real.sin_sq_add_cos_sq μ

/-- Under `specRigidMotion f₁ g₁ μ`, `initCircle2 l₂ lam₂ a₂` transforms to
`specCircle2 a₂ (specS f₁ g₁ a₂ l₂ lam₂)` whenever `m₀ sin μ = m₁` and `m₀ cos μ = m₂`. -/
theorem specRigidMotion_initCircle2 {f₁ g₁ a₂ l₂ lam₂ μ : ℝ}
    (hμ₁ : specM0 f₁ g₁ a₂ l₂ lam₂ * Real.sin μ = specM1 g₁ a₂ l₂ lam₂)
    (hμ₂ : specM0 f₁ g₁ a₂ l₂ lam₂ * Real.cos μ = specM2 f₁ a₂ l₂ lam₂) :
    specRigidMotion f₁ g₁ μ (initCircle2 l₂ lam₂ a₂) =
      specCircle2 a₂ (specS f₁ g₁ a₂ l₂ lam₂) := by
  have has := mul_specS_eq f₁ g₁ a₂ l₂ lam₂
  have hdot : specM2 f₁ a₂ l₂ lam₂ * Real.cos μ + specM1 g₁ a₂ l₂ lam₂ * Real.sin μ =
      specM0 f₁ g₁ a₂ l₂ lam₂ := by
    rw [← hμ₁, ← hμ₂]
    linear_combination specM0 f₁ g₁ a₂ l₂ lam₂ * Real.sin_sq_add_cos_sq μ
  have hcross : specM2 f₁ a₂ l₂ lam₂ * Real.sin μ - specM1 g₁ a₂ l₂ lam₂ * Real.cos μ = 0 := by
    rw [← hμ₁, ← hμ₂]; ring
  apply ext_coeffs
  · rw [specRigidMotion_def, rigidMotion_a, initCircle2_a, specCircle2_a]
  · rw [specRigidMotion_def, rigidMotion_b, initCircle2_a, initCircle2_b, initCircle2_c,
      specCircle2_b]
    simp only [PiLp.neg_apply, planarRot_apply_zero, Real.cos_neg, Real.sin_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [specM1_def, specM2_def] at hdot
    linarith
  · rw [specRigidMotion_def, rigidMotion_c, initCircle2_a, initCircle2_b, initCircle2_c,
      specCircle2_c]
    simp only [PiLp.neg_apply, planarRot_apply_one, Real.cos_neg, Real.sin_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [specM1_def, specM2_def] at hcross
    linarith
  · have hlhs : (specRigidMotion f₁ g₁ μ (initCircle2 l₂ lam₂ a₂)).d =
        (initCircle2 l₂ lam₂ a₂).eval (WithLp.toLp 2 ![f₁, g₁]) := by
      have h0 : (specRigidMotion f₁ g₁ μ (initCircle2 l₂ lam₂ a₂)).eval 0 =
          (specRigidMotion f₁ g₁ μ (initCircle2 l₂ lam₂ a₂)).d := by rw [eval_def]; simp
      have hz : planarRot (-μ) (WithLp.toLp 2 ![f₁, g₁] - WithLp.toLp 2 ![f₁, g₁]) = 0 := by
        rw [sub_self, map_zero]
      rw [← h0, ← hz, eval_specRigidMotion_apply]
    rw [hlhs, eval_initCircle2_center1, specCircle2_d]
    have hpos : 1 + specM0 f₁ g₁ a₂ l₂ lam₂ ≠ 0 := (one_add_specM0_pos f₁ g₁ a₂ l₂ lam₂).ne'
    have hnum : -(a₂ * (f₁ ^ 2 + g₁ ^ 2 - l₂ ^ 2) -
        2 * (f₁ * specM2 f₁ a₂ l₂ lam₂ + g₁ * specM1 g₁ a₂ l₂ lam₂ + l₂)) =
        -specS f₁ g₁ a₂ l₂ lam₂ * (1 + specM0 f₁ g₁ a₂ l₂ lam₂) := by
      rw [specS_def]
      field_simp [hpos]
    rw [hnum]
    linear_combination -specS f₁ g₁ a₂ l₂ lam₂ * has

/-- At `s = specS`, the point `(f₁ + s cos μ, g₁ + s sin μ)` lies on `initCircle2` with oriented
tangent angle `μ + π / 2` (generating `initCircle2` as a curvature element). -/
theorem toOrientedCircle_specPoint_initCircle2 {f₁ g₁ a₂ l₂ lam₂ μ : ℝ}
    (hμ₁ : specM0 f₁ g₁ a₂ l₂ lam₂ * Real.sin μ = specM1 g₁ a₂ l₂ lam₂)
    (hμ₂ : specM0 f₁ g₁ a₂ l₂ lam₂ * Real.cos μ = specM2 f₁ a₂ l₂ lam₂) :
    (CurvatureElement.mk
        (WithLp.toLp 2
          ![f₁ + specS f₁ g₁ a₂ l₂ lam₂ * Real.cos μ,
            g₁ + specS f₁ g₁ a₂ l₂ lam₂ * Real.sin μ])
        (μ + π / 2) a₂).toOrientedCircle = initCircle2 l₂ lam₂ a₂ := by
  have htr := congrArg (rigidMotion (WithLp.toLp 2 ![f₁, g₁]) μ)
    (specRigidMotion_initCircle2 hμ₁ hμ₂)
  rw [rigidMotion_specRigidMotion, specCircle2_def, rigidMotion_toOrientedCircle] at htr
  dsimp at htr
  have hpt : WithLp.toLp 2 ![f₁, g₁] +
      planarRot μ (WithLp.toLp 2 ![specS f₁ g₁ a₂ l₂ lam₂, 0]) =
      WithLp.toLp 2
        ![f₁ + specS f₁ g₁ a₂ l₂ lam₂ * Real.cos μ,
          g₁ + specS f₁ g₁ a₂ l₂ lam₂ * Real.sin μ] := by
    apply euclid2_ext <;> simp [planarRot_apply_zero, planarRot_apply_one, mul_comm]
  rw [hpt, add_comm (π / 2) μ] at htr
  exact htr.symm

/-- The intersection point `(f₁ + s cos μ, g₁ + s sin μ)` along the common perpendicular belongs
to `initCircle2 l₂ lam₂ a₂`. -/
theorem specPoint_mem_initCircle2 {f₁ g₁ a₂ l₂ lam₂ μ : ℝ}
    (hμ₁ : specM0 f₁ g₁ a₂ l₂ lam₂ * Real.sin μ = specM1 g₁ a₂ l₂ lam₂)
    (hμ₂ : specM0 f₁ g₁ a₂ l₂ lam₂ * Real.cos μ = specM2 f₁ a₂ l₂ lam₂) :
    WithLp.toLp 2
      ![f₁ + specS f₁ g₁ a₂ l₂ lam₂ * Real.cos μ,
        g₁ + specS f₁ g₁ a₂ l₂ lam₂ * Real.sin μ] ∈ initCircle2 l₂ lam₂ a₂ := by
  rw [← toOrientedCircle_specPoint_initCircle2 hμ₁ hμ₂]
  exact CurvatureElement.base_mem_toOrientedCircle _

/-- The inversive invariant of `initCircle1 f₁ g₁ a₁` and `initCircle2 l₂ lam₂ a₂` equals
`(a₁ s - 1)(a₁ a₂ s + a₂ - 2 a₁)/(4 a₁)` with `s = specS f₁ g₁ a₂ l₂ lam₂`. -/
theorem inversiveInvariant_initCircle1_initCircle2 (f₁ g₁ : ℝ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0)
    (a₂ l₂ lam₂ : ℝ) :
    inversiveInvariant (initCircle1 f₁ g₁ a₁) (initCircle2 l₂ lam₂ a₂) =
      (a₁ * specS f₁ g₁ a₂ l₂ lam₂ - 1) *
        (a₁ * a₂ * specS f₁ g₁ a₂ l₂ lam₂ + a₂ - 2 * a₁) / (4 * a₁) := by
  let μ := specPerpAngle f₁ g₁ a₂ l₂ lam₂
  obtain ⟨hμ₁, hμ₂⟩ := specM0_mul_sin_cos_specPerpAngle f₁ g₁ a₂ l₂ lam₂
  have hinv : inversiveInvariant (initCircle1 f₁ g₁ a₁) (initCircle2 l₂ lam₂ a₂) =
      inversiveInvariant
        (specRigidMotion f₁ g₁ μ (initCircle1 f₁ g₁ a₁))
        (specRigidMotion f₁ g₁ μ (initCircle2 l₂ lam₂ a₂)) := by
    rw [specRigidMotion_def, specRigidMotion_def, inversiveInvariant_rigidMotion]
  rw [hinv, specRigidMotion_initCircle1 f₁ g₁ ha₁ μ, specRigidMotion_initCircle2 hμ₁ hμ₂,
    inversiveInvariant_specCoor ha₁]

end SpecialCoordinates

/-! ### Section 4: Two-Circle Tangent Conic, Degenerate Cases, and Polar Family -/

section TwoCircleLocus

/-- Signed eccentricity parameter `ε = a₁(a₂ x₂ - 1)/(a₂ - a₁)` of the center conic for circles
tangent to `specCircle1 a₁` and `specCircle2 a₂ x₂` (`a₂ ≠ a₁`). -/
def twoCircleEccentricity (a₁ a₂ x₂ : ℝ) : ℝ :=
  a₁ * (a₂ * x₂ - 1) / (a₂ - a₁)

theorem twoCircleEccentricity_def (a₁ a₂ x₂ : ℝ) :
    twoCircleEccentricity a₁ a₂ x₂ = a₁ * (a₂ * x₂ - 1) / (a₂ - a₁) := by rfl

/-- Signed focal parameter `p = 2 Q₁ / (a₁ - a₂)` of the center conic for circles tangent to
`specCircle1 a₁` and `specCircle2 a₂ x₂` (`a₂ ≠ a₁`). -/
def twoCircleFocalParam (a₁ a₂ x₂ : ℝ) : ℝ :=
  2 * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) / (a₁ - a₂)

theorem twoCircleFocalParam_def (a₁ a₂ x₂ : ℝ) :
    twoCircleFocalParam a₁ a₂ x₂ =
      2 * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) / (a₁ - a₂) := by rfl

/-- Unconditional polynomial elimination of `C₀.a` from `IsTangent C₀ (specCircle1 a₁)` and
`IsTangent C₀ (specCircle2 a₂ x₂)` for any circle `C₀` of nonzero curvature:
`(a₁ - a₂)² (X² + Y²) = (2 Q₁ - a₁(a₂ x₂ - 1) X)²`. -/
theorem twoCircle_center_master_eq {a₁ : ℝ} (ha₁ : a₁ ≠ 0) {a₂ x₂ : ℝ} {C₀ : OrientedCircle}
    (ha₀ : C₀.a ≠ 0) (hT₁ : IsTangent C₀ (specCircle1 a₁))
    (hT₂ : IsTangent C₀ (specCircle2 a₂ x₂)) :
    (a₁ - a₂) ^ 2 * (C₀.center 0 ^ 2 + C₀.center 1 ^ 2) =
      (2 * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) -
        a₁ * (a₂ * x₂ - 1) * C₀.center 0) ^ 2 := by
  have hb₀ : C₀.b = -C₀.a * C₀.center 0 := by
    rw [center_apply_zero]; field_simp [ha₀]
  have hc₀ : C₀.c = -C₀.a * C₀.center 1 := by
    rw [center_apply_one]; field_simp [ha₀]
  have hn₀ := C₀.norm_eq
  rw [hb₀, hc₀] at hn₀
  rw [isTangent_iff, inversiveInvariant_def, specCircle1_a, specCircle1_b, specCircle1_c ha₁,
    specCircle1_d ha₁] at hT₁
  rw [isTangent_iff, inversiveInvariant_def, specCircle2_a, specCircle2_b, specCircle2_c,
    specCircle2_d, hb₀] at hT₂
  have hd₀ : a₁ ^ 2 * C₀.d = C₀.a - 2 * a₁ := by
    have h4 : 2 * a₁ - C₀.a + a₁ ^ 2 * C₀.d = 0 := by
      field_simp [ha₁] at hT₁
      linarith
    linarith
  have hrad : a₁ ^ 2 * C₀.a ^ 2 * (C₀.center 0 ^ 2 + C₀.center 1 ^ 2) = (C₀.a - a₁) ^ 2 := by
    linear_combination a₁ ^ 2 * hn₀ + C₀.a * hd₀
  have hQ₁ := inversiveInvariant_specCoor ha₁ a₂ x₂
  have h4Q₁ : 4 * a₁ * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) =
      (a₁ * x₂ - 1) * (a₁ * a₂ * x₂ + a₂ - 2 * a₁) := by
    rw [hQ₁]; field_simp [ha₁]
  have hlin : (2 * a₁ * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) -
      a₁ ^ 2 * (a₂ * x₂ - 1) * C₀.center 0) * C₀.a = (a₁ - a₂) * (C₀.a - a₁) := by
    linear_combination 2 * a₁ ^ 2 * hT₂ - a₂ / 2 * hd₀ + C₀.a / 2 * h4Q₁
  have hsq : a₁ ^ 2 * C₀.a ^ 2 *
      ((a₁ - a₂) ^ 2 * (C₀.center 0 ^ 2 + C₀.center 1 ^ 2) -
        (2 * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) -
          a₁ * (a₂ * x₂ - 1) * C₀.center 0) ^ 2) = 0 := by
    have hlin_sq : ((2 * a₁ * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) -
        a₁ ^ 2 * (a₂ * x₂ - 1) * C₀.center 0) * C₀.a) ^ 2 =
        ((a₁ - a₂) * (C₀.a - a₁)) ^ 2 := by rw [hlin]
    linear_combination (a₁ - a₂) ^ 2 * hrad - hlin_sq
  have ha₁₀ : a₁ ^ 2 * C₀.a ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha₁) (pow_ne_zero 2 ha₀)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left ha₁₀)

/-- Conic equation `Y² + (1 - ε²) X² - 2 ε p X - p² = 0` satisfied by the center `(X, Y)` of any
circle `C₀` (`C₀.a ≠ 0`) tangent to `specCircle1 a₁` and `specCircle2 a₂ x₂` when `a₂ ≠ a₁`. -/
theorem twoCircle_center_conic_eq {a₁ : ℝ} (ha₁ : a₁ ≠ 0) {a₂ : ℝ} (ha₂₁ : a₂ ≠ a₁) {x₂ : ℝ}
    {C₀ : OrientedCircle} (ha₀ : C₀.a ≠ 0)
    (hT₁ : IsTangent C₀ (specCircle1 a₁)) (hT₂ : IsTangent C₀ (specCircle2 a₂ x₂)) :
    let X := C₀.center 0
    let Y := C₀.center 1
    let ε := twoCircleEccentricity a₁ a₂ x₂
    let p := twoCircleFocalParam a₁ a₂ x₂
    Y ^ 2 + (1 - ε ^ 2) * X ^ 2 - 2 * ε * p * X - p ^ 2 = 0 := by
  dsimp only
  have hdiff1 : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr ha₂₁
  have hdiff2 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha₂₁.symm
  have hm := twoCircle_center_master_eq ha₁ ha₀ hT₁ hT₂
  have hp' : twoCircleFocalParam a₁ a₂ x₂ =
      -2 * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) / (a₂ - a₁) := by
    rw [twoCircleFocalParam_def]; field_simp [hdiff1, hdiff2]; ring
  rw [twoCircleEccentricity_def, hp']
  field_simp [hdiff1]
  linear_combination hm

/-- Algebraic relation `1 - ε² = -4 a₁ a₂ Q₁ / (a₂ - a₁)²` between the eccentricity `ε` and the
inversive invariant `Q₁`. -/
theorem one_sub_twoCircleEccentricity_sq {a₁ : ℝ} (ha₁ : a₁ ≠ 0) {a₂ : ℝ} (ha₂₁ : a₂ ≠ a₁)
    (x₂ : ℝ) :
    1 - twoCircleEccentricity a₁ a₂ x₂ ^ 2 =
      -4 * a₁ * a₂ * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) / (a₂ - a₁) ^ 2 := by
  have hdiff : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr ha₂₁
  rw [twoCircleEccentricity_def, inversiveInvariant_specCoor ha₁]
  field_simp [ha₁, hdiff]
  ring

/-- Degenerate conic case `Q₁ = 0` (`a₂ ≠ a₁`): `ε² = 1`, `p = 0`, and every circle `C₀`
(`C₀.a ≠ 0`) tangent to `specCircle1 a₁` and `specCircle2 a₂ x₂` has center on the abscissa axis
(`Y² = 0`, hence `Y = 0`). -/
theorem twoCircle_center_conic_of_isTangent {a₁ : ℝ} (ha₁ : a₁ ≠ 0) {a₂ : ℝ} (ha₂₁ : a₂ ≠ a₁)
    {x₂ : ℝ} (hQ₁ : IsTangent (specCircle1 a₁) (specCircle2 a₂ x₂)) :
    twoCircleEccentricity a₁ a₂ x₂ ^ 2 = 1 ∧
      twoCircleFocalParam a₁ a₂ x₂ = 0 ∧
      ∀ C₀ : OrientedCircle, C₀.a ≠ 0 →
        IsTangent C₀ (specCircle1 a₁) → IsTangent C₀ (specCircle2 a₂ x₂) →
        C₀.center 1 ^ 2 = 0 ∧ C₀.center 1 = 0 := by
  have hQ₀ : inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) = 0 := isTangent_iff.mp hQ₁
  have hε : twoCircleEccentricity a₁ a₂ x₂ ^ 2 = 1 := by
    have h1 := one_sub_twoCircleEccentricity_sq ha₁ ha₂₁ x₂
    rw [hQ₀, mul_zero, zero_div] at h1
    linarith
  have hp : twoCircleFocalParam a₁ a₂ x₂ = 0 := by
    rw [twoCircleFocalParam_def, hQ₀, mul_zero, zero_div]
  refine ⟨hε, hp, fun C₀ ha₀ hT₁ hT₂ ↦ ?_⟩
  have hc := twoCircle_center_conic_eq ha₁ ha₂₁ ha₀ hT₁ hT₂
  dsimp only at hc
  rw [hε, hp] at hc
  have hy2 : C₀.center 1 ^ 2 = 0 := by linarith
  exact ⟨hy2, sq_eq_zero_iff.mp hy2⟩

/-- When `a₂ = a₁` (`a₁ ≠ 0`), `specCircle1 a₁` and `specCircle2 a₁ x₂` coincide if and only if
`a₁ x₂ - 1 = 0`. -/
theorem specCircle1_eq_specCircle2_iff {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (x₂ : ℝ) :
    specCircle1 a₁ = specCircle2 a₁ x₂ ↔ a₁ * x₂ - 1 = 0 := by
  constructor
  · intro h
    have hb := congrArg OrientedCircle.b h
    rw [specCircle1_b, specCircle2_b] at hb
    linarith
  · intro hx
    apply ext_coeffs
    · simp
    · rw [specCircle1_b, specCircle2_b]; linarith
    · rw [specCircle1_c ha₁, specCircle2_c]
    · rw [specCircle1_d ha₁, specCircle2_d]
      have hx' : x₂ = a₁⁻¹ := (eq_inv_of_mul_eq_one_right (by linarith))
      rw [hx']
      field_simp [ha₁]
      ring

/-- Unconditional factored elimination at equal curvatures `a₂ = a₁`:
`(a₁ x₂ - 1)² (2 a₁ X - a₁ x₂ + 1)² = 0`. -/
theorem twoCircle_center_eq_curvatures_mul {a₁ : ℝ} (ha₁ : a₁ ≠ 0) {x₂ : ℝ}
    {C₀ : OrientedCircle} (ha₀ : C₀.a ≠ 0)
    (hT₁ : IsTangent C₀ (specCircle1 a₁)) (hT₂ : IsTangent C₀ (specCircle2 a₁ x₂)) :
    (a₁ * x₂ - 1) ^ 2 * (2 * a₁ * C₀.center 0 - a₁ * x₂ + 1) ^ 2 = 0 := by
  have hm := twoCircle_center_master_eq ha₁ ha₀ hT₁ hT₂
  rw [sub_self, zero_pow two_ne_zero, zero_mul, inversiveInvariant_specCoor ha₁] at hm
  have hQ : (2 * ((a₁ * x₂ - 1) * (a₁ * a₁ * x₂ + a₁ - 2 * a₁) / (4 * a₁)) -
      a₁ * (a₁ * x₂ - 1) * C₀.center 0) =
      -(a₁ * x₂ - 1) * (2 * a₁ * C₀.center 0 - a₁ * x₂ + 1) / 2 := by
    field_simp [ha₁]; ring
  rw [hQ] at hm
  linarith

/-- Degenerate conic case `a₂ = a₁` for two distinct given circles (`specCircle1 a₁ ≠
specCircle2 a₁ x₂`, equivalently `a₁ x₂ - 1 ≠ 0`): every circle `C₀` (`C₀.a ≠ 0`) tangent to
both has center satisfying `(2 a₁ X - a₁ x₂ + 1)² = 0`. -/
theorem twoCircle_center_of_eq_curvatures {a₁ : ℝ} (ha₁ : a₁ ≠ 0) {x₂ : ℝ}
    (hC : specCircle1 a₁ ≠ specCircle2 a₁ x₂) {C₀ : OrientedCircle} (ha₀ : C₀.a ≠ 0)
    (hT₁ : IsTangent C₀ (specCircle1 a₁)) (hT₂ : IsTangent C₀ (specCircle2 a₁ x₂)) :
    (2 * a₁ * C₀.center 0 - a₁ * x₂ + 1) ^ 2 = 0 ∧
      2 * a₁ * C₀.center 0 - a₁ * x₂ + 1 = 0 := by
  have hx : a₁ * x₂ - 1 ≠ 0 := mt (specCircle1_eq_specCircle2_iff ha₁ x₂).mpr hC
  have hprod := twoCircle_center_eq_curvatures_mul ha₁ ha₀ hT₁ hT₂
  have hsq : (2 * a₁ * C₀.center 0 - a₁ * x₂ + 1) ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hx)
  exact ⟨hsq, sq_eq_zero_iff.mp hsq⟩

/-- Polar denominator `P₀(ξ) = a₁(a₂ x₂ - 1) cos ξ + (a₁ - a₂)` of the two-circle tangent
locus. -/
def locusP0 (a₁ a₂ x₂ ξ : ℝ) : ℝ :=
  a₁ * (a₂ * x₂ - 1) * Real.cos ξ + (a₁ - a₂)

theorem locusP0_def (a₁ a₂ x₂ ξ : ℝ) :
    locusP0 a₁ a₂ x₂ ξ = a₁ * (a₂ * x₂ - 1) * Real.cos ξ + (a₁ - a₂) := by rfl

/-- Shifted polar denominator `P₁(ξ) = P₀(ξ) - 2 a₁ Q₁` of the two-circle tangent locus. -/
def locusP1 (a₁ a₂ x₂ ξ : ℝ) : ℝ :=
  locusP0 a₁ a₂ x₂ ξ - 2 * a₁ * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂)

theorem locusP1_def (a₁ a₂ x₂ ξ : ℝ) :
    locusP1 a₁ a₂ x₂ ξ =
      locusP0 a₁ a₂ x₂ ξ - 2 * a₁ * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) := by
  rfl

/-- Polar radius `P(ξ) = 2 Q₁ / P₀(ξ)` of the center conic in polar coordinates
`(P cos ξ, P sin ξ)` about the origin. -/
def locusPolarRadius (a₁ a₂ x₂ ξ : ℝ) : ℝ :=
  2 * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) / locusP0 a₁ a₂ x₂ ξ

theorem locusPolarRadius_def (a₁ a₂ x₂ ξ : ℝ) :
    locusPolarRadius a₁ a₂ x₂ ξ =
      2 * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) / locusP0 a₁ a₂ x₂ ξ := by rfl

/-- Normalization `b₀(ξ)² + c₀(ξ)² - a₀(ξ) d₀(ξ) = 1` of the polar tangent-circle family. -/
theorem twoCircleLocus_norm {a₁ a₂ x₂ ξ : ℝ} (ha₁ : a₁ ≠ 0) (hP₁ : locusP1 a₁ a₂ x₂ ξ ≠ 0) :
    let Q₁ := inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂)
    let P₀ := locusP0 a₁ a₂ x₂ ξ
    let P₁ := locusP1 a₁ a₂ x₂ ξ
    (-2 * a₁ * Q₁ * Real.cos ξ / P₁) ^ 2 + (-2 * a₁ * Q₁ * Real.sin ξ / P₁) ^ 2 -
      (a₁ * P₀ / P₁) * ((4 * a₁ * Q₁ - P₀) / (a₁ * P₁)) = 1 := by
  dsimp only
  field_simp [ha₁, hP₁]
  rw [locusP1_def]
  linear_combination 4 * a₁ ^ 2 * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) ^ 2 *
    Real.sin_sq_add_cos_sq ξ

/-- One-parameter polar family `twoCircleLocus` of oriented circles tangent to `specCircle1 a₁`
and `specCircle2 a₂ x₂`. -/
def twoCircleLocus (a₁ a₂ x₂ ξ : ℝ) (ha₁ : a₁ ≠ 0) (hP₁ : locusP1 a₁ a₂ x₂ ξ ≠ 0) :
    OrientedCircle :=
  let Q₁ := inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂)
  let P₀ := locusP0 a₁ a₂ x₂ ξ
  let P₁ := locusP1 a₁ a₂ x₂ ξ
  mkCoeffs
    (a₁ * P₀ / P₁)
    (-2 * a₁ * Q₁ * Real.cos ξ / P₁)
    (-2 * a₁ * Q₁ * Real.sin ξ / P₁)
    ((4 * a₁ * Q₁ - P₀) / (a₁ * P₁))
    (twoCircleLocus_norm ha₁ hP₁)

@[simp, grind =]
theorem twoCircleLocus_a (a₁ a₂ x₂ ξ : ℝ) (ha₁ : a₁ ≠ 0) (hP₁ : locusP1 a₁ a₂ x₂ ξ ≠ 0) :
    (twoCircleLocus a₁ a₂ x₂ ξ ha₁ hP₁).a = a₁ * locusP0 a₁ a₂ x₂ ξ / locusP1 a₁ a₂ x₂ ξ :=
  mkCoeffs_a ..

@[simp, grind =]
theorem twoCircleLocus_b (a₁ a₂ x₂ ξ : ℝ) (ha₁ : a₁ ≠ 0) (hP₁ : locusP1 a₁ a₂ x₂ ξ ≠ 0) :
    (twoCircleLocus a₁ a₂ x₂ ξ ha₁ hP₁).b =
      -2 * a₁ * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) * Real.cos ξ /
        locusP1 a₁ a₂ x₂ ξ :=
  mkCoeffs_b ..

@[simp, grind =]
theorem twoCircleLocus_c (a₁ a₂ x₂ ξ : ℝ) (ha₁ : a₁ ≠ 0) (hP₁ : locusP1 a₁ a₂ x₂ ξ ≠ 0) :
    (twoCircleLocus a₁ a₂ x₂ ξ ha₁ hP₁).c =
      -2 * a₁ * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) * Real.sin ξ /
        locusP1 a₁ a₂ x₂ ξ :=
  mkCoeffs_c ..

@[simp, grind =]
theorem twoCircleLocus_d (a₁ a₂ x₂ ξ : ℝ) (ha₁ : a₁ ≠ 0) (hP₁ : locusP1 a₁ a₂ x₂ ξ ≠ 0) :
    (twoCircleLocus a₁ a₂ x₂ ξ ha₁ hP₁).d =
      (4 * a₁ * inversiveInvariant (specCircle1 a₁) (specCircle2 a₂ x₂) - locusP0 a₁ a₂ x₂ ξ) /
        (a₁ * locusP1 a₁ a₂ x₂ ξ) :=
  mkCoeffs_d ..

/-- Every member of `twoCircleLocus` is tangent to both `specCircle1 a₁` and
`specCircle2 a₂ x₂`. -/
theorem isTangent_twoCircleLocus (a₁ a₂ x₂ ξ : ℝ) (ha₁ : a₁ ≠ 0)
    (hP₁ : locusP1 a₁ a₂ x₂ ξ ≠ 0) :
    IsTangent (twoCircleLocus a₁ a₂ x₂ ξ ha₁ hP₁) (specCircle1 a₁) ∧
      IsTangent (twoCircleLocus a₁ a₂ x₂ ξ ha₁ hP₁) (specCircle2 a₂ x₂) := by
  refine ⟨?_, ?_⟩
  · rw [isTangent_iff, inversiveInvariant_def, twoCircleLocus_a, twoCircleLocus_b,
      twoCircleLocus_c, twoCircleLocus_d, specCircle1_a, specCircle1_b, specCircle1_c ha₁,
      specCircle1_d ha₁]
    field_simp [ha₁, hP₁]
    rw [locusP1_def]
    ring
  · rw [isTangent_iff, inversiveInvariant_def, twoCircleLocus_a, twoCircleLocus_b,
      twoCircleLocus_c, twoCircleLocus_d, specCircle2_a, specCircle2_b, specCircle2_c,
      specCircle2_d]
    field_simp [ha₁, hP₁]
    rw [locusP1_def, locusP0_def, inversiveInvariant_specCoor ha₁]
    field_simp [ha₁]
    ring

/-- When `locusP0 a₁ a₂ x₂ ξ ≠ 0`, `twoCircleLocus` has nonzero curvature and center
`(P(ξ) cos ξ, P(ξ) sin ξ)` with `P(ξ) = locusPolarRadius a₁ a₂ x₂ ξ = 2 Q₁ / P₀(ξ)`. -/
theorem twoCircleLocus_center {a₁ a₂ x₂ ξ : ℝ} (ha₁ : a₁ ≠ 0)
    (hP₁ : locusP1 a₁ a₂ x₂ ξ ≠ 0) (hP₀ : locusP0 a₁ a₂ x₂ ξ ≠ 0) :
    (twoCircleLocus a₁ a₂ x₂ ξ ha₁ hP₁).a ≠ 0 ∧
      (twoCircleLocus a₁ a₂ x₂ ξ ha₁ hP₁).center 0 =
        locusPolarRadius a₁ a₂ x₂ ξ * Real.cos ξ ∧
      (twoCircleLocus a₁ a₂ x₂ ξ ha₁ hP₁).center 1 =
        locusPolarRadius a₁ a₂ x₂ ξ * Real.sin ξ := by
  have ha₀ : (twoCircleLocus a₁ a₂ x₂ ξ ha₁ hP₁).a ≠ 0 := by
    rw [twoCircleLocus_a]
    exact div_ne_zero (mul_ne_zero ha₁ hP₀) hP₁
  refine ⟨ha₀, ?_, ?_⟩
  · rw [center_apply_zero, twoCircleLocus_a, twoCircleLocus_b, locusPolarRadius_def]
    field_simp [ha₁, hP₁, hP₀]
  · rw [center_apply_one, twoCircleLocus_a, twoCircleLocus_c, locusPolarRadius_def]
    field_simp [ha₁, hP₁, hP₀]

/-- In special coordinates (`a₁ ≠ 0`), `specCircle1 a₁` and `specCircle2 a₂ x₂` are tangent if
and only if `a₁ x₂ - 1 = 0` or `a₁ a₂ x₂ + a₂ - 2 a₁ = 0`. -/
theorem isTangent_specCircle_iff {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (a₂ x₂ : ℝ) :
    IsTangent (specCircle1 a₁) (specCircle2 a₂ x₂) ↔
      a₁ * x₂ - 1 = 0 ∨ a₁ * a₂ * x₂ + a₂ - 2 * a₁ = 0 := by
  rw [isTangent_iff, inversiveInvariant_specCoor ha₁,
    div_eq_zero_iff, mul_eq_zero]
  have h4 : 4 * a₁ ≠ 0 := mul_ne_zero (by norm_num) ha₁
  tauto

/-- First tangent-pair branch `C₊(l₀) = {l₀, 0, -π/2, -2 a₁/(a₁ l₀ - 1)}` for `a₁ x₂ - 1 = 0`. -/
def tangentPairPos (a₁ l₀ : ℝ) : OrientedCircle :=
  (CurvatureElement.mk (WithLp.toLp 2 ![l₀, 0]) (-(π / 2))
    (-2 * a₁ / (a₁ * l₀ - 1))).toOrientedCircle

theorem tangentPairPos_def (a₁ l₀ : ℝ) :
    tangentPairPos a₁ l₀ =
      (CurvatureElement.mk (WithLp.toLp 2 ![l₀, 0]) (-(π / 2))
        (-2 * a₁ / (a₁ * l₀ - 1))).toOrientedCircle := by rfl

/-- Second tangent-pair branch `C₋(l₀) = {-l₀, 0, π/2, -2 a₁/(a₁ l₀ - 1)}` for
`a₁ a₂ x₂ + a₂ - 2 a₁ = 0`. -/
def tangentPairNeg (a₁ l₀ : ℝ) : OrientedCircle :=
  (CurvatureElement.mk (WithLp.toLp 2 ![-l₀, 0]) (π / 2)
    (-2 * a₁ / (a₁ * l₀ - 1))).toOrientedCircle

theorem tangentPairNeg_def (a₁ l₀ : ℝ) :
    tangentPairNeg a₁ l₀ =
      (CurvatureElement.mk (WithLp.toLp 2 ![-l₀, 0]) (π / 2)
        (-2 * a₁ / (a₁ * l₀ - 1))).toOrientedCircle := by rfl

private lemma isTangent_xAxisCurvatureElement_specCircle1 {a₁ l₀ s τ : ℝ}
    (ha₁ : a₁ ≠ 0) (hl₀ : a₁ * l₀ - 1 ≠ 0) (hs : s ^ 2 = 1)
    (hsin : Real.sin τ = -s) (hcos : Real.cos τ = 0) :
    IsTangent
      ((CurvatureElement.mk (WithLp.toLp 2 ![s * l₀, 0]) τ
        (-2 * a₁ / (a₁ * l₀ - 1))).toOrientedCircle)
      (specCircle1 a₁) := by
  rw [isTangent_iff, inversiveInvariant_def, specCircle1_a, specCircle1_b, specCircle1_c ha₁,
    specCircle1_d ha₁, CurvatureElement.toOrientedCircle_a, CurvatureElement.toOrientedCircle_b,
    CurvatureElement.toOrientedCircle_c, CurvatureElement.toOrientedCircle_d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsin, hcos]
  field_simp [ha₁, hl₀]
  linear_combination -2 * a₁ * l₀ * hs

private lemma inversiveInvariant_xAxisCurvatureElement_specCircle2
    (x₀ τ a₀ a₂ x₂ : ℝ) (hcos : Real.cos τ = 0) :
    inversiveInvariant
        ((CurvatureElement.mk (WithLp.toLp 2 ![x₀, 0]) τ a₀).toOrientedCircle)
        (specCircle2 a₂ x₂) =
      (2 + a₀ * (a₂ * x₂ ^ 2 - 2 * x₂) + a₂ * (a₀ * x₀ ^ 2 - 2 * x₀ * Real.sin τ) -
        2 * (-a₀ * x₀ + Real.sin τ) * (1 - a₂ * x₂)) / 4 := by
  rw [inversiveInvariant_def, specCircle2_a, specCircle2_b, specCircle2_c, specCircle2_d,
    CurvatureElement.toOrientedCircle_a, CurvatureElement.toOrientedCircle_b,
    CurvatureElement.toOrientedCircle_c, CurvatureElement.toOrientedCircle_d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcos]
  ring

/-- When `a₁ x₂ - 1 = 0` and `a₁ l₀ - 1 ≠ 0`, `tangentPairPos a₁ l₀` is tangent to both
`specCircle1 a₁` and `specCircle2 a₂ x₂`. -/
theorem isTangent_tangentPairPos {a₁ a₂ x₂ l₀ : ℝ} (ha₁ : a₁ ≠ 0) (hl₀ : a₁ * l₀ - 1 ≠ 0)
    (hx₂ : a₁ * x₂ - 1 = 0) :
    IsTangent (tangentPairPos a₁ l₀) (specCircle1 a₁) ∧
      IsTangent (tangentPairPos a₁ l₀) (specCircle2 a₂ x₂) := by
  rw [tangentPairPos_def]
  refine ⟨?_, ?_⟩
  · have h1 := isTangent_xAxisCurvatureElement_specCircle1 (s := 1) (τ := -(π / 2)) ha₁ hl₀
      (by norm_num) (by simp) (by simp)
    rwa [one_mul] at h1
  · rw [isTangent_iff, inversiveInvariant_xAxisCurvatureElement_specCircle2 _ _ _ _ _ (by simp)]
    simp only [Real.sin_neg, Real.sin_pi_div_two]
    have hx₂' : x₂ = a₁⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
    rw [hx₂']
    field_simp [ha₁, hl₀]
    ring

/-- When `a₁ a₂ x₂ + a₂ - 2 a₁ = 0` and `a₁ l₀ - 1 ≠ 0`, `tangentPairNeg a₁ l₀` is tangent to
both `specCircle1 a₁` and `specCircle2 a₂ x₂`. -/
theorem isTangent_tangentPairNeg {a₁ a₂ x₂ l₀ : ℝ} (ha₁ : a₁ ≠ 0) (hl₀ : a₁ * l₀ - 1 ≠ 0)
    (hx₂ : a₁ * a₂ * x₂ + a₂ - 2 * a₁ = 0) :
    IsTangent (tangentPairNeg a₁ l₀) (specCircle1 a₁) ∧
      IsTangent (tangentPairNeg a₁ l₀) (specCircle2 a₂ x₂) := by
  rw [tangentPairNeg_def]
  refine ⟨?_, ?_⟩
  · have h1 := isTangent_xAxisCurvatureElement_specCircle1 (s := -1) (τ := π / 2) ha₁ hl₀
      (by norm_num) (by simp) (by simp)
    rwa [neg_one_mul] at h1
  · rw [isTangent_iff, inversiveInvariant_xAxisCurvatureElement_specCircle2 _ _ _ _ _ (by simp)]
    simp only [Real.sin_pi_div_two]
    field_simp [hl₀]
    linear_combination -(l₀ + x₂) * hx₂ * 2

/-- Returning from special coordinates to the original Euclidean coordinate system via
`rigidMotion ![f₁, g₁] μ` establishes a bijection between circles tangent to `specCircle1 a₁` and
`specCircle2 a₂ s` and circles tangent to `initCircle1 f₁ g₁ a₁` and `initCircle2 l₂ lam₂ a₂`. -/
theorem isTangent_returnSpecCoor_iff {f₁ g₁ a₁ a₂ l₂ lam₂ μ : ℝ} (ha₁ : a₁ ≠ 0)
    (hμ₁ : specM0 f₁ g₁ a₂ l₂ lam₂ * Real.sin μ = specM1 g₁ a₂ l₂ lam₂)
    (hμ₂ : specM0 f₁ g₁ a₂ l₂ lam₂ * Real.cos μ = specM2 f₁ a₂ l₂ lam₂)
    (C₀' : OrientedCircle) :
    let C₀ := rigidMotion (WithLp.toLp 2 ![f₁, g₁]) μ C₀'
    (IsTangent C₀ (initCircle1 f₁ g₁ a₁) ∧ IsTangent C₀ (initCircle2 l₂ lam₂ a₂)) ↔
      (IsTangent C₀' (specCircle1 a₁) ∧
        IsTangent C₀' (specCircle2 a₂ (specS f₁ g₁ a₂ l₂ lam₂))) := by
  dsimp only
  have h1 : inversiveInvariant (rigidMotion (WithLp.toLp 2 ![f₁, g₁]) μ C₀')
      (initCircle1 f₁ g₁ a₁) = inversiveInvariant C₀' (specCircle1 a₁) := by
    rw [← rigidMotion_specRigidMotion f₁ g₁ μ (initCircle1 f₁ g₁ a₁),
      inversiveInvariant_rigidMotion, specRigidMotion_initCircle1 f₁ g₁ ha₁ μ]
  have h2 : inversiveInvariant (rigidMotion (WithLp.toLp 2 ![f₁, g₁]) μ C₀')
      (initCircle2 l₂ lam₂ a₂) =
      inversiveInvariant C₀' (specCircle2 a₂ (specS f₁ g₁ a₂ l₂ lam₂)) := by
    rw [← rigidMotion_specRigidMotion f₁ g₁ μ (initCircle2 l₂ lam₂ a₂),
      inversiveInvariant_rigidMotion, specRigidMotion_initCircle2 hμ₁ hμ₂]
  simp only [isTangent_iff, h1, h2]

end TwoCircleLocus

end Papers.arxiv_2601_05795
