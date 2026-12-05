module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Argasinski, Manjyot Singh Bedi,
   Mark Broom, "Nullclines, Subnullclines and the Asymptotic and Transient Attractors in
   Eco-Evolutionary Dynamics", arXiv:2606.07372 (v1), https://arxiv.org/abs/2606.07372v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07372.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2606_07372.DemographicReplicator

/-!
# Geometric Stability Criteria, Planar Curl, and Relative Isoclines

Formalization of Sections 2.1 and 2.2 of `arXiv:2606.07372v1` under standard Lean axioms:

1. **Nullcline tangent and slope identities**: orthogonality of the nullcline tangent to the
   gradient, and reciprocal relations among `gradSlope`, `nullclineSlopeFirst`, and
   `nullclineSlopeSecond`.
2. **Slope-based determinant equivalences**: reformulations of `A_A B_B - A_B B_A > 0` in terms
   of nullcline slope products and ratios, together with focal-stability magnitude comparisons.
3. **Cross product and gradient angles**: both the Figure 1 (`AnglesForGradients.png`)
   orthogonal axis representation on `EuclideanSpace ℝ (Fin 2)` and the general complex-argument
   representation.
4. **Nullcline flow-direction invariance**: intermediate value theorem along a nullcline segment
   showing the sign of the transverse vector field component can only change at an intersection
   with the other nullcline.
5. **Discriminant, node/focus classification, and planar curl**: factorization of
   `planarDiscriminant`, slope-ratio criteria for nodes vs. spirals connected to
   `ODE.charpoly_finTwo_stableNode` and `ODE.charpoly_finTwo_stableFocus`, and the slope criterion
   for clockwise rotation (`planarCurl gn fq < 0`).
6. **Relative isoclines (subnullclines) and Figure 4 regions A–D**: equality of nullcline slopes
   at subnullcline intersections, channel gap derivative identities, and local attraction/repellence
   classification across regions A, B, C, and D.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_07372

/-! ### 1. Nullcline Tangent and Slope Identities -/

/-- A vector `(a, b)` is orthogonal to the gradient `(AA, AB)` (assuming `AB ≠ 0`) iff
`b = -a * (AA / AB)`. -/
theorem tangent_ortho_grad_iff (AA AB a b : ℝ) (hAB : AB ≠ 0) :
    a * AA + b * AB = 0 ↔ b = -a * (AA / AB) := by
  constructor
  · intro h
    have hb : b * AB = -(a * AA) := eq_neg_of_add_eq_zero_right h
    calc
      b = (b * AB) / AB := (mul_div_cancel_right₀ b hAB).symm
      _ = -(a * AA) / AB := by rw [hb]
      _ = -a * (AA / AB) := by ring
  · intro h
    rw [h]
    field_simp [hAB]
    ring

/-- Tangent ratios along the `A`-nullcline recover `nullclineSlopeFirst` and
`nullclineSlopeSecond`. -/
theorem slope_eq_nullclineSlope_of_tangent_ortho_grad {AA AB a b : ℝ} (h : a * AA + b * AB = 0) :
    (a ≠ 0 → AB ≠ 0 → b / a = nullclineSlopeFirst AA AB) ∧
    (b ≠ 0 → AA ≠ 0 → a / b = nullclineSlopeSecond AA AB) := by
  refine ⟨fun ha hAB ↦ ?_, fun hb hAA ↦ ?_⟩
  · rw [nullclineSlopeFirst_apply, (tangent_ortho_grad_iff AA AB a b hAB).mp h]
    field_simp [ha]
  · rw [nullclineSlopeSecond_apply]
    have ha' : a * AA = -(b * AB) := eq_neg_of_add_eq_zero_left h
    calc
      a / b = (a * AA) / (b * AA) := by field_simp [hb, hAA]
      _ = -(b * AB) / (b * AA) := by rw [ha']
      _ = -(AB / AA) := by field_simp [hb, hAA]

/-- Relationship between `nullclineSlopeFirst` and `gradSlope`: `S_A^A = -1 / S_g(∇A)`. -/
theorem nullclineSlopeFirst_eq_neg_inv_gradSlope {AA AB : ℝ} (hAA : AA ≠ 0) (hAB : AB ≠ 0) :
    nullclineSlopeFirst AA AB = -(1 / gradSlope AA AB) := by
  rw [nullclineSlopeFirst_apply, gradSlope_apply]
  field_simp [hAA, hAB]

/-- Relationship between `nullclineSlopeSecond` and `gradSlope`: `S_B^A = -S_g(∇A)`. -/
theorem nullclineSlopeSecond_eq_neg_gradSlope (AA AB : ℝ) :
    nullclineSlopeSecond AA AB = -gradSlope AA AB := by
  rw [nullclineSlopeSecond_apply, gradSlope_apply]

/-- Reciprocal relation `S_A^A = 1 / S_B^A` between the two nullcline slopes. -/
theorem nullclineSlopeFirst_eq_inv_nullclineSlopeSecond {AA AB : ℝ}
    (hAA : AA ≠ 0) (hAB : AB ≠ 0) :
    nullclineSlopeFirst AA AB = 1 / nullclineSlopeSecond AA AB := by
  rw [nullclineSlopeFirst_apply, nullclineSlopeSecond_apply]
  field_simp [hAA, hAB]

/-! ### 2. Slope-Based Determinant Equivalences and Focal Magnitude Criteria -/

/-- Slope-product forms of the planar determinant positivity condition. -/
theorem det_pos_iff_slope_prod {AA AB BA BB : ℝ} (hAA : AA ≠ 0) (hBB : BB ≠ 0) :
    (0 < AA * BB - AB * BA ↔ 0 < AA * BB * (1 - AB * BA / (AA * BB))) ∧
    (0 < AA * BB - AB * BA ↔
      0 < AA * BB * (1 - nullclineSlopeSecond AA AB * nullclineSlopeFirst BA BB)) := by
  have h1 : AA * BB - AB * BA = AA * BB * (1 - AB * BA / (AA * BB)) := by
    field_simp [hAA, hBB]
  have h2 : nullclineSlopeSecond AA AB * nullclineSlopeFirst BA BB = AB * BA / (AA * BB) := by
    rw [nullclineSlopeSecond_apply, nullclineSlopeFirst_apply]
    field_simp [hAA, hBB]
  rw [h2]
  exact ⟨by rw [← h1], by rw [← h1]⟩

/-- Slope-ratio forms of the planar determinant positivity condition. -/
theorem det_pos_iff_slope_ratios {AA AB BA BB : ℝ}
    (hAA : AA ≠ 0) (hAB : AB ≠ 0) (hBA : BA ≠ 0) (hBB : BB ≠ 0) :
    (0 < AA * BB - AB * BA ↔
      0 < AA * BB * (1 - nullclineSlopeFirst BA BB / nullclineSlopeFirst AA AB)) ∧
    (0 < AA * BB - AB * BA ↔
      0 < AA * BB * (1 - nullclineSlopeSecond AA AB / nullclineSlopeSecond BA BB)) := by
  have h1 : nullclineSlopeFirst BA BB / nullclineSlopeFirst AA AB = AB * BA / (AA * BB) := by
    rw [nullclineSlopeFirst_apply, nullclineSlopeFirst_apply]
    field_simp [hAA, hAB, hBA, hBB]
  have h2 : nullclineSlopeSecond AA AB / nullclineSlopeSecond BA BB = AB * BA / (AA * BB) := by
    rw [nullclineSlopeSecond_apply, nullclineSlopeSecond_apply]
    field_simp [hAA, hAB, hBA, hBB]
  rw [h1, h2]
  have hprod := (det_pos_iff_slope_prod (AB := AB) (BA := BA) hAA hBB).1
  exact ⟨hprod, hprod⟩

/-- When both focal directions are locally stable (`AA < 0`, `BB < 0`) and the nullcline slopes
`S_B^A` and `S_B^B` have opposite signs, both the trace and determinant conditions hold. -/
theorem det_pos_of_neg_diag_opp_sign {AA AB BA BB : ℝ}
    (hAA : AA < 0) (hBB : BB < 0)
    (hopp : nullclineSlopeSecond AA AB * nullclineSlopeSecond BA BB < 0) :
    AA + BB < 0 ∧ 0 < AA * BB - AB * BA := by
  refine ⟨by linarith, ?_⟩
  rw [nullclineSlopeSecond_apply, nullclineSlopeSecond_apply] at hopp
  have hBA : BA ≠ 0 := by
    intro h
    rw [h, div_zero, neg_zero, mul_zero] at hopp
    exact lt_irrefl 0 hopp
  have hratio : (-(AB / AA)) * (-(BB / BA)) = (AA * BB * (AB * BA)) / (AA * BA) ^ 2 := by
    field_simp [hAA.ne, hBA]
  rw [hratio] at hopp
  have hsq : 0 < (AA * BA) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hAA.ne hBA)
  have hnum : AA * BB * (AB * BA) < 0 := (div_neg_iff.mp hopp).elim
    (fun ⟨_, h⟩ ↦ absurd h (not_lt_of_gt hsq)) (fun ⟨h, _⟩ ↦ h)
  have hAABB : 0 < AA * BB := mul_pos_of_neg_of_neg hAA hBB
  have hABBA : AB * BA < 0 := by nlinarith
  linarith

private lemma slope_div_eq_abs_div_of_mul_pos {x y : ℝ} (hxy : 0 < x * y) :
    x / y = |x| / |y| ∧ 0 < |y| := by
  rcases mul_pos_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_pos hx, abs_of_pos hy]
    exact ⟨rfl, hy⟩
  · rw [abs_of_neg hx, abs_of_neg hy, neg_div_neg_eq]
    exact ⟨rfl, neg_pos.mpr hy⟩

private lemma mul_pos_iff_of_neg_left {a b : ℝ} (ha : a < 0) : 0 < a * b ↔ b < 0 :=
  ⟨fun h ↦ by nlinarith, fun hb ↦ mul_pos_of_neg_of_neg ha hb⟩

private lemma mul_neg_iff_of_pos_left {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h ↦ by nlinarith, fun hb ↦ mul_neg_of_pos_of_neg ha hb⟩

/-- When both focal directions are locally stable (`AA < 0`, `BB < 0`) and `S_B^A`, `S_B^B` have
the same nonzero sign, determinant positivity is equivalent to `|S_B^A| < |S_B^B|`. -/
theorem det_pos_of_neg_diag_same_sign_iff {AA AB BA BB : ℝ}
    (hAA : AA < 0) (hBB : BB < 0) (hBA : BA ≠ 0)
    (hsame : 0 < nullclineSlopeSecond AA AB * nullclineSlopeSecond BA BB) :
    0 < AA * BB - AB * BA ↔ |nullclineSlopeSecond AA AB| < |nullclineSlopeSecond BA BB| := by
  have hsA_ne : nullclineSlopeSecond AA AB ≠ 0 := left_ne_zero_of_mul hsame.ne'
  have hAB : AB ≠ 0 := by
    intro h
    apply hsA_ne
    rw [nullclineSlopeSecond_apply, h, zero_div, neg_zero]
  have hdet := (det_pos_iff_slope_ratios hAA.ne hAB hBA hBB.ne).2
  have hAABB : 0 < AA * BB := mul_pos_of_neg_of_neg hAA hBB
  obtain ⟨habs, hy⟩ := slope_div_eq_abs_div_of_mul_pos hsame
  rw [hdet, mul_pos_iff_of_pos_left hAABB, sub_pos, habs, div_lt_one hy]

/-- When one focal direction is locally stable and one unstable (`AA * BB < 0`) and `S_B^A`,
`S_B^B` have the same nonzero sign, determinant positivity is equivalent to `|S_B^B| < |S_B^A|`. -/
theorem det_pos_of_opp_diag_same_sign_iff {AA AB BA BB : ℝ}
    (hopp : AA * BB < 0) (hBA : BA ≠ 0)
    (hsame : 0 < nullclineSlopeSecond AA AB * nullclineSlopeSecond BA BB) :
    0 < AA * BB - AB * BA ↔ |nullclineSlopeSecond BA BB| < |nullclineSlopeSecond AA AB| := by
  have hAA : AA ≠ 0 := left_ne_zero_of_mul hopp.ne
  have hBB : BB ≠ 0 := right_ne_zero_of_mul hopp.ne
  have hsA_ne : nullclineSlopeSecond AA AB ≠ 0 := left_ne_zero_of_mul hsame.ne'
  have hAB : AB ≠ 0 := by
    intro h
    apply hsA_ne
    rw [nullclineSlopeSecond_apply, h, zero_div, neg_zero]
  have hdet := (det_pos_iff_slope_ratios hAA hAB hBA hBB).2
  obtain ⟨habs, hy⟩ := slope_div_eq_abs_div_of_mul_pos hsame
  rw [hdet, mul_pos_iff_of_neg_left hopp, sub_neg, habs, one_lt_div hy]

/-! ### 3. Cross Product and Gradient Angles -/

/-- Figure 1 (`AnglesForGradients.png`) gradient cross product formula on
`EuclideanSpace ℝ (Fin 2)`: with vertical axis `A` (index `0`) and horizontal axis `B`
(index `1`), `u = ∇A`, `v = ∇B`, and `φ = π / 2 - αA - αB`, we have
`u 0 * v 1 - u 1 * v 0 = ‖u‖ * ‖v‖ * sin (π / 2 - αA - αB)`. -/
theorem cross_eq_euclidean_norm_mul_sin_fig1 (u v : EuclideanSpace ℝ (Fin 2)) {αA αB : ℝ}
    (hu0 : u 0 = ‖u‖ * Real.cos αA) (hu1 : u 1 = ‖u‖ * Real.sin αA)
    (hv0 : v 0 = ‖v‖ * Real.sin αB) (hv1 : v 1 = ‖v‖ * Real.cos αB) :
    u 0 * v 1 - u 1 * v 0 = ‖u‖ * ‖v‖ * Real.sin (Real.pi / 2 - αA - αB) := by
  rw [hu0, hu1, hv0, hv1, sub_sub, Real.sin_pi_div_two_sub, Real.cos_add]
  ring

/-- In Figure 1 (`AnglesForGradients.png`), the gradient slope `S_g(∇A) = A_B / A_A` equals
`tan αA` when `u 0 = ‖u‖ cos αA`, `u 1 = ‖u‖ sin αA`, `u ≠ 0`, and `cos αA ≠ 0`. -/
theorem gradSlope_eq_tan_of_fig1 (u : EuclideanSpace ℝ (Fin 2)) {αA : ℝ}
    (hu : u ≠ 0) (hcos : Real.cos αA ≠ 0)
    (hu0 : u 0 = ‖u‖ * Real.cos αA) (hu1 : u 1 = ‖u‖ * Real.sin αA) :
    gradSlope (u 0) (u 1) = Real.tan αA := by
  rw [gradSlope_apply, hu0, hu1, Real.tan_eq_sin_div_cos]
  field_simp [norm_ne_zero_iff.mpr hu, hcos]

/-- General complex-argument representation of the planar cross product:
`AA * BB - AB * BA = ‖z₁‖ * ‖z₂‖ * sin (z₂.arg - z₁.arg)` for `z₁ = ⟨AA, AB⟩` and
`z₂ = ⟨BA, BB⟩`. -/
theorem cross_eq_complex_norm_mul_sin_arg (AA AB BA BB : ℝ) :
    let z₁ : ℂ := ⟨AA, AB⟩
    let z₂ : ℂ := ⟨BA, BB⟩
    AA * BB - AB * BA = ‖z₁‖ * ‖z₂‖ * Real.sin (z₂.arg - z₁.arg) := by
  intro z₁ z₂
  by_cases hz₁ : z₁ = 0
  · have hre : AA = 0 := congrArg Complex.re hz₁
    have him : AB = 0 := congrArg Complex.im hz₁
    rw [hre, him, hz₁, norm_zero]
    ring
  · by_cases hz₂ : z₂ = 0
    · have hre : BA = 0 := congrArg Complex.re hz₂
      have him : BB = 0 := congrArg Complex.im hz₂
      rw [hre, him, hz₂, norm_zero]
      ring
    · rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hz₁, Complex.cos_arg hz₂,
        Complex.sin_arg]
      have hn₁ : ‖z₁‖ ≠ 0 := norm_ne_zero_iff.mpr hz₁
      have hn₂ : ‖z₂‖ ≠ 0 := norm_ne_zero_iff.mpr hz₂
      change AA * BB - AB * BA =
        ‖z₁‖ * ‖z₂‖ * ((BB / ‖z₂‖) * (AA / ‖z₁‖) - (BA / ‖z₂‖) * (AB / ‖z₁‖))
      field_simp [hn₁, hn₂]

/-- Determinant positivity in terms of the complex angle `z₂.arg - z₁.arg` between nonzero
gradients `z₁ = ⟨AA, AB⟩` and `z₂ = ⟨BA, BB⟩` (`\eqref{eq:2dconditionVec}`). -/
theorem det_pos_iff_sin_arg_pos {AA AB BA BB : ℝ}
    (hz₁ : (⟨AA, AB⟩ : ℂ) ≠ 0) (hz₂ : (⟨BA, BB⟩ : ℂ) ≠ 0) :
    0 < AA * BB - AB * BA ↔
      0 < Real.sin ((⟨BA, BB⟩ : ℂ).arg - (⟨AA, AB⟩ : ℂ).arg) := by
  rw [cross_eq_complex_norm_mul_sin_arg]
  exact mul_pos_iff_of_pos_left (mul_pos (norm_pos_iff.mpr hz₁) (norm_pos_iff.mpr hz₂))

/-! ### 4. Nullcline Flow-Direction Invariance -/

private lemma exists_zero_Ioo_of_mul_neg {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn h (Set.Icc a b)) (hsign : h a * h b < 0) :
    ∃ t ∈ Set.Ioo a b, h t = 0 := by
  have ha0 : h a ≠ 0 := left_ne_zero_of_mul hsign.ne
  have hb0 : h b ≠ 0 := right_ne_zero_of_mul hsign.ne
  have hmem : ∀ {t : ℝ}, t ∈ Set.Icc a b → h t = 0 → t ∈ Set.Ioo a b := fun {t} ht htz ↦ by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro hta; rw [← hta] at htz; exact ha0 htz
    · intro htb; rw [htb] at htz; exact hb0 htz
  rcases mul_neg_iff.mp hsign with ⟨hap, hbn⟩ | ⟨han, hbp⟩
  · obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hab hcont.neg
      (show (0 : ℝ) ∈ Set.Icc ((-h) a) ((-h) b) from
        ⟨neg_nonpos.mpr hap.le, neg_nonneg.mpr hbn.le⟩)
    have htz' : h t = 0 := neg_eq_zero.mp (by simpa using htz)
    exact ⟨t, hmem ht htz', htz'⟩
  · obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hab hcont ⟨han.le, hbp.le⟩
    exact ⟨t, hmem ht htz, htz⟩

/-- Along a continuous segment `γ` on `[a, b]` lying in the `f`-nullcline, if the transverse
component `g (γ ·)` takes strictly opposite signs at `a` and `b`, then `γ` intersects the
`g`-nullcline at an interior parameter `t ∈ (a, b)`. -/
theorem exists_nullcline_inter_of_sign_change {f g : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Set.Icc a b, f (γ t) = 0)
    (hcont : ContinuousOn (fun t ↦ g (γ t)) (Set.Icc a b))
    (hsign : g (γ a) * g (γ b) < 0) :
    ∃ t ∈ Set.Ioo a b, f (γ t) = 0 ∧ g (γ t) = 0 := by
  obtain ⟨t, ht, hgt⟩ := exists_zero_Ioo_of_mul_neg hab hcont hsign
  exact ⟨t, ht, hf t (Set.Ioo_subset_Icc_self ht), hgt⟩

/-- If `g (γ ·)` never vanishes on `[a, b]`, then `g (γ a)` and `g (γ b)` have the same sign. -/
theorem same_sign_along_nullcline_of_ne_zero {g : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn (fun t ↦ g (γ t)) (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, g (γ t) ≠ 0) :
    0 < g (γ a) * g (γ b) := by
  by_contra hnot
  have hle : g (γ a) * g (γ b) ≤ 0 := not_lt.mp hnot
  have ha : g (γ a) ≠ 0 := hne a ⟨le_rfl, hab⟩
  have hb : g (γ b) ≠ 0 := hne b ⟨hab, le_rfl⟩
  have hlt : g (γ a) * g (γ b) < 0 := lt_of_le_of_ne hle (mul_ne_zero ha hb)
  obtain ⟨t, ht, hgt⟩ := exists_zero_Ioo_of_mul_neg hab hcont hlt
  exact hne t (Set.Ioo_subset_Icc_self ht) hgt

/-- Along a continuous segment on the `f`-nullcline disjoint from the `g`-nullcline, the flow
component `g` keeps the same sign at both endpoints. -/
theorem same_sign_along_nullcline_of_disjoint {f g : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Set.Icc a b, f (γ t) = 0)
    (hcont : ContinuousOn (fun t ↦ g (γ t)) (Set.Icc a b))
    (hdisj : ∀ t ∈ Set.Icc a b, ¬ (f (γ t) = 0 ∧ g (γ t) = 0)) :
    0 < g (γ a) * g (γ b) :=
  same_sign_along_nullcline_of_ne_zero hab hcont fun t ht hgt ↦ hdisj t ht ⟨hf t ht, hgt⟩

/-! ### 5. Discriminant, Node/Focus Classification, and Planar Curl -/

/-- `planarDiscriminant` equals `trace ^ 2 - 4 * det` for `jacobianMat gq gn fq fn`. -/
theorem planarDiscriminant_eq_trace_sq_sub_four_det (gq gn fq fn : ℝ) :
    planarDiscriminant gq gn fq fn =
      (jacobianMat gq gn fq fn).trace ^ 2 - 4 * (jacobianMat gq gn fq fn).det := by
  rw [planarDiscriminant_apply, jacobianMat_trace, jacobianMat_det]

/-- Factorized form of `planarDiscriminant` when `gq ≠ 0` and `fn ≠ 0`. -/
theorem planarDiscriminant_eq_factorized {gq gn fq fn : ℝ} (hgq : gq ≠ 0) (hfn : fn ≠ 0) :
    planarDiscriminant gq gn fq fn =
      gq * fn * (gq / fn + fn / gq + 4 * (gn * fq / (gq * fn)) - 2) := by
  rw [planarDiscriminant_apply]
  field_simp [hgq, hfn]
  ring

private lemma slope_ratio_factorized_identity {gq gn fq fn : ℝ}
    (hgq : gq ≠ 0) (hfn : fn ≠ 0) (hfq : fq ≠ 0) :
    planarDiscriminant gq gn fq fn =
      gq * fn * ((gq / fn + fn / gq - 2) +
        4 * (nullclineSlopeSecond gq gn / nullclineSlopeSecond fq fn)) := by
  rw [planarDiscriminant_eq_factorized hgq hfn, nullclineSlopeSecond_apply,
    nullclineSlopeSecond_apply]
  have hratio : -(gn / gq) / -(fn / fq) = gn * fq / (gq * fn) := by
    field_simp [hgq, hfn, hfq]
  rw [hratio]
  ring

/-- Slope-ratio criterion for a positive discriminant (`gq < 0`, `fn < 0`, `fq ≠ 0`). -/
theorem planarDiscriminant_pos_iff_slope_ratio {gq gn fq fn : ℝ}
    (hgq : gq < 0) (hfn : fn < 0) (hfq : fq ≠ 0) :
    0 < planarDiscriminant gq gn fq fn ↔
      0 < (gq / fn + fn / gq - 2) +
        4 * (nullclineSlopeSecond gq gn / nullclineSlopeSecond fq fn) := by
  rw [slope_ratio_factorized_identity hgq.ne hfn.ne hfq,
    mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg hgq hfn)]

/-- Slope-ratio criterion for a negative discriminant (`gq < 0`, `fn < 0`, `fq ≠ 0`). -/
theorem planarDiscriminant_neg_iff_slope_ratio {gq gn fq fn : ℝ}
    (hgq : gq < 0) (hfn : fn < 0) (hfq : fq ≠ 0) :
    planarDiscriminant gq gn fq fn < 0 ↔
      (gq / fn + fn / gq - 2) +
        4 * (nullclineSlopeSecond gq gn / nullclineSlopeSecond fq fn) < 0 := by
  rw [slope_ratio_factorized_identity hgq.ne hfn.ne hfq,
    mul_neg_iff_of_pos_left (mul_pos_of_neg_of_neg hgq hfn)]

/-- Direct connection between `planarDiscriminant` sign and stable node vs. stable focus
eigenvalue classification via `ODE.charpoly_finTwo_stableNode` and
`ODE.charpoly_finTwo_stableFocus`. -/
theorem planarStability_node_or_focus_of_discriminant {gq gn fq fn : ℝ}
    (htr : gq + fn < 0) (hdet : 0 < gq * fn - gn * fq) :
    let M := jacobianMat gq gn fq fn
    (0 < planarDiscriminant gq gn fq fn →
      let s : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
      let r₁ : ℝ := (M.trace + s) / 2
      let r₂ : ℝ := (M.trace - s) / 2
      r₂ < r₁ ∧ r₁ < 0 ∧ r₂ < 0 ∧
        ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ)) ∧
    (planarDiscriminant gq gn fq fn < 0 →
      let ω : ℝ := Real.sqrt (M.det - M.trace ^ 2 / 4)
      let μ₁ : ℂ := ⟨M.trace / 2, ω⟩
      let μ₂ : ℂ := ⟨M.trace / 2, -ω⟩
      0 < ω ∧ μ₁.re < 0 ∧ μ₂.re < 0 ∧ μ₁.im ≠ 0 ∧ μ₂.im ≠ 0 ∧
        μ₂ = starRingEnd ℂ μ₁ ∧
        ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = μ₁ ∨ μ = μ₂) := by
  intro M
  have hMtr : M.trace < 0 := by simpa [M] using htr
  have hMdet : 0 < M.det := by simpa [M] using hdet
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hdisc : 4 * M.det < M.trace ^ 2 := by
      have h := hpos
      rw [planarDiscriminant_eq_trace_sq_sub_four_det] at h
      linarith
    exact ODE.charpoly_finTwo_stableNode hMtr hMdet hdisc
  · have hdisc : M.trace ^ 2 < 4 * M.det := by
      have h := hneg
      rw [planarDiscriminant_eq_trace_sq_sub_four_det] at h
      linarith
    exact ODE.charpoly_finTwo_stableFocus hMtr hdisc

/-- Local asymptotic stability of a planar equilibrium from the trace (`gq + fn < 0`) and
determinant (`0 < gq * fn - gn * fq`) criteria via
`ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz`. -/
theorem planarStability_isLocallyAsymptoticallyStable {F : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    {gq gn fq fn : ℝ} (hF0 : F p₀ = 0)
    (hF' : HasFDerivAt F (ODE.prodMatrixCLM (jacobianMat gq gn fq fn)) p₀)
    (htr : gq + fn < 0) (hdet : 0 < gq * fn - gn * fq) :
    ODE.IsLocallyAsymptoticallyStable F p₀ :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hF0 hF'
    (by simpa using htr) (by simpa using hdet)

/-- Slope representation of planar curl: `Curl(F) = g_q (-S_n^q) - f_n (-S_q^n)`. -/
theorem planarCurl_eq_slope_form {gq gn fq fn : ℝ} (hgq : gq ≠ 0) (hfn : fn ≠ 0) :
    planarCurl gn fq =
      gq * (-nullclineSlopeSecond gq gn) - fn * (-nullclineSlopeFirst fq fn) := by
  rw [planarCurl_apply, nullclineSlopeSecond_apply, nullclineSlopeFirst_apply]
  field_simp [hgq, hfn]

/-- Clockwise local rotation (`Curl(F) < 0`) in terms of nullcline slopes. -/
theorem planarCurl_neg_iff_slope_ineq {gq gn fq fn : ℝ}
    (hgq : gq ≠ 0) (hfn : fn ≠ 0) (hfq : fq ≠ 0) :
    (planarCurl gn fq < 0 ↔
      fn * nullclineSlopeFirst fq fn < gq * nullclineSlopeSecond gq gn) ∧
    (planarCurl gn fq < 0 ↔
      fn / nullclineSlopeSecond fq fn < gq * nullclineSlopeSecond gq gn) := by
  have h1 : planarCurl gn fq < 0 ↔
      fn * nullclineSlopeFirst fq fn < gq * nullclineSlopeSecond gq gn := by
    rw [planarCurl_eq_slope_form hgq hfn]
    constructor <;> intro h <;> linarith
  have h2 : nullclineSlopeFirst fq fn = 1 / nullclineSlopeSecond fq fn :=
    nullclineSlopeFirst_eq_inv_nullclineSlopeSecond hfq hfn
  refine ⟨h1, ?_⟩
  rw [h1, h2, mul_one_div]

/-- Figure 2 (`Trace.png`): along a transverse slice `φ` vanishing at a
nullcline point `x₀` with partial derivative `AA`, `AA < 0` yields an attracting nullcline (flow
points toward `x₀` on both sides) while `0 < AA` yields a repelling nullcline (flow points away
from `x₀` on both sides). -/
theorem nullcline_transverse_flow_attracting_repelling {φ : ℝ → ℝ} {x₀ AA : ℝ}
    (hφ0 : φ x₀ = 0) (hφ : HasDerivAt φ AA x₀) :
    (AA < 0 → ∃ δ > 0,
      (∀ x ∈ Set.Ioo (x₀ - δ) x₀, 0 < φ x) ∧
      (∀ x ∈ Set.Ioo x₀ (x₀ + δ), φ x < 0)) ∧
    (0 < AA → ∃ δ > 0,
      (∀ x ∈ Set.Ioo (x₀ - δ) x₀, φ x < 0) ∧
      (∀ x ∈ Set.Ioo x₀ (x₀ + δ), 0 < φ x)) := by
  have hneg_case : ∀ {ψ : ℝ → ℝ} {B : ℝ}, ψ x₀ = 0 → HasDerivAt ψ B x₀ → B < 0 →
      ∃ δ > 0, (∀ x ∈ Set.Ioo (x₀ - δ) x₀, 0 < ψ x) ∧
        (∀ x ∈ Set.Ioo x₀ (x₀ + δ), ψ x < 0) := by
    intro ψ B hψ0 hψ hB
    have htend : Filter.Tendsto (slope ψ x₀) (nhdsWithin x₀ {x₀}ᶜ) (nhds B) :=
      hasDerivAt_iff_tendsto_slope.mp hψ
    have hev : {x | slope ψ x₀ x < 0} ∈ nhdsWithin x₀ {x₀}ᶜ := htend (Iio_mem_nhds hB)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hsl : ∀ {x : ℝ}, x ≠ x₀ → |x - x₀| < δ → ψ x / (x - x₀) < 0 := by
      intro x hxne hdist
      have hmem : x ∈ Metric.ball x₀ δ ∩ ({x₀}ᶜ : Set ℝ) :=
        ⟨by rwa [Metric.mem_ball, Real.dist_eq], hxne⟩
      have hs : slope ψ x₀ x < 0 := hball hmem
      rwa [slope_def_field, hψ0, sub_zero] at hs
    refine ⟨δ, hδ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hsub : x - x₀ < 0 := by linarith [hx.2]
      have habs : |x - x₀| < δ := by
        rw [abs_of_neg hsub]
        linarith [hx.1]
      have hdiv := hsl (sub_ne_zero.mp hsub.ne) habs
      rcases div_neg_iff.mp hdiv with ⟨hnum, _⟩ | ⟨_, hden⟩
      · exact hnum
      · linarith
    · have hsub : 0 < x - x₀ := by linarith [hx.1]
      have habs : |x - x₀| < δ := by
        rw [abs_of_pos hsub]
        linarith [hx.2]
      have hdiv := hsl (sub_ne_zero.mp hsub.ne') habs
      rcases div_neg_iff.mp hdiv with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith
      · exact hnum
  refine ⟨hneg_case hφ0 hφ, fun hAA ↦ ?_⟩
  obtain ⟨δ, hδ, hL, hR⟩ := hneg_case (by simp [hφ0]) hφ.neg (neg_lt_zero.mpr hAA)
  exact ⟨δ, hδ, fun x hx ↦ by have h := hL x hx; dsimp at h; linarith,
    fun x hx ↦ by have h := hR x hx; dsimp at h; linarith⟩

/-! ### 6. Relative Isoclines and Figure 4 Regions A–D -/

/-- Multiplicative form of the relative isocline condition (`f p ≠ 0`). -/
theorem isRelativeIsocline_eq_mul_iff {f g : ℝ × ℝ → ℝ} {m : ℝ → ℝ} {p : ℝ × ℝ}
    (hf : f p ≠ 0) :
    IsRelativeIsocline f g m p ↔ DifferentiableAt ℝ m p.1 ∧ g p = f p * deriv m p.1 := by
  rw [isRelativeIsocline_iff]
  refine ⟨fun ⟨hm, _, h⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, h⟩ ↦ ⟨hm, hf, ?_⟩⟩
  · rw [← h]
    exact (mul_div_cancel₀ (g p) hf).symm
  · rw [h, mul_div_cancel_left₀ _ hf]

/-- If a point `p` lies on the relative isocline with respect to both `m₁` and `m₂`, then
`m₁` and `m₂` have equal derivatives at `p.1` (the point where nullclines are parallel in Fig. 4).
-/
theorem equal_slopes_at_relativeIsocline_inter {f g : ℝ × ℝ → ℝ} {m₁ m₂ : ℝ → ℝ} {p : ℝ × ℝ}
    (h₁ : IsRelativeIsocline f g m₁ p) (h₂ : IsRelativeIsocline f g m₂ p) :
    deriv m₁ p.1 = deriv m₂ p.1 := by
  rw [isRelativeIsocline_iff] at h₁ h₂
  exact h₁.2.2.symm.trans h₂.2.2

/-- Exact derivatives of the vertical gap `mq (n s) - q s` to the frequency nullcline and the
horizontal gap `mn (q s) - n s` to the density nullcline along a differentiable trajectory. -/
theorem channel_nullcline_gap_deriv {n q mq mn : ℝ → ℝ} {t fval gval sq mn' : ℝ}
    (hn : HasDerivAt n fval t) (hq : HasDerivAt q gval t) (hfval : fval ≠ 0)
    (hmq : HasDerivAt mq sq (n t)) (hmn : HasDerivAt mn mn' (q t)) (hmn' : mn' ≠ 0) :
    HasDerivAt (fun s ↦ mq (n s) - q s) (fval * (sq - gval / fval)) t ∧
    HasDerivAt (fun s ↦ mn (q s) - n s) (mn' * fval * (gval / fval - 1 / mn')) t := by
  refine ⟨?_, ?_⟩
  · exact ((hmq.comp t hn).sub hq).congr_deriv (by field_simp [hfval])
  · exact ((hmn.comp t hq).sub hn).congr_deriv (by field_simp [hfval, hmn'])

/-- Negative derivative at `t` implies strict forward contraction immediately after `t`. -/
theorem strictly_contracts_forward_of_hasDerivAt_neg {φ : ℝ → ℝ} {φ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hneg : φ' < 0) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ), φ s < φ t := by
  have htend : Filter.Tendsto (slope φ t) (nhdsWithin t {t}ᶜ) (nhds φ') :=
    hasDerivAt_iff_tendsto_slope.mp hφ
  have hev : {s | slope φ t s < 0} ∈ nhdsWithin t {t}ᶜ := htend (Iio_mem_nhds hneg)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun s ⟨hts, hstδ⟩ ↦ ?_⟩
  have hmem : s ∈ Metric.ball t δ ∩ ({t}ᶜ : Set ℝ) := by
    refine ⟨?_, hts.ne'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
    linarith
  have hsl : slope φ t s < 0 := hball hmem
  rw [slope_def_field, div_neg_iff] at hsl
  rcases hsl with ⟨_, hden⟩ | ⟨hnum, _⟩
  · linarith
  · linarith

/-- Positive derivative at `t` implies strict forward expansion immediately after `t`. -/
theorem strictly_expands_forward_of_hasDerivAt_pos {φ : ℝ → ℝ} {φ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hpos : 0 < φ') :
    ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ), φ t < φ s := by
  obtain ⟨δ, hδ, hcon⟩ :=
    strictly_contracts_forward_of_hasDerivAt_neg hφ.neg (neg_neg_iff_pos.mpr hpos)
  exact ⟨δ, hδ, fun s hs ↦ by have h := hcon s hs; dsimp at h; linarith⟩

/-- Classification of the four Figure 4 (`Figure:Subnullclines`) regions A, B, C, and D via the
signs of the vertical and horizontal nullcline gap derivatives:
- Region A: `sq < gval / fval` and `1 / mn' < gval / fval` (attract frequency, repel density).
- Region B: `gval / fval < sq` and `gval / fval < 1 / mn'` (repel frequency, attract density).
- Region C: `1 / mn' < gval / fval < sq` (repel both nullclines).
- Region D: `sq < gval / fval < 1 / mn'` (attract both nullclines). -/
theorem channel_regions_A_B_C_D {n q mq mn : ℝ → ℝ} {t fval gval sq mn' : ℝ}
    (hn : HasDerivAt n fval t) (hq : HasDerivAt q gval t) (hfval : 0 < fval)
    (hmq : HasDerivAt mq sq (n t)) (hmn : HasDerivAt mn mn' (q t)) (hmn' : 0 < mn') :
    let vGap := fun s ↦ mq (n s) - q s
    let hGap := fun s ↦ mn (q s) - n s
    ((sq < gval / fval ∧ 1 / mn' < gval / fval) ↔ deriv vGap t < 0 ∧ 0 < deriv hGap t) ∧
    ((gval / fval < sq ∧ gval / fval < 1 / mn') ↔ 0 < deriv vGap t ∧ deriv hGap t < 0) ∧
    ((1 / mn' < gval / fval ∧ gval / fval < sq) ↔ 0 < deriv vGap t ∧ 0 < deriv hGap t) ∧
    ((sq < gval / fval ∧ gval / fval < 1 / mn') ↔ deriv vGap t < 0 ∧ deriv hGap t < 0) := by
  intro vGap hGap
  obtain ⟨hv, hh⟩ := channel_nullcline_gap_deriv hn hq hfval.ne' hmq hmn hmn'.ne'
  have hv_deriv : deriv vGap t = fval * (sq - gval / fval) := hv.deriv
  have hh_deriv : deriv hGap t = mn' * fval * (gval / fval - 1 / mn') := hh.deriv
  have hmnf : 0 < mn' * fval := mul_pos hmn' hfval
  have hv_neg : deriv vGap t < 0 ↔ sq < gval / fval := by
    rw [hv_deriv, mul_neg_iff_of_pos_left hfval, sub_neg]
  have hv_pos : 0 < deriv vGap t ↔ gval / fval < sq := by
    rw [hv_deriv, mul_pos_iff_of_pos_left hfval, sub_pos]
  have hh_neg : deriv hGap t < 0 ↔ gval / fval < 1 / mn' := by
    rw [hh_deriv, mul_neg_iff_of_pos_left hmnf, sub_neg]
  have hh_pos : 0 < deriv hGap t ↔ 1 / mn' < gval / fval := by
    rw [hh_deriv, mul_pos_iff_of_pos_left hmnf, sub_pos]
  exact ⟨(and_congr hv_neg hh_pos).symm, (and_congr hv_pos hh_neg).symm,
    (and_congr hh_pos hv_pos).symm.trans and_comm, (and_congr hv_neg hh_neg).symm⟩

/-- Forward-time contraction and expansion of the vertical frequency-nullcline gap
`mq (n s) - q s` and horizontal density-nullcline gap `mn (q s) - n s` across Figure 4
regions A–D (`Figure:Subnullclines`). -/
theorem channel_regions_forward_gaps {n q mq mn : ℝ → ℝ} {t fval gval sq mn' : ℝ}
    (hn : HasDerivAt n fval t) (hq : HasDerivAt q gval t) (hfval : 0 < fval)
    (hmq : HasDerivAt mq sq (n t)) (hmn : HasDerivAt mn mn' (q t)) (hmn' : 0 < mn') :
    let vGap := fun s ↦ mq (n s) - q s
    let hGap := fun s ↦ mn (q s) - n s
    ((sq < gval / fval ∧ 1 / mn' < gval / fval) →
      ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ), vGap s < vGap t ∧ hGap t < hGap s) ∧
    ((gval / fval < sq ∧ gval / fval < 1 / mn') →
      ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ), vGap t < vGap s ∧ hGap s < hGap t) ∧
    ((1 / mn' < gval / fval ∧ gval / fval < sq) →
      ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ), vGap t < vGap s ∧ hGap t < hGap s) ∧
    ((sq < gval / fval ∧ gval / fval < 1 / mn') →
      ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ), vGap s < vGap t ∧ hGap s < hGap t) := by
  intro vGap hGap
  obtain ⟨hv, hh⟩ := channel_nullcline_gap_deriv hn hq hfval.ne' hmq hmn hmn'.ne'
  have hmnf : 0 < mn' * fval := mul_pos hmn' hfval
  refine ⟨fun ⟨hA1, hA2⟩ ↦ ?_, fun ⟨hB1, hB2⟩ ↦ ?_, fun ⟨hC1, hC2⟩ ↦ ?_, fun ⟨hD1, hD2⟩ ↦ ?_⟩
  · obtain ⟨δ₁, hδ₁, h1⟩ := strictly_contracts_forward_of_hasDerivAt_neg hv
      ((mul_neg_iff_of_pos_left hfval).mpr (sub_neg.mpr hA1))
    obtain ⟨δ₂, hδ₂, h2⟩ := strictly_expands_forward_of_hasDerivAt_pos hh
      (mul_pos hmnf (sub_pos.mpr hA2))
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s ⟨hts, hst⟩ ↦
      ⟨h1 s ⟨hts, hst.trans_le (by linarith [min_le_left δ₁ δ₂])⟩,
       h2 s ⟨hts, hst.trans_le (by linarith [min_le_right δ₁ δ₂])⟩⟩⟩
  · obtain ⟨δ₁, hδ₁, h1⟩ := strictly_expands_forward_of_hasDerivAt_pos hv
      (mul_pos hfval (sub_pos.mpr hB1))
    obtain ⟨δ₂, hδ₂, h2⟩ := strictly_contracts_forward_of_hasDerivAt_neg hh
      ((mul_neg_iff_of_pos_left hmnf).mpr (sub_neg.mpr hB2))
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s ⟨hts, hst⟩ ↦
      ⟨h1 s ⟨hts, hst.trans_le (by linarith [min_le_left δ₁ δ₂])⟩,
       h2 s ⟨hts, hst.trans_le (by linarith [min_le_right δ₁ δ₂])⟩⟩⟩
  · obtain ⟨δ₁, hδ₁, h1⟩ := strictly_expands_forward_of_hasDerivAt_pos hv
      (mul_pos hfval (sub_pos.mpr hC2))
    obtain ⟨δ₂, hδ₂, h2⟩ := strictly_expands_forward_of_hasDerivAt_pos hh
      (mul_pos hmnf (sub_pos.mpr hC1))
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s ⟨hts, hst⟩ ↦
      ⟨h1 s ⟨hts, hst.trans_le (by linarith [min_le_left δ₁ δ₂])⟩,
       h2 s ⟨hts, hst.trans_le (by linarith [min_le_right δ₁ δ₂])⟩⟩⟩
  · obtain ⟨δ₁, hδ₁, h1⟩ := strictly_contracts_forward_of_hasDerivAt_neg hv
      ((mul_neg_iff_of_pos_left hfval).mpr (sub_neg.mpr hD1))
    obtain ⟨δ₂, hδ₂, h2⟩ := strictly_contracts_forward_of_hasDerivAt_neg hh
      ((mul_neg_iff_of_pos_left hmnf).mpr (sub_neg.mpr hD2))
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s ⟨hts, hst⟩ ↦
      ⟨h1 s ⟨hts, hst.trans_le (by linarith [min_le_left δ₁ δ₂])⟩,
       h2 s ⟨hts, hst.trans_le (by linarith [min_le_right δ₁ δ₂])⟩⟩⟩

end Papers.arxiv_2606_07372
