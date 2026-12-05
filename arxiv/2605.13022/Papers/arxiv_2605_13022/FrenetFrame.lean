module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A necessary condition for
   cylindrical curves in terms of curvature and torsion", arXiv:2605.13022v1,
   https://arxiv.org/abs/2605.13022v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13022.Defs

import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Frenet Frame Direction Cosines and Cylinder Radial Decomposition

This module establishes the Frenet–Serret frame decomposition of the cylinder axis direction
cosines, the radial projection coefficients $A$ and $B$ in the normal–binormal plane, regularity and
differentiability of Frenet curvature and torsion, and the coupled direction-cosine differential
equation `\eqref{ab33}` on a circular cylinder, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.13022».axis_eq_cosines`,
  `Papers.«arxiv-2605.13022».cosAlpha_sq_add_cosBeta_sq_add_cosGamma_sq`,
  `Papers.«arxiv-2605.13022».cosGamma_sq_eq`,
  `Papers.«arxiv-2605.13022».cosGamma_eq_sqrt_or_neg_sqrt`:
  Frenet frame expansion and unit-norm relations for the axis direction cosines.
- `Papers.«arxiv-2605.13022».hasDerivAt_cosAlpha`,
  `Papers.«arxiv-2605.13022».hasDerivAt_cosBeta`,
  `Papers.«arxiv-2605.13022».hasDerivAt_cosGamma`:
  Frenet derivatives `\eqref{ss}` of the direction cosines.
- `Papers.«arxiv-2605.13022».cylCoeffA`, `Papers.«arxiv-2605.13022».cylCoeffB`,
  `Papers.«arxiv-2605.13022».sub_proj_eq_frame`,
  `Papers.«arxiv-2605.13022».cylCoeffA_sq_add_cylCoeffB_sq`,
  `Papers.«arxiv-2605.13022».hasDerivAt_cylCoeffA`,
  `Papers.«arxiv-2605.13022».hasDerivAt_cylCoeffB`,
  `Papers.«arxiv-2605.13022».cylCoeffA_eq_neg_fundamentalPsi_div`,
  `Papers.«arxiv-2605.13022».cylindrical_direction_cosine_ode`:
  radial projection coefficients, their differential equations `\eqref{ab1}`–`\eqref{ab33}`, and
  the triviality identity `A A' + B B' = 0`.
- `Papers.«arxiv-2605.13022».contDiffAt_frenetCurvature`,
  `Papers.«arxiv-2605.13022».hasDerivAt_frenetCurvature`,
  `Papers.«arxiv-2605.13022».hasDerivAt_deriv_frenetCurvature`,
  `Papers.«arxiv-2605.13022».continuousAt_frenetTorsion`,
  `Papers.«arxiv-2605.13022».contDiffAt_frenetTorsion`,
  `Papers.«arxiv-2605.13022».hasDerivAt_frenetTorsion`:
  regularity and arc-length differentiability of $\kappa$ and $\tau$.

## Source correspondence

- `\eqref{eqa}`, `\eqref{ss}`, `\eqref{cog}` (`cylindrical-curve-revised.tex:149-158, 221`):
  `axis_eq_cosines`, `hasDerivAt_cosAlpha`, `hasDerivAt_cosBeta`, `hasDerivAt_cosGamma`,
  `cosGamma_sq_eq`, `cosGamma_eq_sqrt_or_neg_sqrt`.
- `\eqref{eq1}`–`\eqref{eq4}`, `\eqref{ab1}`–`\eqref{ab33}`, and Remark at lines 225–229
  (`cylindrical-curve-revised.tex:167-229`):
  `inner_curveTangent_sub_proj_inner`, `inner_curveTangent_sub_proj_eq_zero`, `sub_proj_eq_frame`,
  `cylCoeffA`, `cylCoeffB`, `cylCoeffA_sq_add_cylCoeffB_sq`,
  `cylCoeffA_mul_cosBeta_add_cylCoeffB_mul_cosGamma`, `hasDerivAt_cylCoeffA`,
  `hasDerivAt_cylCoeffB`, `cylCoeffA_eq_neg_fundamentalPsi_div`, `frenetTorsion_mul_cylCoeffB_eq`,
  `cylCoeffA_mul_deriv_add_cylCoeffB_mul_deriv`, `cylindrical_direction_cosine_ode`.
-/

public section

open InnerProductGeometry Set
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2605_13022

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Direction Cosines and Frenet Frame Decomposition -/

/-- Expansion of the axis vector $\mathbf{a}$ in the Frenet frame using direction cosines. -/
theorem axis_eq_cosines {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hreg : deriv r s ≠ 0) (hacc : curveNormalAccel r s ≠ 0) :
    a = cosAlpha r a s • curveTangent r s + cosBeta r a s • principalNormal r s +
      cosGamma r a s • curveBinormal r s := by
  rw [cosAlpha_def, cosBeta_def, cosGamma_def]
  exact (isRightHandedFrame3_frenetFrame hreg hacc).eq_inner_smul_add a

/-- Pythagorean identity for the Frenet direction cosines of a unit vector $\mathbf{a}$. -/
theorem cosAlpha_sq_add_cosBeta_sq_add_cosGamma_sq {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (ha : ‖a‖ = 1) (hκ : 0 < frenetCurvature r s) :
    cosAlpha r a s ^ 2 + cosBeta r a s ^ 2 + cosGamma r a s ^ 2 = 1 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hexp := axis_eq_cosines hreg hacc (a := a)
  have hsq : ⟪cosAlpha r a s • curveTangent r s + cosBeta r a s • principalNormal r s +
      cosGamma r a s • curveBinormal r s,
      cosAlpha r a s • curveTangent r s + cosBeta r a s • principalNormal r s +
      cosGamma r a s • curveBinormal r s⟫ = 1 := by
    rw [← hexp, real_inner_self_eq_norm_sq, ha, one_pow]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_t_t, hf.inner_n_n, hf.inner_b_b, hf.inner_t_n, hf.inner_n_t, hf.inner_t_b,
    hf.inner_b_t, hf.inner_n_b, hf.inner_b_n] at hsq
  linarith

/-- Squared identity $\cos^2 \gamma = 1 - \cos^2 \alpha - \cos^2 \beta$. -/
theorem cosGamma_sq_eq {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (ha : ‖a‖ = 1) (hκ : 0 < frenetCurvature r s) :
    cosGamma r a s ^ 2 = 1 - cosAlpha r a s ^ 2 - cosBeta r a s ^ 2 := by
  linarith [cosAlpha_sq_add_cosBeta_sq_add_cosGamma_sq (r := r) ha hκ]

/-- Signed radical expression for $\cos \gamma$ in terms of $\cos \alpha$ and $\cos \beta$. -/
theorem cosGamma_eq_sqrt_or_neg_sqrt {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (ha : ‖a‖ = 1) (hκ : 0 < frenetCurvature r s) :
    cosGamma r a s = √(1 - cosAlpha r a s ^ 2 - cosBeta r a s ^ 2) ∨
      cosGamma r a s = -√(1 - cosAlpha r a s ^ 2 - cosBeta r a s ^ 2) := by
  have hsq := cosGamma_sq_eq (r := r) ha hκ
  have hnonneg : 0 ≤ 1 - cosAlpha r a s ^ 2 - cosBeta r a s ^ 2 := by
    rw [← hsq]; exact sq_nonneg _
  rw [← Real.sq_sqrt hnonneg] at hsq
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- Derivative of $\cos \alpha$ for a $C^2$ unit-speed curve (`HasDerivAt` form). -/
theorem hasDerivAt_cosAlpha {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 2 r s) (hunit : ‖deriv r s‖ = 1) :
    HasDerivAt (cosAlpha r a) (frenetCurvature r s * cosBeta r a s) s := by
  have hreg : deriv r s ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  have ht := (hasDerivAt_curveTangent hr hreg).inner ℝ (hasDerivAt_const s a)
  rw [show (fun t ↦ ⟪curveTangent r t, a⟫) = cosAlpha r a from
    funext fun t ↦ (cosAlpha_def r a t).symm] at ht
  refine ht.congr_deriv ?_
  rw [inner_zero_right, zero_add, hunit, one_mul, real_inner_smul_left, cosBeta_def]

/-- Derivative of $\cos \alpha$ for a $C^2$ unit-speed curve. -/
theorem deriv_cosAlpha {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 2 r s) (hunit : ‖deriv r s‖ = 1) :
    deriv (cosAlpha r a) s = frenetCurvature r s * cosBeta r a s :=
  (hasDerivAt_cosAlpha hr hunit).deriv

/-- Derivative of $\cos \beta$ for a $C^3$ unit-speed curve (`HasDerivAt` form). -/
theorem hasDerivAt_cosBeta {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 3 r s) (hunit : ‖deriv r s‖ = 1) (hκ : 0 < frenetCurvature r s) :
    HasDerivAt (cosBeta r a)
      (-frenetCurvature r s * cosAlpha r a s + frenetTorsion r s * cosGamma r a s) s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hn := (hasDerivAt_principalNormal hr hreg hacc).inner ℝ (hasDerivAt_const s a)
  rw [show (fun t ↦ ⟪principalNormal r t, a⟫) = cosBeta r a from
    funext fun t ↦ (cosBeta_def r a t).symm] at hn
  refine hn.congr_deriv ?_
  rw [inner_zero_right, zero_add, hunit, one_mul, one_mul, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, cosAlpha_def, cosGamma_def]

/-- Derivative of $\cos \beta$ for a $C^3$ unit-speed curve. -/
theorem deriv_cosBeta {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 3 r s) (hunit : ‖deriv r s‖ = 1) (hκ : 0 < frenetCurvature r s) :
    deriv (cosBeta r a) s =
      -frenetCurvature r s * cosAlpha r a s + frenetTorsion r s * cosGamma r a s :=
  (hasDerivAt_cosBeta hr hunit hκ).deriv

/-- Derivative of $\cos \gamma$ for a $C^3$ unit-speed curve (`HasDerivAt` form). -/
theorem hasDerivAt_cosGamma {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 3 r s) (hunit : ‖deriv r s‖ = 1) (hκ : 0 < frenetCurvature r s) :
    HasDerivAt (cosGamma r a) (-frenetTorsion r s * cosBeta r a s) s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hb := (hasDerivAt_curveBinormal hr hreg hacc).inner ℝ (hasDerivAt_const s a)
  rw [show (fun t ↦ ⟪curveBinormal r t, a⟫) = cosGamma r a from
    funext fun t ↦ (cosGamma_def r a t).symm] at hb
  refine hb.congr_deriv ?_
  rw [inner_zero_right, zero_add, hunit, one_mul, real_inner_smul_left, cosBeta_def]

/-- Derivative of $\cos \gamma$ for a $C^3$ unit-speed curve. -/
theorem deriv_cosGamma {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 3 r s) (hunit : ‖deriv r s‖ = 1) (hκ : 0 < frenetCurvature r s) :
    deriv (cosGamma r a) s = -frenetTorsion r s * cosBeta r a s :=
  (hasDerivAt_cosGamma hr hunit hκ).deriv

/-! ### Cylinder Radial Projection and Frenet Frame Components -/

/-- Principal-normal component $A(s) = \langle \mathbf{r}(s) - \langle \mathbf{r}(s), \mathbf{a}
\rangle \mathbf{a}, \mathbf{n}(s) \rangle$ of the radial projection onto $\mathbf{a}^\perp$. -/
noncomputable def cylCoeffA (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) : ℝ :=
  ⟪r s - ⟪r s, a⟫ • a, principalNormal r s⟫

/-- Definitional unfolding of `cylCoeffA`. -/
lemma cylCoeffA_def (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) :
    cylCoeffA r a s = ⟪r s - ⟪r s, a⟫ • a, principalNormal r s⟫ := by
  rfl

/-- Expanded formula for `cylCoeffA` in terms of `cosBeta`. -/
lemma cylCoeffA_eq (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) :
    cylCoeffA r a s = ⟪r s, principalNormal r s⟫ - cosBeta r a s * ⟪r s, a⟫ := by
  rw [cylCoeffA_def, inner_sub_left, real_inner_smul_left,
    show ⟪a, principalNormal r s⟫ = cosBeta r a s by rw [real_inner_comm, cosBeta_def]]
  ring

/-- Binormal component $B(s) = \langle \mathbf{r}(s) - \langle \mathbf{r}(s), \mathbf{a} \rangle
\mathbf{a}, \mathbf{b}(s) \rangle$ of the radial projection onto $\mathbf{a}^\perp$. -/
noncomputable def cylCoeffB (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) : ℝ :=
  ⟪r s - ⟪r s, a⟫ • a, curveBinormal r s⟫

/-- Definitional unfolding of `cylCoeffB`. -/
lemma cylCoeffB_def (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) :
    cylCoeffB r a s = ⟪r s - ⟪r s, a⟫ • a, curveBinormal r s⟫ := by
  rfl

/-- Expanded formula for `cylCoeffB` in terms of `cosGamma`. -/
lemma cylCoeffB_eq (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) :
    cylCoeffB r a s = ⟪r s, curveBinormal r s⟫ - cosGamma r a s * ⟪r s, a⟫ := by
  rw [cylCoeffB_def, inner_sub_left, real_inner_smul_left,
    show ⟪a, curveBinormal r s⟫ = cosGamma r a s by rw [real_inner_comm, cosGamma_def]]
  ring

/-- Differentiating the cylinder equation gives $\langle \mathbf{t}, \mathbf{r} \rangle -
\langle \mathbf{r}, \mathbf{a} \rangle \cos \alpha = 0$. -/
theorem inner_curveTangent_sub_proj_inner {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : DifferentiableAt ℝ r s) :
    ⟪curveTangent r s, r s⟫ - ⟪r s, a⟫ * cosAlpha r a s = 0 := by
  have hf : HasDerivAt (fun t ↦ ‖r t‖ ^ 2 - ⟪r t, a⟫ ^ 2)
      (2 * ⟪r s, deriv r s⟫ - 2 * ⟪r s, a⟫ * ⟪deriv r s, a⟫) s := by
    have h1 := hr.hasDerivAt.norm_sq
    have h2 : HasDerivAt (fun t ↦ ⟪r t, a⟫ ^ 2) (2 * ⟪r s, a⟫ * ⟪deriv r s, a⟫) s := by
      refine ((hr.hasDerivAt.inner ℝ (hasDerivAt_const s a)).pow 2).congr_deriv ?_
      rw [inner_zero_right, zero_add, Nat.cast_ofNat, pow_one, mul_assoc]
    exact h1.sub h2
  have hev : (fun t ↦ ‖r t‖ ^ 2 - ⟪r t, a⟫ ^ 2) =ᶠ[nhds s] fun _ ↦ ρ ^ 2 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦
      mem_circularCylinder_iff.mp (hcyl t ht)
  have h0 := hf.unique ((hasDerivAt_const s (ρ ^ 2)).congr_of_eventuallyEq hev)
  have hraw : ⟪deriv r s, r s⟫ - ⟪r s, a⟫ * ⟪deriv r s, a⟫ = 0 := by
    rw [real_inner_comm (deriv r s) (r s)] at h0
    linarith
  rw [cosAlpha_def, curveTangent_def, real_inner_smul_left, real_inner_smul_left]
  calc
    ‖deriv r s‖⁻¹ * ⟪deriv r s, r s⟫ - ⟪r s, a⟫ * (‖deriv r s‖⁻¹ * ⟪deriv r s, a⟫)
      = ‖deriv r s‖⁻¹ * (⟪deriv r s, r s⟫ - ⟪r s, a⟫ * ⟪deriv r s, a⟫) := by ring
    _ = 0 := by rw [hraw, mul_zero]

/-- Orthogonality of the unit tangent to the radial projection
$\mathbf{r}(s) - \langle \mathbf{r}(s), \mathbf{a} \rangle \mathbf{a}$. -/
theorem inner_curveTangent_sub_proj_eq_zero {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : DifferentiableAt ℝ r s) :
    ⟪curveTangent r s, r s - ⟪r s, a⟫ • a⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right,
    show ⟪curveTangent r s, a⟫ = cosAlpha r a s from (cosAlpha_def r a s).symm]
  exact inner_curveTangent_sub_proj_inner hs hcyl hr

/-- Frame decomposition $\mathbf{r} - \langle \mathbf{r}, \mathbf{a} \rangle \mathbf{a} =
A \mathbf{n} + B \mathbf{b}$ in the normal–binormal plane. -/
theorem sub_proj_eq_frame {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : DifferentiableAt ℝ r s) (hκ : 0 < frenetCurvature r s) :
    r s - ⟪r s, a⟫ • a = cylCoeffA r a s • principalNormal r s +
      cylCoeffB r a s • curveBinormal r s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hexp := (isRightHandedFrame3_frenetFrame hreg hacc).eq_inner_smul_add (r s - ⟪r s, a⟫ • a)
  rw [inner_curveTangent_sub_proj_eq_zero hs hcyl hr, zero_smul, zero_add,
    show ⟪principalNormal r s, r s - ⟪r s, a⟫ • a⟫ = cylCoeffA r a s by
      rw [cylCoeffA_def, real_inner_comm],
    show ⟪curveBinormal r s, r s - ⟪r s, a⟫ • a⟫ = cylCoeffB r a s by
      rw [cylCoeffB_def, real_inner_comm]] at hexp
  exact hexp

/-- Sum of squares $A(s)^2 + B(s)^2 = \rho^2$ along the cylinder. -/
theorem cylCoeffA_sq_add_cylCoeffB_sq {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : DifferentiableAt ℝ r s) (hκ : 0 < frenetCurvature r s) :
    cylCoeffA r a s ^ 2 + cylCoeffB r a s ^ 2 = ρ ^ 2 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hnorm_rad : ‖r s - ⟪r s, a⟫ • a‖ ^ 2 = ρ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      haa, real_inner_comm (r s) a, real_inner_self_eq_norm_sq]
    have hm := mem_circularCylinder_iff.mp (hcyl s hs)
    linarith
  have hframe := sub_proj_eq_frame hs hcyl hr hκ
  rw [← hnorm_rad, hframe, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, hf.inner_n_n, hf.inner_b_b, hf.inner_n_b, hf.inner_b_n]
  ring

/-- Orthogonality relation $A \cos \beta + B \cos \gamma = 0$. -/
theorem cylCoeffA_mul_cosBeta_add_cylCoeffB_mul_cosGamma {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : DifferentiableAt ℝ r s) (hκ : 0 < frenetCurvature r s) :
    cylCoeffA r a s * cosBeta r a s + cylCoeffB r a s * cosGamma r a s = 0 := by
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have h0 : ⟪r s - ⟪r s, a⟫ • a, a⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, haa]; ring
  rw [sub_proj_eq_frame hs hcyl hr hκ, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, ← cosBeta_def, ← cosGamma_def] at h0
  exact h0

/-- Derivative formula $A' = \tau B - \cos \alpha \cos \beta$ (`HasDerivAt` form). -/
theorem hasDerivAt_cylCoeffA {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffAt ℝ 3 r s) (hunit : ‖deriv r s‖ = 1) (hκ : 0 < frenetCurvature r s) :
    HasDerivAt (cylCoeffA r a)
      (frenetTorsion r s * cylCoeffB r a s - cosAlpha r a s * cosBeta r a s) s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hr1 : DifferentiableAt ℝ r s := hr.differentiableAt (by norm_num)
  have hN := hasDerivAt_principalNormal hr hreg hacc
  have hin1 := hr1.hasDerivAt.inner ℝ hN
  have hin2 := (hasDerivAt_cosBeta (a := a) hr hunit hκ).mul
    (hr1.hasDerivAt.inner ℝ (hasDerivAt_const s a))
  have hsub := (hin1.sub hin2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ cylCoeffA_eq r a t)
  refine hsub.congr_deriv ?_
  have hdt : deriv r s = curveTangent r s := by rw [curveTangent_def, hunit, inv_one, one_smul]
  have heq1 := inner_curveTangent_sub_proj_inner hs hcyl hr1
  rw [hunit, one_mul, one_mul, hdt, inner_curveTangent_principalNormal, add_zero, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, inner_zero_right, zero_add,
    real_inner_comm (curveTangent r s) (r s),
    show ⟪curveTangent r s, a⟫ = cosAlpha r a s from (cosAlpha_def r a s).symm, cylCoeffB_eq]
  linear_combination -frenetCurvature r s * heq1

/-- Derivative formula $B' = -\tau A - \cos \gamma \cos \alpha$ (`HasDerivAt` form). -/
theorem hasDerivAt_cylCoeffB {r : ℝ → ℝ³} {a : ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 3 r s) (hunit : ‖deriv r s‖ = 1) (hκ : 0 < frenetCurvature r s) :
    HasDerivAt (cylCoeffB r a)
      (-frenetTorsion r s * cylCoeffA r a s - cosGamma r a s * cosAlpha r a s) s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hr1 : DifferentiableAt ℝ r s := hr.differentiableAt (by norm_num)
  have hB := hasDerivAt_curveBinormal hr hreg hacc
  have hin1 := hr1.hasDerivAt.inner ℝ hB
  have hin2 := (hasDerivAt_cosGamma (a := a) hr hunit hκ).mul
    (hr1.hasDerivAt.inner ℝ (hasDerivAt_const s a))
  have hsub := (hin1.sub hin2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ cylCoeffB_eq r a t)
  refine hsub.congr_deriv ?_
  have hdt : deriv r s = curveTangent r s := by rw [curveTangent_def, hunit, inv_one, one_smul]
  rw [hunit, one_mul, hdt, inner_curveTangent_curveBinormal, add_zero, real_inner_smul_right,
    inner_zero_right, zero_add,
    show ⟪curveTangent r s, a⟫ = cosAlpha r a s from (cosAlpha_def r a s).symm, cylCoeffA_eq]
  ring

/-- Differentiating the cylindrical orthogonality relation gives $\kappa A + \psi = 0$. -/
theorem frenetCurvature_mul_cylCoeffA_add_fundamentalPsi {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 2 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1) :
    frenetCurvature r s * cylCoeffA r a s + fundamentalPsi r a s = 0 := by
  have hrs : ContDiffAt ℝ 2 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hr1 : DifferentiableAt ℝ r s := hrs.differentiableAt (by norm_num)
  have hus : ‖deriv r s‖ = 1 := hunit s hs
  have hreg : deriv r s ≠ 0 := norm_ne_zero_iff.mp (by rw [hus]; exact one_ne_zero)
  have hT := hasDerivAt_curveTangent hrs hreg
  have h1 := hT.inner ℝ hr1.hasDerivAt
  have h2 := (hr1.hasDerivAt.inner ℝ (hasDerivAt_const s a)).mul
    (hasDerivAt_cosAlpha (a := a) hrs hus)
  have hsub := h1.sub h2
  have hev : (fun t ↦ ⟪curveTangent r t, r t⟫ - ⟪r t, a⟫ * cosAlpha r a t) =ᶠ[nhds s]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have hrt : DifferentiableAt ℝ r t := (hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
      (by norm_num)
    exact inner_curveTangent_sub_proj_inner ht hcyl hrt
  have h0 := hsub.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
  have hdt : deriv r s = curveTangent r s := by rw [curveTangent_def, hus, inv_one, one_smul]
  rw [hus, one_mul, real_inner_smul_left, hdt, real_inner_self_eq_norm_sq,
    norm_curveTangent hreg, one_pow, inner_zero_right, zero_add,
    show ⟪curveTangent r s, a⟫ = cosAlpha r a s from (cosAlpha_def r a s).symm] at h0
  rw [cylCoeffA_eq, fundamentalPsi_def, real_inner_comm (principalNormal r s) (r s)]
  linarith

/-- Principal-normal component $A = -\psi / \kappa$ when $\kappa \neq 0$. -/
theorem cylCoeffA_eq_neg_fundamentalPsi_div {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 2 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : frenetCurvature r s ≠ 0) :
    cylCoeffA r a s = -(fundamentalPsi r a s / frenetCurvature r s) := by
  have h := frenetCurvature_mul_cylCoeffA_add_fundamentalPsi hs hcyl hr hunit
  field_simp [hκ]
  linarith

/-- Expressing $\tau B = A' + \cos \alpha \cos \beta$ from the $A'$ equation. -/
theorem frenetTorsion_mul_cylCoeffB_eq {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffAt ℝ 3 r s) (hunit : ‖deriv r s‖ = 1) (hκ : 0 < frenetCurvature r s) :
    frenetTorsion r s * cylCoeffB r a s =
      deriv (cylCoeffA r a) s + cosAlpha r a s * cosBeta r a s := by
  rw [(hasDerivAt_cylCoeffA hs hcyl hr hunit hκ).deriv]
  ring

/-- The radial derivative combination $A A' + B B'$ vanishes identically on a circular cylinder. -/
theorem cylCoeffA_mul_deriv_add_cylCoeffB_mul_deriv {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffAt ℝ 3 r s) (hunit : ‖deriv r s‖ = 1) (hκ : 0 < frenetCurvature r s) :
    cylCoeffA r a s * deriv (cylCoeffA r a) s + cylCoeffB r a s * deriv (cylCoeffB r a) s = 0 := by
  rw [(hasDerivAt_cylCoeffA hs hcyl hr hunit hκ).deriv,
    (hasDerivAt_cylCoeffB hr hunit hκ).deriv]
  have hab := cylCoeffA_mul_cosBeta_add_cylCoeffB_mul_cosGamma ha hs hcyl
    (hr.differentiableAt (by norm_num)) hκ
  linear_combination -cosAlpha r a s * hab

/-! ### Regularity and Derivatives of Curvature and Torsion -/

private lemma contDiffAt_cross3_local {n : ℕ∞ω} {f g : ℝ → ℝ³} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hg : ContDiffAt ℝ n g s) :
    ContDiffAt ℝ n (fun t ↦ cross3 (f t) (g t)) s := by
  have hfi := contDiffAt_euclidean.mp hf
  have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiffAt ℝ n (fun t ↦ (cross3 (f t) (g t)).ofLp 0) s
    exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ cross3_apply_zero (f t) (g t))
  · change ContDiffAt ℝ n (fun t ↦ (cross3 (f t) (g t)).ofLp 1) s
    exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ cross3_apply_one (f t) (g t))
  · change ContDiffAt ℝ n (fun t ↦ (cross3 (f t) (g t)).ofLp 2) s
    exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ cross3_apply_two (f t) (g t))

/-- For a $C^{m+2}$ unit-speed curve near $s$ with $\kappa(s) > 0$, $\kappa$ is $C^m$ at $s$. -/
theorem contDiffAt_frenetCurvature {r : ℝ → ℝ³} {s : ℝ} {m : ℕ}
    (hr : ContDiffAt ℝ ((m + 2 : ℕ) : ℕ∞ω) r s)
    (hunit : ∀ᶠ t in nhds s, ‖deriv r t‖ = 1) (hκ : 0 < frenetCurvature r s) :
    ContDiffAt ℝ m (frenetCurvature r) s := by
  have h2m : (2 : ℕ∞ω) ≤ ((m + 2 : ℕ) : ℕ∞ω) := by norm_cast; omega
  have hr2 : ContDiffAt ℝ 2 r s := hr.of_le h2m
  have hd1 : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) (deriv r) s := hr.derivWithin (by norm_cast)
  have hd2 : ContDiffAt ℝ (m : ℕ∞ω) (deriv (deriv r)) s := hd1.derivWithin (by norm_cast)
  have hne : deriv (deriv r) s ≠ 0 := by
    rw [← norm_ne_zero_iff, ← frenetCurvature_of_unitSpeed hr2 hunit]; exact hκ.ne'
  refine (hd2.norm ℝ hne).congr_of_eventuallyEq ?_
  filter_upwards [(hr2.eventually (by simp)), hunit.eventually_nhds] with t hrt hut
  exact frenetCurvature_of_unitSpeed hrt hut

/-- Derivative of curvature (`HasDerivAt`) for a $C^3$ unit-speed curve with $\kappa(s) > 0$. -/
theorem hasDerivAt_frenetCurvature {r : ℝ → ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 3 r s) (hunit : ∀ᶠ t in nhds s, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    HasDerivAt (frenetCurvature r) (deriv (frenetCurvature r) s) s :=
  ((contDiffAt_frenetCurvature (m := 1) hr hunit hκ).differentiableAt one_ne_zero).hasDerivAt

/-- Second derivative of curvature (`HasDerivAt` for $\kappa'$) for a $C^4$ unit-speed curve. -/
theorem hasDerivAt_deriv_frenetCurvature {r : ℝ → ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 4 r s) (hunit : ∀ᶠ t in nhds s, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    HasDerivAt (deriv (frenetCurvature r)) (deriv (deriv (frenetCurvature r)) s) s := by
  have hc2 : ContDiffAt ℝ 2 (frenetCurvature r) s :=
    contDiffAt_frenetCurvature (m := 2) hr hunit hκ
  exact ((hc2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt

private lemma eventually_frenet_regular_of_pos {r : ℝ → ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 3 r s) (hreg : deriv r s ≠ 0) (hacc : curveNormalAccel r s ≠ 0) :
    ∀ᶠ t in nhds s, ContDiffAt ℝ 3 r t ∧ deriv r t ≠ 0 ∧ curveNormalAccel r t ≠ 0 := by
  have hd1 : ContDiffAt ℝ 2 (deriv r) s := hr.derivWithin (m := 2) (by norm_num)
  have hd2 : ContDiffAt ℝ 1 (deriv (deriv r)) s := hd1.derivWithin (m := 1) (by norm_num)
  have hW := (contDiffAt_cross3_local (hd1.of_le (by norm_num)) hd2).continuousAt
  have hW0 : cross3 (deriv r s) (deriv (deriv r) s) ≠ 0 := by
    rw [cross3_def]; exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  filter_upwards [hr.eventually (by simp), hd1.continuousAt.eventually_ne hreg,
    hW.eventually_ne hW0] with t ht3 ht_reg ht_W
  refine ⟨ht3, ht_reg, (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero ht_reg).mpr ?_⟩
  rwa [← cross3_def]

/-- Continuity of torsion at a biregular/non-inflection point of a $C^3$ curve. -/
theorem continuousAt_frenetTorsion {r : ℝ → ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 3 r s) (hreg : deriv r s ≠ 0) (hacc : curveNormalAccel r s ≠ 0) :
    ContinuousAt (frenetTorsion r) s := by
  let W : ℝ → ℝ³ := fun t ↦ cross3 (deriv r t) (deriv (deriv r) t)
  have hd1 : ContDiffAt ℝ 2 (deriv r) s := hr.derivWithin (m := 2) (by norm_num)
  have hd2 : ContDiffAt ℝ 1 (deriv (deriv r)) s := hd1.derivWithin (m := 1) (by norm_num)
  have hd3 : ContinuousAt (deriv (deriv (deriv r))) s :=
    (hd2.derivWithin (m := 0) (by norm_num)).continuousAt
  have hWcont : ContinuousAt W s :=
    (contDiffAt_cross3_local (hd1.of_le (by norm_num)) hd2).continuousAt
  have hW0 : W s ≠ 0 := by
    dsimp [W]; rw [cross3_def]
    exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  refine ((hWcont.inner hd3).div (hWcont.norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW0))).congr ?_
  filter_upwards [eventually_frenet_regular_of_pos hr hreg hacc] with t ⟨ht3, ht_reg, ht_acc⟩
  have h := (frenetTorsion_eq_inner_crossProduct_div ht3 ht_reg ht_acc).symm
  dsimp [W]; rwa [cross3_def]

/-- For a $C^4$ curve with $\gamma'(s) \neq 0$ and $(\gamma''(s))^\perp \neq 0$, torsion is $C^1$
at $s$. -/
theorem contDiffAt_frenetTorsion {r : ℝ → ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 4 r s) (hreg : deriv r s ≠ 0) (hacc : curveNormalAccel r s ≠ 0) :
    ContDiffAt ℝ 1 (frenetTorsion r) s := by
  let W : ℝ → ℝ³ := fun t ↦ cross3 (deriv r t) (deriv (deriv r) t)
  have hd1 : ContDiffAt ℝ 3 (deriv r) s := hr.derivWithin (m := 3) (by norm_num)
  have hd2 : ContDiffAt ℝ 2 (deriv (deriv r)) s := hd1.derivWithin (m := 2) (by norm_num)
  have hd3 : ContDiffAt ℝ 1 (deriv (deriv (deriv r))) s := hd2.derivWithin (m := 1) (by norm_num)
  have hW : ContDiffAt ℝ 1 W s := contDiffAt_cross3_local (hd1.of_le (by norm_num))
    (hd2.of_le (by norm_num))
  have hW0 : W s ≠ 0 := by
    dsimp [W]; rw [cross3_def]
    exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  refine ((hW.inner ℝ hd3).div
    ((hW.inner ℝ hW).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (real_inner_self_eq_norm_sq (W t)).symm))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW0))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_frenet_regular_of_pos (hr.of_le (by norm_num)) hreg hacc] with t
    ⟨ht3, ht_reg, ht_acc⟩
  have h := frenetTorsion_eq_inner_crossProduct_div ht3 ht_reg ht_acc
  dsimp [W]; rwa [cross3_def]

/-- Derivative of torsion (`HasDerivAt`) for a $C^4$ curve with nonzero velocity and curvature. -/
theorem hasDerivAt_frenetTorsion {r : ℝ → ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 4 r s) (hreg : deriv r s ≠ 0) (hacc : curveNormalAccel r s ≠ 0) :
    HasDerivAt (frenetTorsion r) (deriv (frenetTorsion r) s) s :=
  ((contDiffAt_frenetTorsion hr hreg hacc).differentiableAt one_ne_zero).hasDerivAt

/-- Coupled direction-cosine ODE for $\psi, \kappa, \tau$ and direction cosines along a circular
cylinder. -/
theorem cylindrical_direction_cosine_ode {r : ℝ → ℝ³} {a : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinder a ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : ∀ t ∈ Ioo c d, 0 < frenetCurvature r t) (hτ : frenetTorsion r s ≠ 0) :
    -deriv (fun t ↦ deriv (fun u ↦ fundamentalPsi r a u / frenetCurvature r u) t /
          frenetTorsion r t) s +
        deriv (fun t ↦ cosAlpha r a t * cosBeta r a t / frenetTorsion r t) s -
      frenetTorsion r s * (fundamentalPsi r a s / frenetCurvature r s) +
      cosGamma r a s * cosAlpha r a s = 0 := by
  have hrs : ContDiffAt ℝ 4 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hrs3 : ContDiffAt ℝ 3 r s := hrs.of_le (by norm_num)
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
  have hτ_cont : ContinuousAt (frenetTorsion r) s := continuousAt_frenetTorsion hrs3 hreg hacc
  have hA_ev : cylCoeffA r a =ᶠ[nhds s] fun t ↦ -(fundamentalPsi r a t / frenetCurvature r t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact cylCoeffA_eq_neg_fundamentalPsi_div ht hcyl (hr.of_le (by norm_num)) hunit (hκ t ht).ne'
  have hB_ev : (fun t ↦ -(deriv (fun u ↦ fundamentalPsi r a u / frenetCurvature r u) t /
        frenetTorsion r t) + cosAlpha r a t * cosBeta r a t / frenetTorsion r t) =ᶠ[nhds s]
      cylCoeffB r a := by
    filter_upwards [isOpen_Ioo.mem_nhds hs, hτ_cont.eventually_ne hτ] with t ht hτt
    have hrt3 : ContDiffAt ℝ 3 r t := (hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num)
    have hmul := frenetTorsion_mul_cylCoeffB_eq ht hcyl hrt3 (hunit t ht) (hκ t ht)
    have hA_eq : cylCoeffA r a =ᶠ[nhds t]
        fun u ↦ -(fundamentalPsi r a u / frenetCurvature r u) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact cylCoeffA_eq_neg_fundamentalPsi_div hu hcyl (hr.of_le (by norm_num)) hunit (hκ u hu).ne'
    have hAd : deriv (cylCoeffA r a) t =
        -deriv (fun u ↦ fundamentalPsi r a u / frenetCurvature r u) t := by
      rw [hA_eq.deriv_eq]
      exact deriv.neg (f := fun u ↦ fundamentalPsi r a u / frenetCurvature r u)
    rw [hAd] at hmul; field_simp [hτt]; linarith
  have hB_has := (hasDerivAt_cylCoeffB hrs3 (hunit s hs) (hκ s hs)).congr_of_eventuallyEq hB_ev
  have hg2_diff : DifferentiableAt ℝ
      (fun t ↦ cosAlpha r a t * cosBeta r a t / frenetTorsion r t) s :=
    (((hasDerivAt_cosAlpha (a := a) (hrs.of_le (by norm_num))
      (hunit s hs)).differentiableAt.mul
      (hasDerivAt_cosBeta (a := a) hrs3 (hunit s hs) (hκ s hs)).differentiableAt).div
      (hasDerivAt_frenetTorsion hrs hreg hacc).differentiableAt hτ)
  have hg1_has : HasDerivAt
      (fun t ↦ -(deriv (fun u ↦ fundamentalPsi r a u / frenetCurvature r u) t /
        frenetTorsion r t))
      ((-frenetTorsion r s * cylCoeffA r a s - cosGamma r a s * cosAlpha r a s) -
        deriv (fun t ↦ cosAlpha r a t * cosBeta r a t / frenetTorsion r t) s) s :=
    (hB_has.sub hg2_diff.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp; ring)
  have h_eq := hg1_has.deriv
  have hneg : deriv (fun t ↦ -(deriv (fun u ↦ fundamentalPsi r a u / frenetCurvature r u) t /
      frenetTorsion r t)) s =
      -deriv (fun t ↦ deriv (fun u ↦ fundamentalPsi r a u / frenetCurvature r u) t /
        frenetTorsion r t) s :=
    deriv.neg
  rw [hneg, hA_ev.self_of_nhds] at h_eq
  linarith

end Papers.arxiv_2605_13022
