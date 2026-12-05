module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Sebastian Pokutta, "Joint-Range
   Inequalities for Nonconvex QCQPs", arXiv:2608.03318, https://arxiv.org/abs/2608.03318.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2608_03318.Defs

import all Papers.arxiv_2608_03318.Defs

/-!
# Closed Convex Hull for the Parabolic Joint Range

Formalization of Section 4.1 of Liding Xu and Sebastian Pokutta,
*Joint-Range Inequalities for Nonconvex QCQPs* (`arXiv:2608.03318`).

## Main declarations

- `orthFrame2_orthFrame2Transpose`, `orthFrame2Transpose_orthFrame2`, `canonTransformHomeomorph`,
  `canonTransformAffineEquiv`, `image_closedConvexHull_canonTransform`: orthogonal coordinate
  transformation $T(\tilde{y}) = D(\tilde{y} + c)$ and invariance of `closedConvexHull ℝ`.
- `transformedCone`, `transformedConeApex`, `transformedRay1`, `transformedRay2`,
  `mem_transformedCone_iff_exists_nonneg`, `canonTransformInv_image_coneJR`: transformed
  simplicial cone $\tilde{K}_{\mathrm{JR}} = T^{-1}(K_{\mathrm{JR}})$ and its extreme-ray
  parameterization.
- `bowlFn_add_smul_eq_rayQuadEval`, `convex_parabolicBowl`, `interior_parabolicBowl`,
  `not_both_isRecessionRay`: quadratic ray restriction, convexity and interior of $C_{\mathrm{P}}$,
  and uniqueness of recession rays.
- `trivialCase_subsingleton`, `trivialCase_solid`: joint-range characterization when
  $\tilde{K}_{\mathrm{JR}} \subseteq \mathrm{cl}(C_{\mathrm{P}}^c)$ (Theorem `thm:trivial-case`).
- `containedBowl_boundary`, `containedBowl_solid`: joint-range hull when
  $C_{\mathrm{P}} \subseteq \tilde{K}_{\mathrm{JR}}$ (Theorem `thm:conv-hull-contained-bowl`).
- `recession_ray_mem_closedConvexHull`: asymptotic recession-direction lemma for
  `closedConvexHull ℝ` (Lemma `lem:recession-limit`).
- `nonInteriorApex_boundary`, `nonInteriorApex_solid`: joint-range hull when $q(\tilde{y}') \ge 0$
  (Theorem `thm:closure-conv-diff`).
- `secantHalfSpace`, `recessionSecantHalfSpace`, `interiorApex_twoIntersections`,
  `interiorApex_recessionRay`: secant half-spaces and joint-range hull when $q(\tilde{y}') < 0$
  (Theorem `thm:conv-hull-interior-apex`).

## Source correspondence

- `main.tex`, Section 4.1 (`eq:KJR`,
  `eq:projected-joint-range-set`, `eq:q-def`, `eq:coord-transform`, `eq:transformed-cone`,
  `eq:q-along-ray`, `eq:ray-coefficients`, `thm:trivial-case`, `thm:conv-hull-contained-bowl`,
  `lem:recession-limit`, `thm:closure-conv-diff`, `thm:conv-hull-interior-apex`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_03318

open Filter Topology

noncomputable section

public section

private theorem rayQuadNu_def (Δ : ℝ) (r : ℝ × ℝ) : rayQuadNu Δ r = -r.2 ^ 2 / Δ := rfl

private theorem rayQuadChi_def (Δ : ℝ) (y' r : ℝ × ℝ) :
    rayQuadChi Δ y' r = r.1 - 2 * y'.2 / Δ * r.2 := rfl

private theorem rayQuadEval_def (Δ : ℝ) (y' r : ℝ × ℝ) (lam : ℝ) :
    rayQuadEval Δ y' r lam =
      rayQuadNu Δ r * lam ^ 2 + rayQuadChi Δ y' r * lam + bowlFn Δ y' := rfl

/-! ### Section 4.1(a): Canonical Coordinate Transformation and Parabolic Geometry -/

/-- Right-inverse identity $D(D^\top y) = y$ when $\|d\|_2^2 = 1$. -/
theorem orthFrame2_orthFrame2Transpose {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (y : ℝ × ℝ) :
    orthFrame2 d (orthFrame2Transpose d y) = y := by
  ext <;> simp only [orthFrame2_apply, orthFrame2Transpose_apply]
  · linear_combination y.1 * hd
  · linear_combination y.2 * hd

/-- Left-inverse identity $D^\top(Dy) = y$ when $\|d\|_2^2 = 1$. -/
theorem orthFrame2Transpose_orthFrame2 {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (y : ℝ × ℝ) :
    orthFrame2Transpose d (orthFrame2 d y) = y := by
  ext <;> simp only [orthFrame2_apply, orthFrame2Transpose_apply]
  · linear_combination y.1 * hd
  · linear_combination y.2 * hd

/-- Inverse canonical coordinate map $T^{-1}(y) = D^\top y - c$. -/
def canonTransformInv (d c y : ℝ × ℝ) : ℝ × ℝ :=
  ((orthFrame2Transpose d y).1 - c.1, (orthFrame2Transpose d y).2 - c.2)

@[simp]
theorem canonTransformInv_apply (d c y : ℝ × ℝ) :
    canonTransformInv d c y =
      ((orthFrame2Transpose d y).1 - c.1, (orthFrame2Transpose d y).2 - c.2) := by
  delta canonTransformInv; rfl

/-- Right-inverse identity $T(T^{-1}(y)) = y$ when $\|d\|_2^2 = 1$. -/
theorem canonTransform_canonTransformInv {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (c y : ℝ × ℝ) :
    canonTransform d c (canonTransformInv d c y) = y := by
  simp only [canonTransform_apply, canonTransformInv_apply, sub_add_cancel]
  exact orthFrame2_orthFrame2Transpose hd y

/-- Left-inverse identity $T^{-1}(T(\tilde{y})) = \tilde{y}$ when $\|d\|_2^2 = 1$. -/
theorem canonTransformInv_canonTransform {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (c y : ℝ × ℝ) :
    canonTransformInv d c (canonTransform d c y) = y := by
  simp only [canonTransformInv_apply, canonTransform_apply, orthFrame2Transpose_orthFrame2 hd]
  ext <;> simp

/-- Canonical coordinate transformation $T(\tilde{y}) = D(\tilde{y} + c)$ as a homeomorphism. -/
def canonTransformHomeomorph (d c : ℝ × ℝ) (hd : d.1 ^ 2 + d.2 ^ 2 = 1) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := canonTransform d c
  invFun := canonTransformInv d c
  left_inv := canonTransformInv_canonTransform hd c
  right_inv := canonTransform_canonTransformInv hd c
  continuous_toFun := by
    change Continuous fun y ↦ canonTransform d c y
    simp only [canonTransform_apply, orthFrame2_apply]; fun_prop
  continuous_invFun := by
    change Continuous fun y ↦ canonTransformInv d c y
    simp only [canonTransformInv_apply, orthFrame2Transpose_apply]; fun_prop

/-- Canonical coordinate transformation $T(\tilde{y}) = D(\tilde{y} + c)$ as an affine
equivalence. -/
def canonTransformAffineEquiv (d c : ℝ × ℝ) (hd : d.1 ^ 2 + d.2 ^ 2 = 1) :
    (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) where
  toFun := canonTransform d c
  invFun := canonTransformInv d c
  left_inv := canonTransformInv_canonTransform hd c
  right_inv := canonTransform_canonTransformInv hd c
  linear :=
    { toFun := orthFrame2 d
      invFun := orthFrame2Transpose d
      left_inv := orthFrame2Transpose_orthFrame2 hd
      right_inv := orthFrame2_orthFrame2Transpose hd
      map_add' := fun x y ↦ by ext <;> simp [orthFrame2_apply] <;> ring
      map_smul' := fun a x ↦ by ext <;> simp [orthFrame2_apply] <;> ring }
  map_vadd' p v := by ext <;> simp [canonTransform_apply, orthFrame2_apply] <;> ring

/-- Invariance of `closedConvexHull ℝ` under $T(\tilde{y}) = D(\tilde{y} + c)$. -/
theorem image_closedConvexHull_canonTransform {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (c : ℝ × ℝ) (Y : Set (ℝ × ℝ)) :
    closedConvexHull ℝ (canonTransform d c '' Y) =
      canonTransform d c '' closedConvexHull ℝ Y := by
  let h := canonTransformHomeomorph d c hd
  have hlin : ∀ (a b : ℝ) (x y : ℝ × ℝ), a + b = 1 →
      canonTransform d c (a • x + b • y) =
        a • canonTransform d c x + b • canonTransform d c y := by
    intro a b x y hab
    have hc1 : c.1 = (a + b) * c.1 := by rw [hab, one_mul]
    have hc2 : c.2 = (a + b) * c.2 := by rw [hab, one_mul]
    ext <;> simp only [canonTransform_apply, orthFrame2_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · conv_lhs => rw [hc1, hc2]
      ring
    · conv_lhs => rw [hc1, hc2]
      ring
  apply Set.Subset.antisymm
  · refine closedConvexHull_min (Set.image_mono subset_closedConvexHull) ?_
      (h.isClosed_image.mpr isClosed_closedConvexHull)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, convex_closedConvexHull hx hy ha hb hab, hlin a b x y hab⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hpre : closedConvexHull ℝ Y ⊆ canonTransform d c ⁻¹'
        closedConvexHull ℝ (canonTransform d c '' Y) := by
      refine closedConvexHull_min (fun x hx ↦ subset_closedConvexHull ⟨x, hx, rfl⟩) ?_
        (isClosed_closedConvexHull.preimage h.continuous)
      intro x hx y hy a b ha hb hab
      rw [Set.mem_preimage, hlin a b x y hab]
      exact convex_closedConvexHull hx hy ha hb hab
    exact hpre hy

/-- Transformed simplicial cone $\tilde{K}_{\mathrm{JR}}$ in canonical coordinates
(`eq:transformed-cone`). -/
def transformedCone (d c : ℝ × ℝ) (φ₁ φ₂ : ℝ) : Set (ℝ × ℝ) :=
  {y | 0 ≤ φ₁ + d.1 * c.1 - d.2 * c.2 + (d.1 * y.1 - d.2 * y.2) ∧
       0 ≤ φ₂ + d.2 * c.1 + d.1 * c.2 + (d.2 * y.1 + d.1 * y.2)}

@[simp]
theorem mem_transformedCone_iff {d c : ℝ × ℝ} {φ₁ φ₂ : ℝ} {y : ℝ × ℝ} :
    y ∈ transformedCone d c φ₁ φ₂ ↔
      0 ≤ φ₁ + d.1 * c.1 - d.2 * c.2 + (d.1 * y.1 - d.2 * y.2) ∧
      0 ≤ φ₂ + d.2 * c.1 + d.1 * c.2 + (d.2 * y.1 + d.1 * y.2) := by
  delta transformedCone
  rfl

/-- Apex $\tilde{y}'$ of the transformed simplicial cone $\tilde{K}_{\mathrm{JR}}$. -/
def transformedConeApex (d c : ℝ × ℝ) (φ₁ φ₂ : ℝ) : ℝ × ℝ :=
  orthFrame2Transpose d (-φ₁ - (d.1 * c.1 - d.2 * c.2), -φ₂ - (d.2 * c.1 + d.1 * c.2))

theorem transformedConeApex_def (d c : ℝ × ℝ) (φ₁ φ₂ : ℝ) :
    transformedConeApex d c φ₁ φ₂ =
      orthFrame2Transpose d (-φ₁ - (d.1 * c.1 - d.2 * c.2), -φ₂ - (d.2 * c.1 + d.1 * c.2)) := by
  delta transformedConeApex; rfl

/-- First extreme-ray direction $\tilde{r}_1 = (d_1, -d_2)$ of $\tilde{K}_{\mathrm{JR}}$. -/
def transformedRay1 (d : ℝ × ℝ) : ℝ × ℝ :=
  (d.1, -d.2)

theorem transformedRay1_def (d : ℝ × ℝ) : transformedRay1 d = (d.1, -d.2) := by
  delta transformedRay1; rfl

/-- Second extreme-ray direction $\tilde{r}_2 = (d_2, d_1)$ of $\tilde{K}_{\mathrm{JR}}$. -/
def transformedRay2 (d : ℝ × ℝ) : ℝ × ℝ :=
  (d.2, d.1)

theorem transformedRay2_def (d : ℝ × ℝ) : transformedRay2 d = (d.2, d.1) := by
  delta transformedRay2; rfl

/-- Boundary ray $\tilde{R}_i = \{\tilde{y}' + \lambda \tilde{r}_i : \lambda \ge 0\}$. -/
def transformedBoundaryRay (y' r : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {y | ∃ lam : ℝ, 0 ≤ lam ∧ y = y' + lam • r}

/-- Orthonormality of $\tilde{r}_1, \tilde{r}_2$ when $\|d\|_2^2 = 1$. -/
theorem transformedRay_orthonormal {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) :
    (transformedRay1 d).1 ^ 2 + (transformedRay1 d).2 ^ 2 = 1 ∧
    (transformedRay2 d).1 ^ 2 + (transformedRay2 d).2 ^ 2 = 1 ∧
    (transformedRay1 d).1 * (transformedRay2 d).1 +
      (transformedRay1 d).2 * (transformedRay2 d).2 = 0 := by
  simp only [transformedRay1, transformedRay2]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hd
  · linear_combination hd
  · ring

private lemma cone_ray_decomp {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (y' p : ℝ × ℝ) :
    p = y' + ((transformedRay1 d).1 * (p.1 - y'.1) + (transformedRay1 d).2 * (p.2 - y'.2)) •
          transformedRay1 d +
        ((transformedRay2 d).1 * (p.1 - y'.1) + (transformedRay2 d).2 * (p.2 - y'.2)) •
          transformedRay2 d := by
  ext <;> simp only [transformedRay1, transformedRay2, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -(p.1 - y'.1) * hd
  · linear_combination -(p.2 - y'.2) * hd

private lemma cone_ray_coords_eval {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (y' : ℝ × ℝ) (η₁ η₂ : ℝ) :
    (transformedRay1 d).1 *
        ((y' + η₁ • transformedRay1 d + η₂ • transformedRay2 d).1 - y'.1) +
      (transformedRay1 d).2 *
        ((y' + η₁ • transformedRay1 d + η₂ • transformedRay2 d).2 - y'.2) = η₁ ∧
    (transformedRay2 d).1 *
        ((y' + η₁ • transformedRay1 d + η₂ • transformedRay2 d).1 - y'.1) +
      (transformedRay2 d).2 *
        ((y' + η₁ • transformedRay1 d + η₂ • transformedRay2 d).2 - y'.2) = η₂ := by
  constructor <;> simp only [transformedRay1, transformedRay2, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination η₁ * hd
  · linear_combination η₂ * hd

/-- Extreme-ray parameterization of $\tilde{K}_{\mathrm{JR}}$ from its apex $\tilde{y}'$. -/
theorem mem_transformedCone_iff_exists_nonneg {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    {φ₁ φ₂ : ℝ} {y : ℝ × ℝ} :
    y ∈ transformedCone d c φ₁ φ₂ ↔
      ∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ 0 ≤ η₂ ∧
        y = transformedConeApex d c φ₁ φ₂ + η₁ • transformedRay1 d + η₂ • transformedRay2 d := by
  set y' := transformedConeApex d c φ₁ φ₂
  have hy' : orthFrame2 d y' =
      (-φ₁ - (d.1 * c.1 - d.2 * c.2), -φ₂ - (d.2 * c.1 + d.1 * c.2)) :=
    orthFrame2_orthFrame2Transpose hd _
  have hy'1 : d.1 * y'.1 - d.2 * y'.2 = -φ₁ - (d.1 * c.1 - d.2 * c.2) := by
    simpa [orthFrame2_apply] using congrArg Prod.fst hy'
  have hy'2 : d.2 * y'.1 + d.1 * y'.2 = -φ₂ - (d.2 * c.1 + d.1 * c.2) := by
    simpa [orthFrame2_apply] using congrArg Prod.snd hy'
  rw [mem_transformedCone_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(transformedRay1 d).1 * (y.1 - y'.1) + (transformedRay1 d).2 * (y.2 - y'.2),
      (transformedRay2 d).1 * (y.1 - y'.1) + (transformedRay2 d).2 * (y.2 - y'.2), ?_, ?_,
      cone_ray_decomp hd y' y⟩
    · simp only [transformedRay1]; linarith
    · simp only [transformedRay2]; linarith
  · rintro ⟨η₁, η₂, hη₁, hη₂, rfl⟩
    simp only [transformedRay1, transformedRay2, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · have halg : d.1 * (y'.1 + η₁ * d.1 + η₂ * d.2) - d.2 * (y'.2 + η₁ * -d.2 + η₂ * d.1) =
          (d.1 * y'.1 - d.2 * y'.2) + η₁ * (d.1 ^ 2 + d.2 ^ 2) := by ring
      rw [halg, hy'1, hd]; linarith
    · have halg : d.2 * (y'.1 + η₁ * d.1 + η₂ * d.2) + d.1 * (y'.2 + η₁ * -d.2 + η₂ * d.1) =
          (d.2 * y'.1 + d.1 * y'.2) + η₂ * (d.1 ^ 2 + d.2 ^ 2) := by ring
      rw [halg, hy'2, hd]; linarith

/-- Equivalence $\tilde{K}_{\mathrm{JR}} = T^{-1}(K_{\mathrm{JR}})$ (`eq:transformed-cone`). -/
theorem canonTransformInv_image_coneJR {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (φ₁ φ₂ : ℝ) :
    canonTransformInv d c '' coneJR φ₁ φ₂ = transformedCone d c φ₁ φ₂ := by
  ext y
  rw [mem_transformedCone_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_coneJR_iff] at hz
    have hT := canonTransform_canonTransformInv hd c z
    simp only [canonTransform_apply, orthFrame2_apply] at hT
    rw [← hT] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨canonTransform d c y, ?_, canonTransformInv_canonTransform hd c y⟩
    rw [mem_coneJR_iff]
    simp only [canonTransform_apply, orthFrame2_apply]
    exact ⟨by linarith, by linarith⟩

/-- Closedness of the transformed simplicial cone $\tilde{K}_{\mathrm{JR}}$. -/
theorem isClosed_transformedCone (d c : ℝ × ℝ) (φ₁ φ₂ : ℝ) :
    IsClosed (transformedCone d c φ₁ φ₂) := by
  unfold transformedCone
  have h0 : Continuous (fun _ : ℝ × ℝ ↦ (0 : ℝ)) := continuous_const
  refine IsClosed.inter (isClosed_le h0 ?_) (isClosed_le h0 ?_) <;> fun_prop

/-- Convexity of the transformed simplicial cone $\tilde{K}_{\mathrm{JR}}$. -/
theorem convex_transformedCone (d c : ℝ × ℝ) (φ₁ φ₂ : ℝ) :
    Convex ℝ (transformedCone d c φ₁ φ₂) := by
  intro x hx y hy a b ha hb hab
  rw [mem_transformedCone_iff] at hx hy ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have h1 : 0 ≤ a * (φ₁ + d.1 * c.1 - d.2 * c.2 + (d.1 * x.1 - d.2 * x.2)) +
        b * (φ₁ + d.1 * c.1 - d.2 * c.2 + (d.1 * y.1 - d.2 * y.2)) :=
      add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    linear_combination h1 + (φ₁ + d.1 * c.1 - d.2 * c.2) * hab
  · have h2 : 0 ≤ a * (φ₂ + d.2 * c.1 + d.1 * c.2 + (d.2 * x.1 + d.1 * x.2)) +
        b * (φ₂ + d.2 * c.1 + d.1 * c.2 + (d.2 * y.1 + d.1 * y.2)) :=
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
    linear_combination h2 + (φ₂ + d.2 * c.1 + d.1 * c.2) * hab

/-- Quadratic expansion $q(\tilde{y}' + \lambda \tilde{r}_i) = \nu_i \lambda^2 + \chi_i \lambda +
q(\tilde{y}')$ along a ray (`eq:q-along-ray`). -/
theorem bowlFn_add_smul_eq_rayQuadEval (Δ : ℝ) (y' r : ℝ × ℝ) (lam : ℝ) :
    bowlFn Δ (y' + lam • r) = rayQuadEval Δ y' r lam := by
  simp only [bowlFn_def, rayQuadEval_def, rayQuadNu_def, rayQuadChi_def,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma bowlFn_convex_combo {Δ : ℝ} (hΔ : Δ < 0) {a b : ℝ} (hab : a + b = 1)
    (x y : ℝ × ℝ) :
    bowlFn Δ (a • x + b • y) - (a * bowlFn Δ x + b * bowlFn Δ y) =
      a * b * (x.2 - y.2) ^ 2 / Δ := by
  simp only [bowlFn_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h2 : a * x.2 ^ 2 + b * y.2 ^ 2 = (a + b) * (a * x.2 ^ 2 + b * y.2 ^ 2) := by
    rw [hab, one_mul]
  field_simp [hΔ.ne]
  calc (a * x.1 + b * y.1) * Δ - (a * x.2 + b * y.2) ^ 2 -
        (a * (x.1 * Δ - x.2 ^ 2) + b * (y.1 * Δ - y.2 ^ 2))
      = (a * x.2 ^ 2 + b * y.2 ^ 2) - (a * x.2 + b * y.2) ^ 2 := by ring
    _ = (a + b) * (a * x.2 ^ 2 + b * y.2 ^ 2) - (a * x.2 + b * y.2) ^ 2 := by rw [← h2]
    _ = a * b * (x.2 - y.2) ^ 2 := by ring

/-- Convexity of the parabolic bowl $C_{\mathrm{P}} = \{q(\tilde{y}) \le 0\}$ when $\Delta < 0$. -/
theorem convex_parabolicBowl {Δ : ℝ} (hΔ : Δ < 0) : Convex ℝ (parabolicBowl Δ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_parabolicBowl_iff] at hx hy ⊢
  have hid := bowlFn_convex_combo hΔ hab x y
  have hnonpos : a * b * (x.2 - y.2) ^ 2 / Δ ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by positivity) hΔ.le
  nlinarith

/-- Closedness of the parabolic bowl $C_{\mathrm{P}}$. -/
theorem isClosed_parabolicBowl (Δ : ℝ) : IsClosed (parabolicBowl Δ) := by
  change IsClosed {y : ℝ × ℝ | y.1 - y.2 ^ 2 / Δ ≤ 0}
  refine isClosed_le ?_ continuous_const
  fun_prop

/-- Interior characterization $\mathrm{int}(C_{\mathrm{P}}) = \{q(\tilde{y}) < 0\}$. -/
theorem interior_parabolicBowl (Δ : ℝ) :
    interior (parabolicBowl Δ) = {y | bowlFn Δ y < 0} := by
  apply Set.Subset.antisymm
  · intro y hy
    have hle : bowlFn Δ y ≤ 0 := (mem_parabolicBowl_iff).mp (interior_subset hy)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hnhds : parabolicBowl Δ ∈ nhds y := mem_interior_iff_mem_nhds.mp hy
      rw [Metric.mem_nhds_iff] at hnhds
      rcases hnhds with ⟨ε, hε, hball⟩
      have hd1 : dist (y.1 + ε / 2) y.1 < ε := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      have hpt : (y.1 + ε / 2, y.2) ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hd1, by simpa using hε⟩
      have hmem : bowlFn Δ (y.1 + ε / 2, y.2) ≤ 0 := (mem_parabolicBowl_iff).mp (hball hpt)
      simp only [bowlFn_def] at hmem heq
      linarith
  · refine interior_maximal (fun y hy ↦ (mem_parabolicBowl_iff).mpr (le_of_lt hy)) ?_
    change IsOpen {y : ℝ × ℝ | y.1 - y.2 ^ 2 / Δ < 0}
    refine isOpen_lt ?_ continuous_const
    fun_prop

/-- At most one of the two orthogonal boundary ray directions can be a recession ray. -/
theorem not_both_isRecessionRay {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) :
    ¬ (IsRecessionRay (transformedRay1 d) ∧ IsRecessionRay (transformedRay2 d)) := by
  rw [isRecessionRay_def, isRecessionRay_def]
  rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  simp only [transformedRay1, transformedRay2] at h1 h2
  nlinarith

/-! ### Section 4.1(b): Trivial, Containment, and Recession-Limit Results -/

/-- Theorem 3 (`thm:trivial-case`, boundary case): if $K \subseteq \mathrm{cl}(C_{\mathrm{P}}^c)$
is convex and $S = \mathrm{bd}(C_{\mathrm{P}})$, then $S \cap K$ is empty or a singleton. -/
theorem trivialCase_subsingleton {Δ : ℝ} (hΔ : Δ < 0) {K : Set (ℝ × ℝ)}
    (hK_conv : Convex ℝ K) (hK_ext : K ⊆ parabolicExterior Δ)
    {S : Set (ℝ × ℝ)} (hS : S = parabolicBoundary Δ) :
    (S ∩ K).Subsingleton := by
  subst hS
  rintro x ⟨hxB, hxK⟩ y ⟨hyB, hyK⟩
  rw [mem_parabolicBoundary_iff] at hxB hyB
  have hmidE : 0 ≤ bowlFn Δ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) :=
    (mem_parabolicExterior_iff).mp (hK_ext
      (hK_conv hxK hyK (by norm_num) (by norm_num) (by norm_num)))
  have hid := bowlFn_convex_combo hΔ (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) x y
  rw [hxB, hyB] at hid
  have hnonpos : (1 / 2 : ℝ) * (1 / 2) * (x.2 - y.2) ^ 2 / Δ ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by positivity) hΔ.le
  have hdiv0 : (1 / 2 : ℝ) * (1 / 2) * (x.2 - y.2) ^ 2 / Δ = 0 := by linarith
  have hnum0 : (1 / 2 : ℝ) * (1 / 2) * (x.2 - y.2) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hdiv0).resolve_right hΔ.ne
  have hy2 : x.2 = y.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [bowlFn_def, sub_eq_zero] at hxB hyB
  ext
  · rw [hxB, hyB, hy2]
  · exact hy2

/-- Theorem 3 (`thm:trivial-case`, solid case): if $K \subseteq \mathrm{cl}(C_{\mathrm{P}}^c)$ and
$S = \mathrm{cl}(C_{\mathrm{P}}^c)$, then $S \cap K = K$. -/
theorem trivialCase_solid {Δ : ℝ} {K : Set (ℝ × ℝ)} (hK_ext : K ⊆ parabolicExterior Δ)
    {S : Set (ℝ × ℝ)} (hS : S = parabolicExterior Δ) : S ∩ K = K := by
  subst hS; exact Set.inter_eq_right.mpr hK_ext

private lemma segment_mem_of_endpoints {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    {z w : ℝ × ℝ} {t₁ t₂ : ℝ} (ht₁ : t₁ ≤ 0) (ht₂ : 0 ≤ t₂)
    (hz₁ : z + t₁ • w ∈ C) (hz₂ : z + t₂ • w ∈ C) : z ∈ C := by
  rcases eq_or_lt_of_le (le_trans ht₁ ht₂) with ht_eq | ht_lt
  · have ht₂0 : t₂ = 0 := by linarith
    simpa [ht₂0] using hz₂
  · let α := t₂ / (t₂ - t₁)
    let β := (-t₁) / (t₂ - t₁)
    have hden : 0 < t₂ - t₁ := sub_pos.mpr ht_lt
    have hα : 0 ≤ α := div_nonneg ht₂ hden.le
    have hβ : 0 ≤ β := div_nonneg (by linarith) hden.le
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hden.ne']; ring
    have hcomb : α • (z + t₁ • w) + β • (z + t₂ • w) = z := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        dsimp [α, β]; field_simp [hden.ne']; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        dsimp [α, β]; field_simp [hden.ne']; ring
    rw [← hcomb]
    exact hC hz₁ hz₂ hα hβ hαβ

/-- Closed convex hull of the parabola $\mathrm{bd}(C_{\mathrm{P}})$ equals the solid bowl
$C_{\mathrm{P}}$ when $\Delta < 0$. -/
theorem closedConvexHull_parabolicBoundary {Δ : ℝ} (hΔ : Δ < 0) :
    closedConvexHull ℝ (parabolicBoundary Δ) = parabolicBowl Δ := by
  apply Set.Subset.antisymm
  · refine closedConvexHull_min
      (fun y hy ↦ (mem_parabolicBowl_iff).mpr (le_of_eq ((mem_parabolicBoundary_iff).mp hy)))
      (convex_parabolicBowl hΔ) (isClosed_parabolicBowl Δ)
  · intro y hy
    rw [mem_parabolicBowl_iff, bowlFn_def] at hy
    have hprod_nonneg : 0 ≤ Δ * y.1 := by
      have := mul_le_mul_of_nonpos_left hy hΔ.le
      have hdiv : Δ * (y.2 ^ 2 / Δ) = y.2 ^ 2 := mul_div_cancel₀ _ hΔ.ne
      nlinarith [sq_nonneg y.2]
    set t := Real.sqrt (Δ * y.1)
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    have ht_sq : t ^ 2 = Δ * y.1 := Real.sq_sqrt hprod_nonneg
    have hp1 : (y.1, -t) ∈ parabolicBoundary Δ := by
      rw [mem_parabolicBoundary_iff, bowlFn_def]
      simp only [even_two, Even.neg_pow, ht_sq, mul_div_cancel_left₀ _ hΔ.ne, sub_self]
    have hp2 : (y.1, t) ∈ parabolicBoundary Δ := by
      rw [mem_parabolicBoundary_iff, bowlFn_def]
      simp only [ht_sq, mul_div_cancel_left₀ _ hΔ.ne, sub_self]
    have hy2_sq : y.2 ^ 2 ≤ t ^ 2 := by
      have := mul_le_mul_of_nonpos_left hy hΔ.le
      have hdiv : Δ * (y.2 ^ 2 / Δ) = y.2 ^ 2 := mul_div_cancel₀ _ hΔ.ne
      linarith
    have hy2_abs : |y.2| ≤ t := by
      have habs_sq : |y.2| ^ 2 ≤ t ^ 2 := by rw [sq_abs]; exact hy2_sq
      nlinarith [abs_nonneg y.2, ht_nonneg]
    have hy2_bounds := abs_le.mp hy2_abs
    have hpt1 : y + (-t - y.2) • (0, 1) = (y.1, -t) := by ext <;> simp
    have hpt2 : y + (t - y.2) • (0, 1) = (y.1, t) := by ext <;> simp
    have hmem1 : y + (-t - y.2) • (0, 1) ∈ closedConvexHull ℝ (parabolicBoundary Δ) := by
      rw [hpt1]; exact subset_closedConvexHull hp1
    have hmem2 : y + (t - y.2) • (0, 1) ∈ closedConvexHull ℝ (parabolicBoundary Δ) := by
      rw [hpt2]; exact subset_closedConvexHull hp2
    exact segment_mem_of_endpoints convex_closedConvexHull (by linarith) (by linarith) hmem1 hmem2

/-- Theorem 4 (`thm:conv-hull-contained-bowl`, boundary case): if $C_{\mathrm{P}} \subseteq K$
and $S = \mathrm{bd}(C_{\mathrm{P}})$, then $\mathrm{cl}(\mathrm{conv}(S \cap K)) =
C_{\mathrm{P}}$. -/
theorem containedBowl_boundary {Δ : ℝ} (hΔ : Δ < 0) {K : Set (ℝ × ℝ)}
    (hK_bowl : parabolicBowl Δ ⊆ K) {S : Set (ℝ × ℝ)} (hS : S = parabolicBoundary Δ) :
    closedConvexHull ℝ (S ∩ K) = parabolicBowl Δ := by
  subst hS
  have hinter : parabolicBoundary Δ ∩ K = parabolicBoundary Δ :=
    Set.inter_eq_left.mpr fun y hy ↦
      hK_bowl ((mem_parabolicBowl_iff).mpr (le_of_eq ((mem_parabolicBoundary_iff).mp hy)))
  rw [hinter]
  exact closedConvexHull_parabolicBoundary hΔ

/-- Theorem 4 (`thm:conv-hull-contained-bowl`, solid case): if $C_{\mathrm{P}} \subseteq K$
with $K$ closed and convex, and $S = \mathrm{cl}(C_{\mathrm{P}}^c)$, then
$\mathrm{cl}(\mathrm{conv}(S \cap K)) = K$. -/
theorem containedBowl_solid {Δ : ℝ} (hΔ : Δ < 0) {K : Set (ℝ × ℝ)}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_bowl : parabolicBowl Δ ⊆ K)
    {S : Set (ℝ × ℝ)} (hS : S = parabolicExterior Δ) :
    closedConvexHull ℝ (S ∩ K) = K := by
  subst hS
  apply Set.Subset.antisymm
  · exact closedConvexHull_min Set.inter_subset_right hK_conv hK_closed
  · have hbd_sub : parabolicBoundary Δ ⊆ parabolicExterior Δ ∩ K := fun y hy ↦ by
      have h0 := (mem_parabolicBoundary_iff).mp hy
      exact ⟨(mem_parabolicExterior_iff).mpr (le_of_eq h0.symm),
        hK_bowl ((mem_parabolicBowl_iff).mpr (le_of_eq h0))⟩
    have hbowl_sub : parabolicBowl Δ ⊆ closedConvexHull ℝ (parabolicExterior Δ ∩ K) := by
      rw [← closedConvexHull_parabolicBoundary hΔ]
      exact closedConvexHull_min (Set.Subset.trans hbd_sub subset_closedConvexHull)
        convex_closedConvexHull isClosed_closedConvexHull
    intro y hyK
    rcases le_total (bowlFn Δ y) 0 with hle | hge
    · exact hbowl_sub ((mem_parabolicBowl_iff).mpr hle)
    · exact subset_closedConvexHull ⟨(mem_parabolicExterior_iff).mpr hge, hyK⟩

/-- Lemma 3 (`lem:recession-limit`): if $S \subseteq \mathbb{R}^2$ contains a sequence $p_k$
with $\|p_k\| \to \infty$ and $p_k / \|p_k\| \to d$, then $z + s d \in
\mathrm{cl}(\mathrm{conv}(S))$ for all $z \in \mathrm{cl}(\mathrm{conv}(S))$ and $s \ge 0$. -/
theorem recession_ray_mem_closedConvexHull {S : Set (ℝ × ℝ)} {p : ℕ → ℝ × ℝ} {d : ℝ × ℝ}
    (hp_mem : ∀ k, p k ∈ S)
    (hp_norm : Tendsto (fun k ↦ ‖p k‖) atTop atTop)
    (hp_dir : Tendsto (fun k ↦ (1 / ‖p k‖) • p k) atTop (nhds d))
    {z : ℝ × ℝ} (hz : z ∈ closedConvexHull ℝ S) {s : ℝ} (hs : 0 ≤ s) :
    z + s • d ∈ closedConvexHull ℝ S := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [hz]
  · have hev : ∀ᶠ k in atTop, max s 1 ≤ ‖p k‖ :=
      hp_norm.eventually (Filter.eventually_ge_atTop (max s 1))
    have hq_mem : ∀ᶠ k in atTop,
        (1 - s / ‖p k‖) • z + (s / ‖p k‖) • p k ∈ closedConvexHull ℝ S := by
      refine hev.mono fun k hk ↦ ?_
      have hnorm_pos : 0 < ‖p k‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hk)
      exact convex_closedConvexHull hz (subset_closedConvexHull (hp_mem k))
        (sub_nonneg.mpr ((div_le_one hnorm_pos).mpr (le_trans (le_max_left _ _) hk)))
        (div_nonneg hs hnorm_pos.le) (sub_add_cancel 1 _)
    have hsub : Tendsto (fun k ↦ (1 : ℝ) - s / ‖p k‖) atTop (nhds ((1 : ℝ) - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hp_norm)
    have hterm1 : Tendsto (fun k ↦ ((1 : ℝ) - s / ‖p k‖) • z) atTop
        (nhds (((1 : ℝ) - 0) • z)) :=
      hsub.smul_const z
    have hterm2 : Tendsto (fun k ↦ (s / ‖p k‖) • p k) atTop (nhds (s • d)) := by
      have heq : (fun k ↦ (s / ‖p k‖) • p k) = (fun k ↦ s • ((1 / ‖p k‖) • p k)) := by
        funext k; rw [div_eq_mul_one_div, mul_smul]
      rw [heq]; exact hp_dir.const_smul s
    have hq_tendsto : Tendsto (fun k ↦ (1 - s / ‖p k‖) • z + (s / ‖p k‖) • p k)
        atTop (nhds (z + s • d)) := by
      simpa using hterm1.add hterm2
    exact isClosed_closedConvexHull.mem_of_tendsto hq_tendsto hq_mem

private theorem tendsto_parabola_branch_dir {Δ v₂ σ : ℝ} (hΔ : Δ < 0) (hσ : σ ^ 2 = 1) :
    let t : ℕ → ℝ := fun k ↦ 2 * |v₂| + (k : ℝ) + 1
    let p : ℕ → ℝ × ℝ := fun k ↦ ((v₂ + σ * t k) ^ 2 / Δ, v₂ + σ * t k)
    Tendsto (fun k ↦ ‖p k‖) atTop atTop ∧
      Tendsto (fun k ↦ (1 / ‖p k‖) • p k) atTop (nhds (-1, 0)) := by
  intro t p
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hu_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ |v₂ + σ * t k| := by
    intro k
    have htri := abs_add_le (v₂ + σ * t k) (-v₂)
    simp only [add_neg_cancel_comm, abs_neg, abs_mul, hσ_abs, one_mul] at htri
    have ht_nonneg : 0 ≤ t k := by dsimp [t]; positivity
    rw [abs_of_nonneg ht_nonneg] at htri
    dsimp [t] at htri
    linarith [abs_nonneg v₂]
  have hu_tendsto : Tendsto (fun k ↦ |v₂ + σ * t k|) atTop atTop :=
    tendsto_atTop_mono hu_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hp_norm : Tendsto (fun k ↦ ‖p k‖) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by simp [p, Real.norm_eq_abs]) hu_tendsto
  have hlarge : ∀ᶠ k in atTop, -Δ ≤ |v₂ + σ * t k| :=
    hu_tendsto.eventually (Filter.eventually_ge_atTop (-Δ))
  have hnorm_eq : ∀ᶠ k in atTop, ‖p k‖ = (v₂ + σ * t k) ^ 2 / (-Δ) := by
    refine hlarge.mono fun k hk ↦ ?_
    set u := v₂ + σ * t k
    have h1 : ‖(p k).1‖ = u ^ 2 / (-Δ) := by
      change ‖u ^ 2 / Δ‖ = u ^ 2 / (-Δ)
      rw [Real.norm_eq_abs, abs_div, abs_sq, abs_of_neg hΔ, div_neg]
    have hle : |u| ≤ u ^ 2 / (-Δ) := by
      rw [le_div_iff₀ (by linarith), sq, ← abs_mul_abs_self u]; nlinarith
    rw [Prod.norm_def, h1, Real.norm_eq_abs, max_eq_left hle]
  have hp1 : Tendsto (fun k ↦ ((1 / ‖p k‖) • p k).1) atTop (nhds (-1)) := by
    refine tendsto_const_nhds.congr' (hnorm_eq.mono fun k hk ↦ ?_)
    dsimp only; rw [Prod.smul_fst, smul_eq_mul, hk]; dsimp [p]
    have hu_ne : v₂ + σ * t k ≠ 0 := by
      have := hu_ge k; intro h0; rw [h0, abs_zero] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp [hΔ.ne, hu_ne]
  have hp2 : Tendsto (fun k ↦ ((1 / ‖p k‖) • p k).2) atTop (nhds 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
    refine ((tendsto_const_nhds (x := -Δ)).div_atTop hu_tendsto).congr'
      (hlarge.mp (hnorm_eq.mono fun k hnk _ ↦ ?_))
    dsimp only [Function.comp_apply]
    rw [Prod.smul_snd, smul_eq_mul, hnk, abs_mul, abs_one_div]; dsimp [p]
    have hu_ne : |v₂ + σ * t k| ≠ 0 := by linarith [hu_ge k, Nat.cast_nonneg (α := ℝ) k]
    rw [abs_of_pos (div_pos (sq_pos_of_ne_zero (abs_ne_zero.mp hu_ne)) (by linarith)), ← sq_abs]
    field_simp [hu_ne]
  exact ⟨hp_norm, hp1.prodMk_nhds hp2⟩

/-! ### Section 4.1(c): Non-Interior-Apex Hull Characterization -/

private theorem ray_inter_parabolicBowl_subset_nonInterior {Δ : ℝ} (hΔ : Δ < 0)
    {d c : ℝ × ℝ} {φ₁ φ₂ : ℝ}
    (hy'_nonneg : 0 ≤ bowlFn Δ (transformedConeApex d c φ₁ φ₂))
    {r : ℝ × ℝ} (hr_unit : r.1 ^ 2 + r.2 ^ 2 = 1)
    (hr_in_cone : ∀ lam : ℝ, 0 ≤ lam →
      transformedConeApex d c φ₁ φ₂ + lam • r ∈ transformedCone d c φ₁ φ₂)
    {r_perp : ℝ × ℝ} (hr_perp : r.1 * r_perp.1 + r.2 * r_perp.2 = 0)
    (hr_perp_unit : r_perp.1 ^ 2 + r_perp.2 ^ 2 = 1)
    (hcone_perp : ∀ p : ℝ × ℝ,
      0 ≤ r.1 * (p.1 - (transformedConeApex d c φ₁ φ₂).1) +
        r.2 * (p.2 - (transformedConeApex d c φ₁ φ₂).2) →
      0 ≤ r_perp.1 * (p.1 - (transformedConeApex d c φ₁ φ₂).1) +
        r_perp.2 * (p.2 - (transformedConeApex d c φ₁ φ₂).2) →
      p ∈ transformedCone d c φ₁ φ₂)
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    (hbowl₀ : bowlFn Δ (transformedConeApex d c φ₁ φ₂ + lam₀ • r) ≤ 0) :
    transformedConeApex d c φ₁ φ₂ + lam₀ • r ∈
      closedConvexHull ℝ (parabolicBoundary Δ ∩ transformedCone d c φ₁ φ₂) := by
  set y' := transformedConeApex d c φ₁ φ₂
  set K := transformedCone d c φ₁ φ₂
  set C := closedConvexHull ℝ (parabolicBoundary Δ ∩ K)
  by_cases hrec : IsRecessionRay r
  · rw [isRecessionRay_def] at hrec; rcases hrec with ⟨hr2, hr1⟩
    have hr1_eq : r.1 = -1 := by nlinarith
    have hrp1 : r_perp.1 = 0 := by rw [hr2, hr1_eq] at hr_perp; linarith
    have hrp2_sq : r_perp.2 ^ 2 = 1 := by rw [hrp1] at hr_perp_unit; linarith
    let σ := r_perp.2
    let q₀ := bowlFn Δ y'
    let v := y' + q₀ • r
    have hv_bd : bowlFn Δ v = 0 := by
      rw [bowlFn_add_smul_eq_rayQuadEval]
      simp only [rayQuadEval_def, rayQuadNu_def, rayQuadChi_def, hr2, hr1_eq]
      dsimp [q₀]; ring
    have hv_mem : v ∈ C :=
      subset_closedConvexHull ⟨(mem_parabolicBoundary_iff).mpr hv_bd, hr_in_cone q₀ hy'_nonneg⟩
    have hv2 : v.2 = y'.2 := by simp [v, hr2]
    have hv1_eq : v.1 = v.2 ^ 2 / Δ := by
      rw [bowlFn_def, sub_eq_zero] at hv_bd; exact hv_bd
    have hs_nonneg : 0 ≤ lam₀ - q₀ := by
      rw [bowlFn_add_smul_eq_rayQuadEval] at hbowl₀
      simp only [rayQuadEval_def, rayQuadNu_def, rayQuadChi_def, hr2, hr1_eq] at hbowl₀
      dsimp [q₀]; ring_nf at hbowl₀; linarith
    let t : ℕ → ℝ := fun k ↦ 2 * |v.2| + (k : ℝ) + 1
    let p : ℕ → ℝ × ℝ := fun k ↦ ((v.2 + σ * t k) ^ 2 / Δ, v.2 + σ * t k)
    have hp_mem : ∀ k, p k ∈ parabolicBoundary Δ ∩ K := by
      intro k
      refine ⟨?_, hcone_perp (p k) ?_ ?_⟩
      · rw [mem_parabolicBoundary_iff, bowlFn_def]; simp [p]
      · rw [hr2, hr1_eq, zero_mul, add_zero]
        have hstep1 : v.1 - (p k).1 = -((2 * σ * v.2 + t k) * t k) / Δ := by
          dsimp [p]; rw [hv1_eq]
          have : (v.2 + σ * t k) ^ 2 = v.2 ^ 2 + 2 * σ * v.2 * t k + σ ^ 2 * t k ^ 2 := by ring
          rw [this, hrp2_sq]; ring
        have hlin : 0 ≤ 2 * σ * v.2 + t k := by
          have habs : |σ * v.2| ≤ |v.2| := by
            rw [abs_mul]; have : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
            rw [this, one_mul]
          dsimp [t]; linarith [neg_abs_le (σ * v.2), Nat.cast_nonneg (α := ℝ) k]
        have hdiff : 0 ≤ v.1 - (p k).1 := by
          rw [hstep1]
          exact div_nonneg_of_nonpos (by nlinarith [show 0 ≤ t k by dsimp [t]; positivity]) hΔ.le
        have : v.1 = y'.1 - q₀ := by simp [v, hr1_eq]; ring
        linarith
      · rw [hrp1, zero_mul, zero_add]; dsimp [p]; rw [hv2]
        have : σ * (y'.2 + σ * t k - y'.2) = σ ^ 2 * t k := by ring
        rw [this, hrp2_sq, one_mul]; dsimp [t]; positivity
    rcases tendsto_parabola_branch_dir (v₂ := v.2) hΔ hrp2_sq with ⟨hp_norm, hp_dir⟩
    have hrec_mem := recession_ray_mem_closedConvexHull hp_mem hp_norm hp_dir hv_mem hs_nonneg
    have heq : y' + lam₀ • r = v + (lam₀ - q₀) • (-1, 0) := by
      ext <;> simp [v, hr1_eq, hr2]; ring
    rwa [heq]
  · by_cases hr2 : r.2 = 0
    · have hr1_eq : r.1 = 1 := by
        have hnotlt : ¬ r.1 < 0 := fun h ↦ hrec ((isRecessionRay_def r).mpr ⟨hr2, h⟩)
        nlinarith
      rw [bowlFn_add_smul_eq_rayQuadEval] at hbowl₀
      simp only [rayQuadEval_def, rayQuadNu_def, rayQuadChi_def, hr2, hr1_eq] at hbowl₀
      ring_nf at hbowl₀
      have hlam_eq : lam₀ = 0 := by linarith
      rw [hlam_eq, zero_smul, add_zero]
      exact subset_closedConvexHull ⟨(mem_parabolicBoundary_iff).mpr (by linarith),
        by simpa using hr_in_cone 0 le_rfl⟩
    · set h : ℝ → ℝ := fun lam ↦ bowlFn Δ (y' + lam • r)
      have hcont : Continuous h := by
        change Continuous fun lam : ℝ ↦ (y' + lam • r).1 - (y' + lam • r).2 ^ 2 / Δ
        fun_prop
      have hh0 : 0 ≤ h 0 := by simpa [h] using hy'_nonneg
      rcases intermediate_value_Icc' hlam₀ hcont.continuousOn ⟨hbowl₀, hh0⟩ with
        ⟨a, ⟨ha0, hal⟩, ha_eq⟩
      set ν := rayQuadNu Δ r
      set χ := rayQuadChi Δ y' r
      have hν_pos : 0 < ν := div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hr2]) hΔ
      let M := max (lam₀ + 1) ((|χ| + |bowlFn Δ y'| + 1) / ν + 1)
      have hM_gt : lam₀ < M := lt_of_lt_of_le (lt_add_one lam₀) (le_max_left _ _)
      have hM_pos : 0 < h M := by
        dsimp [h]; rw [bowlFn_add_smul_eq_rayQuadEval, rayQuadEval_def]
        change 0 < ν * M ^ 2 + χ * M + bowlFn Δ y'
        have hM1 : 1 ≤ M := le_trans (by linarith) (le_max_left _ _)
        have hM2 : (|χ| + |bowlFn Δ y'| + 1) / ν ≤ M := le_trans (by linarith) (le_max_right _ _)
        have h1 : |χ| + |bowlFn Δ y'| + 1 ≤ ν * M := by
          have := (div_le_iff₀ hν_pos).mp hM2; linarith
        have hνM2 : (|χ| + |bowlFn Δ y'| + 1) * M ≤ ν * M ^ 2 := by
          calc (|χ| + |bowlFn Δ y'| + 1) * M ≤ (ν * M) * M :=
                mul_le_mul_of_nonneg_right h1 (by linarith)
            _ = ν * M ^ 2 := by ring
        have hχM : -(|χ| * M) ≤ χ * M := by
          rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le χ) (by linarith)
        have hbM : |bowlFn Δ y'| ≤ |bowlFn Δ y'| * M := by
          simpa using mul_le_mul_of_nonneg_left hM1 (abs_nonneg (bowlFn Δ y'))
        have hM_le : M ≤ M * M := by simpa using mul_le_mul_of_nonneg_left hM1 (by linarith)
        have hlin : (|χ| + |bowlFn Δ y'| + 1) * M = |χ| * M + |bowlFn Δ y'| * M + M := by ring
        linarith [neg_abs_le (bowlFn Δ y')]
      rcases intermediate_value_Icc hM_gt.le hcont.continuousOn ⟨hbowl₀, hM_pos.le⟩ with
        ⟨b, ⟨hlb, _⟩, hb_eq⟩
      have hpa : (y' + lam₀ • r) + (a - lam₀) • r ∈ C := by
        have heq : (y' + lam₀ • r) + (a - lam₀) • r = y' + a • r := by
          ext <;> simp <;> ring
        rw [heq]; exact subset_closedConvexHull ⟨(mem_parabolicBoundary_iff).mpr ha_eq,
          hr_in_cone a ha0⟩
      have hpb : (y' + lam₀ • r) + (b - lam₀) • r ∈ C := by
        have heq : (y' + lam₀ • r) + (b - lam₀) • r = y' + b • r := by
          ext <;> simp <;> ring
        rw [heq]; exact subset_closedConvexHull ⟨(mem_parabolicBoundary_iff).mpr hb_eq,
          hr_in_cone b (le_trans ha0 (le_trans hal hlb))⟩
      exact segment_mem_of_endpoints convex_closedConvexHull (by linarith) (by linarith) hpa hpb

/-- Theorem 5 (`thm:closure-conv-diff`, boundary case): when $q(\tilde{y}') \ge 0$ and
$S = \mathrm{bd}(C_{\mathrm{P}})$, $\mathrm{cl}(\mathrm{conv}(S \cap \tilde{K}_{\mathrm{JR}})) =
\tilde{K}_{\mathrm{JR}} \cap C_{\mathrm{P}}$. -/
theorem nonInteriorApex_boundary {Δ : ℝ} (hΔ : Δ < 0)
    {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) {φ₁ φ₂ : ℝ}
    (hy'_nonneg : 0 ≤ bowlFn Δ (transformedConeApex d c φ₁ φ₂))
    {S : Set (ℝ × ℝ)} (hS : S = parabolicBoundary Δ) :
    closedConvexHull ℝ (S ∩ transformedCone d c φ₁ φ₂) =
      transformedCone d c φ₁ φ₂ ∩ parabolicBowl Δ := by
  subst hS
  set K := transformedCone d c φ₁ φ₂
  set y' := transformedConeApex d c φ₁ φ₂
  set r₁ := transformedRay1 d
  set r₂ := transformedRay2 d
  set C := closedConvexHull ℝ (parabolicBoundary Δ ∩ K)
  rcases transformedRay_orthonormal hd with ⟨hr1_u, hr2_u, hr12_ortho⟩
  have hcone_coords : ∀ p : ℝ × ℝ,
      0 ≤ r₁.1 * (p.1 - y'.1) + r₁.2 * (p.2 - y'.2) →
      0 ≤ r₂.1 * (p.1 - y'.1) + r₂.2 * (p.2 - y'.2) → p ∈ K := by
    intro p h1 h2
    rw [mem_transformedCone_iff_exists_nonneg hd]
    exact ⟨_, _, h1, h2, cone_ray_decomp hd y' p⟩
  have hr1_cone : ∀ lam : ℝ, 0 ≤ lam → y' + lam • r₁ ∈ K := fun lam hlam ↦
    (mem_transformedCone_iff_exists_nonneg hd).mpr ⟨lam, 0, hlam, le_rfl, by simp [y', r₁]⟩
  have hr2_cone : ∀ lam : ℝ, 0 ≤ lam → y' + lam • r₂ ∈ K := fun lam hlam ↦
    (mem_transformedCone_iff_exists_nonneg hd).mpr ⟨0, lam, le_rfl, hlam, by simp [y', r₂]⟩
  apply Set.Subset.antisymm
  · refine closedConvexHull_min ?_ ((convex_transformedCone d c φ₁ φ₂).inter
      (convex_parabolicBowl hΔ)) ((isClosed_transformedCone d c φ₁ φ₂).inter
      (isClosed_parabolicBowl Δ))
    rintro y ⟨hyB, hyK⟩
    exact ⟨hyK, (mem_parabolicBowl_iff).mpr (le_of_eq ((mem_parabolicBoundary_iff).mp hyB))⟩
  · rintro z ⟨hzK, hzB⟩
    rw [mem_parabolicBowl_iff] at hzB
    rcases (mem_transformedCone_iff_exists_nonneg hd).mp hzK with ⟨η₁, η₂, hη₁, hη₂, rfl⟩
    rcases eq_or_lt_of_le hη₁ with rfl | hη₁_pos
    · simp only [zero_smul, add_zero] at hzB ⊢
      exact ray_inter_parabolicBowl_subset_nonInterior hΔ hy'_nonneg hr2_u hr2_cone
        (by linarith) hr1_u (fun p h2 h1 ↦ hcone_coords p h1 h2) hη₂ hzB
    · rcases eq_or_lt_of_le hη₂ with rfl | hη₂_pos
      · simp only [zero_smul, add_zero] at hzB ⊢
        exact ray_inter_parabolicBowl_subset_nonInterior hΔ hy'_nonneg hr1_u hr1_cone
          hr12_ortho hr2_u hcone_coords hη₁ hzB
      · set z₀ := y' + η₁ • r₁ + η₂ • r₂
        let w := r₁ - r₂
        let g : ℝ → ℝ := fun t ↦ bowlFn Δ (z₀ + t • w)
        have hg_cont : Continuous g := by
          change Continuous fun t : ℝ ↦ (z₀ + t • w).1 - (z₀ + t • w).2 ^ 2 / Δ
          fun_prop
        have hg0 : g 0 ≤ 0 := by simpa [g] using hzB
        have h_right : ∃ t₂ : ℝ, 0 ≤ t₂ ∧ z₀ + t₂ • w ∈ C := by
          by_cases htop : g η₂ ≤ 0
          · have hray : z₀ + η₂ • w = y' + (η₁ + η₂) • r₁ := by
              ext <;> simp [z₀, w] <;> ring
            refine ⟨η₂, hη₂_pos.le, ?_⟩
            rw [hray]
            exact ray_inter_parabolicBowl_subset_nonInterior hΔ hy'_nonneg hr1_u hr1_cone
              hr12_ortho hr2_u hcone_coords (by linarith) (hray ▸ htop)
          · push Not at htop
            rcases intermediate_value_Icc hη₂_pos.le hg_cont.continuousOn ⟨hg0, htop.le⟩ with
              ⟨t₂, ⟨ht2_0, ht2_le⟩, ht2_eq⟩
            refine ⟨t₂, ht2_0, subset_closedConvexHull ⟨(mem_parabolicBoundary_iff).mpr ht2_eq, ?_⟩⟩
            rw [mem_transformedCone_iff_exists_nonneg hd]
            refine ⟨η₁ + t₂, η₂ - t₂, by linarith, by linarith, ?_⟩
            ext <;> simp [z₀, w] <;> ring
        have h_left : ∃ t₁ : ℝ, t₁ ≤ 0 ∧ z₀ + t₁ • w ∈ C := by
          by_cases hbot : g (-η₁) ≤ 0
          · have hray : z₀ + (-η₁) • w = y' + (η₁ + η₂) • r₂ := by
              ext <;> simp [z₀, w] <;> ring
            refine ⟨-η₁, by linarith, ?_⟩
            rw [hray]
            exact ray_inter_parabolicBowl_subset_nonInterior hΔ hy'_nonneg hr2_u hr2_cone
              (by linarith) hr1_u (fun p h2 h1 ↦ hcone_coords p h1 h2) (by linarith) (hray ▸ hbot)
          · push Not at hbot
            rcases intermediate_value_Icc' (by linarith : -η₁ ≤ 0) hg_cont.continuousOn
              ⟨hg0, hbot.le⟩ with ⟨t₁, ⟨ht1_ge, ht1_0⟩, ht1_eq⟩
            refine ⟨t₁, ht1_0, subset_closedConvexHull ⟨(mem_parabolicBoundary_iff).mpr ht1_eq, ?_⟩⟩
            rw [mem_transformedCone_iff_exists_nonneg hd]
            refine ⟨η₁ + t₁, η₂ - t₁, by linarith, by linarith, ?_⟩
            ext <;> simp [z₀, w] <;> ring
        rcases h_left with ⟨t₁, ht1_0, hz1⟩
        rcases h_right with ⟨t₂, ht2_0, hz2⟩
        exact segment_mem_of_endpoints convex_closedConvexHull ht1_0 ht2_0 hz1 hz2

/-- Theorem 5 (`thm:closure-conv-diff`, solid case): when $q(\tilde{y}') \ge 0$ and
$S = \mathrm{cl}(C_{\mathrm{P}}^c)$, $\mathrm{cl}(\mathrm{conv}(S \cap \tilde{K}_{\mathrm{JR}})) =
\tilde{K}_{\mathrm{JR}}$. -/
theorem nonInteriorApex_solid {Δ : ℝ} (hΔ : Δ < 0)
    {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) {φ₁ φ₂ : ℝ}
    (hy'_nonneg : 0 ≤ bowlFn Δ (transformedConeApex d c φ₁ φ₂))
    {S : Set (ℝ × ℝ)} (hS : S = parabolicExterior Δ) :
    closedConvexHull ℝ (S ∩ transformedCone d c φ₁ φ₂) =
      transformedCone d c φ₁ φ₂ := by
  subst hS
  set K := transformedCone d c φ₁ φ₂
  apply Set.Subset.antisymm
  · exact closedConvexHull_min Set.inter_subset_right (convex_transformedCone d c φ₁ φ₂)
      (isClosed_transformedCone d c φ₁ φ₂)
  · have hbd_sub : parabolicBoundary Δ ∩ K ⊆ parabolicExterior Δ ∩ K := fun y hy ↦
      ⟨(mem_parabolicExterior_iff).mpr (le_of_eq ((mem_parabolicBoundary_iff).mp hy.1).symm), hy.2⟩
    have hcap_sub : K ∩ parabolicBowl Δ ⊆ closedConvexHull ℝ (parabolicExterior Δ ∩ K) := by
      rw [← nonInteriorApex_boundary hΔ hd hy'_nonneg rfl]
      exact closedConvexHull_min (Set.Subset.trans hbd_sub subset_closedConvexHull)
        convex_closedConvexHull isClosed_closedConvexHull
    intro z hzK
    rcases le_total (bowlFn Δ z) 0 with hle | hge
    · exact hcap_sub ⟨hzK, (mem_parabolicBowl_iff).mpr hle⟩
    · exact subset_closedConvexHull ⟨(mem_parabolicExterior_iff).mpr hge, hzK⟩

/-! ### Section 4.1(d): Interior-Apex Hull Characterization -/

/-- Closed secant half-space $H_{12}$ bounded by the chord through $\tilde{v}_1, \tilde{v}_2$
and excluding $\tilde{y}'$ (`thm:conv-hull-interior-apex(i)`). -/
def secantHalfSpace (d c : ℝ × ℝ) (φ₁ φ₂ lam₁ lam₂ : ℝ) : Set (ℝ × ℝ) :=
  let y' := transformedConeApex d c φ₁ φ₂
  let r₁ := transformedRay1 d
  let r₂ := transformedRay2 d
  {y | 1 ≤ (r₁.1 * (y.1 - y'.1) + r₁.2 * (y.2 - y'.2)) / lam₁ +
           (r₂.1 * (y.1 - y'.1) + r₂.2 * (y.2 - y'.2)) / lam₂}

@[simp]
theorem mem_secantHalfSpace_iff {d c : ℝ × ℝ} {φ₁ φ₂ lam₁ lam₂ : ℝ} {y : ℝ × ℝ} :
    y ∈ secantHalfSpace d c φ₁ φ₂ lam₁ lam₂ ↔
      1 ≤ ((transformedRay1 d).1 * (y.1 - (transformedConeApex d c φ₁ φ₂).1) +
             (transformedRay1 d).2 * (y.2 - (transformedConeApex d c φ₁ φ₂).2)) / lam₁ +
           ((transformedRay2 d).1 * (y.1 - (transformedConeApex d c φ₁ φ₂).1) +
             (transformedRay2 d).2 * (y.2 - (transformedConeApex d c φ₁ φ₂).2)) / lam₂ := by
  delta secantHalfSpace; rfl

/-- Closed half-space $H_{\tilde{v}}$ bounded by the line through $\tilde{v}$ parallel to the
recession ray and excluding $\tilde{y}'$ (`thm:conv-hull-interior-apex(ii)`). -/
def recessionSecantHalfSpace (d c : ℝ × ℝ) (φ₁ φ₂ : ℝ) (r_nonrec : ℝ × ℝ) (lam_v : ℝ) :
    Set (ℝ × ℝ) :=
  let y' := transformedConeApex d c φ₁ φ₂
  {y | lam_v ≤ r_nonrec.1 * (y.1 - y'.1) + r_nonrec.2 * (y.2 - y'.2)}

@[simp]
theorem mem_recessionSecantHalfSpace_iff {d c : ℝ × ℝ} {φ₁ φ₂ : ℝ}
    {r_nonrec : ℝ × ℝ} {lam_v : ℝ} {y : ℝ × ℝ} :
    y ∈ recessionSecantHalfSpace d c φ₁ φ₂ r_nonrec lam_v ↔
      lam_v ≤ r_nonrec.1 * (y.1 - (transformedConeApex d c φ₁ φ₂).1) +
        r_nonrec.2 * (y.2 - (transformedConeApex d c φ₁ φ₂).2) := by
  delta recessionSecantHalfSpace; rfl

/-- Existence and uniqueness of the positive exit step length along any non-recession boundary
ray when $q(\tilde{y}') < 0$. -/
theorem ray_unique_exit_of_interior_apex {Δ : ℝ} (hΔ : Δ < 0) {y' r : ℝ × ℝ}
    (hr : r.1 ^ 2 + r.2 ^ 2 = 1) (hy' : bowlFn Δ y' < 0) (hnrec : ¬ IsRecessionRay r) :
    ∃ lam > 0, rayQuadEval Δ y' r lam = 0 ∧
      (∀ t : ℝ, 0 ≤ t → t < lam → rayQuadEval Δ y' r t < 0) ∧
      (∀ t : ℝ, lam < t → 0 < rayQuadEval Δ y' r t) := by
  by_cases hr2 : r.2 = 0
  · have hr1 : r.1 = 1 := by
      have hnotlt : ¬ r.1 < 0 := fun h ↦ hnrec ((isRecessionRay_def r).mpr ⟨hr2, h⟩)
      nlinarith
    refine ⟨-bowlFn Δ y', by linarith, ?_, ?_, ?_⟩
    · simp only [rayQuadEval_def, rayQuadNu_def, rayQuadChi_def, hr2, hr1]; ring
    · intro t _ ht
      simp only [rayQuadEval_def, rayQuadNu_def, rayQuadChi_def, hr2, hr1]; ring_nf; linarith
    · intro t ht
      simp only [rayQuadEval_def, rayQuadNu_def, rayQuadChi_def, hr2, hr1]; ring_nf; linarith
  · set ν := rayQuadNu Δ r
    set χ := rayQuadChi Δ y' r
    set q₀ := bowlFn Δ y'
    have hν : 0 < ν := div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hr2]) hΔ
    set disc := χ ^ 2 - 4 * ν * q₀
    have hdisc_gt : χ ^ 2 < disc := by dsimp [disc]; nlinarith
    set s := Real.sqrt disc
    have hs_sq : s ^ 2 = disc := Real.sq_sqrt (le_trans (sq_nonneg χ) hdisc_gt.le)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg disc
    have hs_gt_abs : |χ| < s := by nlinarith [abs_mul_abs_self χ, abs_nonneg χ]
    have hχ_lt_s : χ < s := lt_of_le_of_lt (le_abs_self χ) hs_gt_abs
    have hχ_add_s : 0 < χ + s := by linarith [neg_abs_le χ]
    have hnum_pos : 0 < -χ + s := by convert sub_pos.mpr hχ_lt_s using 1; ring
    set lam := (-χ + s) / (2 * ν)
    have hlam_pos : 0 < lam := div_pos hnum_pos (by linarith)
    have hzero : 2 * ν * lam + χ - s = 0 := by dsimp [lam]; field_simp [hν.ne']; ring
    have hfact : ∀ t : ℝ,
        4 * ν * rayQuadEval Δ y' r t = (2 * ν * t + χ - s) * (2 * ν * t + χ + s) := by
      intro t; rw [rayQuadEval_def]
      calc 4 * ν * (ν * t ^ 2 + χ * t + q₀)
          = (2 * ν * t + χ) ^ 2 - disc := by dsimp [disc]; ring
        _ = (2 * ν * t + χ) ^ 2 - s ^ 2 := by rw [← hs_sq]
        _ = (2 * ν * t + χ - s) * (2 * ν * t + χ + s) := by ring
    refine ⟨lam, hlam_pos, ?_, ?_, ?_⟩
    · have h4 := hfact lam; rw [hzero, zero_mul] at h4
      exact (mul_eq_zero.mp h4).resolve_left (by linarith)
    · intro t ht0 ht_lt
      have h1 : 2 * ν * t + χ - s < 0 := by nlinarith
      have h4 := hfact t
      have hprod : (2 * ν * t + χ - s) * (2 * ν * t + χ + s) < 0 :=
        mul_neg_of_neg_of_pos h1 (by nlinarith)
      nlinarith
    · intro t ht_gt
      have h1 : 0 < 2 * ν * t + χ - s := by nlinarith
      have h4 := hfact t
      have hprod : 0 < (2 * ν * t + χ - s) * (2 * ν * t + χ + s) :=
        mul_pos h1 (by nlinarith [lt_trans hlam_pos ht_gt])
      nlinarith

private lemma solidHull_of_boundaryHull {Δ : ℝ} {K H : Set (ℝ × ℝ)}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hH_closed : IsClosed H) (hH_conv : Convex ℝ H)
    (hK_H_sub : ∀ z ∈ K, z ∉ H → bowlFn Δ z < 0)
    (hbd_hull : closedConvexHull ℝ (parabolicBoundary Δ ∩ K) = parabolicBowl Δ ∩ H) :
    closedConvexHull ℝ (parabolicExterior Δ ∩ K) = K ∩ H := by
  apply Set.Subset.antisymm
  · refine closedConvexHull_min ?_ (hK_conv.inter hH_conv) (hK_closed.inter hH_closed)
    rintro z ⟨hzE, hzK⟩
    refine ⟨hzK, ?_⟩
    by_contra hzH
    linarith [hK_H_sub z hzK hzH, (mem_parabolicExterior_iff).mp hzE]
  · have hbd_sub : parabolicBoundary Δ ∩ K ⊆ parabolicExterior Δ ∩ K := fun z hz ↦
      ⟨(mem_parabolicExterior_iff).mpr (le_of_eq ((mem_parabolicBoundary_iff).mp hz.1).symm), hz.2⟩
    have hbowl_sub : parabolicBowl Δ ∩ H ⊆ closedConvexHull ℝ (parabolicExterior Δ ∩ K) := by
      rw [← hbd_hull]
      exact closedConvexHull_min (Set.Subset.trans hbd_sub subset_closedConvexHull)
        convex_closedConvexHull isClosed_closedConvexHull
    rintro z ⟨hzK, hzH⟩
    rcases le_total (bowlFn Δ z) 0 with hle | hge
    · exact hbowl_sub ⟨(mem_parabolicBowl_iff).mpr hle, hzH⟩
    · exact subset_closedConvexHull ⟨(mem_parabolicExterior_iff).mpr hge, hzK⟩

private lemma nonneg_coord_of_secant_exit {Δ : ℝ} (hΔ : Δ < 0) {y' r_a r_b z : ℝ × ℝ}
    {lam_a lam_b η_a η_b : ℝ} (hlam_a : 0 < lam_a) (hlam_b : 0 < lam_b)
    (hz_eq : z = y' + η_a • r_a + η_b • r_b) (hzB : bowlFn Δ z ≤ 0)
    (hη_sum : 1 ≤ η_a / lam_a + η_b / lam_b)
    (hq_a : bowlFn Δ (y' + lam_a • r_a) = 0)
    (hpos_b : ∀ t : ℝ, lam_b < t → 0 < rayQuadEval Δ y' r_b t)
    (hcoord_a : r_a.1 * ((y' + lam_a • r_a).1 - y'.1) +
      r_a.2 * ((y' + lam_a • r_a).2 - y'.2) = lam_a)
    (hcoord_z : r_a.1 * (z.1 - y'.1) + r_a.2 * (z.2 - y'.2) = η_a) :
    0 ≤ η_a := by
  by_contra hη_neg
  push Not at hη_neg
  set v_a := y' + lam_a • r_a
  let α := (-η_a) / (lam_a - η_a)
  have hden : 0 < lam_a - η_a := by linarith
  have hα0 : 0 < α := div_pos (by linarith) hden
  have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
  let p := (1 - α) • z + α • v_a
  have hp_bowl : bowlFn Δ p ≤ 0 :=
    (mem_parabolicBowl_iff).mp (convex_parabolicBowl hΔ
      ((mem_parabolicBowl_iff).mpr hzB) ((mem_parabolicBowl_iff).mpr (le_of_eq hq_a))
      (by linarith) hα0.le (by ring))
  set τ := (1 - α) * η_b
  have hτ_ge : lam_b ≤ τ := by
    dsimp [τ, α]
    have h1 : 1 - (-η_a) / (lam_a - η_a) = lam_a / (lam_a - η_a) := by
      field_simp [hden.ne']; ring
    rw [h1, div_mul_eq_mul_div, le_div_iff₀ hden]
    have h2 : (1 - η_b / lam_b) * lam_a ≤ η_a := (le_div_iff₀ hlam_a).mp (by linarith)
    have h3 : (1 - η_b / lam_b) * lam_a * lam_b ≤ η_a * lam_b :=
      mul_le_mul_of_nonneg_right h2 hlam_b.le
    have h4 : (1 - η_b / lam_b) * lam_a * lam_b = (lam_b - η_b) * lam_a := by
      field_simp [hlam_b.ne']
    nlinarith
  have hp_ray : p = y' + τ • r_b := by
    ext
    · simp only [p, v_a, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [hz_eq]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      dsimp [τ, α]; field_simp [hden.ne']; ring
    · simp only [p, v_a, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hz_eq]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      dsimp [τ, α]; field_simp [hden.ne']; ring
  rw [hp_ray, bowlFn_add_smul_eq_rayQuadEval] at hp_bowl
  rcases eq_or_lt_of_le hτ_ge with hτ_eq | hτ_gt
  · have hmid0 : bowlFn Δ ((1 - α) • z + α • v_a) = 0 := by
      change bowlFn Δ p = 0
      rw [hp_ray, bowlFn_add_smul_eq_rayQuadEval, ← hτ_eq]
      have hcont : Continuous (rayQuadEval Δ y' r_b) := by
        change Continuous fun t ↦ rayQuadEval Δ y' r_b t
        simp only [rayQuadEval_def]; fun_prop
      have hge0 : 0 ≤ rayQuadEval Δ y' r_b lam_b := by
        by_contra hlt
        push Not at hlt
        rcases intermediate_value_Icc (by linarith : lam_b ≤ lam_b + 1) hcont.continuousOn
          ⟨hlt.le, (hpos_b (lam_b + 1) (by linarith)).le⟩ with ⟨t₀, ⟨ht0_ge, _⟩, ht0_eq⟩
        rcases eq_or_lt_of_le ht0_ge with rfl | ht0_gt
        · linarith
        · linarith [hpos_b t₀ ht0_gt]
      exact le_antisymm (hτ_eq ▸ hp_bowl) hge0
    have hid := bowlFn_convex_combo hΔ (by ring : (1 - α) + α = 1) z v_a
    rw [hmid0, hq_a, mul_zero, add_zero, zero_sub] at hid
    have hnonpos : (1 - α) * α * (z.2 - v_a.2) ^ 2 / Δ ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by positivity) hΔ.le
    have hz_term : (1 - α) * bowlFn Δ z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hzB
    have hdiv0 : (1 - α) * α * (z.2 - v_a.2) ^ 2 / Δ = 0 := by linarith
    have hnum0 : (1 - α) * α * (z.2 - v_a.2) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hdiv0).resolve_right hΔ.ne
    have hz2 : z.2 = v_a.2 := by
      have : (z.2 - v_a.2) ^ 2 = 0 :=
        (mul_eq_zero.mp hnum0).resolve_left (mul_pos (by linarith) hα0).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hz1 : z.1 = v_a.1 := by
      have hqz0 : bowlFn Δ z = 0 := by
        have hmul0 : (1 - α) * bowlFn Δ z = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left (by linarith)
      rw [bowlFn_def, sub_eq_zero] at hqz0 hq_a
      rw [hqz0, hq_a, hz2]
    have hη_eq : η_a = lam_a := by rw [← hcoord_z, Prod.ext hz1 hz2, hcoord_a]
    linarith
  · exact absurd (hpos_b τ hτ_gt) (not_lt.mpr hp_bowl)

private lemma secantHalfSpace_isClosed_convex {d c : ℝ × ℝ} {φ₁ φ₂ lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    IsClosed (secantHalfSpace d c φ₁ φ₂ lam₁ lam₂) ∧
      Convex ℝ (secantHalfSpace d c φ₁ φ₂ lam₁ lam₂) := by
  set y' := transformedConeApex d c φ₁ φ₂
  set r₁ := transformedRay1 d
  set r₂ := transformedRay2 d
  refine ⟨?_, ?_⟩
  · unfold secantHalfSpace; refine isClosed_le continuous_const ?_; fun_prop
  · intro x hx y hy a b ha hb hab
    simp only [secantHalfSpace, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    have hy1 : y'.1 = (a + b) * y'.1 := by rw [hab, one_mul]
    have hy2 : y'.2 = (a + b) * y'.2 := by rw [hab, one_mul]
    have hlin : (r₁.1 * (a * x.1 + b * y.1 - y'.1) + r₁.2 * (a * x.2 + b * y.2 - y'.2)) / lam₁ +
        (r₂.1 * (a * x.1 + b * y.1 - y'.1) + r₂.2 * (a * x.2 + b * y.2 - y'.2)) / lam₂ =
        a * ((r₁.1 * (x.1 - y'.1) + r₁.2 * (x.2 - y'.2)) / lam₁ +
             (r₂.1 * (x.1 - y'.1) + r₂.2 * (x.2 - y'.2)) / lam₂) +
        b * ((r₁.1 * (y.1 - y'.1) + r₁.2 * (y.2 - y'.2)) / lam₁ +
             (r₂.1 * (y.1 - y'.1) + r₂.2 * (y.2 - y'.2)) / lam₂) := by
      conv_lhs => rw [hy1, hy2]
      field_simp [hlam₁.ne', hlam₂.ne']; ring
    rw [hlin]; nlinarith [hlam₁, hlam₂]

private lemma interiorApex_outside_secant_bowl {Δ : ℝ} (hΔ : Δ < 0)
    {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) {φ₁ φ₂ lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hy'_neg : bowlFn Δ (transformedConeApex d c φ₁ φ₂) < 0)
    (hv₁_q : bowlFn Δ (transformedConeApex d c φ₁ φ₂ + lam₁ • transformedRay1 d) = 0)
    (hv₂_q : bowlFn Δ (transformedConeApex d c φ₁ φ₂ + lam₂ • transformedRay2 d) = 0)
    {z : ℝ × ℝ} (hzK : z ∈ transformedCone d c φ₁ φ₂)
    (hzH : z ∉ secantHalfSpace d c φ₁ φ₂ lam₁ lam₂) :
    bowlFn Δ z < 0 := by
  set y' := transformedConeApex d c φ₁ φ₂
  set r₁ := transformedRay1 d
  set r₂ := transformedRay2 d
  set v₁ := y' + lam₁ • r₁
  set v₂ := y' + lam₂ • r₂
  rcases (mem_transformedCone_iff_exists_nonneg hd).mp hzK with ⟨η₁, η₂, hη₁, hη₂, rfl⟩
  have hc := cone_ray_coords_eval hd y' η₁ η₂
  simp only [secantHalfSpace, Set.mem_ofPred_eq, not_le] at hzH
  rw [hc.1, hc.2] at hzH
  let α := η₁ / lam₁; let β := η₂ / lam₂; let γ := 1 - α - β
  have hα : 0 ≤ α := div_nonneg hη₁ hlam₁.le
  have hβ : 0 ≤ β := div_nonneg hη₂ hlam₂.le
  have hγ : 0 < γ := by dsimp [γ, α, β]; linarith
  have hcomb : y' + η₁ • r₁ + η₂ • r₂ = γ • y' + (α • v₁ + β • v₂) := by
    ext <;> simp only [v₁, v₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> dsimp [γ, α, β] <;> field_simp [hlam₁.ne', hlam₂.ne'] <;> ring
  rw [hcomb]
  by_cases hαβ0 : α + β = 0
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hγ1 : γ = 1 := by dsimp [γ]; linarith
    simpa [hα0, hβ0, hγ1] using hy'_neg
  · have hαβ_pos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hαβ0)
    let u := (α / (α + β)) • v₁ + (β / (α + β)) • v₂
    have hu_bowl : bowlFn Δ u ≤ 0 := (mem_parabolicBowl_iff).mp
      (convex_parabolicBowl hΔ ((mem_parabolicBowl_iff).mpr (le_of_eq hv₁_q))
        ((mem_parabolicBowl_iff).mpr (le_of_eq hv₂_q)) (div_nonneg hα hαβ_pos.le)
        (div_nonneg hβ hαβ_pos.le) (by field_simp [hαβ_pos.ne']))
    have hdecomp : γ • y' + (α • v₁ + β • v₂) = γ • y' + (α + β) • u := by
      ext <;> simp only [u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> field_simp [hαβ_pos.ne']
    rw [hdecomp]
    have hid := bowlFn_convex_combo hΔ (by dsimp [γ]; ring : γ + (α + β) = 1) y' u
    have hnonpos : γ * (α + β) * (y'.2 - u.2) ^ 2 / Δ ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by positivity) hΔ.le
    nlinarith

/-- Theorem 6 (`thm:conv-hull-interior-apex`, Case (i)): when $q(\tilde{y}') < 0$ and neither
boundary ray of $\tilde{K}_{\mathrm{JR}}$ is a recession ray, each ray $\tilde{R}_i$ meets
$\mathrm{bd}(C_{\mathrm{P}})$ at a unique $\tilde{v}_i = \tilde{y}' + \lambda_i \tilde{r}_i$
($\lambda_i > 0$), $H_{12}$ is the closed half-space bounded by the line through $\tilde{v}_1,
\tilde{v}_2$ excluding $\tilde{y}'$, and both boundary and solid hulls hold. -/
theorem interiorApex_twoIntersections {Δ : ℝ} (hΔ : Δ < 0)
    {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) {φ₁ φ₂ : ℝ}
    (hy'_neg : bowlFn Δ (transformedConeApex d c φ₁ φ₂) < 0)
    (hnrec₁ : ¬ IsRecessionRay (transformedRay1 d))
    (hnrec₂ : ¬ IsRecessionRay (transformedRay2 d)) :
    ∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧
      let y' := transformedConeApex d c φ₁ φ₂
      let v₁ := y' + lam₁ • transformedRay1 d
      let v₂ := y' + lam₂ • transformedRay2 d
      let H₁₂ := secantHalfSpace d c φ₁ φ₂ lam₁ lam₂
      v₁ ∈ parabolicBoundary Δ ∩ transformedBoundaryRay y' (transformedRay1 d) ∧
      v₂ ∈ parabolicBoundary Δ ∩ transformedBoundaryRay y' (transformedRay2 d) ∧
      y' ∉ H₁₂ ∧
      closedConvexHull ℝ (parabolicBoundary Δ ∩ transformedCone d c φ₁ φ₂) =
        parabolicBowl Δ ∩ H₁₂ ∧
      closedConvexHull ℝ (parabolicExterior Δ ∩ transformedCone d c φ₁ φ₂) =
        transformedCone d c φ₁ φ₂ ∩ H₁₂ := by
  set y' := transformedConeApex d c φ₁ φ₂
  set K := transformedCone d c φ₁ φ₂
  set r₁ := transformedRay1 d
  set r₂ := transformedRay2 d
  rcases transformedRay_orthonormal hd with ⟨hr1_u, hr2_u, _⟩
  rcases ray_unique_exit_of_interior_apex hΔ hr1_u hy'_neg hnrec₁ with ⟨lam₁, hlam₁, hq₁, _, hpos₁⟩
  rcases ray_unique_exit_of_interior_apex hΔ hr2_u hy'_neg hnrec₂ with ⟨lam₂, hlam₂, hq₂, _, hpos₂⟩
  refine ⟨lam₁, lam₂, hlam₁, hlam₂, ?_⟩
  dsimp only
  set v₁ := y' + lam₁ • r₁
  set v₂ := y' + lam₂ • r₂
  set H₁₂ := secantHalfSpace d c φ₁ φ₂ lam₁ lam₂
  have hv₁_q : bowlFn Δ v₁ = 0 := by rw [bowlFn_add_smul_eq_rayQuadEval]; exact hq₁
  have hv₂_q : bowlFn Δ v₂ = 0 := by rw [bowlFn_add_smul_eq_rayQuadEval]; exact hq₂
  rcases secantHalfSpace_isClosed_convex (d := d) (c := c) (φ₁ := φ₁) (φ₂ := φ₂) hlam₁ hlam₂ with
    ⟨hH_closed, hH_conv⟩
  have hK_H_sub_bd : ∀ z ∈ K, z ∉ H₁₂ → bowlFn Δ z < 0 := fun z hzK hzH ↦
    interiorApex_outside_secant_bowl hΔ hd hlam₁ hlam₂ hy'_neg hv₁_q hv₂_q hzK hzH
  have hbd_hull : closedConvexHull ℝ (parabolicBoundary Δ ∩ K) = parabolicBowl Δ ∩ H₁₂ := by
    apply Set.Subset.antisymm
    · refine closedConvexHull_min ?_ ((convex_parabolicBowl hΔ).inter hH_conv)
        ((isClosed_parabolicBowl Δ).inter hH_closed)
      rintro z ⟨hzB, hzK⟩
      have hz0 := (mem_parabolicBoundary_iff).mp hzB
      refine ⟨(mem_parabolicBowl_iff).mpr (le_of_eq hz0), ?_⟩
      by_contra hzH
      linarith [hK_H_sub_bd z hzK hzH, hz0]
    · rintro z ⟨hzB, hzH⟩
      rw [mem_parabolicBowl_iff] at hzB
      set η₁ := r₁.1 * (z.1 - y'.1) + r₁.2 * (z.2 - y'.2)
      set η₂ := r₂.1 * (z.1 - y'.1) + r₂.2 * (z.2 - y'.2)
      have hz_eq : z = y' + η₁ • r₁ + η₂ • r₂ := cone_ray_decomp hd y' z
      have hη_sum : 1 ≤ η₁ / lam₁ + η₂ / lam₂ := hzH
      have hη₁_nonneg : 0 ≤ η₁ := nonneg_coord_of_secant_exit hΔ hlam₁ hlam₂ hz_eq hzB hη_sum
        hv₁_q hpos₂ (by simpa [v₁, r₁] using (cone_ray_coords_eval hd y' lam₁ 0).1) rfl
      have hz_eq2 : z = y' + η₂ • r₂ + η₁ • r₁ := by rw [hz_eq]; ext <;> simp <;> ring
      have hη₂_nonneg : 0 ≤ η₂ :=
        nonneg_coord_of_secant_exit hΔ hlam₂ hlam₁ hz_eq2 hzB (by linarith)
          hv₂_q hpos₁ (by simpa [v₂, r₂] using (cone_ray_coords_eval hd y' 0 lam₂).2) rfl
      let w := v₂ - v₁
      let g : ℝ → ℝ := fun t ↦ bowlFn Δ (z + t • w)
      have hg_cont : Continuous g := by
        change Continuous fun t : ℝ ↦ (z + t • w).1 - (z + t • w).2 ^ 2 / Δ
        fun_prop
      have hg0 : g 0 ≤ 0 := by simpa [g] using hzB
      have hg_min : 0 ≤ g (-(η₂ / lam₂)) := by
        have hray : z + (-(η₂ / lam₂)) • w = y' + (lam₁ * (η₁ / lam₁ + η₂ / lam₂)) • r₁ := by
          ext <;> [simp only [w, v₁, v₂, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul];
            simp only [w, v₁, v₂, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]] <;>
            rw [hz_eq] <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> field_simp [hlam₁.ne', hlam₂.ne'] <;> ring
        dsimp [g]; rw [hray, bowlFn_add_smul_eq_rayQuadEval]
        rcases eq_or_lt_of_le (show lam₁ ≤ lam₁ * (η₁ / lam₁ + η₂ / lam₂) by nlinarith) with
          heq | hlt
        · rw [← heq, hq₁]
        · exact le_of_lt (hpos₁ _ hlt)
      have hg_max : 0 ≤ g (η₁ / lam₁) := by
        have hray : z + (η₁ / lam₁) • w = y' + (lam₂ * (η₁ / lam₁ + η₂ / lam₂)) • r₂ := by
          ext <;> [simp only [w, v₁, v₂, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul];
            simp only [w, v₁, v₂, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]] <;>
            rw [hz_eq] <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> field_simp [hlam₁.ne', hlam₂.ne'] <;> ring
        dsimp [g]; rw [hray, bowlFn_add_smul_eq_rayQuadEval]
        rcases eq_or_lt_of_le (show lam₂ ≤ lam₂ * (η₁ / lam₁ + η₂ / lam₂) by nlinarith) with
          heq | hlt
        · rw [← heq, hq₂]
        · exact le_of_lt (hpos₂ _ hlt)
      rcases intermediate_value_Icc' (neg_nonpos.mpr (div_nonneg hη₂_nonneg hlam₂.le))
        hg_cont.continuousOn ⟨hg0, hg_min⟩ with ⟨t₁, ⟨ht1_ge, ht1_0⟩, ht1_eq⟩
      rcases intermediate_value_Icc (div_nonneg hη₁_nonneg hlam₁.le)
        hg_cont.continuousOn ⟨hg0, hg_max⟩ with ⟨t₂, ⟨ht2_0, ht2_le⟩, ht2_eq⟩
      have hz1_K : z + t₁ • w ∈ K := by
        rw [mem_transformedCone_iff_exists_nonneg hd]
        have hdiv : -(η₂ / lam₂) * lam₂ = -η₂ := by field_simp [hlam₂.ne']
        have hmul := mul_le_mul_of_nonneg_right ht1_ge hlam₂.le
        refine ⟨η₁ - t₁ * lam₁, η₂ + t₁ * lam₂, by nlinarith, by linarith, ?_⟩
        ext <;> simp only [w, v₁, v₂, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> rw [hz_eq] <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hz2_K : z + t₂ • w ∈ K := by
        rw [mem_transformedCone_iff_exists_nonneg hd]
        have hdiv : η₁ / lam₁ * lam₁ = η₁ := by field_simp [hlam₁.ne']
        have hmul := mul_le_mul_of_nonneg_right ht2_le hlam₁.le
        refine ⟨η₁ - t₂ * lam₁, η₂ + t₂ * lam₂, by linarith, by nlinarith, ?_⟩
        ext <;> simp only [w, v₁, v₂, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> rw [hz_eq] <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact segment_mem_of_endpoints convex_closedConvexHull ht1_0 ht2_0
        (subset_closedConvexHull ⟨(mem_parabolicBoundary_iff).mpr ht1_eq, hz1_K⟩)
        (subset_closedConvexHull ⟨(mem_parabolicBoundary_iff).mpr ht2_eq, hz2_K⟩)
  refine ⟨⟨(mem_parabolicBoundary_iff).mpr hv₁_q, ⟨lam₁, hlam₁.le, rfl⟩⟩,
    ⟨(mem_parabolicBoundary_iff).mpr hv₂_q, ⟨lam₂, hlam₂.le, rfl⟩⟩, ?_, hbd_hull,
    solidHull_of_boundaryHull (isClosed_transformedCone d c φ₁ φ₂)
      (convex_transformedCone d c φ₁ φ₂) hH_closed hH_conv hK_H_sub_bd hbd_hull⟩
  dsimp only [H₁₂, secantHalfSpace, y']
  simp [zero_lt_one]

private lemma recessionSecantHalfSpace_isClosed_convex (d c : ℝ × ℝ) (φ₁ φ₂ : ℝ)
    (r_nonrec : ℝ × ℝ) (lam_v : ℝ) :
    IsClosed (recessionSecantHalfSpace d c φ₁ φ₂ r_nonrec lam_v) ∧
      Convex ℝ (recessionSecantHalfSpace d c φ₁ φ₂ r_nonrec lam_v) := by
  set y' := transformedConeApex d c φ₁ φ₂
  refine ⟨?_, ?_⟩
  · unfold recessionSecantHalfSpace; refine isClosed_le continuous_const ?_; fun_prop
  · intro x hx y hy a b ha hb hab
    simp only [recessionSecantHalfSpace, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    have h1 : 0 ≤ a * (r_nonrec.1 * (x.1 - y'.1) + r_nonrec.2 * (x.2 - y'.2) - lam_v) +
        b * (r_nonrec.1 * (y.1 - y'.1) + r_nonrec.2 * (y.2 - y'.2) - lam_v) :=
      add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb (by linarith))
    have hy1 : y'.1 = (a + b) * y'.1 := by rw [hab, one_mul]
    have hy2 : y'.2 = (a + b) * y'.2 := by rw [hab, one_mul]
    have hlam : lam_v = (a + b) * lam_v := by rw [hab, one_mul]
    have hid : r_nonrec.1 * (a * x.1 + b * y.1 - y'.1) +
        r_nonrec.2 * (a * x.2 + b * y.2 - y'.2) - lam_v =
        a * (r_nonrec.1 * (x.1 - y'.1) + r_nonrec.2 * (x.2 - y'.2) - lam_v) +
        b * (r_nonrec.1 * (y.1 - y'.1) + r_nonrec.2 * (y.2 - y'.2) - lam_v) := by
      conv_lhs => rw [hy1, hy2, hlam]
      ring
    linarith

private lemma interiorApex_recession_cone_iff {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    {φ₁ φ₂ : ℝ} {r_rec r_nonrec : ℝ × ℝ}
    (hpair : (r_rec = transformedRay1 d ∧ r_nonrec = transformedRay2 d) ∨
             (r_rec = transformedRay2 d ∧ r_nonrec = transformedRay1 d))
    (hr_rec1 : r_rec.1 = -1) (hr_rec2 : r_rec.2 = 0)
    (hr_nonrec1 : r_nonrec.1 = 0) (hr_nonrec2_sq : r_nonrec.2 ^ 2 = 1) (p : ℝ × ℝ) :
    p ∈ transformedCone d c φ₁ φ₂ ↔
      p.1 ≤ (transformedConeApex d c φ₁ φ₂).1 ∧
      0 ≤ r_nonrec.2 * (p.2 - (transformedConeApex d c φ₁ φ₂).2) := by
  set y' := transformedConeApex d c φ₁ φ₂
  set σ := r_nonrec.2
  have hrec_eq : r_rec = (-1, 0) := Prod.ext hr_rec1 hr_rec2
  have hnonrec_eq : r_nonrec = (0, σ) := Prod.ext hr_nonrec1 rfl
  rw [mem_transformedCone_iff_exists_nonneg hd]
  constructor
  · rintro ⟨η₁, η₂, hη₁, hη₂, rfl⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hrec_eq, hnonrec_eq, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · refine ⟨by linarith, ?_⟩
      have : σ * (y'.2 + η₁ * 0 + η₂ * σ - y'.2) = σ ^ 2 * η₂ := by ring
      rw [this, hr_nonrec2_sq, one_mul]; exact hη₂
    · refine ⟨by linarith, ?_⟩
      have : σ * (y'.2 + η₁ * σ + η₂ * 0 - y'.2) = σ ^ 2 * η₁ := by ring
      rw [this, hr_nonrec2_sq, one_mul]; exact hη₁
  · rintro ⟨hp1, hp2⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨y'.1 - p.1, σ * (p.2 - y'.2), by linarith, hp2, ?_⟩
      ext <;> simp only [hrec_eq, hnonrec_eq, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · ring
      · calc p.2 = y'.2 + σ ^ 2 * (p.2 - y'.2) := by rw [hr_nonrec2_sq]; ring
          _ = y'.2 + (y'.1 - p.1) * 0 + σ * (p.2 - y'.2) * σ := by ring
    · refine ⟨σ * (p.2 - y'.2), y'.1 - p.1, hp2, by linarith, ?_⟩
      ext <;> simp only [hrec_eq, hnonrec_eq, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · ring
      · calc p.2 = y'.2 + σ ^ 2 * (p.2 - y'.2) := by rw [hr_nonrec2_sq]; ring
          _ = y'.2 + σ * (p.2 - y'.2) * σ + (y'.1 - p.1) * 0 := by ring

private lemma recession_parabola_branch_hull {Δ : ℝ} (hΔ : Δ < 0)
    {K : Set (ℝ × ℝ)} {y' v : ℝ × ℝ} {σ lam_v : ℝ}
    (hσ_sq : σ ^ 2 = 1) (hlam_v : 0 < lam_v) (hσv2 : 0 ≤ σ * v.2)
    (hv1 : v.1 = y'.1) (hv2 : v.2 = y'.2 + σ * lam_v) (hv1_eq : v.1 = v.2 ^ 2 / Δ)
    (hcone_iff : ∀ p : ℝ × ℝ, p ∈ K ↔ p.1 ≤ y'.1 ∧ 0 ≤ σ * (p.2 - y'.2)) :
    parabolicBowl Δ ∩ {p | 0 ≤ σ * (p.2 - v.2)} ⊆
      closedConvexHull ℝ (parabolicBoundary Δ ∩ K) := by
  rintro z ⟨hzB, hzH⟩
  change 0 ≤ σ * (z.2 - v.2) at hzH
  have hbranch : ∀ u : ℝ, 0 ≤ u → ((v.2 + σ * u) ^ 2 / Δ, v.2 + σ * u) ∈
      parabolicBoundary Δ ∩ K := by
    intro u hu
    refine ⟨?_, (hcone_iff _).mpr ⟨?_, ?_⟩⟩
    · rw [mem_parabolicBoundary_iff, bowlFn_def]; simp
    · rw [← hv1, hv1_eq]
      apply div_le_div_of_nonpos_of_le hΔ.le
      have hsq : (v.2 + σ * u) ^ 2 - v.2 ^ 2 = (2 * (σ * v.2) + σ ^ 2 * u) * u := by ring
      rw [hσ_sq, one_mul] at hsq; nlinarith
    · rw [hv2]
      have hlin : σ * (y'.2 + σ * lam_v + σ * u - y'.2) = σ ^ 2 * (lam_v + u) := by ring
      rw [hlin, hσ_sq, one_mul]; linarith
  let t : ℕ → ℝ := fun k ↦ 2 * |v.2| + (k : ℝ) + 1
  have hp_mem : ∀ k, ((v.2 + σ * t k) ^ 2 / Δ, v.2 + σ * t k) ∈ parabolicBoundary Δ ∩ K :=
    fun k ↦ hbranch (t k) (by dsimp [t]; positivity)
  rcases tendsto_parabola_branch_dir (v₂ := v.2) hΔ hσ_sq with ⟨hp_norm, hp_dir⟩
  let β := σ * (z.2 - v.2)
  let pβ : ℝ × ℝ := ((v.2 + σ * β) ^ 2 / Δ, v.2 + σ * β)
  have hpβ_mem : pβ ∈ closedConvexHull ℝ (parabolicBoundary Δ ∩ K) :=
    subset_closedConvexHull (hbranch β hzH)
  have hz2_eq : v.2 + σ * β = z.2 := by
    dsimp [β]; calc v.2 + σ * (σ * (z.2 - v.2)) = v.2 + σ ^ 2 * (z.2 - v.2) := by ring
      _ = z.2 := by rw [hσ_sq]; ring
  let s := (v.2 + σ * β) ^ 2 / Δ - z.1
  have hs : 0 ≤ s := by
    dsimp [s]; rw [hz2_eq]; rw [mem_parabolicBowl_iff, bowlFn_def] at hzB; linarith
  have hz_eq : pβ + s • (-1, 0) = z := by
    ext
    · dsimp [pβ, s]; ring
    · dsimp [pβ]; simpa using hz2_eq
  rw [← hz_eq]
  exact recession_ray_mem_closedConvexHull hp_mem hp_norm hp_dir hpβ_mem hs

/-- Theorem 6 (`thm:conv-hull-interior-apex`, Case (ii)): when $q(\tilde{y}') < 0$ and one
boundary ray $\tilde{R}_{i'}$ is a recession ray contained in $C_{\mathrm{P}}$, the other
boundary ray $\tilde{R}_i$ meets $\mathrm{bd}(C_{\mathrm{P}})$ at a unique $\tilde{v} =
\tilde{y}' + \lambda_v \tilde{r}_i$ ($\lambda_v > 0$), $H_{\tilde{v}}$ is the closed half-space
bounded by the line through $\tilde{v}$ parallel to $\tilde{R}_{i'}$ excluding $\tilde{y}'$, and
both boundary and solid hulls hold. -/
theorem interiorApex_recessionRay {Δ : ℝ} (hΔ : Δ < 0)
    {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) {φ₁ φ₂ : ℝ}
    (hy'_neg : bowlFn Δ (transformedConeApex d c φ₁ φ₂) < 0)
    {r_rec r_nonrec : ℝ × ℝ}
    (hpair : (r_rec = transformedRay1 d ∧ r_nonrec = transformedRay2 d) ∨
             (r_rec = transformedRay2 d ∧ r_nonrec = transformedRay1 d))
    (hrec : IsRecessionRay r_rec) :
    ∃ lam_v : ℝ, 0 < lam_v ∧
      let y' := transformedConeApex d c φ₁ φ₂
      let v := y' + lam_v • r_nonrec
      let H_v := recessionSecantHalfSpace d c φ₁ φ₂ r_nonrec lam_v
      transformedBoundaryRay y' r_rec ⊆ parabolicBowl Δ ∧
      v ∈ parabolicBoundary Δ ∩ transformedBoundaryRay y' r_nonrec ∧
      y' ∉ H_v ∧
      closedConvexHull ℝ (parabolicBoundary Δ ∩ transformedCone d c φ₁ φ₂) =
        parabolicBowl Δ ∩ H_v ∧
      closedConvexHull ℝ (parabolicExterior Δ ∩ transformedCone d c φ₁ φ₂) =
        transformedCone d c φ₁ φ₂ ∩ H_v := by
  set y' := transformedConeApex d c φ₁ φ₂
  set K := transformedCone d c φ₁ φ₂
  rcases transformedRay_orthonormal hd with ⟨hr1_u, hr2_u, hr12_ortho⟩
  have hr_props : r_rec.1 ^ 2 + r_rec.2 ^ 2 = 1 ∧ r_nonrec.1 ^ 2 + r_nonrec.2 ^ 2 = 1 ∧
      r_rec.1 * r_nonrec.1 + r_rec.2 * r_nonrec.2 = 0 := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hr1_u, hr2_u, hr12_ortho⟩
    · exact ⟨hr2_u, hr1_u, by linarith⟩
  rcases hr_props with ⟨hrec_u, hnonrec_u, hortho⟩
  have hnrec : ¬ IsRecessionRay r_nonrec := by
    intro h
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_both_isRecessionRay hd ⟨hrec, h⟩
    · exact not_both_isRecessionRay hd ⟨h, hrec⟩
  rcases ray_unique_exit_of_interior_apex hΔ hnonrec_u hy'_neg hnrec with
    ⟨lam_v, hlam_v, hqv, _, _⟩
  refine ⟨lam_v, hlam_v, ?_⟩
  dsimp only
  set v := y' + lam_v • r_nonrec
  set H_v := recessionSecantHalfSpace d c φ₁ φ₂ r_nonrec lam_v
  rw [isRecessionRay_def] at hrec; rcases hrec with ⟨hr_rec2, hr_rec1⟩
  have hr_rec1_eq : r_rec.1 = -1 := by nlinarith
  have hr_nonrec1 : r_nonrec.1 = 0 := by rw [hr_rec2, hr_rec1_eq] at hortho; linarith
  have hr_nonrec2_sq : r_nonrec.2 ^ 2 = 1 := by rw [hr_nonrec1] at hnonrec_u; linarith
  let σ := r_nonrec.2
  have hrec_in_bowl : transformedBoundaryRay y' r_rec ⊆ parabolicBowl Δ := by
    rintro _ ⟨lam, hlam, rfl⟩
    rw [mem_parabolicBowl_iff, bowlFn_add_smul_eq_rayQuadEval]
    simp only [rayQuadEval_def, rayQuadNu_def, rayQuadChi_def, hr_rec2, hr_rec1_eq]
    ring_nf; linarith
  have hv_q : bowlFn Δ v = 0 := by rw [bowlFn_add_smul_eq_rayQuadEval]; exact hqv
  have hcone_iff := interiorApex_recession_cone_iff (c := c) (φ₁ := φ₁) (φ₂ := φ₂) hd hpair
    hr_rec1_eq hr_rec2 hr_nonrec1 hr_nonrec2_sq
  rcases recessionSecantHalfSpace_isClosed_convex d c φ₁ φ₂ r_nonrec lam_v with ⟨hH_closed, hH_conv⟩
  have hv1 : v.1 = y'.1 := by simp [v, hr_nonrec1]
  have hv2 : v.2 = y'.2 + σ * lam_v := by simp [v, σ, mul_comm]
  have hv1_eq : v.1 = v.2 ^ 2 / Δ := by
    have := hv_q; rw [bowlFn_def, sub_eq_zero] at this; exact this
  have hH_iff : ∀ p : ℝ × ℝ, p ∈ H_v ↔ 0 ≤ σ * (p.2 - v.2) := by
    intro p
    simp only [H_v, recessionSecantHalfSpace, Set.mem_ofPred_eq, hr_nonrec1, zero_mul, zero_add]
    change lam_v ≤ σ * (p.2 - y'.2) ↔ 0 ≤ σ * (p.2 - v.2)
    rw [hv2]
    have hdiff : σ * (p.2 - (y'.2 + σ * lam_v)) = σ * (p.2 - y'.2) - σ ^ 2 * lam_v := by ring
    rw [hdiff, hr_nonrec2_sq, one_mul]; constructor <;> intro h <;> linarith
  have hy'_lt : y'.2 ^ 2 < Δ * y'.1 := by
    rw [bowlFn_def] at hy'_neg
    have h1 := mul_lt_mul_of_neg_left hy'_neg hΔ
    have h2 : Δ * (y'.2 ^ 2 / Δ) = y'.2 ^ 2 := mul_div_cancel₀ _ hΔ.ne; linarith
  have hv2_sq : v.2 ^ 2 = Δ * y'.1 := by
    rw [← hv1]
    have h1 := congrArg (fun x ↦ Δ * x) hv1_eq
    have h2 : Δ * (v.2 ^ 2 / Δ) = v.2 ^ 2 := mul_div_cancel₀ _ hΔ.ne; linarith
  have hσv2 : 0 ≤ σ * v.2 := by
    have hprod : 0 < (v.2 - y'.2) * (v.2 + y'.2) := by nlinarith
    have hdiff : v.2 - y'.2 = σ * lam_v := by rw [hv2]; ring
    have hsum : v.2 + y'.2 = 2 * v.2 - σ * lam_v := by rw [hv2]; ring
    rw [hdiff, hsum] at hprod
    have : 0 < lam_v * (2 * (σ * v.2) - σ ^ 2 * lam_v) := by
      calc lam_v * (2 * (σ * v.2) - σ ^ 2 * lam_v) = (σ * lam_v) * (2 * v.2 - σ * lam_v) := by ring
        _ > 0 := hprod
    rw [hr_nonrec2_sq, one_mul] at this; nlinarith
  have hK_H_sub_bd : ∀ z ∈ K, z ∉ H_v → bowlFn Δ z < 0 := by
    intro z hzK hzH
    rw [hcone_iff] at hzK; rw [hH_iff, not_le] at hzH
    have hy'v_sq : (σ * y'.2) ^ 2 < (σ * v.2) ^ 2 := by
      rw [mul_pow, mul_pow, hr_nonrec2_sq, one_mul, one_mul]; linarith
    have hy'v_low : -(σ * v.2) < σ * y'.2 := by
      have hlt : |σ * y'.2| < σ * v.2 := by rw [← abs_of_nonneg hσv2]; exact sq_lt_sq.mp hy'v_sq
      exact (abs_lt.mp hlt).1
    have hkz : 0 ≤ σ * z.2 - σ * y'.2 := by
      linarith [hzK.2, show σ * (z.2 - y'.2) = σ * z.2 - σ * y'.2 by ring]
    have hhz : σ * z.2 - σ * v.2 < 0 := by
      linarith [hzH, show σ * (z.2 - v.2) = σ * z.2 - σ * v.2 by ring]
    have hσz_lt : |σ * z.2| < σ * v.2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq_lt : z.2 ^ 2 < v.2 ^ 2 := by
      have habs_sq : |σ * z.2| ^ 2 < (σ * v.2) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_abs, abs_of_nonneg hσv2])
      rwa [sq_abs, mul_pow, mul_pow, hr_nonrec2_sq, one_mul, one_mul] at habs_sq
    have hdiv_lt : v.2 ^ 2 / Δ < z.2 ^ 2 / Δ := by
      have hmul : Δ * v.2 ^ 2 < Δ * z.2 ^ 2 := mul_lt_mul_of_neg_left hsq_lt hΔ
      have h1 : v.2 ^ 2 / Δ = (Δ * v.2 ^ 2) * (Δ⁻¹ ^ 2) := by field_simp [hΔ.ne]
      have h2 : z.2 ^ 2 / Δ = (Δ * z.2 ^ 2) * (Δ⁻¹ ^ 2) := by field_simp [hΔ.ne]
      rw [h1, h2]; exact mul_lt_mul_of_pos_right hmul (sq_pos_of_ne_zero (inv_ne_zero hΔ.ne))
    have hz1_le : z.1 ≤ v.2 ^ 2 / Δ := by linarith [hzK.1, hv1_eq]
    rw [bowlFn_def]; linarith
  have hbd_hull : closedConvexHull ℝ (parabolicBoundary Δ ∩ K) = parabolicBowl Δ ∩ H_v := by
    apply Set.Subset.antisymm
    · refine closedConvexHull_min ?_ ((convex_parabolicBowl hΔ).inter hH_conv)
        ((isClosed_parabolicBowl Δ).inter hH_closed)
      rintro z ⟨hzB, hzK⟩
      have hz0 := (mem_parabolicBoundary_iff).mp hzB
      refine ⟨(mem_parabolicBowl_iff).mpr (le_of_eq hz0), ?_⟩
      by_contra hzH; linarith [hK_H_sub_bd z hzK hzH, hz0]
    · intro z hz
      exact recession_parabola_branch_hull hΔ hr_nonrec2_sq hlam_v hσv2 hv1 hv2 hv1_eq
        hcone_iff ⟨hz.1, (hH_iff z).mp hz.2⟩
  refine ⟨hrec_in_bowl, ⟨(mem_parabolicBoundary_iff).mpr hv_q, ⟨lam_v, hlam_v.le, rfl⟩⟩,
    ?_, hbd_hull, solidHull_of_boundaryHull (isClosed_transformedCone d c φ₁ φ₂)
      (convex_transformedCone d c φ₁ φ₂) hH_closed hH_conv hK_H_sub_bd hbd_hull⟩
  dsimp only [H_v, recessionSecantHalfSpace, y']; simp [hlam_v]

end

end

end Papers.arxiv_2608_03318
