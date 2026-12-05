module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Convex `C^2` Curves, Measures, and Geometry

This module defines the planar vector helpers, the `ConvexPlanarCurve` structure representing
compact regular convex $C^2$ planar curves with no affine subarcs (covering both compact arcs
and closed simple convex curves), the intrinsic arc-length metric and balls, arc-length measure
$\mathrm{d}\sigma$, turning measure $\mu_\kappa$, Gauss map $\mathcal{N}$, extension operator
$E_\Gamma$, pushforward measure $\nu_f$, tangent-line distance, tangential rectangles
$\Pi(I, \delta)$, the graph sum-map transverse defect $q_\phi$, and the canonical unit circle
instance `unitCircleCurve`.

## Main declarations

- `planeVec`, `unitVec`, `normalVec`, `det2`, `abs_det2_normalVec_bounds`,
  `norm_normalVec_sub_bounds`: planar Euclidean frame and Remark `rem:det-normal-distance`.
- `ConvexPlanarCurve`: compact convex $C^2$ planar curve with no affine subarcs.
- `ConvexPlanarCurve.surfaceMeasure`, `ConvexPlanarCurve.turningMeasure`,
  `ConvexPlanarCurve.gaussMap`, `ConvexPlanarCurve.extensionOp`,
  `ConvexPlanarCurve.pushforwardMeasure`, `ConvexPlanarCurve.tangentLineDist`,
  `ConvexPlanarCurve.tangentialRect`.
- `qPhi`, `qPhiDeriv`, `qPhiDerivWithin`: graph sum-map transverse defect and derivative.
- `unitCircleCurve`: closed nondegenerate $C^\infty$ unit circle instance.

## Source correspondence

- `10_intro_RGM-EN.tex`, `20_terminal_geometry_RGM-EN.tex`.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Planar Vector Helpers -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two Cartesian coordinates. -/
noncomputable def planeVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `planeVec`. -/
lemma planeVec_def (x y : ℝ) : planeVec x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp]
lemma planeVec_zero (x y : ℝ) : planeVec x y 0 = x := by rfl

@[simp]
lemma planeVec_one (x y : ℝ) : planeVec x y 1 = y := by rfl

/-- Unit vector at angle `θ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (Real.cos θ) (Real.sin θ)

/-- Definitional unfolding of `unitVec`. -/
lemma unitVec_def (θ : ℝ) : unitVec θ = planeVec (Real.cos θ) (Real.sin θ) := by rfl

/-- Leftward unit normal vector at tangent angle `θ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def normalVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (-Real.sin θ) (Real.cos θ)

/-- Definitional unfolding of `normalVec`. -/
lemma normalVec_def (θ : ℝ) : normalVec θ = planeVec (-Real.sin θ) (Real.cos θ) := by rfl

/-- Squared Euclidean norm of `planeVec x y`. -/
lemma norm_sq_planeVec (x y : ℝ) : ‖planeVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [planeVec_def, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Euclidean norm of `planeVec x y`. -/
lemma norm_planeVec (x y : ℝ) : ‖planeVec x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planeVec]

/-- Inner product of two vectors in `EuclideanSpace ℝ (Fin 2)`. -/
lemma inner_planeVec (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planeVec x₁ y₁, planeVec x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [planeVec_def, planeVec_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Inner product of any two vectors in `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Squared Euclidean norm of any vector in `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

@[simp]
lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [unitVec_def, norm_planeVec, Real.cos_sq_add_sin_sq, Real.sqrt_one]

@[simp]
lemma norm_normalVec (θ : ℝ) : ‖normalVec θ‖ = 1 := by
  rw [normalVec_def, norm_planeVec, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]

@[simp]
lemma inner_unitVec_normalVec (θ : ℝ) : ⟪unitVec θ, normalVec θ⟫_ℝ = 0 := by
  rw [unitVec_def, normalVec_def, inner_planeVec]
  ring

@[simp]
lemma inner_normalVec_unitVec (θ : ℝ) : ⟪normalVec θ, unitVec θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_unitVec_normalVec]

/-- Inner product of `unitVec θ₁` and `normalVec θ₂` equals `sin (θ₁ - θ₂)`. -/
lemma inner_unitVec_normalVec_eq_sin (θ₁ θ₂ : ℝ) :
    ⟪unitVec θ₁, normalVec θ₂⟫_ℝ = Real.sin (θ₁ - θ₂) := by
  rw [unitVec_def, normalVec_def, inner_planeVec, Real.sin_sub]
  ring

/-- Inner product of `unitVec θ₁` and `unitVec θ₂` equals `cos (θ₁ - θ₂)`. -/
lemma inner_unitVec_unitVec_eq_cos (θ₁ θ₂ : ℝ) :
    ⟪unitVec θ₁, unitVec θ₂⟫_ℝ = Real.cos (θ₁ - θ₂) := by
  rw [unitVec_def, unitVec_def, inner_planeVec, Real.cos_sub]

/-- Planar $2 \times 2$ determinant $\det(u, v) = u_0 v_1 - u_1 v_0$. -/
noncomputable def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `det2`. -/
lemma det2_def (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Determinant of two unit tangents equals `sin (θ₂ - θ₁)`. -/
lemma det2_unitVec (θ₁ θ₂ : ℝ) :
    det2 (unitVec θ₁) (unitVec θ₂) = Real.sin (θ₂ - θ₁) := by
  simp only [det2_def, unitVec_def, planeVec_zero, planeVec_one, Real.sin_sub]
  ring

/-- Determinant of two unit normals equals `sin (θ₂ - θ₁)`. -/
lemma det2_normalVec (θ₁ θ₂ : ℝ) :
    det2 (normalVec θ₁) (normalVec θ₂) = Real.sin (θ₂ - θ₁) := by
  simp only [det2_def, normalVec_def, planeVec_zero, planeVec_one, Real.sin_sub]
  ring

/-- Chordal distance between two unit normals equals `2 * |sin ((θ₁ - θ₂) / 2)|`. -/
lemma norm_normalVec_sub (θ₁ θ₂ : ℝ) :
    ‖normalVec θ₁ - normalVec θ₂‖ = 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  have hsq : ‖normalVec θ₁ - normalVec θ₂‖ ^ 2 = (2 * |Real.sin ((θ₁ - θ₂) / 2)|) ^ 2 := by
    rw [norm_sq_fin2, mul_pow, sq_abs]
    simp only [PiLp.sub_apply, normalVec_def, planeVec_zero, planeVec_one]
    have h1 : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have h2m : Real.cos (θ₁ - θ₂) = Real.cos (2 * ((θ₁ - θ₂) / 2)) := by
        congr 1; ring
      rw [h2m, Real.cos_two_mul]
      have hsc := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
      linarith
    have h2 := Real.cos_sub θ₁ θ₂
    have hsc1 := Real.sin_sq_add_cos_sq θ₁
    have hsc2 := Real.sin_sq_add_cos_sq θ₂
    nlinarith
  nlinarith [norm_nonneg (normalVec θ₁ - normalVec θ₂), abs_nonneg (Real.sin ((θ₁ - θ₂) / 2))]

/-- Comparability of `|det2 (normalVec θ₁) (normalVec θ₂)|` and `‖normalVec θ₁ - normalVec θ₂‖`
when `|θ₁ - θ₂| ≤ θ₀ < π` (Remark `rem:det-normal-distance`). -/
lemma abs_det2_normalVec_bounds {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : θ₀ < Real.pi)
    (hdiff : |θ₁ - θ₂| ≤ θ₀) :
    Real.cos (θ₀ / 2) * ‖normalVec θ₁ - normalVec θ₂‖ ≤
        |det2 (normalVec θ₁) (normalVec θ₂)| ∧
      |det2 (normalVec θ₁) (normalVec θ₂)| ≤ ‖normalVec θ₁ - normalVec θ₂‖ := by
  rw [det2_normalVec, norm_normalVec_sub]
  have hsin : |Real.sin (θ₂ - θ₁)| =
      2 * |Real.sin ((θ₁ - θ₂) / 2)| * |Real.cos ((θ₁ - θ₂) / 2)| := by
    have hneg : Real.sin (θ₂ - θ₁) = -Real.sin (θ₁ - θ₂) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [hneg, abs_neg]
    have hdouble : Real.sin (θ₁ - θ₂) =
        2 * Real.sin ((θ₁ - θ₂) / 2) * Real.cos ((θ₁ - θ₂) / 2) := by
      have h2m : Real.sin (θ₁ - θ₂) = Real.sin (2 * ((θ₁ - θ₂) / 2)) := by congr 1; ring
      rw [h2m, Real.sin_two_mul]
    rw [hdouble, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hsin]
  have hhalf_le : |(θ₁ - θ₂) / 2| ≤ θ₀ / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hθ₀_nonneg : 0 ≤ θ₀ := (abs_nonneg _).trans hdiff
  have hcos_le : Real.cos (θ₀ / 2) ≤ |Real.cos ((θ₁ - θ₂) / 2)| := by
    have hcos_eq : Real.cos ((θ₁ - θ₂) / 2) = Real.cos (|(θ₁ - θ₂) / 2|) := by
      rcases le_or_gt 0 ((θ₁ - θ₂) / 2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    have hcos_nonneg : 0 ≤ Real.cos (|(θ₁ - θ₂) / 2|) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg ((θ₁ - θ₂) / 2), Real.pi_pos],
        by linarith⟩
    rw [hcos_eq, abs_of_nonneg hcos_nonneg]
    exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ hhalf_le
  constructor
  · have hnonneg : 0 ≤ 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by positivity
    nlinarith
  · have h1 : |Real.cos ((θ₁ - θ₂) / 2)| ≤ 1 := Real.abs_cos_le_one _
    have hnonneg : 0 ≤ 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by positivity
    nlinarith

/-- Comparability of chordal distance `‖normalVec θ₁ - normalVec θ₂‖` and angular difference
`|θ₁ - θ₂|` when `|θ₁ - θ₂| ≤ π`. -/
lemma norm_normalVec_sub_bounds {θ₁ θ₂ : ℝ} (hdiff : |θ₁ - θ₂| ≤ Real.pi) :
    (2 / Real.pi) * |θ₁ - θ₂| ≤ ‖normalVec θ₁ - normalVec θ₂‖ ∧
      ‖normalVec θ₁ - normalVec θ₂‖ ≤ |θ₁ - θ₂| := by
  rw [norm_normalVec_sub]
  have habs : |(θ₁ - θ₂) / 2| = |θ₁ - θ₂| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : (2 / Real.pi) * |(θ₁ - θ₂) / 2| ≤ |Real.sin ((θ₁ - θ₂) / 2)| := by
    have hsin_abs : |Real.sin ((θ₁ - θ₂) / 2)| = Real.sin (|(θ₁ - θ₂) / 2|) := by
      rcases le_or_gt 0 ((θ₁ - θ₂) / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [abs_of_nonneg h]))]
      · have hle : -((θ₁ - θ₂) / 2) ≤ Real.pi := by linarith [abs_of_neg h]
        have hsin_nn : 0 ≤ Real.sin (-((θ₁ - θ₂) / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
        rw [abs_of_neg h]
        rw [← abs_neg (Real.sin ((θ₁ - θ₂) / 2)), ← Real.sin_neg, abs_of_nonneg hsin_nn]
    rw [hsin_abs]
    exact Real.mul_le_sin (abs_nonneg _) (by rw [habs]; linarith)
  have h2 : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| := Real.abs_sin_le_abs
  rw [habs] at h1 h2
  constructor <;> linarith

/-! ### 2. Compact Convex `C^2` Planar Curves -/

/-- A compact regular convex $C^2$ planar curve $\Gamma \subset \mathbb{R}^2$ with no affine
subarcs, parametrized by arc length. Both compact arcs (`isClosed = false`) and closed simple
convex curves (`isClosed = true`) are represented uniformly. -/
structure ConvexPlanarCurve where
  /-- Total arc length $|\Gamma| > 0$. -/
  length : ℝ
  /-- Strict positivity of the total arc length. -/
  length_pos : 0 < length
  /-- `true` for a closed simple convex curve, `false` for a compact convex arc. -/
  isClosed : Bool
  /-- Unit-speed arc-length parametrization $\gamma : \mathbb{R} \to \mathbb{R}^2$. -/
  pos : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- $C^1$ tangent angle $\theta : \mathbb{R} \to \mathbb{R}$ with
  $\gamma'(t) = (\cos \theta(t), \sin \theta(t))$. -/
  angle : ℝ → ℝ
  /-- $C^1$ regularity of the tangent angle on the parameter domain. -/
  contDiff_angle : ContDiffOn ℝ 1 angle (if isClosed then Set.univ else Set.Icc 0 length)
  /-- Unit-speed tangent identity $\gamma'(t) = (\cos \theta(t), \sin \theta(t))$. -/
  hasDeriv_pos : ∀ t ∈ (if isClosed then Set.univ else Set.Icc 0 length),
    HasDerivWithinAt pos (unitVec (angle t))
      (if isClosed then Set.univ else Set.Icc 0 length) t
  /-- Convexity with no affine subarcs: the tangent angle is strictly increasing. -/
  strictMono_angle : StrictMonoOn angle (if isClosed then Set.univ else Set.Icc 0 length)
  /-- Total turning is at most $2\pi$. -/
  total_turning_le : angle length - angle 0 ≤ 2 * Real.pi
  /-- Periodicity of $\gamma$ for closed curves. -/
  periodic_pos : isClosed = true → ∀ t, pos (t + length) = pos t
  /-- Winding number $1$ for closed convex curves. -/
  periodic_angle : isClosed = true → ∀ t, angle (t + length) = angle t + 2 * Real.pi
  /-- Simple curve: $\gamma$ is injective on $[0, L)$ (closed) or $[0, L]$ (arc). -/
  injOn_pos : Set.InjOn pos (if isClosed then Set.Ico 0 length else Set.Icc 0 length)

namespace ConvexPlanarCurve

variable (Γ : ConvexPlanarCurve)

/-- Parameter domain on which $\gamma$ and $\theta$ are regular (`Set.univ` for closed curves,
`Set.Icc 0 Γ.length` for compact arcs). -/
def paramDomain : Set ℝ :=
  if Γ.isClosed then Set.univ else Set.Icc 0 Γ.length

/-- Definitional unfolding of `paramDomain`. -/
lemma paramDomain_def :
    Γ.paramDomain = if Γ.isClosed then Set.univ else Set.Icc 0 Γ.length := by rfl

/-- Fundamental parameter domain (`Set.Ico 0 Γ.length` for closed curves, `Set.Icc 0 Γ.length` for
compact arcs) in bijection with `Γ.carrier`. -/
def fundDomain : Set ℝ :=
  if Γ.isClosed then Set.Ico 0 Γ.length else Set.Icc 0 Γ.length

/-- Definitional unfolding of `fundDomain`. -/
lemma fundDomain_def :
    Γ.fundDomain = if Γ.isClosed then Set.Ico 0 Γ.length else Set.Icc 0 Γ.length := by rfl

/-- The subset `Set.Icc 0 Γ.length` is contained in `Γ.paramDomain`. -/
lemma Icc_subset_paramDomain : Set.Icc 0 Γ.length ⊆ Γ.paramDomain := by
  rw [paramDomain_def]
  split_ifs
  · exact subset_univ _
  · exact Subset.rfl

/-- `Γ.fundDomain` is contained in `Set.Icc 0 Γ.length`. -/
lemma fundDomain_subset_Icc : Γ.fundDomain ⊆ Set.Icc 0 Γ.length := by
  rw [fundDomain_def]
  split_ifs
  · exact Ico_subset_Icc_self
  · exact Subset.rfl

/-- `Γ.fundDomain` is contained in `Γ.paramDomain`. -/
lemma fundDomain_subset_paramDomain : Γ.fundDomain ⊆ Γ.paramDomain :=
  Γ.fundDomain_subset_Icc.trans Γ.Icc_subset_paramDomain

/-- `Γ.paramDomain` has unique derivatives everywhere. -/
lemma uniqueDiffOn_paramDomain : UniqueDiffOn ℝ Γ.paramDomain := by
  rw [paramDomain_def]
  split_ifs
  · exact uniqueDiffOn_univ
  · exact uniqueDiffOn_Icc Γ.length_pos

/-- Image $\Gamma = \gamma([0, L]) \subset \mathbb{R}^2$. -/
def carrier : Set (EuclideanSpace ℝ (Fin 2)) :=
  Γ.pos '' Set.Icc 0 Γ.length

/-- Definitional unfolding of `carrier`. -/
lemma carrier_def : Γ.carrier = Γ.pos '' Set.Icc 0 Γ.length := by rfl

/-- The image of `Γ.fundDomain` equals `Γ.carrier`. -/
lemma image_fundDomain_eq_carrier : Γ.pos '' Γ.fundDomain = Γ.carrier := by
  rw [fundDomain_def, carrier_def]
  split_ifs with hc
  · apply Subset.antisymm
    · exact image_mono Ico_subset_Icc_self
    · rintro _ ⟨t, ⟨ht0, htL⟩, rfl⟩
      rcases lt_or_eq_of_le htL with hlt | rfl
      · exact ⟨t, ⟨ht0, hlt⟩, rfl⟩
      · refine ⟨0, ⟨le_rfl, Γ.length_pos⟩, ?_⟩
        simpa [zero_add] using (Γ.periodic_pos hc 0).symm
  · rfl

/-- Inverse parameter map $\Gamma \to [0, L]$ taking each point $\xi \in \Gamma$ to its unique
arc-length parameter in `Γ.fundDomain`. -/
noncomputable def paramOf (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Function.invFunOn Γ.pos Γ.fundDomain ξ

/-- Definitional unfolding of `paramOf`. -/
lemma paramOf_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.paramOf ξ = Function.invFunOn Γ.pos Γ.fundDomain ξ := by rfl

/-- Left inverse property of `paramOf` on `Γ.fundDomain`. -/
@[simp]
lemma paramOf_pos {t : ℝ} (ht : t ∈ Γ.fundDomain) : Γ.paramOf (Γ.pos t) = t := by
  rw [paramOf_def]
  exact Γ.injOn_pos.leftInvOn_invFunOn ht

/-- Right inverse property of `paramOf` on `Γ.carrier`. -/
@[simp]
lemma pos_paramOf {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    Γ.pos (Γ.paramOf ξ) = ξ := by
  rw [← Γ.image_fundDomain_eq_carrier] at hξ
  rw [paramOf_def]
  exact Function.invFunOn_eq hξ

/-- `Γ.paramOf ξ` lies in `Γ.fundDomain` whenever `ξ ∈ Γ.carrier`. -/
lemma paramOf_mem_fundDomain {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    Γ.paramOf ξ ∈ Γ.fundDomain := by
  rw [← Γ.image_fundDomain_eq_carrier] at hξ
  rw [paramOf_def]
  exact Function.invFunOn_mem hξ

/-- `Γ.paramOf ξ` lies in `Set.Icc 0 Γ.length` whenever `ξ ∈ Γ.carrier`. -/
lemma paramOf_mem_Icc {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) :
    Γ.paramOf ξ ∈ Set.Icc 0 Γ.length :=
  Γ.fundDomain_subset_Icc (Γ.paramOf_mem_fundDomain hξ)

/-- Unit tangent $T(t) = (\cos \theta(t), \sin \theta(t))$ at arc-length parameter $t$. -/
noncomputable def tangent (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  unitVec (Γ.angle t)

/-- Definitional unfolding of `tangent`. -/
lemma tangent_def (t : ℝ) : Γ.tangent t = unitVec (Γ.angle t) := by rfl

/-- Unit normal $\mathcal{N}(t) = (-\sin \theta(t), \cos \theta(t))$ at arc-length parameter $t$. -/
noncomputable def normal (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  normalVec (Γ.angle t)

/-- Definitional unfolding of `normal`. -/
lemma normal_def (t : ℝ) : Γ.normal t = normalVec (Γ.angle t) := by rfl

/-- Nonnegative scalar curvature $\kappa(t) = \theta'(t)$ at arc-length parameter $t$. -/
noncomputable def curvature (t : ℝ) : ℝ :=
  derivWithin Γ.angle Γ.paramDomain t

/-- Definitional unfolding of `curvature`. -/
lemma curvature_def (t : ℝ) : Γ.curvature t = derivWithin Γ.angle Γ.paramDomain t := by rfl

/-- Unit tangent $T(\xi)$ at a point $\xi \in \Gamma$. -/
noncomputable def tangentAt (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Γ.tangent (Γ.paramOf ξ)

/-- Definitional unfolding of `tangentAt`. -/
lemma tangentAt_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.tangentAt ξ = Γ.tangent (Γ.paramOf ξ) := by rfl

/-- Gauss map $\mathcal{N}(\xi)$ at a point $\xi \in \Gamma$. -/
noncomputable def gaussMap (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Γ.normal (Γ.paramOf ξ)

/-- Definitional unfolding of `gaussMap`. -/
lemma gaussMap_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.gaussMap ξ = Γ.normal (Γ.paramOf ξ) := by rfl

/-- Scalar curvature $\kappa(\xi)$ at a point $\xi \in \Gamma$. -/
noncomputable def curvatureAt (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Γ.curvature (Γ.paramOf ξ)

/-- Definitional unfolding of `curvatureAt`. -/
lemma curvatureAt_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.curvatureAt ξ = Γ.curvature (Γ.paramOf ξ) := by rfl

/-- Continuity of `Γ.angle` on `Γ.paramDomain`. -/
lemma continuousOn_angle : ContinuousOn Γ.angle Γ.paramDomain :=
  Γ.contDiff_angle.continuousOn

/-- Continuity of `Γ.pos` on `Γ.paramDomain`. -/
lemma continuousOn_pos : ContinuousOn Γ.pos Γ.paramDomain := fun t ht ↦
  (Γ.hasDeriv_pos t ht).continuousWithinAt

/-- Derivative of `Γ.angle` on `Γ.paramDomain`. -/
lemma hasDerivWithinAt_angle {t : ℝ} (ht : t ∈ Γ.paramDomain) :
    HasDerivWithinAt Γ.angle (Γ.curvature t) Γ.paramDomain t := by
  rw [curvature_def]
  exact ((Γ.contDiff_angle.differentiableOn one_ne_zero) t ht).hasDerivWithinAt

/-- Continuity of `Γ.curvature` on `Γ.paramDomain`. -/
lemma continuousOn_curvature : ContinuousOn Γ.curvature Γ.paramDomain :=
  Γ.contDiff_angle.continuousOn_derivWithin Γ.uniqueDiffOn_paramDomain le_rfl

/-- Scalar curvature is nonnegative everywhere on `Γ.paramDomain`. -/
lemma curvature_nonneg {t : ℝ} (ht : t ∈ Γ.paramDomain) : 0 ≤ Γ.curvature t := by
  have hmono : MonotoneOn Γ.angle Γ.paramDomain := Γ.strictMono_angle.monotoneOn
  have hderiv := Γ.hasDerivWithinAt_angle ht
  have hlim : Tendsto (slope Γ.angle t) (𝓝[Γ.paramDomain \ {t}] t) (𝓝 (Γ.curvature t)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hne : (𝓝[Γ.paramDomain \ {t}] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    rw [paramDomain_def] at ht ⊢
    split_ifs at ht ⊢
    · refine ⟨t + ε / 2, ⟨mem_univ _, by simp [hε.ne']⟩, ?_⟩
      rw [Real.dist_eq]; simp [abs_of_pos (half_pos hε), half_lt_self hε]
    · rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · set δ := min (ε / 2) ((Γ.length - t) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt))
        have hδle : δ ≤ (Γ.length - t) / 2 := min_le_right _ _
        refine ⟨t + δ, ⟨⟨by linarith [ht.1], by linarith⟩, by simp [hδ.ne']⟩, ?_⟩
        rw [Real.dist_eq]
        have : |t - (t + δ)| = δ := by rw [show t - (t + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
        rw [this]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · set δ := min (ε / 2) (Γ.length / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos Γ.length_pos)
        refine ⟨Γ.length - δ, ⟨⟨by linarith [min_le_right (ε / 2) (Γ.length / 2)], by linarith⟩,
          by simp [hδ.ne']⟩, ?_⟩
        rw [Real.dist_eq]
        have : |Γ.length - (Γ.length - δ)| = δ := by
          rw [show Γ.length - (Γ.length - δ) = δ by ring, abs_of_pos hδ]
        rw [this]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hnonneg : ∀ᶠ s in 𝓝[Γ.paramDomain \ {t}] t, 0 ≤ slope Γ.angle t s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hs.2 with hlt | hgt
    · have h1 : s - t < 0 := sub_neg.mpr hlt
      have h2 : Γ.angle s - Γ.angle t ≤ 0 := sub_nonpos.mpr (hmono hs.1 ht hlt.le)
      exact div_nonneg_of_nonpos h2 h1.le
    · have h1 : 0 < s - t := sub_pos.mpr hgt
      have h2 : 0 ≤ Γ.angle s - Γ.angle t := sub_nonneg.mpr (hmono ht hs.1 hgt.le)
      exact div_nonneg h2 h1.le
  exact ge_of_tendsto hlim hnonneg

/-- Fundamental theorem of calculus for the turning integral:
$\int_a^b \kappa(u)\,\mathrm{d}u = \theta(b) - \theta(a)$. -/
lemma integral_curvature_eq_angle_sub {a b : ℝ} (ha : a ∈ Γ.paramDomain) (hb : b ∈ Γ.paramDomain)
    (hab : a ≤ b) :
    ∫ u in a..b, Γ.curvature u = Γ.angle b - Γ.angle a := by
  have hIcc : Set.Icc a b ⊆ Γ.paramDomain := by
    rw [paramDomain_def] at ha hb ⊢
    split_ifs at ha hb ⊢
    · exact subset_univ _
    · exact Set.Icc_subset_Icc ha.1 hb.2
  have hint : IntervalIntegrable Γ.curvature volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact Γ.continuousOn_curvature.mono hIcc
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (Γ.continuousOn_angle.mono hIcc)
    (fun u hu ↦
      ((Γ.hasDerivWithinAt_angle (hIcc (Set.Ioo_subset_Icc_self hu))).mono hIcc).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2))
    hint

/-- Periodicity of `Γ.curvature` for closed curves. -/
lemma periodic_curvature (hc : Γ.isClosed = true) (t : ℝ) :
    Γ.curvature (t + Γ.length) = Γ.curvature t := by
  have hdom : Γ.paramDomain = Set.univ := by simp [paramDomain_def, hc]
  rw [curvature_def, curvature_def, hdom, derivWithin_univ]
  have hfun : (fun s ↦ Γ.angle (s + Γ.length)) = fun s ↦ Γ.angle s + 2 * Real.pi :=
    funext (Γ.periodic_angle hc)
  have h1 : deriv (fun s ↦ Γ.angle (s + Γ.length)) t = deriv Γ.angle (t + Γ.length) :=
    deriv_comp_add_const Γ.angle Γ.length t
  rw [← h1, hfun, deriv_add_const]

/-- Evaluating `Γ.gaussMap` along `Γ.pos` recovers `Γ.normal` on the entire interval `[0, L]`. -/
@[simp]
lemma gaussMap_pos {t : ℝ} (ht : t ∈ Set.Icc 0 Γ.length) :
    Γ.gaussMap (Γ.pos t) = Γ.normal t := by
  rw [gaussMap_def]
  by_cases hc : Γ.isClosed = true
  · rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hmem : t ∈ Γ.fundDomain := by simp [fundDomain_def, hc, ht.1, hlt]
      rw [Γ.paramOf_pos hmem]
    · have hposL : Γ.pos Γ.length = Γ.pos 0 := by
        simpa [zero_add] using Γ.periodic_pos hc 0
      have h0 : (0 : ℝ) ∈ Γ.fundDomain := by simp [fundDomain_def, hc, Γ.length_pos]
      rw [hposL, Γ.paramOf_pos h0, normal_def, normal_def, normalVec_def, normalVec_def]
      have hang := Γ.periodic_angle hc 0
      rw [zero_add] at hang
      rw [hang, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · have hmem : t ∈ Γ.fundDomain := by simp [fundDomain_def, hc, ht]
    rw [Γ.paramOf_pos hmem]

/-- Evaluating `Γ.tangentAt` along `Γ.pos` recovers `Γ.tangent` on `[0, L]`. -/
@[simp]
lemma tangentAt_pos {t : ℝ} (ht : t ∈ Set.Icc 0 Γ.length) :
    Γ.tangentAt (Γ.pos t) = Γ.tangent t := by
  rw [tangentAt_def]
  by_cases hc : Γ.isClosed = true
  · rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hmem : t ∈ Γ.fundDomain := by simp [fundDomain_def, hc, ht.1, hlt]
      rw [Γ.paramOf_pos hmem]
    · have hposL : Γ.pos Γ.length = Γ.pos 0 := by
        simpa [zero_add] using Γ.periodic_pos hc 0
      have h0 : (0 : ℝ) ∈ Γ.fundDomain := by simp [fundDomain_def, hc, Γ.length_pos]
      rw [hposL, Γ.paramOf_pos h0, tangent_def, tangent_def, unitVec_def, unitVec_def]
      have hang := Γ.periodic_angle hc 0
      rw [zero_add] at hang
      rw [hang, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · have hmem : t ∈ Γ.fundDomain := by simp [fundDomain_def, hc, ht]
    rw [Γ.paramOf_pos hmem]

/-- Evaluating `Γ.curvatureAt` along `Γ.pos` recovers `Γ.curvature` on `[0, L]`. -/
@[simp]
lemma curvatureAt_pos {t : ℝ} (ht : t ∈ Set.Icc 0 Γ.length) :
    Γ.curvatureAt (Γ.pos t) = Γ.curvature t := by
  rw [curvatureAt_def]
  by_cases hc : Γ.isClosed = true
  · rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hmem : t ∈ Γ.fundDomain := by simp [fundDomain_def, hc, ht.1, hlt]
      rw [Γ.paramOf_pos hmem]
    · have hposL : Γ.pos Γ.length = Γ.pos 0 := by
        simpa [zero_add] using Γ.periodic_pos hc 0
      have h0 : (0 : ℝ) ∈ Γ.fundDomain := by simp [fundDomain_def, hc, Γ.length_pos]
      rw [hposL, Γ.paramOf_pos h0]
      simpa [zero_add] using (Γ.periodic_curvature hc 0).symm
  · have hmem : t ∈ Γ.fundDomain := by simp [fundDomain_def, hc, ht]
    rw [Γ.paramOf_pos hmem]

/-! ### 3. Intrinsic Arc-Length Distance and Balls -/

/-- Intrinsic arc-length distance between parameters $s, t$. For compact arcs this is $|s - t|$;
for closed curves of length $L$ this is the geodesic distance on $\mathbb{R}/L\mathbb{Z}$. -/
noncomputable def paramDist (s t : ℝ) : ℝ :=
  if Γ.isClosed then ‖((s - t : ℝ) : AddCircle Γ.length)‖ else |s - t|

/-- Definitional unfolding of `paramDist`. -/
lemma paramDist_def (s t : ℝ) :
    Γ.paramDist s t =
      if Γ.isClosed then ‖((s - t : ℝ) : AddCircle Γ.length)‖ else |s - t| := by rfl

lemma paramDist_nonneg (s t : ℝ) : 0 ≤ Γ.paramDist s t := by
  rw [paramDist_def]
  split_ifs
  · exact norm_nonneg _
  · exact abs_nonneg _

@[simp]
lemma paramDist_self (t : ℝ) : Γ.paramDist t t = 0 := by
  rw [paramDist_def]
  split_ifs <;> simp

lemma paramDist_comm (s t : ℝ) : Γ.paramDist s t = Γ.paramDist t s := by
  rw [paramDist_def, paramDist_def]
  split_ifs
  · have h : ((s - t : ℝ) : AddCircle Γ.length) = -((t - s : ℝ) : AddCircle Γ.length) := by
      rw [← QuotientAddGroup.mk_neg, neg_sub]
    rw [h, norm_neg]
  · exact abs_sub_comm s t

lemma paramDist_triangle (r s t : ℝ) :
    Γ.paramDist r t ≤ Γ.paramDist r s + Γ.paramDist s t := by
  rw [paramDist_def, paramDist_def, paramDist_def]
  split_ifs
  · have h : ((r - t : ℝ) : AddCircle Γ.length) =
        ((r - s : ℝ) : AddCircle Γ.length) + ((s - t : ℝ) : AddCircle Γ.length) := by
      rw [← QuotientAddGroup.mk_add]
      congr 1; ring
    rw [h]
    exact norm_add_le _ _
  · exact abs_sub_le r s t

lemma paramDist_le_abs (s t : ℝ) : Γ.paramDist s t ≤ |s - t| := by
  rw [paramDist_def]
  split_ifs
  · rcases le_or_gt |s - t| (|Γ.length| / 2) with hle | hgt
    · rw [(AddCircle.norm_coe_eq_abs_iff (p := Γ.length) Γ.length_pos.ne').mpr hle]
    · exact (AddCircle.norm_le_half_period (p := Γ.length) Γ.length_pos.ne').trans hgt.le
  · exact le_rfl

/-- `Γ.paramDist` is `Γ.length`-invariant for closed curves. -/
lemma paramDist_add_length_left (hc : Γ.isClosed = true) (s t : ℝ) :
    Γ.paramDist (s + Γ.length) t = Γ.paramDist s t := by
  simp only [paramDist_def, hc, ↓reduceIte]
  have h : ((s + Γ.length - t : ℝ) : AddCircle Γ.length) =
      ((s - t : ℝ) : AddCircle Γ.length) := by
    have h1 : s + Γ.length - t = (s - t) + Γ.length := by ring
    rw [h1, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  rw [h]

lemma paramDist_add_length_right (hc : Γ.isClosed = true) (s t : ℝ) :
    Γ.paramDist s (t + Γ.length) = Γ.paramDist s t := by
  rw [paramDist_comm, Γ.paramDist_add_length_left hc, paramDist_comm]

/-- Intrinsic arc-length distance $d_\Gamma(\xi, \eta)$ between points on $\Gamma$. -/
noncomputable def intrinsicDist (ξ η : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Γ.paramDist (Γ.paramOf ξ) (Γ.paramOf η)

/-- Definitional unfolding of `intrinsicDist`. -/
lemma intrinsicDist_def (ξ η : EuclideanSpace ℝ (Fin 2)) :
    Γ.intrinsicDist ξ η = Γ.paramDist (Γ.paramOf ξ) (Γ.paramOf η) := by rfl

/-- Parameter-space intrinsic ball $B_\Gamma(t, r) \subseteq [0, L]$. -/
def paramBall (t r : ℝ) : Set ℝ :=
  {s ∈ Set.Icc 0 Γ.length | Γ.paramDist t s < r}

/-- Definitional unfolding of `paramBall`. -/
lemma paramBall_def (t r : ℝ) :
    Γ.paramBall t r = {s ∈ Set.Icc 0 Γ.length | Γ.paramDist t s < r} := by rfl

/-- Intrinsic arc-length ball $B_\Gamma(\xi, r) \subseteq \Gamma$. -/
def intrinsicBall (ξ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {η ∈ Γ.carrier | Γ.intrinsicDist ξ η < r}

/-- Definitional unfolding of `intrinsicBall`. -/
lemma intrinsicBall_def (ξ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Γ.intrinsicBall ξ r = {η ∈ Γ.carrier | Γ.intrinsicDist ξ η < r} := by rfl

lemma paramBall_subset_Icc (t r : ℝ) : Γ.paramBall t r ⊆ Set.Icc 0 Γ.length :=
  fun _ hs ↦ hs.1

lemma paramBall_mono {t r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : Γ.paramBall t r₁ ⊆ Γ.paramBall t r₂ :=
  fun _ hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 h⟩

lemma intrinsicBall_mono {ξ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    Γ.intrinsicBall ξ r₁ ⊆ Γ.intrinsicBall ξ r₂ :=
  fun _ hη ↦ ⟨hη.1, lt_of_lt_of_le hη.2 h⟩

lemma continuous_paramDist_right (t : ℝ) : Continuous (fun s ↦ Γ.paramDist t s) := by
  have hfun : (fun s ↦ Γ.paramDist t s) = fun s ↦
      if Γ.isClosed then ‖((t - s : ℝ) : AddCircle Γ.length)‖ else |t - s| :=
    funext (fun s ↦ Γ.paramDist_def t s)
  rw [hfun]
  split_ifs
  · exact continuous_norm.comp
      ((AddCircle.continuous_mk' Γ.length).comp (continuous_const.sub continuous_id))
  · exact continuous_abs.comp (continuous_const.sub continuous_id)

lemma measurableSet_paramBall (t r : ℝ) : MeasurableSet (Γ.paramBall t r) :=
  measurableSet_Icc.inter ((Γ.continuous_paramDist_right t).measurable measurableSet_Iio)

lemma intrinsicDist_pos {s t : ℝ} (hs : s ∈ Set.Icc 0 Γ.length) (ht : t ∈ Set.Icc 0 Γ.length) :
    Γ.intrinsicDist (Γ.pos s) (Γ.pos t) = Γ.paramDist s t := by
  rw [intrinsicDist_def]
  have hrep : ∀ u ∈ Set.Icc 0 Γ.length, Γ.paramDist (Γ.paramOf (Γ.pos u)) u = 0 := by
    intro u hu
    by_cases hc : Γ.isClosed = true
    · rcases lt_or_eq_of_le hu.2 with hlt | rfl
      · rw [Γ.paramOf_pos (by simp [fundDomain_def, hc, hu.1, hlt]), paramDist_self]
      · have hposL : Γ.pos Γ.length = Γ.pos 0 := by
          simpa [zero_add] using Γ.periodic_pos hc 0
        rw [hposL, Γ.paramOf_pos (by simp [fundDomain_def, hc, Γ.length_pos])]
        simpa [zero_add] using Γ.paramDist_add_length_right hc 0 0
    · rw [Γ.paramOf_pos (by simp [fundDomain_def, hc, hu]), paramDist_self]
  have hs0 := hrep s hs
  have ht0 := hrep t ht
  have hle1 : Γ.paramDist (Γ.paramOf (Γ.pos s)) (Γ.paramOf (Γ.pos t)) ≤ Γ.paramDist s t := by
    calc Γ.paramDist (Γ.paramOf (Γ.pos s)) (Γ.paramOf (Γ.pos t))
        ≤ Γ.paramDist (Γ.paramOf (Γ.pos s)) t + Γ.paramDist t (Γ.paramOf (Γ.pos t)) :=
          Γ.paramDist_triangle _ _ _
      _ ≤ (Γ.paramDist (Γ.paramOf (Γ.pos s)) s + Γ.paramDist s t) +
            Γ.paramDist (Γ.paramOf (Γ.pos t)) t := by
          rw [Γ.paramDist_comm t (Γ.paramOf (Γ.pos t))]
          linarith [Γ.paramDist_triangle (Γ.paramOf (Γ.pos s)) s t]
      _ = Γ.paramDist s t := by rw [hs0, ht0]; ring
  have hle2 : Γ.paramDist s t ≤ Γ.paramDist (Γ.paramOf (Γ.pos s)) (Γ.paramOf (Γ.pos t)) := by
    calc Γ.paramDist s t
        ≤ Γ.paramDist s (Γ.paramOf (Γ.pos s)) + Γ.paramDist (Γ.paramOf (Γ.pos s)) t :=
          Γ.paramDist_triangle _ _ _
      _ ≤ Γ.paramDist (Γ.paramOf (Γ.pos s)) s +
            (Γ.paramDist (Γ.paramOf (Γ.pos s)) (Γ.paramOf (Γ.pos t)) +
              Γ.paramDist (Γ.paramOf (Γ.pos t)) t) := by
          rw [Γ.paramDist_comm s (Γ.paramOf (Γ.pos s))]
          linarith [Γ.paramDist_triangle (Γ.paramOf (Γ.pos s)) (Γ.paramOf (Γ.pos t)) t]
      _ = Γ.paramDist (Γ.paramOf (Γ.pos s)) (Γ.paramOf (Γ.pos t)) := by rw [hs0, ht0]; ring
  exact le_antisymm hle1 hle2

lemma intrinsicBall_pos_eq_image {t : ℝ} (ht : t ∈ Set.Icc 0 Γ.length) (r : ℝ) :
    Γ.intrinsicBall (Γ.pos t) r = Γ.pos '' Γ.paramBall t r := by
  ext η
  simp only [intrinsicBall_def, Set.mem_ofPred_eq, mem_image, paramBall_def]
  constructor
  · rintro ⟨hη, hdist⟩
    refine ⟨Γ.paramOf η, ⟨Γ.paramOf_mem_Icc hη, ?_⟩, Γ.pos_paramOf hη⟩
    rwa [← Γ.intrinsicDist_pos ht (Γ.paramOf_mem_Icc hη), Γ.pos_paramOf hη]
  · rintro ⟨s, ⟨hs, hdist⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rwa [Γ.intrinsicDist_pos ht hs]

/-! ### 4. Arc-Length Measure, Turning Measure, Extension Operator, and Pushforward -/

/-- Parameter-space arc-length measure `volume.restrict (Set.Icc 0 Γ.length)`. -/
noncomputable def arcLengthMeasure : Measure ℝ :=
  volume.restrict (Set.Icc 0 Γ.length)

/-- Definitional unfolding of `arcLengthMeasure`. -/
lemma arcLengthMeasure_def : Γ.arcLengthMeasure = volume.restrict (Set.Icc 0 Γ.length) := by rfl

/-- Surface (arc-length) measure $\mathrm{d}\sigma$ on $\Gamma \subset \mathbb{R}^2$. -/
noncomputable def surfaceMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.map Γ.pos Γ.arcLengthMeasure

/-- Definitional unfolding of `surfaceMeasure`. -/
lemma surfaceMeasure_def : Γ.surfaceMeasure = Measure.map Γ.pos Γ.arcLengthMeasure := by rfl

/-- Parameter-space turning measure $\kappa(t)\,\mathrm{d}t$ on $[0, L]$. -/
noncomputable def paramTurningMeasure : Measure ℝ :=
  Γ.arcLengthMeasure.withDensity (fun t ↦ ENNReal.ofReal (Γ.curvature t))

/-- Definitional unfolding of `paramTurningMeasure`. -/
lemma paramTurningMeasure_def :
    Γ.paramTurningMeasure =
      Γ.arcLengthMeasure.withDensity (fun t ↦ ENNReal.ofReal (Γ.curvature t)) := by rfl

/-- Turning measure $\mathrm{d}\mu_\kappa = \kappa\,\mathrm{d}\sigma$ on $\Gamma \subset
\mathbb{R}^2$. -/
noncomputable def turningMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.map Γ.pos Γ.paramTurningMeasure

/-- Definitional unfolding of `turningMeasure`. -/
lemma turningMeasure_def : Γ.turningMeasure = Measure.map Γ.pos Γ.paramTurningMeasure := by rfl

/-- Fourier extension operator
$E_\Gamma f(x) = \int_\Gamma e^{2\pi i x \cdot \xi} f(\xi)\,\mathrm{d}\sigma(\xi)$. -/
noncomputable def extensionOp (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ ξ, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ ∂Γ.surfaceMeasure

/-- Definitional unfolding of `extensionOp`. -/
lemma extensionOp_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    Γ.extensionOp f x =
      ∫ ξ, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ
        ∂Γ.surfaceMeasure := by rfl

/-- Pushforward measure $\nu_f = \mathcal{N}_\#(|f|^2\,\mathrm{d}\sigma)$ on normal directions
in $\mathbb{R}^2$ (supported on $\mathbb{S}^1$). -/
noncomputable def pushforwardMeasure (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.map Γ.gaussMap
    (Γ.surfaceMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (‖f ξ‖ ^ 2)))

/-- Definitional unfolding of `pushforwardMeasure`. -/
lemma pushforwardMeasure_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Γ.pushforwardMeasure f =
      Measure.map Γ.gaussMap
        (Γ.surfaceMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (‖f ξ‖ ^ 2))) := by rfl

/-- Parameter-space turning measure of a subinterval `[a, b] ⊆ [0, L]` equals `θ(b) - θ(a)`. -/
lemma paramTurningMeasure_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Γ.length) :
    Γ.paramTurningMeasure (Set.Icc a b) = ENNReal.ofReal (Γ.angle b - Γ.angle a) := by
  rw [paramTurningMeasure_def, arcLengthMeasure_def, withDensity_apply _ measurableSet_Icc]
  rw [Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb)]
  have hint : IntegrableOn Γ.curvature (Set.Icc a b) volume :=
    (Γ.continuousOn_curvature.mono
      ((Set.Icc_subset_Icc ha hb).trans Γ.Icc_subset_paramDomain)).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      Γ.integral_curvature_eq_angle_sub (Γ.Icc_subset_paramDomain ⟨ha, hab.trans hb⟩)
        (Γ.Icc_subset_paramDomain ⟨ha.trans hab, hb⟩) hab]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Γ.curvature_nonneg (Γ.Icc_subset_paramDomain ⟨ha.trans ht.1, ht.2.trans hb⟩)

/-- The turning measure of an open interval `(a, b) ⊆ [0, L]` equals `θ(b) - θ(a)`. -/
lemma paramTurningMeasure_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Γ.length) :
    Γ.paramTurningMeasure (Set.Ioo a b) = ENNReal.ofReal (Γ.angle b - Γ.angle a) := by
  rw [← Γ.paramTurningMeasure_Icc ha hab hb]
  rw [paramTurningMeasure_def, arcLengthMeasure_def, withDensity_apply _ measurableSet_Ioo,
    withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)),
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb),
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- `Γ.pos` is a.e.-measurable with respect to `Γ.arcLengthMeasure`. -/
lemma aemeasurable_pos : AEMeasurable Γ.pos Γ.arcLengthMeasure := by
  rw [arcLengthMeasure_def]
  exact (Γ.continuousOn_pos.mono Γ.Icc_subset_paramDomain).aemeasurable measurableSet_Icc

/-- `Γ.pos` is a.e.-measurable with respect to `Γ.paramTurningMeasure`. -/
lemma aemeasurable_pos_turning : AEMeasurable Γ.pos Γ.paramTurningMeasure := by
  rw [paramTurningMeasure_def]
  exact Γ.aemeasurable_pos.mono_ac (withDensity_absolutelyContinuous _ _)

/-- Pulling back `Γ.turningMeasure (Γ.intrinsicBall (Γ.pos t) r)` to parameter space. -/
lemma turningMeasure_intrinsicBall_pos {t : ℝ} (ht : t ∈ Set.Icc 0 Γ.length) (r : ℝ) :
    Γ.turningMeasure (Γ.intrinsicBall (Γ.pos t) r) = Γ.paramTurningMeasure (Γ.paramBall t r) := by
  have hmeas_ball : MeasurableSet (Γ.intrinsicBall (Γ.pos t) r) := by
    have hcomp : IsCompact Γ.carrier :=
      isCompact_Icc.image_of_continuousOn (Γ.continuousOn_pos.mono Γ.Icc_subset_paramDomain)
    have hclosed_compl : IsCompact (Γ.pos '' {s ∈ Set.Icc 0 Γ.length | r ≤ Γ.paramDist t s}) := by
      have hkc : IsCompact {s ∈ Set.Icc 0 Γ.length | r ≤ Γ.paramDist t s} :=
        isCompact_Icc.inter_right (isClosed_le continuous_const (Γ.continuous_paramDist_right t))
      exact hkc.image_of_continuousOn
        ((Γ.continuousOn_pos.mono Γ.Icc_subset_paramDomain).mono (fun _ h ↦ h.1))
    have hdiff : Γ.intrinsicBall (Γ.pos t) r =
        Γ.carrier \ (Γ.pos '' {s ∈ Set.Icc 0 Γ.length | r ≤ Γ.paramDist t s}) := by
      ext η
      simp only [intrinsicBall_def, Set.mem_ofPred_eq, Set.mem_sdiff, mem_image]
      constructor
      · rintro ⟨hη, hlt⟩
        refine ⟨hη, ?_⟩
        rintro ⟨s, ⟨hs, hge⟩, rfl⟩
        rw [Γ.intrinsicDist_pos ht hs] at hlt
        linarith
      · rintro ⟨hη, hnot⟩
        refine ⟨hη, ?_⟩
        by_contra hle
        push Not at hle
        apply hnot
        refine ⟨Γ.paramOf η, ⟨Γ.paramOf_mem_Icc hη, ?_⟩, Γ.pos_paramOf hη⟩
        rwa [← Γ.intrinsicDist_pos ht (Γ.paramOf_mem_Icc hη), Γ.pos_paramOf hη]
    rw [hdiff]
    exact hcomp.measurableSet.diff hclosed_compl.measurableSet
  rw [turningMeasure_def, Measure.map_apply_of_aemeasurable Γ.aemeasurable_pos_turning hmeas_ball]
  have hae : Γ.pos ⁻¹' Γ.intrinsicBall (Γ.pos t) r =ᵐ[Γ.paramTurningMeasure] Γ.paramBall t r := by
    rw [paramTurningMeasure_def, arcLengthMeasure_def]
    have hsub : Γ.pos ⁻¹' Γ.intrinsicBall (Γ.pos t) r ∩ Set.Icc 0 Γ.length = Γ.paramBall t r := by
      ext s
      simp only [mem_inter_iff, mem_preimage, intrinsicBall_def, Set.mem_ofPred_eq, paramBall_def]
      constructor
      · rintro ⟨⟨_, hdist⟩, hs⟩
        exact ⟨hs, by rwa [Γ.intrinsicDist_pos ht hs] at hdist⟩
      · rintro ⟨hs, hdist⟩
        exact ⟨⟨⟨s, hs, rfl⟩, by rwa [Γ.intrinsicDist_pos ht hs]⟩, hs⟩
    have h1 : Γ.pos ⁻¹' Γ.intrinsicBall (Γ.pos t) r =ᵐ[volume.restrict (Set.Icc 0 Γ.length)]
        Γ.paramBall t r := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have := Set.ext_iff.mp hsub s
      simpa [hs] using this
    exact ae_eq_set.2
      ⟨withDensity_absolutelyContinuous _ _ (ae_eq_set.1 h1).1,
        withDensity_absolutelyContinuous _ _ (ae_eq_set.1 h1).2⟩
  exact measure_congr hae

/-- Total turning measure of `Γ` is finite and equals `θ(L) - θ(0)`. -/
lemma paramTurningMeasure_univ :
    Γ.paramTurningMeasure Set.univ = ENNReal.ofReal (Γ.angle Γ.length - Γ.angle 0) := by
  have h : Γ.paramTurningMeasure Set.univ = Γ.paramTurningMeasure (Set.Icc 0 Γ.length) := by
    rw [paramTurningMeasure_def, arcLengthMeasure_def,
      withDensity_apply _ MeasurableSet.univ, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_univ, Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
  rw [h, Γ.paramTurningMeasure_Icc le_rfl Γ.length_pos.le le_rfl]

lemma paramTurningMeasure_ne_top (s : Set ℝ) : Γ.paramTurningMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Γ.paramTurningMeasure_univ]; exact ENNReal.ofReal_ne_top)
    (measure_mono (subset_univ _))

lemma turningMeasure_ne_top (s : Set (EuclideanSpace ℝ (Fin 2))) : Γ.turningMeasure s ≠ ⊤ := by
  rw [turningMeasure_def]
  have h1 : Measure.map Γ.pos Γ.paramTurningMeasure s ≤
      Measure.map Γ.pos Γ.paramTurningMeasure Set.univ := measure_mono (subset_univ _)
  have h2 : Measure.map Γ.pos Γ.paramTurningMeasure Set.univ = Γ.paramTurningMeasure Set.univ := by
    rw [Measure.map_apply_of_aemeasurable Γ.aemeasurable_pos_turning MeasurableSet.univ,
      preimage_univ]
  exact ne_top_of_le_ne_top (by rw [h2]; exact Γ.paramTurningMeasure_ne_top _) h1

/-! ### 5. Tangent Line Distance and Tangential Rectangles -/

/-- Tangent line $\xi + \mathbb{R} T(\xi) \subset \mathbb{R}^2$. -/
def tangentLine (ξ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ a : ℝ, p = ξ + a • Γ.tangentAt ξ}

/-- Definitional unfolding of `tangentLine`. -/
lemma tangentLine_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.tangentLine ξ = {p | ∃ a : ℝ, p = ξ + a • Γ.tangentAt ξ} := by rfl

/-- Euclidean distance from a point $\eta$ to the tangent line at $\xi$. -/
noncomputable def tangentLineDist (η ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Metric.infDist η (Γ.tangentLine ξ)

/-- Definitional unfolding of `tangentLineDist`. -/
lemma tangentLineDist_def (η ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.tangentLineDist η ξ = Metric.infDist η (Γ.tangentLine ξ) := by rfl

/-- The Euclidean distance from $\eta$ to the tangent line $\xi + \mathbb{R} T(\xi)$ equals the
normal component $|\langle \eta - \xi, \mathcal{N}(\xi) \rangle|$. -/
lemma tangentLineDist_eq_abs_inner_normal (η ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.tangentLineDist η ξ = |⟪η - ξ, Γ.gaussMap ξ⟫_ℝ| := by
  rw [tangentLineDist_def]
  set T := Γ.tangentAt ξ
  set N := Γ.gaussMap ξ
  have hTnorm : ‖T‖ = 1 := by simp [T, tangentAt_def, tangent_def]
  have hTN : ⟪T, N⟫_ℝ = 0 := by
    simp [T, N, tangentAt_def, gaussMap_def, tangent_def, normal_def]
  have hdecomp : ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖v‖ ^ 2 = ⟪v, T⟫_ℝ ^ 2 + ⟪v, N⟫_ℝ ^ 2 := by
    intro v
    simp only [T, N, tangentAt_def, gaussMap_def, tangent_def, normal_def, unitVec_def,
      normalVec_def, inner_fin2, planeVec_zero, planeVec_one, norm_sq_fin2]
    have hsc := Real.sin_sq_add_cos_sq (Γ.angle (Γ.paramOf ξ))
    nlinarith
  have hne : (Γ.tangentLine ξ).Nonempty := ⟨ξ, 0, by simp⟩
  apply le_antisymm
  · have hmem : ξ + ⟪η - ξ, T⟫_ℝ • T ∈ Γ.tangentLine ξ := ⟨⟪η - ξ, T⟫_ℝ, rfl⟩
    calc Metric.infDist η (Γ.tangentLine ξ)
        ≤ dist η (ξ + ⟪η - ξ, T⟫_ℝ • T) := Metric.infDist_le_dist_of_mem hmem
      _ = |⟪η - ξ, N⟫_ℝ| := by
          rw [dist_eq_norm]
          have hsub : η - (ξ + ⟪η - ξ, T⟫_ℝ • T) = (η - ξ) - ⟪η - ξ, T⟫_ℝ • T := by abel
          rw [hsub]
          have hsq : ‖(η - ξ) - ⟪η - ξ, T⟫_ℝ • T‖ ^ 2 = |⟪η - ξ, N⟫_ℝ| ^ 2 := by
            rw [hdecomp, sq_abs]
            have h1 : ⟪(η - ξ) - ⟪η - ξ, T⟫_ℝ • T, T⟫_ℝ = 0 := by
              rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hTnorm]
              simp
            have h2 : ⟪(η - ξ) - ⟪η - ξ, T⟫_ℝ • T, N⟫_ℝ = ⟪η - ξ, N⟫_ℝ := by
              rw [inner_sub_left, inner_smul_left, hTN]
              simp
            rw [h1, h2]; ring
          nlinarith [norm_nonneg ((η - ξ) - ⟪η - ξ, T⟫_ℝ • T), abs_nonneg ⟪η - ξ, N⟫_ℝ]
  · rw [Metric.le_infDist hne]
    rintro p ⟨a, rfl⟩
    rw [dist_eq_norm]
    have hsub : η - (ξ + a • T) = (η - ξ) - a • T := by abel
    rw [hsub]
    have hsq : |⟪η - ξ, N⟫_ℝ| ^ 2 ≤ ‖(η - ξ) - a • T‖ ^ 2 := by
      rw [hdecomp, sq_abs]
      have h2 : ⟪(η - ξ) - a • T, N⟫_ℝ = ⟪η - ξ, N⟫_ℝ := by
        rw [inner_sub_left, inner_smul_left, hTN]
        simp
      rw [h2]
      nlinarith [sq_nonneg ⟪(η - ξ) - a • T, T⟫_ℝ]
    nlinarith [norm_nonneg ((η - ξ) - a • T), abs_nonneg ⟪η - ξ, N⟫_ℝ]

/-- Tangential rectangle $\Pi(I, \delta)$ (and its concentric dilation $A \Pi(I, \delta)$) in
frequency space for an arc-length interval $I = [a, b]$ with midpoint $t_I = (a + b) / 2$. -/
noncomputable def tangentialRect (a b δ A : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ x y : ℝ, |x| ≤ 2 * A * (b - a) ∧ |y| ≤ 2 * A * δ ∧
    p = Γ.pos ((a + b) / 2) + x • Γ.tangent ((a + b) / 2) + y • Γ.normal ((a + b) / 2)}

/-- Definitional unfolding of `tangentialRect`. -/
lemma tangentialRect_def (a b δ A : ℝ) :
    Γ.tangentialRect a b δ A =
      {p | ∃ x y : ℝ, |x| ≤ 2 * A * (b - a) ∧ |y| ≤ 2 * A * δ ∧
        p = Γ.pos ((a + b) / 2) + x • Γ.tangent ((a + b) / 2) +
          y • Γ.normal ((a + b) / 2)} := by rfl

end ConvexPlanarCurve

/-! ### 6. Graph Sum-Map Transverse Defect -/

/-- Transverse defect $q_\phi(\bar{t}, \tilde{t}) = \phi(\bar{t} + \tilde{t}) +
\phi(\bar{t} - \tilde{t}) - 2 \phi(\bar{t})$ (Equation `eq:def-qphi`). -/
def qPhi (φ : ℝ → ℝ) (tBar tTilde : ℝ) : ℝ :=
  φ (tBar + tTilde) + φ (tBar - tTilde) - 2 * φ tBar

/-- Definitional unfolding of `qPhi`. -/
lemma qPhi_def (φ : ℝ → ℝ) (tBar tTilde : ℝ) :
    qPhi φ tBar tTilde = φ (tBar + tTilde) + φ (tBar - tTilde) - 2 * φ tBar := by rfl

/-- Transverse separation derivative
$\partial_{\tilde{t}} q_\phi(\bar{t}, \tilde{t}) =
\phi'(\bar{t} + \tilde{t}) - \phi'(\bar{t} - \tilde{t})$ (Equation
`eq:qphi-separation-derivative`). -/
noncomputable def qPhiDeriv (φ : ℝ → ℝ) (tBar tTilde : ℝ) : ℝ :=
  deriv φ (tBar + tTilde) - deriv φ (tBar - tTilde)

/-- Definitional unfolding of `qPhiDeriv`. -/
lemma qPhiDeriv_def (φ : ℝ → ℝ) (tBar tTilde : ℝ) :
    qPhiDeriv φ tBar tTilde = deriv φ (tBar + tTilde) - deriv φ (tBar - tTilde) := by rfl

/-- Domain-restricted transverse separation derivative using `derivWithin`. -/
noncomputable def qPhiDerivWithin (φ : ℝ → ℝ) (s : Set ℝ) (tBar tTilde : ℝ) : ℝ :=
  derivWithin φ s (tBar + tTilde) - derivWithin φ s (tBar - tTilde)

/-- Definitional unfolding of `qPhiDerivWithin`. -/
lemma qPhiDerivWithin_def (φ : ℝ → ℝ) (s : Set ℝ) (tBar tTilde : ℝ) :
    qPhiDerivWithin φ s tBar tTilde =
      derivWithin φ s (tBar + tTilde) - derivWithin φ s (tBar - tTilde) := by rfl

/-! ### 7. Unit Circle Instance -/

/-- The unit circle $\mathbb{S}^1 \subset \mathbb{R}^2$ as a closed nondegenerate
`ConvexPlanarCurve` of length $2\pi$ and constant curvature $\kappa \equiv 1$. -/
noncomputable def unitCircleCurve : ConvexPlanarCurve where
  length := 2 * Real.pi
  length_pos := Real.two_pi_pos
  isClosed := true
  pos := fun t ↦ planeVec (Real.cos t) (Real.sin t)
  angle := fun t ↦ t + Real.pi / 2
  contDiff_angle := by
    simp only [↓reduceIte]
    exact (contDiff_id.add contDiff_const).contDiffOn
  hasDeriv_pos := by
    simp only [↓reduceIte, mem_univ, hasDerivWithinAt_univ, forall_const]
    intro t
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
    have hvec : (fun s : ℝ ↦ planeVec (Real.cos s) (Real.sin s)) =
        fun s ↦ Real.cos s • planeVec 1 0 + Real.sin s • planeVec 0 1 := by
      ext s i
      fin_cases i <;> simp [planeVec_def]
    have htarget : unitVec (t + Real.pi / 2) =
        (-Real.sin t) • planeVec 1 0 + Real.cos t • planeVec 0 1 := by
      ext i
      fin_cases i <;>
        simp [unitVec_def, planeVec_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    rw [hvec, htarget]
    exact (hcos.smul_const (planeVec 1 0)).add (hsin.smul_const (planeVec 0 1))
  strictMono_angle := by
    simp only [↓reduceIte]
    intro a _ b _ hab
    linarith
  total_turning_le := by linarith
  periodic_pos := by
    intro _ t
    simp [planeVec_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  periodic_angle := by
    intro _ t; ring
  injOn_pos := by
    simp only [↓reduceIte]
    intro s hs t ht heq
    have hc : Real.cos s = Real.cos t := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simpa [planeVec_zero] using this
    have hsn : Real.sin s = Real.sin t := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      simpa [planeVec_one] using this
    have hcexp : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hsn]
    rw [Complex.exp_eq_exp_iff_exists_int] at hcexp
    obtain ⟨n, hn⟩ := hcexp
    have hreal : s = t + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    have hlt1 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hs.2, ht.1]
    have hgt1 : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith [hs.1, ht.2]
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h2 : (-1 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    subst hn0
    simpa using hreal

@[simp]
lemma unitCircleCurve_curvature (t : ℝ) : unitCircleCurve.curvature t = 1 := by
  rw [ConvexPlanarCurve.curvature_def, ConvexPlanarCurve.paramDomain_def]
  change derivWithin (fun s : ℝ ↦ s + Real.pi / 2) Set.univ t = 1
  rw [derivWithin_univ, deriv_add_const, deriv_id'']

end Papers.arxiv_2609_20643
