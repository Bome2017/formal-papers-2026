module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Jing, Leiyi Dong, Jia Zhao,
   "High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient
   Flows", arXiv:2609.25489, https://arxiv.org/abs/2609.25489. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spatial Coordinate Rescaling and Ginzburg–Landau Energy Change of Variables

This module formalizes the spatial coordinate scaling maps and energy change-of-variables theory
from Section 3.1 (*Variable scaling of the network coordinates*) of `arXiv:2609.25489`
(*High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient Flows*
by Xiaobo Jing, Leiyi Dong, and Jia Zhao).

Specifically, it formalizes:
- Centered coordinate scaling `x ↦ s⁻¹ • (x - c)` and its inverse `xbar ↦ c + s • xbar` on both
  `Fin d → ℝ` (`scaleCoord`, `unscaleCoord`) and `EuclideanSpace ℝ (Fin d)` (`scaleCoordEuclid`,
  `unscaleCoordEuclid`), together with bijectivity and `C^n` smoothness for `s ≠ 0`.
- The rescaled domain `scaledDomain c s Ω = (Ω - c) / s` and its Lebesgue volume scaling
  `volume (scaledDomain c s Ω) = ENNReal.ofReal ((s ^ d)⁻¹) * volume Ω` (`volume_scaledDomain`).
- The Euclidean gradient chain rule `gradient_comp_scaleCoordEuclid` and squared-gradient scaling
  `norm_gradient_comp_scaleCoordEuclid_sq`.
- The continuum Ginzburg–Landau diffuse-interface energy `ginzburgLandauEnergy`, its exact change
  of variables under `x = c + s xbar` (`ginzburgLandauEnergy_comp_scaleCoordEuclid`,
  `ginzburgLandauEnergy_comp_scaleCoordEuclid_of_differentiable`), and the unit-gradient
  normalization at `s = √κ` (`ginzburgLandauEnergy_comp_scaleCoordEuclid_sqrt`).

## Main declarations

- **Coordinate scaling maps and scaled domains**:
  `scaleCoord`, `scaleCoord_def`, `scaleCoord_apply`, `scaleCoord_apply_div`,
  `unscaleCoord`, `unscaleCoord_def`, `unscaleCoord_apply`,
  `scaleCoord_unscaleCoord`, `unscaleCoord_scaleCoord`, `scaleCoord_bijective`,
  `contDiff_scaleCoord`, `contDiff_unscaleCoord`,
  `scaleCoordEuclid`, `scaleCoordEuclid_def`, `unscaleCoordEuclid`, `unscaleCoordEuclid_def`,
  `ofLp_scaleCoordEuclid`, `ofLp_unscaleCoordEuclid`, `toLp_scaleCoord`, `toLp_unscaleCoord`,
  `scaleCoordEuclid_unscaleCoordEuclid`, `unscaleCoordEuclid_scaleCoordEuclid`,
  `scaleCoordEuclid_bijective`, `contDiff_scaleCoordEuclid`, `contDiff_unscaleCoordEuclid`,
  `scaledDomain`, `scaledDomain_def`, `mem_scaledDomain_iff`, `volume_scaledDomain`.
- **Gradient chain rule and Ginzburg–Landau energy change of variables**:
  `gradient_comp_scaleCoordEuclid`, `norm_gradient_comp_scaleCoordEuclid_sq`,
  `ginzburgLandauEnergy`, `ginzburgLandauEnergy_def`,
  `ginzburgLandauEnergy_comp_scaleCoordEuclid`,
  `ginzburgLandauEnergy_comp_scaleCoordEuclid_of_differentiable`,
  `ginzburgLandauEnergy_comp_scaleCoordEuclid_sqrt`.

## Source correspondence

From `arXiv:2609.25489` (Section 3.1):

- , ,
  `\eqref{eq:scaled-coordinate-network}`:
  `scaleCoord`, `unscaleCoord`, `scaleCoordEuclid`, `unscaleCoordEuclid`, `scaledDomain`.
- `\eqref{eq:scaled-energy}`:
  `gradient_comp_scaleCoordEuclid`, `norm_gradient_comp_scaleCoordEuclid_sq`,
  `volume_scaledDomain`, `ginzburgLandauEnergy`, `ginzburgLandauEnergy_comp_scaleCoordEuclid`,
  `ginzburgLandauEnergy_comp_scaleCoordEuclid_of_differentiable`,
  `ginzburgLandauEnergy_comp_scaleCoordEuclid_sqrt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25489

open MeasureTheory Set
open scoped Gradient ENNReal Pointwise

/-! ### Coordinate Scaling Maps and Scaled Domains -/

section CoordinateScaling

/-- Centered coordinate rescaling `x ↦ s⁻¹ • (x - c)` on `Fin d → ℝ`.
When `s = 0`, real inversion totalizes `0⁻¹ = 0` so `scaleCoord c 0 x = 0`; invertibility
results assume `s ≠ 0` or `0 < s`. -/
noncomputable def scaleCoord {d : ℕ} (c : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  s⁻¹ • (x - c)

/-- Definitional expansion of `scaleCoord`. -/
lemma scaleCoord_def {d : ℕ} (c : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) :
    scaleCoord c s x = s⁻¹ • (x - c) := by
  unfold scaleCoord; rfl

@[simp, grind =]
lemma scaleCoord_apply {d : ℕ} (c : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    scaleCoord c s x i = s⁻¹ * (x i - c i) := by
  unfold scaleCoord; rfl

/-- Coordinatewise division form `(x i - c i) / s` of `scaleCoord`. -/
lemma scaleCoord_apply_div {d : ℕ} (c : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    scaleCoord c s x i = (x i - c i) / s := by
  rw [scaleCoord_apply, div_eq_inv_mul]

/-- Inverse coordinate map `xbar ↦ c + s • xbar` on `Fin d → ℝ`, reconstructing physical
coordinates from centered scaled coordinates. -/
def unscaleCoord {d : ℕ} (c : Fin d → ℝ) (s : ℝ) (xbar : Fin d → ℝ) : Fin d → ℝ :=
  c + s • xbar

/-- Definitional expansion of `unscaleCoord`. -/
lemma unscaleCoord_def {d : ℕ} (c : Fin d → ℝ) (s : ℝ) (xbar : Fin d → ℝ) :
    unscaleCoord c s xbar = c + s • xbar := by
  unfold unscaleCoord; rfl

@[simp, grind =]
lemma unscaleCoord_apply {d : ℕ} (c : Fin d → ℝ) (s : ℝ) (xbar : Fin d → ℝ) (i : Fin d) :
    unscaleCoord c s xbar i = c i + s * xbar i := by
  unfold unscaleCoord; rfl

/-- Left-inverse identity `scaleCoord c s (unscaleCoord c s xbar) = xbar` for `s ≠ 0`. -/
@[simp, grind =]
theorem scaleCoord_unscaleCoord {d : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0)
    (xbar : Fin d → ℝ) :
    scaleCoord c s (unscaleCoord c s xbar) = xbar := by
  ext i
  simp [inv_mul_cancel_left₀ hs]

/-- Right-inverse identity `unscaleCoord c s (scaleCoord c s x) = x` for `s ≠ 0`. -/
@[simp, grind =]
theorem unscaleCoord_scaleCoord {d : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0)
    (x : Fin d → ℝ) :
    unscaleCoord c s (scaleCoord c s x) = x := by
  ext i
  simp [mul_inv_cancel_left₀ hs]

/-- For `s ≠ 0`, `scaleCoord c s` is a bijection on `Fin d → ℝ`. -/
theorem scaleCoord_bijective {d : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) :
    Function.Bijective (scaleCoord c s) :=
  ⟨Function.LeftInverse.injective (unscaleCoord_scaleCoord c hs),
    Function.RightInverse.surjective (scaleCoord_unscaleCoord c hs)⟩

/-- Coordinate scaling `scaleCoord c s` is `C^n` (including `n = ⊤`) on `Fin d → ℝ`. -/
theorem contDiff_scaleCoord {d : ℕ} (c : Fin d → ℝ) (s : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (scaleCoord c s) := by
  unfold scaleCoord
  exact (contDiff_id.sub contDiff_const).const_smul s⁻¹

/-- Inverse coordinate scaling `unscaleCoord c s` is `C^n` (including `n = ⊤`) on `Fin d → ℝ`. -/
theorem contDiff_unscaleCoord {d : ℕ} (c : Fin d → ℝ) (s : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (unscaleCoord c s) := by
  unfold unscaleCoord
  exact contDiff_const.add (contDiff_id.const_smul s)

/-- Centered coordinate rescaling `x ↦ s⁻¹ • (x - c)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  s⁻¹ • (x - c)

/-- Definitional expansion of `scaleCoordEuclid`. -/
lemma scaleCoordEuclid_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaleCoordEuclid c s x = s⁻¹ • (x - c) := by
  unfold scaleCoordEuclid; rfl

/-- Inverse coordinate map `xbar ↦ c + s • xbar` on `EuclideanSpace ℝ (Fin d)`. -/
def unscaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (xbar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  c + s • xbar

/-- Definitional expansion of `unscaleCoordEuclid`. -/
lemma unscaleCoordEuclid_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (xbar : EuclideanSpace ℝ (Fin d)) :
    unscaleCoordEuclid c s xbar = c + s • xbar := by
  unfold unscaleCoordEuclid; rfl

/-- Compatibility of `scaleCoordEuclid` with `scaleCoord` under `WithLp.ofLp`. -/
@[simp, grind =]
lemma ofLp_scaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (scaleCoordEuclid c s x).ofLp = scaleCoord c.ofLp s x.ofLp := by
  unfold scaleCoordEuclid scaleCoord; rfl

/-- Compatibility of `unscaleCoordEuclid` with `unscaleCoord` under `WithLp.ofLp`. -/
@[simp, grind =]
lemma ofLp_unscaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (xbar : EuclideanSpace ℝ (Fin d)) :
    (unscaleCoordEuclid c s xbar).ofLp = unscaleCoord c.ofLp s xbar.ofLp := by
  unfold unscaleCoordEuclid unscaleCoord; rfl

/-- Compatibility of `scaleCoord` with `scaleCoordEuclid` under `WithLp.toLp 2`. -/
@[simp, grind =]
lemma toLp_scaleCoord {d : ℕ} (c : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) :
    WithLp.toLp 2 (scaleCoord c s x) =
      scaleCoordEuclid (WithLp.toLp 2 c) s (WithLp.toLp 2 x) := by
  unfold scaleCoord scaleCoordEuclid; rfl

/-- Compatibility of `unscaleCoord` with `unscaleCoordEuclid` under `WithLp.toLp 2`. -/
@[simp, grind =]
lemma toLp_unscaleCoord {d : ℕ} (c : Fin d → ℝ) (s : ℝ) (xbar : Fin d → ℝ) :
    WithLp.toLp 2 (unscaleCoord c s xbar) =
      unscaleCoordEuclid (WithLp.toLp 2 c) s (WithLp.toLp 2 xbar) := by
  unfold unscaleCoord unscaleCoordEuclid; rfl

/-- Left-inverse identity `scaleCoordEuclid c s (unscaleCoordEuclid c s xbar) = xbar`
for `s ≠ 0`. -/
@[simp, grind =]
theorem scaleCoordEuclid_unscaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {s : ℝ}
    (hs : s ≠ 0) (xbar : EuclideanSpace ℝ (Fin d)) :
    scaleCoordEuclid c s (unscaleCoordEuclid c s xbar) = xbar := by
  ext i
  exact congrFun (scaleCoord_unscaleCoord c.ofLp hs xbar.ofLp) i

/-- Right-inverse identity `unscaleCoordEuclid c s (scaleCoordEuclid c s x) = x` for `s ≠ 0`. -/
@[simp, grind =]
theorem unscaleCoordEuclid_scaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {s : ℝ}
    (hs : s ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    unscaleCoordEuclid c s (scaleCoordEuclid c s x) = x := by
  ext i
  exact congrFun (unscaleCoord_scaleCoord c.ofLp hs x.ofLp) i

/-- For `s ≠ 0`, `scaleCoordEuclid c s` is a bijection on `EuclideanSpace ℝ (Fin d)`. -/
theorem scaleCoordEuclid_bijective {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≠ 0) :
    Function.Bijective (scaleCoordEuclid c s) :=
  ⟨Function.LeftInverse.injective (unscaleCoordEuclid_scaleCoordEuclid c hs),
    Function.RightInverse.surjective (scaleCoordEuclid_unscaleCoordEuclid c hs)⟩

/-- Euclidean coordinate scaling `scaleCoordEuclid c s` is `C^n` (including `n = ⊤`). -/
theorem contDiff_scaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (scaleCoordEuclid c s) := by
  unfold scaleCoordEuclid
  exact (contDiff_id.sub contDiff_const).const_smul s⁻¹

/-- Inverse Euclidean coordinate scaling `unscaleCoordEuclid c s` is `C^n` (including `n = ⊤`). -/
theorem contDiff_unscaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (unscaleCoordEuclid c s) := by
  unfold unscaleCoordEuclid
  exact contDiff_const.add (contDiff_id.const_smul s)

/-- Rescaled spatial domain `(Ω - c) / s`, defined as the image of `Ω` under
`scaleCoordEuclid c s`. -/
noncomputable def scaledDomain {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  scaleCoordEuclid c s '' Ω

/-- Definitional expansion of `scaledDomain`. -/
lemma scaledDomain_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    scaledDomain c s Ω = scaleCoordEuclid c s '' Ω := by
  unfold scaledDomain; rfl

/-- Pointwise membership characterization of `scaledDomain c s Ω` when `s ≠ 0`. -/
@[simp, grind =]
theorem mem_scaledDomain_iff {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≠ 0)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (xbar : EuclideanSpace ℝ (Fin d)) :
    xbar ∈ scaledDomain c s Ω ↔ unscaleCoordEuclid c s xbar ∈ Ω := by
  rw [scaledDomain_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [unscaleCoordEuclid_scaleCoordEuclid c hs]
  · intro hx
    exact ⟨unscaleCoordEuclid c s xbar, hx, scaleCoordEuclid_unscaleCoordEuclid c hs xbar⟩

/-- Factorization of `scaledDomain` as translation `(· - c) '' Ω` followed by dilation `s⁻¹ • ·`. -/
lemma scaledDomain_eq_smul_image_sub {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    scaledDomain c s Ω = s⁻¹ • ((fun x ↦ x - c) '' Ω) := by
  ext y
  simp [scaledDomain_def, scaleCoordEuclid_def, Set.mem_smul_set]

/-- Lebesgue measure scaling of `scaledDomain c s Ω` in `d` spatial dimensions for `0 < s`:
`volume (scaledDomain c s Ω) = ENNReal.ofReal ((s ^ d)⁻¹) * volume Ω`. -/
theorem volume_scaledDomain {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    volume (scaledDomain c s Ω) = ENNReal.ofReal ((s ^ d)⁻¹) * volume Ω := by
  rw [scaledDomain_eq_smul_image_sub,
    Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hs.le),
    finrank_euclideanSpace_fin, inv_pow]
  congr 1
  have hsub : (fun x : EuclideanSpace ℝ (Fin d) ↦ x - c) '' Ω = (fun x ↦ x + -c) '' Ω := by
    simp_rw [sub_eq_add_neg]
  rw [hsub, Set.image_add_right, neg_neg, measure_preimage_add_right]

end CoordinateScaling

/-! ### Gradient Chain Rule and Ginzburg–Landau Energy Change of Variables -/

section ScaledEnergy

/-- Euclidean gradient chain rule under centered coordinate scaling: if `ψ` is differentiable at
`scaleCoordEuclid c s x`, then
`∇ (fun y ↦ ψ (scaleCoordEuclid c s y)) x = s⁻¹ • ∇ ψ (scaleCoordEuclid c s x)`. -/
theorem gradient_comp_scaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : DifferentiableAt ℝ ψ (scaleCoordEuclid c s x)) :
    ∇ (fun y ↦ ψ (scaleCoordEuclid c s y)) x = s⁻¹ • ∇ ψ (scaleCoordEuclid c s x) := by
  have hscale :
      HasFDerivAt (scaleCoordEuclid c s)
        (s⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul s⁻¹
  have hcomp :
      HasFDerivAt (fun y ↦ ψ (scaleCoordEuclid c s y))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            (∇ ψ (scaleCoordEuclid c s x))).comp
          (s⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    hψ.hasGradientAt.hasFDerivAt.comp x hscale
  have hclm :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (∇ ψ (scaleCoordEuclid c s x))).comp
        (s⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (s⁻¹ • ∇ ψ (scaleCoordEuclid c s x)) := by
    ext w
    simp
  rw [hclm] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

/-- Squared Euclidean norm of the physical gradient of `y ↦ ψ (scaleCoordEuclid c s y)`:
`‖∇ (fun y ↦ ψ (scaleCoordEuclid c s y)) x‖ ^ 2 = ‖∇ ψ (scaleCoordEuclid c s x)‖ ^ 2 / s ^ 2`. -/
theorem norm_gradient_comp_scaleCoordEuclid_sq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : DifferentiableAt ℝ ψ (scaleCoordEuclid c s x)) :
    ‖∇ (fun y ↦ ψ (scaleCoordEuclid c s y)) x‖ ^ 2 =
      ‖∇ ψ (scaleCoordEuclid c s x)‖ ^ 2 / s ^ 2 := by
  rw [gradient_comp_scaleCoordEuclid c s x hψ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, div_eq_mul_inv, mul_comm]

/-- Continuum Ginzburg–Landau diffuse-interface energy
`∫ x in Ω, ((κ / 2) * ‖∇ φ x‖ ^ 2 + F (φ x))` on `Ω : Set (EuclideanSpace ℝ (Fin d))` with
gradient-energy coefficient `κ` and bulk potential `F : ℝ → ℝ`.
Follows standard Bochner integral conventions (`0` if the integrand is not integrable on `Ω`, and
`∇ φ x = 0` at points where `φ` is not differentiable). -/
noncomputable def ginzburgLandauEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (κ : ℝ) (F : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, ((κ / 2) * ‖∇ φ x‖ ^ 2 + F (φ x))

/-- Definitional expansion of `ginzburgLandauEnergy`. -/
lemma ginzburgLandauEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (κ : ℝ) (F : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ginzburgLandauEnergy Ω κ F φ = ∫ x in Ω, ((κ / 2) * ‖∇ φ x‖ ^ 2 + F (φ x)) := by
  unfold ginzburgLandauEnergy; rfl

/-- Change-of-variables helper on `EuclideanSpace ℝ (Fin d)` for `0 < s`: integrating
`g (scaleCoordEuclid c s x)` over `Ω` equals `s ^ d` times the integral of `g` over
`scaledDomain c s Ω`. -/
private lemma setIntegral_comp_scaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {s : ℝ}
    (hs : 0 < s) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in Ω, g (scaleCoordEuclid c s x)) =
      s ^ d * ∫ xbar in scaledDomain c s Ω, g xbar := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.subRight c
  have hmp : MeasurePreserving e volume volume := ⟨e.measurable, map_sub_right_eq_self volume c⟩
  have htrans :
      (∫ x in Ω, g (scaleCoordEuclid c s x)) =
        ∫ z in e '' Ω, g (s⁻¹ • z) :=
    (hmp.setIntegral_image_emb e.measurableEmbedding (fun z ↦ g (s⁻¹ • z)) Ω).symm
  rw [htrans, Measure.setIntegral_comp_smul_of_pos volume g (e '' Ω) (inv_pos.mpr hs),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul]
  have hset : s⁻¹ • (e '' Ω) = scaledDomain c s Ω := (scaledDomain_eq_smul_image_sub c s Ω).symm
  rw [hset]

/-- Change-of-variables identity for the $d$-dimensional Ginzburg–Landau energy on a measurable
domain `Ω` under $\phi(x) = \psi((x - c) / s)$ with $s > 0$:
$$\mathcal{F}(\phi) = s^d \int_{\bar{\Omega}}
  \left[\frac{\kappa}{2 s^2} \|\nabla_{\bar{x}} \psi(\bar{x})\|^2 + F(\psi(\bar{x}))\right]
  \mathrm{d}\bar{x}.$$ -/
theorem ginzburgLandauEnergy_comp_scaleCoordEuclid {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 < s) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (κ : ℝ) (F : ℝ → ℝ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ x ∈ Ω, DifferentiableAt ℝ ψ (scaleCoordEuclid c s x)) :
    ginzburgLandauEnergy Ω κ F (fun x ↦ ψ (scaleCoordEuclid c s x)) =
      s ^ d * ∫ xbar in scaledDomain c s Ω,
        ((κ / (2 * s ^ 2)) * ‖∇ ψ xbar‖ ^ 2 + F (ψ xbar)) := by
  rw [ginzburgLandauEnergy_def]
  have hcongr :
      EqOn (fun x ↦ (κ / 2) * ‖∇ (fun y ↦ ψ (scaleCoordEuclid c s y)) x‖ ^ 2 +
          F (ψ (scaleCoordEuclid c s x)))
        (fun x ↦ (κ / (2 * s ^ 2)) * ‖∇ ψ (scaleCoordEuclid c s x)‖ ^ 2 +
          F (ψ (scaleCoordEuclid c s x))) Ω := by
    intro x hx
    dsimp only
    rw [norm_gradient_comp_scaleCoordEuclid_sq c s x (hψ x hx)]
    ring
  rw [setIntegral_congr_fun hΩ hcongr]
  exact setIntegral_comp_scaleCoordEuclid c hs Ω
    (fun xbar ↦ (κ / (2 * s ^ 2)) * ‖∇ ψ xbar‖ ^ 2 + F (ψ xbar))

/-- Global-differentiability corollary for the Ginzburg–Landau scaled-energy identity: when
`Differentiable ℝ ψ` holds on all of `EuclideanSpace ℝ (Fin d)`, the identity holds for any subset
`Ω` without a measurability hypothesis on `Ω`. -/
theorem ginzburgLandauEnergy_comp_scaleCoordEuclid_of_differentiable {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (F : ℝ → ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Differentiable ℝ ψ) :
    ginzburgLandauEnergy Ω κ F (fun x ↦ ψ (scaleCoordEuclid c s x)) =
      s ^ d * ∫ xbar in scaledDomain c s Ω,
        ((κ / (2 * s ^ 2)) * ‖∇ ψ xbar‖ ^ 2 + F (ψ xbar)) := by
  rw [ginzburgLandauEnergy_def]
  have hfun :
      (fun x ↦ (κ / 2) * ‖∇ (fun y ↦ ψ (scaleCoordEuclid c s y)) x‖ ^ 2 +
          F (ψ (scaleCoordEuclid c s x))) =
      (fun x ↦ (κ / (2 * s ^ 2)) * ‖∇ ψ (scaleCoordEuclid c s x)‖ ^ 2 +
          F (ψ (scaleCoordEuclid c s x))) := by
    ext x
    rw [norm_gradient_comp_scaleCoordEuclid_sq c s x (hψ (scaleCoordEuclid c s x))]
    ring
  rw [hfun]
  exact setIntegral_comp_scaleCoordEuclid c hs Ω
    (fun xbar ↦ (κ / (2 * s ^ 2)) * ‖∇ ψ xbar‖ ^ 2 + F (ψ xbar))

/-- Unit-gradient normalization of the Ginzburg–Landau energy at the interface scale
$s = \sqrt{\kappa}$ for $\kappa > 0$: the transformed gradient term `(1 / 2) * ‖∇ ψ xbar‖ ^ 2`
acquires unit prefactor `1` on `(1 / 2) * ‖∇ ψ‖ ^ 2`. -/
theorem ginzburgLandauEnergy_comp_scaleCoordEuclid_sqrt {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {κ : ℝ} (hκ : 0 < κ) (F : ℝ → ℝ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Differentiable ℝ ψ) :
    ginzburgLandauEnergy Ω κ F (fun x ↦ ψ (scaleCoordEuclid c (Real.sqrt κ) x)) =
      (Real.sqrt κ) ^ d * ∫ xbar in scaledDomain c (Real.sqrt κ) Ω,
        ((1 / 2) * ‖∇ ψ xbar‖ ^ 2 + F (ψ xbar)) := by
  rw [ginzburgLandauEnergy_comp_scaleCoordEuclid_of_differentiable c (Real.sqrt_pos.mpr hκ) Ω κ F
    hψ]
  have hcoeff : κ / (2 * Real.sqrt κ ^ 2) = 1 / 2 := by
    rw [Real.sq_sqrt hκ.le]
    field_simp [hκ.ne']
  simp_rw [hcoeff]

end ScaledEnergy

end Papers.arxiv_2609_25489
