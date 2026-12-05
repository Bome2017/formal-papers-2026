module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Five-Dimensional Axisymmetric Geometry, Weighted Measure, and Divergence Formulas

Formalizes the geometric and analytic foundation for the 5D axisymmetric response family in
Rishad Shahmurov, *"Vorticity-Response Blowup in Axisymmetric Models"* (`arXiv:2604.09949`):

1. Canonical 5D axisymmetric coordinates `(r(x), z(x))` on `EuclideanSpace ℝ (Fin 5)`,
   axisymmetric lifts `lift5 f`, meridional partial derivatives, and exact bridges between
   5D Euclidean calculus (`∇`, `Δ`) and meridional calculus (`meridGradSq`, `lap5`).
2. The weighted meridional measure `d\mu_5 = r^3\,dr\,dz`, the 3-sphere surface measure
   `sphere3Vol`, exact 5D polar lift identities (`integrable_lift5_iff`,
   `integral_lift5_eq_sphere3Vol_mul_integral_mu5`), and scaling of `d\mu_5`.
3. Meridional and 5D integration-by-parts identities with respect to `d\mu_5`, including the
   divergence identity and symmetric Dirichlet form `∫ f Δ_5 f dμ_5 = -∫ |∇f|^2 dμ_5`.
4. Exact 3D and weighted 5D divergence formulas for the one-parameter velocity family
   `b_m[\Phi] = (-r\Phi_z, m\Phi + r\Phi_r)`, singling out `m = 2` (3D incompressible) and
   `m = 4` (5D-solenoidal).

## Main declarations

* `Papers.arxiv_2604_09949.Vec5`, `Papers.arxiv_2604_09949.axi5Radius`,
  `Papers.arxiv_2604_09949.lift5`, `Papers.arxiv_2604_09949.lap5`,
  `Papers.arxiv_2604_09949.meridGradSq`: 5D axisymmetric coordinates and meridional operators.
* `Papers.arxiv_2604_09949.norm_gradient_lift5_sq`,
  `Papers.arxiv_2604_09949.laplacian_lift5_eq`: pointwise gradient and Laplacian lift identities.
* `Papers.arxiv_2604_09949.mu5`, `Papers.arxiv_2604_09949.sphere3Vol`,
  `Papers.arxiv_2604_09949.l2Mu5NormSq`, `Papers.arxiv_2604_09949.gradMu5NormSq`,
  `Papers.arxiv_2604_09949.integrable_lift5_iff`,
  `Papers.arxiv_2604_09949.integral_lift5_eq_sphere3Vol_mul_integral_mu5`: weighted 5D measure
  and exact polar lift.
* `Papers.arxiv_2604_09949.integral_mu5_partialZ_mul`,
  `Papers.arxiv_2604_09949.integral_mu5_divMu5_mul`,
  `Papers.arxiv_2604_09949.integral_mu5_mul_lap5`: meridional integration by parts.
* `Papers.arxiv_2604_09949.responseVelR`, `Papers.arxiv_2604_09949.responseVelZ`,
  `Papers.arxiv_2604_09949.radialStretch`, `Papers.arxiv_2604_09949.div3D`,
  `Papers.arxiv_2604_09949.divMu5`, `Papers.arxiv_2604_09949.div3D_responseVel`,
  `Papers.arxiv_2604_09949.divMu5_responseVel`: divergence identities for `b_m[\Phi]`.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`).
* `(eq:bm)`, `(eq:U)` -- `responseVelR`, `responseVelZ`, `radialStretch`, `radialStretch_eq`.
* `prop:divergences` (`(eq:div3)--(eq:div5m)`) -- `div3D`, `divMu5`, `div3D_responseVel`,
  `divMu5_responseVel`, `div3D_responseVel_eq_zero_of_two`, `divMu5_responseVel_eq_zero_of_four`,
  `div3D_responseVel_eq_zero_iff`, `divMu5_responseVel_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

section Axisymmetric5DGeometry

/-- Five-dimensional Euclidean space `ℝ⁵` carrying axisymmetric lifts. -/
abbrev Vec5 : Type := EuclideanSpace ℝ (Fin 5)

/-- Four-dimensional transverse Euclidean space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional Euclidean space `ℝ³` for physical axisymmetric geometry. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- 5D axisymmetric radial coordinate `r(x) = \sqrt{x_0^2 + x_1^2 + x_2^2 + x_3^2}`. -/
def axi5Radius (x : Vec5) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

/-- 5D axial coordinate `z(x) = x_4`. -/
def axi5Z (x : Vec5) : ℝ := x 4

/-- Meridional coordinates `(r(x), z(x)) ∈ ℝ × ℝ` on `Vec5`. -/
def axi5Coords (x : Vec5) : ℝ × ℝ := (axi5Radius x, x 4)

/-- Axisymmetric lift `x ↦ f(r(x), z(x))` to `ℝ⁵`. -/
def lift5 (f : ℝ × ℝ → ℝ) (x : Vec5) : ℝ := f (axi5Coords x)

/-- Canonical embedding `(r, z) ↦ (r, 0, 0, 0, z)` into `ℝ⁵`. -/
def embed5 (p : ℝ × ℝ) : Vec5 := WithLp.toLp 2 ![p.1, 0, 0, 0, p.2]

/-- Meridional radial partial derivative `\partial_r f(r, z)`. -/
def partialR (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun r ↦ f (r, p.2)) p.1

/-- Meridional axial partial derivative `\partial_z f(r, z)`. -/
def partialZ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun z ↦ f (p.1, z)) p.2

/-- Second meridional radial partial derivative `\partial_{rr} f(r, z)`. -/
def partialRR (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialR (partialR f) p

/-- Mixed meridional partial derivative `\partial_{rz} f(r, z)`. -/
def partialRZ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialR (partialZ f) p

/-- Second meridional axial partial derivative `\partial_{zz} f(r, z)`. -/
def partialZZ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialZ (partialZ f) p

/-- Time partial derivative `\partial_t f(t, p)` of a time-first meridional field
`f : ℝ → ℝ × ℝ → ℝ`. -/
def timeDeriv2D (f : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ f s p) t

/-- 5D axisymmetric Laplacian
`\Delta_5 f = \partial_{rr} f + (3 / r) \partial_r f + \partial_{zz} f`. -/
def lap5 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRR f p + (3 / p.1) * partialR f p + partialZZ f p

/-- Squared meridional gradient `|\nabla f(r, z)|^2 = (\partial_r f)^2 + (\partial_z f)^2`. -/
def meridGradSq (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialR f p ^ 2 + partialZ f p ^ 2

/-- Projection from `ℝ⁵` onto the transverse `ℝ⁴` coordinates. -/
def proj4 : Vec5 →L[ℝ] Vec4 :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun i : Fin 4 ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i.castSucc).comp
        (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional formula for `axi5Radius`. -/
theorem axi5Radius_def (x : Vec5) :
    axi5Radius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by rfl

@[simp] theorem axi5Z_apply (x : Vec5) : axi5Z x = x 4 := by rfl

@[simp] theorem axi5Coords_apply (x : Vec5) : axi5Coords x = (axi5Radius x, x 4) := by rfl

@[simp] theorem lift5_apply (f : ℝ × ℝ → ℝ) (x : Vec5) : lift5 f x = f (axi5Coords x) := by rfl

/-- Definitional formula for `embed5`. -/
theorem embed5_def (p : ℝ × ℝ) : embed5 p = WithLp.toLp 2 ![p.1, 0, 0, 0, p.2] := by rfl

/-- Definitional formula for `partialR`. -/
theorem partialR_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialR f p = deriv (fun r ↦ f (r, p.2)) p.1 := by rfl

/-- Definitional formula for `partialZ`. -/
theorem partialZ_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ f p = deriv (fun z ↦ f (p.1, z)) p.2 := by rfl

/-- Definitional formula for `partialRR`. -/
theorem partialRR_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRR f p = partialR (partialR f) p := by rfl

/-- Definitional formula for `partialRZ`. -/
theorem partialRZ_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRZ f p = partialR (partialZ f) p := by rfl

/-- Definitional formula for `partialZZ`. -/
theorem partialZZ_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZZ f p = partialZ (partialZ f) p := by rfl

/-- Definitional formula for `timeDeriv2D`. -/
theorem timeDeriv2D_def (f : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    timeDeriv2D f t p = deriv (fun s ↦ f s p) t := by rfl

/-- Definitional formula for `lap5`. -/
theorem lap5_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lap5 f p = partialRR f p + (3 / p.1) * partialR f p + partialZZ f p := by rfl

/-- Definitional formula for `meridGradSq`. -/
theorem meridGradSq_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    meridGradSq f p = partialR f p ^ 2 + partialZ f p ^ 2 := by rfl

@[simp] theorem proj4_apply (x : Vec5) (i : Fin 4) : proj4 x i = x i.castSucc := by rfl

theorem axi5Radius_nonneg (x : Vec5) : 0 ≤ axi5Radius x := Real.sqrt_nonneg _

theorem axi5Radius_sq (x : Vec5) : axi5Radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem axi5Radius_sq_add_z_sq (x : Vec5) : axi5Radius x ^ 2 + x 4 ^ 2 = ‖x‖ ^ 2 := by
  rw [axi5Radius_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Embedding `(r, z) ↦ (r, 0, 0, 0, z)` is a right inverse of `axi5Coords` for `r ≥ 0`. -/
theorem axi5Coords_embed5 {p : ℝ × ℝ} (hp : 0 ≤ p.1) : axi5Coords (embed5 p) = p := by
  ext
  · simp [axi5Coords, axi5Radius, embed5, Real.sqrt_sq hp]
  · simp [axi5Coords, embed5]

theorem axi5Coords_smul {lam : ℝ} (hlam : 0 ≤ lam) (x : Vec5) :
    axi5Coords (lam • x) = (lam * axi5Radius x, lam * x 4) := by
  ext
  · simp only [axi5Coords, axi5Radius, PiLp.smul_apply, smul_eq_mul]
    rw [show (lam * x 0) ^ 2 + (lam * x 1) ^ 2 + (lam * x 2) ^ 2 + (lam * x 3) ^ 2 =
        lam ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]
  · simp [axi5Coords]

theorem norm_proj4_eq_axi5Radius (x : Vec5) : ‖proj4 x‖ = axi5Radius x := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, axi5Radius]
  congr 1
  simp only [proj4_apply, Real.norm_eq_abs, sq_abs]
  rfl

private def vec5Proj (i : Fin 5) : Vec5 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] private lemma vec5Proj_apply (i : Fin 5) (x : Vec5) : vec5Proj i x = x i := rfl

theorem continuous_axi5Radius : Continuous axi5Radius := by
  have h : axi5Radius = fun x : Vec5 ↦ ‖proj4 x‖ := funext fun x ↦ (norm_proj4_eq_axi5Radius x).symm
  rw [h]
  exact proj4.continuous.norm

theorem continuous_axi5Coords : Continuous axi5Coords :=
  continuous_axi5Radius.prodMk (vec5Proj 4).continuous

lemma contDiffAt_axi5Radius {x : Vec5} (hr : axi5Radius x ≠ 0) :
    ContDiffAt ℝ ⊤ axi5Radius x := by
  have hpos : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := fun h0 ↦
    hr (by rw [axi5Radius, h0, Real.sqrt_zero])
  have hsq : ContDiff ℝ ⊤ (fun y : Vec5 ↦ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) :=
    ((((vec5Proj 0).contDiff.pow 2).add ((vec5Proj 1).contDiff.pow 2)).add
      ((vec5Proj 2).contDiff.pow 2)).add ((vec5Proj 3).contDiff.pow 2)
  exact (Real.contDiffAt_sqrt hpos).comp x hsq.contDiffAt

lemma contDiffAt_axi5Coords {x : Vec5} (hr : axi5Radius x ≠ 0) :
    ContDiffAt ℝ ⊤ axi5Coords x :=
  (contDiffAt_axi5Radius hr).prodMk (vec5Proj 4).contDiff.contDiffAt

private lemma fderiv_axi5Radius_basis {x : Vec5} (hr : axi5Radius x ≠ 0) (i : Fin 5) :
    fderiv ℝ axi5Radius x (EuclideanSpace.basisFun (Fin 5) ℝ i) =
      if i = 4 then 0 else x i / axi5Radius x := by
  have hrpos : 0 < axi5Radius x := (axi5Radius_nonneg x).lt_of_ne' hr
  have hpos : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by
    linarith [axi5Radius_sq x, sq_pos_of_pos hrpos]
  have hp : ∀ k : Fin 5, HasFDerivAt (fun y : Vec5 ↦ y k) (vec5Proj k) x := fun k ↦
    (vec5Proj k).hasFDerivAt
  have hsq (k : Fin 5) : HasFDerivAt (fun y : Vec5 ↦ y k ^ 2) ((2 * x k) • vec5Proj k) x := by
    simpa [Function.comp_def, pow_one, mul_comm] using
      (hasDerivAt_pow 2 (x k)).comp_hasFDerivAt x (hp k)
  have hsum : HasFDerivAt (fun y : Vec5 ↦ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
      ((2 * x 0) • vec5Proj 0 + (2 * x 1) • vec5Proj 1 + (2 * x 2) • vec5Proj 2 +
        (2 * x 3) • vec5Proj 3) x :=
    (((hsq 0).add (hsq 1)).add (hsq 2)).add (hsq 3)
  have hsqrt : HasFDerivAt axi5Radius
      ((1 / (2 * axi5Radius x)) • ((2 * x 0) • vec5Proj 0 + (2 * x 1) • vec5Proj 1 +
        (2 * x 2) • vec5Proj 2 + (2 * x 3) • vec5Proj 3)) x :=
    (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt x hsum
  rw [hsqrt.fderiv]
  have hbi (k : Fin 5) : (EuclideanSpace.basisFun (Fin 5) ℝ i) k = if i = k then 1 else 0 := by
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  simp only [smul_apply, add_apply, vec5Proj_apply, smul_eq_mul, hbi]
  fin_cases i <;> simp; all_goals field_simp [hr]

private lemma fderiv_axi5Coords_basis {x : Vec5} (hr : axi5Radius x ≠ 0) (i : Fin 5) :
    fderiv ℝ axi5Coords x (EuclideanSpace.basisFun (Fin 5) ℝ i) =
      if i = 4 then (0, 1) else (x i / axi5Radius x, 0) := by
  have hr_at : DifferentiableAt ℝ axi5Radius x :=
    (contDiffAt_axi5Radius hr).differentiableAt (by simp)
  have hz_at : DifferentiableAt ℝ (vec5Proj 4) x := (vec5Proj 4).differentiableAt
  have hfd : fderiv ℝ axi5Coords x = (fderiv ℝ axi5Radius x).prod (fderiv ℝ (vec5Proj 4) x) :=
    (hr_at.hasFDerivAt.prodMk hz_at.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.prod_apply, fderiv_axi5Radius_basis hr i]
  have h4 : fderiv ℝ (vec5Proj 4) x (EuclideanSpace.basisFun (Fin 5) ℝ i) =
      if i = 4 then 1 else 0 := by
    rw [(vec5Proj 4).fderiv]
    fin_cases i <;> simp [vec5Proj_apply, EuclideanSpace.basisFun_apply]
  rw [h4]
  split_ifs <;> rfl

private lemma partialR_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialR f p = fderiv ℝ f p (1, 0) := by
  have h := (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).hasDerivAt
  simpa [partialR, Function.comp_def] using h.deriv

private lemma partialZ_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialZ f p = fderiv ℝ f p (0, 1) := by
  have h := (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt
  simpa [partialZ, Function.comp_def] using h.deriv

private lemma partialRR_eq_fderiv2 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    partialRR f p = fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0) := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : HasDerivAt (fun r ↦ fderiv ℝ f (r, p.2) (1, 0))
      (fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0)) p.1 := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
      hf1.hasFDerivAt).comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    simpa [Function.comp_def] using h1.hasDerivAt
  have hev : (fun r ↦ partialR f (r, p.2)) =ᶠ[𝓝 p.1] fun r ↦ fderiv ℝ f (r, p.2) (1, 0) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))] with r hr
    exact partialR_eq_fderiv (hr.differentiableAt (by norm_num))
  rw [partialRR, partialR, hev.deriv_eq, hclm.deriv]

private lemma partialZZ_eq_fderiv2 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    partialZZ f p = fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1) := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : HasDerivAt (fun z ↦ fderiv ℝ f (p.1, z) (0, 1))
      (fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1)) p.2 := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
      hf1.hasFDerivAt).comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    simpa [Function.comp_def] using h1.hasDerivAt
  have hev : (fun z ↦ partialZ f (p.1, z)) =ᶠ[𝓝 p.2] fun z ↦ fderiv ℝ f (p.1, z) (0, 1) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))] with z hz
    exact partialZ_eq_fderiv (hz.differentiableAt (by norm_num))
  rw [partialZZ, partialZ, hev.deriv_eq, hclm.deriv]

private lemma hasDerivAt_partialZ_left {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun r ↦ partialZ f (r, p.2))
      (fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1)) p.1 := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : HasDerivAt (fun r ↦ fderiv ℝ f (r, p.2) (0, 1))
      (fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1)) p.1 := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
      hf1.hasFDerivAt).comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    simpa [Function.comp_def] using h1.hasDerivAt
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
    (hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))] with r hr
  exact partialZ_eq_fderiv (hr.differentiableAt (by norm_num))

private lemma hasDerivAt_partialR_right {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun z ↦ partialR f (p.1, z))
      (fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0)) p.2 := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : HasDerivAt (fun z ↦ fderiv ℝ f (p.1, z) (1, 0))
      (fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0)) p.2 := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
      hf1.hasFDerivAt).comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    simpa [Function.comp_def] using h1.hasDerivAt
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
    (hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))] with z hz
  exact partialR_eq_fderiv (hz.differentiableAt (by norm_num))

/-- Symmetry of mixed meridional partial derivatives for `C²` functions:
`\partial_r \partial_z f = \partial_z \partial_r f`. -/
theorem partialRZ_eq_partialZ_partialR {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    partialRZ f p = partialZ (partialR f) p := by
  rw [partialRZ, partialR, partialZ, (hasDerivAt_partialZ_left hf).deriv,
    (hasDerivAt_partialR_right hf).deriv]
  exact hf.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- **Squared gradient norm of a 5D axisymmetric lift**: off the symmetry axis `r = 0`,
`\|\nabla (f \circ \mathrm{axi5Coords})\|^2 = (\partial_r f)^2 + (\partial_z f)^2`. -/
theorem norm_gradient_lift5_sq {f : ℝ × ℝ → ℝ} {x : Vec5} (hr : axi5Radius x ≠ 0)
    (hf : DifferentiableAt ℝ f (axi5Coords x)) :
    ‖∇ (lift5 f) x‖ ^ 2 = meridGradSq f (axi5Coords x) := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have hc_at : DifferentiableAt ℝ axi5Coords x :=
    (contDiffAt_axi5Coords hr).differentiableAt (by simp)
  have hnorm_sq : ‖∇ (lift5 f) x‖ ^ 2 =
      ∑ i : Fin 5, (fderiv ℝ (lift5 f) x (b i)) ^ 2 := by
    rw [← b.sum_sq_inner_left (∇ (lift5 f) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left]
  rw [hnorm_sq]
  have hcomp (i : Fin 5) : fderiv ℝ (lift5 f) x (b i) =
      if i = 4 then partialZ f (axi5Coords x)
      else (x i / axi5Radius x) * partialR f (axi5Coords x) := by
    change fderiv ℝ (f ∘ axi5Coords) x (b i) = _
    rw [fderiv_comp x hf hc_at, ContinuousLinearMap.comp_apply]
    dsimp only [b]
    rw [fderiv_axi5Coords_basis hr i]
    split_ifs with hi
    · exact (partialZ_eq_fderiv hf).symm
    · have hp : (x i / axi5Radius x, (0 : ℝ)) =
          (x i / axi5Radius x) • ((1 : ℝ), (0 : ℝ)) := by
        ext <;> simp
      rw [hp, map_smul, smul_eq_mul, partialR_eq_fderiv hf]
  simp_rw [hcomp, Fin.sum_univ_five]
  simp only [Fin.reduceEq, ↓reduceIte]
  have hsq : axi5Radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := axi5Radius_sq x
  rw [meridGradSq]
  field_simp [hr]
  rw [← hsq]
  ring

/-- **5D Axisymmetric Laplacian identity**: for `f` twice differentiable at `(axi5Radius x, x 4)`
off the symmetry axis `axi5Radius x ≠ 0`, `\Delta_{\mathbb{R}^5} (lift5 f) x =
(\partial_{rr} f + \frac{3}{r} \partial_r f + \partial_{zz} f)(r, z)`. -/
theorem laplacian_lift5_eq {f : ℝ × ℝ → ℝ} {x : Vec5} (hr : axi5Radius x ≠ 0)
    (hf : ContDiffAt ℝ 2 f (axi5Coords x)) :
    Δ (lift5 f) x = lap5 f (axi5Coords x) := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have hne : ∀ᶠ y in 𝓝 x, axi5Radius y ≠ 0 := continuous_axi5Radius.continuousAt.eventually_ne hr
  have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (axi5Coords y) :=
    continuous_axi5Coords.continuousAt.eventually
      (hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))
  have hcd_lift : ContDiffAt ℝ 2 (lift5 f) x :=
    hf.comp x ((contDiffAt_axi5Coords hr).of_le le_top)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (lift5 f)) x :=
    (hcd_lift.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_diff]
  have hdir_ev (i : Fin 5) : (fun y ↦ fderiv ℝ (lift5 f) y (b i)) =ᶠ[𝓝 x] fun y ↦
      if i = 4 then partialZ f (axi5Coords y)
      else (y i / axi5Radius y) * partialR f (axi5Coords y) := by
    filter_upwards [hne, hf_ev] with y hyr hyf
    have hcy : DifferentiableAt ℝ axi5Coords y :=
      (contDiffAt_axi5Coords hyr).differentiableAt (by simp)
    have hfy1 : DifferentiableAt ℝ f (axi5Coords y) := hyf.differentiableAt (by norm_num)
    change fderiv ℝ (f ∘ axi5Coords) y (b i) = _
    rw [fderiv_comp y hfy1 hcy, ContinuousLinearMap.comp_apply]
    dsimp only [b]
    rw [fderiv_axi5Coords_basis hyr i]
    split_ifs with _hi
    · exact (partialZ_eq_fderiv hfy1).symm
    · have hp : (y i / axi5Radius y, (0 : ℝ)) =
          (y i / axi5Radius y) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hp, map_smul, smul_eq_mul, partialR_eq_fderiv hfy1]
  have hf1_at : DifferentiableAt ℝ (fderiv ℝ f) (axi5Coords x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpZ_at : HasFDerivAt (partialZ f)
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) (axi5Coords x))) (axi5Coords x) := by
    have hclm : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ f) (axi5Coords x))) (axi5Coords x) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (axi5Coords x)
        hf1_at.hasFDerivAt
    refine hclm.congr_of_eventuallyEq ?_
    filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with p hp
    exact partialZ_eq_fderiv (hp.differentiableAt (by norm_num))
  have hpR_at : HasFDerivAt (partialR f)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) (axi5Coords x))) (axi5Coords x) := by
    have hclm : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ f) (axi5Coords x))) (axi5Coords x) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (axi5Coords x)
        hf1_at.hasFDerivAt
    refine hclm.congr_of_eventuallyEq ?_
    filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with p hp
    exact partialR_eq_fderiv (hp.differentiableAt (by norm_num))
  have hc_at : HasFDerivAt axi5Coords (fderiv ℝ axi5Coords x) x :=
    ((contDiffAt_axi5Coords hr).differentiableAt (by simp)).hasFDerivAt
  have hr_at : HasFDerivAt axi5Radius (fderiv ℝ axi5Radius x) x :=
    ((contDiffAt_axi5Radius hr).differentiableAt (by simp)).hasFDerivAt
  have hterm4 : fderiv ℝ (fun y ↦ fderiv ℝ (lift5 f) y (b 4)) x (b 4) =
      partialZZ f (axi5Coords x) := by
    have hcomp := hpZ_at.comp x hc_at
    have hev : (fun y ↦ fderiv ℝ (lift5 f) y (b 4)) =ᶠ[𝓝 x] fun y ↦ partialZ f (axi5Coords y) := by
      filter_upwards [hdir_ev 4] with y hy; simpa using hy
    rw [hev.fderiv_eq]
    change fderiv ℝ (partialZ f ∘ axi5Coords) x (b 4) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
    dsimp only [b]
    rw [fderiv_axi5Coords_basis hr 4]
    simp only [↓reduceIte]
    exact (partialZZ_eq_fderiv2 hf).symm
  have htermi (i : Fin 5) (hi : i ≠ 4) :
      fderiv ℝ (fun y ↦ fderiv ℝ (lift5 f) y (b i)) x (b i) =
        ((axi5Radius x ^ 2 - x i ^ 2) / axi5Radius x ^ 3) * partialR f (axi5Coords x) +
          (x i ^ 2 / axi5Radius x ^ 2) * partialRR f (axi5Coords x) := by
    have hr_inv : HasFDerivAt (fun y ↦ (axi5Radius y)⁻¹)
        (-(axi5Radius x ^ 2)⁻¹ • fderiv ℝ axi5Radius x) x :=
      (hasDerivAt_inv hr).comp_hasFDerivAt x hr_at
    have hq_at : HasFDerivAt (fun y ↦ y i / axi5Radius y)
        ((1 / axi5Radius x ^ 2) • (axi5Radius x • vec5Proj i -
          x i • fderiv ℝ axi5Radius x)) x := by
      have hmul := (vec5Proj i).hasFDerivAt.mul hr_inv
      convert hmul using 1
      · ext y; simp [div_eq_mul_inv]
      · ext v
        simp only [vec5Proj_apply, smul_apply, sub_apply, add_apply, smul_eq_mul]
        field_simp [hr]
        ring
    have hprod := hq_at.mul (hpR_at.comp x hc_at)
    have hev : (fun y ↦ fderiv ℝ (lift5 f) y (b i)) =ᶠ[𝓝 x]
        fun y ↦ (y i / axi5Radius y) * partialR f (axi5Coords y) := by
      filter_upwards [hdir_ev i] with y hy; rwa [ite_eq_right (fun h ↦ absurd h hi)] at hy
    rw [hev.fderiv_eq]
    change fderiv ℝ ((fun y ↦ y i / axi5Radius y) * (partialR f ∘ axi5Coords)) x (b i) = _
    rw [hprod.fderiv]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, Function.comp_apply, vec5Proj_apply, smul_eq_mul]
    dsimp only [b]
    rw [fderiv_axi5Radius_basis hr i, fderiv_axi5Coords_basis hr i,
      ite_eq_right (fun h ↦ absurd h hi), ite_eq_right (fun h ↦ absurd h hi)]
    have hbi : (EuclideanSpace.basisFun (Fin 5) ℝ i) i = 1 := by
      simp [EuclideanSpace.basisFun_apply]
    have hp : (x i / axi5Radius x, (0 : ℝ)) =
        (x i / axi5Radius x) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hbi, hp, map_smul, smul_apply, smul_eq_mul, ← partialRR_eq_fderiv2 hf]
    field_simp [hr]
    ring
  rw [Fin.sum_univ_five,
    htermi 0 (by decide), htermi 1 (by decide), htermi 2 (by decide), htermi 3 (by decide), hterm4,
    lap5, axi5Coords_apply]
  have hsq : axi5Radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := axi5Radius_sq x
  field_simp [hr]
  linear_combination (partialR f (axi5Radius x, x 4) -
    axi5Radius x * partialRR f (axi5Radius x, x 4)) * hsq

end Axisymmetric5DGeometry

section WeightedMeasureAndPolarLift

/-- Radial weighted measure `r^3 \, dr` on `(0, \infty)`. -/
def mu5Radial : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (r ^ 3))

/-- Weighted 5D meridional measure `d\mu_5 = r^3 \, dr \, dz` on `(0, \infty) \times \mathbb{R}`. -/
def mu5 : Measure (ℝ × ℝ) :=
  mu5Radial.prod volume

/-- Surface area of the unit 3-sphere `S^3 \subset \mathbb{R}^4`. -/
def sphere3Vol : ℝ := (volume : Measure Vec4).toSphere.real univ

/-- Squared weighted `L^2(d\mu_5)` norm `\|f\|_{L^2(d\mu_5)}^2 = \int f^2 \, d\mu_5`. -/
def l2Mu5NormSq (f : ℝ × ℝ → ℝ) : ℝ := ∫ p, f p ^ 2 ∂mu5

/-- Squared weighted `H^1` seminorm `\|\nabla f\|_{L^2(d\mu_5)}^2 = \int |\nabla f|^2 \, d\mu_5`. -/
def gradMu5NormSq (f : ℝ × ℝ → ℝ) : ℝ := ∫ p, meridGradSq f p ∂mu5

/-- Definitional formula for `mu5Radial`. -/
theorem mu5Radial_def :
    mu5Radial = (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (r ^ 3)) := by
  rfl

/-- Definitional formula for `mu5`. -/
theorem mu5_def : mu5 = mu5Radial.prod volume := by rfl

/-- Definitional formula for `sphere3Vol`. -/
theorem sphere3Vol_def : sphere3Vol = (volume : Measure Vec4).toSphere.real univ := by rfl

/-- Definitional formula for `l2Mu5NormSq`. -/
theorem l2Mu5NormSq_def (f : ℝ × ℝ → ℝ) : l2Mu5NormSq f = ∫ p, f p ^ 2 ∂mu5 := by rfl

/-- Definitional formula for `gradMu5NormSq`. -/
theorem gradMu5NormSq_def (f : ℝ × ℝ → ℝ) :
    gradMu5NormSq f = ∫ p, meridGradSq f p ∂mu5 := by rfl

theorem sphere3Vol_pos : 0 < sphere3Vol := by
  rw [sphere3Vol, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hball : 0 < (volume : Measure Vec4).real (ball (0 : Vec4) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  positivity

private lemma sigmaFinite_mu5Radial : SigmaFinite mu5Radial := by
  rw [mu5Radial]
  exact SigmaFinite.withDensity_ofReal (fun r : ℝ ↦ r ^ 3)

private lemma measurePreserving_coe_volumeIoiPow_mu5Radial :
    MeasurePreserving (Subtype.val : Ioi (0 : ℝ) → ℝ) (Measure.volumeIoiPow 3) mu5Radial := by
  refine ⟨measurable_subtype_coe, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs, Measure.volumeIoiPow,
    withDensity_apply _ (measurable_subtype_coe hs),
    mu5Radial, withDensity_apply _ hs]
  rw [← lintegral_indicator (measurable_subtype_coe hs),
    ← lintegral_indicator hs]
  have hcomp : ∀ r : Ioi (0 : ℝ),
      (Subtype.val ⁻¹' s).indicator (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ 3)) r =
        s.indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ 3)) (r : ℝ) := fun _ ↦ rfl
  simp_rw [hcomp]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun t : ℝ ↦ s.indicator (fun u : ℝ ↦ ENNReal.ofReal (u ^ 3)) t)

private def vec5SplitL2 : Vec5 ≃ₗᵢ[ℝ] WithLp 2 (Vec4 × ℝ) where
  toFun x := WithLp.toLp 2 (proj4 x, x 4)
  invFun p := WithLp.toLp 2 ![(WithLp.ofLp p).1 0, (WithLp.ofLp p).1 1,
    (WithLp.ofLp p).1 2, (WithLp.ofLp p).1 3, (WithLp.ofLp p).2]
  map_add' x y := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext i; simp
    · simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext i; simp
    · simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext i; fin_cases i <;> simp
    · simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (proj4 x, x 4)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (proj4 x, x 4)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖proj4 x‖ ^ 2 + ‖x 4‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_proj4_eq_axi5Radius, Real.norm_eq_abs, sq_abs, axi5Radius_sq_add_z_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (proj4 x, x 4)), norm_nonneg x]

private def splitVec5Equiv : Vec5 ≃ᵐ Vec4 × ℝ :=
  vec5SplitL2.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Vec4 × ℝ)).symm

private lemma splitVec5Equiv_apply (x : Vec5) : splitVec5Equiv x = (proj4 x, x 4) := rfl

private lemma measurePreserving_splitVec5Equiv :
    MeasurePreserving splitVec5Equiv volume (volume.prod volume) := by
  have h1 : MeasurePreserving vec5SplitL2.toMeasurableEquiv volume volume :=
    vec5SplitL2.measurePreserving
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Vec4 × ℝ)).symm volume volume :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Vec4 ℝ
  simpa [splitVec5Equiv, Measure.volume_eq_prod] using h1.trans h2

/-- The symmetry axis `{x ∈ ℝ⁵ | r(x) = 0}` has zero 5D Lebesgue measure. -/
theorem measure_axi5Radius_eq_zero : volume {x : Vec5 | axi5Radius x = 0} = 0 := by
  have hset : {x : Vec5 | axi5Radius x = 0} =
      splitVec5Equiv ⁻¹' (({0} : Set Vec4) ×ˢ (univ : Set ℝ)) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true,
      splitVec5Equiv_apply, ← norm_proj4_eq_axi5Radius, norm_eq_zero]
  rw [hset, measurePreserving_splitVec5Equiv.measure_preimage
    ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, measure_singleton, zero_mul]

/-- Almost every point in `ℝ⁵` lies off the symmetry axis `r = 0`. -/
theorem ae_axi5Radius_pos : ∀ᵐ x : Vec5, 0 < axi5Radius x := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp measure_axi5Radius_eq_zero] with x hx
  exact (axi5Radius_nonneg x).lt_of_ne' hx

/-- Almost every point with respect to `mu5Radial` has strictly positive radius. -/
theorem ae_mu5Radial_pos : ∀ᵐ r : ℝ ∂mu5Radial, 0 < r := by
  rw [mu5Radial, ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr _
  exact hr

/-- Almost every point `(r, z)` with respect to `d\mu_5` has strictly positive radius `r > 0`. -/
theorem ae_mu5_fst_pos : ∀ᵐ p : ℝ × ℝ ∂mu5, 0 < p.1 := by
  have : SigmaFinite mu5Radial := sigmaFinite_mu5Radial
  rw [mu5]
  exact Measure.quasiMeasurePreserving_fst.ae ae_mu5Radial_pos

theorem integral_mu5Radial_eq (φ : ℝ → ℝ) :
    ∫ r, φ r ∂mu5Radial = ∫ r in Ioi (0 : ℝ), r ^ 3 * φ r := by
  simp only [mu5Radial, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le 3), smul_eq_mul]

theorem integrable_mu5Radial_iff (φ : ℝ → ℝ) :
    Integrable φ mu5Radial ↔ IntegrableOn (fun r ↦ r ^ 3 * φ r) (Ioi (0 : ℝ)) := by
  simp only [mu5Radial, ENNReal.ofReal]
  rw [integrable_withDensity_iff_integrable_smul₀ (by fun_prop)]
  refine integrableOn_congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le 3), smul_eq_mul]

private lemma sigmaFinite_comap_compl_zero :
    SigmaFinite ((volume : Measure Vec4).comap (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4)) := by
  let e := (homeomorphUnitSphereProd Vec4).toMeasurableEquiv
  have hpol : MeasurePreserving e
      ((volume : Measure Vec4).comap Subtype.val)
      ((volume : Measure Vec4).toSphere.prod (Measure.volumeIoiPow 3)) := by
    simpa [e, finrank_euclideanSpace_fin] using
      (volume : Measure Vec4).measurePreserving_homeomorphUnitSphereProd
  refine ⟨⟨⟨fun n ↦ e ⁻¹' spanningSets
      ((volume : Measure Vec4).toSphere.prod (Measure.volumeIoiPow 3)) n,
    fun _ ↦ trivial,
    fun n ↦ by
      rw [hpol.measure_preimage (measurableSet_spanningSets _ n).nullMeasurableSet]
      exact measure_spanningSets_lt_top _ n,
    by
      rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]⟩⟩⟩

private def polarVec4ProdEquiv :
    ({0}ᶜ : Set Vec4) × ℝ ≃ᵐ sphere (0 : Vec4) 1 × (Ioi (0 : ℝ) × ℝ) :=
  ((homeomorphUnitSphereProd Vec4).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)).trans
    MeasurableEquiv.prodAssoc

private lemma measurePreserving_polarVec4ProdEquiv :
    MeasurePreserving polarVec4ProdEquiv
      ((volume.comap (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4)).prod volume)
      ((volume : Measure Vec4).toSphere.prod ((Measure.volumeIoiPow 3).prod volume)) := by
  have : SigmaFinite ((volume : Measure Vec4).comap (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4)) :=
    sigmaFinite_comap_compl_zero
  have hpol : MeasurePreserving (homeomorphUnitSphereProd Vec4)
      (volume.comap (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4))
      ((volume : Measure Vec4).toSphere.prod (Measure.volumeIoiPow 3)) := by
    simpa [finrank_euclideanSpace_fin] using
      (volume : Measure Vec4).measurePreserving_homeomorphUnitSphereProd
  have h1 := hpol.prod (MeasurePreserving.id (volume : Measure ℝ))
  have h2 := MeasureTheory.measurePreserving_prodAssoc
    (volume : Measure Vec4).toSphere (Measure.volumeIoiPow 3) (volume : Measure ℝ)
  exact h1.trans h2

private lemma integrable_lift5_iff_and_integral (f : ℝ × ℝ → ℝ) :
    (Integrable (lift5 f) volume ↔ Integrable f mu5) ∧
      ∫ x : Vec5, lift5 f x = sphere3Vol * ∫ p : ℝ × ℝ, f p ∂mu5 := by
  have : SigmaFinite mu5Radial := sigmaFinite_mu5Radial
  have : SigmaFinite ((volume : Measure Vec4).comap (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4)) :=
    sigmaFinite_comap_compl_zero
  let g : Vec4 × ℝ → ℝ := fun q ↦ f (‖q.1‖, q.2)
  have hlift : lift5 f = g ∘ splitVec5Equiv := by
    ext x
    simp [lift5, axi5Coords, g, splitVec5Equiv_apply, norm_proj4_eq_axi5Radius]
  have hsplit_int : Integrable (lift5 f) volume ↔ Integrable g (volume.prod volume) := by
    rw [hlift]
    exact measurePreserving_splitVec5Equiv.integrable_comp_emb splitVec5Equiv.measurableEmbedding
  have hsplit_eq : ∫ x : Vec5, lift5 f x = ∫ q : Vec4 × ℝ, g q ∂(volume.prod volume) := by
    rw [hlift]
    exact measurePreserving_splitVec5Equiv.integral_comp splitVec5Equiv.measurableEmbedding g
  let embC : ({0}ᶜ : Set Vec4) × ℝ → Vec4 × ℝ := fun q ↦ (q.1.1, q.2)
  have hembC : MeasurableEmbedding embC :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).prodMap
      MeasurableEmbedding.id
  have hcompl_mp : MeasurePreserving embC
      ((volume.comap (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4)).prod volume)
      (volume.prod volume) := by
    have hc : MeasurePreserving (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4)
        (volume.comap Subtype.val) (volume : Measure Vec4) := by
      refine ⟨measurable_subtype_coe, ?_⟩
      rw [map_comap_subtype_coe (measurableSet_singleton _).compl, restrict_compl_singleton]
    exact hc.prod (MeasurePreserving.id volume)
  have hcompl_int : Integrable g (volume.prod volume) ↔
      Integrable (g ∘ embC)
        ((volume.comap (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4)).prod volume) :=
    (hcompl_mp.integrable_comp_emb hembC).symm
  have hcompl_eq : ∫ q : Vec4 × ℝ, g q ∂(volume.prod volume) =
      ∫ q, g (embC q) ∂((volume.comap (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4)).prod volume) :=
    (hcompl_mp.integral_comp hembC g).symm
  let h : sphere (0 : Vec4) 1 × (Ioi (0 : ℝ) × ℝ) → ℝ := fun p ↦ f (p.2.1.1, p.2.2)
  have hcomp_pol : g ∘ embC = h ∘ polarVec4ProdEquiv := by
    ext ⟨y, z⟩
    have hy : ‖(y : Vec4)‖ = (homeomorphUnitSphereProd Vec4 y).2.1 := by
      have hrec := TauCeti.homeomorphUnitSphereProd_snd_smul_fst y
      have hpos : (0 : ℝ) ≤ (homeomorphUnitSphereProd Vec4 y).2.1 :=
        le_of_lt (homeomorphUnitSphereProd Vec4 y).2.2
      calc ‖(y : Vec4)‖
          = ‖((homeomorphUnitSphereProd Vec4 y).2 : ℝ) •
              ((homeomorphUnitSphereProd Vec4 y).1 : Vec4)‖ := by rw [hrec]
        _ = (homeomorphUnitSphereProd Vec4 y).2.1 := by
            rw [norm_smul, Real.norm_of_nonneg hpos,
              norm_eq_of_mem_sphere (homeomorphUnitSphereProd Vec4 y).1, mul_one]
    change f (‖(y : Vec4)‖, z) = f ((homeomorphUnitSphereProd Vec4 y).2.1, z)
    rw [hy]
  have hpol_int : Integrable (g ∘ embC)
        ((volume.comap (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4)).prod volume) ↔
      Integrable h
        ((volume : Measure Vec4).toSphere.prod ((Measure.volumeIoiPow 3).prod volume)) := by
    rw [hcomp_pol]
    exact measurePreserving_polarVec4ProdEquiv.integrable_comp_emb
      polarVec4ProdEquiv.measurableEmbedding
  have hpol_eq :
      ∫ q, g (embC q) ∂((volume.comap (Subtype.val : ({0}ᶜ : Set Vec4) → Vec4)).prod volume) =
        ∫ p, h p
          ∂((volume : Measure Vec4).toSphere.prod ((Measure.volumeIoiPow 3).prod volume)) := by
    have heq : (fun q ↦ g (embC q)) = h ∘ polarVec4ProdEquiv := hcomp_pol
    rw [heq]
    exact measurePreserving_polarVec4ProdEquiv.integral_comp
      polarVec4ProdEquiv.measurableEmbedding h
  let embM : Ioi (0 : ℝ) × ℝ → ℝ × ℝ := fun p ↦ (p.1.1, p.2)
  have hembM : MeasurableEmbedding embM :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id
  have hmu5_mp : MeasurePreserving embM ((Measure.volumeIoiPow 3).prod volume) mu5 :=
    measurePreserving_coe_volumeIoiPow_mu5Radial.prod (MeasurePreserving.id volume)
  have hmu5_int : Integrable (f ∘ embM) ((Measure.volumeIoiPow 3).prod volume) ↔
      Integrable f mu5 :=
    hmu5_mp.integrable_comp_emb hembM
  have hmu5_eq : ∫ p, f (embM p) ∂((Measure.volumeIoiPow 3).prod volume) = ∫ p, f p ∂mu5 :=
    hmu5_mp.integral_comp hembM f
  have hne : (volume : Measure Vec4).toSphere univ ≠ 0 := by
    intro h0
    have hs := sphere3Vol_pos
    rw [sphere3Vol, Measure.real, h0, ENNReal.toReal_zero] at hs
    exact lt_irrefl 0 hs
  have hprod_int :
      Integrable h
        ((volume : Measure Vec4).toSphere.prod ((Measure.volumeIoiPow 3).prod volume)) ↔
      Integrable (f ∘ embM) ((Measure.volumeIoiPow 3).prod volume) := by
    constructor
    · intro hh
      have hae := hh.prod_right_ae
      have hne_ae : ((volume : Measure Vec4).toSphere : Measure (sphere (0 : Vec4) 1)) ≠ 0 := by
        intro h0
        exact hne (by simp [h0])
      have : (ae (volume : Measure Vec4).toSphere).NeBot := ae_neBot.mpr hne_ae
      obtain ⟨_, hu⟩ := hae.exists
      exact hu
    · intro hfM
      have h1 : Integrable (fun _ : sphere (0 : Vec4) 1 ↦ (1 : ℝ))
          (volume : Measure Vec4).toSphere := integrable_const 1
      simpa [h, embM] using h1.mul_prod hfM
  have hiff : Integrable (lift5 f) volume ↔ Integrable f mu5 :=
    hsplit_int.trans <| hcompl_int.trans <| hpol_int.trans <| hprod_int.trans hmu5_int
  refine ⟨hiff, ?_⟩
  by_cases hf : Integrable f mu5
  · have hh : Integrable h
        ((volume : Measure Vec4).toSphere.prod ((Measure.volumeIoiPow 3).prod volume)) :=
      hprod_int.mpr (hmu5_int.mpr hf)
    rw [hsplit_eq, hcompl_eq, hpol_eq, integral_prod _ hh]
    simp only [h]
    rw [integral_const, smul_eq_mul, ← sphere3Vol_def, ← hmu5_eq]
  · have hnf : ¬ Integrable (lift5 f) volume := fun hl ↦ hf (hiff.mp hl)
    rw [integral_undef hnf, integral_undef hf, mul_zero]

/-- An axisymmetric lift `lift5 f` is Lebesgue-integrable on `ℝ⁵` if and only if `f` is
integrable with respect to `d\mu_5 = r^3 \, dr \, dz`. -/
theorem integrable_lift5_iff (f : ℝ × ℝ → ℝ) :
    Integrable (lift5 f) volume ↔ Integrable f mu5 :=
  (integrable_lift5_iff_and_integral f).1

/-- Exact 5D polar lift integral identity:
`\int_{\mathbb{R}^5} f(r(x), z(x)) \, dx = |S^3| \int f(r, z) \, d\mu_5`. -/
theorem integral_lift5_eq_sphere3Vol_mul_integral_mu5 (f : ℝ × ℝ → ℝ) :
    ∫ x : Vec5, lift5 f x = sphere3Vol * ∫ p : ℝ × ℝ, f p ∂mu5 :=
  (integrable_lift5_iff_and_integral f).2

/-- Squared `L^2(\mathbb{R}^5)` norm of an axisymmetric lift in terms of `l2Mu5NormSq`. -/
theorem integral_lift5_sq_eq (f : ℝ × ℝ → ℝ) :
    ∫ x : Vec5, lift5 f x ^ 2 = sphere3Vol * l2Mu5NormSq f := by
  rw [l2Mu5NormSq]
  exact integral_lift5_eq_sphere3Vol_mul_integral_mu5 (fun p ↦ f p ^ 2)

/-- Squared `H^1(\mathbb{R}^5)` seminorm of an axisymmetric lift in terms of `gradMu5NormSq`. -/
theorem integral_norm_gradient_lift5_sq_eq {f : ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ f p) :
    ∫ x : Vec5, ‖∇ (lift5 f) x‖ ^ 2 = sphere3Vol * gradMu5NormSq f := by
  have hae : (fun x : Vec5 ↦ ‖∇ (lift5 f) x‖ ^ 2) =ᵐ[volume] lift5 (meridGradSq f) := by
    filter_upwards [ae_axi5Radius_pos] with x hx
    rw [lift5_apply]
    exact norm_gradient_lift5_sq hx.ne' (hf (axi5Coords x) hx)
  rw [integral_congr_ae hae, gradMu5NormSq]
  exact integral_lift5_eq_sphere3Vol_mul_integral_mu5 (meridGradSq f)

/-- Scaling of the weighted meridional integral under `(r, z) ↦ (\lambda r, \lambda z)`:
`\int f(\lambda r, \lambda z) \, d\mu_5 = \lambda^{-5} \int f(r, z) \, d\mu_5`. -/
theorem integral_mu5_comp_scale {lam : ℝ} (hlam : 0 < lam) (f : ℝ × ℝ → ℝ) :
    ∫ p : ℝ × ℝ, f (lam * p.1, lam * p.2) ∂mu5 = (lam ^ 5)⁻¹ * ∫ p : ℝ × ℝ, f p ∂mu5 := by
  have hlift : lift5 (fun p ↦ f (lam * p.1, lam * p.2)) = fun x : Vec5 ↦ lift5 f (lam • x) := by
    ext x
    rw [lift5_apply, lift5_apply, axi5Coords_smul hlam.le x, axi5Coords_apply]
  have h5 : ∫ x : Vec5, lift5 f (lam • x) = (lam ^ 5)⁻¹ * ∫ x : Vec5, lift5 f x := by
    rw [Measure.integral_comp_smul volume (lift5 f) lam, finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hlam 5)), smul_eq_mul]
  have h1 := integral_lift5_eq_sphere3Vol_mul_integral_mu5 (fun p ↦ f (lam * p.1, lam * p.2))
  have h2 := integral_lift5_eq_sphere3Vol_mul_integral_mu5 f
  rw [hlift, h5, h2] at h1
  have hs : sphere3Vol ≠ 0 := sphere3Vol_pos.ne'
  apply mul_left_cancel₀ hs
  linarith

end WeightedMeasureAndPolarLift

section MeridionalDivergenceAndIBP

/-- Physical 3D axisymmetric divergence
`\mathrm{div}_{3D}(u^r, u^z) = \partial_r u^r + (1/r) u^r + \partial_z u^z`. -/
def div3D (uR uZ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialR uR p + (1 / p.1) * uR p + partialZ uZ p

/-- Weighted 5D meridional divergence
`\mathrm{div}_{\mu_5}(u^r, u^z) = \partial_r u^r + (3/r) u^r + \partial_z u^z`. -/
def divMu5 (uR uZ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialR uR p + (3 / p.1) * uR p + partialZ uZ p

/-- Definitional formula for `div3D`. -/
theorem div3D_def (uR uZ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    div3D uR uZ p = partialR uR p + (1 / p.1) * uR p + partialZ uZ p := by rfl

/-- Definitional formula for `divMu5`. -/
theorem divMu5_def (uR uZ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    divMu5 uR uZ p = partialR uR p + (3 / p.1) * uR p + partialZ uZ p := by rfl

/-- Axial integration by parts with respect to `d\mu_5`:
`\int (\partial_z g) h \, d\mu_5 = -\int g (\partial_z h) \, d\mu_5`. -/
theorem integral_mu5_partialZ_mul {g h : ℝ × ℝ → ℝ}
    (hg : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ g (r, z')) z)
    (hh : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ h (r, z')) z)
    (h1 : Integrable (fun p ↦ partialZ g p * h p) mu5)
    (h2 : Integrable (fun p ↦ g p * partialZ h p) mu5)
    (hbot : ∀ r > 0, Tendsto (fun z ↦ g (r, z) * h (r, z)) atBot (𝓝 0))
    (htop : ∀ r > 0, Tendsto (fun z ↦ g (r, z) * h (r, z)) atTop (𝓝 0)) :
    ∫ p, partialZ g p * h p ∂mu5 = -∫ p, g p * partialZ h p ∂mu5 := by
  have : SigmaFinite mu5Radial := sigmaFinite_mu5Radial
  rw [mu5, integral_prod _ h1, integral_prod _ h2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_mu5Radial_pos, h1.prod_right_ae, h2.prod_right_ae] with r hr hr1 hr2
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (u := fun z ↦ g (r, z)) (v := fun z ↦ h (r, z))
    (u' := fun z ↦ partialZ g (r, z)) (v' := fun z ↦ partialZ h (r, z))
    (fun z _ ↦ (hg r hr z).hasDerivAt)
    (fun z _ ↦ (hh r hr z).hasDerivAt)
    hr2 hr1 (hbot r hr) (htop r hr)
  linarith

/-- Radial integration by parts with weight `r^3` on `(0, \infty) \times \mathbb{R}`:
`\int u^r (\partial_r h) \, d\mu_5 = -\int (\partial_r u^r + (3/r) u^r) h \, d\mu_5`. -/
theorem integral_mu5_radial_mul {uR h : ℝ × ℝ → ℝ}
    (huR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ uR (r', z)) r)
    (hh : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ h (r', z)) r)
    (h1 : Integrable (fun p ↦ uR p * partialR h p) mu5)
    (h2 : Integrable (fun p ↦ (partialR uR p + (3 / p.1) * uR p) * h p) mu5)
    (hzero : ∀ z, Tendsto (fun r ↦ r ^ 3 * uR (r, z) * h (r, z)) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ z, Tendsto (fun r ↦ r ^ 3 * uR (r, z) * h (r, z)) atTop (𝓝 0)) :
    ∫ p, uR p * partialR h p ∂mu5 =
      -∫ p, (partialR uR p + (3 / p.1) * uR p) * h p ∂mu5 := by
  have : SigmaFinite mu5Radial := sigmaFinite_mu5Radial
  rw [mu5, integral_prod_symm _ h1, integral_prod_symm _ h2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_left_ae, h2.prod_left_ae] with z hz1 hz2
  rw [integral_mu5Radial_eq, integral_mu5Radial_eq]
  have hz1' : IntegrableOn (fun r ↦ (r ^ 3 * uR (r, z)) * partialR h (r, z)) (Ioi (0 : ℝ)) := by
    have hi := (integrable_mu5Radial_iff _).mp hz1
    simpa [mul_assoc] using hi
  have hz2' : IntegrableOn
      (fun r ↦ (r ^ 3 * (partialR uR (r, z) + (3 / r) * uR (r, z))) * h (r, z)) (Ioi (0 : ℝ)) := by
    have hi := (integrable_mu5Radial_iff _).mp hz2
    simpa [mul_assoc] using hi
  have hderiv_u : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun r' ↦ r' ^ 3 * uR (r', z))
        (r ^ 3 * (partialR uR (r, z) + (3 / r) * uR (r, z))) r := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hmul := (hasDerivAt_pow 3 r).mul (huR z r hr).hasDerivAt
    convert hmul using 1
    rw [partialR]
    field_simp [hr0]
    ring
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun r ↦ r ^ 3 * uR (r, z)) (v := fun r ↦ h (r, z))
    (u' := fun r ↦ r ^ 3 * (partialR uR (r, z) + (3 / r) * uR (r, z)))
    (v' := fun r ↦ partialR h (r, z))
    hderiv_u (fun r hr ↦ (hh z r hr).hasDerivAt) hz1' hz2' (hzero z) (htop z)
  have heq1 : ∫ r in Ioi (0 : ℝ), r ^ 3 * (uR (r, z) * partialR h (r, z)) =
      ∫ r in Ioi (0 : ℝ), (r ^ 3 * uR (r, z)) * partialR h (r, z) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
  have heq2 : ∫ r in Ioi (0 : ℝ), r ^ 3 * ((partialR uR (r, z) + (3 / r) * uR (r, z)) * h (r, z)) =
      ∫ r in Ioi (0 : ℝ),
        (r ^ 3 * (partialR uR (r, z) + (3 / r) * uR (r, z))) * h (r, z) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
  rw [heq1, heq2, hibp]
  ring

/-- Weighted 5D divergence integration by parts:
`\int (u^r \partial_r h + u^z \partial_z h) \, d\mu_5 = -\int (\mathrm{div}_{\mu_5} u) h \, d\mu_5`
for smooth decaying meridional fields. -/
theorem integral_mu5_divMu5_mul {uR uZ h : ℝ × ℝ → ℝ}
    (huR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ uR (r', z)) r)
    (huZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ uZ (r, z')) z)
    (hhR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ h (r', z)) r)
    (hhZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ h (r, z')) z)
    (h1R : Integrable (fun p ↦ uR p * partialR h p) mu5)
    (h2R : Integrable (fun p ↦ (partialR uR p + (3 / p.1) * uR p) * h p) mu5)
    (h1Z : Integrable (fun p ↦ uZ p * partialZ h p) mu5)
    (h2Z : Integrable (fun p ↦ partialZ uZ p * h p) mu5)
    (hzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * uR (r, z) * h (r, z)) (𝓝[>] 0) (𝓝 0))
    (htopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * uR (r, z) * h (r, z)) atTop (𝓝 0))
    (hbotZ : ∀ r > 0, Tendsto (fun z ↦ uZ (r, z) * h (r, z)) atBot (𝓝 0))
    (htopZ : ∀ r > 0, Tendsto (fun z ↦ uZ (r, z) * h (r, z)) atTop (𝓝 0)) :
    ∫ p, (uR p * partialR h p + uZ p * partialZ h p) ∂mu5 =
      -∫ p, divMu5 uR uZ p * h p ∂mu5 := by
  have hrad := integral_mu5_radial_mul huR hhR h1R h2R hzeroR htopR
  have hax := integral_mu5_partialZ_mul huZ hhZ h2Z h1Z hbotZ htopZ
  have hdiv_eq : (fun p ↦ divMu5 uR uZ p * h p) =
      fun p ↦ (partialR uR p + (3 / p.1) * uR p) * h p + partialZ uZ p * h p := by
    ext p
    rw [divMu5]
    ring
  rw [integral_add h1R h1Z, hdiv_eq, integral_add h2R h2Z]
  linarith

/-- Symmetric 5D Dirichlet integration by parts:
`\int f \Delta_5 g \, d\mu_5 = -\int (\partial_r f \partial_r g + \partial_z f \partial_z g)`
with respect to `d\mu_5`. -/
theorem integral_mu5_mul_lap5 {f g : ℝ × ℝ → ℝ}
    (hgR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ partialR g (r', z)) r)
    (hgZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ partialZ g (r, z')) z)
    (hfR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ f (r', z)) r)
    (hfZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ f (r, z')) z)
    (h1R : Integrable (fun p ↦ partialR g p * partialR f p) mu5)
    (h2R : Integrable (fun p ↦ (partialRR g p + (3 / p.1) * partialR g p) * f p) mu5)
    (h1Z : Integrable (fun p ↦ partialZ g p * partialZ f p) mu5)
    (h2Z : Integrable (fun p ↦ partialZZ g p * f p) mu5)
    (hzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR g (r, z) * f (r, z)) (𝓝[>] 0) (𝓝 0))
    (htopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR g (r, z) * f (r, z)) atTop (𝓝 0))
    (hbotZ : ∀ r > 0, Tendsto (fun z ↦ partialZ g (r, z) * f (r, z)) atBot (𝓝 0))
    (htopZ : ∀ r > 0, Tendsto (fun z ↦ partialZ g (r, z) * f (r, z)) atTop (𝓝 0)) :
    ∫ p, f p * lap5 g p ∂mu5 =
      -∫ p, (partialR f p * partialR g p + partialZ f p * partialZ g p) ∂mu5 := by
  have hdiv := integral_mu5_divMu5_mul (uR := partialR g) (uZ := partialZ g) (h := f)
    hgR hgZ hfR hfZ h1R h2R h1Z h2Z hzeroR htopR hbotZ htopZ
  have hlhs : (fun p ↦ f p * lap5 g p) = fun p ↦ divMu5 (partialR g) (partialZ g) p * f p := by
    ext p
    rw [lap5, divMu5, partialRR, partialZZ, mul_comm]
  have hrhs : (fun p ↦ partialR f p * partialR g p + partialZ f p * partialZ g p) =
      fun p ↦ partialR g p * partialR f p + partialZ g p * partialZ f p := by
    ext p
    ring
  rw [hlhs, hrhs]
  linarith

/-- Self-pairing with the 5D Laplacian equals minus the squared meridional gradient norm:
`\int f \Delta_5 f \, d\mu_5 = -\|\nabla f\|_{L^2(d\mu_5)}^2`. -/
theorem integral_mu5_self_mul_lap5 {f : ℝ × ℝ → ℝ}
    (hfR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ f (r', z)) r)
    (hfZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ f (r, z')) z)
    (hfRR : ∀ z, ∀ r > 0, DifferentiableAt ℝ (fun r' ↦ partialR f (r', z)) r)
    (hfZZ : ∀ r > 0, ∀ z, DifferentiableAt ℝ (fun z' ↦ partialZ f (r, z')) z)
    (h1R : Integrable (fun p ↦ partialR f p ^ 2) mu5)
    (h2R : Integrable (fun p ↦ (partialRR f p + (3 / p.1) * partialR f p) * f p) mu5)
    (h1Z : Integrable (fun p ↦ partialZ f p ^ 2) mu5)
    (h2Z : Integrable (fun p ↦ partialZZ f p * f p) mu5)
    (hzeroR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR f (r, z) * f (r, z)) (𝓝[>] 0) (𝓝 0))
    (htopR : ∀ z, Tendsto (fun r ↦ r ^ 3 * partialR f (r, z) * f (r, z)) atTop (𝓝 0))
    (hbotZ : ∀ r > 0, Tendsto (fun z ↦ partialZ f (r, z) * f (r, z)) atBot (𝓝 0))
    (htopZ : ∀ r > 0, Tendsto (fun z ↦ partialZ f (r, z) * f (r, z)) atTop (𝓝 0)) :
    ∫ p, f p * lap5 f p ∂mu5 = -gradMu5NormSq f := by
  have h1R' : Integrable (fun p ↦ partialR f p * partialR f p) mu5 := by
    simpa [sq] using h1R
  have h1Z' : Integrable (fun p ↦ partialZ f p * partialZ f p) mu5 := by
    simpa [sq] using h1Z
  rw [integral_mu5_mul_lap5 hfRR hfZZ hfR hfZ h1R' h2R h1Z' h2Z hzeroR htopR hbotZ htopZ,
    gradMu5NormSq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  rw [meridGradSq]
  ring

end MeridionalDivergenceAndIBP

section ResponseVelocityDivergences

/-- Radial component `u^r = -r \Phi_z` of the response velocity field `b_m[\Phi]`. -/
def responseVelR (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -p.1 * partialZ Φ p

/-- Axial component `u^z = m \Phi + r \Phi_r` of the response velocity field `b_m[\Phi]`. -/
def responseVelZ (m : ℝ) (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := m * Φ p + p.1 * partialR Φ p

/-- Radial stretching factor `U = u^r / r`. -/
def radialStretch (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := responseVelR Φ p / p.1

@[simp] theorem responseVelR_apply (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    responseVelR Φ p = -p.1 * partialZ Φ p := by rfl

@[simp] theorem responseVelZ_apply (m : ℝ) (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    responseVelZ m Φ p = m * Φ p + p.1 * partialR Φ p := by rfl

/-- Definitional formula for `radialStretch`. -/
theorem radialStretch_def (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    radialStretch Φ p = responseVelR Φ p / p.1 := by rfl

/-- Off the axis `r = 0`, the radial stretching factor equals `-\Phi_z`, independently of `m`. -/
theorem radialStretch_eq {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hr : p.1 ≠ 0) :
    radialStretch Φ p = -partialZ Φ p := by
  rw [radialStretch, responseVelR]
  field_simp [hr]

/-- Radial partial derivative of `u^r = -r \Phi_z`:
`\partial_r u^r = -\Phi_z - r \Phi_{rz}`. -/
theorem partialR_responseVelR {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hΦ : ContDiffAt ℝ 2 Φ p) :
    partialR (responseVelR Φ) p = -partialZ Φ p - p.1 * partialRZ Φ p := by
  have hd : HasDerivAt (fun r ↦ partialZ Φ (r, p.2)) (partialRZ Φ p) p.1 := by
    have h1 := hasDerivAt_partialZ_left hΦ
    rwa [show fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1) = partialRZ Φ p by
      rw [partialRZ, partialR, h1.deriv]] at h1
  have hmul : HasDerivAt (fun r ↦ -r * partialZ Φ (r, p.2))
      ((-1) * partialZ Φ p + (-p.1) * partialRZ Φ p) p.1 :=
    (hasDerivAt_id p.1).neg.mul hd
  rw [partialR]
  have hfun : (fun r ↦ responseVelR Φ (r, p.2)) = fun r ↦ -r * partialZ Φ (r, p.2) := rfl
  rw [hfun, hmul.deriv]
  ring

/-- Axial partial derivative of `u^z = m \Phi + r \Phi_r`:
`\partial_z u^z = m \Phi_z + r \Phi_{rz}`. -/
theorem partialZ_responseVelZ {m : ℝ} {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hΦ : ContDiffAt ℝ 2 Φ p) :
    partialZ (responseVelZ m Φ) p = m * partialZ Φ p + p.1 * partialRZ Φ p := by
  have hΦz : HasDerivAt (fun z ↦ Φ (p.1, z)) (partialZ Φ p) p.2 := by
    have hd : DifferentiableAt ℝ (fun z ↦ Φ (p.1, z)) p.2 :=
      ((hΦ.differentiableAt (by norm_num)).comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt)
    exact hd.hasDerivAt
  have hΦrz : HasDerivAt (fun z ↦ partialR Φ (p.1, z)) (partialRZ Φ p) p.2 := by
    have h1 := hasDerivAt_partialR_right hΦ
    have hsym : fderiv ℝ (fderiv ℝ Φ) p (0, 1) (1, 0) = partialRZ Φ p := by
      rw [partialRZ_eq_partialZ_partialR hΦ, partialZ, h1.deriv]
    rwa [hsym] at h1
  have hcomb : HasDerivAt (fun z ↦ m * Φ (p.1, z) + p.1 * partialR Φ (p.1, z))
      (m * partialZ Φ p + p.1 * partialRZ Φ p) p.2 :=
    (hΦz.const_mul m).add (hΦrz.const_mul p.1)
  rw [partialZ]
  have hfun : (fun z ↦ responseVelZ m Φ (p.1, z)) =
      fun z ↦ m * Φ (p.1, z) + p.1 * partialR Φ (p.1, z) := rfl
  rw [hfun, hcomb.deriv]

/-- Physical 3D divergence of `b_m[\Phi]`: `\mathrm{div}_{3D} b_m[\Phi] = (m - 2) \Phi_z`. -/
theorem div3D_responseVel {m : ℝ} {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hr : p.1 ≠ 0) :
    div3D (responseVelR Φ) (responseVelZ m Φ) p = (m - 2) * partialZ Φ p := by
  rw [div3D, partialR_responseVelR hΦ, partialZ_responseVelZ hΦ, responseVelR]
  field_simp [hr]
  ring

/-- Weighted 5D divergence of `b_m[\Phi]`:
`\mathrm{div}_{\mu_5} b_m[\Phi] = (m - 4) \Phi_z`. -/
theorem divMu5_responseVel {m : ℝ} {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hr : p.1 ≠ 0) :
    divMu5 (responseVelR Φ) (responseVelZ m Φ) p = (m - 4) * partialZ Φ p := by
  rw [divMu5, partialR_responseVelR hΦ, partialZ_responseVelZ hΦ, responseVelR]
  field_simp [hr]
  ring

/-- The physical velocity recovery `m = 2` is 3D incompressible. -/
theorem div3D_responseVel_eq_zero_of_two {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hr : p.1 ≠ 0) :
    div3D (responseVelR Φ) (responseVelZ 2 Φ) p = 0 := by
  rw [div3D_responseVel hΦ hr]
  ring

/-- The weighted 5D recovery `m = 4` is solenoidal with respect to `d\mu_5`. -/
theorem divMu5_responseVel_eq_zero_of_four {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hr : p.1 ≠ 0) :
    divMu5 (responseVelR Φ) (responseVelZ 4 Φ) p = 0 := by
  rw [divMu5_responseVel hΦ hr]
  ring

/-- Where `\Phi_z \neq 0`, `b_m[\Phi]` is 3D divergence-free if and only if `m = 2`. -/
theorem div3D_responseVel_eq_zero_iff {m : ℝ} {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hr : p.1 ≠ 0) (hz : partialZ Φ p ≠ 0) :
    div3D (responseVelR Φ) (responseVelZ m Φ) p = 0 ↔ m = 2 := by
  rw [div3D_responseVel hΦ hr, mul_eq_zero, or_iff_left hz, sub_eq_zero]

/-- Where `\Phi_z \neq 0`, `b_m[\Phi]` is `d\mu_5`-solenoidal if and only if `m = 4`. -/
theorem divMu5_responseVel_eq_zero_iff {m : ℝ} {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hr : p.1 ≠ 0) (hz : partialZ Φ p ≠ 0) :
    divMu5 (responseVelR Φ) (responseVelZ m Φ) p = 0 ↔ m = 4 := by
  rw [divMu5_responseVel hΦ hr, mul_eq_zero, or_iff_left hz, sub_eq_zero]

end ResponseVelocityDivergences

end Papers.arxiv_2604_09949

end
