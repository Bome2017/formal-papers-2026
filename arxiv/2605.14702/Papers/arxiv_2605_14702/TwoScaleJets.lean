module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_14702.CosseratModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multiple-Scale Calculus and Asymptotic Jet Expansions for Planar Cosserat Rods

This module formalizes the two-scale asymptotic calculus and perturbation jet expansions for the
dimensionless planar Cosserat rod model of `Papers.arxiv_2605_14702.CosseratModel` under
standard Lean axioms: fast and slow time-scale restriction, the diagonal multiple-scale chain rule,
nonlinear two-scale strains and velocities, pointwise two-scale balance and follower-force
residuals, and exact trigonometric-polynomial jet expansions through cubic order
$\mathcal{O}(\varepsilon^3)$.

## Main declarations

- `Papers.arxiv_2605_14702.TwoScaleField`, `Papers.arxiv_2605_14702.restrictTwoScale`,
  `Papers.arxiv_2605_14702.twoScaleDt`, `Papers.arxiv_2605_14702.hasDerivAt_restrictTwoScale`:
  space-fast-time-slow-time rod fields and the diagonal chain rule
  $\partial_t \mathcal{A}(u, t, \varepsilon^2 t) = (\partial_\tau + \varepsilon^2 \partial_T)
  \mathcal{A}$.
- `Papers.arxiv_2605_14702.twoScaleH1`, `Papers.arxiv_2605_14702.twoScaleH2`,
  `Papers.arxiv_2605_14702.twoScalePi`, `Papers.arxiv_2605_14702.twoScaleV1`,
  `Papers.arxiv_2605_14702.twoScaleV2`, `Papers.arxiv_2605_14702.twoScaleOmega`:
  exact nonlinear two-scale strains and velocities.
- `Papers.arxiv_2605_14702.pertX`, `Papers.arxiv_2605_14702.pertY`,
  `Papers.arxiv_2605_14702.pertTheta`, `Papers.arxiv_2605_14702.jet1`,
  `Papers.arxiv_2605_14702.jet2`, `Papers.arxiv_2605_14702.jet3`:
  cubic perturbation ansatz and genuine-calculus asymptotic jet extractors, together with the
  exact expansions `jet1_twoScale*`, `jet2_twoScale*`, and `jet3_twoScale*`.
- `Papers.arxiv_2605_14702.twoScaleBalance1`, `Papers.arxiv_2605_14702.twoScaleBalance2`,
  `Papers.arxiv_2605_14702.twoScaleBalance3`,
  `Papers.arxiv_2605_14702.twoScaleFollowerResidual1`,
  `Papers.arxiv_2605_14702.twoScaleFollowerResidual2`,
  `Papers.arxiv_2605_14702.twoScaleFollowerResidual3`:
  pointwise dimensionless two-scale balance and follower-force residuals.

## Source correspondence

- Appendix A: fast/slow time scales, chain rule, and
  perturbative strain and velocity expansions through $\mathcal{O}(\varepsilon^3)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Two-Scale Fields, Chain Rule, and Nonlinear Strains/Velocities -/

/-- Space-fast-time-slow-time rod field $(u, \tau, T) \mapsto \mathcal{A}(u, \tau, T)$. -/
abbrev TwoScaleField := ℝ → ℝ → ℝ → ℝ

/-- Restriction of $\mathcal{A}(u, \tau, T)$ to the physical diagonal $\tau = t$,
$T = \varepsilon^2 t$. -/
def restrictTwoScale (ε : ℝ) (A : TwoScaleField) (u t : ℝ) : ℝ := A u t (ε ^ 2 * t)
theorem restrictTwoScale_def (ε : ℝ) (A : TwoScaleField) (u t : ℝ) :
    restrictTwoScale ε A u t = A u t (ε ^ 2 * t) := by unfold restrictTwoScale; rfl
@[simp, grind =] theorem restrictTwoScale_apply (ε : ℝ) (A : TwoScaleField) (u t : ℝ) :
    restrictTwoScale ε A u t = A u t (ε ^ 2 * t) := restrictTwoScale_def ε A u t

/-- Two-scale time derivative operator $(\partial_\tau + \varepsilon^2 \partial_T)\mathcal{A}$. -/
noncomputable def twoScaleDt (ε : ℝ) (A : TwoScaleField) (u τ T : ℝ) : ℝ :=
  deriv (fun s ↦ A u s T) τ + ε ^ 2 * deriv (fun S ↦ A u τ S) T
theorem twoScaleDt_def (ε : ℝ) (A : TwoScaleField) (u τ T : ℝ) :
    twoScaleDt ε A u τ T = deriv (fun s ↦ A u s T) τ + ε ^ 2 * deriv (fun S ↦ A u τ S) T := by
  unfold twoScaleDt; rfl
@[simp, grind =] theorem twoScaleDt_apply (ε : ℝ) (A : TwoScaleField) (u τ T : ℝ) :
    twoScaleDt ε A u τ T = deriv (fun s ↦ A u s T) τ + ε ^ 2 * deriv (fun S ↦ A u τ S) T :=
  twoScaleDt_def ε A u τ T

/-- Exact two-scale chain rule along the physical diagonal $(t, \varepsilon^2 t)$:
$\partial_t (\mathcal{A}(u, t, \varepsilon^2 t)) = \partial_\tau \mathcal{A} + \varepsilon^2
\partial_T \mathcal{A}$. -/
theorem hasDerivAt_restrictTwoScale (ε : ℝ) (A : TwoScaleField) (u t : ℝ)
    (hA : DifferentiableAt ℝ (Function.uncurry (A u)) (t, ε ^ 2 * t)) :
    HasDerivAt (fun s ↦ restrictTwoScale ε A u s)
      (deriv (fun τ ↦ A u τ (ε ^ 2 * t)) t + ε ^ 2 * deriv (fun T ↦ A u t T) (ε ^ 2 * t)) t := by
  let L := fderiv ℝ (Function.uncurry (A u)) (t, ε ^ 2 * t)
  have hf : HasFDerivAt (Function.uncurry (A u)) L (t, ε ^ 2 * t) := hA.hasFDerivAt
  have hg1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hg2 : HasDerivAt (fun s : ℝ ↦ ε ^ 2 * s) (ε ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (ε ^ 2)
  have hcomp : HasDerivAt (fun s ↦ restrictTwoScale ε A u s) (L (1, ε ^ 2)) t := by
    change HasDerivAt (Function.uncurry (A u) ∘ fun s ↦ (s, ε ^ 2 * s)) (L (1, ε ^ 2)) t
    exact hf.comp_hasDerivAt t (hg1.prodMk hg2)
  have hd1 : HasDerivAt (fun τ ↦ A u τ (ε ^ 2 * t)) (L (1, 0)) t := by
    change HasDerivAt (Function.uncurry (A u) ∘ fun τ ↦ (τ, ε ^ 2 * t)) (L (1, 0)) t
    exact hf.comp_hasDerivAt t (hg1.prodMk (hasDerivAt_const t (ε ^ 2 * t)))
  have hd2 : HasDerivAt (fun T ↦ A u t T) (L (0, 1)) (ε ^ 2 * t) := by
    change HasDerivAt (Function.uncurry (A u) ∘ fun T ↦ (t, T)) (L (0, 1)) (ε ^ 2 * t)
    exact hf.comp_hasDerivAt (ε ^ 2 * t)
      ((hasDerivAt_const (ε ^ 2 * t) t).prodMk (hasDerivAt_id _))
  have hlin : L (1, ε ^ 2) = L (1, 0) + ε ^ 2 * L (0, 1) := by
    have hp : ((1 : ℝ), ε ^ 2) = (1, 0) + ε ^ 2 • (0, 1) := by ext <;> simp
    rw [hp, map_add, map_smul, smul_eq_mul]
  rw [hd1.deriv, hd2.deriv, ← hlin]; exact hcomp

/-- Exact two-scale nonlinear longitudinal strain $h_1(u, \tau, T)$. -/
noncomputable def twoScaleH1 (x y θ : TwoScaleField) (u τ T : ℝ) : ℝ :=
  Real.cos (θ u τ T) * deriv (fun s ↦ x s τ T) u + Real.sin (θ u τ T) * deriv (fun s ↦ y s τ T) u
theorem twoScaleH1_def (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleH1 x y θ u τ T = Real.cos (θ u τ T) * deriv (fun s ↦ x s τ T) u +
      Real.sin (θ u τ T) * deriv (fun s ↦ y s τ T) u := by unfold twoScaleH1; rfl
@[simp, grind =] theorem twoScaleH1_apply (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleH1 x y θ u τ T = Real.cos (θ u τ T) * deriv (fun s ↦ x s τ T) u +
      Real.sin (θ u τ T) * deriv (fun s ↦ y s τ T) u := twoScaleH1_def x y θ u τ T

/-- Exact two-scale nonlinear shear strain $h_2(u, \tau, T)$. -/
noncomputable def twoScaleH2 (x y θ : TwoScaleField) (u τ T : ℝ) : ℝ :=
  -Real.sin (θ u τ T) * deriv (fun s ↦ x s τ T) u + Real.cos (θ u τ T) * deriv (fun s ↦ y s τ T) u
theorem twoScaleH2_def (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleH2 x y θ u τ T = -Real.sin (θ u τ T) * deriv (fun s ↦ x s τ T) u +
      Real.cos (θ u τ T) * deriv (fun s ↦ y s τ T) u := by unfold twoScaleH2; rfl
@[simp, grind =] theorem twoScaleH2_apply (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleH2 x y θ u τ T = -Real.sin (θ u τ T) * deriv (fun s ↦ x s τ T) u +
      Real.cos (θ u τ T) * deriv (fun s ↦ y s τ T) u := twoScaleH2_def x y θ u τ T

/-- Exact two-scale curvature strain $\Pi(u, \tau, T) = \partial_u \theta(u, \tau, T)$. -/
noncomputable def twoScalePi (θ : TwoScaleField) (u τ T : ℝ) : ℝ := deriv (fun s ↦ θ s τ T) u
theorem twoScalePi_def (θ : TwoScaleField) (u τ T : ℝ) :
    twoScalePi θ u τ T = deriv (fun s ↦ θ s τ T) u := by unfold twoScalePi; rfl
@[simp, grind =] theorem twoScalePi_apply (θ : TwoScaleField) (u τ T : ℝ) :
    twoScalePi θ u τ T = deriv (fun s ↦ θ s τ T) u := twoScalePi_def θ u τ T

/-- Exact two-scale nonlinear longitudinal velocity $v_1(u, \tau, T)$. -/
noncomputable def twoScaleV1 (ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) : ℝ :=
  Real.cos (θ u τ T) * twoScaleDt ε x u τ T + Real.sin (θ u τ T) * twoScaleDt ε y u τ T
theorem twoScaleV1_def (ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleV1 ε x y θ u τ T = Real.cos (θ u τ T) * twoScaleDt ε x u τ T +
      Real.sin (θ u τ T) * twoScaleDt ε y u τ T := by unfold twoScaleV1; rfl
@[simp, grind =] theorem twoScaleV1_apply (ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleV1 ε x y θ u τ T = Real.cos (θ u τ T) * twoScaleDt ε x u τ T +
      Real.sin (θ u τ T) * twoScaleDt ε y u τ T := twoScaleV1_def ε x y θ u τ T

/-- Exact two-scale nonlinear transverse velocity $v_2(u, \tau, T)$. -/
noncomputable def twoScaleV2 (ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) : ℝ :=
  -Real.sin (θ u τ T) * twoScaleDt ε x u τ T + Real.cos (θ u τ T) * twoScaleDt ε y u τ T
theorem twoScaleV2_def (ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleV2 ε x y θ u τ T = -Real.sin (θ u τ T) * twoScaleDt ε x u τ T +
      Real.cos (θ u τ T) * twoScaleDt ε y u τ T := by unfold twoScaleV2; rfl
@[simp, grind =] theorem twoScaleV2_apply (ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleV2 ε x y θ u τ T = -Real.sin (θ u τ T) * twoScaleDt ε x u τ T +
      Real.cos (θ u τ T) * twoScaleDt ε y u τ T := twoScaleV2_def ε x y θ u τ T

/-- Exact two-scale angular velocity $\Omega(u, \tau, T) = (\partial_\tau + \varepsilon^2
\partial_T)\theta(u, \tau, T)$. -/
noncomputable def twoScaleOmega (ε : ℝ) (θ : TwoScaleField) (u τ T : ℝ) : ℝ :=
  twoScaleDt ε θ u τ T
theorem twoScaleOmega_def (ε : ℝ) (θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleOmega ε θ u τ T = twoScaleDt ε θ u τ T := by unfold twoScaleOmega; rfl
@[simp, grind =] theorem twoScaleOmega_apply (ε : ℝ) (θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleOmega ε θ u τ T = twoScaleDt ε θ u τ T := twoScaleOmega_def ε θ u τ T

/-! ### Section 2: Cubic Perturbation Ansatz and Asymptotic Jet Expansions -/

/-- Cubic perturbation family $x_\varepsilon = \nu u + \varepsilon x^{(1)} + \varepsilon^2 x^{(2)}
+ \varepsilon^3 x^{(3)}$. -/
def pertX (ν : ℝ) (x1 x2 x3 : TwoScaleField) (ε : ℝ) : TwoScaleField :=
  fun u τ T ↦ ν * u + ε * x1 u τ T + ε ^ 2 * x2 u τ T + ε ^ 3 * x3 u τ T
theorem pertX_def (ν : ℝ) (x1 x2 x3 : TwoScaleField) (ε u τ T : ℝ) :
    pertX ν x1 x2 x3 ε u τ T =
      ν * u + ε * x1 u τ T + ε ^ 2 * x2 u τ T + ε ^ 3 * x3 u τ T := by unfold pertX; rfl
@[simp, grind =] theorem pertX_apply (ν : ℝ) (x1 x2 x3 : TwoScaleField) (ε u τ T : ℝ) :
    pertX ν x1 x2 x3 ε u τ T =
      ν * u + ε * x1 u τ T + ε ^ 2 * x2 u τ T + ε ^ 3 * x3 u τ T := pertX_def ν x1 x2 x3 ε u τ T

/-- Cubic transverse perturbation family $y_\varepsilon = \varepsilon y^{(1)} + \varepsilon^2
y^{(2)} + \varepsilon^3 y^{(3)}$. -/
def pertY (y1 y2 y3 : TwoScaleField) (ε : ℝ) : TwoScaleField :=
  fun u τ T ↦ ε * y1 u τ T + ε ^ 2 * y2 u τ T + ε ^ 3 * y3 u τ T
theorem pertY_def (y1 y2 y3 : TwoScaleField) (ε u τ T : ℝ) :
    pertY y1 y2 y3 ε u τ T = ε * y1 u τ T + ε ^ 2 * y2 u τ T + ε ^ 3 * y3 u τ T := by
  unfold pertY; rfl
@[simp, grind =] theorem pertY_apply (y1 y2 y3 : TwoScaleField) (ε u τ T : ℝ) :
    pertY y1 y2 y3 ε u τ T = ε * y1 u τ T + ε ^ 2 * y2 u τ T + ε ^ 3 * y3 u τ T :=
  pertY_def y1 y2 y3 ε u τ T

/-- Cubic angular perturbation family $\theta_\varepsilon = \varepsilon \theta^{(1)} +
\varepsilon^2 \theta^{(2)} + \varepsilon^3 \theta^{(3)}$. -/
def pertTheta (θ1 θ2 θ3 : TwoScaleField) (ε : ℝ) : TwoScaleField :=
  fun u τ T ↦ ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T
theorem pertTheta_def (θ1 θ2 θ3 : TwoScaleField) (ε u τ T : ℝ) :
    pertTheta θ1 θ2 θ3 ε u τ T = ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T := by
  unfold pertTheta; rfl
@[simp, grind =] theorem pertTheta_apply (θ1 θ2 θ3 : TwoScaleField) (ε u τ T : ℝ) :
    pertTheta θ1 θ2 θ3 ε u τ T = ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T :=
  pertTheta_def θ1 θ2 θ3 ε u τ T

/-- First-order asymptotic jet extractor $\mathcal{J}_1(g) = g'(0)$. -/
noncomputable def jet1 (g : ℝ → ℝ) : ℝ := deriv g 0
theorem jet1_def (g : ℝ → ℝ) : jet1 g = deriv g 0 := by unfold jet1; rfl

/-- Second-order asymptotic jet extractor $\mathcal{J}_2(g) = \frac{1}{2} g''(0)$. -/
noncomputable def jet2 (g : ℝ → ℝ) : ℝ := (1 / 2) * iteratedDeriv 2 g 0
theorem jet2_def (g : ℝ → ℝ) : jet2 g = (1 / 2) * iteratedDeriv 2 g 0 := by unfold jet2; rfl

/-- Third-order asymptotic jet extractor $\mathcal{J}_3(g) = \frac{1}{6} g'''(0)$. -/
noncomputable def jet3 (g : ℝ → ℝ) : ℝ := (1 / 6) * iteratedDeriv 3 g 0
theorem jet3_def (g : ℝ → ℝ) : jet3 g = (1 / 6) * iteratedDeriv 3 g 0 := by unfold jet3; rfl

private theorem hasDerivAt_quintic_poly (c0 c1 c2 c3 c4 c5 ε : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c0 + s * c1 + s ^ 2 * c2 + s ^ 3 * c3 + s ^ 4 * c4 + s ^ 5 * c5)
      (c1 + ε * (2 * c2) + ε ^ 2 * (3 * c3) + ε ^ 3 * (4 * c4) + ε ^ 4 * (5 * c5)) ε := by
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 ε := hasDerivAt_id ε
  have hsum := ((((hid.mul_const c1 |>.const_add c0).fun_add
    ((hid.fun_mul hid).mul_const c2)).fun_add
    (((hid.fun_mul hid).fun_mul hid).mul_const c3)).fun_add
    ((((hid.fun_mul hid).fun_mul hid).fun_mul hid).mul_const c4)).fun_add
    (((((hid.fun_mul hid).fun_mul hid).fun_mul hid).fun_mul hid).mul_const c5)
  convert hsum using 1 <;> [ext s; skip] <;> ring

private theorem deriv_cubic_poly (a0 a1 a2 a3 ε : ℝ) :
    deriv (fun s : ℝ ↦ a0 + s * a1 + s ^ 2 * a2 + s ^ 3 * a3) ε =
      a1 + ε * (2 * a2) + ε ^ 2 * (3 * a3) := by
  have h := (hasDerivAt_quintic_poly a0 a1 a2 a3 0 0 ε).deriv
  have hf : (fun s : ℝ ↦ a0 + s * a1 + s ^ 2 * a2 + s ^ 3 * a3 + s ^ 4 * 0 + s ^ 5 * 0) =
      fun s ↦ a0 + s * a1 + s ^ 2 * a2 + s ^ 3 * a3 := funext fun s ↦ by ring
  rw [hf] at h; linear_combination h

@[simp]
theorem jet1_cubic (a0 a1 a2 a3 : ℝ) :
    jet1 (fun ε : ℝ ↦ a0 + ε * a1 + ε ^ 2 * a2 + ε ^ 3 * a3) = a1 := by
  rw [jet1_def, deriv_cubic_poly]; ring

@[simp]
theorem jet2_cubic (a0 a1 a2 a3 : ℝ) :
    jet2 (fun ε : ℝ ↦ a0 + ε * a1 + ε ^ 2 * a2 + ε ^ 3 * a3) = a2 := by
  rw [jet2_def, iteratedDeriv_succ, iteratedDeriv_one]
  have hf : deriv (fun s : ℝ ↦ a0 + s * a1 + s ^ 2 * a2 + s ^ 3 * a3) =
      fun s ↦ a1 + s * (2 * a2) + s ^ 2 * (3 * a3) + s ^ 3 * 0 :=
    funext fun s ↦ by rw [deriv_cubic_poly]; ring
  rw [hf, deriv_cubic_poly]; ring

@[simp]
theorem jet3_cubic (a0 a1 a2 a3 : ℝ) :
    jet3 (fun ε : ℝ ↦ a0 + ε * a1 + ε ^ 2 * a2 + ε ^ 3 * a3) = a3 := by
  rw [jet3_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hf1 : deriv (fun s : ℝ ↦ a0 + s * a1 + s ^ 2 * a2 + s ^ 3 * a3) =
      fun s ↦ a1 + s * (2 * a2) + s ^ 2 * (3 * a3) + s ^ 3 * 0 :=
    funext fun s ↦ by rw [deriv_cubic_poly]; ring
  have hf2 : deriv (fun s : ℝ ↦ a1 + s * (2 * a2) + s ^ 2 * (3 * a3) + s ^ 3 * 0) =
      fun s ↦ 2 * a2 + s * (6 * a3) + s ^ 2 * 0 + s ^ 3 * 0 :=
    funext fun s ↦ by rw [deriv_cubic_poly]; ring
  rw [hf1, hf2, deriv_cubic_poly]; ring

private theorem deriv_pertX_u (ν : ℝ) (x1 x2 x3 : TwoScaleField) (ε u τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (fun s ↦ x1 s τ T) u)
    (hx2 : DifferentiableAt ℝ (fun s ↦ x2 s τ T) u)
    (hx3 : DifferentiableAt ℝ (fun s ↦ x3 s τ T) u) :
    deriv (fun s ↦ pertX ν x1 x2 x3 ε s τ T) u =
      ν + ε * deriv (fun s ↦ x1 s τ T) u + ε ^ 2 * deriv (fun s ↦ x2 s τ T) u +
        ε ^ 3 * deriv (fun s ↦ x3 s τ T) u := by
  have hsum := ((((hasDerivAt_id u).const_mul ν).fun_add (hx1.hasDerivAt.const_mul ε)).fun_add
    (hx2.hasDerivAt.const_mul (ε ^ 2))).fun_add (hx3.hasDerivAt.const_mul (ε ^ 3))
  simpa [pertX_def, mul_one] using hsum.deriv

private theorem deriv_lin_comb3 (f1 f2 f3 : ℝ → ℝ) (ε x : ℝ)
    (hf1 : DifferentiableAt ℝ f1 x) (hf2 : DifferentiableAt ℝ f2 x)
    (hf3 : DifferentiableAt ℝ f3 x) :
    deriv (fun s ↦ ε * f1 s + ε ^ 2 * f2 s + ε ^ 3 * f3 s) x =
      ε * deriv f1 x + ε ^ 2 * deriv f2 x + ε ^ 3 * deriv f3 x :=
  ((((hf1.hasDerivAt.const_mul ε).fun_add (hf2.hasDerivAt.const_mul (ε ^ 2))).fun_add
    (hf3.hasDerivAt.const_mul (ε ^ 3)))).deriv

private theorem twoScaleDt_pertX (ν : ℝ) (x1 x2 x3 : TwoScaleField) (ε u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (fun s ↦ x1 u s T) τ)
    (hx2τ : DifferentiableAt ℝ (fun s ↦ x2 u s T) τ)
    (hx3τ : DifferentiableAt ℝ (fun s ↦ x3 u s T) τ)
    (hx1T : DifferentiableAt ℝ (fun S ↦ x1 u τ S) T)
    (hx2T : DifferentiableAt ℝ (fun S ↦ x2 u τ S) T)
    (hx3T : DifferentiableAt ℝ (fun S ↦ x3 u τ S) T) :
    twoScaleDt ε (pertX ν x1 x2 x3 ε) u τ T =
      ε * deriv (fun s ↦ x1 u s T) τ + ε ^ 2 * deriv (fun s ↦ x2 u s T) τ +
        ε ^ 3 * (deriv (fun s ↦ x3 u s T) τ + deriv (fun S ↦ x1 u τ S) T) +
        ε ^ 4 * deriv (fun S ↦ x2 u τ S) T + ε ^ 5 * deriv (fun S ↦ x3 u τ S) T := by
  have hdτ := (((((hx1τ.hasDerivAt.const_mul ε).const_add (ν * u)).fun_add
    (hx2τ.hasDerivAt.const_mul (ε ^ 2))).fun_add (hx3τ.hasDerivAt.const_mul (ε ^ 3)))).deriv
  have hdT := (((((hx1T.hasDerivAt.const_mul ε).const_add (ν * u)).fun_add
    (hx2T.hasDerivAt.const_mul (ε ^ 2))).fun_add (hx3T.hasDerivAt.const_mul (ε ^ 3)))).deriv
  rw [twoScaleDt_def]; dsimp only [pertX]; rw [hdτ, hdT]; ring

private theorem twoScaleDt_homog (a1 a2 a3 : TwoScaleField) (ε u τ T : ℝ)
    (ha1τ : DifferentiableAt ℝ (fun s ↦ a1 u s T) τ)
    (ha2τ : DifferentiableAt ℝ (fun s ↦ a2 u s T) τ)
    (ha3τ : DifferentiableAt ℝ (fun s ↦ a3 u s T) τ)
    (ha1T : DifferentiableAt ℝ (fun S ↦ a1 u τ S) T)
    (ha2T : DifferentiableAt ℝ (fun S ↦ a2 u τ S) T)
    (ha3T : DifferentiableAt ℝ (fun S ↦ a3 u τ S) T) :
    twoScaleDt ε (fun r s S ↦ ε * a1 r s S + ε ^ 2 * a2 r s S + ε ^ 3 * a3 r s S) u τ T =
      ε * deriv (fun s ↦ a1 u s T) τ + ε ^ 2 * deriv (fun s ↦ a2 u s T) τ +
        ε ^ 3 * (deriv (fun s ↦ a3 u s T) τ + deriv (fun S ↦ a1 u τ S) T) +
        ε ^ 4 * deriv (fun S ↦ a2 u τ S) T + ε ^ 5 * deriv (fun S ↦ a3 u τ S) T := by
  rw [twoScaleDt_def, deriv_lin_comb3 _ _ _ ε τ ha1τ ha2τ ha3τ,
    deriv_lin_comb3 _ _ _ ε T ha1T ha2T ha3T]; ring

private theorem trig_quintic_jets (t1 t2 t3 p0 p1 p2 p3 p4 p5 q0 q1 q2 q3 q4 q5 : ℝ) :
    let θ : ℝ → ℝ := fun ε ↦ 0 + ε * t1 + ε ^ 2 * t2 + ε ^ 3 * t3
    let P : ℝ → ℝ := fun ε ↦ p0 + ε * p1 + ε ^ 2 * p2 + ε ^ 3 * p3 + ε ^ 4 * p4 + ε ^ 5 * p5
    let Q : ℝ → ℝ := fun ε ↦ q0 + ε * q1 + ε ^ 2 * q2 + ε ^ 3 * q3 + ε ^ 4 * q4 + ε ^ 5 * q5
    let F : ℝ → ℝ := fun ε ↦ Real.cos (θ ε) * P ε + Real.sin (θ ε) * Q ε
    jet1 F = p1 + t1 * q0 ∧
    jet2 F = p2 - (1 / 2) * t1 ^ 2 * p0 + t1 * q1 + t2 * q0 ∧
    jet3 F = p3 - t1 * t2 * p0 - (1 / 2) * t1 ^ 2 * p1 +
      (t3 - (1 / 6) * t1 ^ 3) * q0 + t2 * q1 + t1 * q2 := by
  dsimp only
  let θ : ℝ → ℝ := fun ε ↦ 0 + ε * t1 + ε ^ 2 * t2 + ε ^ 3 * t3
  let θ' : ℝ → ℝ := fun ε ↦ t1 + ε * (2 * t2) + ε ^ 2 * (3 * t3)
  let θ'' : ℝ → ℝ := fun ε ↦ 2 * t2 + ε * (6 * t3)
  let P : ℝ → ℝ := fun ε ↦ p0 + ε * p1 + ε ^ 2 * p2 + ε ^ 3 * p3 + ε ^ 4 * p4 + ε ^ 5 * p5
  let P' : ℝ → ℝ := fun ε ↦ p1 + ε * (2 * p2) + ε ^ 2 * (3 * p3) + ε ^ 3 * (4 * p4) +
    ε ^ 4 * (5 * p5)
  let P'' : ℝ → ℝ := fun ε ↦ 2 * p2 + ε * (6 * p3) + ε ^ 2 * (12 * p4) + ε ^ 3 * (20 * p5)
  let P''' : ℝ → ℝ := fun ε ↦ 6 * p3 + ε * (24 * p4) + ε ^ 2 * (60 * p5)
  let Q : ℝ → ℝ := fun ε ↦ q0 + ε * q1 + ε ^ 2 * q2 + ε ^ 3 * q3 + ε ^ 4 * q4 + ε ^ 5 * q5
  let Q' : ℝ → ℝ := fun ε ↦ q1 + ε * (2 * q2) + ε ^ 2 * (3 * q3) + ε ^ 3 * (4 * q4) +
    ε ^ 4 * (5 * q5)
  let Q'' : ℝ → ℝ := fun ε ↦ 2 * q2 + ε * (6 * q3) + ε ^ 2 * (12 * q4) + ε ^ 3 * (20 * q5)
  let Q''' : ℝ → ℝ := fun ε ↦ 6 * q3 + ε * (24 * q4) + ε ^ 2 * (60 * q5)
  have hθ : ∀ ε, HasDerivAt θ (θ' ε) ε := fun ε ↦ by
    have h := hasDerivAt_quintic_poly 0 t1 t2 t3 0 0 ε
    have hf : (fun s : ℝ ↦ 0 + s * t1 + s ^ 2 * t2 + s ^ 3 * t3 + s ^ 4 * 0 + s ^ 5 * 0) = θ :=
      funext fun s ↦ by dsimp only [θ]; ring
    have hd : t1 + ε * (2 * t2) + ε ^ 2 * (3 * t3) + ε ^ 3 * (4 * 0) + ε ^ 4 * (5 * 0) = θ' ε := by
      dsimp only [θ']; ring
    rwa [hf, hd] at h
  have hθ' : ∀ ε, HasDerivAt θ' (θ'' ε) ε := fun ε ↦ by
    have h := hasDerivAt_quintic_poly t1 (2 * t2) (3 * t3) 0 0 0 ε
    have hf : (fun s : ℝ ↦ t1 + s * (2 * t2) + s ^ 2 * (3 * t3) + s ^ 3 * 0 + s ^ 4 * 0 +
        s ^ 5 * 0) = θ' := funext fun s ↦ by dsimp only [θ']; ring
    have hd : 2 * t2 + ε * (2 * (3 * t3)) + ε ^ 2 * (3 * 0) + ε ^ 3 * (4 * 0) + ε ^ 4 * (5 * 0) =
        θ'' ε := by dsimp only [θ'']; ring
    rwa [hf, hd] at h
  have hθ'' : ∀ ε, HasDerivAt θ'' (6 * t3) ε := fun ε ↦ by
    have h := hasDerivAt_quintic_poly (2 * t2) (6 * t3) 0 0 0 0 ε
    have hf : (fun s : ℝ ↦ 2 * t2 + s * (6 * t3) + s ^ 2 * 0 + s ^ 3 * 0 + s ^ 4 * 0 +
        s ^ 5 * 0) = θ'' := funext fun s ↦ by dsimp only [θ'']; ring
    have hd : 6 * t3 + ε * (2 * 0) + ε ^ 2 * (3 * 0) + ε ^ 3 * (4 * 0) + ε ^ 4 * (5 * 0) =
        6 * t3 := by ring
    rwa [hf, hd] at h
  have hP : ∀ ε, HasDerivAt P (P' ε) ε := fun ε ↦ hasDerivAt_quintic_poly p0 p1 p2 p3 p4 p5 ε
  have hP' : ∀ ε, HasDerivAt P' (P'' ε) ε := fun ε ↦ by
    have h := hasDerivAt_quintic_poly p1 (2 * p2) (3 * p3) (4 * p4) (5 * p5) 0 ε
    have hf : (fun s : ℝ ↦ p1 + s * (2 * p2) + s ^ 2 * (3 * p3) + s ^ 3 * (4 * p4) +
        s ^ 4 * (5 * p5) + s ^ 5 * 0) = P' := funext fun s ↦ by dsimp only [P']; ring
    have hd : 2 * p2 + ε * (2 * (3 * p3)) + ε ^ 2 * (3 * (4 * p4)) + ε ^ 3 * (4 * (5 * p5)) +
        ε ^ 4 * (5 * 0) = P'' ε := by dsimp only [P'']; ring
    rwa [hf, hd] at h
  have hP'' : ∀ ε, HasDerivAt P'' (P''' ε) ε := fun ε ↦ by
    have h := hasDerivAt_quintic_poly (2 * p2) (6 * p3) (12 * p4) (20 * p5) 0 0 ε
    have hf : (fun s : ℝ ↦ 2 * p2 + s * (6 * p3) + s ^ 2 * (12 * p4) + s ^ 3 * (20 * p5) +
        s ^ 4 * 0 + s ^ 5 * 0) = P'' := funext fun s ↦ by dsimp only [P'']; ring
    have hd : 6 * p3 + ε * (2 * (12 * p4)) + ε ^ 2 * (3 * (20 * p5)) + ε ^ 3 * (4 * 0) +
        ε ^ 4 * (5 * 0) = P''' ε := by dsimp only [P''']; ring
    rwa [hf, hd] at h
  have hQ : ∀ ε, HasDerivAt Q (Q' ε) ε := fun ε ↦ hasDerivAt_quintic_poly q0 q1 q2 q3 q4 q5 ε
  have hQ' : ∀ ε, HasDerivAt Q' (Q'' ε) ε := fun ε ↦ by
    have h := hasDerivAt_quintic_poly q1 (2 * q2) (3 * q3) (4 * q4) (5 * q5) 0 ε
    have hf : (fun s : ℝ ↦ q1 + s * (2 * q2) + s ^ 2 * (3 * q3) + s ^ 3 * (4 * q4) +
        s ^ 4 * (5 * q5) + s ^ 5 * 0) = Q' := funext fun s ↦ by dsimp only [Q']; ring
    have hd : 2 * q2 + ε * (2 * (3 * q3)) + ε ^ 2 * (3 * (4 * q4)) + ε ^ 3 * (4 * (5 * q5)) +
        ε ^ 4 * (5 * 0) = Q'' ε := by dsimp only [Q'']; ring
    rwa [hf, hd] at h
  have hQ'' : ∀ ε, HasDerivAt Q'' (Q''' ε) ε := fun ε ↦ by
    have h := hasDerivAt_quintic_poly (2 * q2) (6 * q3) (12 * q4) (20 * q5) 0 0 ε
    have hf : (fun s : ℝ ↦ 2 * q2 + s * (6 * q3) + s ^ 2 * (12 * q4) + s ^ 3 * (20 * q5) +
        s ^ 4 * 0 + s ^ 5 * 0) = Q'' := funext fun s ↦ by dsimp only [Q'']; ring
    have hd : 6 * q3 + ε * (2 * (12 * q4)) + ε ^ 2 * (3 * (20 * q5)) + ε ^ 3 * (4 * 0) +
        ε ^ 4 * (5 * 0) = Q''' ε := by dsimp only [Q''']; ring
    rwa [hf, hd] at h
  let A1 : ℝ → ℝ := fun ε ↦ P' ε + θ' ε * Q ε
  let B1 : ℝ → ℝ := fun ε ↦ Q' ε - θ' ε * P ε
  have hA1 : ∀ ε, HasDerivAt A1 (P'' ε + (θ'' ε * Q ε + θ' ε * Q' ε)) ε :=
    fun ε ↦ (hP' ε).fun_add ((hθ' ε).fun_mul (hQ ε))
  have hB1 : ∀ ε, HasDerivAt B1 (Q'' ε - (θ'' ε * P ε + θ' ε * P' ε)) ε :=
    fun ε ↦ (hQ' ε).fun_sub ((hθ' ε).fun_mul (hP ε))
  let A2 : ℝ → ℝ := fun ε ↦ (P'' ε + (θ'' ε * Q ε + θ' ε * Q' ε)) + θ' ε * B1 ε
  let B2 : ℝ → ℝ := fun ε ↦ (Q'' ε - (θ'' ε * P ε + θ' ε * P' ε)) - θ' ε * A1 ε
  have hstep : ∀ (A B A' B' : ℝ → ℝ) (_ : ∀ ε, HasDerivAt A (A' ε) ε)
      (_ : ∀ ε, HasDerivAt B (B' ε) ε) (ε : ℝ),
      HasDerivAt (fun s ↦ Real.cos (θ s) * A s + Real.sin (θ s) * B s)
        (Real.cos (θ ε) * (A' ε + θ' ε * B ε) + Real.sin (θ ε) * (B' ε - θ' ε * A ε)) ε := by
    intro A B A' B' hA hB ε
    have hc := (((hθ ε).cos.fun_mul (hA ε)).fun_add ((hθ ε).sin.fun_mul (hB ε)))
    have hd : (-Real.sin (θ ε) * θ' ε) * A ε + Real.cos (θ ε) * A' ε +
        ((Real.cos (θ ε) * θ' ε) * B ε + Real.sin (θ ε) * B' ε) =
        Real.cos (θ ε) * (A' ε + θ' ε * B ε) + Real.sin (θ ε) * (B' ε - θ' ε * A ε) := by ring
    rwa [hd] at hc
  have hF1 := hstep P Q P' Q' hP hQ
  have hF2 := hstep A1 B1 (fun s ↦ P'' s + (θ'' s * Q s + θ' s * Q' s))
    (fun s ↦ Q'' s - (θ'' s * P s + θ' s * P' s)) hA1 hB1
  have hA2_0 : HasDerivAt A2
      (P''' 0 + ((6 * t3 * Q 0 + θ'' 0 * Q' 0) + (θ'' 0 * Q' 0 + θ' 0 * Q'' 0)) +
        (θ'' 0 * B1 0 + θ' 0 * (Q'' 0 - (θ'' 0 * P 0 + θ' 0 * P' 0)))) 0 :=
    ((hP'' 0).fun_add (((hθ'' 0).fun_mul (hQ 0)).fun_add ((hθ' 0).fun_mul (hQ' 0)))).fun_add
      ((hθ' 0).fun_mul (hB1 0))
  have hB2_0 : HasDerivAt B2
      (Q''' 0 - ((6 * t3 * P 0 + θ'' 0 * P' 0) + (θ'' 0 * P' 0 + θ' 0 * P'' 0)) -
        (θ'' 0 * A1 0 + θ' 0 * (P'' 0 + (θ'' 0 * Q 0 + θ' 0 * Q' 0)))) 0 :=
    ((hQ'' 0).fun_sub (((hθ'' 0).fun_mul (hP 0)).fun_add ((hθ' 0).fun_mul (hP' 0)))).fun_sub
      ((hθ' 0).fun_mul (hA1 0))
  have hF3_0 := (((hθ 0).cos.fun_mul hA2_0).fun_add ((hθ 0).sin.fun_mul hB2_0))
  have hd1_eq : deriv (fun s ↦ Real.cos (θ s) * P s + Real.sin (θ s) * Q s) =
      fun s ↦ Real.cos (θ s) * A1 s + Real.sin (θ s) * B1 s := funext fun s ↦ (hF1 s).deriv
  have hd2_eq : deriv (fun s ↦ Real.cos (θ s) * A1 s + Real.sin (θ s) * B1 s) =
      fun s ↦ Real.cos (θ s) * A2 s + Real.sin (θ s) * B2 s := funext fun s ↦ (hF2 s).deriv
  have hθ0 : θ 0 = 0 := by simp [θ]
  refine ⟨?_, ?_, ?_⟩
  · rw [jet1_def, (hF1 0).deriv]; simp [hθ0, P', Q, θ']
  · rw [jet2_def, iteratedDeriv_succ, iteratedDeriv_one, hd1_eq, (hF2 0).deriv]
    simp [hθ0, B1, P, P'', Q, Q', θ', θ'']; ring
  · rw [jet3_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1_eq, hd2_eq,
      hF3_0.deriv]
    simp [hθ0, B2, A1, B1, P, P', P''', Q, Q', Q'', θ', θ'']; ring

private theorem twoScaleH1_pert_eq (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField)
    (u τ T : ℝ) (hx1 : DifferentiableAt ℝ (fun s ↦ x1 s τ T) u)
    (hx2 : DifferentiableAt ℝ (fun s ↦ x2 s τ T) u) (hx3 : DifferentiableAt ℝ (fun s ↦ x3 s τ T) u)
    (hy1 : DifferentiableAt ℝ (fun s ↦ y1 s τ T) u) (hy2 : DifferentiableAt ℝ (fun s ↦ y2 s τ T) u)
    (hy3 : DifferentiableAt ℝ (fun s ↦ y3 s τ T) u) :
    (fun ε ↦ twoScaleH1 (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      fun ε ↦ Real.cos (0 + ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T) *
        (ν + ε * deriv (fun s ↦ x1 s τ T) u + ε ^ 2 * deriv (fun s ↦ x2 s τ T) u +
          ε ^ 3 * deriv (fun s ↦ x3 s τ T) u + ε ^ 4 * 0 + ε ^ 5 * 0) +
      Real.sin (0 + ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T) *
        (0 + ε * deriv (fun s ↦ y1 s τ T) u + ε ^ 2 * deriv (fun s ↦ y2 s τ T) u +
          ε ^ 3 * deriv (fun s ↦ y3 s τ T) u + ε ^ 4 * 0 + ε ^ 5 * 0) := by
  ext ε; rw [twoScaleH1_def, deriv_pertX_u ν x1 x2 x3 ε u τ T hx1 hx2 hx3, pertTheta_def]
  dsimp only [pertY]; rw [deriv_lin_comb3 _ _ _ ε u hy1 hy2 hy3]; simp

private theorem twoScaleH2_pert_eq (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField)
    (u τ T : ℝ) (hx1 : DifferentiableAt ℝ (fun s ↦ x1 s τ T) u)
    (hx2 : DifferentiableAt ℝ (fun s ↦ x2 s τ T) u) (hx3 : DifferentiableAt ℝ (fun s ↦ x3 s τ T) u)
    (hy1 : DifferentiableAt ℝ (fun s ↦ y1 s τ T) u) (hy2 : DifferentiableAt ℝ (fun s ↦ y2 s τ T) u)
    (hy3 : DifferentiableAt ℝ (fun s ↦ y3 s τ T) u) :
    (fun ε ↦ twoScaleH2 (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      fun ε ↦ Real.cos (0 + ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T) *
        (0 + ε * deriv (fun s ↦ y1 s τ T) u + ε ^ 2 * deriv (fun s ↦ y2 s τ T) u +
          ε ^ 3 * deriv (fun s ↦ y3 s τ T) u + ε ^ 4 * 0 + ε ^ 5 * 0) +
      Real.sin (0 + ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T) *
        (-ν + ε * (-deriv (fun s ↦ x1 s τ T) u) + ε ^ 2 * (-deriv (fun s ↦ x2 s τ T) u) +
          ε ^ 3 * (-deriv (fun s ↦ x3 s τ T) u) + ε ^ 4 * 0 + ε ^ 5 * 0) := by
  ext ε; rw [twoScaleH2_def, deriv_pertX_u ν x1 x2 x3 ε u τ T hx1 hx2 hx3, pertTheta_def]
  dsimp only [pertY]; rw [deriv_lin_comb3 _ _ _ ε u hy1 hy2 hy3]; simp; ring

private theorem twoScalePi_pert_eq (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1 : DifferentiableAt ℝ (fun s ↦ θ1 s τ T) u)
    (hθ2 : DifferentiableAt ℝ (fun s ↦ θ2 s τ T) u)
    (hθ3 : DifferentiableAt ℝ (fun s ↦ θ3 s τ T) u) :
    (fun ε ↦ twoScalePi (pertTheta θ1 θ2 θ3 ε) u τ T) =
      fun ε ↦ 0 + ε * deriv (fun s ↦ θ1 s τ T) u + ε ^ 2 * deriv (fun s ↦ θ2 s τ T) u +
        ε ^ 3 * deriv (fun s ↦ θ3 s τ T) u := by
  ext ε; rw [twoScalePi_def]; dsimp only [pertTheta]
  rw [deriv_lin_comb3 _ _ _ ε u hθ1 hθ2 hθ3]; ring

private theorem twoScaleV1_pert_eq (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField)
    (u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (fun s ↦ x1 u s T) τ)
    (hx2τ : DifferentiableAt ℝ (fun s ↦ x2 u s T) τ)
    (hx3τ : DifferentiableAt ℝ (fun s ↦ x3 u s T) τ)
    (hx1T : DifferentiableAt ℝ (fun S ↦ x1 u τ S) T)
    (hx2T : DifferentiableAt ℝ (fun S ↦ x2 u τ S) T)
    (hx3T : DifferentiableAt ℝ (fun S ↦ x3 u τ S) T)
    (hy1τ : DifferentiableAt ℝ (fun s ↦ y1 u s T) τ)
    (hy2τ : DifferentiableAt ℝ (fun s ↦ y2 u s T) τ)
    (hy3τ : DifferentiableAt ℝ (fun s ↦ y3 u s T) τ)
    (hy1T : DifferentiableAt ℝ (fun S ↦ y1 u τ S) T)
    (hy2T : DifferentiableAt ℝ (fun S ↦ y2 u τ S) T)
    (hy3T : DifferentiableAt ℝ (fun S ↦ y3 u τ S) T) :
    (fun ε ↦ twoScaleV1 ε (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      fun ε ↦ Real.cos (0 + ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T) *
        (0 + ε * deriv (fun s ↦ x1 u s T) τ + ε ^ 2 * deriv (fun s ↦ x2 u s T) τ +
          ε ^ 3 * (deriv (fun s ↦ x3 u s T) τ + deriv (fun S ↦ x1 u τ S) T) +
          ε ^ 4 * deriv (fun S ↦ x2 u τ S) T + ε ^ 5 * deriv (fun S ↦ x3 u τ S) T) +
      Real.sin (0 + ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T) *
        (0 + ε * deriv (fun s ↦ y1 u s T) τ + ε ^ 2 * deriv (fun s ↦ y2 u s T) τ +
          ε ^ 3 * (deriv (fun s ↦ y3 u s T) τ + deriv (fun S ↦ y1 u τ S) T) +
          ε ^ 4 * deriv (fun S ↦ y2 u τ S) T + ε ^ 5 * deriv (fun S ↦ y3 u τ S) T) := by
  ext ε; rw [twoScaleV1_def, twoScaleDt_pertX ν x1 x2 x3 ε u τ T hx1τ hx2τ hx3τ hx1T hx2T hx3T,
    pertTheta_def]; unfold pertY
  rw [twoScaleDt_homog y1 y2 y3 ε u τ T hy1τ hy2τ hy3τ hy1T hy2T hy3T]; simp

private theorem twoScaleV2_pert_eq (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField)
    (u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (fun s ↦ x1 u s T) τ)
    (hx2τ : DifferentiableAt ℝ (fun s ↦ x2 u s T) τ)
    (hx3τ : DifferentiableAt ℝ (fun s ↦ x3 u s T) τ)
    (hx1T : DifferentiableAt ℝ (fun S ↦ x1 u τ S) T)
    (hx2T : DifferentiableAt ℝ (fun S ↦ x2 u τ S) T)
    (hx3T : DifferentiableAt ℝ (fun S ↦ x3 u τ S) T)
    (hy1τ : DifferentiableAt ℝ (fun s ↦ y1 u s T) τ)
    (hy2τ : DifferentiableAt ℝ (fun s ↦ y2 u s T) τ)
    (hy3τ : DifferentiableAt ℝ (fun s ↦ y3 u s T) τ)
    (hy1T : DifferentiableAt ℝ (fun S ↦ y1 u τ S) T)
    (hy2T : DifferentiableAt ℝ (fun S ↦ y2 u τ S) T)
    (hy3T : DifferentiableAt ℝ (fun S ↦ y3 u τ S) T) :
    (fun ε ↦ twoScaleV2 ε (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      fun ε ↦ Real.cos (0 + ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T) *
        (0 + ε * deriv (fun s ↦ y1 u s T) τ + ε ^ 2 * deriv (fun s ↦ y2 u s T) τ +
          ε ^ 3 * (deriv (fun s ↦ y3 u s T) τ + deriv (fun S ↦ y1 u τ S) T) +
          ε ^ 4 * deriv (fun S ↦ y2 u τ S) T + ε ^ 5 * deriv (fun S ↦ y3 u τ S) T) +
      Real.sin (0 + ε * θ1 u τ T + ε ^ 2 * θ2 u τ T + ε ^ 3 * θ3 u τ T) *
        (0 + ε * (-deriv (fun s ↦ x1 u s T) τ) + ε ^ 2 * (-deriv (fun s ↦ x2 u s T) τ) +
          ε ^ 3 * (-(deriv (fun s ↦ x3 u s T) τ + deriv (fun S ↦ x1 u τ S) T)) +
          ε ^ 4 * (-deriv (fun S ↦ x2 u τ S) T) + ε ^ 5 * (-deriv (fun S ↦ x3 u τ S) T)) := by
  ext ε; rw [twoScaleV2_def, twoScaleDt_pertX ν x1 x2 x3 ε u τ T hx1τ hx2τ hx3τ hx1T hx2T hx3T,
    pertTheta_def]; unfold pertY
  rw [twoScaleDt_homog y1 y2 y3 ε u τ T hy1τ hy2τ hy3τ hy1T hy2T hy3T]; simp; ring

private theorem twoScaleOmega_pert_eq (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1τ : DifferentiableAt ℝ (fun s ↦ θ1 u s T) τ)
    (hθ2τ : DifferentiableAt ℝ (fun s ↦ θ2 u s T) τ)
    (hθ3τ : DifferentiableAt ℝ (fun s ↦ θ3 u s T) τ)
    (hθ1T : DifferentiableAt ℝ (fun S ↦ θ1 u τ S) T)
    (hθ2T : DifferentiableAt ℝ (fun S ↦ θ2 u τ S) T)
    (hθ3T : DifferentiableAt ℝ (fun S ↦ θ3 u τ S) T) :
    (fun ε ↦ twoScaleOmega ε (pertTheta θ1 θ2 θ3 ε) u τ T) =
      fun ε ↦ Real.cos (0 + ε * 0 + ε ^ 2 * 0 + ε ^ 3 * 0) *
        (0 + ε * deriv (fun s ↦ θ1 u s T) τ + ε ^ 2 * deriv (fun s ↦ θ2 u s T) τ +
          ε ^ 3 * (deriv (fun s ↦ θ3 u s T) τ + deriv (fun S ↦ θ1 u τ S) T) +
          ε ^ 4 * deriv (fun S ↦ θ2 u τ S) T + ε ^ 5 * deriv (fun S ↦ θ3 u τ S) T) +
      Real.sin (0 + ε * 0 + ε ^ 2 * 0 + ε ^ 3 * 0) *
        (0 + ε * 0 + ε ^ 2 * 0 + ε ^ 3 * 0 + ε ^ 4 * 0 + ε ^ 5 * 0) := by
  ext ε; rw [twoScaleOmega_def]; unfold pertTheta
  rw [twoScaleDt_homog θ1 θ2 θ3 ε u τ T hθ1τ hθ2τ hθ3τ hθ1T hθ2T hθ3T]; simp

/-- Leading-order $\mathcal{O}(\varepsilon)$ longitudinal strain $h_1^{(1)} = \partial_u
x^{(1)}$. -/
theorem jet1_twoScaleH1 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (fun s ↦ x1 s τ T) u)
    (hx2 : DifferentiableAt ℝ (fun s ↦ x2 s τ T) u)
    (hx3 : DifferentiableAt ℝ (fun s ↦ x3 s τ T) u)
    (hy1 : DifferentiableAt ℝ (fun s ↦ y1 s τ T) u)
    (hy2 : DifferentiableAt ℝ (fun s ↦ y2 s τ T) u)
    (hy3 : DifferentiableAt ℝ (fun s ↦ y3 s τ T) u) :
    jet1 (fun ε ↦
        twoScaleH1 (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ x1 s τ T) u := by
  rw [twoScaleH1_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T hx1 hx2 hx3 hy1 hy2 hy3,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1]; ring

/-- Leading-order $\mathcal{O}(\varepsilon)$ shear strain $h_2^{(1)} = \partial_u y^{(1)} - \nu
\theta^{(1)}$. -/
theorem jet1_twoScaleH2 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (fun s ↦ x1 s τ T) u)
    (hx2 : DifferentiableAt ℝ (fun s ↦ x2 s τ T) u)
    (hx3 : DifferentiableAt ℝ (fun s ↦ x3 s τ T) u)
    (hy1 : DifferentiableAt ℝ (fun s ↦ y1 s τ T) u)
    (hy2 : DifferentiableAt ℝ (fun s ↦ y2 s τ T) u)
    (hy3 : DifferentiableAt ℝ (fun s ↦ y3 s τ T) u) :
    jet1 (fun ε ↦
        twoScaleH2 (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ y1 s τ T) u - ν * θ1 u τ T := by
  rw [twoScaleH2_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T hx1 hx2 hx3 hy1 hy2 hy3,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1]; ring

/-- Leading-order $\mathcal{O}(\varepsilon)$ curvature strain $\Pi^{(1)} = \partial_u
\theta^{(1)}$. -/
theorem jet1_twoScalePi (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1 : DifferentiableAt ℝ (fun s ↦ θ1 s τ T) u)
    (hθ2 : DifferentiableAt ℝ (fun s ↦ θ2 s τ T) u)
    (hθ3 : DifferentiableAt ℝ (fun s ↦ θ3 s τ T) u) :
    jet1 (fun ε ↦ twoScalePi (pertTheta θ1 θ2 θ3 ε) u τ T) = deriv (fun s ↦ θ1 s τ T) u := by
  rw [twoScalePi_pert_eq θ1 θ2 θ3 u τ T hθ1 hθ2 hθ3, jet1_cubic]

/-- Leading-order $\mathcal{O}(\varepsilon)$ longitudinal velocity $v_1^{(1)} = \partial_\tau
x^{(1)}$. -/
theorem jet1_twoScaleV1 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (fun s ↦ x1 u s T) τ)
    (hx2τ : DifferentiableAt ℝ (fun s ↦ x2 u s T) τ)
    (hx3τ : DifferentiableAt ℝ (fun s ↦ x3 u s T) τ)
    (hx1T : DifferentiableAt ℝ (fun S ↦ x1 u τ S) T)
    (hx2T : DifferentiableAt ℝ (fun S ↦ x2 u τ S) T)
    (hx3T : DifferentiableAt ℝ (fun S ↦ x3 u τ S) T)
    (hy1τ : DifferentiableAt ℝ (fun s ↦ y1 u s T) τ)
    (hy2τ : DifferentiableAt ℝ (fun s ↦ y2 u s T) τ)
    (hy3τ : DifferentiableAt ℝ (fun s ↦ y3 u s T) τ)
    (hy1T : DifferentiableAt ℝ (fun S ↦ y1 u τ S) T)
    (hy2T : DifferentiableAt ℝ (fun S ↦ y2 u τ S) T)
    (hy3T : DifferentiableAt ℝ (fun S ↦ y3 u τ S) T) :
    jet1 (fun ε ↦
        twoScaleV1 ε (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ x1 u s T) τ := by
  rw [twoScaleV1_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1τ hx2τ hx3τ hx1T hx2T hx3T hy1τ hy2τ hy3τ hy1T hy2T hy3T,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1]; ring

/-- Leading-order $\mathcal{O}(\varepsilon)$ transverse velocity $v_2^{(1)} = \partial_\tau
y^{(1)}$. -/
theorem jet1_twoScaleV2 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (fun s ↦ x1 u s T) τ)
    (hx2τ : DifferentiableAt ℝ (fun s ↦ x2 u s T) τ)
    (hx3τ : DifferentiableAt ℝ (fun s ↦ x3 u s T) τ)
    (hx1T : DifferentiableAt ℝ (fun S ↦ x1 u τ S) T)
    (hx2T : DifferentiableAt ℝ (fun S ↦ x2 u τ S) T)
    (hx3T : DifferentiableAt ℝ (fun S ↦ x3 u τ S) T)
    (hy1τ : DifferentiableAt ℝ (fun s ↦ y1 u s T) τ)
    (hy2τ : DifferentiableAt ℝ (fun s ↦ y2 u s T) τ)
    (hy3τ : DifferentiableAt ℝ (fun s ↦ y3 u s T) τ)
    (hy1T : DifferentiableAt ℝ (fun S ↦ y1 u τ S) T)
    (hy2T : DifferentiableAt ℝ (fun S ↦ y2 u τ S) T)
    (hy3T : DifferentiableAt ℝ (fun S ↦ y3 u τ S) T) :
    jet1 (fun ε ↦
        twoScaleV2 ε (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ y1 u s T) τ := by
  rw [twoScaleV2_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1τ hx2τ hx3τ hx1T hx2T hx3T hy1τ hy2τ hy3τ hy1T hy2T hy3T,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1]; ring

/-- Leading-order $\mathcal{O}(\varepsilon)$ angular velocity $\Omega^{(1)} = \partial_\tau
\theta^{(1)}$. -/
theorem jet1_twoScaleOmega (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1τ : DifferentiableAt ℝ (fun s ↦ θ1 u s T) τ)
    (hθ2τ : DifferentiableAt ℝ (fun s ↦ θ2 u s T) τ)
    (hθ3τ : DifferentiableAt ℝ (fun s ↦ θ3 u s T) τ)
    (hθ1T : DifferentiableAt ℝ (fun S ↦ θ1 u τ S) T)
    (hθ2T : DifferentiableAt ℝ (fun S ↦ θ2 u τ S) T)
    (hθ3T : DifferentiableAt ℝ (fun S ↦ θ3 u τ S) T) :
    jet1 (fun ε ↦ twoScaleOmega ε (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ θ1 u s T) τ := by
  rw [twoScaleOmega_pert_eq θ1 θ2 θ3 u τ T hθ1τ hθ2τ hθ3τ hθ1T hθ2T hθ3T,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1]; ring

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ longitudinal strain
$h_1^{(2)} = \partial_u x^{(2)} + \theta^{(1)} (\partial_u y^{(1)} - \nu \theta^{(1)}) +
\frac{1}{2}\nu (\theta^{(1)})^2$. -/
theorem jet2_twoScaleH1 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (fun s ↦ x1 s τ T) u)
    (hx2 : DifferentiableAt ℝ (fun s ↦ x2 s τ T) u)
    (hx3 : DifferentiableAt ℝ (fun s ↦ x3 s τ T) u)
    (hy1 : DifferentiableAt ℝ (fun s ↦ y1 s τ T) u)
    (hy2 : DifferentiableAt ℝ (fun s ↦ y2 s τ T) u)
    (hy3 : DifferentiableAt ℝ (fun s ↦ y3 s τ T) u) :
    jet2 (fun ε ↦
        twoScaleH1 (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ x2 s τ T) u +
        θ1 u τ T * (deriv (fun s ↦ y1 s τ T) u - ν * θ1 u τ T) +
        (1 / 2) * ν * θ1 u τ T ^ 2 := by
  rw [twoScaleH1_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T hx1 hx2 hx3 hy1 hy2 hy3,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1]; ring

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ shear strain
$h_2^{(2)} = \partial_u y^{(2)} - \nu \theta^{(2)} - \theta^{(1)} \partial_u x^{(1)}$. -/
theorem jet2_twoScaleH2 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (fun s ↦ x1 s τ T) u)
    (hx2 : DifferentiableAt ℝ (fun s ↦ x2 s τ T) u)
    (hx3 : DifferentiableAt ℝ (fun s ↦ x3 s τ T) u)
    (hy1 : DifferentiableAt ℝ (fun s ↦ y1 s τ T) u)
    (hy2 : DifferentiableAt ℝ (fun s ↦ y2 s τ T) u)
    (hy3 : DifferentiableAt ℝ (fun s ↦ y3 s τ T) u) :
    jet2 (fun ε ↦
        twoScaleH2 (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ y2 s τ T) u - ν * θ2 u τ T - θ1 u τ T * deriv (fun s ↦ x1 s τ T) u := by
  rw [twoScaleH2_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T hx1 hx2 hx3 hy1 hy2 hy3,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1]; ring

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ curvature strain $\Pi^{(2)} = \partial_u
\theta^{(2)}$. -/
theorem jet2_twoScalePi (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1 : DifferentiableAt ℝ (fun s ↦ θ1 s τ T) u)
    (hθ2 : DifferentiableAt ℝ (fun s ↦ θ2 s τ T) u)
    (hθ3 : DifferentiableAt ℝ (fun s ↦ θ3 s τ T) u) :
    jet2 (fun ε ↦ twoScalePi (pertTheta θ1 θ2 θ3 ε) u τ T) = deriv (fun s ↦ θ2 s τ T) u := by
  rw [twoScalePi_pert_eq θ1 θ2 θ3 u τ T hθ1 hθ2 hθ3, jet2_cubic]

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ longitudinal velocity
$v_1^{(2)} = \partial_\tau x^{(2)} + \theta^{(1)} \partial_\tau y^{(1)}$. -/
theorem jet2_twoScaleV1 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (fun s ↦ x1 u s T) τ)
    (hx2τ : DifferentiableAt ℝ (fun s ↦ x2 u s T) τ)
    (hx3τ : DifferentiableAt ℝ (fun s ↦ x3 u s T) τ)
    (hx1T : DifferentiableAt ℝ (fun S ↦ x1 u τ S) T)
    (hx2T : DifferentiableAt ℝ (fun S ↦ x2 u τ S) T)
    (hx3T : DifferentiableAt ℝ (fun S ↦ x3 u τ S) T)
    (hy1τ : DifferentiableAt ℝ (fun s ↦ y1 u s T) τ)
    (hy2τ : DifferentiableAt ℝ (fun s ↦ y2 u s T) τ)
    (hy3τ : DifferentiableAt ℝ (fun s ↦ y3 u s T) τ)
    (hy1T : DifferentiableAt ℝ (fun S ↦ y1 u τ S) T)
    (hy2T : DifferentiableAt ℝ (fun S ↦ y2 u τ S) T)
    (hy3T : DifferentiableAt ℝ (fun S ↦ y3 u τ S) T) :
    jet2 (fun ε ↦
        twoScaleV1 ε (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ x2 u s T) τ + θ1 u τ T * deriv (fun s ↦ y1 u s T) τ := by
  rw [twoScaleV1_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1τ hx2τ hx3τ hx1T hx2T hx3T hy1τ hy2τ hy3τ hy1T hy2T hy3T,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1]; ring

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ transverse velocity
$v_2^{(2)} = \partial_\tau y^{(2)} - \theta^{(1)} \partial_\tau x^{(1)}$. -/
theorem jet2_twoScaleV2 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (fun s ↦ x1 u s T) τ)
    (hx2τ : DifferentiableAt ℝ (fun s ↦ x2 u s T) τ)
    (hx3τ : DifferentiableAt ℝ (fun s ↦ x3 u s T) τ)
    (hx1T : DifferentiableAt ℝ (fun S ↦ x1 u τ S) T)
    (hx2T : DifferentiableAt ℝ (fun S ↦ x2 u τ S) T)
    (hx3T : DifferentiableAt ℝ (fun S ↦ x3 u τ S) T)
    (hy1τ : DifferentiableAt ℝ (fun s ↦ y1 u s T) τ)
    (hy2τ : DifferentiableAt ℝ (fun s ↦ y2 u s T) τ)
    (hy3τ : DifferentiableAt ℝ (fun s ↦ y3 u s T) τ)
    (hy1T : DifferentiableAt ℝ (fun S ↦ y1 u τ S) T)
    (hy2T : DifferentiableAt ℝ (fun S ↦ y2 u τ S) T)
    (hy3T : DifferentiableAt ℝ (fun S ↦ y3 u τ S) T) :
    jet2 (fun ε ↦
        twoScaleV2 ε (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ y2 u s T) τ - θ1 u τ T * deriv (fun s ↦ x1 u s T) τ := by
  rw [twoScaleV2_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1τ hx2τ hx3τ hx1T hx2T hx3T hy1τ hy2τ hy3τ hy1T hy2T hy3T,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1]; ring

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ angular velocity $\Omega^{(2)} = \partial_\tau
\theta^{(2)}$. -/
theorem jet2_twoScaleOmega (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1τ : DifferentiableAt ℝ (fun s ↦ θ1 u s T) τ)
    (hθ2τ : DifferentiableAt ℝ (fun s ↦ θ2 u s T) τ)
    (hθ3τ : DifferentiableAt ℝ (fun s ↦ θ3 u s T) τ)
    (hθ1T : DifferentiableAt ℝ (fun S ↦ θ1 u τ S) T)
    (hθ2T : DifferentiableAt ℝ (fun S ↦ θ2 u τ S) T)
    (hθ3T : DifferentiableAt ℝ (fun S ↦ θ3 u τ S) T) :
    jet2 (fun ε ↦ twoScaleOmega ε (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ θ2 u s T) τ := by
  rw [twoScaleOmega_pert_eq θ1 θ2 θ3 u τ T hθ1τ hθ2τ hθ3τ hθ1T hθ2T hθ3T,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1]; ring

/-- Cubic $\mathcal{O}(\varepsilon^3)$ longitudinal strain
$h_1^{(3)} = \partial_u x^{(3)} - \nu \theta^{(1)} \theta^{(2)} -
\frac{1}{2}(\theta^{(1)})^2 \partial_u x^{(1)} + \theta^{(1)} \partial_u y^{(2)} +
\theta^{(2)} \partial_u y^{(1)}$. -/
theorem jet3_twoScaleH1 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (fun s ↦ x1 s τ T) u)
    (hx2 : DifferentiableAt ℝ (fun s ↦ x2 s τ T) u)
    (hx3 : DifferentiableAt ℝ (fun s ↦ x3 s τ T) u)
    (hy1 : DifferentiableAt ℝ (fun s ↦ y1 s τ T) u)
    (hy2 : DifferentiableAt ℝ (fun s ↦ y2 s τ T) u)
    (hy3 : DifferentiableAt ℝ (fun s ↦ y3 s τ T) u) :
    jet3 (fun ε ↦
        twoScaleH1 (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ x3 s τ T) u - ν * θ1 u τ T * θ2 u τ T -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ x1 s τ T) u +
        θ1 u τ T * deriv (fun s ↦ y2 s τ T) u +
        θ2 u τ T * deriv (fun s ↦ y1 s τ T) u := by
  rw [twoScaleH1_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T hx1 hx2 hx3 hy1 hy2 hy3,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2]; ring

/-- Cubic $\mathcal{O}(\varepsilon^3)$ shear strain
$h_2^{(3)} = \partial_u y^{(3)} - \nu(\theta^{(3)} - \frac{1}{6}(\theta^{(1)})^3) -
\frac{1}{2}(\theta^{(1)})^2 \partial_u y^{(1)} - \theta^{(1)} \partial_u x^{(2)} -
\theta^{(2)} \partial_u x^{(1)}$. -/
theorem jet3_twoScaleH2 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1 : DifferentiableAt ℝ (fun s ↦ x1 s τ T) u)
    (hx2 : DifferentiableAt ℝ (fun s ↦ x2 s τ T) u)
    (hx3 : DifferentiableAt ℝ (fun s ↦ x3 s τ T) u)
    (hy1 : DifferentiableAt ℝ (fun s ↦ y1 s τ T) u)
    (hy2 : DifferentiableAt ℝ (fun s ↦ y2 s τ T) u)
    (hy3 : DifferentiableAt ℝ (fun s ↦ y3 s τ T) u) :
    jet3 (fun ε ↦
        twoScaleH2 (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ y3 s τ T) u - ν * (θ3 u τ T - (1 / 6) * θ1 u τ T ^ 3) -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ y1 s τ T) u -
        θ1 u τ T * deriv (fun s ↦ x2 s τ T) u -
        θ2 u τ T * deriv (fun s ↦ x1 s τ T) u := by
  rw [twoScaleH2_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T hx1 hx2 hx3 hy1 hy2 hy3,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2]; ring

/-- Cubic $\mathcal{O}(\varepsilon^3)$ curvature strain $\Pi^{(3)} = \partial_u \theta^{(3)}$. -/
theorem jet3_twoScalePi (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1 : DifferentiableAt ℝ (fun s ↦ θ1 s τ T) u)
    (hθ2 : DifferentiableAt ℝ (fun s ↦ θ2 s τ T) u)
    (hθ3 : DifferentiableAt ℝ (fun s ↦ θ3 s τ T) u) :
    jet3 (fun ε ↦ twoScalePi (pertTheta θ1 θ2 θ3 ε) u τ T) = deriv (fun s ↦ θ3 s τ T) u := by
  rw [twoScalePi_pert_eq θ1 θ2 θ3 u τ T hθ1 hθ2 hθ3, jet3_cubic]

/-- Exact general-$x^{(1)}$ cubic $\mathcal{O}(\varepsilon^3)$ longitudinal velocity expansion:
$v_1^{(3)} = \partial_\tau x^{(3)} + \partial_T x^{(1)} -
\frac{1}{2}(\theta^{(1)})^2 \partial_\tau x^{(1)} + \theta^{(1)} \partial_\tau y^{(2)} +
\theta^{(2)} \partial_\tau y^{(1)}$. -/
theorem jet3_twoScaleV1 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (fun s ↦ x1 u s T) τ)
    (hx2τ : DifferentiableAt ℝ (fun s ↦ x2 u s T) τ)
    (hx3τ : DifferentiableAt ℝ (fun s ↦ x3 u s T) τ)
    (hx1T : DifferentiableAt ℝ (fun S ↦ x1 u τ S) T)
    (hx2T : DifferentiableAt ℝ (fun S ↦ x2 u τ S) T)
    (hx3T : DifferentiableAt ℝ (fun S ↦ x3 u τ S) T)
    (hy1τ : DifferentiableAt ℝ (fun s ↦ y1 u s T) τ)
    (hy2τ : DifferentiableAt ℝ (fun s ↦ y2 u s T) τ)
    (hy3τ : DifferentiableAt ℝ (fun s ↦ y3 u s T) τ)
    (hy1T : DifferentiableAt ℝ (fun S ↦ y1 u τ S) T)
    (hy2T : DifferentiableAt ℝ (fun S ↦ y2 u τ S) T)
    (hy3T : DifferentiableAt ℝ (fun S ↦ y3 u τ S) T) :
    jet3 (fun ε ↦
        twoScaleV1 ε (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ x3 u s T) τ + deriv (fun S ↦ x1 u τ S) T -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ x1 u s T) τ +
        θ1 u τ T * deriv (fun s ↦ y2 u s T) τ +
        θ2 u τ T * deriv (fun s ↦ y1 u s T) τ := by
  rw [twoScaleV1_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1τ hx2τ hx3τ hx1T hx2T hx3T hy1τ hy2τ hy3τ hy1T hy2T hy3T,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2]; ring

/-- Specialization of `jet3_twoScaleV1` to $x^{(1)} = 0$, recovering the transverse-mode formula
$v_1^{(3)} = \partial_\tau x^{(3)} + \theta^{(1)} \partial_\tau y^{(2)} +
\theta^{(2)} \partial_\tau y^{(1)}$. -/
theorem jet3_twoScaleV1_of_x1_eq_zero
    (ν : ℝ) (x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx2τ : DifferentiableAt ℝ (fun s ↦ x2 u s T) τ)
    (hx3τ : DifferentiableAt ℝ (fun s ↦ x3 u s T) τ)
    (hx2T : DifferentiableAt ℝ (fun S ↦ x2 u τ S) T)
    (hx3T : DifferentiableAt ℝ (fun S ↦ x3 u τ S) T)
    (hy1τ : DifferentiableAt ℝ (fun s ↦ y1 u s T) τ)
    (hy2τ : DifferentiableAt ℝ (fun s ↦ y2 u s T) τ)
    (hy3τ : DifferentiableAt ℝ (fun s ↦ y3 u s T) τ)
    (hy1T : DifferentiableAt ℝ (fun S ↦ y1 u τ S) T)
    (hy2T : DifferentiableAt ℝ (fun S ↦ y2 u τ S) T)
    (hy3T : DifferentiableAt ℝ (fun S ↦ y3 u τ S) T) :
    jet3 (fun ε ↦ twoScaleV1 ε
        (pertX ν (fun _ _ _ ↦ 0) x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ x3 u s T) τ +
        θ1 u τ T * deriv (fun s ↦ y2 u s T) τ +
        θ2 u τ T * deriv (fun s ↦ y1 u s T) τ := by
  rw [jet3_twoScaleV1 ν (fun _ _ _ ↦ 0) x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    (differentiableAt_const 0) hx2τ hx3τ (differentiableAt_const 0) hx2T hx3T
    hy1τ hy2τ hy3τ hy1T hy2T hy3T]; simp

/-- Cubic $\mathcal{O}(\varepsilon^3)$ transverse velocity
$v_2^{(3)} = \partial_\tau y^{(3)} + \partial_T y^{(1)} -
\frac{1}{2}(\theta^{(1)})^2 \partial_\tau y^{(1)} - \theta^{(1)} \partial_\tau x^{(2)} -
\theta^{(2)} \partial_\tau x^{(1)}$. -/
theorem jet3_twoScaleV2 (ν : ℝ) (x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx1τ : DifferentiableAt ℝ (fun s ↦ x1 u s T) τ)
    (hx2τ : DifferentiableAt ℝ (fun s ↦ x2 u s T) τ)
    (hx3τ : DifferentiableAt ℝ (fun s ↦ x3 u s T) τ)
    (hx1T : DifferentiableAt ℝ (fun S ↦ x1 u τ S) T)
    (hx2T : DifferentiableAt ℝ (fun S ↦ x2 u τ S) T)
    (hx3T : DifferentiableAt ℝ (fun S ↦ x3 u τ S) T)
    (hy1τ : DifferentiableAt ℝ (fun s ↦ y1 u s T) τ)
    (hy2τ : DifferentiableAt ℝ (fun s ↦ y2 u s T) τ)
    (hy3τ : DifferentiableAt ℝ (fun s ↦ y3 u s T) τ)
    (hy1T : DifferentiableAt ℝ (fun S ↦ y1 u τ S) T)
    (hy2T : DifferentiableAt ℝ (fun S ↦ y2 u τ S) T)
    (hy3T : DifferentiableAt ℝ (fun S ↦ y3 u τ S) T) :
    jet3 (fun ε ↦
        twoScaleV2 ε (pertX ν x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ y3 u s T) τ + deriv (fun S ↦ y1 u τ S) T -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ y1 u s T) τ -
        θ1 u τ T * deriv (fun s ↦ x2 u s T) τ -
        θ2 u τ T * deriv (fun s ↦ x1 u s T) τ := by
  rw [twoScaleV2_pert_eq ν x1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx1τ hx2τ hx3τ hx1T hx2T hx3T hy1τ hy2τ hy3τ hy1T hy2T hy3T,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2]; ring

/-- Cubic $\mathcal{O}(\varepsilon^3)$ angular velocity
$\Omega^{(3)} = \partial_\tau \theta^{(3)} + \partial_T \theta^{(1)}$. -/
theorem jet3_twoScaleOmega (θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hθ1τ : DifferentiableAt ℝ (fun s ↦ θ1 u s T) τ)
    (hθ2τ : DifferentiableAt ℝ (fun s ↦ θ2 u s T) τ)
    (hθ3τ : DifferentiableAt ℝ (fun s ↦ θ3 u s T) τ)
    (hθ1T : DifferentiableAt ℝ (fun S ↦ θ1 u τ S) T)
    (hθ2T : DifferentiableAt ℝ (fun S ↦ θ2 u τ S) T)
    (hθ3T : DifferentiableAt ℝ (fun S ↦ θ3 u τ S) T) :
    jet3 (fun ε ↦ twoScaleOmega ε (pertTheta θ1 θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ θ3 u s T) τ + deriv (fun S ↦ θ1 u τ S) T := by
  rw [twoScaleOmega_pert_eq θ1 θ2 θ3 u τ T hθ1τ hθ2τ hθ3τ hθ1T hθ2T hθ3T,
    (trig_quintic_jets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2]; ring

/-! ### Section 3: Pointwise Two-Scale Dimensionless Balance and Follower-Force Residuals -/

/-- Pointwise dimensionless two-scale longitudinal force-balance residual
$\tilde{\gamma}_1 v_1 - (\partial_u F_1 - \Pi F_2)$. -/
noncomputable def twoScaleBalance1 (kt1 kt2 gt1 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) : ℝ :=
  gt1 * twoScaleV1 ε x y θ u τ T -
    (deriv (fun s ↦ stressF1 kt1 (twoScaleH1 x y θ s τ T)) u -
      twoScalePi θ u τ T * stressF2 kt2 (twoScaleH2 x y θ u τ T))

theorem twoScaleBalance1_def (kt1 kt2 gt1 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleBalance1 kt1 kt2 gt1 ε x y θ u τ T =
      gt1 * twoScaleV1 ε x y θ u τ T -
        (deriv (fun s ↦ stressF1 kt1 (twoScaleH1 x y θ s τ T)) u -
          twoScalePi θ u τ T * stressF2 kt2 (twoScaleH2 x y θ u τ T)) := by
  unfold twoScaleBalance1; rfl

@[simp, grind =]
theorem twoScaleBalance1_apply (kt1 kt2 gt1 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleBalance1 kt1 kt2 gt1 ε x y θ u τ T =
      gt1 * twoScaleV1 ε x y θ u τ T -
        (deriv (fun s ↦ stressF1 kt1 (twoScaleH1 x y θ s τ T)) u -
          twoScalePi θ u τ T * stressF2 kt2 (twoScaleH2 x y θ u τ T)) :=
  twoScaleBalance1_def kt1 kt2 gt1 ε x y θ u τ T

/-- Pointwise dimensionless two-scale transverse force-balance residual
$v_2 - (\partial_u F_2 + \Pi F_1)$. -/
noncomputable def twoScaleBalance2 (kt1 kt2 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) : ℝ :=
  twoScaleV2 ε x y θ u τ T -
    (deriv (fun s ↦ stressF2 kt2 (twoScaleH2 x y θ s τ T)) u +
      twoScalePi θ u τ T * stressF1 kt1 (twoScaleH1 x y θ u τ T))

theorem twoScaleBalance2_def (kt1 kt2 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleBalance2 kt1 kt2 ε x y θ u τ T =
      twoScaleV2 ε x y θ u τ T -
        (deriv (fun s ↦ stressF2 kt2 (twoScaleH2 x y θ s τ T)) u +
          twoScalePi θ u τ T * stressF1 kt1 (twoScaleH1 x y θ u τ T)) := by
  unfold twoScaleBalance2; rfl

@[simp, grind =]
theorem twoScaleBalance2_apply (kt1 kt2 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleBalance2 kt1 kt2 ε x y θ u τ T =
      twoScaleV2 ε x y θ u τ T -
        (deriv (fun s ↦ stressF2 kt2 (twoScaleH2 x y θ s τ T)) u +
          twoScalePi θ u τ T * stressF1 kt1 (twoScaleH1 x y θ u τ T)) :=
  twoScaleBalance2_def kt1 kt2 ε x y θ u τ T

/-- Pointwise dimensionless two-scale torque-balance residual
$\tilde{\gamma}_3 \Omega - (\partial_u M + h_1 F_2 - h_2 F_1)$. -/
noncomputable def twoScaleBalance3 (kt1 kt2 gt3 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) : ℝ :=
  gt3 * twoScaleOmega ε θ u τ T -
    (deriv (fun s ↦ momentM 1 (twoScalePi θ s τ T)) u +
      twoScaleH1 x y θ u τ T * stressF2 kt2 (twoScaleH2 x y θ u τ T) -
      twoScaleH2 x y θ u τ T * stressF1 kt1 (twoScaleH1 x y θ u τ T))

theorem twoScaleBalance3_def (kt1 kt2 gt3 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleBalance3 kt1 kt2 gt3 ε x y θ u τ T =
      gt3 * twoScaleOmega ε θ u τ T -
        (deriv (fun s ↦ momentM 1 (twoScalePi θ s τ T)) u +
          twoScaleH1 x y θ u τ T * stressF2 kt2 (twoScaleH2 x y θ u τ T) -
          twoScaleH2 x y θ u τ T * stressF1 kt1 (twoScaleH1 x y θ u τ T)) := by
  unfold twoScaleBalance3; rfl

@[simp, grind =]
theorem twoScaleBalance3_apply (kt1 kt2 gt3 ε : ℝ) (x y θ : TwoScaleField) (u τ T : ℝ) :
    twoScaleBalance3 kt1 kt2 gt3 ε x y θ u τ T =
      gt3 * twoScaleOmega ε θ u τ T -
        (deriv (fun s ↦ momentM 1 (twoScalePi θ s τ T)) u +
          twoScaleH1 x y θ u τ T * stressF2 kt2 (twoScaleH2 x y θ u τ T) -
          twoScaleH2 x y θ u τ T * stressF1 kt1 (twoScaleH1 x y θ u τ T)) :=
  twoScaleBalance3_def kt1 kt2 gt3 ε x y θ u τ T

/-- Pointwise dimensionless two-scale longitudinal follower-force residual
$F_1(1, \tau, T) + \tilde{\mathcal{F}}$ at $u = 1$. -/
noncomputable def twoScaleFollowerResidual1 (kt1 Ft : ℝ) (x y θ : TwoScaleField) (τ T : ℝ) : ℝ :=
  stressF1 kt1 (twoScaleH1 x y θ 1 τ T) + Ft

theorem twoScaleFollowerResidual1_def (kt1 Ft : ℝ) (x y θ : TwoScaleField) (τ T : ℝ) :
    twoScaleFollowerResidual1 kt1 Ft x y θ τ T =
      stressF1 kt1 (twoScaleH1 x y θ 1 τ T) + Ft := by
  unfold twoScaleFollowerResidual1; rfl

@[simp, grind =]
theorem twoScaleFollowerResidual1_apply (kt1 Ft : ℝ) (x y θ : TwoScaleField) (τ T : ℝ) :
    twoScaleFollowerResidual1 kt1 Ft x y θ τ T = stressF1 kt1 (twoScaleH1 x y θ 1 τ T) + Ft :=
  twoScaleFollowerResidual1_def kt1 Ft x y θ τ T

/-- Pointwise dimensionless two-scale shear follower-force residual $F_2(1, \tau, T)$ at $u = 1$. -/
noncomputable def twoScaleFollowerResidual2 (kt2 : ℝ) (x y θ : TwoScaleField) (τ T : ℝ) : ℝ :=
  stressF2 kt2 (twoScaleH2 x y θ 1 τ T)

theorem twoScaleFollowerResidual2_def (kt2 : ℝ) (x y θ : TwoScaleField) (τ T : ℝ) :
    twoScaleFollowerResidual2 kt2 x y θ τ T = stressF2 kt2 (twoScaleH2 x y θ 1 τ T) := by
  unfold twoScaleFollowerResidual2; rfl

@[simp, grind =]
theorem twoScaleFollowerResidual2_apply (kt2 : ℝ) (x y θ : TwoScaleField) (τ T : ℝ) :
    twoScaleFollowerResidual2 kt2 x y θ τ T = stressF2 kt2 (twoScaleH2 x y θ 1 τ T) :=
  twoScaleFollowerResidual2_def kt2 x y θ τ T

/-- Pointwise dimensionless two-scale moment residual $M(1, \tau, T)$ at $u = 1$. -/
noncomputable def twoScaleFollowerResidual3 (θ : TwoScaleField) (τ T : ℝ) : ℝ :=
  momentM 1 (twoScalePi θ 1 τ T)

theorem twoScaleFollowerResidual3_def (θ : TwoScaleField) (τ T : ℝ) :
    twoScaleFollowerResidual3 θ τ T = momentM 1 (twoScalePi θ 1 τ T) := by
  unfold twoScaleFollowerResidual3; rfl

@[simp, grind =]
theorem twoScaleFollowerResidual3_apply (θ : TwoScaleField) (τ T : ℝ) :
    twoScaleFollowerResidual3 θ τ T = momentM 1 (twoScalePi θ 1 τ T) :=
  twoScaleFollowerResidual3_def θ τ T

end Papers.arxiv_2605_14702
