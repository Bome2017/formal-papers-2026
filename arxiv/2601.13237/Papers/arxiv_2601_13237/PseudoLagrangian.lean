module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Vladimirov, "Discover the GLM and
   pseudo-Lagrangian equations of fluid dynamics on four pages", arXiv:2601.13237 (v1),
   https://arxiv.org/abs/2601.13237. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_13237/README.md.
-/

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Pseudo-Lagrangian Kinematics and Incompressible Euler Equations

Formalizes Section 2 of V. A. Vladimirov, *"Discover the GLM and pseudo-Lagrangian equations of
fluid dynamics on four pages"* (`arXiv:2601.13237v1`):
- Smooth invertible actual motion `x(X, t)` and reference marker motion `xHat(X, t)`, inducing the
  mutually inverse correspondence `x(xHat, t) ↔ xHat(x, t)`.
- Actual velocity `u` and reference velocity `uHat`, and equality of the Lagrangian, Eulerian, and
  pseudo-Lagrangian material derivatives `D_X Φ_lag = D Φ = D_hat Φ_hat`.
- Exact equivalence between the incompressible Euler equations in Eulerian coordinates and in
  pseudo-Lagrangian coordinates.

## Main declarations

* `Coord3`, `ScalarField`, `VectorField`: canonical spatial domain `EuclideanSpace ℝ (Fin 3)` and
  time-dependent scalar/vector field types.
* `partialX`, `partialT`, `materialDeriv`, `divergence3`, `spatialJacobian`, `pullbackScalar`,
  `pullbackVector`, `lagrangianVelocity`, `inducedActualToRef`: differential and kinematic
  operators in Eulerian, Lagrangian, and reference coordinates.
* `partialX_partialT_comm`: Schwarz symmetry `∂_{x_i} ∂_t f = ∂_t ∂_{x_i} f` for `C²` fields.
* `partialT_pullback_eq_materialDeriv`, `materialDeriv_lagrangian_eq_eulerian`,
  `materialDeriv_eulerian_eq_ref`: material derivative invariance across coordinate systems.
* `IncompressibleEulerEqs`, `PseudoLagrangianEulerEqs`,
  `eulerEqs_iff_pseudoLagrangianEulerEqs`, `eulerEqs_iff_pseudoLagrangianEulerEqs_of_motions`:
  equivalence of the incompressible Euler equations in Eulerian and pseudo-Lagrangian coordinates.

## Source correspondence

* `main.tex` (`arXiv:2601.13237v1`), Section 2:
  - `\label{Lagr-Eul}`, `\label{strange}`: actual, reference, and induced
    correspondence maps (`inducedActualToRef_left_inv`, `inducedActualToRef_right_inv`).
  - `\label{velocities}`: actual and reference velocities (`lagrangianVelocity`).
  - `\label{mat-der}`: equality of Lagrangian, Eulerian, and reference material derivatives
    (`materialDeriv_lagrangian_eq_eulerian`, `materialDeriv_eulerian_eq_ref`).
  - `\label{EulerEqn}`, `\label{Pseudo-Eqn}`: Eulerian and pseudo-Lagrangian incompressible Euler
    equations (`IncompressibleEulerEqs`, `PseudoLagrangianEulerEqs`,
    `eulerEqs_iff_pseudoLagrangianEulerEqs`).

## Formalization Notes

None for Section 2 (see `README.md#formalization-notes` for Section 3).
-/

public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2601_13237

/-- Three-dimensional Euclidean physical/reference/Lagrangian coordinate space `ℝ³`. -/
abbrev Coord3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Time-dependent scalar field `φ(x, t)` on `Coord3 × ℝ`. -/
abbrev ScalarField : Type := Coord3 → ℝ → ℝ

/-- Time-dependent three-component vector field `u(x, t)` on `Coord3 × ℝ`. -/
abbrev VectorField : Type := Coord3 → ℝ → Coord3

/-! ### Spatial and temporal differential operators -/

/-- Spatial partial derivative `∂φ/∂x_i (x, t)` in coordinate direction `i : Fin 3`. -/
noncomputable def partialX (i : Fin 3) (φ : ScalarField) (x : Coord3) (t : ℝ) : ℝ :=
  Curvilinear.partialDeriv i (fun y ↦ φ y t) x

theorem partialX_def (i : Fin 3) (φ : ScalarField) (x : Coord3) (t : ℝ) :
    partialX i φ x t = Curvilinear.partialDeriv i (fun y ↦ φ y t) x := (rfl)

/-- Time partial derivative `∂φ/∂t (x, t)` holding spatial coordinates `x` fixed. -/
noncomputable def partialT (φ : ScalarField) (x : Coord3) (t : ℝ) : ℝ :=
  deriv (fun s ↦ φ x s) t

theorem partialT_def (φ : ScalarField) (x : Coord3) (t : ℝ) :
    partialT φ x t = deriv (fun s ↦ φ x s) t := (rfl)

/-- Material derivative `D_u φ = ∂φ/∂t + ∑_k u_k ∂φ/∂x_k` along velocity field `u`. -/
noncomputable def materialDeriv (u : VectorField) (φ : ScalarField) (x : Coord3) (t : ℝ) : ℝ :=
  partialT φ x t + ∑ k : Fin 3, u x t k * partialX k φ x t

theorem materialDeriv_def (u : VectorField) (φ : ScalarField) (x : Coord3) (t : ℝ) :
    materialDeriv u φ x t = partialT φ x t + ∑ k : Fin 3, u x t k * partialX k φ x t := (rfl)

/-- Spatial divergence `∂u_k/∂x_k (x, t)` of a three-dimensional vector field `u`. -/
noncomputable def divergence3 (u : VectorField) (x : Coord3) (t : ℝ) : ℝ :=
  ∑ k : Fin 3, partialX k (fun y s ↦ u y s k) x t

theorem divergence3_def (u : VectorField) (x : Coord3) (t : ℝ) :
    divergence3 u x t = ∑ k : Fin 3, partialX k (fun y s ↦ u y s k) x t := (rfl)

/-- Spatial `3 × 3` Jacobian matrix `J_{ik} = ∂Φ_i/∂x_k (x, t)` at fixed time `t`. -/
noncomputable def spatialJacobian (Φ : VectorField) (x : Coord3) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Curvilinear.jacobianMatrix (fun y ↦ Φ y t) x

theorem spatialJacobian_def (Φ : VectorField) (x : Coord3) (t : ℝ) :
    spatialJacobian Φ x t = Curvilinear.jacobianMatrix (fun y ↦ Φ y t) x := (rfl)

@[simp]
theorem spatialJacobian_apply (Φ : VectorField) (x : Coord3) (t : ℝ) (i k : Fin 3) :
    spatialJacobian Φ x t i k = partialX k (fun y s ↦ Φ y s i) x t := by
  rw [spatialJacobian_def, Curvilinear.jacobianMatrix_apply, partialX_def]

/-- Pullback of a scalar field `φ(x, t)` along a time-dependent spatial map `xMap(xHat, t)`. -/
def pullbackScalar (xMap : VectorField) (φ : ScalarField) (xhat : Coord3) (t : ℝ) : ℝ :=
  φ (xMap xhat t) t

@[simp]
theorem pullbackScalar_apply (xMap : VectorField) (φ : ScalarField) (xhat : Coord3) (t : ℝ) :
    pullbackScalar xMap φ xhat t = φ (xMap xhat t) t := (rfl)

/-- Pullback of a vector field `u(x, t)` along a time-dependent spatial map `xMap(xHat, t)`. -/
def pullbackVector (xMap : VectorField) (u : VectorField) (xhat : Coord3) (t : ℝ) : Coord3 :=
  u (xMap xhat t) t

@[simp]
theorem pullbackVector_apply (xMap : VectorField) (u : VectorField) (xhat : Coord3) (t : ℝ) :
    pullbackVector xMap u xhat t = u (xMap xhat t) t := (rfl)

/-! ### Calculus API for `partialX`, `partialT`, and `materialDeriv` -/

@[simp]
theorem partialX_const (i : Fin 3) (c : ℝ) (x : Coord3) (t : ℝ) :
    partialX i (fun _ _ ↦ c) x t = 0 :=
  Curvilinear.partialDeriv_const i c x

theorem partialX_add {φ ψ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ y t) x) (hψ : DifferentiableAt ℝ (fun y ↦ ψ y t) x)
    (i : Fin 3) :
    partialX i (fun y s ↦ φ y s + ψ y s) x t = partialX i φ x t + partialX i ψ x t :=
  Curvilinear.partialDeriv_add hφ hψ i

theorem partialX_sub {φ ψ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ y t) x) (hψ : DifferentiableAt ℝ (fun y ↦ ψ y t) x)
    (i : Fin 3) :
    partialX i (fun y s ↦ φ y s - ψ y s) x t = partialX i φ x t - partialX i ψ x t :=
  Curvilinear.partialDeriv_sub hφ hψ i

theorem partialX_neg (i : Fin 3) (φ : ScalarField) (x : Coord3) (t : ℝ) :
    partialX i (fun y s ↦ -φ y s) x t = -partialX i φ x t :=
  Curvilinear.partialDeriv_neg i (fun y ↦ φ y t) x

theorem partialX_const_mul (i : Fin 3) (c : ℝ) (φ : ScalarField) (x : Coord3) (t : ℝ) :
    partialX i (fun y s ↦ c * φ y s) x t = c * partialX i φ x t :=
  Curvilinear.partialDeriv_const_mul i c (fun y ↦ φ y t) x

theorem partialX_mul {φ ψ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ y t) x) (hψ : DifferentiableAt ℝ (fun y ↦ ψ y t) x)
    (i : Fin 3) :
    partialX i (fun y s ↦ φ y s * ψ y s) x t =
      partialX i φ x t * ψ x t + φ x t * partialX i ψ x t :=
  Curvilinear.partialDeriv_mul hφ hψ i

theorem partialX_finset_sum {ι : Type*} (s : Finset ι) {φ : ι → ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ∀ a ∈ s, DifferentiableAt ℝ (fun y ↦ φ a y t) x) (i : Fin 3) :
    partialX i (fun y r ↦ ∑ a ∈ s, φ a y r) x t = ∑ a ∈ s, partialX i (φ a) x t :=
  Curvilinear.partialDeriv_finset_sum s hφ i

theorem partialX_coord (i j : Fin 3) (x : Coord3) (t : ℝ) :
    partialX i (fun y _ ↦ y j) x t = if j = i then 1 else 0 :=
  Curvilinear.partialDeriv_coord i j x

theorem partialX_comp {φ : ScalarField} {Φ : VectorField} {xhat : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ y t) (Φ xhat t))
    (hΦ : DifferentiableAt ℝ (fun y ↦ Φ y t) xhat) (i : Fin 3) :
    partialX i (pullbackScalar Φ φ) xhat t =
      ∑ k : Fin 3, partialX k φ (Φ xhat t) t * partialX i (fun y s ↦ Φ y s k) xhat t := by
  rw [partialX_def]
  exact Curvilinear.partialDeriv_comp (f := fun y ↦ φ y t) (Φ := fun y ↦ Φ y t) hφ hΦ i

@[simp]
theorem partialT_const (c : ℝ) (x : Coord3) (t : ℝ) :
    partialT (fun _ _ ↦ c) x t = 0 :=
  deriv_const t c

theorem partialT_add {φ ψ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun s ↦ φ x s) t) (hψ : DifferentiableAt ℝ (fun s ↦ ψ x s) t) :
    partialT (fun y s ↦ φ y s + ψ y s) x t = partialT φ x t + partialT ψ x t :=
  deriv_add hφ hψ

theorem partialT_sub {φ ψ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun s ↦ φ x s) t) (hψ : DifferentiableAt ℝ (fun s ↦ ψ x s) t) :
    partialT (fun y s ↦ φ y s - ψ y s) x t = partialT φ x t - partialT ψ x t :=
  deriv_sub hφ hψ

theorem partialT_neg (φ : ScalarField) (x : Coord3) (t : ℝ) :
    partialT (fun y s ↦ -φ y s) x t = -partialT φ x t :=
  deriv.neg

theorem partialT_const_mul (c : ℝ) (φ : ScalarField) (x : Coord3) (t : ℝ) :
    partialT (fun y s ↦ c * φ y s) x t = c * partialT φ x t :=
  deriv_const_mul_field c

theorem partialT_mul {φ ψ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun s ↦ φ x s) t) (hψ : DifferentiableAt ℝ (fun s ↦ ψ x s) t) :
    partialT (fun y s ↦ φ y s * ψ y s) x t = partialT φ x t * ψ x t + φ x t * partialT ψ x t :=
  deriv_mul hφ hψ

theorem partialT_finset_sum {ι : Type*} (s : Finset ι) {φ : ι → ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ∀ a ∈ s, DifferentiableAt ℝ (fun r ↦ φ a x r) t) :
    partialT (fun y r ↦ ∑ a ∈ s, φ a y r) x t = ∑ a ∈ s, partialT (φ a) x t := by
  rw [partialT_def]
  have hfun : (fun r ↦ ∑ a ∈ s, φ a x r) = ∑ a ∈ s, fun r ↦ φ a x r := by
    funext r
    simp
  rw [hfun, deriv_sum hφ]
  rfl

/-- Symmetry of mixed space-time partial derivatives `∂_{x_i} ∂_t φ = ∂_t ∂_{x_i} φ` for `C²`
scalar fields `φ`. -/
theorem partialX_partialT_comm {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (fun p : Coord3 × ℝ ↦ φ p.1 p.2) (x, t)) (i : Fin 3) :
    partialX i (partialT φ) x t = partialT (partialX i φ) x t := by
  let F : Coord3 × ℝ → ℝ := fun p ↦ φ p.1 p.2
  have hev : ∀ᶠ p in nhds (x, t), DifferentiableAt ℝ F p :=
    (hφ.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hφ.isSymmSndFDerivAt (by norm_num)
  let ei : Coord3 × ℝ := (EuclideanSpace.single i 1, 0)
  let et : Coord3 × ℝ := (0, 1)
  have hX_at : ∀ y s, DifferentiableAt ℝ F (y, s) → partialX i φ y s = fderiv ℝ F (y, s) ei := by
    intro y s hy
    have hpair : HasFDerivAt (fun z : Coord3 ↦ (z, s))
        (ContinuousLinearMap.inl ℝ Coord3 ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
    have hcomp := (hy.hasFDerivAt.comp y hpair).fderiv
    rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv]
    change fderiv ℝ (F ∘ fun z : Coord3 ↦ (z, s)) y (EuclideanSpace.single i 1) = _
    rw [hcomp]
    rfl
  have hT_at : ∀ y s, DifferentiableAt ℝ F (y, s) → partialT φ y s = fderiv ℝ F (y, s) et := by
    intro y s hy
    have hpair : HasFDerivAt (fun r : ℝ ↦ (y, r))
        (ContinuousLinearMap.inr ℝ Coord3 ℝ) s :=
      (hasFDerivAt_const y s).prodMk (hasFDerivAt_id s)
    have hcomp := ((hy.hasFDerivAt.comp s hpair).hasDerivAt).deriv
    rw [partialT_def]
    change deriv (F ∘ fun r : ℝ ↦ (y, r)) s = _
    rw [hcomp]
    rfl
  have hX_ev : (fun s ↦ partialX i φ x s) =ᶠ[nhds t] fun s ↦ fderiv ℝ F (x, s) ei := by
    have ht_cont : ContinuousAt (fun s : ℝ ↦ (x, s)) t :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht_cont.eventually hev] with s hs
    exact hX_at x s hs
  have hT_ev : (fun y ↦ partialT φ y t) =ᶠ[nhds x] fun y ↦ fderiv ℝ F (y, t) et := by
    have hx_cont : ContinuousAt (fun y : Coord3 ↦ (y, t)) x :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hx_cont.eventually hev] with y hy
    exact hT_at y t hy
  have h1 : partialX i (partialT φ) x t = fderiv ℝ (fderiv ℝ F) (x, t) ei et := by
    rw [partialX_def, Curvilinear.partialDeriv_congr_eventuallyEq hT_ev i,
      Curvilinear.partialDeriv_eq_fderiv]
    have hpair : HasFDerivAt (fun z : Coord3 ↦ (z, t))
        (ContinuousLinearMap.inl ℝ Coord3 ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have h1' := ((hfd.hasFDerivAt.comp x hpair).clm_apply (hasFDerivAt_const et x)).fderiv
    simpa [ei] using congrArg (fun L : Coord3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) h1'
  have h2 : partialT (partialX i φ) x t = fderiv ℝ (fderiv ℝ F) (x, t) et ei := by
    rw [partialT_def, hX_ev.deriv_eq]
    have hpair : HasFDerivAt (fun r : ℝ ↦ (x, r))
        (ContinuousLinearMap.inr ℝ Coord3 ℝ) t :=
      (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
    have h2' :=
      (((hfd.hasFDerivAt.comp t hpair).clm_apply (hasFDerivAt_const ei t)).hasDerivAt).deriv
    simpa [et] using h2'
  rw [h1, h2, hsymm.eq ei et]

/-! ### Material derivative identities (`\eqref{velocities}`, `\eqref{mat-der}`) -/

/-- Lagrangian velocity `∂xMap/∂t |_X (X, t)` associated with a motion `xMap(X, t)`. -/
noncomputable def lagrangianVelocity (xMap : VectorField) (X : Coord3) (t : ℝ) : Coord3 :=
  WithLp.toLp 2 fun i ↦ partialT (fun Y s ↦ xMap Y s i) X t

@[simp]
theorem lagrangianVelocity_apply (xMap : VectorField) (X : Coord3) (t : ℝ) (i : Fin 3) :
    lagrangianVelocity xMap X t i = partialT (fun Y s ↦ xMap Y s i) X t := (rfl)

/-- Induced correspondence `x(xHat, t) = x_act(X_ref(xHat, t), t)` between reference and actual
coordinates (`\eqref{strange}`). -/
def inducedActualToRef (xAct xRefInv : VectorField) (xhat : Coord3) (t : ℝ) : Coord3 :=
  xAct (xRefInv xhat t) t

@[simp]
theorem inducedActualToRef_apply (xAct xRefInv : VectorField) (xhat : Coord3) (t : ℝ) :
    inducedActualToRef xAct xRefInv xhat t = xAct (xRefInv xhat t) t := (rfl)

/-- Left inverse property `x(xHat(x, t), t) = x` of the induced correspondence (`\eqref{strange}`).
-/
theorem inducedActualToRef_left_inv {xAct xActInv xRef xRefInv : VectorField}
    (hAct : ∀ x t, xAct (xActInv x t) t = x) (hRef : ∀ X t, xRefInv (xRef X t) t = X)
    (x : Coord3) (t : ℝ) :
    inducedActualToRef xAct xRefInv (inducedActualToRef xRef xActInv x t) t = x := by
  simp only [inducedActualToRef_apply, hRef, hAct]

/-- Right inverse property `xHat(x(xHat, t), t) = xHat` of the induced correspondence
(`\eqref{strange}`). -/
theorem inducedActualToRef_right_inv {xAct xActInv xRef xRefInv : VectorField}
    (hAct : ∀ X t, xActInv (xAct X t) t = X) (hRef : ∀ xhat t, xRef (xRefInv xhat t) t = xhat)
    (xhat : Coord3) (t : ℝ) :
    inducedActualToRef xRef xActInv (inducedActualToRef xAct xRefInv xhat t) t = xhat := by
  simp only [inducedActualToRef_apply, hAct, hRef]

/-- Chain rule for time differentiation along a moving trajectory `s ↦ (xMap X s, s)`:
`∂/∂t [Φ(xMap(X, t), t)] = (D_{uMap} Φ)(xMap(X, t), t)`. -/
theorem partialT_pullback_eq_materialDeriv {Φ : ScalarField} {xMap : VectorField}
    {X : Coord3} {t : ℝ}
    (hΦ : DifferentiableAt ℝ (fun p : Coord3 × ℝ ↦ Φ p.1 p.2) (xMap X t, t))
    (hx : DifferentiableAt ℝ (fun s ↦ xMap X s) t) :
    partialT (fun Y s ↦ Φ (xMap Y s) s) X t =
      materialDeriv (fun _ s ↦ lagrangianVelocity xMap X s) Φ (xMap X t) t := by
  let F : Coord3 × ℝ → ℝ := fun p ↦ Φ p.1 p.2
  have hpair : HasDerivAt (fun s ↦ (xMap X s, s)) (deriv (fun s ↦ xMap X s) t, 1) t :=
    hx.hasDerivAt.prodMk (hasDerivAt_id t)
  have hF : HasFDerivAt F (fderiv ℝ F (xMap X t, t)) (xMap X t, t) := hΦ.hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ F (xMap X s, s))
      (fderiv ℝ F (xMap X t, t) (deriv (fun s ↦ xMap X s) t, 1)) t :=
    hF.comp_hasDerivAt (f := fun s ↦ (xMap X s, s)) t hpair
  have hsplit : fderiv ℝ F (xMap X t, t) (deriv (fun s ↦ xMap X s) t, 1) =
      fderiv ℝ F (xMap X t, t) (0, 1) +
        fderiv ℝ F (xMap X t, t) (deriv (fun s ↦ xMap X s) t, 0) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  have hT_part : fderiv ℝ F (xMap X t, t) (0, 1) = partialT Φ (xMap X t) t := by
    have hpairT : HasFDerivAt (fun r : ℝ ↦ (xMap X t, r))
        (ContinuousLinearMap.inr ℝ Coord3 ℝ) t :=
      (hasFDerivAt_const (xMap X t) t).prodMk (hasFDerivAt_id t)
    have h0 : HasDerivAt (fun r : ℝ ↦ F (xMap X t, r))
        (fderiv ℝ F (xMap X t, t) (0, 1)) t :=
      (hΦ.hasFDerivAt.comp t hpairT).hasDerivAt
    rw [partialT_def]
    exact h0.deriv.symm
  have hX_lin : ∀ v : Coord3,
      fderiv ℝ F (xMap X t, t) (v, 0) =
        ∑ k : Fin 3, v k * partialX k Φ (xMap X t) t := by
    intro v
    have hpairX : HasFDerivAt (fun z : Coord3 ↦ (z, t))
        (ContinuousLinearMap.inl ℝ Coord3 ℝ) (xMap X t) :=
      (hasFDerivAt_id (xMap X t)).prodMk (hasFDerivAt_const t (xMap X t))
    let L : Coord3 →L[ℝ] ℝ := (fderiv ℝ F (xMap X t, t)).comp (ContinuousLinearMap.inl ℝ Coord3 ℝ)
    have hL : fderiv ℝ (F ∘ fun z : Coord3 ↦ (z, t)) (xMap X t) = L :=
      (hΦ.hasFDerivAt.comp (xMap X t) hpairX).fderiv
    change L v = _
    rw [L.apply_eq_sum_single v]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, partialX_def, Curvilinear.partialDeriv_eq_fderiv]
    change _ = v k * fderiv ℝ (F ∘ fun z : Coord3 ↦ (z, t)) (xMap X t) (EuclideanSpace.single k 1)
    rw [hL]
  have hv_coord : ∀ k : Fin 3,
      deriv (fun s ↦ xMap X s) t k = lagrangianVelocity xMap X t k := by
    intro k
    have hproj :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt).deriv
    rw [lagrangianVelocity_apply, partialT_def]
    exact hproj.symm
  rw [partialT_def, hcomp.deriv, hsplit, hT_part, hX_lin, materialDeriv_def]
  simp only [hv_coord]

/-- Equality of Lagrangian material derivative `∂/∂t|_X` and Eulerian material derivative
`D = ∂/∂t|_x + u · ∇_x` (`\eqref{mat-der}`). -/
theorem materialDeriv_lagrangian_eq_eulerian {Φ : ScalarField} {xAct u : VectorField}
    {X : Coord3} {t : ℝ}
    (hΦ : DifferentiableAt ℝ (fun p : Coord3 × ℝ ↦ Φ p.1 p.2) (xAct X t, t))
    (hx : DifferentiableAt ℝ (fun s ↦ xAct X s) t)
    (hu : u (xAct X t) t = lagrangianVelocity xAct X t) :
    partialT (fun Y s ↦ Φ (xAct Y s) s) X t = materialDeriv u Φ (xAct X t) t := by
  rw [partialT_pullback_eq_materialDeriv hΦ hx, materialDeriv_def, materialDeriv_def, hu]

/-- Equality of Eulerian material derivative `D Φ` and reference/pseudo-Lagrangian material
derivative `D_hat Φ_hat` (`\eqref{mat-der}`). -/
theorem materialDeriv_eulerian_eq_ref {Φ : ScalarField} {xAct xRef xMap u uHat : VectorField}
    {X : Coord3} {t : ℝ}
    (hΦ : DifferentiableAt ℝ (fun p : Coord3 × ℝ ↦ Φ p.1 p.2) (xAct X t, t))
    (hΦHat : DifferentiableAt ℝ (fun p : Coord3 × ℝ ↦ pullbackScalar xMap Φ p.1 p.2)
      (xRef X t, t))
    (hxAct : DifferentiableAt ℝ (fun s ↦ xAct X s) t)
    (hxRef : DifferentiableAt ℝ (fun s ↦ xRef X s) t)
    (hRel : ∀ s, xMap (xRef X s) s = xAct X s)
    (hu : u (xAct X t) t = lagrangianVelocity xAct X t)
    (huHat : uHat (xRef X t) t = lagrangianVelocity xRef X t) :
    materialDeriv u Φ (xAct X t) t = materialDeriv uHat (pullbackScalar xMap Φ) (xRef X t) t := by
  rw [← materialDeriv_lagrangian_eq_eulerian hΦ hxAct hu,
    ← materialDeriv_lagrangian_eq_eulerian hΦHat hxRef huHat]
  simp only [partialT_def, pullbackScalar_apply, hRel]

/-! ### Incompressible Euler equations in Eulerian and pseudo-Lagrangian forms -/

/-- Eulerian incompressible homogeneous Euler equations (`\eqref{EulerEqn}`):
`D u_i = -∂p/∂x_i` for `i ∈ {0, 1, 2}` and `∂u_k/∂x_k = 0`. -/
def IncompressibleEulerEqs (u : VectorField) (p : ScalarField) (x : Coord3) (t : ℝ) : Prop :=
  (∀ i : Fin 3, materialDeriv u (fun y s ↦ u y s i) x t = -partialX i p x t) ∧
    divergence3 u x t = 0

/-- Unfolding characterization of `IncompressibleEulerEqs`. -/
theorem incompressibleEulerEqs_iff (u : VectorField) (p : ScalarField) (x : Coord3) (t : ℝ) :
    IncompressibleEulerEqs u p x t ↔
      (∀ i : Fin 3, materialDeriv u (fun y s ↦ u y s i) x t = -partialX i p x t) ∧
        divergence3 u x t = 0 :=
  Iff.rfl

/-- Pseudo-Lagrangian incompressible homogeneous Euler equations (`\eqref{Pseudo-Eqn}`):
`∑_i J_{ik} D_hat u_i = -∂p/∂xHat_k` and `∑_{k,i} J^{-1}_{ki} ∂u_i/∂xHat_k = 0`, where `uPull` and
`pPull` denote `u(x(xHat, t), t)` and `p(x(xHat, t), t)`. -/
def PseudoLagrangianEulerEqs (xMap uHat uPull : VectorField) (pPull : ScalarField)
    (xhat : Coord3) (t : ℝ) : Prop :=
  (∀ k : Fin 3,
    ∑ i : Fin 3,
      spatialJacobian xMap xhat t i k * materialDeriv uHat (fun y s ↦ uPull y s i) xhat t =
        -partialX k pPull xhat t) ∧
  (∑ k : Fin 3, ∑ i : Fin 3,
    (spatialJacobian xMap xhat t)⁻¹ k i * partialX k (fun y s ↦ uPull y s i) xhat t = 0)

/-- Unfolding characterization of `PseudoLagrangianEulerEqs`. -/
theorem pseudoLagrangianEulerEqs_iff (xMap uHat uPull : VectorField) (pPull : ScalarField)
    (xhat : Coord3) (t : ℝ) :
    PseudoLagrangianEulerEqs xMap uHat uPull pPull xhat t ↔
      (∀ k : Fin 3,
        ∑ i : Fin 3,
          spatialJacobian xMap xhat t i k * materialDeriv uHat (fun y s ↦ uPull y s i) xhat t =
            -partialX k pPull xhat t) ∧
      (∑ k : Fin 3, ∑ i : Fin 3,
        (spatialJacobian xMap xhat t)⁻¹ k i * partialX k (fun y s ↦ uPull y s i) xhat t = 0) :=
  Iff.rfl

/-- Equivalence between the Eulerian incompressible Euler equations (`\eqref{EulerEqn}`) and the
pseudo-Lagrangian incompressible Euler equations (`\eqref{Pseudo-Eqn}`) under a mutually inverse
spatial coordinate change `xMap(·, t) ↔ xMapInv(·, t)` (`\eqref{strange}`). -/
theorem eulerEqs_iff_pseudoLagrangianEulerEqs {xMap xMapInv u uHat : VectorField}
    {p : ScalarField} {xhat : Coord3} {t : ℝ}
    (hxMap : DifferentiableAt ℝ (fun y ↦ xMap y t) xhat)
    (hxMapInv : DifferentiableAt ℝ (fun y ↦ xMapInv y t) (xMap xhat t))
    (hLeft : ∀ᶠ y in nhds xhat, xMapInv (xMap y t) t = y)
    (hRight : ∀ᶠ z in nhds (xMap xhat t), xMap (xMapInv z t) t = z)
    (hp : DifferentiableAt ℝ (fun y ↦ p y t) (xMap xhat t))
    (hu : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u y t i) (xMap xhat t))
    (hMat : ∀ i : Fin 3,
      materialDeriv uHat (fun y s ↦ pullbackVector xMap u y s i) xhat t =
        materialDeriv u (fun y s ↦ u y s i) (xMap xhat t) t) :
    IncompressibleEulerEqs u p (xMap xhat t) t ↔
      PseudoLagrangianEulerEqs xMap uHat (pullbackVector xMap u)
        (pullbackScalar xMap p) xhat t := by
  have hJ_mul_inv : spatialJacobian xMap xhat t * (spatialJacobian xMap xhat t)⁻¹ = 1 := by
    rw [spatialJacobian_def,
      ← Curvilinear.jacobianMatrix_inv_eq
        (Φ := fun y ↦ xMap y t) (Ψ := fun y ↦ xMapInv y t) hxMapInv hxMap hLeft]
    exact Curvilinear.jacobianMatrix_comp_inv_right hxMapInv hxMap hLeft
  have hx0 : xMapInv (xMap xhat t) t = xhat := hLeft.self_of_nhds
  have hp_chain : ∀ k : Fin 3,
      partialX k (pullbackScalar xMap p) xhat t =
        ∑ i : Fin 3, spatialJacobian xMap xhat t i k * partialX i p (xMap xhat t) t := by
    intro k
    rw [partialX_comp hp hxMap k]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spatialJacobian_apply, mul_comm]
  have hdiv_chain :
      divergence3 u (xMap xhat t) t =
        ∑ k : Fin 3, ∑ i : Fin 3,
          (spatialJacobian xMap xhat t)⁻¹ k i *
            partialX k (fun y s ↦ pullbackVector xMap u y s i) xhat t := by
    rw [divergence3_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr : (fun y ↦ u y t i) =ᶠ[nhds (xMap xhat t)]
        fun y ↦ pullbackVector xMap u (xMapInv y t) t i := by
      filter_upwards [hRight] with y hy
      simp [pullbackVector_apply, hy]
    have huPull_diff : DifferentiableAt ℝ
        (fun y ↦ pullbackVector xMap u y t i) (xMapInv (xMap xhat t) t) := by
      rw [hx0]
      exact (hu i).comp xhat hxMap
    have hcomp := partialX_comp (Φ := xMapInv) (φ := fun y s ↦ pullbackVector xMap u y s i)
      huPull_diff hxMapInv i
    rw [partialX_def, Curvilinear.partialDeriv_congr_eventuallyEq hcongr i]
    refine hcomp.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hJinv_entry : partialX i (fun y s ↦ xMapInv y s k) (xMap xhat t) t =
        (spatialJacobian xMap xhat t)⁻¹ k i := by
      have h := congrFun (congrFun
        (Curvilinear.jacobianMatrix_inv_eq
          (Φ := fun y ↦ xMap y t) (Ψ := fun y ↦ xMapInv y t) hxMapInv hxMap hLeft) k) i
      simpa [spatialJacobian_def, partialX_def, Curvilinear.partialDeriv_eq_fderiv] using h
    rw [hx0, hJinv_entry, mul_comm]
  have hkronecker : ∀ j i : Fin 3,
      (∑ k : Fin 3, spatialJacobian xMap xhat t j k * (spatialJacobian xMap xhat t)⁻¹ k i) =
        if j = i then 1 else 0 := by
    intro j i
    have h := congrFun (congrFun hJ_mul_inv j) i
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  constructor
  · rintro ⟨hmom, hdiv⟩
    refine ⟨fun k ↦ ?_, by rw [← hdiv_chain]; exact hdiv⟩
    rw [hp_chain k, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hMat i, hmom i]
    ring
  · rintro ⟨hmom, hdiv⟩
    refine ⟨fun i ↦ ?_, by rw [hdiv_chain]; exact hdiv⟩
    have hsum : ∑ k : Fin 3, (spatialJacobian xMap xhat t)⁻¹ k i *
        (∑ j : Fin 3, spatialJacobian xMap xhat t j k *
          materialDeriv u (fun y s ↦ u y s j) (xMap xhat t) t) =
        ∑ k : Fin 3, (spatialJacobian xMap xhat t)⁻¹ k i *
          (-partialX k (pullbackScalar xMap p) xhat t) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := hmom k
      simp only [hMat] at hk
      rw [hk]
    have hlhs : ∑ k : Fin 3, (spatialJacobian xMap xhat t)⁻¹ k i *
        (∑ j : Fin 3, spatialJacobian xMap xhat t j k *
          materialDeriv u (fun y s ↦ u y s j) (xMap xhat t) t) =
        materialDeriv u (fun y s ↦ u y s i) (xMap xhat t) t := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin 3,
          (∑ k : Fin 3, (spatialJacobian xMap xhat t)⁻¹ k i *
            (spatialJacobian xMap xhat t j k *
              materialDeriv u (fun y s ↦ u y s j) (xMap xhat t) t)) =
            (∑ k : Fin 3,
              spatialJacobian xMap xhat t j k * (spatialJacobian xMap xhat t)⁻¹ k i) *
              materialDeriv u (fun y s ↦ u y s j) (xMap xhat t) t := by
        intro j
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hterm, hkronecker, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]
      simp only [ite_true]
    have hrhs : ∑ k : Fin 3, (spatialJacobian xMap xhat t)⁻¹ k i *
        (-partialX k (pullbackScalar xMap p) xhat t) =
        -partialX i p (xMap xhat t) t := by
      have hrewrite :
          (∑ k : Fin 3, (spatialJacobian xMap xhat t)⁻¹ k i *
            (-partialX k (pullbackScalar xMap p) xhat t)) =
          ∑ k : Fin 3, ∑ j : Fin 3,
            -((spatialJacobian xMap xhat t)⁻¹ k i *
              (spatialJacobian xMap xhat t j k * partialX j p (xMap xhat t) t)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hp_chain k, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [hrewrite, Finset.sum_comm]
      have hterm : ∀ j : Fin 3,
          (∑ k : Fin 3, -((spatialJacobian xMap xhat t)⁻¹ k i *
            (spatialJacobian xMap xhat t j k * partialX j p (xMap xhat t) t))) =
            -((∑ k : Fin 3,
              spatialJacobian xMap xhat t j k * (spatialJacobian xMap xhat t)⁻¹ k i) *
              partialX j p (xMap xhat t) t) := by
        intro j
        rw [Finset.sum_neg_distrib, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_neg_distrib]
      congr 1
      simp only [hkronecker, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [← hlhs, hsum, hrhs]

/-- End-to-end equivalence between Eulerian and pseudo-Lagrangian incompressible Euler equations
starting directly from smooth invertible actual and reference Lagrangian motions
(`xAct ↔ xActInv`, `xRef ↔ xRefInv`) and velocities `\eqref{velocities}`, discharging the material
derivative identity via `materialDeriv_eulerian_eq_ref`. -/
theorem eulerEqs_iff_pseudoLagrangianEulerEqs_of_motions
    {xAct xActInv xRef xRefInv u uHat : VectorField} {p : ScalarField} {xhat : Coord3} {t : ℝ}
    (hAct_left : ∀ X s, xActInv (xAct X s) s = X)
    (hAct_right : ∀ x s, xAct (xActInv x s) s = x)
    (hRef_left : ∀ X s, xRefInv (xRef X s) s = X)
    (hRef_right : ∀ xhat' s, xRef (xRefInv xhat' s) s = xhat')
    (hxAct_t : DifferentiableAt ℝ (fun s ↦ xAct (xRefInv xhat t) s) t)
    (hxRef_t : DifferentiableAt ℝ (fun s ↦ xRef (xRefInv xhat t) s) t)
    (hxMap : DifferentiableAt ℝ (fun y ↦ inducedActualToRef xAct xRefInv y t) xhat)
    (hxMapInv : DifferentiableAt ℝ (fun y ↦ inducedActualToRef xRef xActInv y t)
      (inducedActualToRef xAct xRefInv xhat t))
    (hp : DifferentiableAt ℝ (fun y ↦ p y t) (inducedActualToRef xAct xRefInv xhat t))
    (hu : ∀ i : Fin 3, DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ u q.1 q.2 i)
      (inducedActualToRef xAct xRefInv xhat t, t))
    (huPull : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun q : Coord3 × ℝ ↦ pullbackScalar (inducedActualToRef xAct xRefInv) (fun y s ↦ u y s i)
        q.1 q.2) (xhat, t))
    (hu_vel : ∀ X s, u (xAct X s) s = lagrangianVelocity xAct X s)
    (huHat_vel : ∀ X s, uHat (xRef X s) s = lagrangianVelocity xRef X s) :
    IncompressibleEulerEqs u p (inducedActualToRef xAct xRefInv xhat t) t ↔
      PseudoLagrangianEulerEqs (inducedActualToRef xAct xRefInv) uHat
        (pullbackVector (inducedActualToRef xAct xRefInv) u)
        (pullbackScalar (inducedActualToRef xAct xRefInv) p) xhat t := by
  let xMap := inducedActualToRef xAct xRefInv
  let xMapInv := inducedActualToRef xRef xActInv
  let X0 := xRefInv xhat t
  have hxMap_eq : xMap xhat t = xAct X0 t := (rfl)
  have hxRef_eq : xRef X0 t = xhat := hRef_right xhat t
  have hLeft : ∀ᶠ y in nhds xhat, xMapInv (xMap y t) t = y :=
    Filter.Eventually.of_forall fun y ↦ inducedActualToRef_right_inv hAct_left hRef_right y t
  have hRight : ∀ᶠ z in nhds (xMap xhat t), xMap (xMapInv z t) t = z :=
    Filter.Eventually.of_forall fun z ↦ inducedActualToRef_left_inv hAct_right hRef_left z t
  have hu_x : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u y t i) (xMap xhat t) := fun i ↦ by
    have hpair : DifferentiableAt ℝ (fun y : Coord3 ↦ (y, t)) (xMap xhat t) :=
      differentiableAt_id.prodMk (differentiableAt_const t)
    exact (hu i).comp (xMap xhat t) hpair
  have hMat : ∀ i : Fin 3,
      materialDeriv uHat (fun y s ↦ pullbackVector xMap u y s i) xhat t =
        materialDeriv u (fun y s ↦ u y s i) (xMap xhat t) t := by
    intro i
    have hEq := materialDeriv_eulerian_eq_ref (Φ := fun y s ↦ u y s i)
      (xAct := xAct) (xRef := xRef) (xMap := xMap) (u := u) (uHat := uHat)
      (X := X0) (t := t)
      (by simpa [hxMap_eq] using hu i)
      (by simpa [hxRef_eq, xMap] using huPull i)
      hxAct_t hxRef_t
      (fun s ↦ by simp only [xMap, inducedActualToRef_apply, hRef_left X0 s])
      (hu_vel X0 t) (huHat_vel X0 t)
    have hEq1 : materialDeriv uHat (fun y s ↦ pullbackVector xMap u y s i) xhat t =
        materialDeriv uHat (pullbackScalar xMap fun y s ↦ u y s i) (xRef X0 t) t := by
      simp only [hxRef_eq]
      congr 1
    exact hEq1.trans (hEq.symm.trans (by rw [hxMap_eq]))
  exact eulerEqs_iff_pseudoLagrangianEulerEqs hxMap hxMapInv hLeft hRight hp hu_x hMat

end Papers.arxiv_2601_13237
