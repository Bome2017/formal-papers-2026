module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Kristian Jenssen, "Cumulative Euler
   flows", arXiv:2604.22073v1, https://arxiv.org/abs/2604.22073v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22073.EulerSystem
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Lagrangian Formulation and Equation of Motion for Ideal Polytropic Euler Flows

Formalization of Sections 3 and 4 (`\label{eul_flws}`, Subsection
`\label{rho_and_p}`) of Helge Kristian Jenssen, *Cumulative Euler flows* (`arXiv:2604.22073v1`).

We define the spatial Jacobian matrix `jacobianMatrix`, Jacobian determinant `jacobianDet`,
Eulerian velocity induced by a motion `lagrangianVelocity`, and the Lagrangian equation of motion
`IsLagrangianEOM` with prescribed reference density and pressure profiles. Using Schwarz symmetry
of mixed partial derivatives and Jacobi's formula (`TauCeti.Analysis.Calculus.FDeriv.Det.Basic`),
we prove Euler's expansion formula `\label{J_deriv}`, Lemma 3.1, the
Lagrangian solutions of the thermodynamic transport equations (`\label{rho_formula}`–
`\label{S_formula}`), the equivalence between Eulerian momentum conservation and the Lagrangian
EOM, and Galilean invariance (Remark 4.1).

## Main declarations

- `jacobianMatrix`, `jacobianDet`, `lagrangianVelocity`, `IsLagrangianEOM`: Lagrangian motion
  objects and the closed Lagrangian equation of motion.
- `jacobianMatrix_inverse`: inverse Jacobian relation.
- `hasDerivAt_comp_motion_scalar`, `hasDerivAt_comp_motion_vec`: convective derivative along
  particle trajectories.
- `hasDerivAt_jacobianMatrix_entry`, `hasDerivAt_jacobianDet`: entrywise Jacobian evolution and
  Euler's expansion formula $\dot{J} = J\,\mathrm{div}_{\mathbf{x}} \mathbf{u}$.
- `lemma_scalar_pde`, `lemma_scalar_pde_of_contDiff`: Lemma 3.1.
- `lagrangian_rho_solves_mass`, `lagrangian_eps_solves_intEnergy`, `lagrangian_p_solves_pressure`,
  `lagrangian_S_solves_entropy`, `lagrangian_idealGas_eos_preserved`: thermodynamic field solutions
  (`\label{rho_formula}`–`\label{S_formula}`).
- `gradient_pressure_pullback`, `isLagrangianEOM_iff_eulerMomentum`: pressure gradient pullback
  and equivalence with the Eulerian momentum equation.
- `isLagrangianEOM_galilean_shift`: Galilean invariance of the Lagrangian EOM (Remark 4.1).

## Source correspondence

Corresponds to `Cumulative_Euler_flows.tex` (`arXiv:2604.22073v1`),
Sections 3–4 (lines 402–608):
- `\label{inverse}`, `\label{jacs}`: `jacobianMatrix_inverse`.
- `\label{u1}`, `\label{u2}`: `lagrangianVelocity`, `lagrangianVelocity_apply`.
- `\label{lagr_vf}`, `\label{conv_lagr}`: `hasDerivAt_comp_motion_scalar`,
  `hasDerivAt_comp_motion_vec`.
- `\label{J}`, `\label{J_deriv}`: `jacobianDet`, `hasDerivAt_jacobianDet`.
- Lemma `\label{scalar_pde}`: `lemma_scalar_pde`,
  `lemma_scalar_pde_of_contDiff`.
- `\label{rho_formula}`–`\label{S_formula}`: `lagrangian_rho_solves_mass`,
  `lagrangian_eps_solves_intEnergy`, `lagrangian_p_solves_pressure`,
  `lagrangian_S_solves_entropy`, `lagrangian_idealGas_eos_preserved`.
- `\label{grad_p_p_given}`, `\label{eom_lagr_rho_p}`:
  `gradient_pressure_pullback`, `IsLagrangianEOM`, `isLagrangianEOM_iff_eulerMomentum`.
- Remark `\label{Gal_inv}`: `isLagrangianEOM_galilean_shift`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_22073

open CompressibleEuler Filter Topology
open scoped Matrix

/-! ### Jacobian matrices, inverses, and particle-trajectory derivatives (Section 3) -/

section JacobianCalculus

/-- Spatial Jacobian matrix $(D_{\mathbf{y}} \mathbf{F}(\mathbf{y}))_{ij} =
\partial_{y_j} F_i(\mathbf{y})$ for $\mathbf{F} : \mathbb{R}^n \to \mathbb{R}^n$. -/
def jacobianMatrix {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ F y (EuclideanSpace.single j 1)).ofLp i

theorem jacobianMatrix_apply {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianMatrix F y i j = (fderiv ℝ F y (EuclideanSpace.single j 1)).ofLp i := by rfl

/-- The action of `jacobianMatrix F y` on column vectors agrees with the Fréchet derivative. -/
theorem jacobianMatrix_mulVec {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (jacobianMatrix F y *ᵥ v.ofLp) i = (fderiv ℝ F y v).ofLp i := by
  rw [Matrix.mulVec, dotProduct, fderiv_vec_apply_coord]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jacobianMatrix_apply]

/-- The trace of `jacobianMatrix v x` equals `spatialDiv v x`. -/
theorem trace_jacobianMatrix {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix v x).trace = spatialDiv v x := by
  rw [Matrix.trace, spatialDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, jacobianMatrix_apply]

/-- Chain rule for `jacobianMatrix`: $D(G \circ F)(\mathbf{y}) = DG(F(\mathbf{y})) DF(\mathbf{y})$.
-/
theorem jacobianMatrix_comp {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)}
    (hG : DifferentiableAt ℝ G (F y)) (hF : DifferentiableAt ℝ F y) :
    jacobianMatrix (G ∘ F) y = jacobianMatrix G (F y) * jacobianMatrix F y := by
  ext i j
  rw [jacobianMatrix_apply, Matrix.mul_apply, fderiv_comp y hG hF,
    ContinuousLinearMap.comp_apply, fderiv_vec_apply_coord]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [jacobianMatrix_apply, jacobianMatrix_apply]

/-- The Jacobian matrix of the identity map is the identity matrix. -/
@[simp]
theorem jacobianMatrix_id {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y = 1 := by
  ext i j
  rw [jacobianMatrix_apply, fderiv_id, ContinuousLinearMap.id_apply, Matrix.one_apply]
  change Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) i = _
  simp [Pi.single_apply]

/-- Adding a spatially constant vector leaves `jacobianMatrix` invariant. -/
theorem jacobianMatrix_add_const {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c y : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (fun z ↦ F z + c) y = jacobianMatrix F y := by
  ext i j
  rw [jacobianMatrix_apply, jacobianMatrix_apply, fderiv_add_const]

/-- Inverse Jacobian identity: if $\mathbf{Y}(\mathbf{X}(\mathbf{z})) = \mathbf{z}$
near $\mathbf{y}$, then $D_{\mathbf{x}}\mathbf{Y}(\mathbf{X}(\mathbf{y})) =
(D_{\mathbf{y}}\mathbf{X}(\mathbf{y}))^{-1}$. -/
theorem jacobianMatrix_inverse {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)}
    (hXY : ∀ᶠ z in 𝓝 y, Y (X z) = z)
    (hX : DifferentiableAt ℝ X y) (hY : DifferentiableAt ℝ Y (X y)) :
    jacobianMatrix Y (X y) * jacobianMatrix X y = 1 ∧
      jacobianMatrix Y (X y) = (jacobianMatrix X y)⁻¹ := by
  have hcomp_eq : jacobianMatrix (Y ∘ X) y = 1 := by
    have hfd : fderiv ℝ (Y ∘ X) y = fderiv ℝ id y :=
      Filter.EventuallyEq.fderiv_eq hXY
    ext i j
    rw [jacobianMatrix_apply, hfd, ← jacobianMatrix_apply, jacobianMatrix_id]
  have hmul : jacobianMatrix Y (X y) * jacobianMatrix X y = 1 := by
    rw [← jacobianMatrix_comp hY hX, hcomp_eq]
  exact ⟨hmul, Matrix.inv_eq_left_inv hmul |>.symm⟩

/-- Jacobian determinant $J(t, \mathbf{y}) = \det D_{\mathbf{y}} \mathbf{X}(t, \mathbf{y})$. -/
def jacobianDet {n : ℕ}
    (X : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (jacobianMatrix (X t) y).det

theorem jacobianDet_def {n : ℕ}
    (X : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    jacobianDet X t y = (jacobianMatrix (X t) y).det := by rfl

/-- Eulerian velocity field $\mathbf{u}(t, \mathbf{x}) = \dot{\mathbf{X}}(t, \mathbf{Y}(t,
\mathbf{x}))$ associated with a motion $\mathbf{X}$ and its spatial inverse $\mathbf{Y}$. -/
def lagrangianVelocity {n : ℕ}
    (X Y : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  deriv (fun τ ↦ X τ (Y t x)) t

theorem lagrangianVelocity_def {n : ℕ}
    (X Y : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianVelocity X Y t x = deriv (fun τ ↦ X τ (Y t x)) t := by rfl

/-- Evaluation of the Eulerian velocity along a particle trajectory:
$\mathbf{u}(t, \mathbf{X}(t, \mathbf{y})) = \dot{\mathbf{X}}(t, \mathbf{y})$. -/
theorem lagrangianVelocity_apply {n : ℕ}
    {X Y : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hinv : Y t (X t y) = y) :
    lagrangianVelocity X Y t (X t y) = deriv (fun τ ↦ X τ y) t := by
  rw [lagrangianVelocity_def, hinv]

/-- Time derivative of a scalar field evaluated along a particle trajectory equals its convective
derivative (`\label{conv_lagr}` for scalars). -/
theorem hasDerivAt_comp_motion_scalar {n : ℕ}
    {X u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, X t y))
    (hX : DifferentiableAt ℝ (fun τ ↦ X τ y) t)
    (hu : u t (X t y) = deriv (fun τ ↦ X τ y) t) :
    HasDerivAt (fun τ ↦ φ τ (X τ y)) (convectiveDerivScalar u φ t (X t y)) t := by
  have hpair : HasDerivAt (fun τ ↦ (τ, X τ y)) (1, deriv (fun τ ↦ X τ y) t) t :=
    (hasDerivAt_id t).prodMk hX.hasDerivAt
  have hcomp := hφ.hasFDerivAt.comp_hasDerivAt t hpair
  have hdt : deriv (fun τ ↦ φ τ (X t y)) t = fderiv ℝ (Function.uncurry φ) (t, X t y) (1, 0) := by
    have h1 : HasDerivAt (fun τ ↦ (τ, X t y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (X t y))
    exact (hφ.hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hdx : fderiv ℝ (φ t) (X t y) (u t (X t y)) =
      fderiv ℝ (Function.uncurry φ) (t, X t y) (0, u t (X t y)) := by
    have h2 : HasFDerivAt (fun z ↦ (t, z)) (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
        (X t y) := (hasFDerivAt_const t (X t y)).prodMk (hasFDerivAt_id (X t y))
    have hc : HasFDerivAt (φ t) ((fderiv ℝ (Function.uncurry φ) (t, X t y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) (X t y) :=
      hφ.hasFDerivAt.comp (X t y) h2
    have hval := ContinuousLinearMap.ext_iff.mp hc.fderiv (u t (X t y))
    simpa [ContinuousLinearMap.comp_apply] using hval
  have heq : fderiv ℝ (Function.uncurry φ) (t, X t y) (1, deriv (fun τ ↦ X τ y) t) =
      convectiveDerivScalar u φ t (X t y) := by
    rw [convectiveDerivScalar_def, hdt, hdx, hu, ← map_add]
    congr 1
    ext <;> simp
  rwa [heq] at hcomp

/-- Time derivative of a vector field evaluated along a particle trajectory equals its convective
derivative. -/
theorem hasDerivAt_comp_motion_vec {n : ℕ}
    {X u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hv : DifferentiableAt ℝ (Function.uncurry v) (t, X t y))
    (hX : DifferentiableAt ℝ (fun τ ↦ X τ y) t)
    (hu : u t (X t y) = deriv (fun τ ↦ X τ y) t) :
    HasDerivAt (fun τ ↦ v τ (X τ y)) (convectiveDerivVec u v t (X t y)) t := by
  have hpair : HasDerivAt (fun τ ↦ (τ, X τ y)) (1, deriv (fun τ ↦ X τ y) t) t :=
    (hasDerivAt_id t).prodMk hX.hasDerivAt
  have hcomp := hv.hasFDerivAt.comp_hasDerivAt t hpair
  have hdt : deriv (fun τ ↦ v τ (X t y)) t = fderiv ℝ (Function.uncurry v) (t, X t y) (1, 0) := by
    have h1 : HasDerivAt (fun τ ↦ (τ, X t y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (X t y))
    exact (hv.hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hdx : fderiv ℝ (v t) (X t y) (u t (X t y)) =
      fderiv ℝ (Function.uncurry v) (t, X t y) (0, u t (X t y)) := by
    have h2 : HasFDerivAt (fun z ↦ (t, z)) (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
        (X t y) := (hasFDerivAt_const t (X t y)).prodMk (hasFDerivAt_id (X t y))
    have hc : HasFDerivAt (v t) ((fderiv ℝ (Function.uncurry v) (t, X t y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) (X t y) :=
      hv.hasFDerivAt.comp (X t y) h2
    have hval := ContinuousLinearMap.ext_iff.mp hc.fderiv (u t (X t y))
    simpa [ContinuousLinearMap.comp_apply] using hval
  have heq : fderiv ℝ (Function.uncurry v) (t, X t y) (1, deriv (fun τ ↦ X τ y) t) =
      convectiveDerivVec u v t (X t y) := by
    rw [convectiveDerivVec_def, hdt, hdx, hu, ← map_add]
    congr 1
    ext <;> simp
  rwa [heq] at hcomp

/-- Entrywise time derivative of the spatial Jacobian matrix of a $C^2$ motion:
$\frac{\partial}{\partial t}(D_{\mathbf{y}} \mathbf{X})_{ij} =
((D_{\mathbf{x}} \mathbf{u}|_{\mathbf{X}}) \cdot D_{\mathbf{y}} \mathbf{X})_{ij}$. -/
theorem hasDerivAt_jacobianMatrix_entry {n : ℕ}
    {X u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 (Function.uncurry X) (t, y))
    (hu_eq : ∀ᶠ z in 𝓝 y, u t (X t z) = deriv (fun τ ↦ X τ z) t)
    (hu_diff : DifferentiableAt ℝ (u t) (X t y)) (i j : Fin n) :
    HasDerivAt (fun τ ↦ jacobianMatrix (X τ) y i j)
      ((jacobianMatrix (u t) (X t y) * jacobianMatrix (X t) y) i j) t := by
  let F := Function.uncurry X
  have hF_diff_ev : ∀ᶠ p in 𝓝 (t, y), DifferentiableAt ℝ F p :=
    (hX.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually
      (by simp) |>.mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hF_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ F) (t, y) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) (t, y) := hX.fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ F (t, y) := hX.isSymmSndFDerivAt (by simp)
  have hX_y_diff : DifferentiableAt ℝ (X t) y := by
    have hF0 : DifferentiableAt ℝ F (t, y) := hX.differentiableAt (by norm_num)
    have hinr : DifferentiableAt ℝ (fun z ↦ (t, z)) y :=
      (differentiableAt_const t).prodMk differentiableAt_id
    exact hF0.comp y hinr
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  -- Identify `τ ↦ fderiv ℝ (X τ) y ej` near `t` with `τ ↦ fderiv ℝ F (τ, y) (0, ej)`.
  have h_ev_t : (fun τ ↦ fderiv ℝ (X τ) y ej) =ᶠ[𝓝 t]
      (fun τ ↦ fderiv ℝ F (τ, y) (0, ej)) := by
    have hcont : ContinuousAt (fun τ ↦ (τ, y)) t :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds hF_diff_ev] with τ hτ
    have h2 : HasFDerivAt (fun z ↦ (τ, z))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) y :=
      (hasFDerivAt_const τ y).prodMk (hasFDerivAt_id y)
    have hc : HasFDerivAt (X τ) ((fderiv ℝ F (τ, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) y :=
      hτ.hasFDerivAt.comp y h2
    simpa [ContinuousLinearMap.comp_apply] using ContinuousLinearMap.ext_iff.mp hc.fderiv ej
  -- Differentiate `τ ↦ fderiv ℝ F (τ, y) (0, ej)` at `t`.
  have h_ev_map : HasDerivAt (fun τ ↦ fderiv ℝ F (τ, y) (0, ej))
      (fderiv ℝ (fderiv ℝ F) (t, y) (1, 0) (0, ej)) t := by
    have hpath : HasDerivAt (fun τ ↦ (τ, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hcomp := hF_fderiv_diff.hasFDerivAt.comp_hasDerivAt t hpath
    let eval : (ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (0, ej)
    exact eval.hasFDerivAt.comp_hasDerivAt t hcomp
  have h_dt : HasDerivAt (fun τ ↦ fderiv ℝ (X τ) y ej)
      (fderiv ℝ (fderiv ℝ F) (t, y) (1, 0) (0, ej)) t :=
    h_ev_map.congr_of_eventuallyEq h_ev_t
  -- Identify `z ↦ u t (X t z)` near `y` with `z ↦ fderiv ℝ F (t, z) (1, 0)`.
  have h_ev_z : (fun z ↦ u t (X t z)) =ᶠ[𝓝 y] (fun z ↦ fderiv ℝ F (t, z) (1, 0)) := by
    have hcont : ContinuousAt (fun z ↦ (t, z)) y :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hu_eq, hcont.preimage_mem_nhds hF_diff_ev] with z huz hz
    rw [huz]
    have h1 : HasDerivAt (fun τ ↦ (τ, z)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact (hz.hasFDerivAt.comp_hasDerivAt t h1).deriv
  -- Differentiate both sides at `y` in direction `ej`.
  have h_dz_rhs : HasFDerivAt (fun z ↦ fderiv ℝ F (t, z) (1, 0))
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (1, 0)).comp
        ((fderiv ℝ (fderiv ℝ F) (t, y)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))))) y := by
    have hinr : HasFDerivAt (fun z ↦ (t, z))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) y :=
      (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
    have hcomp := hF_fderiv_diff.hasFDerivAt.comp y hinr
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (1, 0)).hasFDerivAt.comp y hcomp
  have h_dz_lhs : HasFDerivAt (fun z ↦ u t (X t z))
      ((fderiv ℝ (u t) (X t y)).comp (fderiv ℝ (X t) y)) y :=
    hu_diff.hasFDerivAt.comp y hX_y_diff.hasFDerivAt
  have h_fderiv_eq : fderiv ℝ (fun z ↦ u t (X t z)) y ej =
      fderiv ℝ (fderiv ℝ F) (t, y) (0, ej) (1, 0) := by
    have h1 : fderiv ℝ (fun z ↦ u t (X t z)) y =
        fderiv ℝ (fun z ↦ fderiv ℝ F (t, z) (1, 0)) y :=
      Filter.EventuallyEq.fderiv_eq h_ev_z
    rw [h1, h_dz_rhs.fderiv]
    simp [ContinuousLinearMap.comp_apply]
  have h_chain_eq : fderiv ℝ (fun z ↦ u t (X t z)) y ej =
      fderiv ℝ (u t) (X t y) (fderiv ℝ (X t) y ej) := by
    rw [h_dz_lhs.fderiv, ContinuousLinearMap.comp_apply]
  have h_vec_eq : fderiv ℝ (fderiv ℝ F) (t, y) (1, 0) (0, ej) =
      fderiv ℝ (u t) (X t y) (fderiv ℝ (X t) y ej) := by
    rw [hsymm.eq (1, 0) (0, ej), ← h_fderiv_eq, h_chain_eq]
  have h_proj : HasDerivAt (fun τ ↦ (fderiv ℝ (X τ) y ej).ofLp i)
      (proj (fderiv ℝ (fderiv ℝ F) (t, y) (1, 0) (0, ej))) t :=
    proj.hasFDerivAt.comp_hasDerivAt t h_dt
  have h_val : proj (fderiv ℝ (fderiv ℝ F) (t, y) (1, 0) (0, ej)) =
      (jacobianMatrix (u t) (X t y) * jacobianMatrix (X t) y) i j := by
    rw [h_vec_eq]
    change (fderiv ℝ (u t) (X t y) (fderiv ℝ (X t) y ej)).ofLp i = _
    rw [fderiv_vec_apply_coord, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [jacobianMatrix_apply, jacobianMatrix_apply]
  rw [h_val] at h_proj
  exact h_proj

/-- Euler's expansion formula: for a $C^2$ motion $\mathbf{X}$ with invertible
spatial Jacobian and Eulerian velocity $\mathbf{u}$,
$\dot{J}(t, \mathbf{y}) = J(t, \mathbf{y})\,(\mathrm{div}_{\mathbf{x}} \mathbf{u})(t,
\mathbf{X}(t, \mathbf{y}))$. -/
theorem hasDerivAt_jacobianDet {n : ℕ}
    {X u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 (Function.uncurry X) (t, y))
    (hJ_ne : jacobianDet X t y ≠ 0)
    (hu_eq : ∀ᶠ z in 𝓝 y, u t (X t z) = deriv (fun τ ↦ X τ z) t)
    (hu_diff : DifferentiableAt ℝ (u t) (X t y)) :
    HasDerivAt (fun τ ↦ jacobianDet X τ y)
      (jacobianDet X t y * spatialDiv (u t) (X t y)) t := by
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedSpace
  have hunit : IsUnit (jacobianMatrix (X t) y).det := isUnit_iff_ne_zero.mpr hJ_ne
  have hdet := Matrix.hasFDerivAt_det hunit
  have hdecomp : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
    intro M
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hmat : HasDerivAt (fun τ ↦ jacobianMatrix (X τ) y)
      (jacobianMatrix (u t) (X t y) * jacobianMatrix (X t) y) t := by
    have hsum : HasDerivAt
        (fun τ ↦ ∑ i : Fin n, ∑ j : Fin n,
          jacobianMatrix (X τ) y i j • Matrix.single i j (1 : ℝ))
        (∑ i : Fin n, ∑ j : Fin n,
          (jacobianMatrix (u t) (X t y) * jacobianMatrix (X t) y) i j •
            Matrix.single i j (1 : ℝ)) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_jacobianMatrix_entry hX hu_eq hu_diff i j).smul_const
          (Matrix.single i j (1 : ℝ))
    have hfun : (fun τ ↦ ∑ i : Fin n, ∑ j : Fin n,
        jacobianMatrix (X τ) y i j • Matrix.single i j (1 : ℝ)) =
        (fun τ ↦ jacobianMatrix (X τ) y) := by
      ext τ i j; exact (congrFun (congrFun (hdecomp (jacobianMatrix (X τ) y)) i) j).symm
    rw [hfun, ← hdecomp (jacobianMatrix (u t) (X t y) * jacobianMatrix (X t) y)] at hsum
    exact hsum
  have hcomp := hdet.comp_hasDerivAt t hmat
  have hval : (jacobianMatrix (X t) y).det *
      Matrix.trace ((jacobianMatrix (X t) y)⁻¹ *
        (jacobianMatrix (u t) (X t y) * jacobianMatrix (X t) y)) =
      jacobianDet X t y * spatialDiv (u t) (X t y) := by
    rw [jacobianDet_def, ← trace_jacobianMatrix]
    congr 1
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  change HasDerivAt (Matrix.det ∘ fun τ ↦ jacobianMatrix (X τ) y) _ t
  convert hcomp using 1
  simp only [smul_apply, smul_eq_mul]
  exact hval.symm

/-- Lemma 3.1: given a motion $\mathbf{X}$ satisfying Euler's expansion
formula with positive Jacobian $J(t, \mathbf{y}) > 0$ and a Lagrangian scalar profile
$\bar{\varphi}(\mathbf{y})$, the modulated Eulerian field
$\varphi(t, \mathbf{X}(t, \mathbf{y})) = J(t, \mathbf{y})^{-\alpha} \bar{\varphi}(\mathbf{y})$
solves the transport PDE $\frac{D\varphi}{Dt} + \alpha\,\varphi\,\mathrm{div}\,
\mathbf{u} = 0$. -/
theorem lemma_scalar_pde {n : ℕ}
    {X u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {α t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hJ_pos : 0 < jacobianDet X t y)
    (hJ_deriv : HasDerivAt (fun τ ↦ jacobianDet X τ y)
      (jacobianDet X t y * spatialDiv (u t) (X t y)) t)
    (hφ_def : ∀ᶠ τ in 𝓝 t, φ τ (X τ y) = (jacobianDet X τ y) ^ (-α) * φBar y)
    (hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t, X t y))
    (hX_diff : DifferentiableAt ℝ (fun τ ↦ X τ y) t)
    (hu : u t (X t y) = deriv (fun τ ↦ X τ y) t) :
    convectiveDerivScalar u φ t (X t y) +
      α * (φ t (X t y) * spatialDiv (u t) (X t y)) = 0 := by
  have hL := hasDerivAt_comp_motion_scalar hφ_diff hX_diff hu
  have hJ_ne : jacobianDet X t y ≠ 0 := hJ_pos.ne'
  have hrpow := hJ_deriv.rpow_const (p := -α) (Or.inl hJ_ne)
  have hR := hrpow.mul_const (φBar y)
  have hR' := hR.congr_of_eventuallyEq hφ_def
  have heq := hL.unique hR'
  have hφ_at : φ t (X t y) = (jacobianDet X t y) ^ (-α) * φBar y := hφ_def.self_of_nhds
  have hpow_simp : (jacobianDet X t y) ^ (-α - 1) * jacobianDet X t y =
      (jacobianDet X t y) ^ (-α) := by
    calc (jacobianDet X t y) ^ (-α - 1) * jacobianDet X t y
        = (jacobianDet X t y) ^ (-α - 1) * (jacobianDet X t y) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (jacobianDet X t y) ^ ((-α - 1) + 1) := (Real.rpow_add hJ_pos _ _).symm
      _ = (jacobianDet X t y) ^ (-α) := by ring_nf
  rw [heq, hφ_at]
  calc jacobianDet X t y * spatialDiv (u t) (X t y) * -α * (jacobianDet X t y) ^ (-α - 1) *
          φBar y + α * ((jacobianDet X t y) ^ (-α) * φBar y * spatialDiv (u t) (X t y))
      = -α * ((jacobianDet X t y) ^ (-α - 1) * jacobianDet X t y) * spatialDiv (u t) (X t y) *
          φBar y + α * ((jacobianDet X t y) ^ (-α) * φBar y * spatialDiv (u t) (X t y)) := by
        ring
    _ = 0 := by rw [hpow_simp]; ring

/-- Self-contained version of Lemma 3.1 assuming $C^2$ regularity of the
motion $\mathbf{X}$ directly (discharging Euler's expansion formula `\label{J_deriv}`). -/
theorem lemma_scalar_pde_of_contDiff {n : ℕ}
    {X u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {φBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {α t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 (Function.uncurry X) (t, y))
    (hJ_pos : 0 < jacobianDet X t y)
    (hu_eq : ∀ᶠ z in 𝓝 y, u t (X t z) = deriv (fun τ ↦ X τ z) t)
    (hu_diff : DifferentiableAt ℝ (u t) (X t y))
    (hφ_def : ∀ᶠ τ in 𝓝 t, φ τ (X τ y) = (jacobianDet X τ y) ^ (-α) * φBar y)
    (hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t, X t y)) :
    convectiveDerivScalar u φ t (X t y) +
      α * (φ t (X t y) * spatialDiv (u t) (X t y)) = 0 := by
  have hX_t : DifferentiableAt ℝ (fun τ ↦ X τ y) t := by
    have hF0 : DifferentiableAt ℝ (Function.uncurry X) (t, y) := hX.differentiableAt (by norm_num)
    have hpath : DifferentiableAt ℝ (fun τ ↦ (τ, y)) t :=
      differentiableAt_id.prodMk (differentiableAt_const y)
    exact hF0.comp t hpath
  exact lemma_scalar_pde hJ_pos (hasDerivAt_jacobianDet hX hJ_pos.ne' hu_eq hu_diff)
    hφ_def hφ_diff hX_t hu_eq.self_of_nhds

end JacobianCalculus

/-! ### Thermodynamic field solutions and the Lagrangian EOM (Section 4) -/

section LagrangianEOM

/-- Density formula (`\label{rho_formula}`, $\alpha = 1$) solves mass conservation.
-/
theorem lagrangian_rho_solves_mass {n : ℕ}
    {X u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {ρBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hJ_pos : 0 < jacobianDet X t y)
    (hJ_deriv : HasDerivAt (fun τ ↦ jacobianDet X τ y)
      (jacobianDet X t y * spatialDiv (u t) (X t y)) t)
    (hρ_def : ∀ᶠ τ in 𝓝 t, ρ τ (X τ y) = (jacobianDet X τ y)⁻¹ * ρBar y)
    (hρ_diff : DifferentiableAt ℝ (Function.uncurry ρ) (t, X t y))
    (hX_diff : DifferentiableAt ℝ (fun τ ↦ X τ y) t)
    (hu : u t (X t y) = deriv (fun τ ↦ X τ y) t) :
    convectiveDerivScalar u ρ t (X t y) + ρ t (X t y) * spatialDiv (u t) (X t y) = 0 := by
  have hρ_pow : ∀ᶠ τ in 𝓝 t, ρ τ (X τ y) = (jacobianDet X τ y) ^ (-(1 : ℝ)) * ρBar y := by
    filter_upwards [hρ_def] with τ hτ
    simpa [Real.rpow_neg_one] using hτ
  simpa [one_mul] using lemma_scalar_pde hJ_pos hJ_deriv hρ_pow hρ_diff hX_diff hu

/-- Internal energy formula (`\label{eps_formula}`, $\alpha = \gamma - 1$) solves the ideal-gas
internal energy equation. -/
theorem lagrangian_eps_solves_intEnergy {n : ℕ}
    {X u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ε : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {εBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hJ_pos : 0 < jacobianDet X t y)
    (hJ_deriv : HasDerivAt (fun τ ↦ jacobianDet X τ y)
      (jacobianDet X t y * spatialDiv (u t) (X t y)) t)
    (hε_def : ∀ᶠ τ in 𝓝 t, ε τ (X τ y) = (jacobianDet X τ y) ^ (1 - γ) * εBar y)
    (hε_diff : DifferentiableAt ℝ (Function.uncurry ε) (t, X t y))
    (hX_diff : DifferentiableAt ℝ (fun τ ↦ X τ y) t)
    (hu : u t (X t y) = deriv (fun τ ↦ X τ y) t) :
    convectiveDerivScalar u ε t (X t y) +
      (γ - 1) * ε t (X t y) * spatialDiv (u t) (X t y) = 0 := by
  have hε_pow : ∀ᶠ τ in 𝓝 t, ε τ (X τ y) = (jacobianDet X τ y) ^ (-(γ - 1)) * εBar y := by
    filter_upwards [hε_def] with τ hτ
    simpa [neg_sub] using hτ
  simpa [mul_assoc] using lemma_scalar_pde hJ_pos hJ_deriv hε_pow hε_diff hX_diff hu

/-- Pressure formula (`\label{p_formula}`, $\alpha = \gamma$) solves the ideal-gas pressure
equation. -/
theorem lagrangian_p_solves_pressure {n : ℕ}
    {X u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {pBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hJ_pos : 0 < jacobianDet X t y)
    (hJ_deriv : HasDerivAt (fun τ ↦ jacobianDet X τ y)
      (jacobianDet X t y * spatialDiv (u t) (X t y)) t)
    (hp_def : ∀ᶠ τ in 𝓝 t, p τ (X τ y) = (jacobianDet X τ y) ^ (-γ) * pBar y)
    (hp_diff : DifferentiableAt ℝ (Function.uncurry p) (t, X t y))
    (hX_diff : DifferentiableAt ℝ (fun τ ↦ X τ y) t)
    (hu : u t (X t y) = deriv (fun τ ↦ X τ y) t) :
    convectiveDerivScalar u p t (X t y) +
      γ * p t (X t y) * spatialDiv (u t) (X t y) = 0 := by
  simpa [mul_assoc] using lemma_scalar_pde hJ_pos hJ_deriv hp_def hp_diff hX_diff hu

/-- Entropy formula (`\label{S_formula}`, $\alpha = 0$) solves entropy conservation. -/
theorem lagrangian_S_solves_entropy {n : ℕ}
    {X u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {SBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hJ_pos : 0 < jacobianDet X t y)
    (hJ_deriv : HasDerivAt (fun τ ↦ jacobianDet X τ y)
      (jacobianDet X t y * spatialDiv (u t) (X t y)) t)
    (hS_def : ∀ᶠ τ in 𝓝 t, S τ (X τ y) = SBar y)
    (hS_diff : DifferentiableAt ℝ (Function.uncurry S) (t, X t y))
    (hX_diff : DifferentiableAt ℝ (fun τ ↦ X τ y) t)
    (hu : u t (X t y) = deriv (fun τ ↦ X τ y) t) :
    convectiveDerivScalar u S t (X t y) = 0 := by
  have hS_pow : ∀ᶠ τ in 𝓝 t, S τ (X τ y) = (jacobianDet X τ y) ^ (-(0 : ℝ)) * SBar y := by
    filter_upwards [hS_def] with τ hτ
    simpa using hτ
  simpa using lemma_scalar_pde hJ_pos hJ_deriv hS_pow hS_diff hX_diff hu

/-- The Lagrangian thermodynamic formulas (`\label{rho_formula}`–`\label{p_formula}`) preserve the
ideal-gas equation of state $p = (\gamma - 1)\rho \varepsilon$. -/
theorem lagrangian_idealGas_eos_preserved {γ J ρBar εBar pBar : ℝ}
    (hJ_pos : 0 < J) (heos : pBar = polytropicPressure γ ρBar εBar) :
    J ^ (-γ) * pBar = polytropicPressure γ (J⁻¹ * ρBar) (J ^ (1 - γ) * εBar) := by
  rw [heos, polytropicPressure_def, polytropicPressure_def]
  have hpow : J⁻¹ * J ^ (1 - γ) = J ^ (-γ) := by
    rw [← Real.rpow_neg_one J, ← Real.rpow_add hJ_pos]
    congr 1; ring
  calc J ^ (-γ) * ((γ - 1) * ρBar * εBar)
      = (J⁻¹ * J ^ (1 - γ)) * ((γ - 1) * ρBar * εBar) := by rw [hpow]
    _ = (γ - 1) * (J⁻¹ * ρBar) * (J ^ (1 - γ) * εBar) := by ring

/-- Pressure gradient pullback identity: if
$p(t, \mathbf{X}(t, \mathbf{z})) = \bar{p}(\mathbf{z}) / J(t, \mathbf{z})^\gamma$ near $\mathbf{y}$
and $D_{\mathbf{y}} \mathbf{X}(t, \mathbf{y})$ is invertible, then
$(\nabla_{\mathbf{x}} p)^T|_{(t, \mathbf{X}(t, \mathbf{y}))} =
(D_{\mathbf{y}} \mathbf{X}(t, \mathbf{y}))^{-T}
(\nabla_{\mathbf{y}}(\bar{p}/J^\gamma))^T$. -/
theorem gradient_pressure_pullback {n : ℕ}
    {X : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin n) → ℝ} {γ t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hp_eq : ∀ᶠ z in 𝓝 y, p t (X t z) = pBar z / (jacobianDet X t z) ^ γ)
    (hX_diff : DifferentiableAt ℝ (X t) y)
    (hp_diff : DifferentiableAt ℝ (p t) (X t y))
    (hJ_ne : jacobianDet X t y ≠ 0) :
    (gradient (p t) (X t y)).ofLp =
      ((jacobianMatrix (X t) y)⁻¹)ᵀ *ᵥ
        (gradient (fun z ↦ pBar z / (jacobianDet X t z) ^ γ) y).ofLp := by
  have hcomp_diff : DifferentiableAt ℝ (fun z ↦ p t (X t z)) y := hp_diff.comp y hX_diff
  have hq_diff : DifferentiableAt ℝ (fun z ↦ pBar z / (jacobianDet X t z) ^ γ) y :=
    hcomp_diff.congr_of_eventuallyEq (hp_eq.mono fun _ h ↦ h.symm)
  have hchain : (jacobianMatrix (X t) y)ᵀ *ᵥ (gradient (p t) (X t y)).ofLp =
      (gradient (fun z ↦ pBar z / (jacobianDet X t z) ^ γ) y).ofLp := by
    ext j
    rw [Matrix.mulVec, dotProduct, gradient_coord_eq_partial hq_diff,
      ← Filter.EventuallyEq.fderiv_eq hp_eq]
    have hc : fderiv ℝ (fun z ↦ p t (X t z)) y (EuclideanSpace.single j 1) =
        fderiv ℝ (p t) (X t y) (fderiv ℝ (X t) y (EuclideanSpace.single j 1)) := by
      rw [show (fun z ↦ p t (X t z)) = p t ∘ X t from rfl, fderiv_comp y hp_diff hX_diff,
        ContinuousLinearMap.comp_apply]
    rw [hc, fderiv_scalar_eq_sum_partials]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, jacobianMatrix_apply, gradient_coord_eq_partial hp_diff]
  have hunit : IsUnit (jacobianMatrix (X t) y).det := isUnit_iff_ne_zero.mpr hJ_ne
  have hmul : ((jacobianMatrix (X t) y)⁻¹)ᵀ * (jacobianMatrix (X t) y)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.transpose_one]
  calc (gradient (p t) (X t y)).ofLp
      = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (gradient (p t) (X t y)).ofLp :=
        (Matrix.one_mulVec _).symm
    _ = (((jacobianMatrix (X t) y)⁻¹)ᵀ * (jacobianMatrix (X t) y)ᵀ) *ᵥ
          (gradient (p t) (X t y)).ofLp := by rw [hmul]
    _ = ((jacobianMatrix (X t) y)⁻¹)ᵀ *ᵥ
          ((jacobianMatrix (X t) y)ᵀ *ᵥ (gradient (p t) (X t y)).ofLp) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = ((jacobianMatrix (X t) y)⁻¹)ᵀ *ᵥ
          (gradient (fun z ↦ pBar z / (jacobianDet X t z) ^ γ) y).ofLp := by rw [hchain]

/-- The closed Lagrangian equation of motion for an ideal polytropic gas
with prescribed reference density $\bar{\rho}$ and pressure $\bar{p}$:
$\ddot{\mathbf{X}}(t, \mathbf{y}) = -\frac{J(t, \mathbf{y})}{\bar{\rho}(\mathbf{y})}
(D_{\mathbf{y}} \mathbf{X}(t, \mathbf{y}))^{-T}
(\nabla_{\mathbf{y}}(\bar{p}/J^\gamma))^T$. -/
def IsLagrangianEOM {n : ℕ} (γ : ℝ)
    (ρBar pBar : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  deriv (fun τ ↦ deriv (fun σ ↦ X σ y) τ) t =
    WithLp.toLp 2
      (-(jacobianDet X t y / ρBar y) •
        (((jacobianMatrix (X t) y)⁻¹)ᵀ *ᵥ
          (gradient (fun z ↦ pBar z / (jacobianDet X t z) ^ γ) y).ofLp))

@[simp]
theorem isLagrangianEOM_iff {n : ℕ} (γ : ℝ)
    (ρBar pBar : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    IsLagrangianEOM γ ρBar pBar X t y ↔
      deriv (fun τ ↦ deriv (fun σ ↦ X σ y) τ) t =
        WithLp.toLp 2
          (-(jacobianDet X t y / ρBar y) •
            (((jacobianMatrix (X t) y)⁻¹)ᵀ *ᵥ
              (gradient (fun z ↦ pBar z / (jacobianDet X t z) ^ γ) y).ofLp)) :=
  Iff.rfl

/-- Equivalence of the Eulerian momentum equation at
$(t, \mathbf{X}(t, \mathbf{y}))$ with the closed Lagrangian EOM at
$(t, \mathbf{y})$. -/
theorem isLagrangianEOM_iff_eulerMomentum {n : ℕ}
    {X u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρBar pBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hu_ev : ∀ᶠ τ in 𝓝 t, u τ (X τ y) = deriv (fun σ ↦ X σ y) τ)
    (hu_diff : DifferentiableAt ℝ (Function.uncurry u) (t, X t y))
    (hX_t_diff : DifferentiableAt ℝ (fun τ ↦ X τ y) t)
    (hX_y_diff : DifferentiableAt ℝ (X t) y)
    (hp_diff : DifferentiableAt ℝ (p t) (X t y))
    (hJ_ne : jacobianDet X t y ≠ 0)
    (hρ_eq : ρ t (X t y) = ρBar y / jacobianDet X t y)
    (hp_eq : ∀ᶠ z in 𝓝 y, p t (X t z) = pBar z / (jacobianDet X t z) ^ γ) :
    IsLagrangianEOM γ ρBar pBar X t y ↔
      convectiveDerivVec u u t (X t y) + (ρ t (X t y))⁻¹ • gradient (p t) (X t y) = 0 := by
  have hacc : deriv (fun τ ↦ deriv (fun σ ↦ X σ y) τ) t = convectiveDerivVec u u t (X t y) := by
    have hcomp := hasDerivAt_comp_motion_vec hu_diff hX_t_diff hu_ev.self_of_nhds
    have heq := Filter.EventuallyEq.deriv_eq hu_ev
    rw [← heq, hcomp.deriv]
  have hgrad := gradient_pressure_pullback hp_eq hX_y_diff hp_diff hJ_ne
  rw [isLagrangianEOM_iff, hacc, hρ_eq, inv_div]
  constructor
  · intro h
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hgrad]
    change (convectiveDerivVec u u t (X t y)).ofLp i =
      -(jacobianDet X t y / ρBar y) *
        (((jacobianMatrix (X t) y)⁻¹)ᵀ *ᵥ
          (gradient (fun z ↦ pBar z / (jacobianDet X t z) ^ γ) y).ofLp) i at hi
    rw [hi]; ring
  · intro h
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hgrad] at hi
    change (convectiveDerivVec u u t (X t y)).ofLp i =
      -(jacobianDet X t y / ρBar y) *
        (((jacobianMatrix (X t) y)⁻¹)ᵀ *ᵥ
          (gradient (fun z ↦ pBar z / (jacobianDet X t z) ^ γ) y).ofLp) i
    linarith

/-- Remark 4.1: Galilean invariance of the Lagrangian equation of motion. If $\mathbf{X}(t,
\mathbf{y})$ solves the Lagrangian EOM, then so does
$\mathbf{X}(t, \mathbf{y}) + \mathbf{X}_0 + t \mathbf{w}$ for any constant vectors
$\mathbf{X}_0, \mathbf{w} \in \mathbb{R}^n$. -/
theorem isLagrangianEOM_galilean_shift {n : ℕ}
    {γ t : ℝ} {ρBar pBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)}
    (X₀ w : EuclideanSpace ℝ (Fin n))
    (hX_diff : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (fun σ ↦ X σ y) τ)
    (hEOM : IsLagrangianEOM γ ρBar pBar X t y) :
    IsLagrangianEOM γ ρBar pBar (fun τ z ↦ X τ z + X₀ + τ • w) t y := by
  have hjac : ∀ τ z, jacobianMatrix (fun z' ↦ X τ z' + X₀ + τ • w) z = jacobianMatrix (X τ) z := by
    intro τ z
    have h1 : (fun z' ↦ X τ z' + X₀ + τ • w) = (fun z' ↦ X τ z' + (X₀ + τ • w)) := by
      ext z'; exact add_assoc _ _ _
    rw [h1, jacobianMatrix_add_const]
  have hJ : ∀ τ z, jacobianDet (fun σ z' ↦ X σ z' + X₀ + σ • w) τ z = jacobianDet X τ z := by
    intro τ z
    rw [jacobianDet_def, jacobianDet_def, hjac]
  have hvel : (fun τ ↦ deriv (fun σ ↦ X σ y + X₀ + σ • w) τ) =ᶠ[𝓝 t]
      (fun τ ↦ deriv (fun σ ↦ X σ y) τ + w) := by
    filter_upwards [hX_diff] with τ hτ
    have h1 : HasDerivAt (fun σ ↦ X σ y + X₀) (deriv (fun σ ↦ X σ y) τ) τ :=
      hτ.hasDerivAt.add_const X₀
    have h2 : HasDerivAt (fun σ ↦ σ • w) w τ := by
      simpa using (hasDerivAt_id τ).smul_const w
    exact (h1.add h2).deriv
  have hacc : deriv (fun τ ↦ deriv (fun σ ↦ X σ y + X₀ + σ • w) τ) t =
      deriv (fun τ ↦ deriv (fun σ ↦ X σ y) τ) t := by
    rw [Filter.EventuallyEq.deriv_eq hvel, deriv_add_const]
  rw [isLagrangianEOM_iff] at hEOM ⊢
  simp only [hacc, hJ, hjac]
  exact hEOM

end LagrangianEOM

end Papers.arxiv_2604_22073
