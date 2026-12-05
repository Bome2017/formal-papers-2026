module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Fundamental

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Three-Dimensional Rigid-Body Flows and Stresslet Fundamental Kernels

This module formalizes the three-dimensional Levi-Civita symbol, Euclidean cross product,
rigid-body boundary velocities, and stresslet velocity and pressure kernels on
`EuclideanSpace ℝ (Fin 3)` for exterior Stokes boundary integral formulations in Krantz, Matharu,
and Tornberg (`arXiv:2609.11778v1`), bridged to `TauCeti.PDE.IsHomogeneousStokesOn`.

## Main declarations

* `leviCivita3`, `euclidCross`, `rigidBodyVel`, `isHomogeneousStokesOn_rigidBodyVel`:
  three-dimensional Levi-Civita alternating symbol, Euclidean cross product, Lagrange identity,
  and rigid-body velocity fields solving the homogeneous Stokes equations on $\mathbb{R}^3$.
* `stressletTensor`, `stressletApply`, `stressletPress`, `abs_stresslet_numerator_le`,
  `norm_stressletApply_le`, `isHomogeneousStokesOn_stresslet`,
  `pointwiseDiv_stressletApply_target`, `pointwiseDiv_stressletApply_source`:
  stresslet tensor $\mathcal{T}_{ijk}(r) = -6 r_i r_j r_k / \|r\|^5$, contracted action,
  pressure kernel, index symmetry, $\mathrm{O}(3)$ equivariance, cubic numerator vanishing,
  $O(\|r\|^{-2})$ decay, $C^\infty$ regularity, classical homogeneous Stokes PDE satisfaction,
  and source/target divergence-freeness under standard Lean axioms.

## Source correspondence

* `\label{s:problem_setting}`, `\label{eq:no_slip_rigid_body}` —
  `leviCivita3`, `euclidCross`, `rigidBodyVel`, `isHomogeneousStokesOn_rigidBodyVel`.
* `\label{eq:dbl}`, `\label{ss:cancellation_study}` —
  `stressletTensor`, `stressletApply`, `stressletPress`, `abs_stresslet_numerator_le`,
  `norm_stressletApply_le`, `isHomogeneousStokesOn_stresslet`,
  `pointwiseDiv_stressletApply_source`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_11778

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

private lemma real_inner_fin_three (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma norm_sq_fin_three (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_fin_three]; ring

/-! ### Three-dimensional Levi-Civita symbol, cross product, and rigid-body flows -/

section CrossAndRigidBody

/-- Three-dimensional Levi-Civita alternating symbol $\varepsilon_{ijk}$ ($+1$ on even
permutations, $-1$ on odd permutations, `0` otherwise). -/
def leviCivita3 : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Characterization of `leviCivita3` on even and odd permutations. -/
theorem leviCivita3_def (i j k : Fin 3) :
    leviCivita3 i j k =
      if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
      else if (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (1, 0, 2) then -1
      else 0 := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

@[simp, grind =] theorem leviCivita3_zero_one_two : leviCivita3 0 1 2 = 1 := rfl
@[simp, grind =] theorem leviCivita3_one_two_zero : leviCivita3 1 2 0 = 1 := rfl
@[simp, grind =] theorem leviCivita3_two_zero_one : leviCivita3 2 0 1 = 1 := rfl
@[simp, grind =] theorem leviCivita3_zero_two_one : leviCivita3 0 2 1 = -1 := rfl
@[simp, grind =] theorem leviCivita3_two_one_zero : leviCivita3 2 1 0 = -1 := rfl
@[simp, grind =] theorem leviCivita3_one_zero_two : leviCivita3 1 0 2 = -1 := rfl
@[simp, grind =] theorem leviCivita3_self_first_second (i k : Fin 3) : leviCivita3 i i k = 0 := by
  fin_cases i <;> fin_cases k <;> rfl
@[simp, grind =] theorem leviCivita3_self_second_third (i j : Fin 3) : leviCivita3 i j j = 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] theorem leviCivita3_self_first_third (i j : Fin 3) : leviCivita3 i j i = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Antisymmetry of `leviCivita3` under swapping the first two indices. -/
theorem leviCivita3_swap_first_second (i j k : Fin 3) :
    leviCivita3 j i k = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

/-- Antisymmetry of `leviCivita3` under swapping the last two indices. -/
theorem leviCivita3_swap_second_third (i j k : Fin 3) :
    leviCivita3 i k j = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

/-- Antisymmetry of `leviCivita3` under swapping the first and third indices. -/
theorem leviCivita3_swap_first_third (i j k : Fin 3) :
    leviCivita3 k j i = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

/-- Cyclic invariance of `leviCivita3`. -/
theorem leviCivita3_cyclic (i j k : Fin 3) : leviCivita3 j k i = leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Euclidean cross product $u \times v$ on `EuclideanSpace ℝ (Fin 3)`. -/
def euclidCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Definitional unfolding of `euclidCross`. -/
theorem euclidCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v =
      !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := rfl

@[simp, grind =] theorem euclidCross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp, grind =] theorem euclidCross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp, grind =] theorem euclidCross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Coordinate expansion $(u \times v)_i = \sum_{j, k} \varepsilon_{ijk} u_j v_k$. -/
theorem euclidCross_apply (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    euclidCross u v i = ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u j * v k := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

@[simp, grind =] theorem euclidCross_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross 0 v = 0 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem euclidCross_zero_right (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u 0 = 0 := by ext i; fin_cases i <;> simp

/-- Additivity of `euclidCross` in its first argument. -/
theorem euclidCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ + u₂) v = euclidCross u₁ v + euclidCross u₂ v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Additivity of `euclidCross` in its second argument. -/
theorem euclidCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ + v₂) = euclidCross u v₁ + euclidCross u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Scalar homogeneity of `euclidCross` in its first argument. -/
theorem euclidCross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (c • u) v = c • euclidCross u v := by ext i; fin_cases i <;> simp <;> ring

/-- Scalar homogeneity of `euclidCross` in its second argument. -/
theorem euclidCross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (c • v) = c • euclidCross u v := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem euclidCross_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (-u) v = -euclidCross u v := by simpa using euclidCross_smul_left (-1 : ℝ) u v
@[simp, grind =] theorem euclidCross_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (-v) = -euclidCross u v := by simpa using euclidCross_smul_right (-1 : ℝ) u v

/-- Subtractivity of `euclidCross` in its first argument. -/
theorem euclidCross_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ - u₂) v = euclidCross u₁ v - euclidCross u₂ v := by
  rw [sub_eq_add_neg, euclidCross_add_left, euclidCross_neg_left, sub_eq_add_neg]

/-- Subtractivity of `euclidCross` in its second argument. -/
theorem euclidCross_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ - v₂) = euclidCross u v₁ - euclidCross u v₂ := by
  rw [sub_eq_add_neg, euclidCross_add_right, euclidCross_neg_right, sub_eq_add_neg]

/-- Skew-symmetry of the Euclidean cross product: $u \times v = -(v \times u)$. -/
theorem euclidCross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = -euclidCross v u := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem euclidCross_self (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u u = 0 := by ext i; fin_cases i <;> simp <;> ring

/-- Orthogonality of $u \times v$ to its first factor $u$. -/
@[simp, grind =] theorem inner_euclidCross_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross u v, u⟫_ℝ = 0 := by rw [real_inner_fin_three]; simp; ring

/-- Orthogonality of $u \times v$ to its second factor $v$. -/
@[simp, grind =] theorem inner_euclidCross_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross u v, v⟫_ℝ = 0 := by rw [real_inner_fin_three]; simp; ring

@[simp, grind =] theorem inner_left_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclidCross u v⟫_ℝ = 0 := by rw [real_inner_comm, inner_euclidCross_left]
@[simp, grind =] theorem inner_right_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, euclidCross u v⟫_ℝ = 0 := by rw [real_inner_comm, inner_euclidCross_right]

/-- Cyclic invariance of the scalar triple product $\langle u \times v, w \rangle$. -/
theorem inner_euclidCross_cyclic (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross u v, w⟫_ℝ = ⟪u, euclidCross v w⟫_ℝ := by
  rw [real_inner_fin_three, real_inner_fin_three]; simp; ring

/-- **Lagrange's identity** $\|u \times v\|^2 + \langle u, v \rangle^2 = \|u\|^2 \|v\|^2$. -/
theorem norm_euclidCross_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross u v‖ ^ 2 + ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_fin_three, real_inner_fin_three, norm_sq_fin_three, norm_sq_fin_three]; simp; ring

/-- Submultiplicative norm bound $\|u \times v\| \le \|u\| \|v\|$ on $\mathbb{R}^3$. -/
theorem norm_euclidCross_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross u v‖ ≤ ‖u‖ * ‖v‖ :=
  le_of_sq_le_sq (by nlinarith [norm_euclidCross_sq_add_inner_sq u v, sq_nonneg ⟪u, v⟫_ℝ])
    (mul_nonneg (norm_nonneg u) (norm_nonneg v))

private def euclidCrossCLM (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := euclidCross a, map_add' := euclidCross_add_right a,
      map_smul' := fun c v ↦ by simp [euclidCross_smul_right] }

private lemma euclidCrossCLM_apply (a v : EuclideanSpace ℝ (Fin 3)) :
    euclidCrossCLM a v = euclidCross a v := rfl

private lemma trace_euclidCrossCLM (a : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (euclidCrossCLM a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3)))]
  simp [euclidCrossCLM_apply]

/-- Rigid-body velocity field $u(x) = u_0 + \omega_0 \times (x - x_0)$ on $\mathbb{R}^3$. -/
def rigidBodyVel (u₀ ω₀ x₀ x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  u₀ + euclidCross ω₀ (x - x₀)

/-- Definitional unfolding of `rigidBodyVel`. -/
theorem rigidBodyVel_def (u₀ ω₀ x₀ x : EuclideanSpace ℝ (Fin 3)) :
    rigidBodyVel u₀ ω₀ x₀ x = u₀ + euclidCross ω₀ (x - x₀) := rfl

@[simp, grind =] theorem rigidBodyVel_center (u₀ ω₀ x₀ : EuclideanSpace ℝ (Fin 3)) :
    rigidBodyVel u₀ ω₀ x₀ x₀ = u₀ := by simp [rigidBodyVel_def]
@[simp, grind =] theorem rigidBodyVel_zero_angVel (u₀ x₀ x : EuclideanSpace ℝ (Fin 3)) :
    rigidBodyVel u₀ 0 x₀ x = u₀ := by simp [rigidBodyVel_def]

/-- Every rigid-body velocity field is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_rigidBodyVel (u₀ ω₀ x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (rigidBodyVel u₀ ω₀ x₀) := by
  change ContDiff ℝ ∞ fun x ↦ u₀ + euclidCrossCLM ω₀ (x - x₀)
  exact contDiff_const.add ((euclidCrossCLM ω₀).contDiff.comp (contDiff_id.sub contDiff_const))

private lemma hasFDerivAt_rigidBodyVel (u₀ ω₀ x₀ x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (rigidBodyVel u₀ ω₀ x₀) (euclidCrossCLM ω₀) x := by
  have heq : rigidBodyVel u₀ ω₀ x₀ =
      (fun _ ↦ u₀ - euclidCrossCLM ω₀ x₀) + (euclidCrossCLM ω₀ : _ → _) := funext fun y ↦ by
    simp only [rigidBodyVel_def, Pi.add_apply, euclidCrossCLM_apply, euclidCross_sub_right]; abel
  rw [heq]
  simpa using (hasFDerivAt_const (u₀ - euclidCrossCLM ω₀ x₀) x).add (euclidCrossCLM ω₀).hasFDerivAt

/-- Every rigid-body velocity field is pointwise divergence-free everywhere on $\mathbb{R}^3$. -/
theorem pointwiseDiv_rigidBodyVel (u₀ ω₀ x₀ x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.pointwiseDiv (rigidBodyVel u₀ ω₀ x₀) x = 0 := by
  rw [TauCeti.PDE.pointwiseDiv_apply, (hasFDerivAt_rigidBodyVel u₀ ω₀ x₀ x).fderiv,
    trace_euclidCrossCLM]

/-- **Rigid-body flows solve the homogeneous classical Stokes equations** on $\mathbb{R}^3$. -/
theorem isHomogeneousStokesOn_rigidBodyVel (u₀ ω₀ x₀ : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.IsHomogeneousStokesOn Set.univ 1 (rigidBodyVel u₀ ω₀ x₀) (fun _ ↦ 0) := by
  rw [TauCeti.PDE.isHomogeneousStokesOn_def, TauCeti.PDE.isClassicalStokesSolutionOn_def]
  refine ⟨((contDiff_rigidBodyVel u₀ ω₀ x₀).of_le (by simp)).contDiffOn,
    differentiableOn_const 0, fun x _ ↦ pointwiseDiv_rigidBodyVel u₀ ω₀ x₀ x, fun x _ ↦ ?_⟩
  have hfderiv : fderiv ℝ (rigidBodyVel u₀ ω₀ x₀) = fun _ ↦ euclidCrossCLM ω₀ :=
    funext fun y ↦ (hasFDerivAt_rigidBodyVel u₀ ω₀ x₀ y).fderiv
  rw [TauCeti.PDE.stokesResidual_def, TauCeti.laplacian_eq_traceL, hfderiv, fderiv_fun_const,
    Pi.zero_apply, map_zero]; simp [gradient]

end CrossAndRigidBody

/-! ### Private differential-calculus and far-field helpers for shifted Stokes kernels -/

section PrivateStokesHelpers

private lemma isOpen_ne_pt (y : EuclideanSpace ℝ (Fin 3)) :
    IsOpen {x : EuclideanSpace ℝ (Fin 3) | x ≠ y} := isOpen_ne

private lemma isHomogeneousStokesOn_congr {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {ν : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : EqOn u₁ u₂ Ω) (hp : EqOn p₁ p₂ Ω)
    (h : TauCeti.PDE.IsHomogeneousStokesOn Ω ν u₁ p₁) :
    TauCeti.PDE.IsHomogeneousStokesOn Ω ν u₂ p₂ := by
  rw [TauCeti.PDE.isHomogeneousStokesOn_def, TauCeti.PDE.isClassicalStokesSolutionOn_def] at h ⊢
  refine ⟨h.1.congr hu.symm, h.2.1.congr hp.symm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hev : u₂ =ᶠ[𝓝 x] u₁ := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun _ hz ↦ (hu hz).symm
    rw [TauCeti.PDE.pointwiseDiv_apply, hev.fderiv_eq, ← TauCeti.PDE.pointwiseDiv_apply]
    exact h.2.2.1 x hx
  · have hev_u : u₂ =ᶠ[𝓝 x] u₁ := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun _ hz ↦ (hu hz).symm
    have hev_p : p₂ =ᶠ[𝓝 x] p₁ := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun _ hz ↦ (hp hz).symm
    have hlap : Δ u₂ x = Δ u₁ x := by
      rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv, TauCeti.laplacian_eq_traceL_iteratedFDeriv,
        (hev_u.iteratedFDeriv ℝ 2).eq_of_nhds]
    rw [TauCeti.PDE.stokesResidual_def, hlap, gradient, hev_p.fderiv_eq, ← gradient,
      ← TauCeti.PDE.stokesResidual_def]
    exact h.2.2.2 x hx

private lemma isHomogeneousStokesOn_sub_right
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} {ν : ℝ}
    (h : TauCeti.PDE.IsHomogeneousStokesOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ν u p)
    (y : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.IsHomogeneousStokesOn {x | x ≠ y} ν (fun x ↦ u (x - y)) (fun x ↦ p (x - y)) := by
  rw [TauCeti.PDE.isHomogeneousStokesOn_def, TauCeti.PDE.isClassicalStokesSolutionOn_def] at h ⊢
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - y) {x | x ≠ y} {0}ᶜ :=
    fun _ hx ↦ mem_compl_singleton_iff.mpr (sub_ne_zero.mpr hx)
  refine ⟨h.1.comp (contDiff_id.sub contDiff_const).contDiffOn hmaps,
    h.2.1.comp (differentiable_id.sub (differentiable_const y)).differentiableOn hmaps,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hud := (h.1.differentiableOn (by norm_num)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (hmaps hx))
    have hfd : fderiv ℝ (fun z ↦ u (z - y)) x = fderiv ℝ u (x - y) := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (hud.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).fderiv
    rw [TauCeti.PDE.pointwiseDiv_apply, hfd, ← TauCeti.PDE.pointwiseDiv_apply]
    exact h.2.2.1 (x - y) (hmaps hx)
  · have hpd := h.2.1.differentiableAt (isOpen_compl_singleton.mem_nhds (hmaps hx))
    have hlap : Δ (fun z ↦ u (z - y)) x = Δ u (x - y) := by
      simpa [sub_eq_add_neg] using congrFun (TauCeti.laplacian_comp_add_right u (-y)) x
    have hgrad : ∇ (fun z ↦ p (z - y)) x = ∇ p (x - y) := ext_inner_right ℝ fun v ↦ by
      have hfd : fderiv ℝ (fun z ↦ p (z - y)) x = fderiv ℝ p (x - y) := by
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
          (hpd.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).fderiv
      rw [inner_gradient_left, inner_gradient_left, hfd]
    rw [TauCeti.PDE.stokesResidual_def, hlap, hgrad, ← TauCeti.PDE.stokesResidual_def]
    exact h.2.2.2 (x - y) (hmaps hx)

private lemma isHomogeneousStokesOn_fderiv_apply {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) {ν : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hp : ContDiffOn ℝ ∞ p Ω)
    (h : TauCeti.PDE.IsHomogeneousStokesOn Ω ν u p) (v : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.IsHomogeneousStokesOn Ω ν
      (fun x ↦ fderiv ℝ u x v) (fun x ↦ fderiv ℝ p x v) := by
  rw [TauCeti.PDE.isHomogeneousStokesOn_def, TauCeti.PDE.isClassicalStokesSolutionOn_def] at h ⊢
  have hu_v : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ u x v) Ω :=
    (hu.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hp_v : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ p x v) Ω :=
    (hp.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
  refine ⟨hu_v.of_le (by simp), hp_v.differentiableOn (by simp), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hu_at := hu.contDiffAt (hΩ.mem_nhds hx)
    have hfd_diff := (hu_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hdiv_eq : (fun y ↦ TauCeti.PDE.pointwiseDiv u y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ h.2.2.1 y hy
    have hdiv_fun : TauCeti.PDE.pointwiseDiv u = fun y ↦ ∑ i, ⟪b i, fderiv ℝ u y (b i)⟫_ℝ :=
      funext fun y ↦ by rw [TauCeti.PDE.pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b]; rfl
    have hzero : fderiv ℝ (TauCeti.PDE.pointwiseDiv u) x v = 0 := by
      rw [hdiv_eq.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply]
    rw [hdiv_fun, fderiv_fun_sum fun i _ ↦ (differentiableAt_const (b i)).inner ℝ
      (hfd_diff.clm_apply (differentiableAt_const _)), sum_apply] at hzero
    rw [TauCeti.PDE.pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b, ← hzero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd := (innerSL ℝ (b i)).hasFDerivAt.comp x
      (hfd_diff.clm_apply (differentiableAt_const (b i))).hasFDerivAt
    have hinner_fd : fderiv ℝ (fun y ↦ ⟪b i, fderiv ℝ u y (b i)⟫_ℝ) x v =
        ⟪b i, fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x v⟫_ℝ := by
      simpa [Function.comp_def] using (congrArg (fun L ↦ L v) hd.fderiv.symm).symm
    rw [hinner_fd]; congr 1
    rw [ContinuousLinearMap.coe_coe, fderiv_clm_apply hfd_diff (differentiableAt_const v),
      fderiv_clm_apply hfd_diff (differentiableAt_const (b i))]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact ((hu_at.of_le (by simp) : ContDiffAt ℝ 2 u x).isSymmSndFDerivAt (by norm_num)).eq
      (b i) v
  · have hu_at := hu.contDiffAt (hΩ.mem_nhds hx)
    have hp_at := hp.contDiffAt (hΩ.mem_nhds hx)
    have hp_fd_diff := (hp_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hΔ_diff : DifferentiableAt ℝ (Δ u) x := by
      rw [funext (TauCeti.laplacian_eq_traceL u)]
      exact TauCeti.traceL.differentiableAt.comp x
        ((hu_at.fderiv_right (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num)
          |>.differentiableAt one_ne_zero)
    have hgrad_diff := (hp_at.gradient_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hlap_comm := TauCeti.PDE.laplacian_fderiv_apply_eq (hu_at.of_le (by simp)) v
    have hgrad_comm : ∇ (fun y ↦ fderiv ℝ p y v) x = fderiv ℝ (∇ p) x v :=
      ext_inner_right ℝ fun w ↦ by
        rw [inner_gradient_left, TauCeti.PDE.inner_fderiv_gradient_eq,
          fderiv_clm_apply hp_fd_diff (differentiableAt_const v)]
        simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
          ContinuousLinearMap.flip_apply]
        exact ((hp_at.of_le (by simp) : ContDiffAt ℝ 2 p x).isSymmSndFDerivAt (by norm_num)).eq w v
    have hres_eq : (fun y ↦ TauCeti.PDE.stokesResidual ν u p y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ h.2.2.2 y hy
    have hres_zero : fderiv ℝ (TauCeti.PDE.stokesResidual ν u p) x v = 0 := by
      rw [hres_eq.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply]
    have hres_fd : fderiv ℝ (TauCeti.PDE.stokesResidual ν u p) x v =
        -(ν • fderiv ℝ (Δ u) x v) + fderiv ℝ (∇ p) x v := by
      have hfun : TauCeti.PDE.stokesResidual ν u p = -(ν • Δ u) + ∇ p :=
        funext (TauCeti.PDE.stokesResidual_def ν u p)
      rw [hfun]
      simpa using congrArg (fun L ↦ L v)
        ((hΔ_diff.hasFDerivAt.const_smul ν).neg.add hgrad_diff.hasFDerivAt).fderiv
    rw [TauCeti.PDE.stokesResidual_def, hlap_comm, hgrad_comm, ← hres_fd, hres_zero]; rfl

private lemma tendsto_const_div_norm_sub_pow_cocompact (c : ℝ) {k : ℕ} (hk : k ≠ 0)
    (y : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ c / ‖x - y‖ ^ k)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) Filter.atTop :=
    tendsto_atTop_mono (fun x ↦ norm_sub_norm_le x y) <| by
      simpa [sub_eq_add_neg] using
        (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 3))).atTop_add tendsto_const_nhds
  simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk).comp hnorm)).const_mul c

private lemma contDiffOn_norm_compl_zero {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖) {z | z ≠ 0} :=
  ((contDiff_norm_sq ℝ).contDiffOn.sqrt fun _ hz ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)).congr
    fun z _ ↦ (Real.sqrt_sq (norm_nonneg z)).symm

private lemma gradient_norm_rpow_neg_one {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-1 : ℝ)) x = -(‖x‖ ^ (-3 : ℝ) • x) :=
  (hasGradientAt_iff_hasFDerivAt.mpr <|
    (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hx).congr_fderiv <|
      ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, innerSL_apply_apply, toDual_apply_apply, inner_neg_left,
          real_inner_smul_left, smul_eq_mul, show (-1 : ℝ) - 2 = -3 by norm_num]; ring).gradient

end PrivateStokesHelpers

/-! ### Three-dimensional stresslet velocity and pressure kernels -/

section Stresslet

/-- Three-dimensional stresslet velocity tensor $\mathcal{T}_{ijk}(r) = -6 r_i r_j r_k / \|r\|^5$
(evaluating to `0` at $r = 0$). -/
def stressletTensor (r : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) : ℝ :=
  -6 * r i * r j * r k / ‖r‖ ^ 5

/-- Definitional unfolding of `stressletTensor`. -/
theorem stressletTensor_def (r : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor r i j k = -6 * r i * r j * r k / ‖r‖ ^ 5 := rfl

@[simp, grind =] theorem stressletTensor_zero (i j k : Fin 3) : stressletTensor 0 i j k = 0 := by
  simp [stressletTensor_def]

/-- Full permutation symmetry of `stressletTensor` under every permutation of its three indices. -/
theorem stressletTensor_comp_perm (r : EuclideanSpace ℝ (Fin 3)) (idx : Fin 3 → Fin 3)
    (π : Equiv.Perm (Fin 3)) :
    stressletTensor r (idx (π 0)) (idx (π 1)) (idx (π 2)) =
      stressletTensor r (idx 0) (idx 1) (idx 2) := by
  have hprod : ∏ m : Fin 3, r (idx (π m)) = ∏ m : Fin 3, r (idx m) :=
    Fintype.prod_equiv π (fun m ↦ r (idx (π m))) (fun m ↦ r (idx m)) (fun _ ↦ rfl)
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at hprod
  simp only [stressletTensor_def]
  rw [show -6 * r (idx (π 0)) * r (idx (π 1)) * r (idx (π 2)) =
    -6 * (r (idx (π 0)) * r (idx (π 1)) * r (idx (π 2))) by ring, hprod]; ring

/-- Symmetry of `stressletTensor` under swapping the first two indices. -/
theorem stressletTensor_swap_first_second (r : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor r j i k = stressletTensor r i j k := by simp only [stressletTensor_def]; ring

/-- Symmetry of `stressletTensor` under swapping the last two indices. -/
theorem stressletTensor_swap_second_third (r : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor r i k j = stressletTensor r i j k := by simp only [stressletTensor_def]; ring

/-- Symmetry of `stressletTensor` under swapping the first and third indices. -/
theorem stressletTensor_swap_first_third (r : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor r k j i = stressletTensor r i j k := by simp only [stressletTensor_def]; ring

/-- Cyclic index symmetry of `stressletTensor`. -/
theorem stressletTensor_cyclic (r : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor r j k i = stressletTensor r i j k := by simp only [stressletTensor_def]; ring

@[simp, grind =] theorem stressletTensor_neg (r : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor (-r) i j k = -stressletTensor r i j k := by
  simp only [stressletTensor_def, PiLp.neg_apply, norm_neg]; ring

/-- Cubic vanishing bound $|-6 r_i r_j r_k| \le 6 \|r\|^3$ on the stresslet numerator. -/
theorem abs_stresslet_numerator_le (r : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    |-6 * r i * r j * r k| ≤ 6 * ‖r‖ ^ 3 := by
  have hi : |r i| ≤ ‖r‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le r i
  have hj : |r j| ≤ ‖r‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le r j
  have hk : |r k| ≤ ‖r‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le r k
  calc |-6 * r i * r j * r k| = 6 * |r i| * |r j| * |r k| := by
        rw [abs_mul, abs_mul, abs_mul]; norm_num
    _ ≤ 6 * ‖r‖ * ‖r‖ * ‖r‖ := by gcongr
    _ = 6 * ‖r‖ ^ 3 := by ring

/-- Componentwise bound $|\mathcal{T}_{ijk}(r)| \le 6 / \|r\|^2$ (equal to `0` at $r = 0$). -/
theorem abs_stressletTensor_le (r : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    |stressletTensor r i j k| ≤ 6 / ‖r‖ ^ 2 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    rw [stressletTensor_def, abs_div, abs_pow, abs_norm]
    calc |-6 * r i * r j * r k| / ‖r‖ ^ 5
        ≤ (6 * ‖r‖ ^ 3) / ‖r‖ ^ 5 := by gcongr; exact abs_stresslet_numerator_le r i j k
      _ = 6 / ‖r‖ ^ 2 := by field_simp

/-- Contracted stresslet velocity action
$(-6 \langle r, \sigma \rangle \langle r, n \rangle / \|r\|^5) r$ (taking value `0` at $r = 0$). -/
def stressletApply (r σ n : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-6 * ⟪r, σ⟫_ℝ * ⟪r, n⟫_ℝ / ‖r‖ ^ 5) • r

/-- Definitional unfolding of `stressletApply`. -/
theorem stressletApply_def (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletApply r σ n = (-6 * ⟪r, σ⟫_ℝ * ⟪r, n⟫_ℝ / ‖r‖ ^ 5) • r := rfl

@[simp, grind =] theorem stressletApply_zero_left (σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletApply 0 σ n = 0 := by simp [stressletApply_def]
@[simp, grind =] theorem stressletApply_zero_mid (r n : EuclideanSpace ℝ (Fin 3)) :
    stressletApply r 0 n = 0 := by simp [stressletApply_def]
@[simp, grind =] theorem stressletApply_zero_right (r σ : EuclideanSpace ℝ (Fin 3)) :
    stressletApply r σ 0 = 0 := by simp [stressletApply_def]

/-- Coordinate contraction $(\mathrm{stressletApply}(r, \sigma, n))_i =
\sum_{j, k} \mathcal{T}_{ijk}(r) \sigma_j n_k$. -/
theorem stressletApply_apply (r σ n : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    stressletApply r σ n i = ∑ j : Fin 3, ∑ k : Fin 3, stressletTensor r i j k * σ j * n k := by
  simp only [stressletApply_def, stressletTensor_def, PiLp.smul_apply, smul_eq_mul,
    real_inner_fin_three, Fin.sum_univ_three]; ring

/-- Additivity of `stressletApply` in the density vector $\sigma$. -/
theorem stressletApply_add_mid (r σ₁ σ₂ n : EuclideanSpace ℝ (Fin 3)) :
    stressletApply r (σ₁ + σ₂) n = stressletApply r σ₁ n + stressletApply r σ₂ n := by
  simp only [stressletApply_def, inner_add_right, ← add_smul]; exact congrArg (· • r) (by ring)

/-- Additivity of `stressletApply` in the normal vector $n$. -/
theorem stressletApply_add_right (r σ n₁ n₂ : EuclideanSpace ℝ (Fin 3)) :
    stressletApply r σ (n₁ + n₂) = stressletApply r σ n₁ + stressletApply r σ n₂ := by
  simp only [stressletApply_def, inner_add_right, ← add_smul]; exact congrArg (· • r) (by ring)

/-- Scalar homogeneity of `stressletApply` in the density vector $\sigma$. -/
theorem stressletApply_smul_mid (c : ℝ) (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletApply r (c • σ) n = c • stressletApply r σ n := by
  simp only [stressletApply_def, real_inner_smul_right, smul_smul]; exact congrArg (· • r) (by ring)

/-- Scalar homogeneity of `stressletApply` in the normal vector $n$. -/
theorem stressletApply_smul_right (c : ℝ) (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletApply r σ (c • n) = c • stressletApply r σ n := by
  simp only [stressletApply_def, real_inner_smul_right, smul_smul]; exact congrArg (· • r) (by ring)

/-- Symmetry of `stressletApply` in $(\sigma, n)$. -/
theorem stressletApply_comm (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletApply r σ n = stressletApply r n σ := by
  simp only [stressletApply_def]; exact congrArg (· • r) (by ring)

/-- Oddness of `stressletApply` in the displacement vector $r$. -/
@[simp, grind =] theorem stressletApply_neg_left (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletApply (-r) σ n = -stressletApply r σ n := by
  simp only [stressletApply_def, inner_neg_left, norm_neg, smul_neg]
  exact congrArg Neg.neg (congrArg (· • r) (by ring))

/-- Positive dilation homogeneity of degree $-2$ for `stressletApply` ($t > 0$). -/
theorem stressletApply_smul_left {t : ℝ} (ht : 0 < t) (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletApply (t • r) σ n = (t ^ 2)⁻¹ • stressletApply r σ n := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
    have ht_ne : t ≠ 0 := ht.ne'
    simp only [stressletApply_def, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le,
      smul_smul]
    exact congrArg (· • r) (by field_simp)

/-- Full orthogonal equivariance of `stressletApply` under every $Q \in \mathrm{O}(3)$. -/
theorem stressletApply_linearIsometryEquiv
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletApply (Q r) (Q σ) (Q n) = Q (stressletApply r σ n) := by
  simp [stressletApply_def, Q.inner_map_map, Q.norm_map, map_smul]

/-- Vector cubic numerator vanishing bound
$\|(-6 \langle r, \sigma \rangle \langle r, n \rangle) r\| \le 6 \|\sigma\| \|n\| \|r\|^3$. -/
theorem norm_stressletApply_numerator_le (r σ n : EuclideanSpace ℝ (Fin 3)) :
    ‖(-6 * ⟪r, σ⟫_ℝ * ⟪r, n⟫_ℝ) • r‖ ≤ 6 * ‖σ‖ * ‖n‖ * ‖r‖ ^ 3 := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := abs_real_inner_le_norm r σ
  have h2 := abs_real_inner_le_norm r n
  calc |-6| * |⟪r, σ⟫_ℝ| * |⟪r, n⟫_ℝ| * ‖r‖
      = 6 * |⟪r, σ⟫_ℝ| * |⟪r, n⟫_ℝ| * ‖r‖ := by norm_num
    _ ≤ 6 * (‖r‖ * ‖σ‖) * (‖r‖ * ‖n‖) * ‖r‖ := by gcongr
    _ = 6 * ‖σ‖ * ‖n‖ * ‖r‖ ^ 3 := by ring

/-- Pointwise norm bound
$\|\mathrm{stressletApply}(r, \sigma, n)\| \le 6 \|\sigma\| \|n\| / \|r\|^2$. -/
theorem norm_stressletApply_le (r σ n : EuclideanSpace ℝ (Fin 3)) :
    ‖stressletApply r σ n‖ ≤ 6 * ‖σ‖ * ‖n‖ / ‖r‖ ^ 2 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hnum := norm_stressletApply_numerator_le r σ n
    rw [norm_smul, Real.norm_eq_abs] at hnum
    rw [stressletApply_def, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_norm,
      div_mul_eq_mul_div]
    calc |-6 * ⟪r, σ⟫_ℝ * ⟪r, n⟫_ℝ| * ‖r‖ / ‖r‖ ^ 5
        ≤ (6 * ‖σ‖ * ‖n‖ * ‖r‖ ^ 3) / ‖r‖ ^ 5 := by gcongr
      _ = 6 * ‖σ‖ * ‖n‖ / ‖r‖ ^ 2 := by field_simp

/-- Far-field cocompact decay $\mathrm{stressletApply}(x - y, \sigma, n) \to 0$. -/
theorem tendsto_stressletApply_cocompact (y σ n : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun x ↦ stressletApply (x - y) σ n)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ norm_stressletApply_le (x - y) σ n)
    (tendsto_const_div_norm_sub_pow_cocompact (6 * ‖σ‖ * ‖n‖) (by decide) y)

/-- Stresslet pressure kernel $p^{\mathcal{T}}(r, \sigma, n) =
4 \langle \sigma, n \rangle / \|r\|^3 - 12 \langle r, \sigma \rangle \langle r, n \rangle / \|r\|^5$
(evaluating to `0` at $r = 0$). -/
def stressletPress (r σ n : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  4 * ⟪σ, n⟫_ℝ / ‖r‖ ^ 3 - 12 * ⟪r, σ⟫_ℝ * ⟪r, n⟫_ℝ / ‖r‖ ^ 5

/-- Definitional unfolding of `stressletPress`. -/
theorem stressletPress_def (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletPress r σ n = 4 * ⟪σ, n⟫_ℝ / ‖r‖ ^ 3 - 12 * ⟪r, σ⟫_ℝ * ⟪r, n⟫_ℝ / ‖r‖ ^ 5 := rfl

@[simp, grind =] theorem stressletPress_zero_left (σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletPress 0 σ n = 0 := by simp [stressletPress_def]
@[simp, grind =] theorem stressletPress_zero_mid (r n : EuclideanSpace ℝ (Fin 3)) :
    stressletPress r 0 n = 0 := by simp [stressletPress_def]
@[simp, grind =] theorem stressletPress_zero_right (r σ : EuclideanSpace ℝ (Fin 3)) :
    stressletPress r σ 0 = 0 := by simp [stressletPress_def]

/-- Symmetry of `stressletPress` in $(\sigma, n)$. -/
theorem stressletPress_comm (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletPress r σ n = stressletPress r n σ := by
  simp only [stressletPress_def, real_inner_comm σ n]; ring

/-- Evenness of `stressletPress` in the displacement vector $r$. -/
@[simp, grind =] theorem stressletPress_neg_left (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletPress (-r) σ n = stressletPress r σ n := by
  simp only [stressletPress_def, inner_neg_left, norm_neg]; ring

/-- Full orthogonal invariance of `stressletPress` under every $Q \in \mathrm{O}(3)$. -/
theorem stressletPress_linearIsometryEquiv
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (r σ n : EuclideanSpace ℝ (Fin 3)) :
    stressletPress (Q r) (Q σ) (Q n) = stressletPress r σ n := by
  simp [stressletPress_def, Q.inner_map_map, Q.norm_map]

private lemma contDiffOn_stressletApply_origin (σ n : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ⊤ (fun r ↦ stressletApply r σ n) {r | r ≠ 0} := by
  have hnum : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 3) ↦ -6 * ⟪z, σ⟫_ℝ * ⟪z, n⟫_ℝ) :=
    (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).mul
      (contDiff_id.inner ℝ contDiff_const)
  rw [funext fun z ↦ stressletApply_def z σ n]
  exact ((hnum.contDiffOn.div (contDiffOn_norm_compl_zero.pow 5) fun _ hz ↦
    pow_ne_zero 5 (norm_ne_zero_iff.mpr hz)).smul contDiff_id.contDiffOn)

/-- Target-variable $C^\infty$ regularity of $x \mapsto \mathrm{stressletApply}(x - y, \sigma, n)$
on $\{x \in \mathbb{R}^3 \mid x \ne y\}$. -/
theorem contDiffOn_stressletApply_target (y σ n : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ⊤ (fun x ↦ stressletApply (x - y) σ n) {x | x ≠ y} :=
  (contDiffOn_stressletApply_origin σ n).comp (contDiff_id.sub contDiff_const).contDiffOn
    fun _ hx ↦ sub_ne_zero.mpr hx

/-- Source-variable $C^\infty$ regularity of $y \mapsto \mathrm{stressletApply}(x - y, \sigma, n)$
on $\{y \in \mathbb{R}^3 \mid y \ne x\}$. -/
theorem contDiffOn_stressletApply_source (x σ n : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ⊤ (fun y ↦ stressletApply (x - y) σ n) {y | y ≠ x} :=
  (contDiffOn_stressletApply_origin σ n).comp (contDiff_const.sub contDiff_id).contDiffOn
    fun _ hy ↦ sub_ne_zero.mpr (Ne.symm hy)

private lemma fderiv_eight_pi_stokesletVel_apply (F v : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    fderiv ℝ (fun z ↦ (8 * Real.pi) • TauCeti.PDE.stokesletVel 3 1 F z) x v =
      (-‖x‖ ^ (-3 : ℝ) * ⟪x, v⟫_ℝ) • F + (‖x‖ ^ (-3 : ℝ) * ⟪x, F⟫_ℝ) • v +
        (-3 * ‖x‖ ^ (-5 : ℝ) * ⟪x, F⟫_ℝ * ⟪x, v⟫_ℝ + ‖x‖ ^ (-3 : ℝ) * ⟪F, v⟫_ℝ) • x := by
  have hpi : 8 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have heq : (fun z ↦ (8 * Real.pi) • TauCeti.PDE.stokesletVel 3 1 F z) =
      (fun z ↦ ‖z‖ ^ (-1 : ℝ) • F) + (fun z ↦ (‖z‖ ^ (-3 : ℝ) * ⟪z, F⟫_ℝ) • z) :=
    funext fun z ↦ by
      rcases eq_or_ne z 0 with rfl | hz
      · simp [Real.zero_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
      · rw [Pi.add_apply, TauCeti.PDE.stokesletVel_three, mul_one, smul_smul,
          mul_inv_cancel₀ hpi, one_smul, Real.rpow_neg_one]
  have hd1 := (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hx).smul_const F
  have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ ^ (-3 : ℝ) * ⟪y, F⟫_ℝ) • y)
      ((‖x‖ ^ (-3 : ℝ) * ⟪x, F⟫_ℝ) • ContinuousLinearMap.id ℝ _ +
        (((-3 : ℝ) * ‖x‖ ^ ((-3 : ℝ) - 2) * ⟪x, F⟫_ℝ) • innerSL ℝ x +
          ‖x‖ ^ (-3 : ℝ) • innerSL ℝ F).smulRight x) x :=
    ((TauCeti.PDE.hasFDerivAt_dipole (-3 : ℝ) F hx).smul (hasFDerivAt_id x)).congr_fderiv
      (by ext w; simp [add_comm])
  rw [heq, (hd1.add hd2).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, show (-1 : ℝ) - 2 = -3 by norm_num,
    show (-3 : ℝ) - 2 = -5 by norm_num]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma fderiv_eight_pi_stokesletPress_apply (F v : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    fderiv ℝ (fun z ↦ (8 * Real.pi) * TauCeti.PDE.stokesletPress 3 F z) x v =
      2 * ‖x‖ ^ (-3 : ℝ) * ⟪F, v⟫_ℝ - 6 * ‖x‖ ^ (-5 : ℝ) * ⟪x, F⟫_ℝ * ⟪x, v⟫_ℝ := by
  have heq : (fun z ↦ (8 * Real.pi) * TauCeti.PDE.stokesletPress 3 F z) =
      fun z ↦ 2 * (‖z‖ ^ (-3 : ℝ) * ⟪z, F⟫_ℝ) := funext fun z ↦ by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [TauCeti.PDE.stokesletPress_three]; field_simp; ring
  rw [heq, ((TauCeti.PDE.hasFDerivAt_dipole (-3 : ℝ) F hx).const_mul 2).fderiv]
  simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul,
    show (-3 : ℝ) - 2 = -5 by norm_num]; ring

private lemma isHomogeneousStokesOn_stresslet_origin (σ n : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.IsHomogeneousStokesOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 1
      (fun x ↦ stressletApply x σ n) (fun x ↦ stressletPress x σ n) := by
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 3)) := {0}ᶜ
  have hΩ₀ : IsOpen Ω₀ := isOpen_compl_singleton
  let U := fun (F z : EuclideanSpace ℝ (Fin 3)) ↦ (8 * Real.pi) • TauCeti.PDE.stokesletVel 3 1 F z
  let P := fun (F z : EuclideanSpace ℝ (Fin 3)) ↦ (8 * Real.pi) * TauCeti.PDE.stokesletPress 3 F z
  have hUP : ∀ F, TauCeti.PDE.IsHomogeneousStokesOn Ω₀ 1 (U F) (P F) := fun F ↦ by
    have hbase := TauCeti.PDE.isHomogeneousStokesOn_stokeslet (d := 3) le_rfl zero_lt_one F
    rw [TauCeti.PDE.isHomogeneousStokesOn_def] at hbase ⊢
    have hsm := hbase.smul hΩ₀ (8 * Real.pi)
    rwa [smul_zero] at hsm
  have hd1 := isHomogeneousStokesOn_fderiv_apply hΩ₀
    ((TauCeti.PDE.contDiffOn_stokesletVel 3 1 σ).const_smul (8 * Real.pi))
    ((TauCeti.PDE.contDiffOn_stokesletPress 3 σ).const_smul (8 * Real.pi)) (hUP σ) n
  have hd2 := isHomogeneousStokesOn_fderiv_apply hΩ₀
    ((TauCeti.PDE.contDiffOn_stokesletVel 3 1 n).const_smul (8 * Real.pi))
    ((TauCeti.PDE.contDiffOn_stokesletPress 3 n).const_smul (8 * Real.pi)) (hUP n) σ
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ‖z‖ ^ (-1 : ℝ)
  have hφ_har : HarmonicOnNhd φ Ω₀ := fun x hx ↦ by
    have h := TauCeti.harmonicAt_norm_rpow_two_sub_finrank (E := EuclideanSpace ℝ (Fin 3))
      (mem_compl_singleton_iff.mp hx)
    have hexp : (2 : ℝ) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = -1 := by
      simp [finrank_euclideanSpace]; norm_num
    rwa [hexp] at h
  have hgrad := TauCeti.PDE.isHomogeneousStokesOn_gradient_of_harmonicOnNhd 1 hφ_har
  rw [TauCeti.PDE.isHomogeneousStokesOn_def] at hd1 hd2 hgrad
  have hsum := (hd1.add hΩ₀ hd2).add hΩ₀ (hgrad.smul hΩ₀ (2 * ⟪σ, n⟫_ℝ))
  have h0_eq : ((0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) + 0 +
      (2 * ⟪σ, n⟫_ℝ) • (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))) = 0 := by simp
  rw [h0_eq, ← TauCeti.PDE.isHomogeneousStokesOn_def] at hsum
  refine isHomogeneousStokesOn_congr hΩ₀ (fun x hx ↦ ?_) (fun x hx ↦ ?_) hsum
  · have hx0 := mem_compl_singleton_iff.mp hx
    have hx_pos := norm_pos_iff.mpr hx0
    have hr5 : ‖x‖ ^ (-5 : ℝ) = (‖x‖ ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    change fderiv ℝ (U σ) x n + fderiv ℝ (U n) x σ + (2 * ⟪σ, n⟫_ℝ) • ∇ φ x = stressletApply x σ n
    rw [fderiv_eight_pi_stokesletVel_apply σ n hx0, fderiv_eight_pi_stokesletVel_apply n σ hx0,
      gradient_norm_rpow_neg_one hx0, stressletApply_def, real_inner_comm n σ, hr5]
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have hx0 := mem_compl_singleton_iff.mp hx
    have hx_pos := norm_pos_iff.mpr hx0
    have hr3 : ‖x‖ ^ (-3 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    have hr5 : ‖x‖ ^ (-5 : ℝ) = (‖x‖ ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    change fderiv ℝ (P σ) x n + fderiv ℝ (P n) x σ + (2 * ⟪σ, n⟫_ℝ) * 0 = stressletPress x σ n
    rw [fderiv_eight_pi_stokesletPress_apply σ n hx0, fderiv_eight_pi_stokesletPress_apply n σ hx0,
      stressletPress_def, real_inner_comm n σ, hr3, hr5]; ring

/-- **Classical homogeneous Stokes PDE satisfaction for the stresslet** away from $y$. -/
theorem isHomogeneousStokesOn_stresslet (y σ n : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.IsHomogeneousStokesOn {x | x ≠ y} 1
      (fun x ↦ stressletApply (x - y) σ n) (fun x ↦ stressletPress (x - y) σ n) :=
  isHomogeneousStokesOn_sub_right (isHomogeneousStokesOn_stresslet_origin σ n) y

/-- Target-variable divergence-freeness of the stresslet velocity kernel for $x \ne y$. -/
theorem pointwiseDiv_stressletApply_target (y σ n : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    TauCeti.PDE.pointwiseDiv (fun z ↦ stressletApply (z - y) σ n) x = 0 := by
  have h := isHomogeneousStokesOn_stresslet y σ n
  rw [TauCeti.PDE.isHomogeneousStokesOn_def] at h
  exact h.pointwiseDiv_eq_zero hxy

/-- Source-variable divergence-freeness of $y \mapsto \mathrm{stressletApply}(x - y, \sigma, n)$
at every $y \ne x$. -/
theorem pointwiseDiv_stressletApply_source (x σ n : EuclideanSpace ℝ (Fin 3))
    {y : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) :
    TauCeti.PDE.pointwiseDiv (fun z ↦ stressletApply (x - z) σ n) y = 0 := by
  have heq : (fun z ↦ stressletApply (x - z) σ n) = -(fun z ↦ stressletApply (z - x) σ n) :=
    funext fun z ↦ by rw [Pi.neg_apply, ← stressletApply_neg_left, neg_sub]
  rw [heq, TauCeti.PDE.pointwiseDiv_apply, fderiv_neg, ContinuousLinearMap.toLinearMap_neg,
    map_neg, ← TauCeti.PDE.pointwiseDiv_apply, pointwiseDiv_stressletApply_target x σ n hyx,
    neg_zero]

end Stresslet


end Papers.arxiv_2609_11778

end
