

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solmaz Kia, "From Inverse Problems to
   Adjoint Gradients: A Discrete, Implementation-Oriented Tutorial on PDE-Constrained
   Optimization", arXiv:2610.04789v1, https://arxiv.org/abs/2610.04789v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Problem Formulation for the Vibrating-String Inverse Problem

This module formalizes the continuous and discrete problem-formulation components of the
vibrating-string inverse problem in `Tutorial.tex`
(`arXiv:2610.04789`): the divergence-form 1D wave PDE, the plucked initial string displacement,
the quadratic data-misfit and regularization objective with sparse sensor selection matrices and
exact partial gradients, and the first-difference smoothness regularizer.

## Main declarations

* `DiscreteAdjoint.IsDivergenceWaveSol`, `DiscreteAdjoint.divergenceFluxDeriv_eq`,
  `DiscreteAdjoint.divergenceFluxDeriv_ne_of_deriv_ne`,
  `DiscreteAdjoint.exists_divergence_ne_nondivergence`,
  `DiscreteAdjoint.exists_u_divergence_ne_nondivergence`,
  `DiscreteAdjoint.isDivergenceWaveSol_standing`,
  `DiscreteAdjoint.exists_isDivergenceWaveSol_standing`: continuous divergence-form 1D wave
  equation, comparison against the non-divergence second derivative, and a standing-wave
  solution witness.
* `DiscreteAdjoint.pluckedInitialShape`, `DiscreteAdjoint.continuous_pluckedInitialShape`,
  `DiscreteAdjoint.pluckedInitialShape_pos`, `DiscreteAdjoint.pluckedInitialGrid`,
  `DiscreteAdjoint.pluckedInitialGrid_pos`: piecewise-linear plucked string initial displacement
  profile and its interior grid sampling.
* `DiscreteAdjoint.quadMisfitObj`, `DiscreteAdjoint.sensorObsMatrix`,
  `DiscreteAdjoint.sensorObsStepMatrix`, `DiscreteAdjoint.sensorObsSliceMatrix`,
  `DiscreteAdjoint.sensorObsFinalMatrix`,
  `DiscreteAdjoint.quadMisfitObj_sensorObsMatrix_eq_doubleSum`,
  `DiscreteAdjoint.contDiffAt_quadMisfitObj`, `DiscreteAdjoint.differentiableAt_quadMisfitObj`,
  `DiscreteAdjoint.partialGradX_quadMisfitObj`, `DiscreteAdjoint.partialGradU_quadMisfitObj`,
  `DiscreteAdjoint.partialGradX_quadMisfitObj_sensor_observed`,
  `DiscreteAdjoint.partialGradX_quadMisfitObj_sensor_unobserved`,
  `DiscreteAdjoint.partialGradX_quadMisfitObj_sensor_velocity`,
  `DiscreteAdjoint.neg_partialGradX_quadMisfitObj_sensor_final`: discrete quadratic misfit
  objective, sparse sensor observation matrices, exact partial gradients via `AdjointSensitivity`,
  and sparsity of state gradients and terminal adjoint data.
* `DiscreteAdjoint.firstDiffSmoothness`, `DiscreteAdjoint.firstDiffSmoothness_nonneg`,
  `DiscreteAdjoint.firstDiffSmoothness_eq_zero_iff`,
  `DiscreteAdjoint.contDiff_firstDiffSmoothness`,
  `DiscreteAdjoint.differentiable_firstDiffSmoothness`,
  `DiscreteAdjoint.coordGrad_firstDiffSmoothness`,
  `DiscreteAdjoint.coordGrad_firstDiffSmoothness_interior`,
  `DiscreteAdjoint.coordGrad_firstDiffSmoothness_zero`,
  `DiscreteAdjoint.coordGrad_firstDiffSmoothness_last`: first-difference smoothness penalty and
  its coordinate gradient.
* `DiscreteAdjoint.exists_quadMisfitObj_firstDiffSmoothness_witness`: concrete five-node,
  three-time-step non-vacuity witness.

## Source correspondence

Corresponds to `Tutorial.tex`:
* Section 2 (`sec:inverse`, `eq:pde`): `IsDivergenceWaveSol`,
  `divergenceFluxDeriv_eq`, `exists_divergence_ne_nondivergence`,
  `exists_u_divergence_ne_nondivergence`, `exists_isDivergenceWaveSol_standing`.
* Section 2 (`eq:misfit`, `eq:opt`, `eq:objective`): `quadMisfitObj`,
  `sensorObsMatrix`, `quadMisfitObj_sensorObsMatrix_eq_doubleSum`, `differentiableAt_quadMisfitObj`,
  `contDiffAt_quadMisfitObj`, `partialGradX_quadMisfitObj`, `partialGradU_quadMisfitObj`,
  `partialGradX_quadMisfitObj_sensor_unobserved`, `partialGradX_quadMisfitObj_sensor_velocity`.
* Section 4 (`sec:backward`) and Sections 6.1–6.2 (`sec:collocated`, `sec:staggered`):
  `sensorObsStepMatrix`, `sensorObsSliceMatrix`, `sensorObsFinalMatrix`,
  `neg_partialGradX_quadMisfitObj_sensor_final`.
* Section 6 (`eq:initial_disp`): `pluckedInitialShape`, `pluckedInitialGrid`,
  `continuous_pluckedInitialShape`.
* Section 6.3 (`sec:numerical-demonstration`): `firstDiffSmoothness`,
  `firstDiffSmoothness_eq_zero_iff`, `coordGrad_firstDiffSmoothness`.
-/

@[expose] public section

namespace Papers.arxiv_2610_04789

namespace DiscreteAdjoint

open scoped Matrix ContDiff

/-! ### 1. Continuous Divergence-Form 1D Wave Equation -/

section WavePDE

/-- Solution predicate for the continuous 1D divergence-form wave equation on `(0, L) × (0, T]`
with homogeneous Dirichlet boundary conditions, initial displacement `u₀`, and zero initial
velocity. -/
def IsDivergenceWaveSol (L T : ℝ) (c u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioc 0 T,
    deriv (fun s ↦ deriv (u z) s) t -
      deriv (fun y ↦ c y ^ 2 * deriv (fun x ↦ u x t) y) z = 0) ∧
  (∀ t ∈ Set.Ioc 0 T, u 0 t = 0 ∧ u L t = 0) ∧
  (∀ z ∈ Set.Icc 0 L, u z 0 = u₀ z ∧ deriv (u z) 0 = 0)

lemma isDivergenceWaveSol_def (L T : ℝ) (c u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsDivergenceWaveSol L T c u₀ u =
      ((∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioc 0 T,
        deriv (fun s ↦ deriv (u z) s) t -
          deriv (fun y ↦ c y ^ 2 * deriv (fun x ↦ u x t) y) z = 0) ∧
      (∀ t ∈ Set.Ioc 0 T, u 0 t = 0 ∧ u L t = 0) ∧
      (∀ z ∈ Set.Icc 0 L, u z 0 = u₀ z ∧ deriv (u z) 0 = 0)) := rfl

@[simp, grind =] lemma isDivergenceWaveSol_iff (L T : ℝ) (c u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsDivergenceWaveSol L T c u₀ u ↔
      (∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioc 0 T,
        deriv (fun s ↦ deriv (u z) s) t -
          deriv (fun y ↦ c y ^ 2 * deriv (fun x ↦ u x t) y) z = 0) ∧
      (∀ t ∈ Set.Ioc 0 T, u 0 t = 0 ∧ u L t = 0) ∧
      (∀ z ∈ Set.Icc 0 L, u z 0 = u₀ z ∧ deriv (u z) 0 = 0) := Iff.rfl

lemma IsDivergenceWaveSol.pde {L T : ℝ} {c u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsDivergenceWaveSol L T c u₀ u) {z t : ℝ} (hz : z ∈ Set.Ioo 0 L)
    (ht : t ∈ Set.Ioc 0 T) :
    deriv (fun s ↦ deriv (u z) s) t -
      deriv (fun y ↦ c y ^ 2 * deriv (fun x ↦ u x t) y) z = 0 :=
  h.1 z hz t ht

lemma IsDivergenceWaveSol.bc_left {L T : ℝ} {c u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsDivergenceWaveSol L T c u₀ u) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) : u 0 t = 0 :=
  (h.2.1 t ht).1

lemma IsDivergenceWaveSol.bc_right {L T : ℝ} {c u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsDivergenceWaveSol L T c u₀ u) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) : u L t = 0 :=
  (h.2.1 t ht).2

lemma IsDivergenceWaveSol.ic_disp {L T : ℝ} {c u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsDivergenceWaveSol L T c u₀ u) {z : ℝ} (hz : z ∈ Set.Icc 0 L) : u z 0 = u₀ z :=
  (h.2.2 z hz).1

lemma IsDivergenceWaveSol.ic_vel {L T : ℝ} {c u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsDivergenceWaveSol L T c u₀ u) {z : ℝ} (hz : z ∈ Set.Icc 0 L) : deriv (u z) 0 = 0 :=
  (h.2.2 z hz).2

/-- Product-rule expansion comparing the divergence-form spatial operator `∂_z(c² ∂_z u)` with
the non-divergence operator `c² ∂²_z u`. -/
theorem divergenceFluxDeriv_eq {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {z t : ℝ}
    (hc : DifferentiableAt ℝ c z)
    (hdu : DifferentiableAt ℝ (fun y ↦ deriv (fun x ↦ u x t) y) z) :
    deriv (fun y ↦ c y ^ 2 * deriv (fun x ↦ u x t) y) z =
      2 * c z * deriv c z * deriv (fun x ↦ u x t) z +
        c z ^ 2 * deriv (fun y ↦ deriv (fun x ↦ u x t) y) z := by
  have hcsq : HasDerivAt (fun y ↦ c y ^ 2) (2 * c z * deriv c z) z := by
    have h := hc.hasDerivAt.fun_pow 2
    simpa [pow_one, mul_assoc] using h
  have hmul := hcsq.fun_mul hdu.hasDerivAt
  simpa [mul_assoc] using hmul.deriv

/-- Whenever `c(z) ≠ 0`, `c'(z) ≠ 0`, and `∂_z u(z, t) ≠ 0`, the divergence-form spatial
derivative `∂_z(c² ∂_z u)` differs strictly from `c² ∂²_z u`. -/
theorem divergenceFluxDeriv_ne_of_deriv_ne {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {z t : ℝ}
    (hc : DifferentiableAt ℝ c z)
    (hdu : DifferentiableAt ℝ (fun y ↦ deriv (fun x ↦ u x t) y) z)
    (hc0 : c z ≠ 0) (hcd : deriv c z ≠ 0) (hud : deriv (fun x ↦ u x t) z ≠ 0) :
    deriv (fun y ↦ c y ^ 2 * deriv (fun x ↦ u x t) y) z ≠
      c z ^ 2 * deriv (fun y ↦ deriv (fun x ↦ u x t) y) z := by
  rw [divergenceFluxDeriv_eq hc hdu]
  intro heq
  have hzero : 2 * c z * deriv c z * deriv (fun x ↦ u x t) z = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h1 | h4
  · rcases mul_eq_zero.mp h1 with h2 | h3
    · rcases mul_eq_zero.mp h2 with h0 | hc0'
      · norm_num at h0
      · exact hc0 hc0'
    · exact hcd h3
  · exact hud h4

/-- Concrete smooth witness demonstrating that the divergence-form spatial derivative
`∂_z(c² ∂_z u)` differs from the non-divergence form `c² ∂²_z u` when `c` varies with `z`. -/
theorem exists_divergence_ne_nondivergence :
    ∃ (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (z t : ℝ),
      ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ (Function.uncurry u) ∧
      (∀ s, u 0 s = 0 ∧ u 1 s = 0) ∧
      deriv c z ≠ 0 ∧
      deriv (fun y ↦ c y ^ 2 * deriv (fun x ↦ u x t) y) z ≠
        c z ^ 2 * deriv (fun y ↦ deriv (fun x ↦ u x t) y) z := by
  let c : ℝ → ℝ := fun z ↦ 1 + z
  let u : ℝ → ℝ → ℝ := fun z _ ↦ z * (1 - z)
  refine ⟨c, u, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1 * (1 - p.1))
    fun_prop
  · intro s
    simp [u]
  · have hd : HasDerivAt c 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
    rw [hd.deriv]
    norm_num
  · have hc_diff : DifferentiableAt ℝ c 0 := by fun_prop
    have hdu_eq : (fun y : ℝ ↦ deriv (fun x : ℝ ↦ u x 0) y) = fun y ↦ 1 - 2 * y := by
      ext y
      have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 y := hasDerivAt_id y
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) y := by
        simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
      have hd : HasDerivAt (fun x : ℝ ↦ u x 0) (1 * (1 - y) + y * -1) y := h1.fun_mul h2
      rw [hd.deriv]
      ring
    have hdu_diff : DifferentiableAt ℝ (fun y : ℝ ↦ deriv (fun x : ℝ ↦ u x 0) y) 0 := by
      rw [hdu_eq]
      fun_prop
    have hcd : deriv c 0 ≠ 0 := by
      have hd : HasDerivAt c 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
      rw [hd.deriv]
      norm_num
    have hud : deriv (fun x : ℝ ↦ u x 0) 0 ≠ 0 := by
      have h0 : deriv (fun x : ℝ ↦ u x 0) 0 = 1 - 2 * 0 := congrFun hdu_eq 0
      rw [h0]
      norm_num
    exact divergenceFluxDeriv_ne_of_deriv_ne hc_diff hdu_diff (by norm_num [c]) hcd hud

/-- Whenever `c` is differentiable at `z` with `c z ≠ 0` and `deriv c z ≠ 0`, there exists a
smooth field `u` for which `∂_z(c² ∂_z u) ≠ c² ∂²_z u` at `z` for every `t`. -/
theorem exists_u_divergence_ne_nondivergence {c : ℝ → ℝ} {z : ℝ}
    (hc : DifferentiableAt ℝ c z) (hc0 : c z ≠ 0) (hcd : deriv c z ≠ 0) :
    ∃ u : ℝ → ℝ → ℝ, ContDiff ℝ ⊤ (Function.uncurry u) ∧ ∀ t : ℝ,
      deriv (fun y ↦ c y ^ 2 * deriv (fun x ↦ u x t) y) z ≠
        c z ^ 2 * deriv (fun y ↦ deriv (fun x ↦ u x t) y) z := by
  refine ⟨fun x _ ↦ x, ?_, ?_⟩
  · change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1)
    fun_prop
  · intro t
    have hdu_eq : (fun y : ℝ ↦ deriv (fun x : ℝ ↦ x) y) = fun _ ↦ 1 := by
      ext y
      exact (hasDerivAt_id y).deriv
    have hdu_diff : DifferentiableAt ℝ (fun y : ℝ ↦ deriv (fun x : ℝ ↦ x) y) z := by
      rw [hdu_eq]
      fun_prop
    have hud : deriv (fun x : ℝ ↦ x) z ≠ 0 := by
      have hz := congrFun hdu_eq z
      rw [hz]
      norm_num
    exact divergenceFluxDeriv_ne_of_deriv_ne (u := fun x _ ↦ x) (t := t)
      hc hdu_diff hc0 hcd hud

/-- For any nonzero string length `L`, constant speed `c₀`, and horizon `T`, the fundamental
standing mode `sin (π z / L) * cos (c₀ π t / L)` satisfies `IsDivergenceWaveSol`. -/
theorem isDivergenceWaveSol_standing {L : ℝ} (hL : L ≠ 0) (T c₀ : ℝ) :
    IsDivergenceWaveSol L T (fun _ ↦ c₀) (fun z ↦ Real.sin (Real.pi * z / L))
      (fun z t ↦ Real.sin (Real.pi * z / L) * Real.cos (c₀ * Real.pi * t / L)) := by
  let u : ℝ → ℝ → ℝ := fun z t ↦ Real.sin (Real.pi * z / L) * Real.cos (c₀ * Real.pi * t / L)
  have hdu_t : ∀ z s : ℝ,
      HasDerivAt (u z)
        (Real.sin (Real.pi * z / L) * (-Real.sin (c₀ * Real.pi * s / L) * (c₀ * Real.pi / L)))
        s := by
    intro z s
    have harg : HasDerivAt (fun r : ℝ ↦ c₀ * Real.pi * r / L) (c₀ * Real.pi / L) s := by
      have h1 : (fun r : ℝ ↦ c₀ * Real.pi * r / L) = fun r ↦ (c₀ * Real.pi / L) * r := by
        ext r; ring
      rw [h1]
      simpa using (hasDerivAt_id s).const_mul (c₀ * Real.pi / L)
    exact (harg.cos).const_mul (Real.sin (Real.pi * z / L))
  have hdu_tt : ∀ z t : ℝ,
      deriv (fun s ↦ deriv (u z) s) t =
        -(c₀ * Real.pi / L) ^ 2 *
          (Real.sin (Real.pi * z / L) * Real.cos (c₀ * Real.pi * t / L)) := by
    intro z t
    have h1 : (fun s ↦ deriv (u z) s) = fun s ↦
        -(Real.sin (Real.pi * z / L) * (c₀ * Real.pi / L)) *
          Real.sin (c₀ * Real.pi * s / L) := by
      ext s
      rw [(hdu_t z s).deriv]
      ring
    rw [h1]
    have harg : HasDerivAt (fun s : ℝ ↦ c₀ * Real.pi * s / L) (c₀ * Real.pi / L) t := by
      have h2 : (fun s : ℝ ↦ c₀ * Real.pi * s / L) = fun s ↦ (c₀ * Real.pi / L) * s := by
        ext s; ring
      rw [h2]
      simpa using (hasDerivAt_id t).const_mul (c₀ * Real.pi / L)
    have hfull := (harg.sin).const_mul (-(Real.sin (Real.pi * z / L) * (c₀ * Real.pi / L)))
    rw [hfull.deriv]
    ring
  have hdu_z : ∀ y t : ℝ,
      HasDerivAt (fun x ↦ u x t)
        (Real.cos (Real.pi * y / L) * (Real.pi / L) * Real.cos (c₀ * Real.pi * t / L)) y := by
    intro y t
    have harg : HasDerivAt (fun x : ℝ ↦ Real.pi * x / L) (Real.pi / L) y := by
      have h1 : (fun x : ℝ ↦ Real.pi * x / L) = fun x ↦ (Real.pi / L) * x := by
        ext x; ring
      rw [h1]
      simpa using (hasDerivAt_id y).const_mul (Real.pi / L)
    exact (harg.sin).mul_const (Real.cos (c₀ * Real.pi * t / L))
  have hdu_zz : ∀ z t : ℝ,
      deriv (fun y ↦ c₀ ^ 2 * deriv (fun x ↦ u x t) y) z =
        -(c₀ * Real.pi / L) ^ 2 *
          (Real.sin (Real.pi * z / L) * Real.cos (c₀ * Real.pi * t / L)) := by
    intro z t
    have h1 : (fun y ↦ c₀ ^ 2 * deriv (fun x ↦ u x t) y) = fun y ↦
        (c₀ ^ 2 * (Real.pi / L) * Real.cos (c₀ * Real.pi * t / L)) *
          Real.cos (Real.pi * y / L) := by
      ext y
      rw [(hdu_z y t).deriv]
      ring
    rw [h1]
    have harg : HasDerivAt (fun y : ℝ ↦ Real.pi * y / L) (Real.pi / L) z := by
      have h2 : (fun y : ℝ ↦ Real.pi * y / L) = fun y ↦ (Real.pi / L) * y := by
        ext y; ring
      rw [h2]
      simpa using (hasDerivAt_id z).const_mul (Real.pi / L)
    have hfull := (harg.cos).const_mul (c₀ ^ 2 * (Real.pi / L) * Real.cos (c₀ * Real.pi * t / L))
    rw [hfull.deriv]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro z _ t _
    rw [hdu_tt z t, hdu_zz z t, sub_self]
  · intro t _
    refine ⟨?_, ?_⟩
    · simp
    · have hpi : Real.pi * L / L = Real.pi := by field_simp [hL]
      simp [hpi]
  · intro z _
    refine ⟨?_, ?_⟩
    · simp
    · rw [(hdu_t z 0).deriv]
      simp

/-- Non-vacuity witness for `IsDivergenceWaveSol`: for any `L > 0`, `T > 0`, and `c₀ ≠ 0`,
there exists a non-static standing-wave solution on `(0, L) × (0, T]`. -/
theorem exists_isDivergenceWaveSol_standing {L T c₀ : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hc₀ : c₀ ≠ 0) :
    ∃ u : ℝ → ℝ → ℝ,
      IsDivergenceWaveSol L T (fun _ ↦ c₀) (fun z ↦ Real.sin (Real.pi * z / L)) u ∧
      ∃ z ∈ Set.Ioo 0 L, ∃ t ∈ Set.Ioc 0 T,
        deriv (fun s ↦ deriv (u z) s) t ≠ 0 := by
  let u : ℝ → ℝ → ℝ := fun z t ↦ Real.sin (Real.pi * z / L) * Real.cos (c₀ * Real.pi * t / L)
  refine ⟨u, isDivergenceWaveSol_standing hL.ne' T c₀, L / 2, ⟨by linarith, by linarith⟩, ?_⟩
  let t₀ : ℝ := min T (L / (3 * |c₀|))
  have habs_pos : 0 < 3 * |c₀| := by positivity
  have ht₀_pos : 0 < t₀ := lt_min hT (div_pos hL habs_pos)
  have ht₀_le_T : t₀ ≤ T := min_le_left _ _
  have ht₀_le_bound : t₀ ≤ L / (3 * |c₀|) := min_le_right _ _
  refine ⟨t₀, ⟨ht₀_pos, ht₀_le_T⟩, ?_⟩
  have hdu_t : ∀ s : ℝ,
      HasDerivAt (u (L / 2))
        (Real.sin (Real.pi * (L / 2) / L) *
          (-Real.sin (c₀ * Real.pi * s / L) * (c₀ * Real.pi / L))) s := by
    intro s
    have harg : HasDerivAt (fun r : ℝ ↦ c₀ * Real.pi * r / L) (c₀ * Real.pi / L) s := by
      have h1 : (fun r : ℝ ↦ c₀ * Real.pi * r / L) = fun r ↦ (c₀ * Real.pi / L) * r := by
        ext r; ring
      rw [h1]
      simpa using (hasDerivAt_id s).const_mul (c₀ * Real.pi / L)
    exact (harg.cos).const_mul (Real.sin (Real.pi * (L / 2) / L))
  have h1 : (fun s ↦ deriv (u (L / 2)) s) = fun s ↦
      -(Real.sin (Real.pi * (L / 2) / L) * (c₀ * Real.pi / L)) *
        Real.sin (c₀ * Real.pi * s / L) := by
    ext s
    rw [(hdu_t s).deriv]
    ring
  rw [h1]
  have harg : HasDerivAt (fun s : ℝ ↦ c₀ * Real.pi * s / L) (c₀ * Real.pi / L) t₀ := by
    have h2 : (fun s : ℝ ↦ c₀ * Real.pi * s / L) = fun s ↦ (c₀ * Real.pi / L) * s := by
      ext s; ring
    rw [h2]
    simpa using (hasDerivAt_id t₀).const_mul (c₀ * Real.pi / L)
  have hfull :=
    (harg.sin).const_mul (-(Real.sin (Real.pi * (L / 2) / L) * (c₀ * Real.pi / L)))
  rw [hfull.deriv]
  have hsin : Real.sin (Real.pi * (L / 2) / L) = 1 := by
    have harg_pi : Real.pi * (L / 2) / L = Real.pi / 2 := by field_simp [hL.ne']
    rw [harg_pi, Real.sin_pi_div_two]
  have hcos_arg_abs : |c₀ * Real.pi * t₀ / L| < Real.pi / 2 := by
    have hmul : |c₀ * Real.pi * t₀ / L| = (|c₀| * Real.pi / L) * t₀ := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos ht₀_pos, abs_of_pos hL]
      ring
    rw [hmul]
    have hle : (|c₀| * Real.pi / L) * t₀ ≤ (|c₀| * Real.pi / L) * (L / (3 * |c₀|)) :=
      mul_le_mul_of_nonneg_left ht₀_le_bound (by positivity)
    have hsimp : (|c₀| * Real.pi / L) * (L / (3 * |c₀|)) = Real.pi / 3 := by
      field_simp [hL.ne', abs_ne_zero.mpr hc₀]
    linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos (c₀ * Real.pi * t₀ / L) :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp hcos_arg_abs)
  have hcoef : c₀ * Real.pi / L ≠ 0 :=
    div_ne_zero (mul_ne_zero hc₀ Real.pi_ne_zero) hL.ne'
  rw [hsin]
  intro hzero
  have hprod : (c₀ * Real.pi / L) ^ 2 * Real.cos (c₀ * Real.pi * t₀ / L) = 0 := by
    linear_combination -hzero
  rcases mul_eq_zero.mp hprod with hsq | hcos0
  · exact hcoef (sq_eq_zero_iff.mp hsq)
  · exact hcos_pos.ne' hcos0

end WavePDE

/-! ### 2. Plucked Initial String Shape -/

section PluckedInitialShape

/-- Piecewise-linear plucked initial string displacement `u₀(z)` with peak height `h` at
interior position `z = L₁` on `[0, L]`. -/
noncomputable def pluckedInitialShape (L L₁ h z : ℝ) : ℝ :=
  if z ≤ L₁ then (h / L₁) * z else (h / (L - L₁)) * (L - z)

lemma pluckedInitialShape_def (L L₁ h z : ℝ) :
    pluckedInitialShape L L₁ h z =
      if z ≤ L₁ then (h / L₁) * z else (h / (L - L₁)) * (L - z) := rfl

lemma pluckedInitialShape_of_le {L L₁ h z : ℝ} (hz : z ≤ L₁) :
    pluckedInitialShape L L₁ h z = (h / L₁) * z := by
  simp [pluckedInitialShape_def, hz]

lemma pluckedInitialShape_of_lt {L L₁ h z : ℝ} (hz : L₁ < z) :
    pluckedInitialShape L L₁ h z = (h / (L - L₁)) * (L - z) := by
  simp [pluckedInitialShape_def, hz.not_ge]

/-- The plucked initial shape vanishes at the left endpoint `z = 0` when `0 < L₁`. -/
theorem pluckedInitialShape_zero {L L₁ h : ℝ} (hL₁ : 0 < L₁) :
    pluckedInitialShape L L₁ h 0 = 0 := by
  rw [pluckedInitialShape_of_le hL₁.le, mul_zero]

/-- The plucked initial shape vanishes at the right endpoint `z = L` when `L₁ < L`. -/
theorem pluckedInitialShape_length {L L₁ h : ℝ} (hL : L₁ < L) :
    pluckedInitialShape L L₁ h L = 0 := by
  rw [pluckedInitialShape_of_lt hL, sub_self, mul_zero]

/-- At the pluck location `z = L₁` (`L₁ ≠ 0`), the displacement attains height `h`. -/
theorem pluckedInitialShape_peak {L L₁ h : ℝ} (hL₁ : L₁ ≠ 0) :
    pluckedInitialShape L L₁ h L₁ = h := by
  rw [pluckedInitialShape_of_le le_rfl, div_mul_cancel₀ h hL₁]

/-- For `0 < L₁ < L`, the plucked initial shape is continuous on `ℝ`. -/
theorem continuous_pluckedInitialShape {L L₁ h : ℝ} (hL₁ : 0 < L₁) (hL : L₁ < L) :
    Continuous (pluckedInitialShape L L₁ h) := by
  have h1 : Continuous (fun z : ℝ ↦ (h / L₁) * z) := continuous_const.mul continuous_id
  have h2 : Continuous (fun z : ℝ ↦ (h / (L - L₁)) * (L - z)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have hmatch : (h / L₁) * L₁ = (h / (L - L₁)) * (L - L₁) := by
    rw [div_mul_cancel₀ h hL₁.ne', div_mul_cancel₀ h (sub_ne_zero.mpr hL.ne')]
  have heq : pluckedInitialShape L L₁ h =
      fun z ↦ if z ≤ L₁ then (h / L₁) * z else (h / (L - L₁)) * (L - z) := rfl
  rw [heq]
  exact Continuous.if_le h1 h2 continuous_id continuous_const (fun _ hz ↦ by
    rw [hz]
    exact hmatch)

/-- For `0 < L₁ < L` and `0 < h`, the plucked initial shape is strictly positive on `(0, L)`. -/
theorem pluckedInitialShape_pos {L L₁ h z : ℝ} (hL₁ : 0 < L₁) (hL : L₁ < L) (hh : 0 < h)
    (hz : z ∈ Set.Ioo 0 L) :
    0 < pluckedInitialShape L L₁ h z := by
  by_cases hzL₁ : z ≤ L₁
  · rw [pluckedInitialShape_of_le hzL₁]
    exact mul_pos (div_pos hh hL₁) hz.1
  · have hlt : L₁ < z := lt_of_not_ge hzL₁
    rw [pluckedInitialShape_of_lt hlt]
    exact mul_pos (div_pos hh (sub_pos.mpr hL)) (sub_pos.mpr hz.2)

/-- For `0 < L₁ < L` and `0 ≤ h`, the plucked initial shape is nonnegative on `[0, L]`. -/
theorem pluckedInitialShape_nonneg {L L₁ h z : ℝ} (hL₁ : 0 < L₁) (hL : L₁ < L) (hh : 0 ≤ h)
    (hz : z ∈ Set.Icc 0 L) :
    0 ≤ pluckedInitialShape L L₁ h z := by
  by_cases hzL₁ : z ≤ L₁
  · rw [pluckedInitialShape_of_le hzL₁]
    exact mul_nonneg (div_nonneg hh hL₁.le) hz.1
  · have hlt : L₁ < z := lt_of_not_ge hzL₁
    rw [pluckedInitialShape_of_lt hlt]
    exact mul_nonneg (div_nonneg hh (sub_nonneg.mpr hL.le)) (sub_nonneg.mpr hz.2)

/-- Interior grid sampling of `pluckedInitialShape` at the `m` interior nodes
`z_{i+1} = (i + 1) * L / (m + 1)`. -/
noncomputable def pluckedInitialGrid (L L₁ h : ℝ) (m : ℕ) : Fin m → ℝ :=
  fun i ↦ pluckedInitialShape L L₁ h ((i.1 + 1 : ℝ) * (L / ((m : ℝ) + 1)))

lemma pluckedInitialGrid_def (L L₁ h : ℝ) (m : ℕ) :
    pluckedInitialGrid L L₁ h m =
      fun i ↦ pluckedInitialShape L L₁ h ((i.1 + 1 : ℝ) * (L / ((m : ℝ) + 1))) := rfl

@[simp, grind =] lemma pluckedInitialGrid_apply (L L₁ h : ℝ) (m : ℕ) (i : Fin m) :
    pluckedInitialGrid L L₁ h m i =
      pluckedInitialShape L L₁ h ((i.1 + 1 : ℝ) * (L / ((m : ℝ) + 1))) := rfl

/-- When `0 < L₁ < L` and `0 < h`, every interior grid sample of the plucked shape is positive. -/
theorem pluckedInitialGrid_pos {L L₁ h : ℝ} (hL₁ : 0 < L₁) (hL : L₁ < L) (hh : 0 < h)
    (m : ℕ) (i : Fin m) :
    0 < pluckedInitialGrid L L₁ h m i := by
  rw [pluckedInitialGrid_apply]
  have hLpos : 0 < L := hL₁.trans hL
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hi_pos : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
  have hi_lt : (i.1 : ℝ) + 1 < (m : ℝ) + 1 := by
    exact_mod_cast Nat.succ_lt_succ i.isLt
  have hz_pos : 0 < ((i.1 : ℝ) + 1) * (L / ((m : ℝ) + 1)) :=
    mul_pos hi_pos (div_pos hLpos hm1_pos)
  have hz_lt : ((i.1 : ℝ) + 1) * (L / ((m : ℝ) + 1)) < L := by
    have hdiv_lt : ((i.1 : ℝ) + 1) / ((m : ℝ) + 1) < 1 := (div_lt_one hm1_pos).mpr hi_lt
    calc
      ((i.1 : ℝ) + 1) * (L / ((m : ℝ) + 1)) = (((i.1 : ℝ) + 1) / ((m : ℝ) + 1)) * L := by ring
      _ < 1 * L := mul_lt_mul_of_pos_right hdiv_lt hLpos
      _ = L := one_mul L
  exact pluckedInitialShape_pos hL₁ hL hh ⟨hz_pos, hz_lt⟩

end PluckedInitialShape

/-! ### 3. Discrete Quadratic Misfit Objective and Sensor Observation Operators -/

section QuadMisfitObjective

/-- Discrete quadratic data-misfit objective with additive regularization:
`J(x, p) = (1 / 2) ‖H x - d‖² + (β / 2) R(p)`. -/
noncomputable def quadMisfitObj {XIdx OIdx UIdx : Type*} [Fintype XIdx] [Fintype OIdx]
    (H : Matrix OIdx XIdx ℝ) (d : OIdx → ℝ) (β : ℝ) (R : (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (p : UIdx → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((H *ᵥ x - d) ⬝ᵥ (H *ᵥ x - d)) + (β / 2) * R p

lemma quadMisfitObj_def {XIdx OIdx UIdx : Type*} [Fintype XIdx] [Fintype OIdx]
    (H : Matrix OIdx XIdx ℝ) (d : OIdx → ℝ) (β : ℝ) (R : (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (p : UIdx → ℝ) :
    quadMisfitObj H d β R x p =
      (1 / 2 : ℝ) * ((H *ᵥ x - d) ⬝ᵥ (H *ᵥ x - d)) + (β / 2) * R p := rfl

/-- Sparse sensor observation matrix extracting displacement components `u_i^k` (`Sum.inl i`,
`i ∈ S`) at each time level `k : Fin N` from `x : Fin N × (Fin m ⊕ Fin m) → ℝ`. -/
noncomputable def sensorObsMatrix (N m : ℕ) (S : Finset (Fin m)) :
    Matrix (Fin N × {i : Fin m // i ∈ S}) (Fin N × (Fin m ⊕ Fin m)) ℝ :=
  Matrix.of fun r c ↦ if c = (r.1, Sum.inl r.2.1) then 1 else 0

lemma sensorObsMatrix_def (N m : ℕ) (S : Finset (Fin m)) :
    sensorObsMatrix N m S =
      Matrix.of fun r c ↦ if c = (r.1, Sum.inl r.2.1) then 1 else 0 := rfl

@[simp, grind =] lemma sensorObsMatrix_apply (N m : ℕ) (S : Finset (Fin m))
    (r : Fin N × {j : Fin m // j ∈ S}) (c : Fin N × (Fin m ⊕ Fin m)) :
    sensorObsMatrix N m S r c = if c = (r.1, Sum.inl r.2.1) then 1 else 0 := rfl

/-- Applying `sensorObsMatrix N m S` to a space-time state vector selects `x (k, Sum.inl i.1)` at
every `(k, i)`. -/
@[simp] theorem sensorObsMatrix_mulVec (N m : ℕ) (S : Finset (Fin m))
    (x : Fin N × (Fin m ⊕ Fin m) → ℝ) :
    sensorObsMatrix N m S *ᵥ x = fun r ↦ x (r.1, Sum.inl r.2.1) := by
  ext ⟨k, i⟩
  rw [Matrix.mulVec, dotProduct]
  simp [ite_mul]

theorem sensorObsMatrix_mulVec_apply (N m : ℕ) (S : Finset (Fin m))
    (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (k : Fin N) (i : {j : Fin m // j ∈ S}) :
    (sensorObsMatrix N m S *ᵥ x) (k, i) = x (k, Sum.inl i.1) := by
  simp

/-- Equivalence between `quadMisfitObj (sensorObsMatrix N m S)` and the double sum over time
levels and attached sensor indices. -/
theorem quadMisfitObj_sensorObsMatrix_eq_attachSum {UIdx : Type*} (N m : ℕ)
    (S : Finset (Fin m)) (d : Fin N × {i : Fin m // i ∈ S} → ℝ) (β : ℝ)
    (R : (UIdx → ℝ) → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : UIdx → ℝ) :
    quadMisfitObj (sensorObsMatrix N m S) d β R x p =
      (1 / 2 : ℝ) * ∑ k : Fin N, ∑ i ∈ S.attach, (x (k, Sum.inl i.1) - d (k, i)) ^ 2 +
        (β / 2) * R p := by
  rw [quadMisfitObj_def, sensorObsMatrix_mulVec, dotProduct, Fintype.sum_prod_type]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- Equivalence between `quadMisfitObj (sensorObsMatrix N m S)` and the explicit double sum
`(1 / 2) ∑ k, ∑ i ∈ S, (x (k, Sum.inl i) - d k i)² + (β / 2) R(p)`. -/
theorem quadMisfitObj_sensorObsMatrix_eq_doubleSum {UIdx : Type*} (N m : ℕ)
    (S : Finset (Fin m)) (d : Fin N → Fin m → ℝ) (β : ℝ) (R : (UIdx → ℝ) → ℝ)
    (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : UIdx → ℝ) :
    quadMisfitObj (sensorObsMatrix N m S) (fun r ↦ d r.1 r.2.1) β R x p =
      (1 / 2 : ℝ) * ∑ k : Fin N, ∑ i ∈ S, (x (k, Sum.inl i) - d k i) ^ 2 +
        (β / 2) * R p := by
  rw [quadMisfitObj_sensorObsMatrix_eq_attachSum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Finset.sum_attach S (fun i ↦ (x (k, Sum.inl i) - d k i) ^ 2)

/-- Single-step sensor observation matrix extracting observed displacements `u_i` (`i ∈ S`) from
a single time-level state vector `x^k : Fin m ⊕ Fin m → ℝ`. -/
noncomputable def sensorObsStepMatrix (m : ℕ) (S : Finset (Fin m)) :
    Matrix {i : Fin m // i ∈ S} (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun i s ↦ if s = Sum.inl i.1 then 1 else 0

lemma sensorObsStepMatrix_def (m : ℕ) (S : Finset (Fin m)) :
    sensorObsStepMatrix m S = Matrix.of fun i s ↦ if s = Sum.inl i.1 then 1 else 0 := rfl

@[simp, grind =] lemma sensorObsStepMatrix_apply (m : ℕ) (S : Finset (Fin m))
    (i : {j : Fin m // j ∈ S}) (s : Fin m ⊕ Fin m) :
    sensorObsStepMatrix m S i s = if s = Sum.inl i.1 then 1 else 0 := rfl

@[simp] theorem sensorObsStepMatrix_mulVec (m : ℕ) (S : Finset (Fin m))
    (xk : Fin m ⊕ Fin m → ℝ) :
    sensorObsStepMatrix m S *ᵥ xk = fun i ↦ xk (Sum.inl i.1) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp [ite_mul]

/-- Per-time-level row slice of `sensorObsMatrix N m S` extracting observed displacement
components at time level `k : Fin N`. -/
noncomputable def sensorObsSliceMatrix (N m : ℕ) (S : Finset (Fin m)) (k : Fin N) :
    Matrix {i : Fin m // i ∈ S} (Fin N × (Fin m ⊕ Fin m)) ℝ :=
  Matrix.of fun i c ↦ sensorObsMatrix N m S (k, i) c

lemma sensorObsSliceMatrix_def (N m : ℕ) (S : Finset (Fin m)) (k : Fin N) :
    sensorObsSliceMatrix N m S k = Matrix.of fun i c ↦ sensorObsMatrix N m S (k, i) c := rfl

@[simp, grind =] lemma sensorObsSliceMatrix_apply (N m : ℕ) (S : Finset (Fin m))
    (k : Fin N) (i : {j : Fin m // j ∈ S}) (c : Fin N × (Fin m ⊕ Fin m)) :
    sensorObsSliceMatrix N m S k i c =
      if c = (k, Sum.inl i.1) then 1 else 0 := rfl

@[simp] theorem sensorObsSliceMatrix_mulVec (N m : ℕ) (S : Finset (Fin m)) (k : Fin N)
    (x : Fin N × (Fin m ⊕ Fin m) → ℝ) :
    sensorObsSliceMatrix N m S k *ᵥ x = fun i ↦ x (k, Sum.inl i.1) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp [ite_mul]

/-- Final-time sensor slice matrix `H_N` extracting observed displacement components at step
`N - 1` from the stacked state vector `x`. -/
noncomputable def sensorObsFinalMatrix (N m : ℕ) (S : Finset (Fin m)) :
    Matrix {i : Fin m // i ∈ S} (Fin N × (Fin m ⊕ Fin m)) ℝ :=
  Matrix.of fun i c ↦ if c.1.1 = N - 1 ∧ c.2 = Sum.inl i.1 then 1 else 0

lemma sensorObsFinalMatrix_def (N m : ℕ) (S : Finset (Fin m)) :
    sensorObsFinalMatrix N m S =
      Matrix.of fun i c ↦ if c.1.1 = N - 1 ∧ c.2 = Sum.inl i.1 then 1 else 0 := rfl

@[simp, grind =] lemma sensorObsFinalMatrix_apply (N m : ℕ) (S : Finset (Fin m))
    (i : {j : Fin m // j ∈ S}) (c : Fin N × (Fin m ⊕ Fin m)) :
    sensorObsFinalMatrix N m S i c =
      if c.1.1 = N - 1 ∧ c.2 = Sum.inl i.1 then 1 else 0 := rfl

theorem sensorObsFinalMatrix_eq_slice {N : ℕ} (hN : 0 < N) (m : ℕ) (S : Finset (Fin m)) :
    sensorObsFinalMatrix N m S =
      sensorObsSliceMatrix N m S ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  ext i ⟨k', s⟩
  simp only [sensorObsFinalMatrix_apply, sensorObsSliceMatrix_apply, Prod.mk.injEq, Fin.ext_iff]

/-- Applying `sensorObsFinalMatrix N m S` to `x` extracts the observed displacement components at
the final time step `N - 1`. -/
theorem sensorObsFinalMatrix_mulVec {N : ℕ} (hN : 0 < N) (m : ℕ) (S : Finset (Fin m))
    (x : Fin N × (Fin m ⊕ Fin m) → ℝ) :
    sensorObsFinalMatrix N m S *ᵥ x =
      fun i ↦ x (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, Sum.inl i.1) := by
  rw [sensorObsFinalMatrix_eq_slice hN, sensorObsSliceMatrix_mulVec]

private noncomputable def mulVecRowCLM {XIdx OIdx : Type*} [Fintype XIdx]
    (H : Matrix OIdx XIdx ℝ) (k : OIdx) : (XIdx → ℝ) →L[ℝ] ℝ :=
  ∑ j : XIdx, H k j • ContinuousLinearMap.proj (R := ℝ) j

private lemma mulVecRowCLM_apply {XIdx OIdx : Type*} [Fintype XIdx]
    (H : Matrix OIdx XIdx ℝ) (k : OIdx) (v : XIdx → ℝ) :
    mulVecRowCLM H k v = (H *ᵥ v) k := by
  simp [mulVecRowCLM, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_quadMisfitData {XIdx OIdx : Type*} [Fintype XIdx] [Fintype OIdx]
    (H : Matrix OIdx XIdx ℝ) (d : OIdx → ℝ) (x : XIdx → ℝ) :
    HasFDerivAt (fun x' : XIdx → ℝ ↦ (1 / 2 : ℝ) * ((H *ᵥ x' - d) ⬝ᵥ (H *ᵥ x' - d)))
      ((1 / 2 : ℝ) • ∑ k : OIdx, (2 * ((H *ᵥ x) k - d k)) • mulVecRowCLM H k) x := by
  have hsum_eq : (fun x' : XIdx → ℝ ↦ (1 / 2 : ℝ) * ((H *ᵥ x' - d) ⬝ᵥ (H *ᵥ x' - d))) =
      fun x' ↦ (1 / 2 : ℝ) * ∑ k : OIdx, (mulVecRowCLM H k x' - d k) ^ 2 := by
    ext x'
    simp [dotProduct, mulVecRowCLM_apply, sq]
  rw [hsum_eq]
  have hterm : ∀ k : OIdx,
      HasFDerivAt (fun x' : XIdx → ℝ ↦ (mulVecRowCLM H k x' - d k) ^ 2)
        ((2 * ((H *ᵥ x) k - d k)) • mulVecRowCLM H k) x := by
    intro k
    have hlin : HasFDerivAt (fun x' : XIdx → ℝ ↦ mulVecRowCLM H k x' - d k)
        (mulVecRowCLM H k) x :=
      (mulVecRowCLM H k).hasFDerivAt.sub_const (d k)
    have hsq := hlin.pow 2
    simpa [mulVecRowCLM_apply, pow_one, mul_smul] using hsq
  exact (HasFDerivAt.fun_sum fun k _ ↦ hterm k).const_mul (1 / 2 : ℝ)

/-- Joint `ContDiffAt` regularity of `quadMisfitObj H d β R` whenever `R` is `ContDiffAt ℝ n`
at `p`. -/
theorem contDiffAt_quadMisfitObj {XIdx OIdx UIdx : Type*}
    [Fintype XIdx] [Fintype OIdx] [Fintype UIdx]
    (H : Matrix OIdx XIdx ℝ) (d : OIdx → ℝ) (β : ℝ) (R : (UIdx → ℝ) → ℝ)
    {n : ℕ∞ω} {x : XIdx → ℝ} {p : UIdx → ℝ} (hR : ContDiffAt ℝ n R p) :
    ContDiffAt ℝ n (Function.uncurry (quadMisfitObj H d β R)) (x, p) := by
  have hdata_eq : (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
      (1 / 2 : ℝ) * ((H *ᵥ q.1 - d) ⬝ᵥ (H *ᵥ q.1 - d))) =
      fun q ↦ (1 / 2 : ℝ) * ∑ k : OIdx, (mulVecRowCLM H k q.1 - d k) ^ 2 := by
    ext q
    simp [dotProduct, mulVecRowCLM_apply, sq]
  have hdata : ContDiffAt ℝ n (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
      (1 / 2 : ℝ) * ((H *ᵥ q.1 - d) ⬝ᵥ (H *ᵥ q.1 - d))) (x, p) := by
    rw [hdata_eq]
    refine contDiffAt_const.mul (ContDiffAt.sum fun k _ ↦ ?_)
    exact (((mulVecRowCLM H k).contDiff.comp contDiff_fst).contDiffAt.sub contDiffAt_const).pow 2
  have hreg : ContDiffAt ℝ n (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ (β / 2) * R q.2) (x, p) :=
    contDiffAt_const.mul (hR.comp (x, p) contDiffAt_snd)
  have huncurry : Function.uncurry (quadMisfitObj H d β R) =
      fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
        (1 / 2 : ℝ) * ((H *ᵥ q.1 - d) ⬝ᵥ (H *ᵥ q.1 - d)) + (β / 2) * R q.2 := by
    ext q
    rfl
  rw [huncurry]
  exact hdata.add hreg

/-- Joint Fréchet differentiability of `quadMisfitObj H d β R` at `(x, p)` whenever `R` is
differentiable at `p`. -/
theorem differentiableAt_quadMisfitObj {XIdx OIdx UIdx : Type*}
    [Fintype XIdx] [Fintype OIdx] [Finite UIdx]
    (H : Matrix OIdx XIdx ℝ) (d : OIdx → ℝ) (β : ℝ) (R : (UIdx → ℝ) → ℝ)
    {x : XIdx → ℝ} {p : UIdx → ℝ} (hR : DifferentiableAt ℝ R p) :
    DifferentiableAt ℝ (Function.uncurry (quadMisfitObj H d β R)) (x, p) := by
  cases nonempty_fintype UIdx
  have hdata_raw : DifferentiableAt ℝ
      (fun x' : XIdx → ℝ ↦ (1 / 2 : ℝ) * ((H *ᵥ x' - d) ⬝ᵥ (H *ᵥ x' - d))) x :=
    (hasFDerivAt_quadMisfitData H d x).differentiableAt
  have hdata : DifferentiableAt ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
      (1 / 2 : ℝ) * ((H *ᵥ q.1 - d) ⬝ᵥ (H *ᵥ q.1 - d))) (x, p) :=
    DifferentiableAt.comp (g := fun x' : XIdx → ℝ ↦
      (1 / 2 : ℝ) * ((H *ᵥ x' - d) ⬝ᵥ (H *ᵥ x' - d))) (f := Prod.fst) (x, p)
      hdata_raw differentiableAt_fst
  have hreg : DifferentiableAt ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ (β / 2) * R q.2) (x, p) :=
    (hR.comp (x, p) differentiableAt_snd).const_mul (β / 2)
  have huncurry : Function.uncurry (quadMisfitObj H d β R) =
      fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
        (1 / 2 : ℝ) * ((H *ᵥ q.1 - d) ⬝ᵥ (H *ᵥ q.1 - d)) + (β / 2) * R q.2 := by
    ext q
    rfl
  rw [huncurry]
  exact hdata.fun_add hreg

/-- State partial gradient of `quadMisfitObj`: `∂J/∂x = Hᵀ (H x - d)`. -/
theorem partialGradX_quadMisfitObj {XIdx OIdx UIdx : Type*}
    [Fintype XIdx] [Fintype OIdx] [DecidableEq XIdx]
    (H : Matrix OIdx XIdx ℝ) (d : OIdx → ℝ) (β : ℝ) (R : (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (p : UIdx → ℝ) :
    AdjointSensitivity.partialGradX (quadMisfitObj H d β R) x p = Hᵀ *ᵥ (H *ᵥ x - d) := by
  have hconst : HasFDerivAt (fun _ : XIdx → ℝ ↦ (β / 2) * R p)
      (0 : (XIdx → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_const ((β / 2) * R p) x
  have hsum : HasFDerivAt (fun x' : XIdx → ℝ ↦ quadMisfitObj H d β R x' p)
      (((1 / 2 : ℝ) • ∑ k : OIdx, (2 * ((H *ᵥ x) k - d k)) • mulVecRowCLM H k) + 0) x :=
    (hasFDerivAt_quadMisfitData H d x).fun_add hconst
  ext j
  rw [AdjointSensitivity.partialGradX_apply, hsum.fderiv]
  simp only [add_zero, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    mulVecRowCLM_apply]
  have hmul : H *ᵥ (Pi.single j (1 : ℝ)) = fun k ↦ H k j := by
    ext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmul, Matrix.mulVec, dotProduct]
  calc
    (1 / 2 : ℝ) * ∑ k : OIdx, (2 * ((H *ᵥ x) k - d k)) * H k j
        = ∑ k : OIdx, ((H *ᵥ x) k - d k) * H k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    _ = ∑ k : OIdx, Hᵀ j k * (H *ᵥ x - d) k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.transpose_apply, mul_comm]

/-- Parameter partial gradient of `quadMisfitObj`: `∂J/∂p = (β / 2) • ∇R(p)`. -/
theorem partialGradU_quadMisfitObj {XIdx OIdx UIdx : Type*}
    [Fintype XIdx] [Fintype OIdx] [Finite UIdx] [DecidableEq UIdx]
    (H : Matrix OIdx XIdx ℝ) (d : OIdx → ℝ) (β : ℝ) (R : (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) {p : UIdx → ℝ} (hR : DifferentiableAt ℝ R p) :
    AdjointSensitivity.partialGradU (quadMisfitObj H d β R) x p =
      (β / 2) • AdjointSensitivity.coordGrad R p := by
  cases nonempty_fintype UIdx
  rw [AdjointSensitivity.partialGradU_def]
  have hslice : (fun u' ↦ quadMisfitObj H d β R x u') =
      fun u' ↦ (1 / 2 : ℝ) * ((H *ᵥ x - d) ⬝ᵥ (H *ᵥ x - d)) + (β / 2) * R u' := rfl
  rw [hslice, AdjointSensitivity.coordGrad_add (differentiableAt_const _) (hR.const_mul (β / 2)),
    AdjointSensitivity.coordGrad_const, zero_add,
    AdjointSensitivity.coordGrad_const_mul (β / 2) hR]

/-- Observed displacement components of `∂J/∂x` equal the measurement residual `u_i^k - d_i^k`. -/
theorem partialGradX_quadMisfitObj_sensor_observed {UIdx : Type*} (N m : ℕ)
    (S : Finset (Fin m)) (d : Fin N × {i : Fin m // i ∈ S} → ℝ) (β : ℝ)
    (R : (UIdx → ℝ) → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : UIdx → ℝ)
    (k : Fin N) {i : Fin m} (hi : i ∈ S) :
    AdjointSensitivity.partialGradX (quadMisfitObj (sensorObsMatrix N m S) d β R) x p
        (k, Sum.inl i) =
      x (k, Sum.inl i) - d (k, ⟨i, hi⟩) := by
  rw [partialGradX_quadMisfitObj, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hsingle : ∀ k' : Fin N,
      (∑ j : {r : Fin m // r ∈ S},
        (sensorObsMatrix N m S)ᵀ (k, Sum.inl i) (k', j) *
          (sensorObsMatrix N m S *ᵥ x - d) (k', j)) =
      if k' = k then x (k, Sum.inl i) - d (k, ⟨i, hi⟩) else 0 := by
    intro k'
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [Matrix.transpose_apply]
      · intro j _ hj
        have hjval : j.1 ≠ i := fun h ↦ hj (Subtype.ext h)
        simp [Matrix.transpose_apply, hjval.symm]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨i, hi⟩ : {r : Fin m // r ∈ S})) hmem
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : (sensorObsMatrix N m S)ᵀ (k, Sum.inl i) (k', j) = 0 := by
        simp [Matrix.transpose_apply, Ne.symm hk]
      rw [h0, zero_mul]
  simp_rw [hsingle]
  simp

/-- Unobserved spatial nodes have zero entry in `∂J/∂x` under `sensorObsMatrix`. -/
theorem partialGradX_quadMisfitObj_sensor_unobserved {UIdx : Type*} (N m : ℕ)
    (S : Finset (Fin m)) (d : Fin N × {i : Fin m // i ∈ S} → ℝ) (β : ℝ)
    (R : (UIdx → ℝ) → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : UIdx → ℝ)
    (k : Fin N) {i : Fin m} (hi : i ∉ S) :
    AdjointSensitivity.partialGradX (quadMisfitObj (sensorObsMatrix N m S) d β R) x p
        (k, Sum.inl i) = 0 := by
  rw [partialGradX_quadMisfitObj, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hne : r.2.1 ≠ i := fun h ↦ hi (h ▸ r.2.2)
  have h0 : (sensorObsMatrix N m S)ᵀ (k, Sum.inl i) r = 0 := by
    simp [Matrix.transpose_apply, hne.symm]
  rw [h0, zero_mul]

/-- Velocity components `Sum.inr j` always have zero entry in `∂J/∂x` under `sensorObsMatrix`. -/
theorem partialGradX_quadMisfitObj_sensor_velocity {UIdx : Type*} (N m : ℕ)
    (S : Finset (Fin m)) (d : Fin N × {i : Fin m // i ∈ S} → ℝ) (β : ℝ)
    (R : (UIdx → ℝ) → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : UIdx → ℝ)
    (k : Fin N) (j : Fin m) :
    AdjointSensitivity.partialGradX (quadMisfitObj (sensorObsMatrix N m S) d β R) x p
        (k, Sum.inr j) = 0 := by
  rw [partialGradX_quadMisfitObj, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have h0 : (sensorObsMatrix N m S)ᵀ (k, Sum.inr j) r = 0 := by
    simp [Matrix.transpose_apply]
  rw [h0, zero_mul]

/-- Terminal adjoint right-hand side `r_N = -∂J/∂x|_{x^N}` agrees with
`-(sensorObsStepMatrix m S)ᵀ *ᵥ (sensorObsStepMatrix m S *ᵥ x^N - d_N)` at time step `N - 1`
and agrees with `-(sensorObsFinalMatrix N m S)ᵀ *ᵥ (sensorObsFinalMatrix N m S *ᵥ x - d_N)`
along the terminal block, vanishing on velocity components and unobserved displacement nodes. -/
theorem neg_partialGradX_quadMisfitObj_sensor_final {UIdx : Type*} {N : ℕ} (hN : 0 < N)
    (m : ℕ) (S : Finset (Fin m)) (d : Fin N × {i : Fin m // i ∈ S} → ℝ) (β : ℝ)
    (R : (UIdx → ℝ) → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : UIdx → ℝ) :
    let kN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    let dN : {i : Fin m // i ∈ S} → ℝ := fun i ↦ d (kN, i)
    let rN : Fin m ⊕ Fin m → ℝ :=
      fun s ↦ -(AdjointSensitivity.partialGradX
        (quadMisfitObj (sensorObsMatrix N m S) d β R) x p (kN, s))
    rN = -(sensorObsStepMatrix m S)ᵀ *ᵥ
        (sensorObsStepMatrix m S *ᵥ (fun s ↦ x (kN, s)) - dN) ∧
      (∀ s, (-(sensorObsFinalMatrix N m S)ᵀ *ᵥ
        (sensorObsFinalMatrix N m S *ᵥ x - dN)) (kN, s) = rN s) ∧
      (∀ k : Fin N, k ≠ kN → ∀ s,
        (-(sensorObsFinalMatrix N m S)ᵀ *ᵥ
          (sensorObsFinalMatrix N m S *ᵥ x - dN)) (k, s) = 0) ∧
      (∀ j : Fin m, rN (Sum.inr j) = 0) ∧
      (∀ i : Fin m, i ∉ S → rN (Sum.inl i) = 0) := by
  intro kN dN rN
  have hstep : rN = -(sensorObsStepMatrix m S)ᵀ *ᵥ
      (sensorObsStepMatrix m S *ᵥ (fun s ↦ x (kN, s)) - dN) := by
    ext s
    cases s with
    | inl i =>
      by_cases hi : i ∈ S
      · have hr : rN (Sum.inl i) = -(x (kN, Sum.inl i) - d (kN, ⟨i, hi⟩)) := by
          rw [show rN (Sum.inl i) =
            -(AdjointSensitivity.partialGradX
              (quadMisfitObj (sensorObsMatrix N m S) d β R) x p (kN, Sum.inl i)) from rfl]
          rw [partialGradX_quadMisfitObj_sensor_observed N m S d β R x p kN hi]
        rw [hr, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct,
          Finset.sum_eq_single ⟨i, hi⟩]
        · simp [Matrix.transpose_apply, dN]
        · intro j _ hj
          have hjne : j.1 ≠ i := fun h ↦ hj (Subtype.ext h)
          simp [Matrix.transpose_apply, hjne.symm]
        · intro hmem
          exact absurd (Finset.mem_univ (⟨i, hi⟩ : {r : Fin m // r ∈ S})) hmem
      · have hr : rN (Sum.inl i) = 0 := by
          rw [show rN (Sum.inl i) =
            -(AdjointSensitivity.partialGradX
              (quadMisfitObj (sensorObsMatrix N m S) d β R) x p (kN, Sum.inl i)) from rfl]
          rw [partialGradX_quadMisfitObj_sensor_unobserved N m S d β R x p kN hi, neg_zero]
        rw [hr, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct, eq_comm, neg_eq_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hjne : j.1 ≠ i := fun h ↦ hi (h ▸ j.2)
        have h0 : (sensorObsStepMatrix m S)ᵀ (Sum.inl i) j = 0 := by
          simp [Matrix.transpose_apply, hjne.symm]
        rw [h0, zero_mul]
    | inr j =>
      have hr : rN (Sum.inr j) = 0 := by
        rw [show rN (Sum.inr j) =
          -(AdjointSensitivity.partialGradX
            (quadMisfitObj (sensorObsMatrix N m S) d β R) x p (kN, Sum.inr j)) from rfl]
        rw [partialGradX_quadMisfitObj_sensor_velocity N m S d β R x p kN j, neg_zero]
      rw [hr, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct, eq_comm, neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : (sensorObsStepMatrix m S)ᵀ (Sum.inr j) i = 0 := by
        simp [Matrix.transpose_apply]
      rw [h0, zero_mul]
  refine ⟨hstep, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [hstep, sensorObsFinalMatrix_mulVec hN]
    simp only [Matrix.neg_mulVec, Pi.neg_apply]
    congr 1
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.transpose_apply, kN]
  · intro k hk s
    rw [Matrix.neg_mulVec, Pi.neg_apply, neg_eq_zero]
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hkval : k.1 ≠ N - 1 := fun h ↦ hk (Fin.ext h)
    have h0 : (sensorObsFinalMatrix N m S)ᵀ (k, s) i = 0 := by
      simp [Matrix.transpose_apply, hkval]
    rw [h0, zero_mul]
  · intro j
    rw [show rN (Sum.inr j) =
      -(AdjointSensitivity.partialGradX
        (quadMisfitObj (sensorObsMatrix N m S) d β R) x p (kN, Sum.inr j)) from rfl]
    rw [partialGradX_quadMisfitObj_sensor_velocity, neg_zero]
  · intro i hi
    rw [show rN (Sum.inl i) =
      -(AdjointSensitivity.partialGradX
        (quadMisfitObj (sensorObsMatrix N m S) d β R) x p (kN, Sum.inl i)) from rfl]
    rw [partialGradX_quadMisfitObj_sensor_unobserved N m S d β R x p kN hi, neg_zero]

end QuadMisfitObjective

/-! ### 4. First-Difference Smoothness Regularizer -/

section SmoothnessRegularizer

/-- Discrete first-difference smoothness penalty:
`R(p) = ∑ j : Fin (n - 1), ((p_{j+1} - p_j) / Δz)²`. -/
noncomputable def firstDiffSmoothness {n : ℕ} (dz : ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ j : Fin (n - 1), ((p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) / dz) ^ 2

lemma firstDiffSmoothness_def {n : ℕ} (dz : ℝ) (p : Fin n → ℝ) :
    firstDiffSmoothness dz p =
      ∑ j : Fin (n - 1), ((p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) / dz) ^ 2 := rfl

/-- The first-difference smoothness penalty is always nonnegative. -/
theorem firstDiffSmoothness_nonneg {n : ℕ} (dz : ℝ) (p : Fin n → ℝ) :
    0 ≤ firstDiffSmoothness dz p := by
  rw [firstDiffSmoothness_def]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- For `Δz ≠ 0` and `0 < n`, `firstDiffSmoothness dz p = 0` if and only if `p` is constant. -/
theorem firstDiffSmoothness_eq_zero_iff {n : ℕ} (hn : 0 < n) {dz : ℝ} (hdz : dz ≠ 0)
    (p : Fin n → ℝ) :
    firstDiffSmoothness dz p = 0 ↔ ∀ i j : Fin n, p i = p j := by
  constructor
  · intro hzero
    rw [firstDiffSmoothness_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hzero
    have hstep : ∀ (j : ℕ) (hj : j + 1 < n), p ⟨j + 1, hj⟩ = p ⟨j, Nat.lt_of_succ_lt hj⟩ := by
      intro j hj
      have hj' : j < n - 1 := by omega
      have hterm := hzero ⟨j, hj'⟩ (Finset.mem_univ _)
      have hdiv : (p ⟨j + 1, hj⟩ - p ⟨j, Nat.lt_of_succ_lt hj⟩) / dz = 0 :=
        sq_eq_zero_iff.mp hterm
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hdz)
    have hbase : ∀ (k : ℕ) (hk : k < n), p ⟨k, hk⟩ = p ⟨0, hn⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        exact (hstep k hk).trans (ih (Nat.lt_of_succ_lt hk))
    intro i j
    exact (hbase i.1 i.isLt).trans (hbase j.1 j.isLt).symm
  · intro hconst
    rw [firstDiffSmoothness_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hconst ⟨j.1 + 1, by omega⟩ ⟨j.1, by omega⟩, sub_self, zero_div, sq_eq_zero_iff]

private noncomputable def firstDiffCLM {n : ℕ} (dz : ℝ) (j : Fin (n - 1)) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (1 / dz) • (ContinuousLinearMap.proj (R := ℝ) ⟨j.1 + 1, by omega⟩ -
    ContinuousLinearMap.proj (R := ℝ) ⟨j.1, by omega⟩)

private lemma firstDiffCLM_apply {n : ℕ} (dz : ℝ) (j : Fin (n - 1)) (p : Fin n → ℝ) :
    firstDiffCLM dz j p = (p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) / dz := by
  simp [firstDiffCLM, div_eq_inv_mul]

/-- The first-difference smoothness regularizer is `ContDiff ℝ ⊤` on `Fin n → ℝ`. -/
theorem contDiff_firstDiffSmoothness {n : ℕ} (dz : ℝ) :
    ContDiff ℝ ⊤ (firstDiffSmoothness (n := n) dz) := by
  have heq : firstDiffSmoothness (n := n) dz =
      fun p ↦ ∑ j : Fin (n - 1), (firstDiffCLM dz j p) ^ 2 := by
    ext p
    simp [firstDiffSmoothness_def, firstDiffCLM_apply]
  rw [heq]
  exact ContDiff.sum fun j _ ↦ (firstDiffCLM dz j).contDiff.pow 2

/-- The first-difference smoothness regularizer is everywhere differentiable on `Fin n → ℝ`. -/
theorem differentiable_firstDiffSmoothness {n : ℕ} (dz : ℝ) :
    Differentiable ℝ (firstDiffSmoothness (n := n) dz) :=
  (contDiff_firstDiffSmoothness dz).differentiable (by simp)

/-- Exact coordinate gradient of `firstDiffSmoothness dz` at `p`:
`(∇R(p))_i` equals `(2 / Δz²)(p_i - p_{i-1})` (if `i > 0`) plus
`(2 / Δz²)(p_i - p_{i+1})` (if `i + 1 < n`). -/
theorem coordGrad_firstDiffSmoothness {n : ℕ} (dz : ℝ) (p : Fin n → ℝ) (i : Fin n) :
    AdjointSensitivity.coordGrad (firstDiffSmoothness dz) p i =
      (if h0 : 0 < i.1 then (2 / dz ^ 2) * (p i - p ⟨i.1 - 1, by omega⟩) else 0) +
      (if h1 : i.1 + 1 < n then (2 / dz ^ 2) * (p i - p ⟨i.1 + 1, h1⟩) else 0) := by
  have hfd : HasFDerivAt (firstDiffSmoothness dz)
      (∑ j : Fin (n - 1), (2 * firstDiffCLM dz j p) • firstDiffCLM dz j) p := by
    have heq : firstDiffSmoothness (n := n) dz =
        fun q ↦ ∑ j : Fin (n - 1), (firstDiffCLM dz j q) ^ 2 := by
      ext q
      simp [firstDiffSmoothness_def, firstDiffCLM_apply]
    rw [heq]
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have h := ((firstDiffCLM dz j).hasFDerivAt (x := p)).pow 2
    simpa [pow_one, mul_smul] using h
  rw [AdjointSensitivity.coordGrad_apply, hfd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, firstDiffCLM_apply]
  have hsplit : (∑ j : Fin (n - 1),
      2 * ((p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) / dz) *
        (((Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) ⟨j.1 + 1, by omega⟩ -
          (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) ⟨j.1, by omega⟩) / dz)) =
      (∑ j : Fin (n - 1),
        (2 / dz ^ 2) * (p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) *
          (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) ⟨j.1 + 1, by omega⟩) -
      (∑ j : Fin (n - 1),
        (2 / dz ^ 2) * (p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) *
          (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) ⟨j.1, by omega⟩) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit]
  have hleft : (∑ j : Fin (n - 1),
      (2 / dz ^ 2) * (p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) *
        (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) ⟨j.1 + 1, by omega⟩) =
      if h0 : 0 < i.1 then (2 / dz ^ 2) * (p i - p ⟨i.1 - 1, by omega⟩) else 0 := by
    by_cases h0 : 0 < i.1
    · simp only [h0, ↓reduceDIte]
      let j₀ : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj₀_succ : (⟨j₀.1 + 1, by omega⟩ : Fin n) = i := by
          ext; dsimp [j₀]; omega
        have hj₀_val : (⟨j₀.1, by omega⟩ : Fin n) = ⟨i.1 - 1, by omega⟩ := rfl
        rw [hj₀_succ, hj₀_val, Pi.single_eq_same, mul_one]
      · intro j _ hj
        have hne : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i := by
          intro heq
          apply hj
          ext
          have hv := congrArg Fin.val heq
          dsimp [j₀] at hv ⊢
          omega
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    · simp only [h0, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      simp [hne]
  have hright : (∑ j : Fin (n - 1),
      (2 / dz ^ 2) * (p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) *
        (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) ⟨j.1, by omega⟩) =
      if h1 : i.1 + 1 < n then (2 / dz ^ 2) * (p ⟨i.1 + 1, h1⟩ - p i) else 0 := by
    by_cases h1 : i.1 + 1 < n
    · simp only [h1, ↓reduceDIte]
      let j₁ : Fin (n - 1) := ⟨i.1, by omega⟩
      rw [Finset.sum_eq_single j₁]
      · have hj₁_succ : (⟨j₁.1 + 1, by omega⟩ : Fin n) = ⟨i.1 + 1, h1⟩ := rfl
        have hj₁_val : (⟨j₁.1, by omega⟩ : Fin n) = i := by ext; rfl
        rw [hj₁_succ, hj₁_val, Pi.single_eq_same, mul_one]
      · intro j _ hj
        have hne : (⟨j.1, by omega⟩ : Fin n) ≠ i := by
          intro heq
          apply hj
          ext
          have hv := congrArg Fin.val heq
          dsimp [j₁] at hv ⊢
          exact hv
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ j₁) hmem
    · simp only [h1, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (⟨j.1, by omega⟩ : Fin n) ≠ i := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      simp [hne]
  rw [hleft, hright]
  by_cases h0 : 0 < i.1 <;> by_cases h1 : i.1 + 1 < n <;> simp [h0, h1] <;> ring

/-- Coordinate gradient of `firstDiffSmoothness dz` at an interior node `0 < i.1` and
`i.1 + 1 < n`. -/
theorem coordGrad_firstDiffSmoothness_interior {n : ℕ} (dz : ℝ) (p : Fin n → ℝ) (i : Fin n)
    (h0 : 0 < i.1) (h1 : i.1 + 1 < n) :
    AdjointSensitivity.coordGrad (firstDiffSmoothness dz) p i =
      (2 / dz ^ 2) * (2 * p i - p ⟨i.1 - 1, by omega⟩ - p ⟨i.1 + 1, h1⟩) := by
  rw [coordGrad_firstDiffSmoothness]
  simp [h0, h1]
  ring

/-- Coordinate gradient of `firstDiffSmoothness dz` at the left endpoint `0` when `1 < n`. -/
theorem coordGrad_firstDiffSmoothness_zero {n : ℕ} (hn : 1 < n) (dz : ℝ) (p : Fin n → ℝ) :
    AdjointSensitivity.coordGrad (firstDiffSmoothness dz) p ⟨0, by omega⟩ =
      (2 / dz ^ 2) * (p ⟨0, by omega⟩ - p ⟨1, hn⟩) := by
  rw [coordGrad_firstDiffSmoothness]
  simp [hn]

/-- Coordinate gradient of `firstDiffSmoothness dz` at the right endpoint `n - 1` when `1 < n`. -/
theorem coordGrad_firstDiffSmoothness_last {n : ℕ} (hn : 1 < n) (dz : ℝ) (p : Fin n → ℝ) :
    AdjointSensitivity.coordGrad (firstDiffSmoothness dz) p ⟨n - 1, by omega⟩ =
      (2 / dz ^ 2) * (p ⟨n - 1, by omega⟩ - p ⟨n - 2, by omega⟩) := by
  rw [coordGrad_firstDiffSmoothness]
  have hpos : 0 < n - 1 := by omega
  have hnot : ¬ n - 1 + 1 < n := by omega
  simp only [hpos, ↓reduceDIte, hnot, add_zero]
  rw [show (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega)]

end SmoothnessRegularizer

/-! ### 5. Concrete `m = 5`, `N = 3` Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness on `m = 5` interior nodes and `N = 3` time steps: `quadMisfitObj` with
`sensorObsMatrix`, `pluckedInitialGrid`, and `firstDiffSmoothness` evaluates to an explicit positive
value (`23 / 2`) with nonzero `partialGradX` on observed displacements, zero `partialGradX` on
unobserved displacements and nonzero-valued velocity entries, and nonzero `partialGradU`. -/
theorem exists_quadMisfitObj_firstDiffSmoothness_witness :
    let S : Finset (Fin 5) := {1, 3}
    let H := sensorObsMatrix 3 5 S
    let d : Fin 3 × {i : Fin 5 // i ∈ S} → ℝ := fun _ ↦ 0
    let β : ℝ := 2
    let R : (Fin 5 → ℝ) → ℝ := firstDiffSmoothness 1
    let x : Fin 3 × (Fin 5 ⊕ Fin 5) → ℝ := fun r ↦
      match r.2 with
      | Sum.inl i => pluckedInitialGrid 6 2 2 5 i
      | Sum.inr _ => 1
    let p : Fin 5 → ℝ := fun j ↦ (j.1 : ℝ) + 1
    quadMisfitObj H d β R x p = 23 / 2 ∧
      0 < quadMisfitObj H d β R x p ∧
      AdjointSensitivity.partialGradX (quadMisfitObj H d β R) x p (0, Sum.inl 1) ≠ 0 ∧
      AdjointSensitivity.partialGradX (quadMisfitObj H d β R) x p (0, Sum.inl 0) = 0 ∧
      AdjointSensitivity.partialGradX (quadMisfitObj H d β R) x p (0, Sum.inr 1) = 0 ∧
      AdjointSensitivity.partialGradU (quadMisfitObj H d β R) x p 0 ≠ 0 := by
  intro S H d β R x p
  have hgrid1 : pluckedInitialGrid 6 2 2 5 1 = 2 := by
    rw [pluckedInitialGrid_apply, pluckedInitialShape_of_le (by norm_num)]
    norm_num
  have hgrid3 : pluckedInitialGrid 6 2 2 5 3 = 1 := by
    rw [pluckedInitialGrid_apply, pluckedInitialShape_of_lt (by norm_num)]
    norm_num
  have hJ : quadMisfitObj H d β R x p = 23 / 2 := by
    have hsum : quadMisfitObj H d β R x p =
        (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ i ∈ S, (x (k, Sum.inl i) - 0) ^ 2 +
          (β / 2) * R p := by
      simpa [H, d] using quadMisfitObj_sensorObsMatrix_eq_doubleSum 3 5 S (fun _ _ ↦ 0) β R x p
    have hS : ∀ k : Fin 3, (∑ i ∈ S, (x (k, Sum.inl i) - 0) ^ 2) = 5 := by
      intro k
      have h13 : (1 : Fin 5) ≠ 3 := by decide
      simp only [S, Finset.sum_pair h13, x, sub_zero, hgrid1, hgrid3]
      norm_num
    have hR : R p = 4 := by
      rw [show R p = ∑ j : Fin 4, ((p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) / 1) ^ 2 from rfl]
      rw [Fin.sum_univ_four]
      simp [p]
      norm_num
    rw [hsum]
    simp_rw [hS]
    rw [hR]
    simp [β]
    norm_num
  refine ⟨hJ, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 : Fin 5) ∈ S := by decide
    rw [partialGradX_quadMisfitObj_sensor_observed 3 5 S d β R x p 0 h1]
    rw [show x (0, Sum.inl 1) = pluckedInitialGrid 6 2 2 5 1 from rfl, hgrid1]
    simp [d]
  · have h0 : (0 : Fin 5) ∉ S := by decide
    exact partialGradX_quadMisfitObj_sensor_unobserved 3 5 S d β R x p 0 h0
  · exact partialGradX_quadMisfitObj_sensor_velocity 3 5 S d β R x p 0 1
  · rw [partialGradU_quadMisfitObj H d β R x
      ((differentiable_firstDiffSmoothness 1).differentiableAt)]
    rw [Pi.smul_apply, coordGrad_firstDiffSmoothness]
    simp [β, p]

end Witness

end DiscreteAdjoint

end Papers.arxiv_2610_04789
