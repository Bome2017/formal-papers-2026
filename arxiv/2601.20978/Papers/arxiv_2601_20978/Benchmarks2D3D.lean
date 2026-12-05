module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Khosravi and Mehdi Tatari,
   "Characteristic-Based Physics-Informed Neural Networks for Advection Equations with a Focus
   on Discontinuous Solutions", arXiv:2601.20978v2, https://arxiv.org/abs/2601.20978v2. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20978.AdvectionProblem
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multidimensional Benchmark Advection Problems (Sections 4.1, 4.3, and 4.4)

Formalizes the three multidimensional benchmark problems from Sections 4.1, 4.3, and 4.4 of Omid
Khosravi and Mehdi Tatari,
*Characteristic-Based Physics-Informed Neural Networks for Advection Equations with a Focus on
Discontinuous Solutions* (`arXiv:2601.20978v2`, `PINNs_en.tex`, lines 243--319 and 404--485),
using standard Lean axioms.

## Overview

1. **Section 4.1 (2D rigid rotation, lines 243--319)**: `rot2DVel`, `rot2DFlow` (group law,
   ODE, radial invariance), `rot2DSquareIC`, `rot2DExactSol` (IC, `[0, 1]` range, characteristic
   constancy, boundary vanishing, PDE on `rot2DInterior`/`rot2DExterior`), `rot2DCorners`.
2. **Section 4.3 (3D Gaussian rotation, lines 404--441)**: `rot3DVel`, Rodrigues flow
   `rot3DFlow` (time-zero, group law, ODE, sum and `ℓ²` norm conservation), `gauss3DIC`,
   `gauss3DExactSol` (IC, `(0, 1]` range, `ContDiff ℝ ⊤`, global PDE, `exp (-20)` boundary bound).
3. **Section 4.4 (3D nonlinear manufactured solution, lines 442--485)**: `nonlin3DVel`,
   `nonlin3DExactSol`, `nonlin3DSource` (`PINNs_en.tex:459`), IC, `(0, 1]` range, `ContDiff ℝ ⊤`,
   global PDE satisfaction, and sharp `exp (-36.1)` boundary bound on `[-2, 2]³ × [0, 1]`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_20978

open Set
open scoped Topology

/-! ### Shared PDE Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

private lemma isClassicalAdvectionSolutionDim_of_open_const {d : ℕ}
    {v : (Fin d → ℝ) → Fin d → ℝ} {S : Set ((Fin d → ℝ) × ℝ)} {u : (Fin d → ℝ) × ℝ → ℝ}
    {c : ℝ} (hS : IsOpen S) (hu : ∀ q ∈ S, u q = c) :
    IsClassicalAdvectionSolutionDim (fun x _ _ ↦ v x) (fun _ _ ↦ 0) S u := by
  rw [isClassicalAdvectionSolutionDim_iff]
  intro x t hxt
  have hev : ∀ᶠ q in 𝓝 (x, t), u q = c := Filter.Eventually.mono (hS.mem_nhds hxt) hu
  have hdiff : DifferentiableAt ℝ u (x, t) :=
    ((hasFDerivAt_const c (x, t)).congr_of_eventuallyEq hev).differentiableAt
  have ht_ev : ∀ᶠ s in 𝓝 t, u (x, s) = c :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hev
  have ht_deriv : deriv (fun s ↦ u (x, s)) t = 0 :=
    ((hasDerivAt_const t c).congr_of_eventuallyEq ht_ev).deriv
  have hx_deriv : ∀ j : Fin d, deriv (fun y ↦ u (Function.update x j y, t)) (x j) = 0 := by
    intro j
    have hupd_cont : Continuous fun y : ℝ ↦ (Function.update x j y, t) :=
      (continuous_pi fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa using continuous_id'
        · simpa [hkj] using continuous_const).prodMk continuous_const
    have hupd_tendsto :
        Filter.Tendsto (fun y : ℝ ↦ (Function.update x j y, t)) (𝓝 (x j)) (𝓝 (x, t)) := by
      simpa only [Function.update_eq_self] using (hupd_cont.continuousAt (x := x j)).tendsto
    exact ((hasDerivAt_const (x j) c).congr_of_eventuallyEq (hupd_tendsto.eventually hev)).deriv
  refine ⟨hdiff, ?_⟩
  rw [advectionOpDim_apply, timePartialDim_apply, ht_deriv]
  simp only [spaceGradDim_apply, hx_deriv, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]

private lemma advectionOpDim_eq_zero_of_characteristic_deriv {d : ℕ}
    {a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ} {f : (Fin d → ℝ) → ℝ → ℝ}
    {u : (Fin d → ℝ) × ℝ → ℝ} {γ : ℝ → Fin d → ℝ} {x : Fin d → ℝ} {t : ℝ}
    (hu_diff : DifferentiableAt ℝ u (x, t)) (hγt : γ t = x)
    (hγ_deriv : HasDerivAt γ (a x t (u (x, t))) t)
    (hu_char : HasDerivAt (fun s ↦ u (γ s, s)) (f x t) t) :
    advectionOpDim a f u (x, t) = 0 := by
  set v := a x t (u (x, t))
  have hu_at : HasFDerivAt u (fderiv ℝ u (x, t)) (γ t, t) := by
    simpa only [hγt] using hu_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ u (γ s, s)) (fderiv ℝ u (x, t) (v, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t (hl := hu_at)
      (hf := (hγ_deriv.prodMk (hasDerivAt_id t) : HasDerivAt (fun s : ℝ ↦ (γ s, s)) (v, 1) t))
  have ht_eq : fderiv ℝ u (x, t) (0, 1) = timePartialDim u (x, t) := by
    have ht_deriv : HasDerivAt (fun s ↦ u (x, s)) (fderiv ℝ u (x, t) (0, 1)) t :=
      hu_diff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    rw [timePartialDim_apply, ht_deriv.deriv]
  have hx_slice : DifferentiableAt ℝ (fun y ↦ u (y, t)) x :=
    hu_diff.comp x (differentiableAt_id.prodMk (differentiableAt_const t))
  have hfderiv_space : fderiv ℝ u (x, t) (v, 0) = fderiv ℝ (fun y ↦ u (y, t)) x v := by
    have h2 : HasFDerivAt (fun y : Fin d → ℝ ↦ u (y, t))
        ((fderiv ℝ u (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) x :=
      hu_diff.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
      congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L v) h2.fderiv.symm
  have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  have hspace_eq : fderiv ℝ u (x, t) (v, 0) = ∑ j : Fin d, v j * spaceGradDim u (x, t) j := by
    rw [hfderiv_space]; conv_lhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, spaceGradDim_eq_fderiv hx_slice j]
  have heq : fderiv ℝ u (x, t) (v, 1) = f x t := hcomp.unique hu_char
  have hsplit : (v, (1 : ℝ)) = (v, (0 : ℝ)) + (0, (1 : ℝ)) := by ext <;> simp
  rw [hsplit, map_add, hspace_eq, ht_eq] at heq
  rw [advectionOpDim_apply]; linarith

/-! ### 1. Section 4.1: Two-Dimensional Rigid-Body Rotation (lines 243--319) -/

section RigidRotation2D

/-- Rigid-body rotation velocity field `(-(y - 1), x - 1)` about `(1, 1)` (line 247). -/
def rot2DVel (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-(x 1 - 1), x 0 - 1]
lemma rot2DVel_def : rot2DVel = fun x : Fin 2 → ℝ ↦ ![-(x 1 - 1), x 0 - 1] := by
  funext x; rw [rot2DVel]
@[simp, grind =] lemma rot2DVel_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    rot2DVel x i = ![-(x 1 - 1), x 0 - 1] i := by rw [rot2DVel]
theorem isLinearAdvectionVelocity_rot2DVel :
    IsLinearAdvectionVelocity (fun (x : Fin 2 → ℝ) _ _ ↦ rot2DVel x) := by
  rw [isLinearAdvectionVelocity_iff]; exact fun _ _ _ _ ↦ rfl

/-- Exact rigid-body rotation characteristic flow about `(1, 1)` at time `t`. -/
def rot2DFlow (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 + (x 0 - 1) * Real.cos t - (x 1 - 1) * Real.sin t,
    1 + (x 0 - 1) * Real.sin t + (x 1 - 1) * Real.cos t]
lemma rot2DFlow_def : rot2DFlow = fun (t : ℝ) (x : Fin 2 → ℝ) ↦
    ![1 + (x 0 - 1) * Real.cos t - (x 1 - 1) * Real.sin t,
      1 + (x 0 - 1) * Real.sin t + (x 1 - 1) * Real.cos t] := by funext t x; rw [rot2DFlow]
@[simp, grind =] lemma rot2DFlow_apply (t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    rot2DFlow t x i = ![1 + (x 0 - 1) * Real.cos t - (x 1 - 1) * Real.sin t,
      1 + (x 0 - 1) * Real.sin t + (x 1 - 1) * Real.cos t] i := by rw [rot2DFlow]

theorem rot2DFlow_zero (x : Fin 2 → ℝ) : rot2DFlow 0 x = x := by
  funext i; fin_cases i <;> simp [Real.cos_zero, Real.sin_zero]

theorem rot2DFlow_add (t s : ℝ) (x : Fin 2 → ℝ) :
    rot2DFlow (t + s) x = rot2DFlow t (rot2DFlow s x) := by
  funext i; rcases fin2_cases i with rfl | rfl <;>
    · simp only [rot2DFlow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add,
        Real.sin_add]; ring

theorem rot2DFlow_neg_left (t : ℝ) (x : Fin 2 → ℝ) : rot2DFlow (-t) (rot2DFlow t x) = x := by
  rw [← rot2DFlow_add, neg_add_cancel, rot2DFlow_zero]
theorem rot2DFlow_neg_right (t : ℝ) (x : Fin 2 → ℝ) : rot2DFlow t (rot2DFlow (-t) x) = x := by
  rw [← rot2DFlow_add, add_neg_cancel, rot2DFlow_zero]

/-- `rot2DFlow` solves the characteristic ODE `d/dt x(t) = rot2DVel (x(t))`. -/
theorem hasDerivAt_rot2DFlow (t : ℝ) (x₀ : Fin 2 → ℝ) :
    HasDerivAt (fun s ↦ rot2DFlow s x₀) (rot2DVel (rot2DFlow t x₀)) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rcases fin2_cases i with rfl | rfl
  · have h0 : HasDerivAt (fun s ↦ 1 + (x₀ 0 - 1) * Real.cos s - (x₀ 1 - 1) * Real.sin s)
        (0 + (x₀ 0 - 1) * (-Real.sin t) - (x₀ 1 - 1) * Real.cos t) t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_cos t).const_mul (x₀ 0 - 1))).sub
        ((Real.hasDerivAt_sin t).const_mul (x₀ 1 - 1))
    simpa only [rot2DFlow_apply, rot2DVel_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
      h0.congr_deriv (by ring)
  · have h1 : HasDerivAt (fun s ↦ 1 + (x₀ 0 - 1) * Real.sin s + (x₀ 1 - 1) * Real.cos s)
        (0 + (x₀ 0 - 1) * Real.cos t + (x₀ 1 - 1) * (-Real.sin t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_sin t).const_mul (x₀ 0 - 1))).add
        ((Real.hasDerivAt_cos t).const_mul (x₀ 1 - 1))
    simpa only [rot2DFlow_apply, rot2DVel_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
      h1.congr_deriv (by ring)

/-- Rigid rotation preserves squared Euclidean distance to `(1, 1)`. -/
theorem rot2DFlow_sqDist_center (t : ℝ) (x : Fin 2 → ℝ) :
    (rot2DFlow t x 0 - 1) ^ 2 + (rot2DFlow t x 1 - 1) ^ 2 = (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 := by
  simp only [rot2DFlow_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) * (Real.cos_sq_add_sin_sq t)

private lemma continuous_rot2DFlow_back :
    Continuous fun p : (Fin 2 → ℝ) × ℝ ↦ rot2DFlow (-p.2) p.1 := by
  refine continuous_pi fun i ↦ ?_
  have hp0 : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0 := (continuous_apply 0).comp continuous_fst
  have hp1 : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 1 := (continuous_apply 1).comp continuous_fst
  have hcos : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦ Real.cos (-p.2) :=
    Real.continuous_cos.comp continuous_snd.neg
  have hsin : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦ Real.sin (-p.2) :=
    Real.continuous_sin.comp continuous_snd.neg
  rcases fin2_cases i with rfl | rfl
  · have hc0 : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦
        1 + (p.1 0 - 1) * Real.cos (-p.2) - (p.1 1 - 1) * Real.sin (-p.2) :=
      (continuous_const.add ((hp0.sub continuous_const).mul hcos)).sub
        ((hp1.sub continuous_const).mul hsin)
    simpa only [rot2DFlow_apply, Matrix.cons_val_zero] using hc0
  · have hc1 : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦
        1 + (p.1 0 - 1) * Real.sin (-p.2) + (p.1 1 - 1) * Real.cos (-p.2) :=
      (continuous_const.add ((hp0.sub continuous_const).mul hsin)).add
        ((hp1.sub continuous_const).mul hcos)
    simpa only [rot2DFlow_apply, Matrix.cons_val_one, Matrix.cons_val_zero] using hc1

/-- Discontinuous square-pulse initial condition on `[0.7, 1.3]²` (line 250). -/
def rot2DSquareIC (x : Fin 2 → ℝ) : ℝ :=
  if x 0 ∈ Icc (0.7 : ℝ) 1.3 ∧ x 1 ∈ Icc (0.7 : ℝ) 1.3 then 1 else 0
lemma rot2DSquareIC_def : rot2DSquareIC = fun x : Fin 2 → ℝ ↦
    if x 0 ∈ Icc (0.7 : ℝ) 1.3 ∧ x 1 ∈ Icc (0.7 : ℝ) 1.3 then 1 else 0 := by
  funext x; rw [rot2DSquareIC]
@[simp, grind =] lemma rot2DSquareIC_apply (x : Fin 2 → ℝ) :
    rot2DSquareIC x = if x 0 ∈ Icc (0.7 : ℝ) 1.3 ∧ x 1 ∈ Icc (0.7 : ℝ) 1.3 then 1 else 0 := by
  rw [rot2DSquareIC]
theorem rot2DSquareIC_mem_Icc (x : Fin 2 → ℝ) : rot2DSquareIC x ∈ Icc (0 : ℝ) 1 := by
  rw [rot2DSquareIC_apply]; split_ifs <;> norm_num
theorem rot2DSquareIC_eq_zero_of_sqDist_gt {x : Fin 2 → ℝ}
    (hx : 0.18 < (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) : rot2DSquareIC x = 0 := by
  rw [rot2DSquareIC_apply, ite_eq_right_iff]
  intro hmem; nlinarith [hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2]

/-- Exact solution of the 2D rigid-body rotation benchmark (`u(x, t) = u₀(Φ_{-t}(x))`). -/
def rot2DExactSol (p : (Fin 2 → ℝ) × ℝ) : ℝ := rot2DSquareIC (rot2DFlow (-p.2) p.1)
lemma rot2DExactSol_def :
    rot2DExactSol = fun p : (Fin 2 → ℝ) × ℝ ↦ rot2DSquareIC (rot2DFlow (-p.2) p.1) := by
  funext p; rw [rot2DExactSol]
@[simp, grind =] lemma rot2DExactSol_apply (x : Fin 2 → ℝ) (t : ℝ) :
    rot2DExactSol (x, t) = rot2DSquareIC (rot2DFlow (-t) x) := by rw [rot2DExactSol]
theorem rot2DExactSol_ic (x : Fin 2 → ℝ) : rot2DExactSol (x, 0) = rot2DSquareIC x := by
  rw [rot2DExactSol_apply, neg_zero, rot2DFlow_zero]
theorem rot2DExactSol_mem_Icc (p : (Fin 2 → ℝ) × ℝ) : rot2DExactSol p ∈ Icc (0 : ℝ) 1 := by
  rcases p with ⟨x, t⟩; rw [rot2DExactSol_apply]; exact rot2DSquareIC_mem_Icc _
theorem rot2DExactSol_along_char (t : ℝ) (x₀ : Fin 2 → ℝ) :
    rot2DExactSol (rot2DFlow t x₀, t) = rot2DSquareIC x₀ := by
  rw [rot2DExactSol_apply, rot2DFlow_neg_left]

/-- On the boundary of `[0, 2]²` (`x 0 ∈ {0, 2}` or `x 1 ∈ {0, 2}`), squared distance from `(1, 1)`
is at least `1 > 0.18`, so `rot2DExactSol (x, t) = 0` for all `t : ℝ`. -/
theorem rot2DExactSol_eq_zero_on_boundary {x : Fin 2 → ℝ}
    (hb : x 0 = 0 ∨ x 0 = 2 ∨ x 1 = 0 ∨ x 1 = 2) (t : ℝ) : rot2DExactSol (x, t) = 0 := by
  rw [rot2DExactSol_apply]; refine rot2DSquareIC_eq_zero_of_sqDist_gt ?_
  rw [rot2DFlow_sqDist_center]
  have h1 : 1 ≤ (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 := by
    rcases hb with h | h | h | h <;> rw [h] <;> nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
  linarith

/-- Open interior of the rotated square pulse in space-time. -/
def rot2DInterior : Set ((Fin 2 → ℝ) × ℝ) :=
  {p | rot2DFlow (-p.2) p.1 0 ∈ Ioo (0.7 : ℝ) 1.3 ∧ rot2DFlow (-p.2) p.1 1 ∈ Ioo (0.7 : ℝ) 1.3}
lemma rot2DInterior_def : rot2DInterior = {p : (Fin 2 → ℝ) × ℝ |
    rot2DFlow (-p.2) p.1 0 ∈ Ioo (0.7 : ℝ) 1.3 ∧
      rot2DFlow (-p.2) p.1 1 ∈ Ioo (0.7 : ℝ) 1.3} := by rw [rot2DInterior]
@[simp, grind =] lemma mem_rot2DInterior_iff (p : (Fin 2 → ℝ) × ℝ) : p ∈ rot2DInterior ↔
    rot2DFlow (-p.2) p.1 0 ∈ Ioo (0.7 : ℝ) 1.3 ∧
      rot2DFlow (-p.2) p.1 1 ∈ Ioo (0.7 : ℝ) 1.3 := by rw [rot2DInterior]; rfl

/-- Open exterior of the rotated square pulse in space-time. -/
def rot2DExterior : Set ((Fin 2 → ℝ) × ℝ) :=
  {p | rot2DFlow (-p.2) p.1 0 ∉ Icc (0.7 : ℝ) 1.3 ∨ rot2DFlow (-p.2) p.1 1 ∉ Icc (0.7 : ℝ) 1.3}
lemma rot2DExterior_def : rot2DExterior = {p : (Fin 2 → ℝ) × ℝ |
    rot2DFlow (-p.2) p.1 0 ∉ Icc (0.7 : ℝ) 1.3 ∨
      rot2DFlow (-p.2) p.1 1 ∉ Icc (0.7 : ℝ) 1.3} := by rw [rot2DExterior]
@[simp, grind =] lemma mem_rot2DExterior_iff (p : (Fin 2 → ℝ) × ℝ) : p ∈ rot2DExterior ↔
    rot2DFlow (-p.2) p.1 0 ∉ Icc (0.7 : ℝ) 1.3 ∨
      rot2DFlow (-p.2) p.1 1 ∉ Icc (0.7 : ℝ) 1.3 := by rw [rot2DExterior]; rfl

theorem isOpen_rot2DInterior : IsOpen rot2DInterior := by
  rw [rot2DInterior_def]
  exact (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_rot2DFlow_back)).inter
    (isOpen_Ioo.preimage ((continuous_apply 1).comp continuous_rot2DFlow_back))
theorem isOpen_rot2DExterior : IsOpen rot2DExterior := by
  rw [rot2DExterior_def]
  exact (isClosed_Icc.isOpen_compl.preimage
    ((continuous_apply 0).comp continuous_rot2DFlow_back)).union
    (isClosed_Icc.isOpen_compl.preimage ((continuous_apply 1).comp continuous_rot2DFlow_back))

theorem rot2DExactSol_eq_one_on_interior {p : (Fin 2 → ℝ) × ℝ} (hp : p ∈ rot2DInterior) :
    rot2DExactSol p = 1 := by
  rcases p with ⟨x, t⟩; rw [mem_rot2DInterior_iff] at hp; rw [rot2DExactSol_apply,
    rot2DSquareIC_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩ h
theorem rot2DExactSol_eq_zero_on_exterior {p : (Fin 2 → ℝ) × ℝ} (hp : p ∈ rot2DExterior) :
    rot2DExactSol p = 0 := by
  rcases p with ⟨x, t⟩; rw [mem_rot2DExterior_iff] at hp; rw [rot2DExactSol_apply,
    rot2DSquareIC_apply]
  refine ite_eq_right_iff.mpr fun hmem ↦ ?_
  rcases hp with h0 | h1 <;> [exact absurd hmem.1 h0; exact absurd hmem.2 h1]

/-- Classical PDE satisfaction on the open interior of the rotated square. -/
theorem rot2DExactSol_isClassicalAdvectionSolution_interior :
    IsClassicalAdvectionSolutionDim (fun (x : Fin 2 → ℝ) _ _ ↦ rot2DVel x) (fun _ _ ↦ 0)
      rot2DInterior rot2DExactSol :=
  isClassicalAdvectionSolutionDim_of_open_const isOpen_rot2DInterior
    fun _ hp ↦ rot2DExactSol_eq_one_on_interior hp
/-- Classical PDE satisfaction on the open exterior of the rotated square. -/
theorem rot2DExactSol_isClassicalAdvectionSolution_exterior :
    IsClassicalAdvectionSolutionDim (fun (x : Fin 2 → ℝ) _ _ ↦ rot2DVel x) (fun _ _ ↦ 0)
      rot2DExterior rot2DExactSol :=
  isClassicalAdvectionSolutionDim_of_open_const isOpen_rot2DExterior
    fun _ hp ↦ rot2DExactSol_eq_zero_on_exterior hp

/-- The four corners of `[0.7, 1.3]²` tracked for the corner-preserving median filter (Fig. 2). -/
def rot2DCorners : Fin 4 → Fin 2 → ℝ := ![![0.7, 0.7], ![1.3, 0.7], ![1.3, 1.3], ![0.7, 1.3]]
lemma rot2DCorners_def :
    rot2DCorners = ![![0.7, 0.7], ![1.3, 0.7], ![1.3, 1.3], ![0.7, 1.3]] := by rw [rot2DCorners]
@[simp, grind =] lemma rot2DCorners_apply (k : Fin 4) (i : Fin 2) :
    rot2DCorners k i = ![![0.7, 0.7], ![1.3, 0.7], ![1.3, 1.3], ![0.7, 1.3]] k i := by
  rw [rot2DCorners]

/-- Each advected corner stays at exact squared distance `0.18 = 0.3² + 0.3²` from `(1, 1)`. -/
theorem rot2DCorners_sqDist_center (k : Fin 4) (t : ℝ) :
    (rot2DFlow t (rot2DCorners k) 0 - 1) ^ 2 + (rot2DFlow t (rot2DCorners k) 1 - 1) ^ 2 =
      0.18 := by rw [rot2DFlow_sqDist_center]; fin_cases k <;> simp <;> norm_num

theorem rot2DExactSol_rot2DCorners (k : Fin 4) (t : ℝ) :
    rot2DExactSol (rot2DFlow t (rot2DCorners k), t) = 1 := by
  rw [rot2DExactSol_along_char, rot2DSquareIC_apply]
  refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
  fin_cases k <;> constructor <;> simp <;> norm_num

/-- Every advected corner remains strictly inside `(0, 2)² ⊂ [0, 2]²` for all `t : ℝ`. -/
theorem rot2DFlow_rot2DCorners_mem_domain (k : Fin 4) (t : ℝ) :
    rot2DFlow t (rot2DCorners k) 0 ∈ Icc (0 : ℝ) 2 ∧
      rot2DFlow t (rot2DCorners k) 1 ∈ Icc (0 : ℝ) 2 := by
  have hsq := rot2DCorners_sqDist_center k t
  have h0 : (rot2DFlow t (rot2DCorners k) 0 - 1) ^ 2 < 1 := by
    nlinarith [sq_nonneg (rot2DFlow t (rot2DCorners k) 1 - 1)]
  have h1 : (rot2DFlow t (rot2DCorners k) 1 - 1) ^ 2 < 1 := by
    nlinarith [sq_nonneg (rot2DFlow t (rot2DCorners k) 0 - 1)]
  constructor <;> constructor <;> nlinarith

end RigidRotation2D

/-! ### 2. Section 4.3: Three-Dimensional Smooth Rotation of a Gaussian Hill (lines 404--441) -/

section GaussianRotation3D

/-- Oblique 3D rigid-rotation velocity `(z - y, x - z, y - x) = (1, 1, 1) × x` (line 408). -/
def rot3DVel (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 2 - x 1, x 0 - x 2, x 1 - x 0]
lemma rot3DVel_def : rot3DVel = fun x : Fin 3 → ℝ ↦ ![x 2 - x 1, x 0 - x 2, x 1 - x 0] := by
  funext x; rw [rot3DVel]
@[simp, grind =] lemma rot3DVel_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    rot3DVel x i = ![x 2 - x 1, x 0 - x 2, x 1 - x 0] i := by rw [rot3DVel]
private lemma rot3DVel_0 (x : Fin 3 → ℝ) : rot3DVel x 0 = x 2 - x 1 := by rw [rot3DVel]; rfl
private lemma rot3DVel_1 (x : Fin 3 → ℝ) : rot3DVel x 1 = x 0 - x 2 := by rw [rot3DVel]; rfl
private lemma rot3DVel_2 (x : Fin 3 → ℝ) : rot3DVel x 2 = x 1 - x 0 := by rw [rot3DVel]; rfl
theorem isLinearAdvectionVelocity_rot3DVel :
    IsLinearAdvectionVelocity (fun (x : Fin 3 → ℝ) _ _ ↦ rot3DVel x) := by
  rw [isLinearAdvectionVelocity_iff]; exact fun _ _ _ _ ↦ rfl

/-- Rodrigues rotation flow around the oblique axis `(1, 1, 1)` with angular speed `√3`. -/
def rot3DFlow (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i ↦
  let s := (x 0 + x 1 + x 2) / 3
  s + Real.cos (Real.sqrt 3 * t) * (x i - s) +
    (Real.sin (Real.sqrt 3 * t) / Real.sqrt 3) * rot3DVel x i
lemma rot3DFlow_def : rot3DFlow = fun (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) ↦
    let s := (x 0 + x 1 + x 2) / 3
    s + Real.cos (Real.sqrt 3 * t) * (x i - s) +
      (Real.sin (Real.sqrt 3 * t) / Real.sqrt 3) * rot3DVel x i := by funext t x i; rw [rot3DFlow]
@[simp, grind =] lemma rot3DFlow_apply (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    rot3DFlow t x i = (x 0 + x 1 + x 2) / 3 +
      Real.cos (Real.sqrt 3 * t) * (x i - (x 0 + x 1 + x 2) / 3) +
      (Real.sin (Real.sqrt 3 * t) / Real.sqrt 3) * rot3DVel x i := by rw [rot3DFlow]

theorem rot3DFlow_zero (x : Fin 3 → ℝ) : rot3DFlow 0 x = x := by
  funext i; simp only [rot3DFlow_apply, mul_zero, Real.cos_zero, Real.sin_zero, zero_div, one_mul,
    zero_mul, add_zero]; ring
theorem rot3DFlow_sum_eq (t : ℝ) (x : Fin 3 → ℝ) :
    ∑ i : Fin 3, rot3DFlow t x i = ∑ i : Fin 3, x i := by
  simp only [Fin.sum_univ_three, rot3DFlow_apply, rot3DVel_0, rot3DVel_1, rot3DVel_2]; ring

private lemma rot3DVel_rot3DFlow (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    rot3DVel (rot3DFlow t x) i = Real.cos (Real.sqrt 3 * t) * rot3DVel x i -
      Real.sqrt 3 * Real.sin (Real.sqrt 3 * t) * (x i - (x 0 + x 1 + x 2) / 3) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rcases fin3_cases i with rfl | rfl | rfl <;>
    · simp only [rot3DVel_0, rot3DVel_1, rot3DVel_2, rot3DFlow_apply]
      field_simp [hne]; ring_nf; simp only [hsq]; ring

theorem rot3DFlow_add (t r : ℝ) (x : Fin 3 → ℝ) :
    rot3DFlow (t + r) x = rot3DFlow t (rot3DFlow r x) := by
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hsum : (rot3DFlow r x 0 + rot3DFlow r x 1 + rot3DFlow r x 2) / 3 =
      (x 0 + x 1 + x 2) / 3 := by
    simpa only [Fin.sum_univ_three] using congrArg (· / 3) (rot3DFlow_sum_eq r x)
  funext i
  rw [rot3DFlow_apply t (rot3DFlow r x) i, hsum, rot3DVel_rot3DFlow r x i, rot3DFlow_apply r x i,
    rot3DFlow_apply (t + r) x i,
    show Real.sqrt 3 * (t + r) = Real.sqrt 3 * t + Real.sqrt 3 * r by ring,
    Real.cos_add, Real.sin_add]
  field_simp [hne]; ring
theorem rot3DFlow_neg_left (t : ℝ) (x : Fin 3 → ℝ) : rot3DFlow (-t) (rot3DFlow t x) = x := by
  rw [← rot3DFlow_add, neg_add_cancel, rot3DFlow_zero]
theorem rot3DFlow_neg_right (t : ℝ) (x : Fin 3 → ℝ) : rot3DFlow t (rot3DFlow (-t) x) = x := by
  rw [← rot3DFlow_add, add_neg_cancel, rot3DFlow_zero]
theorem rot3DFlow_sub (t : ℝ) (x y : Fin 3 → ℝ) :
    rot3DFlow t (x - y) = rot3DFlow t x - rot3DFlow t y := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;>
    · simp only [Pi.sub_apply, rot3DFlow_apply, rot3DVel_0, rot3DVel_1, rot3DVel_2]; ring

/-- `rot3DFlow` solves the characteristic ODE `d/dt x(t) = rot3DVel (x(t))`. -/
theorem hasDerivAt_rot3DFlow (t : ℝ) (x₀ : Fin 3 → ℝ) :
    HasDerivAt (fun s ↦ rot3DFlow s x₀) (rot3DVel (rot3DFlow t x₀)) t := by
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  let s := (x₀ 0 + x₀ 1 + x₀ 2) / 3
  have hc : HasDerivAt (fun τ ↦ Real.cos (Real.sqrt 3 * τ))
      (-Real.sin (Real.sqrt 3 * t) * Real.sqrt 3) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_cos (Real.sqrt 3 * t)).comp t ((hasDerivAt_id' t).const_mul (Real.sqrt 3))
  have hs : HasDerivAt (fun τ ↦ Real.sin (Real.sqrt 3 * τ))
      (Real.cos (Real.sqrt 3 * t) * Real.sqrt 3) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_sin (Real.sqrt 3 * t)).comp t ((hasDerivAt_id' t).const_mul (Real.sqrt 3))
  have hi : HasDerivAt (fun τ ↦ s + Real.cos (Real.sqrt 3 * τ) * (x₀ i - s) +
        (Real.sin (Real.sqrt 3 * τ) / Real.sqrt 3) * rot3DVel x₀ i)
      (0 + (-Real.sin (Real.sqrt 3 * t) * Real.sqrt 3) * (x₀ i - s) +
        (Real.cos (Real.sqrt 3 * t) * Real.sqrt 3 / Real.sqrt 3) * rot3DVel x₀ i) t :=
    ((hasDerivAt_const t s).add (hc.mul_const (x₀ i - s))).add
      ((hs.div_const (Real.sqrt 3)).mul_const (rot3DVel x₀ i))
  have hi' : HasDerivAt (fun τ ↦ rot3DFlow τ x₀ i)
      (0 + (-Real.sin (Real.sqrt 3 * t) * Real.sqrt 3) * (x₀ i - s) +
        (Real.cos (Real.sqrt 3 * t) * Real.sqrt 3 / Real.sqrt 3) * rot3DVel x₀ i) t := by
    simpa only [rot3DFlow_apply] using hi
  refine hi'.congr_deriv ?_; rw [rot3DVel_rot3DFlow]; field_simp [hne]; ring

/-- `rot3DFlow` preserves the squared Euclidean norm. -/
theorem rot3DFlow_sqNorm_eq (t : ℝ) (x : Fin 3 → ℝ) :
    ∑ i : Fin 3, (rot3DFlow t x i) ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := by
  let s := (x 0 + x 1 + x 2) / 3
  let c := Real.cos (Real.sqrt 3 * t); let sn := Real.sin (Real.sqrt 3 * t) / Real.sqrt 3
  have hpoly : ∑ i : Fin 3, (rot3DFlow t x i) ^ 2 =
      3 * s ^ 2 + (c ^ 2 + 3 * sn ^ 2) * ((x 0 - s) ^ 2 + (x 1 - s) ^ 2 + (x 2 - s) ^ 2) := by
    simp only [Fin.sum_univ_three, rot3DFlow_apply, rot3DVel_0, rot3DVel_1, rot3DVel_2]; ring
  have hnorm : c ^ 2 + 3 * sn ^ 2 = 1 := by
    dsimp [c, sn]
    rw [div_pow, Real.sq_sqrt (by norm_num), mul_div_cancel₀ _ (by norm_num),
      Real.cos_sq_add_sin_sq]
  rw [hpoly, hnorm, one_mul, Fin.sum_univ_three]; dsimp [s]; ring

/-- Gaussian initial condition centered at `(1, 0, 0)` (line 413). -/
def gauss3DIC (x : Fin 3 → ℝ) : ℝ :=
  Real.exp (-20 * ((x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2))
lemma gauss3DIC_def : gauss3DIC = fun x : Fin 3 → ℝ ↦
    Real.exp (-20 * ((x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by funext x; rw [gauss3DIC]
@[simp, grind =] lemma gauss3DIC_apply (x : Fin 3 → ℝ) :
    gauss3DIC x = Real.exp (-20 * ((x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by rw [gauss3DIC]
theorem gauss3DIC_mem_Ioc (x : Fin 3 → ℝ) : gauss3DIC x ∈ Ioc (0 : ℝ) 1 := by
  rw [gauss3DIC_apply]; refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- Exact solution of the 3D Gaussian rotation benchmark (`u(x, t) = u₀(Φ_{-t}(x))`). -/
def gauss3DExactSol (p : (Fin 3 → ℝ) × ℝ) : ℝ := gauss3DIC (rot3DFlow (-p.2) p.1)
lemma gauss3DExactSol_def :
    gauss3DExactSol = fun p : (Fin 3 → ℝ) × ℝ ↦ gauss3DIC (rot3DFlow (-p.2) p.1) := by
  funext p; rw [gauss3DExactSol]
@[simp, grind =] lemma gauss3DExactSol_apply (x : Fin 3 → ℝ) (t : ℝ) :
    gauss3DExactSol (x, t) = gauss3DIC (rot3DFlow (-t) x) := by rw [gauss3DExactSol]
theorem gauss3DExactSol_ic (x : Fin 3 → ℝ) : gauss3DExactSol (x, 0) = gauss3DIC x := by
  rw [gauss3DExactSol_apply, neg_zero, rot3DFlow_zero]
theorem gauss3DExactSol_mem_Ioc (p : (Fin 3 → ℝ) × ℝ) : gauss3DExactSol p ∈ Ioc (0 : ℝ) 1 := by
  rcases p with ⟨x, t⟩; rw [gauss3DExactSol_apply]; exact gauss3DIC_mem_Ioc _
theorem gauss3DExactSol_along_char (t : ℝ) (x₀ : Fin 3 → ℝ) :
    gauss3DExactSol (rot3DFlow t x₀, t) = gauss3DIC x₀ := by
  rw [gauss3DExactSol_apply, rot3DFlow_neg_left]

/-- Smoothness (`ContDiff ℝ ⊤`) of `gauss3DExactSol` on `ℝ³ × ℝ`. -/
theorem gauss3DExactSol_contDiff : ContDiff ℝ ⊤ gauss3DExactSol := by
  rw [gauss3DExactSol_def]
  have hsnd : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.2) :=
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).contDiff
  have hproj : ∀ j : Fin 3, ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 j) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)).contDiff
  have hs : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ (p.1 0 + p.1 1 + p.1 2) / 3) :=
    (((hproj 0).add (hproj 1)).add (hproj 2)).div_const 3
  have hcos : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ Real.cos (Real.sqrt 3 * (-p.2))) :=
    Real.contDiff_cos.comp (contDiff_const.mul hsnd.neg)
  have hsin :
      ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ Real.sin (Real.sqrt 3 * (-p.2)) / Real.sqrt 3) :=
    (Real.contDiff_sin.comp (contDiff_const.mul hsnd.neg)).div_const _
  have hvel : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ rot3DVel p.1 i) := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · simpa only [rot3DVel_0] using (hproj 2).sub (hproj 1)
    · simpa only [rot3DVel_1] using (hproj 0).sub (hproj 2)
    · simpa only [rot3DVel_2] using (hproj 1).sub (hproj 0)
  have hflow : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ rot3DFlow (-p.2) p.1 i) :=
    fun i ↦ by
      have hi : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ (p.1 0 + p.1 1 + p.1 2) / 3 +
          Real.cos (Real.sqrt 3 * (-p.2)) * (p.1 i - (p.1 0 + p.1 1 + p.1 2) / 3) +
          (Real.sin (Real.sqrt 3 * (-p.2)) / Real.sqrt 3) * rot3DVel p.1 i) :=
        (hs.add (hcos.mul ((hproj i).sub hs))).add (hsin.mul (hvel i))
      simpa only [rot3DFlow_apply] using hi
  refine Real.contDiff_exp.comp ?_
  have hq : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ -20 * (((rot3DFlow (-p.2) p.1 0 - 1) ^ 2 +
      (rot3DFlow (-p.2) p.1 1) ^ 2) + (rot3DFlow (-p.2) p.1 2) ^ 2)) :=
    contDiff_const.mul
      (((((hflow 0).sub contDiff_const).pow 2).add ((hflow 1).pow 2)).add ((hflow 2).pow 2))
  simpa only [gauss3DIC_apply, add_assoc] using hq

/-- Global classical PDE satisfaction for the 3D Gaussian rotation benchmark (line 408). -/
theorem gauss3DExactSol_isClassicalAdvectionSolution :
    IsClassicalAdvectionSolutionDim (fun (x : Fin 3 → ℝ) _ _ ↦ rot3DVel x) (fun _ _ ↦ 0)
      Set.univ gauss3DExactSol := by
  rw [isClassicalAdvectionSolutionDim_iff]; intro x t _
  have hdiff : DifferentiableAt ℝ gauss3DExactSol (x, t) :=
    (gauss3DExactSol_contDiff.differentiable (by simp)) (x, t)
  refine ⟨hdiff, ?_⟩
  let x₀ := rot3DFlow (-t) x; let γ : ℝ → Fin 3 → ℝ := fun s ↦ rot3DFlow s x₀
  have hγt : γ t = x := rot3DFlow_neg_right t x
  have hγ_deriv : HasDerivAt γ (rot3DVel x) t := by
    simpa only [γ, hγt] using hasDerivAt_rot3DFlow t x₀
  have hu_char : HasDerivAt (fun s ↦ gauss3DExactSol (γ s, s)) 0 t :=
    (hasDerivAt_const t (gauss3DIC x₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ gauss3DExactSol_along_char s x₀)
  exact advectionOpDim_eq_zero_of_characteristic_deriv hdiff hγt hγ_deriv hu_char

/-- On every face of `[-2, 2]³` (`|x 0| = 2 ∨ |x 1| = 2 ∨ |x 2| = 2`), `gauss3DExactSol (x, t) ≤
exp (-20)` for all `t : ℝ`, confirming consistency of the homogeneous Dirichlet condition (line
415). -/
theorem gauss3DExactSol_le_exp_neg_20_on_boundary {x : Fin 3 → ℝ}
    (hb : |x 0| = 2 ∨ |x 1| = 2 ∨ |x 2| = 2) (t : ℝ) :
    gauss3DExactSol (x, t) ≤ Real.exp (-20) := by
  let e₁ : Fin 3 → ℝ := ![1, 0, 0]; let c : Fin 3 → ℝ := rot3DFlow t e₁
  have hnorm_x : (4 : ℝ) ≤ ∑ i : Fin 3, (x i) ^ 2 := by
    rw [Fin.sum_univ_three]
    have h4 (j : Fin 3) (hj : |x j| = 2) : x j ^ 2 = 4 := by rw [← sq_abs, hj]; norm_num
    rcases hb with h | h | h <;> have := h4 _ h <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hnorm_c : ∑ i : Fin 3, (c i) ^ 2 = 1 := by
    dsimp [c]; rw [rot3DFlow_sqNorm_eq, Fin.sum_univ_three]; dsimp [e₁]; norm_num
  have hcs : (∑ i : Fin 3, x i * c i) ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 := by
    simpa only [hnorm_c, mul_one] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x c
  have hdist_xc : (1 : ℝ) ≤ ∑ i : Fin 3, (x i - c i) ^ 2 := by
    have hexp : ∑ i : Fin 3, (x i - c i) ^ 2 =
        ∑ i : Fin 3, (x i) ^ 2 + ∑ i : Fin 3, (c i) ^ 2 - 2 * ∑ i : Fin 3, x i * c i := by
      simp only [Fin.sum_univ_three]; ring
    rw [hexp, hnorm_c]; nlinarith
  have hshift : rot3DFlow (-t) x - e₁ = rot3DFlow (-t) (x - c) := by
    rw [rot3DFlow_sub]; dsimp [c]; rw [rot3DFlow_neg_left]
  have hrot : ∑ i : Fin 3, (rot3DFlow (-t) x i - e₁ i) ^ 2 = ∑ i : Fin 3, (x i - c i) ^ 2 := by
    have heq (i) : rot3DFlow (-t) x i - e₁ i = rot3DFlow (-t) (x - c) i := congrFun hshift i
    simp_rw [heq]; exact rot3DFlow_sqNorm_eq (-t) (x - c)
  have hlin : (rot3DFlow (-t) x 0 - 1) ^ 2 + rot3DFlow (-t) x 1 ^ 2 + rot3DFlow (-t) x 2 ^ 2 =
      ∑ i : Fin 3, (rot3DFlow (-t) x i - e₁ i) ^ 2 := by simp [Fin.sum_univ_three, e₁]
  rw [gauss3DExactSol_apply, gauss3DIC_apply]; exact Real.exp_le_exp.mpr (by linarith)

theorem gauss3DExactSol_boundary_sharp : gauss3DExactSol (![2, 0, 0], 0) = Real.exp (-20) := by
  rw [gauss3DExactSol_ic, gauss3DIC_apply]; norm_num
end GaussianRotation3D

/-! ### 3. Section 4.4: Three-Dimensional Nonlinear Manufactured Solution (lines 442--485) -/

section NonlinearManufactured3D

/-- Nonlinear advection velocity `(u, u, u)` for `u_t + u u_x + u u_y + u u_z = f` (line 446). -/
def nonlin3DVel (_ : Fin 3 → ℝ) (_ : ℝ) (u : ℝ) : Fin 3 → ℝ := fun _ ↦ u
lemma nonlin3DVel_def : nonlin3DVel = fun (_ : Fin 3 → ℝ) (_ : ℝ) (u : ℝ) (_ : Fin 3) ↦ u := by
  funext x t u i; rw [nonlin3DVel]
@[simp, grind =] lemma nonlin3DVel_apply (x : Fin 3 → ℝ) (t u : ℝ) (i : Fin 3) :
    nonlin3DVel x t u i = u := by rw [nonlin3DVel]
theorem not_isLinearAdvectionVelocity_nonlin3DVel : ¬ IsLinearAdvectionVelocity nonlin3DVel := by
  rw [isLinearAdvectionVelocity_iff]; intro h; have heq := congr_fun (h 0 0 0 1) 0; simp at heq

/-- Smooth manufactured exact solution `exp(-20(x - 0.3t)^2 - 15(y - 0.2t)^2 - 10(z - 0.1t)^2)`
(line 455). -/
def nonlin3DExactSol (p : (Fin 3 → ℝ) × ℝ) : ℝ :=
  Real.exp (-20 * (p.1 0 - 0.3 * p.2) ^ 2 - 15 * (p.1 1 - 0.2 * p.2) ^ 2 -
    10 * (p.1 2 - 0.1 * p.2) ^ 2)
lemma nonlin3DExactSol_def : nonlin3DExactSol = fun p : (Fin 3 → ℝ) × ℝ ↦
    Real.exp (-20 * (p.1 0 - 0.3 * p.2) ^ 2 - 15 * (p.1 1 - 0.2 * p.2) ^ 2 -
      10 * (p.1 2 - 0.1 * p.2) ^ 2) := by funext p; rw [nonlin3DExactSol]
@[simp, grind =] lemma nonlin3DExactSol_apply (x : Fin 3 → ℝ) (t : ℝ) :
    nonlin3DExactSol (x, t) = Real.exp (-20 * (x 0 - 0.3 * t) ^ 2 -
      15 * (x 1 - 0.2 * t) ^ 2 - 10 * (x 2 - 0.1 * t) ^ 2) := by rw [nonlin3DExactSol]

/-- Manufactured source term `f(x, y, z, t)` matching `PINNs_en.tex:459` verbatim. -/
def nonlin3DSource (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let u := nonlin3DExactSol (x, t)
  u * (12 * (x 0 - 0.3 * t) + 6 * (x 1 - 0.2 * t) + 2 * (x 2 - 0.1 * t)) -
    u ^ 2 * (40 * (x 0 - 0.3 * t) + 30 * (x 1 - 0.2 * t) + 20 * (x 2 - 0.1 * t))
lemma nonlin3DSource_def : nonlin3DSource = fun (x : Fin 3 → ℝ) (t : ℝ) ↦
    let u := nonlin3DExactSol (x, t)
    u * (12 * (x 0 - 0.3 * t) + 6 * (x 1 - 0.2 * t) + 2 * (x 2 - 0.1 * t)) -
      u ^ 2 * (40 * (x 0 - 0.3 * t) + 30 * (x 1 - 0.2 * t) + 20 * (x 2 - 0.1 * t)) := by
  funext x t; rw [nonlin3DSource]
@[simp, grind =] lemma nonlin3DSource_apply (x : Fin 3 → ℝ) (t : ℝ) :
    nonlin3DSource x t = let u := nonlin3DExactSol (x, t)
      u * (12 * (x 0 - 0.3 * t) + 6 * (x 1 - 0.2 * t) + 2 * (x 2 - 0.1 * t)) -
        u ^ 2 * (40 * (x 0 - 0.3 * t) + 30 * (x 1 - 0.2 * t) + 20 * (x 2 - 0.1 * t)) := by
  rw [nonlin3DSource]

theorem nonlin3DExactSol_ic (x : Fin 3 → ℝ) : nonlin3DExactSol (x, 0) =
    Real.exp (-20 * x 0 ^ 2 - 15 * x 1 ^ 2 - 10 * x 2 ^ 2) := by rw [nonlin3DExactSol_apply]; simp
theorem nonlin3DExactSol_mem_Ioc (p : (Fin 3 → ℝ) × ℝ) : nonlin3DExactSol p ∈ Ioc (0 : ℝ) 1 := by
  rw [nonlin3DExactSol_def]; refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  nlinarith [sq_nonneg (p.1 0 - 0.3 * p.2), sq_nonneg (p.1 1 - 0.2 * p.2),
    sq_nonneg (p.1 2 - 0.1 * p.2)]

/-- Smoothness (`ContDiff ℝ ⊤`) of `nonlin3DExactSol` on `ℝ³ × ℝ`. -/
theorem nonlin3DExactSol_contDiff : ContDiff ℝ ⊤ nonlin3DExactSol := by
  rw [nonlin3DExactSol_def]
  have hsnd : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.2) :=
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).contDiff
  have hproj : ∀ j : Fin 3, ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 j) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)).contDiff
  have h0 : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ -20 * (p.1 0 - 0.3 * p.2) ^ 2) :=
    contDiff_const.mul (((hproj 0).sub (contDiff_const.mul hsnd)).pow 2)
  have h1 : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ 15 * (p.1 1 - 0.2 * p.2) ^ 2) :=
    contDiff_const.mul (((hproj 1).sub (contDiff_const.mul hsnd)).pow 2)
  have h2 : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ 10 * (p.1 2 - 0.1 * p.2) ^ 2) :=
    contDiff_const.mul (((hproj 2).sub (contDiff_const.mul hsnd)).pow 2)
  exact Real.contDiff_exp.comp ((h0.sub h1).sub h2)

private lemma hasDerivAt_quad_sub (a b y : ℝ) :
    HasDerivAt (fun z ↦ a * (z - b) ^ 2) (2 * a * (y - b)) y :=
  ((((hasDerivAt_id' y).sub_const b).pow 2).const_mul a).congr_deriv (by ring)

/-- `nonlin3DExactSol` satisfies `u_t + u u_x + u u_y + u u_z = nonlin3DSource` everywhere on
`ℝ³ × ℝ`, confirming `PINNs_en.tex:459` verbatim. -/
theorem nonlin3DExactSol_isClassicalAdvectionSolution :
    IsClassicalAdvectionSolutionDim nonlin3DVel nonlin3DSource Set.univ nonlin3DExactSol := by
  rw [isClassicalAdvectionSolutionDim_iff]; intro x t _
  have hdiff : DifferentiableAt ℝ nonlin3DExactSol (x, t) :=
    (nonlin3DExactSol_contDiff.differentiable (by simp)) (x, t)
  refine ⟨hdiff, ?_⟩
  have ht_exp : HasDerivAt (fun s ↦ -20 * (x 0 - 0.3 * s) ^ 2 - 15 * (x 1 - 0.2 * s) ^ 2 -
      10 * (x 2 - 0.1 * s) ^ 2)
      (12 * (x 0 - 0.3 * t) + 6 * (x 1 - 0.2 * t) + 2 * (x 2 - 0.1 * t)) t := by
    have h0 := (((hasDerivAt_const t (x 0)).sub ((hasDerivAt_id' t).const_mul 0.3)).pow 2).const_mul
      (-20)
    have h1 := (((hasDerivAt_const t (x 1)).sub ((hasDerivAt_id' t).const_mul 0.2)).pow 2).const_mul
      15
    have h2 := (((hasDerivAt_const t (x 2)).sub ((hasDerivAt_id' t).const_mul 0.1)).pow 2).const_mul
      10
    exact ((h0.sub h1).sub h2).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have ht_sol : HasDerivAt (fun s ↦ nonlin3DExactSol (x, s)) (nonlin3DExactSol (x, t) *
      (12 * (x 0 - 0.3 * t) + 6 * (x 1 - 0.2 * t) + 2 * (x 2 - 0.1 * t))) t := by
    simpa only [nonlin3DExactSol_apply] using ht_exp.exp
  have hx0_exp : HasDerivAt (fun y ↦ -20 * (y - 0.3 * t) ^ 2 -
      15 * (x 1 - 0.2 * t) ^ 2 - 10 * (x 2 - 0.1 * t) ^ 2) (-40 * (x 0 - 0.3 * t)) (x 0) :=
    (((hasDerivAt_quad_sub (-20) (0.3 * t) (x 0)).sub (hasDerivAt_const _ _)).sub
      (hasDerivAt_const _ _)).congr_deriv (by ring)
  have hx0_sol : HasDerivAt (fun y ↦ nonlin3DExactSol (Function.update x 0 y, t))
      (nonlin3DExactSol (x, t) * (-40 * (x 0 - 0.3 * t))) (x 0) := by
    simpa [nonlin3DExactSol_apply] using hx0_exp.exp
  have hx1_exp : HasDerivAt (fun y ↦ -20 * (x 0 - 0.3 * t) ^ 2 -
      15 * (y - 0.2 * t) ^ 2 - 10 * (x 2 - 0.1 * t) ^ 2) (-30 * (x 1 - 0.2 * t)) (x 1) :=
    (((hasDerivAt_const _ _).sub (hasDerivAt_quad_sub 15 (0.2 * t) (x 1))).sub
      (hasDerivAt_const _ _)).congr_deriv (by ring)
  have hx1_sol : HasDerivAt (fun y ↦ nonlin3DExactSol (Function.update x 1 y, t))
      (nonlin3DExactSol (x, t) * (-30 * (x 1 - 0.2 * t))) (x 1) := by
    simpa [nonlin3DExactSol_apply] using hx1_exp.exp
  have hx2_exp : HasDerivAt (fun y ↦ -20 * (x 0 - 0.3 * t) ^ 2 -
      15 * (x 1 - 0.2 * t) ^ 2 - 10 * (y - 0.1 * t) ^ 2) (-20 * (x 2 - 0.1 * t)) (x 2) :=
    ((hasDerivAt_const _ _).sub (hasDerivAt_quad_sub 10 (0.1 * t) (x 2))).congr_deriv (by ring)
  have hx2_sol : HasDerivAt (fun y ↦ nonlin3DExactSol (Function.update x 2 y, t))
      (nonlin3DExactSol (x, t) * (-20 * (x 2 - 0.1 * t))) (x 2) := by
    simpa [nonlin3DExactSol_apply] using hx2_exp.exp
  rw [advectionOpDim_apply, timePartialDim_apply, Fin.sum_univ_three]
  simp only [spaceGradDim_apply, nonlin3DVel_apply, nonlin3DSource_apply, ht_sol.deriv,
    hx0_sol.deriv, hx1_sol.deriv, hx2_sol.deriv]; ring

/-- On every face of `[-2, 2]³` (`|x 0| = 2 ∨ |x 1| = 2 ∨ |x 2| = 2`) and for all `t ∈ [0, 1]`,
`nonlin3DExactSol (x, t) ≤ exp (-36.1)` (achieved at `(0.3, 0.2, 2, 1)`), confirming consistency
of the homogeneous Dirichlet condition (line 461). -/
theorem nonlin3DExactSol_le_exp_neg_36_on_boundary {x : Fin 3 → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hb : |x 0| = 2 ∨ |x 1| = 2 ∨ |x 2| = 2) :
    nonlin3DExactSol (x, t) ≤ Real.exp (-36.1) := by
  rw [nonlin3DExactSol_apply]; refine Real.exp_le_exp.mpr ?_
  have h0 : 0 ≤ 20 * (x 0 - 0.3 * t) ^ 2 := by positivity
  have h1 : 0 ≤ 15 * (x 1 - 0.2 * t) ^ 2 := by positivity
  have h2 : 0 ≤ 10 * (x 2 - 0.1 * t) ^ 2 := by positivity
  rcases hb with h | h | h <;> rcases eq_or_eq_neg_of_abs_eq h with hx | hx
  · have : 1.7 ≤ x 0 - 0.3 * t := by { linarith [ht.1, ht.2] }; nlinarith
  · have : x 0 - 0.3 * t ≤ -2 := by { linarith [ht.1, ht.2] }; nlinarith
  · have : 1.8 ≤ x 1 - 0.2 * t := by { linarith [ht.1, ht.2] }; nlinarith
  · have : x 1 - 0.2 * t ≤ -2 := by { linarith [ht.1, ht.2] }; nlinarith
  · have : 1.9 ≤ x 2 - 0.1 * t := by { linarith [ht.1, ht.2] }; nlinarith
  · have : x 2 - 0.1 * t ≤ -2 := by { linarith [ht.1, ht.2] }; nlinarith

theorem nonlin3DExactSol_peak (t : ℝ) : nonlin3DExactSol (![0.3 * t, 0.2 * t, 0.1 * t], t) = 1 := by
  rw [nonlin3DExactSol_apply]; simp
theorem nonlin3DExactSol_boundary_sharp :
    nonlin3DExactSol (![0.3, 0.2, 2], 1) = Real.exp (-36.1) := by
  rw [nonlin3DExactSol_apply]; norm_num

end NonlinearManufactured3D
end Papers.arxiv_2601_20978
