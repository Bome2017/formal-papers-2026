module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Sun, "Numerical Smoothness and Error
   Analysis for Evolution Equations", arXiv:2610.12888v1, https://arxiv.org/abs/2610.12888v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_12888.VariationalPropagation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Van der Pol System, Non-Commuting Propagator Counterexample, and Floquet Analysis

Formalization of the Van der Pol system setup, the Van der Pol non-commuting propagator
counterexample for Section 3.3, and the Floquet/Liouville limit-cycle stability analysis of
Section 3.5 in Tong Sun, *Numerical Smoothness and Error Analysis for Evolution Equations*
(`arXiv:2610.12888`).

## Main declarations

- `vdpSecondOrderSol`, `vdpField`, `vdpSecondOrder_iff_vdpSystem`, `vdpSystem_iff_vdpSecondOrder`:
  second-order Van der Pol ODE `x'' - μ(1 - x^2) x' + x = 0`, 2D autonomous system, and symmetry.
- `vdpDampingCoeff`, `vdpUpperLeftRegion`, `vdpUpperMiddleRegion`, `vdpUpperRightRegion`,
  `vdpDamping_neg_of_upperLeft`, `vdpDamping_pos_of_upperMiddle`, `vdpDamping_neg_of_upperRight`,
  `vdpUpperHalf_region_trichotomy`: upper-half phase-plane (`y > 0`) three-region classification.
- `vdpJacobian`, `fderiv_vdpField_mulVec`, `vdp_jacobian_noncommuting`,
  `vdp_propag_matrix_exp_ne_linearPropagator`: Van der Pol Jacobian non-commutativity and explicit
  counterexample showing `exp(∫_0^t avgJacobian)` diverges from `TauCeti.linearPropagator`
  (`chapter03.tex:261-263`, `(\ref{Propag})`).
- `vdpJacobian_trace`, `vdp_monodromyOp_tangential_eigenvector`,
  `vdp_monodromyOp_det_eq_exp_integral`, `vdp_monodromyOp_det_eq_orbitalContractionFactor`,
  `vdp_weakNonlinearity_avgExponent`, `vdp_weakNonlinearity_contractionFactor`: Van der Pol
  Jacobian divergence, unit Floquet multiplier, Liouville contraction factor `Θ = exp(λ₁ T)`, and
  weak-nonlinearity `-μ` integral.

## Source correspondence

- `chapter03.tex` (lines 5–28, 46–56): Van der Pol system and
  upper-half-plane region analysis.
- `chapter03.tex` (lines 256–263, 381–457): non-commuting
  averaged-Jacobian counterexample and Section 3.5 Floquet / Liouville limit-cycle analysis.

-/

namespace Papers.arxiv_2610_12888

open Set intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

public section
noncomputable section

section VanDerPolSystem

/-- Predicate expressing that `x : ℝ → ℝ` is a global classical solution of the second-order
Van der Pol equation `x'' - μ (1 - x^2) x' + x = 0` (`\ref{VDP}`). -/
@[expose] def vdpSecondOrderSol (μ : ℝ) (x : ℝ → ℝ) : Prop :=
  Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
    ∀ t : ℝ, deriv (deriv x) t - μ * (1 - (x t) ^ 2) * deriv x t + x t = 0

/-- Unfolded definition of `vdpSecondOrderSol`. -/
theorem vdpSecondOrderSol_def (μ : ℝ) (x : ℝ → ℝ) : vdpSecondOrderSol μ x =
    (Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
      ∀ t : ℝ, deriv (deriv x) t - μ * (1 - (x t) ^ 2) * deriv x t + x t = 0) := rfl

/-- Characterization of `vdpSecondOrderSol`. -/
theorem vdpSecondOrderSol_iff {μ : ℝ} {x : ℝ → ℝ} : vdpSecondOrderSol μ x ↔
    Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
      ∀ t : ℝ, deriv (deriv x) t - μ * (1 - (x t) ^ 2) * deriv x t + x t = 0 := Iff.rfl

/-- Two-dimensional autonomous vector field `f(x, y) = (y, μ (1 - x^2) y - x)` of the first-order
Van der Pol system (`chapter03.tex:14-27`). -/
@[expose] def vdpField (μ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 1, μ * (1 - (u 0) ^ 2) * u 1 - u 0]

/-- Unfolded definition of `vdpField`. -/
theorem vdpField_def (μ : ℝ) (u : Fin 2 → ℝ) :
    vdpField μ u = ![u 1, μ * (1 - (u 0) ^ 2) * u 1 - u 0] := rfl

/-- First coordinate `f_0(x, y) = y` of `vdpField`. -/
@[simp] theorem vdpField_apply_zero (μ : ℝ) (u : Fin 2 → ℝ) : vdpField μ u 0 = u 1 := rfl

/-- Second coordinate `f_1(x, y) = μ (1 - x^2) y - x` of `vdpField`. -/
@[simp] theorem vdpField_apply_one (μ : ℝ) (u : Fin 2 → ℝ) :
    vdpField μ u 1 = μ * (1 - (u 0) ^ 2) * u 1 - u 0 := rfl

/-- Odd point-symmetry `f(-u) = -f(u)` of the Van der Pol vector field (`chapter03.tex:46`). -/
theorem vdpField_neg (μ : ℝ) (u : Fin 2 → ℝ) : vdpField μ (-u) = -vdpField μ u := by
  ext i; fin_cases i
  · simp [vdpField]
  · simp [vdpField]; ring

/-- Smoothness (`C^⊤`) of the polynomial Van der Pol vector field `vdpField μ`. -/
theorem contDiff_vdpField (μ : ℝ) : ContDiff ℝ ⊤ (vdpField μ) := by
  rw [contDiff_pi]; intro i
  have h0 : ContDiff ℝ ⊤ (fun u : Fin 2 → ℝ ↦ u 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have h1 : ContDiff ℝ ⊤ (fun u : Fin 2 → ℝ ↦ u 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  fin_cases i
  · simpa [vdpField] using h1
  · simpa [vdpField] using ((contDiff_const.mul (contDiff_const.sub (h0.pow 2))).mul h1).sub h0

/-- Global Fréchet differentiability of `vdpField μ`. -/
theorem differentiable_vdpField (μ : ℝ) : Differentiable ℝ (vdpField μ) :=
  (contDiff_vdpField μ).differentiable (by simp)

/-- Equivalence between solving the second-order Van der Pol ODE (`\ref{VDP}`) and solving the
first-order autonomous system `u' = vdpField μ u` along `(x(t), x'(t))` (`chapter03.tex:13-27`). -/
theorem vdpSecondOrder_iff_vdpSystem (μ : ℝ) (x : ℝ → ℝ) : vdpSecondOrderSol μ x ↔
    ∀ t : ℝ, HasDerivAt (fun s ↦ ![x s, deriv x s]) (vdpField μ ![x t, deriv x t]) t := by
  constructor
  · rintro ⟨hx, hdx, heq⟩ t
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using (hx t).hasDerivAt
    · have h2 : deriv (deriv x) t = μ * (1 - (x t) ^ 2) * deriv x t - x t := by linarith [heq t]
      simpa [h2] using (hdx t).hasDerivAt
  · intro hu
    have h0 : ∀ t : ℝ, HasDerivAt x (deriv x t) t := fun t ↦ by
      simpa using (hasDerivAt_pi.mp (hu t)) 0
    have h1 : ∀ t : ℝ, HasDerivAt (deriv x) (μ * (1 - (x t) ^ 2) * deriv x t - x t) t :=
      fun t ↦ by simpa using (hasDerivAt_pi.mp (hu t)) 1
    refine ⟨fun t ↦ (h0 t).differentiableAt, fun t ↦ (h1 t).differentiableAt, fun t ↦ ?_⟩
    have hdd : deriv (deriv x) t = μ * (1 - (x t) ^ 2) * deriv x t - x t := (h1 t).deriv
    linarith

/-- Full equivalence for a general state trajectory `u : ℝ → Fin 2 → ℝ` solving `u' = vdpField μ u`
in terms of its first component `x(t) = u_0(t)` solving `vdpSecondOrderSol μ x` with `u_1 = x'`. -/
theorem vdpSystem_iff_vdpSecondOrder (μ : ℝ) (u : ℝ → Fin 2 → ℝ) :
    (∀ t : ℝ, HasDerivAt u (vdpField μ (u t)) t) ↔
      vdpSecondOrderSol μ (fun t ↦ u t 0) ∧ u = fun t ↦ ![u t 0, deriv (fun s ↦ u s 0) t] := by
  constructor
  · intro hu
    have hu0 : ∀ t : ℝ, HasDerivAt (fun s ↦ u s 0) (u t 1) t := fun t ↦ by
      simpa using (hasDerivAt_pi.mp (hu t)) 0
    have hderiv : ∀ t : ℝ, deriv (fun s ↦ u s 0) t = u t 1 := fun t ↦ (hu0 t).deriv
    have hueq : u = fun t ↦ ![u t 0, deriv (fun s ↦ u s 0) t] := by
      ext t i; fin_cases i <;> simp [hderiv t]
    refine ⟨(vdpSecondOrder_iff_vdpSystem μ (fun t ↦ u t 0)).mpr (fun t ↦ ?_), hueq⟩
    have htmp := hu t; rw [hueq] at htmp; exact htmp
  · rintro ⟨hx, hueq⟩
    rw [hueq]; exact (vdpSecondOrder_iff_vdpSystem μ (fun t ↦ u t 0)).mp hx

/-- Damping coefficient `μ (1 - x^2)` in the Van der Pol equation (`chapter03.tex:11, 48-55`). -/
@[expose] def vdpDampingCoeff (μ x : ℝ) : ℝ := μ * (1 - x ^ 2)

/-- Unfolded definition of `vdpDampingCoeff`. -/
theorem vdpDampingCoeff_def (μ x : ℝ) : vdpDampingCoeff μ x = μ * (1 - x ^ 2) := rfl

/-- Evaluation of `vdpDampingCoeff`. -/
@[simp] theorem vdpDampingCoeff_apply (μ x : ℝ) : vdpDampingCoeff μ x = μ * (1 - x ^ 2) := rfl

/-- Left upper-half phase-plane region `{(x, y) | x < -1 ∧ y > 0}` (`chapter03.tex:51`). -/
@[expose] def vdpUpperLeftRegion : Set (Fin 2 → ℝ) := {p | p 0 < -1 ∧ 0 < p 1}

/-- Middle upper-half phase-plane region `{(x, y) | -1 < x < 1 ∧ y > 0}` (`chapter03.tex:52`). -/
@[expose] def vdpUpperMiddleRegion : Set (Fin 2 → ℝ) := {p | -1 < p 0 ∧ p 0 < 1 ∧ 0 < p 1}

/-- Right upper-half phase-plane region `{(x, y) | 1 < x ∧ y > 0}` (`chapter03.tex:53`). -/
@[expose] def vdpUpperRightRegion : Set (Fin 2 → ℝ) := {p | 1 < p 0 ∧ 0 < p 1}

/-- In `vdpUpperLeftRegion` (`x < -1, y > 0`) with `μ > 0`, `x' = y > 0` while the damping term
`μ (1 - x^2) y < 0` (`chapter03.tex:51`). -/
theorem vdpDamping_neg_of_upperLeft {μ : ℝ} (hμ : 0 < μ) {p : Fin 2 → ℝ}
    (hp : p ∈ vdpUpperLeftRegion) :
    0 < vdpField μ p 0 ∧ vdpDampingCoeff μ (p 0) < 0 ∧ vdpDampingCoeff μ (p 0) * p 1 < 0 := by
  rcases hp with ⟨hx, hy⟩
  have hd : vdpDampingCoeff μ (p 0) < 0 := mul_neg_of_pos_of_neg hμ (by nlinarith)
  exact ⟨hy, hd, mul_neg_of_neg_of_pos hd hy⟩

/-- In `vdpUpperMiddleRegion` (`-1 < x < 1, y > 0`) with `μ > 0`, both `x' = y > 0` and the
self-energizing damping term `μ (1 - x^2) y > 0` (`chapter03.tex:52`). -/
theorem vdpDamping_pos_of_upperMiddle {μ : ℝ} (hμ : 0 < μ) {p : Fin 2 → ℝ}
    (hp : p ∈ vdpUpperMiddleRegion) :
    0 < vdpField μ p 0 ∧ 0 < vdpDampingCoeff μ (p 0) ∧ 0 < vdpDampingCoeff μ (p 0) * p 1 := by
  rcases hp with ⟨hx1, hx2, hy⟩
  have hd : 0 < vdpDampingCoeff μ (p 0) := mul_pos hμ (by nlinarith)
  exact ⟨hy, hd, mul_pos hd hy⟩

/-- In `vdpUpperRightRegion` (`1 < x, y > 0`) with `μ > 0`, `x' = y > 0` while the damping term
`μ (1 - x^2) y < 0` (`chapter03.tex:53`). -/
theorem vdpDamping_neg_of_upperRight {μ : ℝ} (hμ : 0 < μ) {p : Fin 2 → ℝ}
    (hp : p ∈ vdpUpperRightRegion) :
    0 < vdpField μ p 0 ∧ vdpDampingCoeff μ (p 0) < 0 ∧ vdpDampingCoeff μ (p 0) * p 1 < 0 := by
  rcases hp with ⟨hx, hy⟩
  have hd : vdpDampingCoeff μ (p 0) < 0 := mul_neg_of_pos_of_neg hμ (by nlinarith)
  exact ⟨hy, hd, mul_neg_of_neg_of_pos hd hy⟩

/-- Trichotomy partitioning the upper half-plane `{p | 0 < p 1 ∧ |p 0| ≠ 1}` into the three
regions `vdpUpperLeftRegion`, `vdpUpperMiddleRegion`, and `vdpUpperRightRegion`
(`chapter03.tex:48-54`). -/
theorem vdpUpperHalf_region_trichotomy {p : Fin 2 → ℝ} (hy : 0 < p 1) (hx : |p 0| ≠ 1) :
    p ∈ vdpUpperLeftRegion ∨ p ∈ vdpUpperMiddleRegion ∨ p ∈ vdpUpperRightRegion := by
  rcases lt_trichotomy (p 0) (-1) with hlt | heq | hgt
  · exact Or.inl ⟨hlt, hy⟩
  · exact absurd (by rw [heq]; norm_num : |p 0| = 1) hx
  · rcases lt_trichotomy (p 0) 1 with hlt1 | heq1 | hgt1
    · exact Or.inr (Or.inl ⟨hgt, hlt1, hy⟩)
    · exact absurd (by rw [heq1]; norm_num : |p 0| = 1) hx
    · exact Or.inr (Or.inr ⟨hgt1, hy⟩)

end VanDerPolSystem

section VanDerPolJacobianAndCounterexample

/-- Jacobian matrix `J(x, y) = [[0, 1], [-2 μ x y - 1, μ (1 - x^2)]]` of the Van der Pol vector
field (`chapter03.tex:409`). -/
@[expose] def vdpJacobian (μ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then -2 * μ * x * y - 1 else μ * (1 - x ^ 2))

/-- Unfolded matrix definition of `vdpJacobian`. -/
theorem vdpJacobian_def (μ x y : ℝ) :
    vdpJacobian μ x y =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else 1)
        else (if j = 0 then -2 * μ * x * y - 1 else μ * (1 - x ^ 2)) := rfl

/-- Entrywise evaluation of `vdpJacobian`. -/
@[simp]
theorem vdpJacobian_apply (μ x y : ℝ) (i j : Fin 2) :
    vdpJacobian μ x y i j =
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -2 * μ * x * y - 1 else μ * (1 - x ^ 2)) := rfl

/-- Fréchet derivative of `vdpField μ` acts by left matrix multiplication by `vdpJacobian μ (u 0)
(u 1)` (`chapter03.tex:408-409`). -/
theorem fderiv_vdpField_mulVec (μ : ℝ) (u w : Fin 2 → ℝ) :
    fderiv ℝ (vdpField μ) u w = vdpJacobian μ (u 0) (u 1) *ᵥ w := by
  have hf0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u :=
    hasFDerivAt_apply 1 u
  have hx0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u :=
    hasFDerivAt_apply 0 u
  let L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (μ * (1 - u 0 ^ 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
      u 1 • μ • -((2 • u 0 ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have hf1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ μ * (1 - (x 0) ^ 2) * x 1 - x 0) L₁ u :=
    (((hx0.pow 2).const_sub 1 |>.const_mul μ).mul hf0).sub hx0
  have hf : HasFDerivAt (vdpField μ)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
        else L₁) u := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simpa [vdpField] using hf0
    · simpa [vdpField] using hf1
  rw [hf.fderiv]; ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vdpJacobian_apply]
  · simp [L₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, vdpJacobian_apply]; ring

/-- **Non-commutativity of Van der Pol Jacobians**: whenever `μ ≠ 0`, `vdpJacobian μ` does not
commute at distinct phase-space points (e.g. `(0, 0)` and `(1, 0)`), so the time-ordered Dyson
propagator is strictly required in (`\ref{Propag}`). -/
theorem vdp_jacobian_noncommuting {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ x₁ y₁ x₂ y₂ : ℝ,
      vdpJacobian μ x₁ y₁ * vdpJacobian μ x₂ y₂ ≠
        vdpJacobian μ x₂ y₂ * vdpJacobian μ x₁ y₁ := by
  refine ⟨0, 0, 1, 0, fun h ↦ hμ ?_⟩
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, vdpJacobian_apply] at h01
  exact h01.symm

private lemma norm_exp_sub_cubic_le {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (X : B) (hX : ‖X‖ ≤ 1) :
    ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2 + (1 / 6 : ℝ) • X ^ 3)‖ ≤
      Real.exp 1 * ‖X‖ ^ 4 := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • X ^ n) (NormedSpace.exp X) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (NormedSpace.expSeries_summable' X).hasSum
  have hpart : (∑ i ∈ Finset.range 4, (i.factorial : ℝ)⁻¹ • X ^ i) =
      1 + X + (1 / 2 : ℝ) • X ^ 2 + (1 / 6 : ℝ) • X ^ 3 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]; dsimp only
  rw [← hsum.summable.sum_add_tsum_nat_add 4, hpart, add_sub_cancel_left]
  have hterm : ∀ k : ℕ, ‖((k + 4).factorial : ℝ)⁻¹ • X ^ (k + 4)‖ ≤
      ((k.factorial : ℝ)⁻¹) * ‖X‖ ^ 4 := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    have hpow : ‖X ^ (k + 4)‖ ≤ ‖X‖ ^ 4 := by
      calc ‖X ^ (k + 4)‖ ≤ ‖X‖ ^ (k + 4) := norm_pow_le' X (Nat.succ_pos (k + 3))
        _ = ‖X‖ ^ k * ‖X‖ ^ 4 := by rw [pow_add]
        _ ≤ 1 * ‖X‖ ^ 4 := by gcongr; exact pow_le_one₀ (norm_nonneg X) hX
        _ = ‖X‖ ^ 4 := one_mul _
    have hfac : (k.factorial : ℝ) ≤ ((k + 4).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    calc (((k + 4).factorial : ℝ))⁻¹ * ‖X ^ (k + 4)‖
        ≤ (((k + 4).factorial : ℝ))⁻¹ * ‖X‖ ^ 4 := by gcongr
      _ ≤ ((k.factorial : ℝ))⁻¹ * ‖X‖ ^ 4 := by gcongr
  have hsumm : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * ‖X‖ ^ 4) :=
    ((Real.summable_pow_div_factorial 1).mul_right (‖X‖ ^ 4)).congr fun k ↦ by
      simp [div_eq_inv_mul]
  calc ‖∑' k : ℕ, ((k + 4).factorial : ℝ)⁻¹ • X ^ (k + 4)‖
      ≤ ∑' k : ℕ, ‖((k + 4).factorial : ℝ)⁻¹ • X ^ (k + 4)‖ :=
        norm_tsum_le_tsum_norm (hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
    _ ≤ ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ‖X‖ ^ 4 :=
        Summable.tsum_le_tsum hterm (hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hsumm
    _ = (∑' k : ℕ, (k.factorial : ℝ)⁻¹) * ‖X‖ ^ 4 := tsum_mul_right
    _ = Real.exp 1 * ‖X‖ ^ 4 := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
        simp [mul_comm]

private lemma cont_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable g MeasureTheory.volume a b :=
  hg.intervalIntegrable a b

private lemma integral_quad_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (X₀ X₁ X₂ : E) (t : ℝ) :
    (∫ χ in (0 : ℝ)..t, (X₀ + χ • X₁ + χ ^ 2 • X₂)) =
      t • X₀ + (t ^ 2 / 2 : ℝ) • X₁ + (t ^ 3 / 3 : ℝ) • X₂ := by
  have hi0 := cont_intervalIntegrable (fun _ : ℝ ↦ X₀) continuous_const 0 t
  have hi1 := cont_intervalIntegrable (fun χ : ℝ ↦ χ • X₁)
    (continuous_id.smul continuous_const) 0 t
  have hi2 := cont_intervalIntegrable (fun χ : ℝ ↦ χ ^ 2 • X₂)
    ((continuous_id.pow 2).smul continuous_const) 0 t
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul_const, integral_id,
    intervalIntegral.integral_smul_const, integral_pow]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), sub_zero,
    Nat.reduceAdd, Nat.cast_ofNat]
  congr 2; ring

private lemma dysonSeriesLeft_poly2_cubic_approx (A₀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖TauCeti.dysonSeriesLeft (fun s ↦ A₀ + s • A₁ + s ^ 2 • A₂) t -
        (1 + (t • A₀ + (t ^ 2 / 2 : ℝ) • A₁ + (t ^ 3 / 3 : ℝ) • A₂) +
          ((t ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t ^ 3 / 3 : ℝ) • (A₁ * A₀) +
            (t ^ 3 / 6 : ℝ) • (A₀ * A₁)) +
          (t ^ 3 / 6 : ℝ) • A₀ ^ 3)‖ ≤ C * t ^ 4 := by
  let MOp := (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ
  let B₀ : MOp := MulOpposite.op A₀
  let B₁ : MOp := MulOpposite.op A₁
  let B₂ : MOp := MulOpposite.op A₂
  let B : ℝ → MOp := fun s ↦ B₀ + s • B₁ + s ^ 2 • B₂
  have hB_cont : Continuous B :=
    (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_id.pow 2).smul continuous_const)
  have hd1 : ∀ t : ℝ, TauCeti.dysonTerm B 1 t =
      t • B₀ + (t ^ 2 / 2 : ℝ) • B₁ + (t ^ 3 / 3 : ℝ) • B₂ := fun t ↦ by
    rw [TauCeti.dysonTerm_succ]; simp_rw [TauCeti.dysonTerm_zero]; simp only [one_mul]
    exact integral_quad_poly B₀ B₁ B₂ t
  let Q : ℝ → MOp := fun s ↦
    (1 / 2 : ℝ) • (B₁ * B₁) + (1 / 3 : ℝ) • (B₂ * B₀) + B₀ * B₂ +
    s • ((1 / 3 : ℝ) • (B₂ * B₁) + (1 / 2 : ℝ) • (B₁ * B₂)) +
    s ^ 2 • ((1 / 3 : ℝ) • (B₂ * B₂))
  have hQ_cont : Continuous Q :=
    (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_id.pow 2).smul continuous_const)
  obtain ⟨MQ0, hMQ0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hQ_cont.continuousOn
  let C₂ : ℝ := max MQ0 0
  have hd2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖TauCeti.dysonTerm B 2 t -
        ((t ^ 2 / 2 : ℝ) • B₀ ^ 2 + (t ^ 3 / 6 : ℝ) • (B₁ * B₀) +
          (t ^ 3 / 3 : ℝ) • (B₀ * B₁))‖ ≤ C₂ * t ^ 4 := by
    intro t ht0 ht1
    have hint_eq : ∀ s : ℝ, TauCeti.dysonTerm B 1 s * B s =
        (s • B₀ ^ 2 + (s ^ 2 / 2 : ℝ) • (B₁ * B₀) + s ^ 2 • (B₀ * B₁)) + s ^ 3 • Q s := by
      intro s; rw [hd1 s]; dsimp only [B, Q]
      simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sq]; module
    have i1 := cont_intervalIntegrable (fun s : ℝ ↦ s • B₀ ^ 2)
      (continuous_id.smul continuous_const) 0 t
    have i2 := cont_intervalIntegrable (fun s : ℝ ↦ (s ^ 2 / 2 : ℝ) • (B₁ * B₀))
      (((continuous_id.pow 2).div_const 2).smul continuous_const) 0 t
    have i3 := cont_intervalIntegrable (fun s : ℝ ↦ s ^ 2 • (B₀ * B₁))
      ((continuous_id.pow 2).smul continuous_const) 0 t
    have hmain_int :
        (∫ s in (0 : ℝ)..t, (s • B₀ ^ 2 + (s ^ 2 / 2 : ℝ) • (B₁ * B₀) + s ^ 2 • (B₀ * B₁))) =
          (t ^ 2 / 2 : ℝ) • B₀ ^ 2 + (t ^ 3 / 6 : ℝ) • (B₁ * B₀) +
            (t ^ 3 / 3 : ℝ) • (B₀ * B₁) := by
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_smul_const, integral_id, intervalIntegral.integral_smul_const,
        show (fun s : ℝ ↦ s ^ 2 / 2) = (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) by funext s; ring,
        intervalIntegral.integral_const_mul, integral_pow,
        intervalIntegral.integral_smul_const, integral_pow]
      simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), sub_zero,
        Nat.reduceAdd, Nat.cast_ofNat]
      congr 2 <;> ring
    rw [TauCeti.dysonTerm_succ]; simp_rw [hint_eq]
    rw [intervalIntegral.integral_add (i1.add i2 |>.add i3)
      (cont_intervalIntegrable (fun s : ℝ ↦ s ^ 3 • Q s) ((continuous_id.pow 3).smul hQ_cont) 0 t),
      hmain_int, add_sub_cancel_left]
    calc ‖∫ s in (0 : ℝ)..t, s ^ 3 • Q s‖
        ≤ (C₂ * t ^ 3) * |t - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le ht0] at hs
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le 3)]
          have hQs : ‖Q s‖ ≤ C₂ :=
            (hMQ0 s ⟨by linarith [hs.1], hs.2.trans ht1⟩).trans (le_max_left _ _)
          calc s ^ 3 * ‖Q s‖ ≤ t ^ 3 * C₂ :=
                mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 3) hQs (norm_nonneg _)
                  (pow_nonneg ht0 3)
            _ = C₂ * t ^ 3 := mul_comm _ _
      _ = C₂ * t ^ 4 := by rw [sub_zero, abs_of_nonneg ht0]; ring
  obtain ⟨MA0, hMA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont.continuousOn
  let MA : ℝ := max MA0 0
  have hMA : ∀ s : ℝ, |s| ≤ 1 → ‖B s‖ ≤ MA := fun s hs ↦
    (hMA0 s (abs_le.mp hs)).trans (le_max_left _ _)
  let C₂' : ℝ := C₂ + ‖B₁ * B₀‖ / 6 + ‖B₀ * B₁‖ / 3
  let C₃ : ℝ := max (C₂' * MA + (‖B₀ ^ 2‖ / 2) * (‖B₁‖ + ‖B₂‖)) 0
  have hd3 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖TauCeti.dysonTerm B 3 t - (t ^ 3 / 6 : ℝ) • B₀ ^ 3‖ ≤ C₃ * t ^ 4 := by
    intro t ht0 ht1
    rw [TauCeti.dysonTerm_succ]
    have h0 : (t ^ 3 / 6 : ℝ) • B₀ ^ 3 =
        ∫ s in (0 : ℝ)..t, ((1 / 2 : ℝ) * s ^ 2) • B₀ ^ 3 := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (by decide : 3 ≠ 0), sub_zero, Nat.reduceAdd]
      congr 1; ring
    have hi_a := cont_intervalIntegrable (fun s : ℝ ↦ TauCeti.dysonTerm B 2 s * B s)
      ((TauCeti.continuous_dysonTerm hB_cont 2).mul hB_cont) 0 t
    have hi_b := cont_intervalIntegrable (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) • B₀ ^ 3)
      ((continuous_const.mul (continuous_id.pow 2)).smul continuous_const) 0 t
    rw [h0, ← intervalIntegral.integral_sub hi_a hi_b]
    calc ‖∫ s in (0 : ℝ)..t, (TauCeti.dysonTerm B 2 s * B s - ((1 / 2 : ℝ) * s ^ 2) • B₀ ^ 3)‖
        ≤ (C₃ * t ^ 3) * |t - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le ht0] at hs
          have hs0 : 0 ≤ s := hs.1.le
          have hs1 : s ≤ 1 := hs.2.trans ht1
          have hs4_le : s ^ 4 ≤ s ^ 3 := by nlinarith [pow_nonneg hs0 3]
          have hs2_le : s ^ 2 ≤ s := by nlinarith
          have hd2s : ‖TauCeti.dysonTerm B 2 s - (s ^ 2 / 2 : ℝ) • B₀ ^ 2‖ ≤ C₂' * s ^ 3 := by
            have hid2 : TauCeti.dysonTerm B 2 s - (s ^ 2 / 2 : ℝ) • B₀ ^ 2 =
                (TauCeti.dysonTerm B 2 s - ((s ^ 2 / 2 : ℝ) • B₀ ^ 2 +
                  (s ^ 3 / 6 : ℝ) • (B₁ * B₀) + (s ^ 3 / 3 : ℝ) • (B₀ * B₁))) +
                ((s ^ 3 / 6 : ℝ) • (B₁ * B₀) + (s ^ 3 / 3 : ℝ) • (B₀ * B₁)) := by abel
            rw [hid2]
            calc ‖_ + _‖ ≤ ‖_‖ + ‖(s ^ 3 / 6 : ℝ) • (B₁ * B₀) + (s ^ 3 / 3 : ℝ) • (B₀ * B₁)‖ :=
                  norm_add_le _ _
              _ ≤ C₂ * s ^ 4 + ((s ^ 3 / 6) * ‖B₁ * B₀‖ + (s ^ 3 / 3) * ‖B₀ * B₁‖) := by
                  gcongr
                  · exact hd2 s hs0 hs1
                  · refine (norm_add_le _ _).trans_eq ?_
                    simp only [norm_smul, Real.norm_eq_abs,
                      abs_of_nonneg (div_nonneg (pow_nonneg hs0 3) (by norm_num : (0 : ℝ) ≤ 6)),
                      abs_of_nonneg (div_nonneg (pow_nonneg hs0 3) (by norm_num : (0 : ℝ) ≤ 3))]
              _ ≤ C₂ * s ^ 3 + ((s ^ 3 / 6) * ‖B₁ * B₀‖ + (s ^ 3 / 3) * ‖B₀ * B₁‖) := by gcongr
              _ = C₂' * s ^ 3 := by dsimp only [C₂']; ring
          have hsplit_int : TauCeti.dysonTerm B 2 s * B s - ((1 / 2 : ℝ) * s ^ 2) • B₀ ^ 3 =
              (TauCeti.dysonTerm B 2 s - (s ^ 2 / 2 : ℝ) • B₀ ^ 2) * B s +
                ((s ^ 2 / 2 : ℝ) • B₀ ^ 2) * (s • B₁ + s ^ 2 • B₂) := by
            dsimp only [B]
            rw [show (s ^ 2 / 2 : ℝ) = (1 / 2 : ℝ) * s ^ 2 by ring, pow_succ B₀ 2]
            simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sq]; module
          rw [hsplit_int]
          calc ‖_ + _‖ ≤ ‖(TauCeti.dysonTerm B 2 s - (s ^ 2 / 2 : ℝ) • B₀ ^ 2) * B s‖ +
                  ‖((s ^ 2 / 2 : ℝ) • B₀ ^ 2) * (s • B₁ + s ^ 2 • B₂)‖ := norm_add_le _ _
            _ ≤ (C₂' * s ^ 3) * MA + ((s ^ 2 / 2) * ‖B₀ ^ 2‖) * (s * ‖B₁‖ + s * ‖B₂‖) := by
                refine add_le_add ?_ ?_
                · exact (norm_mul_le _ _).trans (mul_le_mul hd2s
                    (hMA s (abs_le.mpr ⟨by linarith, hs1⟩)) (norm_nonneg _)
                    (by dsimp only [C₂']; positivity))
                · refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
                  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                  · refine (norm_add_le _ _).trans ?_
                    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0,
                      abs_of_nonneg (pow_nonneg hs0 2)]
                    gcongr
            _ = (C₂' * MA + (‖B₀ ^ 2‖ / 2) * (‖B₁‖ + ‖B₂‖)) * s ^ 3 := by ring
            _ ≤ C₃ * s ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hs0 3)
            _ ≤ C₃ * t ^ 3 := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hs0 hs.2 3) (le_max_right _ _)
      _ = C₃ * t ^ 4 := by rw [sub_zero, abs_of_nonneg ht0]; ring
  let C_tail : ℝ := ‖(1 : MOp)‖ * MA ^ 4 * Real.exp MA
  have htail : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖TauCeti.dysonSeries B t -
        (1 + TauCeti.dysonTerm B 1 t + TauCeti.dysonTerm B 2 t + TauCeti.dysonTerm B 3 t)‖ ≤
        C_tail * t ^ 4 := by
    intro t ht0 ht1
    have hsum := TauCeti.hasSum_dysonSeries hB_cont t
    have hpart : (∑ i ∈ Finset.range 4, TauCeti.dysonTerm B i t) =
        1 + TauCeti.dysonTerm B 1 t + TauCeti.dysonTerm B 2 t + TauCeti.dysonTerm B 3 t := by
      simp [Finset.sum_range_succ, TauCeti.dysonTerm_zero, add_assoc]
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add 4, hpart, add_sub_cancel_left]
    have hterm : ∀ k : ℕ, ‖TauCeti.dysonTerm B (k + 4) t‖ ≤
        (‖(1 : MOp)‖ * MA ^ 4 * t ^ 4) * (MA ^ k / (k.factorial : ℝ)) := by
      intro k
      have hb := TauCeti.norm_dysonTerm_le (R := 1) (C := MA) hMA (k + 4)
        (abs_le.mpr ⟨by linarith, ht1⟩)
      rw [abs_of_nonneg ht0] at hb
      have hpow : (MA * t) ^ (k + 4) = (MA ^ 4 * t ^ 4) * MA ^ k * t ^ k := by ring
      have hfac : (k.factorial : ℝ) ≤ ((k + 4).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hkpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      calc ‖TauCeti.dysonTerm B (k + 4) t‖
          ≤ ‖(1 : MOp)‖ * (MA * t) ^ (k + 4) / ((k + 4).factorial : ℝ) := hb
        _ ≤ ‖(1 : MOp)‖ * (MA * t) ^ (k + 4) / (k.factorial : ℝ) := by gcongr
        _ = (‖(1 : MOp)‖ * MA ^ 4 * t ^ 4) * (MA ^ k / (k.factorial : ℝ)) * t ^ k := by
            rw [hpow]; ring
        _ ≤ (‖(1 : MOp)‖ * MA ^ 4 * t ^ 4) * (MA ^ k / (k.factorial : ℝ)) * 1 := by
            gcongr; exact pow_le_one₀ ht0 ht1
        _ = (‖(1 : MOp)‖ * MA ^ 4 * t ^ 4) * (MA ^ k / (k.factorial : ℝ)) := mul_one _
    have hsumm : Summable (fun k : ℕ ↦
        (‖(1 : MOp)‖ * MA ^ 4 * t ^ 4) * (MA ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial MA).mul_left _
    calc ‖∑' k : ℕ, TauCeti.dysonTerm B (k + 4) t‖
        ≤ ∑' k : ℕ, ‖TauCeti.dysonTerm B (k + 4) t‖ :=
          norm_tsum_le_tsum_norm (hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' k : ℕ, (‖(1 : MOp)‖ * MA ^ 4 * t ^ 4) * (MA ^ k / (k.factorial : ℝ)) :=
          Summable.tsum_le_tsum hterm
            (hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hsumm
      _ = (‖(1 : MOp)‖ * MA ^ 4 * t ^ 4) * (∑' k : ℕ, MA ^ k / (k.factorial : ℝ)) := tsum_mul_left
      _ = C_tail * t ^ 4 := by
          dsimp only [C_tail]; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
          simp only [div_eq_inv_mul]; ring
  refine ⟨C_tail + C₂ + C₃, by dsimp only [C_tail, C₃]; positivity, fun t ht0 ht1 ↦ ?_⟩
  have hop_eq : MulOpposite.op (TauCeti.dysonSeriesLeft (fun s ↦ A₀ + s • A₁ + s ^ 2 • A₂) t -
      (1 + (t • A₀ + (t ^ 2 / 2 : ℝ) • A₁ + (t ^ 3 / 3 : ℝ) • A₂) +
        ((t ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t ^ 3 / 3 : ℝ) • (A₁ * A₀) +
          (t ^ 3 / 6 : ℝ) • (A₀ * A₁)) +
        (t ^ 3 / 6 : ℝ) • A₀ ^ 3)) =
      (TauCeti.dysonSeries B t -
        (1 + TauCeti.dysonTerm B 1 t + TauCeti.dysonTerm B 2 t + TauCeti.dysonTerm B 3 t)) +
      (TauCeti.dysonTerm B 2 t -
        ((t ^ 2 / 2 : ℝ) • B₀ ^ 2 + (t ^ 3 / 6 : ℝ) • (B₁ * B₀) +
          (t ^ 3 / 3 : ℝ) • (B₀ * B₁))) +
      (TauCeti.dysonTerm B 3 t - (t ^ 3 / 6 : ℝ) • B₀ ^ 3) := by
    have hB_op : (fun s ↦ MulOpposite.op (A₀ + s • A₁ + s ^ 2 • A₂)) = B := by
      ext s; simp [B, B₀, B₁, B₂]
    rw [MulOpposite.op_sub, TauCeti.op_dysonSeriesLeft, hB_op, hd1 t]
    simp only [MulOpposite.op_add, MulOpposite.op_one, MulOpposite.op_smul, MulOpposite.op_pow,
      MulOpposite.op_mul, B₀, B₁, B₂]; abel
  rw [← MulOpposite.norm_op, hop_eq]
  calc ‖_ + _ + _‖
      ≤ ‖TauCeti.dysonSeries B t -
          (1 + TauCeti.dysonTerm B 1 t + TauCeti.dysonTerm B 2 t + TauCeti.dysonTerm B 3 t)‖ +
        ‖TauCeti.dysonTerm B 2 t -
          ((t ^ 2 / 2 : ℝ) • B₀ ^ 2 + (t ^ 3 / 6 : ℝ) • (B₁ * B₀) +
            (t ^ 3 / 3 : ℝ) • (B₀ * B₁))‖ +
        ‖TauCeti.dysonTerm B 3 t - (t ^ 3 / 6 : ℝ) • B₀ ^ 3‖ :=
        le_trans (norm_add_le _ _) (by gcongr; exact norm_add_le _ _)
    _ ≤ C_tail * t ^ 4 + C₂ * t ^ 4 + C₃ * t ^ 4 :=
        add_le_add (add_le_add (htail t ht0 ht1) (hd2 t ht0 ht1)) (hd3 t ht0 ht1)
    _ = (C_tail + C₂ + C₃) * t ^ 4 := by ring

private lemma exp_poly3_cubic_approx (A₀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ →
      ‖NormedSpace.exp (t • A₀ + (t ^ 2 / 2 : ℝ) • A₁ + (t ^ 3 / 3 : ℝ) • A₂) -
        (1 + (t • A₀ + (t ^ 2 / 2 : ℝ) • A₁ + (t ^ 3 / 3 : ℝ) • A₂) +
          ((t ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t ^ 3 / 4 : ℝ) • (A₀ * A₁ + A₁ * A₀)) +
          (t ^ 3 / 6 : ℝ) • A₀ ^ 3)‖ ≤ C * t ^ 4 := by
  let MB : ℝ := ‖A₀‖ + ‖A₁‖ / 2 + ‖A₂‖ / 3
  let CB2 : ℝ := ‖A₁ ^ 2‖ / 8 + ((‖A₀‖ + ‖A₁‖ / 2) * (‖A₂‖ / 3) + (‖A₂‖ / 3) * MB) / 2
  let R₁ : ℝ := ‖A₁‖ / 2 + ‖A₂‖ / 3
  let CB3 : ℝ := (‖A₀‖ ^ 2 * R₁ + ‖A₀‖ * R₁ * MB + R₁ * MB ^ 2) / 6
  let δ : ℝ := min 1 (1 / (MB + 1))
  refine ⟨Real.exp 1 * MB ^ 4 + CB2 + CB3, δ, by dsimp only [CB2, CB3, R₁]; positivity,
    lt_min zero_lt_one (by positivity), min_le_left _ _, fun t ht0 htδ ↦ ?_⟩
  have ht1 : t ≤ 1 := htδ.trans (min_le_left _ _)
  let B : Matrix (Fin 2) (Fin 2) ℝ := t • A₀ + (t ^ 2 / 2 : ℝ) • A₁ + (t ^ 3 / 3 : ℝ) • A₂
  have hB_norm : ‖B‖ ≤ MB * t := by
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have ht3 : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
    calc ‖B‖ ≤ ‖t • A₀‖ + ‖(t ^ 2 / 2 : ℝ) • A₁‖ + ‖(t ^ 3 / 3 : ℝ) • A₂‖ :=
          le_trans (norm_add_le _ _) (by gcongr; exact norm_add_le _ _)
      _ = t * ‖A₀‖ + (t ^ 2 / 2) * ‖A₁‖ + (t ^ 3 / 3) * ‖A₂‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      _ ≤ t * ‖A₀‖ + (t / 2) * ‖A₁‖ + (t / 3) * ‖A₂‖ := by gcongr
      _ = MB * t := by dsimp only [MB]; ring
  have hB_le1 : ‖B‖ ≤ 1 := by
    have ht_b : t ≤ 1 / (MB + 1) := htδ.trans (min_le_right _ _)
    calc ‖B‖ ≤ MB * t := hB_norm
      _ ≤ (MB + 1) * (1 / (MB + 1)) := by gcongr; linarith
      _ = 1 := mul_one_div_cancel (by positivity)
  have hB2 : ‖(1 / 2 : ℝ) • B ^ 2 -
      ((t ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t ^ 3 / 4 : ℝ) • (A₀ * A₁ + A₁ * A₀))‖ ≤ CB2 * t ^ 4 := by
    let L : Matrix (Fin 2) (Fin 2) ℝ := t • A₀ + (t ^ 2 / 2 : ℝ) • A₁
    have hL_norm : ‖L‖ ≤ (‖A₀‖ + ‖A₁‖ / 2) * t := by
      have ht2 : t ^ 2 ≤ t := by nlinarith
      calc ‖L‖ ≤ ‖t • A₀‖ + ‖(t ^ 2 / 2 : ℝ) • A₁‖ := norm_add_le _ _
        _ = t * ‖A₀‖ + (t ^ 2 / 2) * ‖A₁‖ := by
            simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        _ ≤ t * ‖A₀‖ + (t / 2) * ‖A₁‖ := by gcongr
        _ = (‖A₀‖ + ‖A₁‖ / 2) * t := by ring
    have hL2 : (1 / 2 : ℝ) • L ^ 2 =
        (t ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t ^ 3 / 4 : ℝ) • (A₀ * A₁ + A₁ * A₀) +
          (t ^ 4 / 8 : ℝ) • A₁ ^ 2 := by
      dsimp only [L]
      simp only [sq, add_mul, mul_add, smul_add, smul_mul_smul_comm, smul_smul]
      rw [show (1 / 2 : ℝ) * (t * t) = t ^ 2 / 2 by ring,
        show (t * t / 2 : ℝ) = t ^ 2 / 2 by ring,
        show (1 / 2 : ℝ) * (t ^ 2 / 2 * t) = t ^ 3 / 4 by ring,
        show (1 / 2 : ℝ) * (t * (t ^ 2 / 2)) = t ^ 3 / 4 by ring,
        show (1 / 2 : ℝ) * (t ^ 2 / 2 * (t ^ 2 / 2)) = t ^ 4 / 8 by ring]
      abel
    have hsq : B ^ 2 = L ^ 2 + (L * ((t ^ 3 / 3 : ℝ) • A₂) + ((t ^ 3 / 3 : ℝ) • A₂) * B) := by
      have hBL : B = L + (t ^ 3 / 3 : ℝ) • A₂ := rfl
      calc B ^ 2 = (L + (t ^ 3 / 3 : ℝ) • A₂) * B := by rw [sq, hBL]
        _ = L ^ 2 + (L * ((t ^ 3 / 3 : ℝ) • A₂) + ((t ^ 3 / 3 : ℝ) • A₂) * B) := by
            rw [add_mul, hBL, mul_add, sq, add_assoc]
    have hdiff : (1 / 2 : ℝ) • B ^ 2 -
        ((t ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t ^ 3 / 4 : ℝ) • (A₀ * A₁ + A₁ * A₀)) =
        (t ^ 4 / 8 : ℝ) • A₁ ^ 2 +
          (1 / 2 : ℝ) • (L * ((t ^ 3 / 3 : ℝ) • A₂) + ((t ^ 3 / 3 : ℝ) • A₂) * B) := by
      rw [hsq, smul_add, hL2]; abel
    rw [hdiff]
    calc ‖_ + _‖ ≤ ‖(t ^ 4 / 8 : ℝ) • A₁ ^ 2‖ +
            ‖(1 / 2 : ℝ) • (L * ((t ^ 3 / 3 : ℝ) • A₂) + ((t ^ 3 / 3 : ℝ) • A₂) * B)‖ :=
          norm_add_le _ _
      _ ≤ (t ^ 4 / 8) * ‖A₁ ^ 2‖ +
            (1 / 2) * (‖L‖ * ‖(t ^ 3 / 3 : ℝ) • A₂‖ + ‖(t ^ 3 / 3 : ℝ) • A₂‖ * ‖B‖) := by
          gcongr
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          · rw [norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
            gcongr
            exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (t ^ 4 / 8) * ‖A₁ ^ 2‖ +
            (1 / 2) * (((‖A₀‖ + ‖A₁‖ / 2) * t) * ((t ^ 3 / 3) * ‖A₂‖) +
              ((t ^ 3 / 3) * ‖A₂‖) * (MB * t)) := by
          gcongr
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ = CB2 * t ^ 4 := by dsimp only [CB2]; ring
  have hB3 : ‖(1 / 6 : ℝ) • B ^ 3 - (t ^ 3 / 6 : ℝ) • A₀ ^ 3‖ ≤ CB3 * t ^ 4 := by
    let E₁ : Matrix (Fin 2) (Fin 2) ℝ := (t ^ 2 / 2 : ℝ) • A₁ + (t ^ 3 / 3 : ℝ) • A₂
    have hBE : B = t • A₀ + E₁ := add_assoc _ _ _
    have hE₁ : ‖E₁‖ ≤ R₁ * t ^ 2 := by
      have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      calc ‖E₁‖ ≤ ‖(t ^ 2 / 2 : ℝ) • A₁‖ + ‖(t ^ 3 / 3 : ℝ) • A₂‖ := norm_add_le _ _
        _ = (t ^ 2 / 2) * ‖A₁‖ + (t ^ 3 / 3) * ‖A₂‖ := by
            simp only [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (pow_nonneg ht0 2) zero_le_two),
              abs_of_nonneg (div_nonneg (pow_nonneg ht0 3) zero_le_three)]
        _ ≤ (t ^ 2 / 2) * ‖A₁‖ + (t ^ 2 / 3) * ‖A₂‖ := by gcongr
        _ = R₁ * t ^ 2 := by dsimp only [R₁]; ring
    have hcube : B ^ 3 =
        (t • A₀) ^ 3 + ((t • A₀) ^ 2 * E₁ + (t • A₀) * E₁ * B + E₁ * B ^ 2) := by
      calc B ^ 3 = (t • A₀ + E₁) * B ^ 2 := by rw [pow_succ', hBE]
        _ = (t • A₀) * ((t • A₀) * (t • A₀ + E₁) + E₁ * B) + E₁ * B ^ 2 := by
            rw [add_mul, sq, hBE, add_mul, ← hBE]
        _ = (t • A₀) ^ 3 + ((t • A₀) ^ 2 * E₁ + (t • A₀) * E₁ * B + E₁ * B ^ 2) := by
            simp only [mul_add, pow_succ, pow_zero, one_mul, mul_assoc]; abel
    have htA0 : (1 / 6 : ℝ) • (t • A₀) ^ 3 = (t ^ 3 / 6 : ℝ) • A₀ ^ 3 := by
      rw [smul_pow, smul_smul]; congr 1; ring
    have hdiff : (1 / 6 : ℝ) • B ^ 3 - (t ^ 3 / 6 : ℝ) • A₀ ^ 3 =
        (1 / 6 : ℝ) • ((t • A₀) ^ 2 * E₁ + (t • A₀) * E₁ * B + E₁ * B ^ 2) := by
      rw [hcube, smul_add, htA0, add_sub_cancel_left]
    rw [hdiff, norm_smul, Real.norm_eq_abs, show |(1 / 6 : ℝ)| = 1 / 6 by norm_num]
    calc (1 / 6 : ℝ) * ‖(t • A₀) ^ 2 * E₁ + (t • A₀) * E₁ * B + E₁ * B ^ 2‖
        ≤ (1 / 6 : ℝ) * (‖(t • A₀) ^ 2‖ * ‖E₁‖ + ‖t • A₀‖ * ‖E₁‖ * ‖B‖ + ‖E₁‖ * ‖B‖ ^ 2) := by
          gcongr
          calc ‖(t • A₀) ^ 2 * E₁ + (t • A₀) * E₁ * B + E₁ * B ^ 2‖
              ≤ (‖(t • A₀) ^ 2 * E₁‖ + ‖(t • A₀) * E₁ * B‖) + ‖E₁ * B ^ 2‖ :=
                le_trans (norm_add_le _ _) (by gcongr; exact norm_add_le _ _)
            _ ≤ (‖(t • A₀) ^ 2‖ * ‖E₁‖ + (‖t • A₀‖ * ‖E₁‖) * ‖B‖) + ‖E₁‖ * ‖B‖ ^ 2 := by
                refine add_le_add (add_le_add (norm_mul_le _ _) ?_) ?_
                · exact (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
                · exact (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_left (norm_pow_le _ 2) (norm_nonneg _))
      _ ≤ (1 / 6 : ℝ) * (((t * ‖A₀‖) ^ 2) * (R₁ * t ^ 2) +
            (t * ‖A₀‖) * (R₁ * t ^ 2) * (MB * t) + (R₁ * t ^ 2) * (MB * t) ^ 2) := by
          gcongr
          · exact (norm_pow_le _ 2).trans_eq
              (by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0])
          · simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      _ = CB3 * t ^ 4 := by dsimp only [CB3]; ring
  have hid : NormedSpace.exp B -
      (1 + B + ((t ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t ^ 3 / 4 : ℝ) • (A₀ * A₁ + A₁ * A₀)) +
        (t ^ 3 / 6 : ℝ) • A₀ ^ 3) =
      (NormedSpace.exp B - (1 + B + (1 / 2 : ℝ) • B ^ 2 + (1 / 6 : ℝ) • B ^ 3)) +
      ((1 / 2 : ℝ) • B ^ 2 -
        ((t ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t ^ 3 / 4 : ℝ) • (A₀ * A₁ + A₁ * A₀))) +
      ((1 / 6 : ℝ) • B ^ 3 - (t ^ 3 / 6 : ℝ) • A₀ ^ 3) := by abel
  rw [hid]
  have hexp : ‖NormedSpace.exp B - (1 + B + (1 / 2 : ℝ) • B ^ 2 + (1 / 6 : ℝ) • B ^ 3)‖ ≤
      Real.exp 1 * MB ^ 4 * t ^ 4 := by
    calc ‖NormedSpace.exp B - (1 + B + (1 / 2 : ℝ) • B ^ 2 + (1 / 6 : ℝ) • B ^ 3)‖
        ≤ Real.exp 1 * ‖B‖ ^ 4 := norm_exp_sub_cubic_le B hB_le1
      _ ≤ Real.exp 1 * (MB * t) ^ 4 := by gcongr
      _ = Real.exp 1 * MB ^ 4 * t ^ 4 := by ring
  calc ‖_ + _ + _‖
      ≤ ‖NormedSpace.exp B - (1 + B + (1 / 2 : ℝ) • B ^ 2 + (1 / 6 : ℝ) • B ^ 3)‖ +
        ‖(1 / 2 : ℝ) • B ^ 2 -
          ((t ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t ^ 3 / 4 : ℝ) • (A₀ * A₁ + A₁ * A₀))‖ +
        ‖(1 / 6 : ℝ) • B ^ 3 - (t ^ 3 / 6 : ℝ) • A₀ ^ 3‖ :=
        le_trans (norm_add_le _ _) (by gcongr; exact norm_add_le _ _)
    _ ≤ Real.exp 1 * MB ^ 4 * t ^ 4 + CB2 * t ^ 4 + CB3 * t ^ 4 := by gcongr
    _ = (Real.exp 1 * MB ^ 4 + CB2 + CB3) * t ^ 4 := by ring

/-- **Explicit Van der Pol counterexample to naive matrix exponential (`\ref{Propag}`)**: along the
line `u(t) = v(t) = (t + 1, 0)` for the Van der Pol field with `μ ≠ 0`, the averaged Jacobian
`A(t) = avgJacobian (vdpField μ) u v t` does not commute across times, and there exists `t : ℝ`
where `NormedSpace.exp (∫ χ in 0..t, A χ) ≠ TauCeti.linearPropagator A t 0`. -/
theorem vdp_propag_matrix_exp_ne_linearPropagator {μ : ℝ} (hμ : μ ≠ 0) :
    let u : ℝ → Fin 2 → ℝ := fun t ↦ ![t + 1, 0]
    ∃ t : ℝ,
      NormedSpace.exp (∫ χ in (0 : ℝ)..t, avgJacobian (vdpField μ) u u χ) ≠
        TauCeti.linearPropagator (avgJacobian (vdpField μ) u u) t 0 := by
  intro u
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := avgJacobian (vdpField μ) u u
  have hA_eq : ∀ s : ℝ, A s = vdpJacobian μ (s + 1) 0 := by
    intro s; ext i j; simp only [A, avgJacobian_apply]
    have hconst : ∀ θ : ℝ, θ • u s + (1 - θ) • u s = u s := fun θ ↦ by
      rw [← add_smul, add_sub_cancel, one_smul]
    simp_rw [hconst, fderiv_vdpField_mulVec]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    fin_cases i <;> fin_cases j <;>
      simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, vdpJacobian_apply]
  by_contra! hall
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := vdpJacobian μ 1 0
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -2 * μ else 0
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -μ else 0
  have hA_poly : A = fun s ↦ A₀ + s • A₁ + s ^ 2 • A₂ := by
    ext s i j; rw [hA_eq s]
    fin_cases i
    · fin_cases j <;> simp [A₀, A₁, A₂, vdpJacobian_apply]
    · fin_cases j
      · simp [A₀, A₁, A₂, vdpJacobian_apply]
      · simp [A₀, A₁, A₂, vdpJacobian_apply]; ring
  have hB : ∀ t : ℝ, (∫ χ in (0 : ℝ)..t, A χ) =
      t • A₀ + (t ^ 2 / 2 : ℝ) • A₁ + (t ^ 3 / 3 : ℝ) • A₂ := fun t ↦ by
    rw [hA_poly]; exact integral_quad_poly A₀ A₁ A₂ t
  have hcomm_ne : (A₁ * A₀ - A₀ * A₁) 0 1 ≠ 0 := by
    simp [A₀, A₁, Matrix.mul_apply, vdpJacobian_apply, hμ]
  obtain ⟨Cd, hCd, hd⟩ := dysonSeriesLeft_poly2_cubic_approx A₀ A₁ A₂
  obtain ⟨Ce, δ, hCe, hδ_pos, hδ_le1, he⟩ := exp_poly3_cubic_approx A₀ A₁ A₂
  let K : ℝ := Cd + Ce
  let t₀ : ℝ := min δ (‖(1 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)‖ / (2 * (K + 1)))
  have hc_pos : 0 < ‖(1 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)‖ := by
    rw [norm_pos_iff]; intro h0
    have h0' : ((1 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)) 0 1 = 0 := by rw [h0]; rfl
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at h0' hcomm_ne
    apply hcomm_ne; linarith
  have ht₀_pos : 0 < t₀ := lt_min hδ_pos (by positivity)
  have ht₀_le1 : t₀ ≤ 1 := (min_le_left _ _).trans hδ_le1
  have hcomm_id :
      ((t₀ ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t₀ ^ 3 / 3 : ℝ) • (A₁ * A₀) +
        (t₀ ^ 3 / 6 : ℝ) • (A₀ * A₁)) -
      ((t₀ ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t₀ ^ 3 / 4 : ℝ) • (A₀ * A₁ + A₁ * A₀)) =
      (t₀ ^ 3 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁) := by
    rw [smul_add]
    have e1 : (t₀ ^ 3 / 6 : ℝ) • (A₀ * A₁) - (t₀ ^ 3 / 4 : ℝ) • (A₀ * A₁) =
        (-t₀ ^ 3 / 12 : ℝ) • (A₀ * A₁) := by rw [← sub_smul]; congr 1; ring
    have e2 : (t₀ ^ 3 / 3 : ℝ) • (A₁ * A₀) - (t₀ ^ 3 / 4 : ℝ) • (A₁ * A₀) =
        (t₀ ^ 3 / 12 : ℝ) • (A₁ * A₀) := by rw [← sub_smul]; congr 1; ring
    calc ((t₀ ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t₀ ^ 3 / 3 : ℝ) • (A₁ * A₀) +
            (t₀ ^ 3 / 6 : ℝ) • (A₀ * A₁)) -
          ((t₀ ^ 2 / 2 : ℝ) • A₀ ^ 2 + ((t₀ ^ 3 / 4 : ℝ) • (A₀ * A₁) +
            (t₀ ^ 3 / 4 : ℝ) • (A₁ * A₀)))
        = ((t₀ ^ 3 / 6 : ℝ) • (A₀ * A₁) - (t₀ ^ 3 / 4 : ℝ) • (A₀ * A₁)) +
            ((t₀ ^ 3 / 3 : ℝ) • (A₁ * A₀) - (t₀ ^ 3 / 4 : ℝ) • (A₁ * A₀)) := by abel
      _ = (t₀ ^ 3 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁) := by rw [e1, e2, smul_sub]; module
  have heq_t₀ : TauCeti.dysonSeriesLeft (fun s ↦ A₀ + s • A₁ + s ^ 2 • A₂) t₀ =
      NormedSpace.exp (t₀ • A₀ + (t₀ ^ 2 / 2 : ℝ) • A₁ + (t₀ ^ 3 / 3 : ℝ) • A₂) := by
    rw [← hA_poly, ← hB t₀, ← TauCeti.linearPropagator_zero_right]; exact (hall t₀).symm
  have hle : ‖(t₀ ^ 3 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)‖ ≤ K * t₀ ^ 4 := by
    have hsub_eq : (t₀ ^ 3 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁) =
        (NormedSpace.exp (t₀ • A₀ + (t₀ ^ 2 / 2 : ℝ) • A₁ + (t₀ ^ 3 / 3 : ℝ) • A₂) -
          (1 + (t₀ • A₀ + (t₀ ^ 2 / 2 : ℝ) • A₁ + (t₀ ^ 3 / 3 : ℝ) • A₂) +
            ((t₀ ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t₀ ^ 3 / 4 : ℝ) • (A₀ * A₁ + A₁ * A₀)) +
            (t₀ ^ 3 / 6 : ℝ) • A₀ ^ 3)) -
        (TauCeti.dysonSeriesLeft (fun s ↦ A₀ + s • A₁ + s ^ 2 • A₂) t₀ -
          (1 + (t₀ • A₀ + (t₀ ^ 2 / 2 : ℝ) • A₁ + (t₀ ^ 3 / 3 : ℝ) • A₂) +
            ((t₀ ^ 2 / 2 : ℝ) • A₀ ^ 2 + (t₀ ^ 3 / 3 : ℝ) • (A₁ * A₀) +
              (t₀ ^ 3 / 6 : ℝ) • (A₀ * A₁)) +
            (t₀ ^ 3 / 6 : ℝ) • A₀ ^ 3)) := by
      rw [← hcomm_id, heq_t₀]; abel
    rw [hsub_eq]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ Ce * t₀ ^ 4 + Cd * t₀ ^ 4 := add_le_add (he t₀ ht₀_pos.le (min_le_left _ _))
          (hd t₀ ht₀_pos.le ht₀_le1)
      _ = K * t₀ ^ 4 := by dsimp only [K]; ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
  have hle' : ‖(1 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)‖ ≤ K * t₀ := by
    rw [norm_smul, Real.norm_eq_abs, show |(1 / 12 : ℝ)| = 1 / 12 by norm_num]
    have hmul : t₀ ^ 3 * ((1 / 12 : ℝ) * ‖A₁ * A₀ - A₀ * A₁‖) ≤ t₀ ^ 3 * (K * t₀) := by
      linarith [show t₀ ^ 3 / 12 * ‖A₁ * A₀ - A₀ * A₁‖ =
        t₀ ^ 3 * ((1 / 12 : ℝ) * ‖A₁ * A₀ - A₀ * A₁‖) by ring,
        show K * t₀ ^ 4 = t₀ ^ 3 * (K * t₀) by ring]
    exact le_of_mul_le_mul_left hmul (pow_pos ht₀_pos 3)
  have ht₀_bound : t₀ ≤ ‖(1 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)‖ / (2 * (K + 1)) :=
    min_le_right _ _
  have hcontra : K * t₀ < ‖(1 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)‖ := by
    calc K * t₀
        ≤ K * (‖(1 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)‖ / (2 * (K + 1))) := by gcongr
      _ < (K + 1) * (‖(1 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)‖ / (2 * (K + 1))) := by gcongr; linarith
      _ = ‖(1 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)‖ / 2 := by field_simp [show K + 1 ≠ 0 by linarith]
      _ < ‖(1 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)‖ := by linarith
  linarith

end VanDerPolJacobianAndCounterexample

/-! ### 4. Long-Term Floquet and Liouville Analysis along a Van der Pol Periodic Orbit -/

section FloquetLimitCycle

/-- Divergence / trace formula `Tr(J(x, y)) = μ (1 - x^2)` (`chapter03.tex:411`). -/
@[simp] theorem vdpJacobian_trace (μ x y : ℝ) : (vdpJacobian μ x y).trace = μ * (1 - x ^ 2) := by
  simp [Matrix.trace, Fin.sum_univ_two, vdpJacobian_apply]

/-- Local volume contraction `Tr(J(x, y)) < 0` when `μ > 0` and `|x| > 1` (`chapter03.tex:412`). -/
theorem vdpJacobian_trace_neg_of_one_lt_abs {μ x y : ℝ} (hμ : 0 < μ) (hx : 1 < |x|) :
    (vdpJacobian μ x y).trace < 0 := by
  rw [vdpJacobian_trace]; exact mul_neg_of_pos_of_neg hμ (by nlinarith [sq_abs x])

/-- Local volume expansion `Tr(J(x, y)) > 0` when `μ > 0` and `|x| < 1` (`chapter03.tex:413`). -/
theorem vdpJacobian_trace_pos_of_abs_lt_one {μ x y : ℝ} (hμ : 0 < μ) (hx : |x| < 1) :
    0 < (vdpJacobian μ x y).trace := by
  rw [vdpJacobian_trace]; exact mul_pos hμ (by nlinarith [sq_abs x, abs_nonneg x])

private lemma continuous_vdpJacobian_along {μ : ℝ} {γ : ℝ → Fin 2 → ℝ} (hγ : Continuous γ) :
    Continuous (fun t ↦ vdpJacobian μ (γ t 0) (γ t 1)) :=
  continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [vdpJacobian_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte,
        one_ne_zero] <;>
      fun_prop

/-- **Unit Floquet multiplier (`ν₂ = 1`, `λ₂ = 0`) along a periodic orbit**: for any non-constant
`T`-periodic solution `γ : ℝ → Fin 2 → ℝ` of `vdpField μ`, the tangent vector `deriv γ 0` is
nonzero and satisfies `TauCeti.monodromyOp J_γ T 0 *ᵥ deriv γ 0 = (1 : ℝ) • deriv γ 0`, where
`J_γ(t) = vdpJacobian μ (γ t 0) (γ t 1)` (`chapter03.tex:375, 422`). -/
theorem vdp_monodromyOp_tangential_eigenvector {μ T : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (vdpField μ (γ t)) t) (hper : Function.Periodic γ T)
    (hnc : ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) :
    let J_γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ vdpJacobian μ (γ t 0) (γ t 1)
    deriv γ 0 ≠ 0 ∧ TauCeti.monodromyOp J_γ T 0 *ᵥ deriv γ 0 = (1 : ℝ) • deriv γ 0 := by
  intro J_γ
  have hJ_cont : Continuous J_γ :=
    continuous_vdpJacobian_along (continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt)
  have hderiv_eq : deriv γ = fun t ↦ vdpField μ (γ t) := funext fun t ↦ (hγ t).deriv
  have hvar : ∀ t : ℝ, HasDerivAt (deriv γ) (J_γ t *ᵥ deriv γ t) t := fun t ↦ by
    rw [hderiv_eq]
    have hcomp := ((differentiable_vdpField μ (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ t)
    rwa [fderiv_vdpField_mulVec] at hcomp
  have hmono : TauCeti.monodromyOp J_γ T 0 *ᵥ deriv γ 0 = deriv γ T := by
    rw [TauCeti.monodromyOp_zero_right]
    exact (TauCeti.eq_dysonSeriesLeft_mulVec hJ_cont hvar T).symm
  have hper_deriv : deriv γ T = deriv γ 0 := by
    rw [hderiv_eq]; simpa [zero_add] using congrArg (vdpField μ) (hper 0)
  refine ⟨fun h0 ↦ ?_, by rw [hmono, hper_deriv, one_smul]⟩
  rcases hnc with ⟨t₁, t₂, hne⟩
  exact hne (is_const_of_deriv_eq_zero (fun t ↦ (hγ t).differentiableAt)
    (fun t ↦ by rw [TauCeti.eq_dysonSeriesLeft_mulVec hJ_cont hvar t, h0, Matrix.mulVec_zero])
    t₁ t₂)

/-- Average characteristic (transverse Floquet) exponent
`λ₁ = (1 / T) ∫_0^T μ (1 - x(t)^2) dt` (`chapter03.tex:421`). -/
@[expose] def vdpAvgFloquetExponent (μ T : ℝ) (γ : ℝ → Fin 2 → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, μ * (1 - (γ t 0) ^ 2)

/-- Unfolded definition of `vdpAvgFloquetExponent`. -/
theorem vdpAvgFloquetExponent_def (μ T : ℝ) (γ : ℝ → Fin 2 → ℝ) :
    vdpAvgFloquetExponent μ T γ = (1 / T) * ∫ t in (0 : ℝ)..T, μ * (1 - (γ t 0) ^ 2) := rfl

/-- Orbital contraction factor `Θ = exp(λ₁ T)` over one period (`chapter03.tex:455`). -/
@[expose] def vdpOrbitalContractionFactor (μ T : ℝ) (γ : ℝ → Fin 2 → ℝ) : ℝ :=
  Real.exp (vdpAvgFloquetExponent μ T γ * T)

/-- Unfolded definition of `vdpOrbitalContractionFactor`. -/
theorem vdpOrbitalContractionFactor_def (μ T : ℝ) (γ : ℝ → Fin 2 → ℝ) :
    vdpOrbitalContractionFactor μ T γ = Real.exp (vdpAvgFloquetExponent μ T γ * T) := rfl

/-- **Liouville determinant formula for the Van der Pol monodromy matrix**: along any `T`-periodic
solution `γ` of `vdpField μ`, `(monodromyOp J_γ T 0).det = exp(∫_0^T μ (1 - x(t)^2) dt)`
(`chapter03.tex:419-421`). -/
theorem vdp_monodromyOp_det_eq_exp_integral {μ T : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (vdpField μ (γ t)) t) (hper : Function.Periodic γ T) :
    let J_γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ vdpJacobian μ (γ t 0) (γ t 1)
    (TauCeti.monodromyOp J_γ T 0).det = Real.exp (∫ t in (0 : ℝ)..T, μ * (1 - (γ t 0) ^ 2)) := by
  intro J_γ
  have hJ_cont : Continuous J_γ :=
    continuous_vdpJacobian_along (continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt)
  rw [TauCeti.det_monodromyOp_eq_exp_integral_trace hJ_cont
    (fun t ↦ by simp only [J_γ]; rw [hper t]) 0]
  simp [J_γ, vdpJacobian_trace]

/-- Identification `(monodromyOp J_γ T 0).det = Θ = vdpOrbitalContractionFactor μ T γ` for `T ≠ 0`
(`chapter03.tex:421-422, 455`). -/
theorem vdp_monodromyOp_det_eq_orbitalContractionFactor {μ T : ℝ} (hT : T ≠ 0)
    {γ : ℝ → Fin 2 → ℝ} (hγ : ∀ t : ℝ, HasDerivAt γ (vdpField μ (γ t)) t)
    (hper : Function.Periodic γ T) :
    let J_γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ vdpJacobian μ (γ t 0) (γ t 1)
    (TauCeti.monodromyOp J_γ T 0).det = vdpOrbitalContractionFactor μ T γ := by
  intro J_γ; rw [vdp_monodromyOp_det_eq_exp_integral hγ hper, vdpOrbitalContractionFactor_def,
    vdpAvgFloquetExponent_def]; congr 1; field_simp [hT]

/-- **Case A weak-nonlinearity integral (`μ ≪ 1`)**: substituting `x(t) = 2 cos t` over `[0, 2π]`
gives `(1 / (2π)) ∫_0^{2π} μ (1 - 4 cos^2 t) dt = -μ` (`chapter03.tex:430-432`). -/
theorem vdp_weakNonlinearity_avgExponent (μ : ℝ) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), μ * (1 - 4 * (Real.cos t) ^ 2) = -μ := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ μ * (s - 2 * (s + Real.sin s * Real.cos s)))
        (μ * (1 - 4 * (Real.cos t) ^ 2)) t := by
    intro t _
    have hprod := (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)
    have hinner := (hasDerivAt_id' t).sub (((hasDerivAt_id' t).add hprod).const_mul (2 : ℝ))
    convert hinner.const_mul μ using 1
    have htrig : (Real.sin t) ^ 2 + (Real.cos t) ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    calc μ * (1 - 4 * (Real.cos t) ^ 2)
        = μ * (2 * ((Real.sin t) ^ 2 + (Real.cos t) ^ 2) - 1 - 4 * (Real.cos t) ^ 2) := by
          rw [htrig]; ring
      _ = μ * (1 - 2 * (1 + (Real.cos t * Real.cos t + Real.sin t * -Real.sin t))) := by ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, zero_mul, add_zero,
    mul_zero, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Weak-nonlinearity per-period orbital contraction factor `exp(-2 π μ)` (`chapter03.tex:433`). -/
theorem vdp_weakNonlinearity_contractionFactor (μ : ℝ) :
    Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), μ * (1 - 4 * (Real.cos t) ^ 2)) =
      Real.exp (-2 * Real.pi * μ) := by
  have h := vdp_weakNonlinearity_avgExponent μ; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  congr 1; calc ∫ t in (0 : ℝ)..(2 * Real.pi), μ * (1 - 4 * (Real.cos t) ^ 2)
      = (2 * Real.pi) * ((1 / (2 * Real.pi)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi), μ * (1 - 4 * (Real.cos t) ^ 2)) := by field_simp [hpi]
    _ = -2 * Real.pi * μ := by rw [h]; ring

end FloquetLimitCycle

end
end
end Papers.arxiv_2610_12888
