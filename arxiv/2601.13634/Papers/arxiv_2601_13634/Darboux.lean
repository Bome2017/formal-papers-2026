module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasanta Chatterjee, Nanda Kanan Pal, Dipan
   Saha, Santanu Raut, "Exact solution of the (2+1)-dimensional damping forcing coupled Burgers
   equation by using Darboux transformation", arXiv:2601.13634 (v1),
   https://arxiv.org/abs/2601.13634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2601_13634.LaxPair

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-Fold Darboux Transformation and Covariance of the (2+1)-Dimensional DFCB System

This module formalizes the one-fold Darboux transformation for the `(2+1)`-dimensional damping
forcing coupled Burgers (DFCB) system and its third-order scalar Lax pair, together with gauge
normalization to constant-coefficient potentials, operator intertwining of the Lax pair and
zero-curvature operators, Lax pair covariance, and invariance of classical DFCB solutions in Lean
with standard axioms.

## Main declarations

- `Papers.arxiv_2601_13634.logField`, `Papers.arxiv_2601_13634.darbouxCoeff`,
  `Papers.arxiv_2601_13634.oneFoldDarbouxEigen`, `Papers.arxiv_2601_13634.oneFoldDarbouxU`,
  `Papers.arxiv_2601_13634.oneFoldDarbouxV`: the three-variable logarithmic field, Darboux
  coefficient `B = -∂_x log ψ₁`, dressed eigenfunction `ψ[1] = (∂_x - ∂_x log ψ₁) ψ`, and
  dressed potentials `u[1]` and `v[1]`.
- `Papers.arxiv_2601_13634.normPotential`, `Papers.arxiv_2601_13634.laxL_eq_normPotential`,
  `Papers.arxiv_2601_13634.laxM_eq_normPotential`,
  `Papers.arxiv_2601_13634.normPotential_oneFoldDarbouxU`,
  `Papers.arxiv_2601_13634.normPotential_oneFoldDarbouxV`,
  `Papers.arxiv_2601_13634.dfcbResiduals_of_normPotential`,
  `Papers.arxiv_2601_13634.isDfcbSolutionAt_iff_normPotential`: gauge normalization
  `(w - H(t)) / Λ(t)` reducing arbitrary differentiable `(H, Λ)` with `Λ(t) ≠ 0` to `(0, 1)`.
- `Papers.arxiv_2601_13634.laxYResidual_oneFoldDarbouxEigen`,
  `Papers.arxiv_2601_13634.laxTResidual_oneFoldDarbouxEigen`,
  `Papers.arxiv_2601_13634.isLaxPairSolutionAt_oneFoldDarboux`,
  `Papers.arxiv_2601_13634.isLaxPairSolution_oneFoldDarboux`: operator intertwining of the
  Lax residuals and pointwise/global Lax pair covariance under the one-fold Darboux map.
- `Papers.arxiv_2601_13634.zeroCurvatureOp_oneFoldDarbouxEigen`,
  `Papers.arxiv_2601_13634.isDfcbSolutionAt_oneFoldDarboux`,
  `Papers.arxiv_2601_13634.isDfcbSolution_oneFoldDarboux`,
  `Papers.arxiv_2601_13634.isDfcbSolution_oneFoldDarboux_of_smooth`: intertwining of the
  zero-curvature operator and exact DFCB solution invariance under the one-fold Darboux map.

## Source correspondence

- `Damping_FC_Burger..tex`, Section 3 (Theorem 1 and proof, lines
  104–175): `logField`, `darbouxCoeff`, `oneFoldDarbouxEigen`, `oneFoldDarbouxU`,
  `oneFoldDarbouxV`, `laxYResidual_oneFoldDarbouxEigen`, `laxTResidual_oneFoldDarbouxEigen`,
  `isLaxPairSolutionAt_oneFoldDarboux`, `isLaxPairSolution_oneFoldDarboux`,
  `isDfcbSolutionAt_oneFoldDarboux`, `isDfcbSolution_oneFoldDarboux`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_13634

open Filter
open scoped ContDiff Topology

/-! ### Logarithmic Field and Core One-Fold Darboux Definitions -/

section OneFoldDarbouxDefs

/-- Pointwise real logarithm `(x, y, t) ↦ log (f x y t)` of a three-variable scalar field. -/
noncomputable def logField (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := Real.log (f x y t)

theorem logField_def (f : ℝ → ℝ → ℝ → ℝ) : logField f = fun x y t ↦ Real.log (f x y t) := rfl

@[simp, grind =]
theorem logField_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : logField f x y t = Real.log (f x y t) :=
  rfl

/-- Neighborhood germ congruence for `logField`. -/
theorem eventuallyEq_logField_nhds {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : uncurry3 f =ᶠ[𝓝 (x, y, t)] uncurry3 g) :
    uncurry3 (logField f) =ᶠ[𝓝 (x, y, t)] uncurry3 (logField g) :=
  h.fun_comp Real.log

/-- `logField` preserves `C^n` (in particular `C^∞`) smoothness at `(x, y, t)` whenever
`f x y t ≠ 0`. -/
theorem contDiffAt_logField {n : ℕ∞ω} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ n (uncurry3 f) (x, y, t)) (hne : f x y t ≠ 0) :
    ContDiffAt ℝ n (uncurry3 (logField f)) (x, y, t) :=
  hf.log hne

/-- `logField` preserves global `C^n` (in particular `C^∞`) smoothness on nowhere-vanishing
three-variable fields. -/
theorem contDiff_logField {n : ℕ∞ω} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (uncurry3 f)) (hne : ∀ x y t, f x y t ≠ 0) :
    ContDiff ℝ n (uncurry3 (logField f)) :=
  hf.log fun p ↦ hne p.1 p.2.1 p.2.2

/-- Logarithmic `x`-derivative identity `∂_x (log f) = f_x / f` when `f x y t ≠ 0`. -/
theorem partialX_logField {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' y t) x) (hne : f x y t ≠ 0) :
    partialX (logField f) x y t = partialX f x y t / f x y t := by
  simp only [partialX_apply, logField_apply]; exact deriv.log hf hne

/-- Logarithmic `y`-derivative identity `∂_y (log f) = f_y / f` when `f x y t ≠ 0`. -/
theorem partialY_logField {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y' t) y) (hne : f x y t ≠ 0) :
    partialY (logField f) x y t = partialY f x y t / f x y t := by
  simp only [partialY_apply, logField_apply]; exact deriv.log hf hne

/-- Logarithmic `t`-derivative identity `∂_t (log f) = f_t / f` when `f x y t ≠ 0`. -/
theorem partialT_logField {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun t' ↦ f x y t') t) (hne : f x y t ≠ 0) :
    partialT (logField f) x y t = partialT f x y t / f x y t := by
  simp only [partialT_apply, logField_apply]; exact deriv.log hf hne

/-- Pointwise logarithm of a product of nonzero scalar fields. -/
theorem logField_mul {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : f x y t ≠ 0) (hg : g x y t ≠ 0) :
    logField (fun x' y' t' ↦ f x' y' t' * g x' y' t') x y t =
      logField f x y t + logField g x y t :=
  Real.log_mul hf hg

/-- Pointwise logarithm of a quotient of nonzero scalar fields. -/
theorem logField_div {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : f x y t ≠ 0) (hg : g x y t ≠ 0) :
    logField (fun x' y' t' ↦ f x' y' t' / g x' y' t') x y t =
      logField f x y t - logField g x y t :=
  Real.log_div hf hg

/-- Local `x`-slice germ decomposition of `logField` on a product of continuous nonzero fields. -/
theorem eventuallyEq_sliceX_logField_mul {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContinuousAt (fun x' ↦ f x' y t) x) (hg : ContinuousAt (fun x' ↦ g x' y t) x)
    (hf0 : f x y t ≠ 0) (hg0 : g x y t ≠ 0) :
    (fun x' ↦ logField (fun x'' y' t' ↦ f x'' y' t' * g x'' y' t') x' y t) =ᶠ[𝓝 x]
      fun x' ↦ logField f x' y t + logField g x' y t := by
  filter_upwards [hf.tendsto.eventually_ne hf0, hg.tendsto.eventually_ne hg0] with x' hfx hgx
  exact logField_mul hfx hgx

/-- Local `x`-slice germ decomposition of `logField` on a quotient of continuous nonzero fields. -/
theorem eventuallyEq_sliceX_logField_div {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContinuousAt (fun x' ↦ f x' y t) x) (hg : ContinuousAt (fun x' ↦ g x' y t) x)
    (hf0 : f x y t ≠ 0) (hg0 : g x y t ≠ 0) :
    (fun x' ↦ logField (fun x'' y' t' ↦ f x'' y' t' / g x'' y' t') x' y t) =ᶠ[𝓝 x]
      fun x' ↦ logField f x' y t - logField g x' y t := by
  filter_upwards [hf.tendsto.eventually_ne hf0, hg.tendsto.eventually_ne hg0] with x' hfx hgx
  exact logField_div hfx hgx

/-- Darboux dressing coefficient `B = -∂_x log ψ₁`. -/
noncomputable def darbouxCoeff (ψ₁ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -partialX (logField ψ₁) x y t

theorem darbouxCoeff_def (ψ₁ : ℝ → ℝ → ℝ → ℝ) :
    darbouxCoeff ψ₁ = fun x y t ↦ -partialX (logField ψ₁) x y t := rfl

@[simp, grind =]
theorem darbouxCoeff_apply (ψ₁ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    darbouxCoeff ψ₁ x y t = -partialX (logField ψ₁) x y t := rfl

/-- Explicit quotient form `B = -ψ_{1,x} / ψ₁` of the Darboux coefficient when `ψ₁ x y t ≠ 0`. -/
theorem darbouxCoeff_eq_neg_div {ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁ : DifferentiableAt ℝ (fun x' ↦ ψ₁ x' y t) x) (hne : ψ₁ x y t ≠ 0) :
    darbouxCoeff ψ₁ x y t = -partialX ψ₁ x y t / ψ₁ x y t := by
  rw [darbouxCoeff_apply, partialX_logField hψ₁ hne, neg_div]

/-- `darbouxCoeff` preserves `C^∞` smoothness at `(x, y, t)` when `ψ₁ x y t ≠ 0`. -/
theorem contDiffAt_darbouxCoeff {ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t)) (hne : ψ₁ x y t ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 (darbouxCoeff ψ₁)) (x, y, t) :=
  (contDiffAt_partialX (contDiffAt_logField hψ₁ hne)).neg

/-- `darbouxCoeff` preserves global `C^∞` smoothness on nowhere-vanishing `ψ₁`. -/
theorem contDiff_darbouxCoeff {ψ₁ : ℝ → ℝ → ℝ → ℝ}
    (hψ₁ : ContDiff ℝ ∞ (uncurry3 ψ₁)) (hne : ∀ x y t, ψ₁ x y t ≠ 0) :
    ContDiff ℝ ∞ (uncurry3 (darbouxCoeff ψ₁)) :=
  (contDiff_partialX (contDiff_logField hψ₁ hne)).neg

/-- One-fold Darboux dressed eigenfunction `ψ[1] = (∂_x - ∂_x log ψ₁) ψ`. -/
noncomputable def oneFoldDarbouxEigen (ψ₁ ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialX ψ x y t - partialX (logField ψ₁) x y t * ψ x y t

theorem oneFoldDarbouxEigen_def (ψ₁ ψ : ℝ → ℝ → ℝ → ℝ) :
    oneFoldDarbouxEigen ψ₁ ψ =
      fun x y t ↦ partialX ψ x y t - partialX (logField ψ₁) x y t * ψ x y t := rfl

@[simp, grind =]
theorem oneFoldDarbouxEigen_apply (ψ₁ ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    oneFoldDarbouxEigen ψ₁ ψ x y t =
      partialX ψ x y t - partialX (logField ψ₁) x y t * ψ x y t := rfl

/-- Rewriting `oneFoldDarbouxEigen` in terms of `darbouxCoeff`: `ψ[1] = ψ_x + B ψ`. -/
theorem oneFoldDarbouxEigen_eq_add_darbouxCoeff (ψ₁ ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    oneFoldDarbouxEigen ψ₁ ψ x y t = partialX ψ x y t + darbouxCoeff ψ₁ x y t * ψ x y t := by
  simp only [oneFoldDarbouxEigen_apply, darbouxCoeff_apply]; ring

/-- The seed eigenfunction `ψ₁` lies in the kernel of its own one-fold Darboux operator. -/
theorem oneFoldDarbouxEigen_self_eq_zero {ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁ : DifferentiableAt ℝ (fun x' ↦ ψ₁ x' y t) x) (hne : ψ₁ x y t ≠ 0) :
    oneFoldDarbouxEigen ψ₁ ψ₁ x y t = 0 := by
  rw [oneFoldDarbouxEigen_apply, partialX_logField hψ₁ hne, div_mul_cancel₀ _ hne, sub_self]

/-- One-dimensional `x`-slice germ congruence in `ψ` for `oneFoldDarbouxEigen`. -/
theorem oneFoldDarbouxEigen_congr_sliceX {ψ₁ φ₁ φ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hφ : (fun x' ↦ φ₁ x' y t) =ᶠ[𝓝 x] (fun x' ↦ φ₂ x' y t)) :
    oneFoldDarbouxEigen ψ₁ φ₁ x y t = oneFoldDarbouxEigen ψ₁ φ₂ x y t := by
  have hφ0 : φ₁ x y t = φ₂ x y t := hφ.self_of_nhds
  rw [oneFoldDarbouxEigen_apply, oneFoldDarbouxEigen_apply, partialX_congr_slice hφ, hφ0]

/-- Vanishing of `oneFoldDarbouxEigen` when `φ` vanishes on a neighborhood along the `x`-slice. -/
theorem oneFoldDarbouxEigen_eq_zero_of_eventuallyEq_zero {ψ₁ φ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hφ : (fun x' ↦ φ x' y t) =ᶠ[𝓝 x] fun _ ↦ 0) :
    oneFoldDarbouxEigen ψ₁ φ x y t = 0 := by
  have hφ0 : φ x y t = 0 := hφ.self_of_nhds
  rw [oneFoldDarbouxEigen_apply, partialX_apply, hφ.deriv_eq, hφ0, deriv_const, mul_zero, sub_self]

/-- Three-dimensional neighborhood germ congruence for `oneFoldDarbouxEigen`. -/
theorem oneFoldDarbouxEigen_congr_nhds {ψ₁ ψ₁' ψ ψ' : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁ : uncurry3 ψ₁ =ᶠ[𝓝 (x, y, t)] uncurry3 ψ₁')
    (hψ : uncurry3 ψ =ᶠ[𝓝 (x, y, t)] uncurry3 ψ') :
    oneFoldDarbouxEigen ψ₁ ψ x y t = oneFoldDarbouxEigen ψ₁' ψ' x y t := by
  have hψ0 : ψ x y t = ψ' x y t := hψ.self_of_nhds
  rw [oneFoldDarbouxEigen_apply, oneFoldDarbouxEigen_apply, partialX_congr_nhds hψ,
    partialX_congr_nhds (eventuallyEq_logField_nhds hψ₁), hψ0]

/-- `oneFoldDarbouxEigen` preserves `C^∞` smoothness at `(x, y, t)` when `ψ₁ x y t ≠ 0`. -/
theorem contDiffAt_oneFoldDarbouxEigen {ψ₁ ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t)) (hne : ψ₁ x y t ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 (oneFoldDarbouxEigen ψ₁ ψ)) (x, y, t) :=
  (contDiffAt_partialX hψ).sub ((contDiffAt_partialX (contDiffAt_logField hψ₁ hne)).mul hψ)

/-- `oneFoldDarbouxEigen` preserves global `C^∞` smoothness when `ψ₁` is nowhere zero. -/
theorem contDiff_oneFoldDarbouxEigen {ψ₁ ψ : ℝ → ℝ → ℝ → ℝ}
    (hψ₁ : ContDiff ℝ ∞ (uncurry3 ψ₁)) (hψ : ContDiff ℝ ∞ (uncurry3 ψ))
    (hne : ∀ x y t, ψ₁ x y t ≠ 0) :
    ContDiff ℝ ∞ (uncurry3 (oneFoldDarbouxEigen ψ₁ ψ)) :=
  (contDiff_partialX hψ).sub ((contDiff_partialX (contDiff_logField hψ₁ hne)).mul hψ)

/-- First one-fold Darboux dressed potential `u[1] = u + 3 Λ(t) ∂_x² log ψ₁`. -/
noncomputable def oneFoldDarbouxU (Λ : ℝ → ℝ) (u ψ₁ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  u x y t + 3 * Λ t * partialX (partialX (logField ψ₁)) x y t

theorem oneFoldDarbouxU_def (Λ : ℝ → ℝ) (u ψ₁ : ℝ → ℝ → ℝ → ℝ) :
    oneFoldDarbouxU Λ u ψ₁ =
      fun x y t ↦ u x y t + 3 * Λ t * partialX (partialX (logField ψ₁)) x y t := rfl

@[simp, grind =]
theorem oneFoldDarbouxU_apply (Λ : ℝ → ℝ) (u ψ₁ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    oneFoldDarbouxU Λ u ψ₁ x y t =
      u x y t + 3 * Λ t * partialX (partialX (logField ψ₁)) x y t := rfl

/-- Rewriting `oneFoldDarbouxU` in terms of `darbouxCoeff`: `u[1] = u - 3 Λ(t) B_x`. -/
theorem oneFoldDarbouxU_eq_sub_darbouxCoeff (Λ : ℝ → ℝ) (u ψ₁ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    oneFoldDarbouxU Λ u ψ₁ x y t = u x y t - 3 * Λ t * partialX (darbouxCoeff ψ₁) x y t := by
  simp only [oneFoldDarbouxU_apply, darbouxCoeff_def, partialX_apply, deriv.fun_neg']
  ring

/-- Second one-fold Darboux dressed potential
`v[1] = v + u_x + 3 Λ(t) ((∂_x log ψ₁)(∂_x² log ψ₁) + ∂_x³ log ψ₁)`. -/
noncomputable def oneFoldDarbouxV (Λ : ℝ → ℝ) (u v ψ₁ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  v x y t + partialX u x y t +
    3 * Λ t * (partialX (logField ψ₁) x y t * partialX (partialX (logField ψ₁)) x y t +
      partialX (partialX (partialX (logField ψ₁))) x y t)

theorem oneFoldDarbouxV_def (Λ : ℝ → ℝ) (u v ψ₁ : ℝ → ℝ → ℝ → ℝ) :
    oneFoldDarbouxV Λ u v ψ₁ = fun x y t ↦
      v x y t + partialX u x y t +
        3 * Λ t * (partialX (logField ψ₁) x y t * partialX (partialX (logField ψ₁)) x y t +
          partialX (partialX (partialX (logField ψ₁))) x y t) := rfl

@[simp, grind =]
theorem oneFoldDarbouxV_apply (Λ : ℝ → ℝ) (u v ψ₁ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    oneFoldDarbouxV Λ u v ψ₁ x y t =
      v x y t + partialX u x y t +
        3 * Λ t * (partialX (logField ψ₁) x y t * partialX (partialX (logField ψ₁)) x y t +
          partialX (partialX (partialX (logField ψ₁))) x y t) := rfl

/-- Rewriting `oneFoldDarbouxV` in terms of `darbouxCoeff`:
`v[1] = v + u_x + 3 Λ(t) (B B_x - B_{xx})`. -/
theorem oneFoldDarbouxV_eq_darbouxCoeff (Λ : ℝ → ℝ) (u v ψ₁ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    oneFoldDarbouxV Λ u v ψ₁ x y t =
      v x y t + partialX u x y t +
        3 * Λ t * (darbouxCoeff ψ₁ x y t * partialX (darbouxCoeff ψ₁) x y t -
          partialX (partialX (darbouxCoeff ψ₁)) x y t) := by
  simp only [oneFoldDarbouxV_apply, darbouxCoeff_def, partialX_apply, deriv.fun_neg']
  ring

end OneFoldDarbouxDefs

/-! ### Gauge Normalization to Constant-Coefficient Potentials -/

section GaugeNormalization

/-- Gauge-normalized potential `(w(x, y, t) - H(t)) / Λ(t)` absorbing the time-dependent
damping and forcing functions `H(t)` and `Λ(t)`. -/
noncomputable def normPotential (H Λ : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (w x y t - H t) / Λ t

theorem normPotential_def (H Λ : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ) :
    normPotential H Λ w = fun x y t ↦ (w x y t - H t) / Λ t := rfl

@[simp, grind =]
theorem normPotential_apply (H Λ : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    normPotential H Λ w x y t = (w x y t - H t) / Λ t := rfl

@[simp]
theorem normPotential_zero_one (w : ℝ → ℝ → ℝ → ℝ) : normPotential 0 (fun _ ↦ 1) w = w := by
  ext x y t; simp [normPotential_apply]

/-- The spatially homogeneous seed field `w(x, y, t) = H(t)` has zero gauge-normalized potential. -/
theorem normPotential_seed (H Λ : ℝ → ℝ) (x y t : ℝ) :
    normPotential H Λ (fun _ _ t' ↦ H t') x y t = 0 := by
  simp [normPotential_apply]

/-- Spatial `x`-derivative of `normPotential` scales by `1 / Λ(t)` without smoothness on `H, Λ`. -/
theorem partialX_normPotential (H Λ : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialX (normPotential H Λ w) x y t = partialX w x y t / Λ t := by
  simp only [partialX_apply, normPotential_apply, deriv_div_const, deriv_sub_const]

/-- Spatial `y`-derivative of `normPotential` scales by `1 / Λ(t)` without smoothness on `H, Λ`. -/
theorem partialY_normPotential (H Λ : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialY (normPotential H Λ w) x y t = partialY w x y t / Λ t := by
  simp only [partialY_apply, normPotential_apply, deriv_div_const, deriv_sub_const]

/-- Higher iterated `x`-derivatives of `normPotential` scale by `1 / Λ(t)`. -/
theorem partialX_iterate_succ_normPotential (n : ℕ) (H Λ : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) :
    (partialX^[n + 1] (normPotential H Λ w)) x y t = (partialX^[n + 1] w) x y t / Λ t := by
  induction n generalizing x with
  | zero => exact partialX_normPotential H Λ w x y t
  | succ n ih =>
    rw [Function.iterate_succ_apply' (n := n + 1), Function.iterate_succ_apply' (n := n + 1),
      partialX_apply]
    have ih' : (fun x' ↦ (partialX^[n + 1] (normPotential H Λ w)) x' y t) =
        fun x' ↦ (partialX^[n + 1] w) x' y t / Λ t := funext fun x' ↦ ih x'
    rw [ih', deriv_div_const, partialX_apply]

/-- Gauge normalization of the spatial Lax operator `laxL` to `(H, Λ) = (0, 1)`. -/
theorem laxL_eq_normPotential (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxL H Λ u v ψ x y t =
      laxL 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψ x y t := by
  simp [laxL_apply, normPotential_apply]

/-- Gauge normalization of the temporal Lax operator `laxM` to `(H, Λ) = (0, 1)`. -/
theorem laxM_eq_normPotential (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxM H Λ u v ψ x y t =
      laxM 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψ x y t := by
  simp only [laxM_apply, normPotential_apply, Pi.zero_apply, sub_zero, div_one, mul_zero, ← add_div]
  ring_nf

/-- Gauge normalization of `laxYResidual` to `(H, Λ) = (0, 1)`. -/
theorem laxYResidual_eq_normPotential (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxYResidual H Λ u v ψ x y t =
      laxYResidual 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψ x y t := by
  rw [laxYResidual_apply, laxYResidual_apply, laxL_eq_normPotential]

/-- Gauge normalization of `laxTResidual` to `(H, Λ) = (0, 1)`. -/
theorem laxTResidual_eq_normPotential (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxTResidual H Λ u v ψ x y t =
      laxTResidual 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψ x y t := by
  rw [laxTResidual_apply, laxTResidual_apply, laxM_eq_normPotential]

/-- Gauge normalization of `zeroCurvatureOp` to `(H, Λ) = (0, 1)`. -/
theorem zeroCurvatureOp_eq_normPotential (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    zeroCurvatureOp H Λ u v ψ x y t =
      zeroCurvatureOp 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψ x y t := by
  have hL : laxL H Λ u v = laxL 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) := by
    ext ψ' x' y' t'; exact laxL_eq_normPotential H Λ u v ψ' x' y' t'
  have hM : laxM H Λ u v = laxM 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) := by
    ext ψ' x' y' t'; exact laxM_eq_normPotential H Λ u v ψ' x' y' t'
  simp only [zeroCurvatureOp_apply, hL, hM]

/-- Any pointwise Lax pair solution for `(H, Λ, u, v)` is a Lax pair solution for
`(0, 1, normPotential H Λ u, normPotential H Λ v)`. -/
theorem IsLaxPairSolutionAt.to_normPotential {H Λ : ℝ → ℝ} {u v ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : IsLaxPairSolutionAt H Λ u v ψ x y t) :
    IsLaxPairSolutionAt 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψ x y t := by
  rcases h with ⟨_, hx, hy, ht, hL, hM⟩
  exact ⟨one_ne_zero, hx, hy, ht, laxL_eq_normPotential H Λ u v ψ x y t ▸ hL,
    laxM_eq_normPotential H Λ u v ψ x y t ▸ hM⟩

/-- Pointwise equivalence between `IsLaxPairSolutionAt` for `(H, Λ, u, v)` and for
`(0, 1, normPotential H Λ u, normPotential H Λ v)` when `Λ(t) ≠ 0`. -/
theorem isLaxPairSolutionAt_iff_normPotential {H Λ : ℝ → ℝ} {u v ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hΛ0 : Λ t ≠ 0) :
    IsLaxPairSolutionAt H Λ u v ψ x y t ↔
      IsLaxPairSolutionAt 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψ x y t := by
  simp only [isLaxPairSolutionAt_iff, laxL_eq_normPotential H Λ u v,
    laxM_eq_normPotential H Λ u v]
  exact and_congr_left' (iff_of_true hΛ0 one_ne_zero)

/-- Global equivalence between `IsLaxPairSolution` for `(H, Λ, u, v)` and for
`(0, 1, normPotential H Λ u, normPotential H Λ v)` when `Λ` is nowhere zero. -/
theorem isLaxPairSolution_iff_normPotential {H Λ : ℝ → ℝ} {u v ψ : ℝ → ℝ → ℝ → ℝ}
    (hΛ0 : ∀ t, Λ t ≠ 0) :
    IsLaxPairSolution H Λ u v ψ ↔
      IsLaxPairSolution 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψ :=
  forall₃_congr fun _ _ t ↦ isLaxPairSolutionAt_iff_normPotential (hΛ0 t)

/-- `normPotential` commutes with `oneFoldDarbouxU` whenever `Λ(t) ≠ 0`. -/
theorem normPotential_oneFoldDarbouxU {H Λ : ℝ → ℝ} {u ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hΛ0 : Λ t ≠ 0) :
    normPotential H Λ (oneFoldDarbouxU Λ u ψ₁) x y t =
      oneFoldDarbouxU (fun _ ↦ 1) (normPotential H Λ u) ψ₁ x y t := by
  simp only [normPotential_apply, oneFoldDarbouxU_apply]; field_simp [hΛ0]; ring

/-- `normPotential` commutes with `oneFoldDarbouxV` whenever `Λ(t) ≠ 0`. -/
theorem normPotential_oneFoldDarbouxV {H Λ : ℝ → ℝ} {u v ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hΛ0 : Λ t ≠ 0) :
    normPotential H Λ (oneFoldDarbouxV Λ u v ψ₁) x y t =
      oneFoldDarbouxV (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψ₁ x y t := by
  simp only [normPotential_apply, oneFoldDarbouxV_apply, partialX_normPotential]
  field_simp [hΛ0]; ring

/-- Smoothness at `(x, y, t)` of `oneFoldDarbouxU` for constant scaling `Λ ≡ c`. -/
theorem contDiffAt_oneFoldDarbouxU_const {u ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (c : ℝ)
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t)) (hne : ψ₁ x y t ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 (oneFoldDarbouxU (fun _ ↦ c) u ψ₁)) (x, y, t) :=
  hu.add (contDiffAt_const.mul (contDiffAt_partialX_iterate 2 (contDiffAt_logField hψ₁ hne)))

/-- Smoothness at `(x, y, t)` of `oneFoldDarbouxV` for constant scaling `Λ ≡ c`. -/
theorem contDiffAt_oneFoldDarbouxV_const {u v ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (c : ℝ)
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t)) (hv : ContDiffAt ℝ ∞ (uncurry3 v) (x, y, t))
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t)) (hne : ψ₁ x y t ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 (oneFoldDarbouxV (fun _ ↦ c) u v ψ₁)) (x, y, t) := by
  have hlog := contDiffAt_logField hψ₁ hne
  exact (hv.add (contDiffAt_partialX hu)).add
    (contDiffAt_const.mul (((contDiffAt_partialX hlog).mul
      (contDiffAt_partialX_iterate 2 hlog)).add (contDiffAt_partialX_iterate 3 hlog)))

/-- Smoothness at `(x, y, t)` of `normPotential H Λ (oneFoldDarbouxU Λ u ψ₁)` without requiring
higher derivatives of `H` or `Λ` (only continuity of `Λ` at `t` and `Λ(t) ≠ 0`). -/
theorem contDiffAt_normPotential_oneFoldDarbouxU {H Λ : ℝ → ℝ} {u ψ₁ : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (hΛ : ContinuousAt Λ t) (hΛ0 : Λ t ≠ 0)
    (hU : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ u)) (x, y, t))
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t)) (hne : ψ₁ x y t ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ (oneFoldDarbouxU Λ u ψ₁))) (x, y, t) := by
  refine (contDiffAt_oneFoldDarbouxU_const 1 hU hψ₁ hne).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_snd.snd :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (x, y, t)).eventually
      (hΛ.tendsto.eventually_ne hΛ0)] with p hp
  exact normPotential_oneFoldDarbouxU hp

/-- Smoothness at `(x, y, t)` of `normPotential H Λ (oneFoldDarbouxV Λ u v ψ₁)` without requiring
higher derivatives of `H` or `Λ` (only continuity of `Λ` at `t` and `Λ(t) ≠ 0`). -/
theorem contDiffAt_normPotential_oneFoldDarbouxV {H Λ : ℝ → ℝ} {u v ψ₁ : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (hΛ : ContinuousAt Λ t) (hΛ0 : Λ t ≠ 0)
    (hU : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ u)) (x, y, t))
    (hV : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ v)) (x, y, t))
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t)) (hne : ψ₁ x y t ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ (oneFoldDarbouxV Λ u v ψ₁))) (x, y, t) := by
  refine (contDiffAt_oneFoldDarbouxV_const 1 hU hV hψ₁ hne).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_snd.snd :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (x, y, t)).eventually
      (hΛ.tendsto.eventually_ne hΛ0)] with p hp
  exact normPotential_oneFoldDarbouxV hp

/-- Global smoothness of `normPotential H Λ (oneFoldDarbouxU Λ u ψ₁)` when `Λ` is nowhere zero. -/
theorem contDiff_normPotential_oneFoldDarbouxU {H Λ : ℝ → ℝ} {u ψ₁ : ℝ → ℝ → ℝ → ℝ}
    (hΛ0 : ∀ t, Λ t ≠ 0) (hU : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ u)))
    (hψ₁ : ContDiff ℝ ∞ (uncurry3 ψ₁)) (hne : ∀ x y t, ψ₁ x y t ≠ 0) :
    ContDiff ℝ ∞ (uncurry3 (normPotential H Λ (oneFoldDarbouxU Λ u ψ₁))) := by
  have heq : normPotential H Λ (oneFoldDarbouxU Λ u ψ₁) =
      oneFoldDarbouxU (fun _ ↦ 1) (normPotential H Λ u) ψ₁ := by
    ext x y t; exact normPotential_oneFoldDarbouxU (hΛ0 t)
  rw [heq]
  exact contDiff_iff_contDiffAt.mpr fun ⟨x, y, t⟩ ↦
    contDiffAt_oneFoldDarbouxU_const 1 hU.contDiffAt hψ₁.contDiffAt (hne x y t)

/-- Global smoothness of `normPotential H Λ (oneFoldDarbouxV Λ u v ψ₁)` when `Λ` is nowhere
zero. -/
theorem contDiff_normPotential_oneFoldDarbouxV {H Λ : ℝ → ℝ} {u v ψ₁ : ℝ → ℝ → ℝ → ℝ}
    (hΛ0 : ∀ t, Λ t ≠ 0) (hU : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ u)))
    (hV : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ v)))
    (hψ₁ : ContDiff ℝ ∞ (uncurry3 ψ₁)) (hne : ∀ x y t, ψ₁ x y t ≠ 0) :
    ContDiff ℝ ∞ (uncurry3 (normPotential H Λ (oneFoldDarbouxV Λ u v ψ₁))) := by
  have heq : normPotential H Λ (oneFoldDarbouxV Λ u v ψ₁) =
      oneFoldDarbouxV (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψ₁ := by
    ext x y t; exact normPotential_oneFoldDarbouxV (hΛ0 t)
  rw [heq]
  exact contDiff_iff_contDiffAt.mpr fun ⟨x, y, t⟩ ↦
    contDiffAt_oneFoldDarbouxV_const 1 hU.contDiffAt hV.contDiffAt hψ₁.contDiffAt (hne x y t)

private lemma partialT_eq_of_normPotential {H Λ : ℝ → ℝ} {w : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) (hΛ0 : Λ t ≠ 0)
    (hWt : DifferentiableAt ℝ (fun t' ↦ normPotential H Λ w x y t') t) :
    DifferentiableAt ℝ (fun t' ↦ w x y t') t ∧
      partialT w x y t =
        deriv Λ t * normPotential H Λ w x y t +
          Λ t * partialT (normPotential H Λ w) x y t + deriv H t := by
  have hev : (fun t' ↦ w x y t') =ᶠ[𝓝 t]
      fun t' ↦ Λ t' * normPotential H Λ w x y t' + H t' := by
    filter_upwards [hΛ.continuousAt.tendsto.eventually_ne hΛ0] with t' ht'
    simp only [normPotential_apply]; field_simp [ht']; ring
  have hd : HasDerivAt (fun t' ↦ Λ t' * normPotential H Λ w x y t' + H t')
      (deriv Λ t * normPotential H Λ w x y t +
        Λ t * partialT (normPotential H Λ w) x y t + deriv H t) t :=
    (hΛ.hasDerivAt.fun_mul hWt.hasDerivAt).fun_add hH.hasDerivAt
  exact ⟨hd.differentiableAt.congr_of_eventuallyEq hev,
    by rw [partialT_apply, hev.deriv_eq, hd.deriv]⟩

/-- Scaling of the first DFCB residual under gauge normalization `U = (u - H)/Λ`,
`V = (v - H)/Λ`. -/
theorem dfcbEq1Residual_eq_normPotential {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) (hΛ0 : Λ t ≠ 0)
    (hUt : DifferentiableAt ℝ (fun t' ↦ normPotential H Λ u x y t') t) :
    dfcbEq1Residual H Λ u v x y t =
      Λ t * dfcbEq1Residual 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) x y t := by
  have hu0 : u x y t = Λ t * normPotential H Λ u x y t + H t := by
    simp only [normPotential_apply]; field_simp [hΛ0]; ring
  have huxx := partialX_iterate_succ_normPotential 1 H Λ u x y t
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at huxx
  rw [dfcbEq1Residual_apply, dfcbEq1Residual_apply,
    (partialT_eq_of_normPotential hH hΛ hΛ0 hUt).2, partialY_normPotential, huxx,
    partialX_normPotential, hu0]
  simp only [coeffS_apply, coeffT_apply, Pi.zero_apply, deriv_const, deriv_zero, zero_div,
    zero_mul, sub_zero]
  field_simp [hΛ0]; ring

/-- Scaling of the second DFCB residual under gauge normalization `U = (u - H)/Λ`,
`V = (v - H)/Λ`. -/
theorem dfcbEq2Residual_eq_normPotential {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) (hΛ0 : Λ t ≠ 0)
    (hVt : DifferentiableAt ℝ (fun t' ↦ normPotential H Λ v x y t') t) :
    dfcbEq2Residual H Λ u v x y t =
      Λ t * dfcbEq2Residual 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) x y t := by
  have hu0 : u x y t = Λ t * normPotential H Λ u x y t + H t := by
    simp only [normPotential_apply]; field_simp [hΛ0]; ring
  have hv0 : v x y t = Λ t * normPotential H Λ v x y t + H t := by
    simp only [normPotential_apply]; field_simp [hΛ0]; ring
  have huxxx := partialX_iterate_succ_normPotential 2 H Λ u x y t
  have hvxx := partialX_iterate_succ_normPotential 1 H Λ v x y t
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at huxxx hvxx
  rw [dfcbEq2Residual_apply, dfcbEq2Residual_apply,
    (partialT_eq_of_normPotential hH hΛ hΛ0 hVt).2, partialY_normPotential,
    partialY_normPotential, huxxx, partialX_normPotential, hvxx, hu0, hv0]
  simp only [coeffP_apply, coeffR_apply, coeffS_apply, coeffT_apply, Pi.zero_apply, deriv_const,
    deriv_zero, neg_zero, div_one, one_mul, zero_mul, add_zero, sub_zero]
  field_simp [hΛ0]; ring

/-- Combined DFCB residual scaling for smooth gauge-normalized potentials `(U, V)`. -/
theorem dfcbResiduals_of_normPotential {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) (hΛ0 : Λ t ≠ 0)
    (hU : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ u)) (x, y, t))
    (hV : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ v)) (x, y, t)) :
    dfcbEq1Residual H Λ u v x y t =
      Λ t * dfcbEq1Residual 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) x y t ∧
    dfcbEq2Residual H Λ u v x y t =
      Λ t * dfcbEq2Residual 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) x y t :=
  ⟨dfcbEq1Residual_eq_normPotential hH hΛ hΛ0 (differentiableAt_sliceT hU),
    dfcbEq2Residual_eq_normPotential hH hΛ hΛ0 (differentiableAt_sliceT hV)⟩

/-- **Pointwise DFCB gauge equivalence**: for differentiable `H, Λ` at `t` with `Λ(t) ≠ 0`,
`(u, v)` solves the DFCB system at `(x, y, t)` if and only if the normalized pair
`((u - H)/Λ, (v - H)/Λ)` solves the constant-coefficient `(0, 1)` DFCB system at `(x, y, t)`. -/
theorem isDfcbSolutionAt_iff_normPotential {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) (hΛ0 : Λ t ≠ 0) :
    IsDfcbSolutionAt H Λ u v x y t ↔
      IsDfcbSolutionAt 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) x y t := by
  let U := normPotential H Λ u; let V := normPotential H Λ v
  have hrecY (w : ℝ → ℝ → ℝ → ℝ) : (fun y' ↦ w x y' t) =
      fun y' ↦ Λ t * normPotential H Λ w x y' t + H t := by
    ext y'; simp only [normPotential_apply]; field_simp [hΛ0]; ring
  have hrecX (w : ℝ → ℝ → ℝ → ℝ) : (fun x' ↦ w x' y t) =
      fun x' ↦ Λ t * normPotential H Λ w x' y t + H t := by
    ext x'; simp only [normPotential_apply]; field_simp [hΛ0]; ring
  constructor
  · rintro ⟨_, _, _, hut, huy, hux, hvt, hvy, hvx, hres1, hres2⟩
    have hUt : DifferentiableAt ℝ (fun t' ↦ U x y t') t := (hut.sub hH).div hΛ hΛ0
    have hVt : DifferentiableAt ℝ (fun t' ↦ V x y t') t := (hvt.sub hH).div hΛ hΛ0
    rw [dfcbEq1Residual_eq_normPotential hH hΛ hΛ0 hUt, mul_eq_zero, or_iff_right hΛ0] at hres1
    rw [dfcbEq2Residual_eq_normPotential hH hΛ hΛ0 hVt, mul_eq_zero, or_iff_right hΛ0] at hres2
    exact ⟨one_ne_zero, differentiableAt_const _, differentiableAt_const _, hUt,
      (huy.sub (differentiableAt_const _)).div_const _, (hux.sub contDiffAt_const).div_const _,
      hVt, (hvy.sub (differentiableAt_const _)).div_const _,
      (hvx.sub contDiffAt_const).div_const _, hres1, hres2⟩
  · rintro ⟨_, _, _, hUt, hUy, hUx, hVt, hVy, hVx, hres1, hres2⟩
    refine ⟨hΛ0, hH, hΛ, (partialT_eq_of_normPotential hH hΛ hΛ0 hUt).1,
      by rw [hrecY u]; exact (hUy.const_mul _).add (differentiableAt_const _),
      by rw [hrecX u]; exact (contDiffAt_const.mul hUx).add contDiffAt_const,
      (partialT_eq_of_normPotential hH hΛ hΛ0 hVt).1,
      by rw [hrecY v]; exact (hVy.const_mul _).add (differentiableAt_const _),
      by rw [hrecX v]; exact (contDiffAt_const.mul hVx).add contDiffAt_const, ?_, ?_⟩
    · rw [dfcbEq1Residual_eq_normPotential hH hΛ hΛ0 hUt, hres1, mul_zero]
    · rw [dfcbEq2Residual_eq_normPotential hH hΛ hΛ0 hVt, hres2, mul_zero]

/-- **Global DFCB gauge equivalence**: for differentiable `H, Λ` with nowhere-vanishing `Λ`,
`(u, v)` is a global DFCB solution if and only if `((u - H)/Λ, (v - H)/Λ)` solves the `(0, 1)`
DFCB system globally. -/
theorem isDfcbSolution_iff_normPotential {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    (hH : Differentiable ℝ H) (hΛ : Differentiable ℝ Λ) (hΛ0 : ∀ t, Λ t ≠ 0) :
    IsDfcbSolution H Λ u v ↔
      IsDfcbSolution 0 (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) :=
  forall₃_congr fun _ _ t ↦ isDfcbSolutionAt_iff_normPotential (hH t) (hΛ t) (hΛ0 t)

end GaugeNormalization

/-! ### Operator Intertwining, Lax Pair Covariance, and DFCB Invariance -/

section OneFoldDarbouxCovariance

/-- One-dimensional product Leibniz rule up to third order. -/
private lemma deriv_three_mul {b f : ℝ → ℝ} {x : ℝ}
    (hb : ContDiffAt ℝ 3 b x) (hf : ContDiffAt ℝ 3 f x) :
    deriv (fun z ↦ b z * f z) x = deriv b x * f x + b x * deriv f x ∧
      deriv (deriv fun z ↦ b z * f z) x =
        deriv (deriv b) x * f x + 2 * deriv b x * deriv f x + b x * deriv (deriv f) x ∧
      deriv (deriv (deriv fun z ↦ b z * f z)) x =
        deriv (deriv (deriv b)) x * f x + 3 * deriv (deriv b) x * deriv f x +
          3 * deriv b x * deriv (deriv f) x + b x * deriv (deriv (deriv f)) x := by
  have hb1 := hb.derivWithin (m := 2) (by norm_num)
  have hb2 := hb1.derivWithin (m := 1) (by norm_num)
  have hf1 := hf.derivWithin (m := 2) (by norm_num)
  have hf2 := hf1.derivWithin (m := 1) (by norm_num)
  have h1 : deriv (fun z ↦ b z * f z) =ᶠ[𝓝 x] fun z ↦ deriv b z * f z + b z * deriv f z := by
    filter_upwards [hb.eventually (by simp), hf.eventually (by simp)] with z hbz hfz
    exact ((hbz.differentiableAt (by simp)).hasDerivAt.fun_mul
      (hfz.differentiableAt (by simp)).hasDerivAt).deriv
  have h2 : deriv (deriv fun z ↦ b z * f z) =ᶠ[𝓝 x]
      fun z ↦ (deriv (deriv b) z * f z + deriv b z * deriv f z) +
        (deriv b z * deriv f z + b z * deriv (deriv f) z) := by
    refine h1.deriv.trans ?_
    filter_upwards [hb.eventually (by simp), hb1.eventually (by simp),
      hf.eventually (by simp), hf1.eventually (by simp)] with z hbz hb1z hfz hf1z
    exact (((hb1z.differentiableAt (by simp)).hasDerivAt.fun_mul
      (hfz.differentiableAt (by simp)).hasDerivAt).fun_add
        ((hbz.differentiableAt (by simp)).hasDerivAt.fun_mul
          (hf1z.differentiableAt (by simp)).hasDerivAt)).deriv
  have h3 : deriv (deriv (deriv fun z ↦ b z * f z)) x =
      ((deriv (deriv (deriv b)) x * f x + deriv (deriv b) x * deriv f x) +
        (deriv (deriv b) x * deriv f x + deriv b x * deriv (deriv f) x)) +
      ((deriv (deriv b) x * deriv f x + deriv b x * deriv (deriv f) x) +
        (deriv b x * deriv (deriv f) x + b x * deriv (deriv (deriv f)) x)) := by
    rw [h2.deriv_eq]
    have hdb := (hb.differentiableAt (by simp)).hasDerivAt
    have hdb1 := (hb1.differentiableAt (by simp)).hasDerivAt
    have hdb2 := (hb2.differentiableAt one_ne_zero).hasDerivAt
    have hdf := (hf.differentiableAt (by simp)).hasDerivAt
    have hdf1 := (hf1.differentiableAt (by simp)).hasDerivAt
    have hdf2 := (hf2.differentiableAt one_ne_zero).hasDerivAt
    exact (((hdb2.fun_mul hdf).fun_add (hdb1.fun_mul hdf1)).fun_add
      ((hdb1.fun_mul hdf1).fun_add (hdb.fun_mul hdf2))).deriv
  exact ⟨h1.self_of_nhds, by linear_combination h2.self_of_nhds, by linear_combination h3⟩

private lemma deriv_three_add_local {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    deriv (fun z ↦ f z + g z) x = deriv f x + deriv g x ∧
      deriv (deriv fun z ↦ f z + g z) x = deriv (deriv f) x + deriv (deriv g) x ∧
      deriv (deriv (deriv fun z ↦ f z + g z)) x =
        deriv (deriv (deriv f)) x + deriv (deriv (deriv g)) x := by
  have h1 : deriv (fun z ↦ f z + g z) =ᶠ[𝓝 x] fun z ↦ deriv f z + deriv g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hz1 hz2
    exact ((hz1.differentiableAt (by simp)).hasDerivAt.fun_add
      (hz2.differentiableAt (by simp)).hasDerivAt).deriv
  have hf1 := hf.derivWithin (m := 2) (by norm_num)
  have hg1 := hg.derivWithin (m := 2) (by norm_num)
  have h2 : deriv (deriv fun z ↦ f z + g z) =ᶠ[𝓝 x]
      fun z ↦ deriv (deriv f) z + deriv (deriv g) z := by
    refine h1.deriv.trans ?_
    filter_upwards [hf1.eventually (by simp), hg1.eventually (by simp)] with z hz1 hz2
    exact ((hz1.differentiableAt (by simp)).hasDerivAt.fun_add
      (hz2.differentiableAt (by simp)).hasDerivAt).deriv
  have hf2 := hf1.derivWithin (m := 1) (by norm_num)
  have hg2 := hg1.derivWithin (m := 1) (by norm_num)
  refine ⟨h1.self_of_nhds, h2.self_of_nhds, ?_⟩
  rw [h2.deriv_eq]
  exact ((hf2.differentiableAt one_ne_zero).hasDerivAt.fun_add
    (hg2.differentiableAt one_ne_zero).hasDerivAt).deriv

private lemma deriv_three_darboux_oneDim {b f : ℝ → ℝ} {x : ℝ}
    (hb : ContDiffAt ℝ 3 b x) (hf : ContDiffAt ℝ 4 f x) :
    let g : ℝ → ℝ := fun z ↦ deriv f z + b z * f z
    deriv g x = deriv (deriv f) x + deriv b x * f x + b x * deriv f x ∧
      deriv (deriv g) x =
        deriv (deriv (deriv f)) x + deriv (deriv b) x * f x +
          2 * deriv b x * deriv f x + b x * deriv (deriv f) x ∧
      deriv (deriv (deriv g)) x =
        deriv (deriv (deriv (deriv f))) x + deriv (deriv (deriv b)) x * f x +
          3 * deriv (deriv b) x * deriv f x + 3 * deriv b x * deriv (deriv f) x +
          b x * deriv (deriv (deriv f)) x := by
  intro g
  obtain ⟨hm1, hm2, hm3⟩ := deriv_three_mul hb (hf.of_le (by norm_num))
  obtain ⟨ha1, ha2, ha3⟩ := deriv_three_add_local (hf.derivWithin (by norm_num))
    (hb.mul (hf.of_le (by norm_num)))
  exact ⟨by linear_combination ha1 + hm1, by linear_combination ha2 + hm2,
    by linear_combination ha3 + hm3⟩

private lemma contDiffAt_fderiv_apply_nat {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (w : ℝ × ℝ × ℝ) (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ k (fun p ↦ fderiv ℝ (uncurry3 f) p w) (x, y, t) :=
  (ContinuousLinearMap.apply ℝ ℝ w).contDiff.contDiffAt.comp (x, y, t)
    (hf.fderiv_right (by norm_cast))

private lemma eventuallyEq_partial_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 1 (uncurry3 f) (x, y, t)) :
    (uncurry3 (partialX f) =ᶠ[𝓝 (x, y, t)] fun p ↦ fderiv ℝ (uncurry3 f) p (1, 0, 0)) ∧
    (uncurry3 (partialY f) =ᶠ[𝓝 (x, y, t)] fun p ↦ fderiv ℝ (uncurry3 f) p (0, 1, 0)) ∧
    (uncurry3 (partialT f) =ᶠ[𝓝 (x, y, t)] fun p ↦ fderiv ℝ (uncurry3 f) p (0, 0, 1)) := by
  have hev := hf.eventually (by simp)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hev] with ⟨x', y', t'⟩ hq
    exact ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x'
      (HasDerivAt.prodMk (hasDerivAt_id' x') (hasDerivAt_const x' (y', t')))).deriv
  · filter_upwards [hev] with ⟨x', y', t'⟩ hq
    exact ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt y'
      (HasDerivAt.prodMk (hasDerivAt_const y' x')
        (HasDerivAt.prodMk (hasDerivAt_id' y') (hasDerivAt_const y' t')))).deriv
  · filter_upwards [hev] with ⟨x', y', t'⟩ hq
    exact ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t'
      (HasDerivAt.prodMk (hasDerivAt_const t' x')
        (HasDerivAt.prodMk (hasDerivAt_const t' y') (hasDerivAt_id' t')))).deriv

private lemma contDiffAt_partialX_of_nat {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ k (uncurry3 (partialX f)) (x, y, t) :=
  (contDiffAt_fderiv_apply_nat (1, 0, 0) hf).congr_of_eventuallyEq
    (eventuallyEq_partial_fderiv (hf.of_le (by norm_cast; omega))).1

private lemma contDiffAt_partialY_of_nat {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ k (uncurry3 (partialY f)) (x, y, t) :=
  (contDiffAt_fderiv_apply_nat (0, 1, 0) hf).congr_of_eventuallyEq
    (eventuallyEq_partial_fderiv (hf.of_le (by norm_cast; omega))).2.1

private lemma contDiffAt_partialT_of_nat {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ k (uncurry3 (partialT f)) (x, y, t) :=
  (contDiffAt_fderiv_apply_nat (0, 0, 1) hf).congr_of_eventuallyEq
    (eventuallyEq_partial_fderiv (hf.of_le (by norm_cast; omega))).2.2

private lemma hasFDerivAt_dirDeriv_two {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (w : ℝ × ℝ × ℝ)
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    HasFDerivAt (fun p ↦ fderiv ℝ (uncurry3 f) p w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t)))
      (x, y, t) :=
  (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (x, y, t)
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private lemma partialX_partialY_comm_of_two {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialX (partialY f) x y t = partialY (partialX f) x y t := by
  obtain ⟨hevX, hevY, _⟩ := eventuallyEq_partial_fderiv (hf.of_le (by norm_num))
  rw [partialX_congr_nhds (g := fun x' y' t' ↦ fderiv ℝ (uncurry3 f) (x', y', t') (0, 1, 0)) hevY,
    partialY_congr_nhds (g := fun x' y' t' ↦ fderiv ℝ (uncurry3 f) (x', y', t') (1, 0, 0)) hevX,
    partialX_apply, partialY_apply]
  exact (((hasFDerivAt_dirDeriv_two (0, 1, 0) hf).comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x (y, t)))).deriv.trans
      ((hf.isSymmSndFDerivAt (by simp)).eq (1, 0, 0) (0, 1, 0))).trans
    ((hasFDerivAt_dirDeriv_two (1, 0, 0) hf).comp_hasDerivAt y
      (HasDerivAt.prodMk (hasDerivAt_const y x)
        (HasDerivAt.prodMk (hasDerivAt_id' y) (hasDerivAt_const y t)))).deriv.symm

private lemma partialX_partialT_comm_of_two {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialX (partialT f) x y t = partialT (partialX f) x y t := by
  obtain ⟨hevX, _, hevT⟩ := eventuallyEq_partial_fderiv (hf.of_le (by norm_num))
  rw [partialX_congr_nhds (g := fun x' y' t' ↦ fderiv ℝ (uncurry3 f) (x', y', t') (0, 0, 1)) hevT,
    partialT_congr_nhds (g := fun x' y' t' ↦ fderiv ℝ (uncurry3 f) (x', y', t') (1, 0, 0)) hevX,
    partialX_apply, partialT_apply]
  exact (((hasFDerivAt_dirDeriv_two (0, 0, 1) hf).comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x (y, t)))).deriv.trans
      ((hf.isSymmSndFDerivAt (by simp)).eq (1, 0, 0) (0, 0, 1))).trans
    ((hasFDerivAt_dirDeriv_two (1, 0, 0) hf).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t x)
        (HasDerivAt.prodMk (hasDerivAt_const t y) (hasDerivAt_id' t)))).deriv.symm

/-- Logarithmic `x`-derivative relations `ψ_{1,x}`, `ψ_{1,xx}`, and `ψ_{1,xxx}` in terms of
`B = darbouxCoeff ψ₁` under `C³` `x`-slice regularity. -/
private lemma jet_psi1_eq_darbouxCoeff {ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁ : ContDiffAt ℝ 3 (fun z ↦ ψ₁ z y t) x) (hψ₁_ne : ψ₁ x y t ≠ 0) :
    partialX ψ₁ x y t = -darbouxCoeff ψ₁ x y t * ψ₁ x y t ∧
      partialX (partialX ψ₁) x y t =
        (-partialX (darbouxCoeff ψ₁) x y t + (darbouxCoeff ψ₁ x y t) ^ 2) * ψ₁ x y t ∧
      partialX (partialX (partialX ψ₁)) x y t =
        (-partialX (partialX (darbouxCoeff ψ₁)) x y t +
          3 * darbouxCoeff ψ₁ x y t * partialX (darbouxCoeff ψ₁) x y t -
          (darbouxCoeff ψ₁ x y t) ^ 3) * ψ₁ x y t := by
  have hlog : ContDiffAt ℝ 3 (fun z ↦ logField ψ₁ z y t) x := hψ₁.log hψ₁_ne
  have hB : ContDiffAt ℝ 2 (fun z ↦ darbouxCoeff ψ₁ z y t) x :=
    (hlog.derivWithin (by norm_num)).neg
  have hBx : ContDiffAt ℝ 1 (fun z ↦ partialX (darbouxCoeff ψ₁) z y t) x :=
    hB.derivWithin (by norm_num)
  have h1_ev : (fun z ↦ partialX ψ₁ z y t) =ᶠ[𝓝 x]
      fun z ↦ -darbouxCoeff ψ₁ z y t * ψ₁ z y t := by
    filter_upwards [hψ₁.eventually (by simp),
      hψ₁.continuousAt.tendsto.eventually_ne hψ₁_ne] with z hz hzne
    rw [darbouxCoeff_eq_neg_div (hz.differentiableAt (by simp)) hzne]; field_simp [hzne]
  have h2_ev : (fun z ↦ partialX (partialX ψ₁) z y t) =ᶠ[𝓝 x]
      fun z ↦ (-partialX (darbouxCoeff ψ₁) z y t + (darbouxCoeff ψ₁ z y t) ^ 2) * ψ₁ z y t := by
    filter_upwards [h1_ev.deriv, h1_ev, hψ₁.eventually (by simp),
      hB.eventually (by simp)] with z hdz h1z hψz hBz
    have hdB := (hBz.differentiableAt (by simp)).hasDerivAt
    have hdψ := (hψz.differentiableAt (by simp)).hasDerivAt
    rw [partialX_apply, hdz, (hdB.fun_neg.fun_mul hdψ).deriv, ← partialX_apply,
      ← partialX_apply, h1z]
    ring
  have h3 : partialX (partialX (partialX ψ₁)) x y t =
      (-partialX (partialX (darbouxCoeff ψ₁)) x y t +
        3 * darbouxCoeff ψ₁ x y t * partialX (darbouxCoeff ψ₁) x y t -
        (darbouxCoeff ψ₁ x y t) ^ 3) * ψ₁ x y t := by
    have hdB := (hB.differentiableAt (by simp)).hasDerivAt
    have hdBx := (hBx.differentiableAt one_ne_zero).hasDerivAt
    have hdψ := (hψ₁.differentiableAt (by simp)).hasDerivAt
    rw [partialX_apply, h2_ev.deriv_eq, ((hdBx.fun_neg.fun_add (hdB.fun_pow 2)).fun_mul hdψ).deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ← partialX_apply, h1_ev.self_of_nhds]
    ring
  exact ⟨h1_ev.self_of_nhds, h2_ev.self_of_nhds, h3⟩

/-- Evolution identities for `partialY (darbouxCoeff ψ₁)` and `partialT (darbouxCoeff ψ₁)` along a
Lax pair solution `ψ₁` under `C⁴` regularity at `(x, y, t)`. -/
private lemma partialY_and_partialT_darbouxCoeff_four {H Λ : ℝ → ℝ} {u v ψ₁ : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (hu : DifferentiableAt ℝ (fun x' ↦ u x' y t) x)
    (hv : DifferentiableAt ℝ (fun x' ↦ v x' y t) x)
    (hψ₁ : ContDiffAt ℝ 4 (uncurry3 ψ₁) (x, y, t)) (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hlax₁ : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt H Λ u v ψ₁ x' y t) :
    let B := darbouxCoeff ψ₁
    let a : ℝ → ℝ := fun x' ↦ (u x' y t - H t) / Λ t
    let b : ℝ → ℝ := fun x' ↦ (v x' y t - H t) / Λ t
    partialY B x y t =
      partialX (partialX (partialX B)) x y t - 3 * (partialX B x y t) ^ 2 -
        3 * B x y t * partialX (partialX B) x y t + 3 * (B x y t) ^ 2 * partialX B x y t +
        deriv a x * B x y t + a x * partialX B x y t - deriv b x ∧
    partialT B x y t =
      2 * partialY B x y t +
        (3 / 2 : ℝ) * (partialX (partialX B) x y t - 2 * B x y t * partialX B x y t) -
        deriv a x := by
  intro B a b
  have hlog : ContDiffAt ℝ 4 (uncurry3 (logField ψ₁)) (x, y, t) :=
    contDiffAt_logField hψ₁ hψ₁_ne
  have hB : ContDiffAt ℝ 3 (uncurry3 B) (x, y, t) := (contDiffAt_partialX_of_nat hlog).neg
  have hBx : ContDiffAt ℝ 2 (uncurry3 (partialX B)) (x, y, t) := contDiffAt_partialX_of_nat hB
  have hBxx : ContDiffAt ℝ 1 (uncurry3 (partialX (partialX B))) (x, y, t) :=
    contDiffAt_partialX_of_nat hBx
  have ha : HasDerivAt a (deriv a x) x :=
    ((hu.fun_sub (differentiableAt_const (H t))).div_const (Λ t)).hasDerivAt
  have hb : HasDerivAt b (deriv b x) x :=
    ((hv.fun_sub (differentiableAt_const (H t))).div_const (Λ t)).hasDerivAt
  have hnhds : ∀ᶠ x' in 𝓝 x,
      ContDiffAt ℝ 4 (uncurry3 ψ₁) (x', y, t) ∧ ψ₁ x' y t ≠ 0 := by
    have hc : ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually (hψ₁.eventually (by simp)),
      (contDiffAt_sliceX hψ₁).continuousAt.tendsto.eventually_ne hψ₁_ne] with x' h1 h2
    exact ⟨h1, h2⟩
  have hLy_ev : (fun x' ↦ partialY (logField ψ₁) x' y t) =ᶠ[𝓝 x] fun x' ↦
      -partialX (partialX B) x' y t + 3 * B x' y t * partialX B x' y t - (B x' y t) ^ 3 -
        a x' * B x' y t + b x' := by
    filter_upwards [hlax₁, hnhds] with x' hlx ⟨hψx, hnex⟩
    obtain ⟨hj1, _, hj3⟩ := jet_psi1_eq_darbouxCoeff
      ((contDiffAt_sliceX hψx).of_le (by norm_num)) hnex
    have hy_diff := (contDiffAt_sliceY hψx).differentiableAt (by simp)
    rw [partialY_logField hy_diff hnex, ← hlx.2.2.2.2.1, laxL_apply, hj1, hj3]
    dsimp only [B, a, b]
    field_simp [hnex]; ring
  have hLt_ev : (fun x' ↦ partialT (logField ψ₁) x' y t) =ᶠ[𝓝 x] fun x' ↦
      2 * partialY (logField ψ₁) x' y t +
        (3 / 2 : ℝ) * (-partialX B x' y t + (B x' y t) ^ 2) + a x' := by
    filter_upwards [hlax₁, hnhds] with x' hlx ⟨hψx, hnex⟩
    obtain ⟨_, hj2, _⟩ := jet_psi1_eq_darbouxCoeff
      ((contDiffAt_sliceX hψx).of_le (by norm_num)) hnex
    have hy_diff := (contDiffAt_sliceY hψx).differentiableAt (by simp)
    have ht_diff := (contDiffAt_sliceT hψx).differentiableAt (by simp)
    have hsplit : laxM H Λ u v ψ₁ x' y t =
        laxL H Λ u v ψ₁ x' y t + (3 / 2 : ℝ) * partialX (partialX ψ₁) x' y t +
          partialY ψ₁ x' y t + a x' * ψ₁ x' y t := by
      simp only [laxM_apply, laxL_apply, a]; ring
    rw [partialT_logField ht_diff hnex, hlx.2.2.2.2.2, hsplit, hlx.2.2.2.2.1, hj2,
      partialY_logField hy_diff hnex]
    dsimp only [B]
    field_simp [hnex]; ring
  have hdB0 := ((contDiffAt_sliceX hB).differentiableAt (by simp)).hasDerivAt
  have hdB1 := ((contDiffAt_sliceX hBx).differentiableAt (by simp)).hasDerivAt
  have hdB2 := ((contDiffAt_sliceX hBxx).differentiableAt one_ne_zero).hasDerivAt
  have hcommY : partialY B x y t = -partialX (partialY (logField ψ₁)) x y t := by
    rw [partialX_partialY_comm_of_two (hlog.of_le (by norm_num))]
    simp only [B, darbouxCoeff_def, partialY_apply, deriv.fun_neg']
  have hcommT : partialT B x y t = -partialX (partialT (logField ψ₁)) x y t := by
    rw [partialX_partialT_comm_of_two (hlog.of_le (by norm_num))]
    simp only [B, darbouxCoeff_def, partialT_apply, deriv.fun_neg']
  have hyB : partialY B x y t =
      partialX (partialX (partialX B)) x y t - 3 * (partialX B x y t) ^ 2 -
        3 * B x y t * partialX (partialX B) x y t + 3 * (B x y t) ^ 2 * partialX B x y t +
        deriv a x * B x y t + a x * partialX B x y t - deriv b x := by
    have hd_rhs := ((((hdB2.fun_neg.fun_add ((hdB0.const_mul 3).fun_mul hdB1)).fun_sub
      (hdB0.fun_pow 3)).fun_sub (ha.fun_mul hdB0)).fun_add hb).deriv
    rw [hcommY, partialX_apply, hLy_ev.deriv_eq, hd_rhs]
    simp only [partialX_apply, Nat.cast_ofNat, Nat.add_one_sub_one]
    ring
  refine ⟨hyB, ?_⟩
  have hLy_cd : ContDiffAt ℝ 3 (uncurry3 (partialY (logField ψ₁))) (x, y, t) :=
    contDiffAt_partialY_of_nat hlog
  have hdLy := ((contDiffAt_sliceX hLy_cd).differentiableAt (by simp)).hasDerivAt
  have hd_rhs := (((hdLy.const_mul 2).fun_add
    ((hdB1.fun_neg.fun_add (hdB0.fun_pow 2)).const_mul (3 / 2 : ℝ))).fun_add ha).deriv
  rw [hcommT, partialX_apply, hLt_ev.deriv_eq, hd_rhs]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ← partialX_apply, hcommY]
  ring

/-- Finite-order core for spatial and temporal Lax residual intertwining (`C⁴` on `ψ₁, ψ`). -/
private lemma laxResiduals_oneFoldDarbouxEigen_four {H Λ : ℝ → ℝ} {u v ψ₁ ψ : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (hu : DifferentiableAt ℝ (fun x' ↦ u x' y t) x)
    (hv : DifferentiableAt ℝ (fun x' ↦ v x' y t) x)
    (hψ₁ : ContDiffAt ℝ 4 (uncurry3 ψ₁) (x, y, t))
    (hψ : ContDiffAt ℝ 4 (uncurry3 ψ) (x, y, t))
    (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hlax₁ : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt H Λ u v ψ₁ x' y t) :
    laxYResidual H Λ (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxV Λ u v ψ₁)
        (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      oneFoldDarbouxEigen ψ₁ (laxYResidual H Λ u v ψ) x y t ∧
    laxTResidual H Λ (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxV Λ u v ψ₁)
        (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      oneFoldDarbouxEigen ψ₁ (laxTResidual H Λ u v ψ) x y t := by
  have hΛ0 : Λ t ≠ 0 := hlax₁.self_of_nhds.1
  let B := darbouxCoeff ψ₁
  let a : ℝ → ℝ := fun x' ↦ (u x' y t - H t) / Λ t
  let b : ℝ → ℝ := fun x' ↦ (v x' y t - H t) / Λ t
  have hlog : ContDiffAt ℝ 4 (uncurry3 (logField ψ₁)) (x, y, t) :=
    contDiffAt_logField hψ₁ hψ₁_ne
  have hB : ContDiffAt ℝ 3 (uncurry3 B) (x, y, t) := (contDiffAt_partialX_of_nat hlog).neg
  obtain ⟨hd1, hd2, hd3⟩ := deriv_three_darboux_oneDim
    (contDiffAt_sliceX hB) (contDiffAt_sliceX hψ)
  obtain ⟨hyB, htB⟩ := partialY_and_partialT_darbouxCoeff_four hu hv hψ₁ hψ₁_ne hlax₁
  have hφ_eq : oneFoldDarbouxEigen ψ₁ ψ =
      fun x' y' t' ↦ partialX ψ x' y' t' + B x' y' t' * ψ x' y' t' := by
    ext x' y' t'; exact oneFoldDarbouxEigen_eq_add_darbouxCoeff ψ₁ ψ x' y' t'
  have hψx_cd : ContDiffAt ℝ 3 (uncurry3 (partialX ψ)) (x, y, t) := contDiffAt_partialX_of_nat hψ
  have hψxx_cd : ContDiffAt ℝ 2 (uncurry3 (partialX (partialX ψ))) (x, y, t) :=
    contDiffAt_partialX_of_nat hψx_cd
  have hψxxx_cd : ContDiffAt ℝ 1 (uncurry3 (partialX (partialX (partialX ψ)))) (x, y, t) :=
    contDiffAt_partialX_of_nat hψxx_cd
  have hψy_cd : ContDiffAt ℝ 3 (uncurry3 (partialY ψ)) (x, y, t) := contDiffAt_partialY_of_nat hψ
  have hψt_cd : ContDiffAt ℝ 3 (uncurry3 (partialT ψ)) (x, y, t) := contDiffAt_partialT_of_nat hψ
  have hφy : partialY (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      partialX (partialY ψ) x y t + partialY B x y t * ψ x y t + B x y t * partialY ψ x y t := by
    have hd_y := (((contDiffAt_sliceY hψx_cd).differentiableAt (by simp)).hasDerivAt.fun_add
      (((contDiffAt_sliceY hB).differentiableAt (by simp)).hasDerivAt.fun_mul
        ((contDiffAt_sliceY hψ).differentiableAt (by simp)).hasDerivAt)).deriv
    rw [hφ_eq, partialY_apply, hd_y, ← partialY_apply, ← partialY_apply, ← partialY_apply,
      ← partialX_partialY_comm_of_two (hψ.of_le (by norm_num))]
    ring
  have hφt : partialT (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      partialX (partialT ψ) x y t + partialT B x y t * ψ x y t + B x y t * partialT ψ x y t := by
    have hd_t := (((contDiffAt_sliceT hψx_cd).differentiableAt (by simp)).hasDerivAt.fun_add
      (((contDiffAt_sliceT hB).differentiableAt (by simp)).hasDerivAt.fun_mul
        ((contDiffAt_sliceT hψ).differentiableAt (by simp)).hasDerivAt)).deriv
    rw [hφ_eq, partialT_apply, hd_t, ← partialT_apply, ← partialT_apply, ← partialT_apply,
      ← partialX_partialT_comm_of_two (hψ.of_le (by norm_num))]
    ring
  have ha : HasDerivAt a (deriv a x) x :=
    ((hu.fun_sub (differentiableAt_const (H t))).div_const (Λ t)).hasDerivAt
  have hb : HasDerivAt b (deriv b x) x :=
    ((hv.fun_sub (differentiableAt_const (H t))).div_const (Λ t)).hasDerivAt
  have hdψ0 := ((contDiffAt_sliceX hψ).differentiableAt (by simp)).hasDerivAt
  have hdψ1 := ((contDiffAt_sliceX hψx_cd).differentiableAt (by simp)).hasDerivAt
  have hdψ2 := ((contDiffAt_sliceX hψxx_cd).differentiableAt (by simp)).hasDerivAt
  have hdψ3 := ((contDiffAt_sliceX hψxxx_cd).differentiableAt one_ne_zero).hasDerivAt
  have hdψy := ((contDiffAt_sliceX hψy_cd).differentiableAt (by simp)).hasDerivAt
  have hdψt := ((contDiffAt_sliceX hψt_cd).differentiableAt (by simp)).hasDerivAt
  have ha1 : (oneFoldDarbouxU Λ u ψ₁ x y t - H t) / Λ t = a x - 3 * partialX B x y t := by
    rw [oneFoldDarbouxU_eq_sub_darbouxCoeff]; dsimp only [a, B]; field_simp [hΛ0]; ring
  have hb1 : (oneFoldDarbouxV Λ u v ψ₁ x y t - H t) / Λ t =
      b x + deriv a x +
        3 * (B x y t * partialX B x y t - partialX (partialX B) x y t) := by
    have hda : deriv a x = partialX u x y t / Λ t := by
      dsimp only [a]; rw [deriv_div_const, deriv_sub_const, partialX_apply]
    rw [oneFoldDarbouxV_eq_darbouxCoeff, hda]; dsimp only [b, B]; field_simp [hΛ0]; ring
  have hφx : partialX (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      partialX (partialX ψ) x y t + partialX B x y t * ψ x y t + B x y t * partialX ψ x y t := by
    rw [hφ_eq]; exact hd1
  have hφxx : partialX (partialX (oneFoldDarbouxEigen ψ₁ ψ)) x y t =
      partialX (partialX (partialX ψ)) x y t + partialX (partialX B) x y t * ψ x y t +
        2 * partialX B x y t * partialX ψ x y t + B x y t * partialX (partialX ψ) x y t := by
    rw [hφ_eq]; exact hd2
  have hφxxx : partialX (partialX (partialX (oneFoldDarbouxEigen ψ₁ ψ))) x y t =
      partialX (partialX (partialX (partialX ψ))) x y t +
        partialX (partialX (partialX B)) x y t * ψ x y t +
        3 * partialX (partialX B) x y t * partialX ψ x y t +
        3 * partialX B x y t * partialX (partialX ψ) x y t +
        B x y t * partialX (partialX (partialX ψ)) x y t := by
    rw [hφ_eq]; exact hd3
  have hdRY_has := hdψy.fun_sub ((hdψ3.fun_add (ha.fun_mul hdψ1)).fun_add (hb.fun_mul hdψ0))
  have hdRx : partialX (laxYResidual H Λ u v ψ) x y t =
      partialX (partialY ψ) x y t -
        (partialX (partialX (partialX (partialX ψ))) x y t +
          (deriv a x * partialX ψ x y t + a x * partialX (partialX ψ) x y t) +
          (deriv b x * ψ x y t + b x * partialX ψ x y t)) := by
    simpa only [partialX_apply, laxYResidual_apply, laxL_apply, a, b] using hdRY_has.deriv
  have hY_eq : laxYResidual H Λ (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxV Λ u v ψ₁)
        (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      oneFoldDarbouxEigen ψ₁ (laxYResidual H Λ u v ψ) x y t := by
    rw [laxYResidual_apply, laxL_apply, hφy, hφxxx, hφx, ha1, hb1,
      oneFoldDarbouxEigen_eq_add_darbouxCoeff ψ₁ (laxYResidual H Λ u v ψ), hdRx,
      oneFoldDarbouxEigen_eq_add_darbouxCoeff, laxYResidual_apply, laxL_apply]
    change _ = _ + B x y t * _
    rw [hyB]
    dsimp only [a, b, B]
    ring
  refine ⟨hY_eq, ?_⟩
  let auxOp : (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ := fun w φ x' y' t' ↦
    partialT φ x' y' t' - 2 * partialY φ x' y' t' -
      (3 / 2 : ℝ) * partialX (partialX φ) x' y' t' - (w x' y' t' - H t') / Λ t' * φ x' y' t'
  have hsplit : ∀ w z φ x' y' t',
      laxTResidual H Λ w z φ x' y' t' = laxYResidual H Λ w z φ x' y' t' + auxOp w φ x' y' t' := by
    intro w z φ x' y' t'
    simp only [laxTResidual_apply, laxYResidual_apply, laxM_apply, laxL_apply, auxOp]
    ring
  have hdAux_has := ((hdψt.fun_sub (hdψy.const_mul 2)).fun_sub
    (hdψ2.const_mul (3 / 2 : ℝ))).fun_sub (ha.fun_mul hdψ0)
  have hD_split : oneFoldDarbouxEigen ψ₁ (laxTResidual H Λ u v ψ) x y t =
      oneFoldDarbouxEigen ψ₁ (laxYResidual H Λ u v ψ) x y t +
        oneFoldDarbouxEigen ψ₁ (auxOp u ψ) x y t := by
    have hd_sum : partialX (laxTResidual H Λ u v ψ) x y t =
        partialX (laxYResidual H Λ u v ψ) x y t + partialX (auxOp u ψ) x y t := by
      simp only [partialX_apply, hsplit u v ψ]
      exact (hdRY_has.differentiableAt.hasDerivAt.fun_add
        hdAux_has.differentiableAt.hasDerivAt).deriv
    rw [oneFoldDarbouxEigen_apply, oneFoldDarbouxEigen_apply, oneFoldDarbouxEigen_apply,
      hd_sum, hsplit u v ψ]
    ring
  have hdAux_x : partialX (auxOp u ψ) x y t =
      partialX (partialT ψ) x y t - 2 * partialX (partialY ψ) x y t -
        (3 / 2 : ℝ) * partialX (partialX (partialX ψ)) x y t -
        (deriv a x * ψ x y t + a x * partialX ψ x y t) := by
    simpa only [partialX_apply, auxOp, a] using hdAux_has.deriv
  have hAux_eq : auxOp (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      oneFoldDarbouxEigen ψ₁ (auxOp u ψ) x y t := by
    dsimp only [auxOp]
    rw [hφt, hφy, hφxx, ha1, oneFoldDarbouxEigen_eq_add_darbouxCoeff ψ₁ (auxOp u ψ), hdAux_x,
      oneFoldDarbouxEigen_eq_add_darbouxCoeff]
    dsimp only [auxOp]
    change _ = _ + B x y t * _
    rw [htB]
    dsimp only [a, B]
    ring
  rw [hsplit, hD_split, hY_eq, hAux_eq]

/-- **Spatial Lax residual intertwining**: under a local Lax pair solution `ψ₁` along the
`x`-slice near `x`, the spatial Lax residual `∂_y - L[1]` on the dressed eigenfunction
`(∂_x - ∂_x log ψ₁) ψ` equals `(∂_x - ∂_x log ψ₁)` applied to `∂_y - L` on `ψ`. -/
theorem laxYResidual_oneFoldDarbouxEigen {H Λ : ℝ → ℝ} {u v ψ₁ ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun x' ↦ u x' y t) x)
    (hv : DifferentiableAt ℝ (fun x' ↦ v x' y t) x)
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hlax₁ : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt H Λ u v ψ₁ x' y t) :
    laxYResidual H Λ (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxV Λ u v ψ₁)
        (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      oneFoldDarbouxEigen ψ₁ (laxYResidual H Λ u v ψ) x y t :=
  (laxResiduals_oneFoldDarbouxEigen_four hu hv (hψ₁.of_le (by simp))
    (hψ.of_le (by simp)) hψ₁_ne hlax₁).1

/-- **Temporal Lax residual intertwining**: under a local Lax pair solution `ψ₁` along the
`x`-slice near `x`, the temporal Lax residual `∂_t - M[1]` on the dressed eigenfunction
`(∂_x - ∂_x log ψ₁) ψ` equals `(∂_x - ∂_x log ψ₁)` applied to `∂_t - M` on `ψ`. -/
theorem laxTResidual_oneFoldDarbouxEigen {H Λ : ℝ → ℝ} {u v ψ₁ ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun x' ↦ u x' y t) x)
    (hv : DifferentiableAt ℝ (fun x' ↦ v x' y t) x)
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hlax₁ : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt H Λ u v ψ₁ x' y t) :
    laxTResidual H Λ (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxV Λ u v ψ₁)
        (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      oneFoldDarbouxEigen ψ₁ (laxTResidual H Λ u v ψ) x y t :=
  (laxResiduals_oneFoldDarbouxEigen_four hu hv (hψ₁.of_le (by simp))
    (hψ.of_le (by simp)) hψ₁_ne hlax₁).2

/-- **Pointwise one-fold Darboux covariance of the Lax pair**: if `ψ₁` and `ψ` solve the Lax pair
for `(u, v)` along the `x`-slice near `x` with `ψ₁(x, y, t) ≠ 0`, then `oneFoldDarbouxEigen ψ₁ ψ`
solves the Lax pair for the dressed potentials `(oneFoldDarbouxU Λ u ψ₁, oneFoldDarbouxV Λ u v ψ₁)`
at `(x, y, t)`. -/
theorem isLaxPairSolutionAt_oneFoldDarboux {H Λ : ℝ → ℝ} {u v ψ₁ ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun x' ↦ u x' y t) x)
    (hv : DifferentiableAt ℝ (fun x' ↦ v x' y t) x)
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hlax₁ : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt H Λ u v ψ₁ x' y t)
    (hlax : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt H Λ u v ψ x' y t) :
    IsLaxPairSolutionAt H Λ (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxV Λ u v ψ₁)
      (oneFoldDarbouxEigen ψ₁ ψ) x y t := by
  have hΛ0 : Λ t ≠ 0 := hlax₁.self_of_nhds.1
  have hφ : ContDiffAt ℝ ∞ (uncurry3 (oneFoldDarbouxEigen ψ₁ ψ)) (x, y, t) :=
    contDiffAt_oneFoldDarbouxEigen hψ₁ hψ hψ₁_ne
  have hevY : (fun x' ↦ laxYResidual H Λ u v ψ x' y t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hlax] with x' hx'
    exact ((isLaxPairSolutionAt_iff_residuals_eq_zero H Λ u v ψ x' y t).mp hx').2.2.2.2.1
  have hevT : (fun x' ↦ laxTResidual H Λ u v ψ x' y t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hlax] with x' hx'
    exact ((isLaxPairSolutionAt_iff_residuals_eq_zero H Λ u v ψ x' y t).mp hx').2.2.2.2.2
  rw [isLaxPairSolutionAt_iff_residuals_eq_zero]
  refine ⟨hΛ0, (contDiffAt_sliceX hφ).of_le (by simp), differentiableAt_sliceY hφ,
    differentiableAt_sliceT hφ, ?_, ?_⟩
  · rw [laxYResidual_oneFoldDarbouxEigen (hu.differentiableAt (by simp)) hv hψ₁ hψ hψ₁_ne hlax₁,
      oneFoldDarbouxEigen_eq_zero_of_eventuallyEq_zero hevY]
  · rw [laxTResidual_oneFoldDarbouxEigen (hu.differentiableAt (by simp)) hv hψ₁ hψ hψ₁_ne hlax₁,
      oneFoldDarbouxEigen_eq_zero_of_eventuallyEq_zero hevT]

/-- **Global one-fold Darboux covariance of the Lax pair**: if `ψ₁` is a nowhere-vanishing smooth
solution and `ψ` is any smooth solution of the Lax pair for `(u, v)`, then
`oneFoldDarbouxEigen ψ₁ ψ` is a global Lax pair solution for the dressed potentials
`(oneFoldDarbouxU Λ u ψ₁, oneFoldDarbouxV Λ u v ψ₁)`. -/
theorem isLaxPairSolution_oneFoldDarboux {H Λ : ℝ → ℝ} {u v ψ₁ ψ : ℝ → ℝ → ℝ → ℝ}
    (hu : ∀ y t, ContDiff ℝ 2 (fun x ↦ u x y t))
    (hv : ∀ y t, Differentiable ℝ (fun x ↦ v x y t))
    (hψ₁ : ContDiff ℝ ∞ (uncurry3 ψ₁))
    (hψ : ContDiff ℝ ∞ (uncurry3 ψ))
    (hψ₁_ne : ∀ x y t, ψ₁ x y t ≠ 0)
    (hlax₁ : IsLaxPairSolution H Λ u v ψ₁)
    (hlax : IsLaxPairSolution H Λ u v ψ) :
    IsLaxPairSolution H Λ (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxV Λ u v ψ₁)
      (oneFoldDarbouxEigen ψ₁ ψ) := fun x y t ↦
  isLaxPairSolutionAt_oneFoldDarboux (hu y t).contDiffAt (hv y t x) hψ₁.contDiffAt hψ.contDiffAt
    (hψ₁_ne x y t) (Eventually.of_forall fun x' ↦ hlax₁ x' y t)
    (Eventually.of_forall fun x' ↦ hlax x' y t)

private lemma contDiffAt_laxYResidual_zero_one {U V ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hU : ContDiffAt ℝ ∞ (uncurry3 U) (x, y, t)) (hV : ContDiffAt ℝ ∞ (uncurry3 V) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t)) :
    ContDiffAt ℝ ∞ (uncurry3 (laxYResidual 0 (fun _ ↦ 1) U V ψ)) (x, y, t) := by
  have heq : uncurry3 (laxL 0 (fun _ ↦ 1) U V ψ) = fun p ↦
      uncurry3 (partialX (partialX (partialX ψ))) p +
        uncurry3 U p * uncurry3 (partialX ψ) p + uncurry3 V p * uncurry3 ψ p := by
    ext p; simp [laxL_apply]
  refine (contDiffAt_partialY hψ).sub ?_
  change ContDiffAt ℝ ∞ (uncurry3 (laxL 0 (fun _ ↦ 1) U V ψ)) (x, y, t)
  rw [heq]
  exact ((contDiffAt_partialX_iterate 3 hψ).add (hU.mul (contDiffAt_partialX hψ))).add (hV.mul hψ)

private lemma contDiffAt_laxTResidual_zero_one {U V ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hU : ContDiffAt ℝ ∞ (uncurry3 U) (x, y, t)) (hV : ContDiffAt ℝ ∞ (uncurry3 V) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t)) :
    ContDiffAt ℝ ∞ (uncurry3 (laxTResidual 0 (fun _ ↦ 1) U V ψ)) (x, y, t) := by
  have heq : uncurry3 (laxM 0 (fun _ ↦ 1) U V ψ) = fun p ↦
      uncurry3 (partialX (partialX (partialX ψ))) p +
        (3 / 2 : ℝ) * uncurry3 (partialX (partialX ψ)) p +
        uncurry3 U p * uncurry3 (partialX ψ) p + uncurry3 (partialY ψ) p +
        (uncurry3 U p + uncurry3 V p) * uncurry3 ψ p := by
    ext p; simp [laxM_apply]
  refine (contDiffAt_partialT hψ).sub ?_
  change ContDiffAt ℝ ∞ (uncurry3 (laxM 0 (fun _ ↦ 1) U V ψ)) (x, y, t)
  rw [heq]
  exact ((((contDiffAt_partialX_iterate 3 hψ).add
    (contDiffAt_const.mul (contDiffAt_partialX_iterate 2 hψ))).add
    (hU.mul (contDiffAt_partialX hψ))).add (contDiffAt_partialY hψ)).add ((hU.add hV).mul hψ)

/-- Intertwining at `(x, y, t)` between the dressed zero-curvature operator and the undressed
Lax-residual commutator, requiring `C^∞` smoothness only at `(x, y, t)`. -/
private lemma zeroCurvatureOp_eq_oneFoldDarbouxEigen_comm {U V ψ₁ ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hU : ContDiffAt ℝ ∞ (uncurry3 U) (x, y, t)) (hV : ContDiffAt ℝ ∞ (uncurry3 V) (x, y, t))
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t)) (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hlax₁ : ∀ᶠ p in 𝓝 (x, y, t), IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V ψ₁ p.1 p.2.1 p.2.2) :
    zeroCurvatureOp 0 (fun _ ↦ 1) (oneFoldDarbouxU (fun _ ↦ 1) U ψ₁)
        (oneFoldDarbouxV (fun _ ↦ 1) U V ψ₁) (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      oneFoldDarbouxEigen ψ₁ (fun x' y' t' ↦
        laxYResidual 0 (fun _ ↦ 1) U V (laxTResidual 0 (fun _ ↦ 1) U V ψ) x' y' t' -
          laxTResidual 0 (fun _ ↦ 1) U V (laxYResidual 0 (fun _ ↦ 1) U V ψ) x' y' t') x y t := by
  let U₁ := oneFoldDarbouxU (fun _ ↦ 1) U ψ₁
  let V₁ := oneFoldDarbouxV (fun _ ↦ 1) U V ψ₁
  have h0d : DifferentiableAt ℝ (0 : ℝ → ℝ) t := differentiableAt_const 0
  have h1d : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) t := differentiableAt_const 1
  have hRY := contDiffAt_laxYResidual_zero_one hU hV hψ
  have hRT := contDiffAt_laxTResidual_zero_one hU hV hψ
  have hnhds : ∀ᶠ p in 𝓝 (x, y, t),
      ContDiffAt ℝ 1 (uncurry3 U) p ∧ ContDiffAt ℝ 1 (uncurry3 V) p ∧
        ContDiffAt ℝ 4 (uncurry3 ψ₁) p ∧ ContDiffAt ℝ 4 (uncurry3 ψ) p ∧
        ψ₁ p.1 p.2.1 p.2.2 ≠ 0 ∧
        (∀ᶠ q in 𝓝 p, IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V ψ₁ q.1 q.2.1 q.2.2) := by
    filter_upwards [(hU.of_le (m := 1) (by simp)).eventually (by simp),
      (hV.of_le (m := 1) (by simp)).eventually (by simp),
      (hψ₁.of_le (m := 4) (by simp)).eventually (by simp),
      (hψ.of_le (m := 4) (by simp)).eventually (by simp),
      hψ₁.continuousAt.tendsto.eventually_ne hψ₁_ne, hlax₁.eventually_nhds] with
        p h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hevY : uncurry3 (laxYResidual 0 (fun _ ↦ 1) U₁ V₁ (oneFoldDarbouxEigen ψ₁ ψ)) =ᶠ[𝓝 (x, y, t)]
      uncurry3 (oneFoldDarbouxEigen ψ₁ (laxYResidual 0 (fun _ ↦ 1) U V ψ)) := by
    filter_upwards [hnhds] with ⟨x', y', t'⟩ ⟨hUp, hVp, hψ₁p, hψp, hnep, hlaxp⟩
    exact (laxResiduals_oneFoldDarbouxEigen_four
      ((contDiffAt_sliceX hUp).differentiableAt one_ne_zero)
      ((contDiffAt_sliceX hVp).differentiableAt one_ne_zero) hψ₁p hψp hnep
      ((continuousAt_id.prodMk continuousAt_const :
        ContinuousAt (fun x'' : ℝ ↦ (x'', y', t')) x').eventually hlaxp)).1
  have hevT : uncurry3 (laxTResidual 0 (fun _ ↦ 1) U₁ V₁ (oneFoldDarbouxEigen ψ₁ ψ)) =ᶠ[𝓝 (x, y, t)]
      uncurry3 (oneFoldDarbouxEigen ψ₁ (laxTResidual 0 (fun _ ↦ 1) U V ψ)) := by
    filter_upwards [hnhds] with ⟨x', y', t'⟩ ⟨hUp, hVp, hψ₁p, hψp, hnep, hlaxp⟩
    exact (laxResiduals_oneFoldDarbouxEigen_four
      ((contDiffAt_sliceX hUp).differentiableAt one_ne_zero)
      ((contDiffAt_sliceX hVp).differentiableAt one_ne_zero) hψ₁p hψp hnep
      ((continuousAt_id.prodMk continuousAt_const :
        ContinuousAt (fun x'' : ℝ ↦ (x'', y', t')) x').eventually hlaxp)).2
  have hlax_slice0 : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V ψ₁ x' y t :=
    (continuousAt_id.prodMk continuousAt_const :
      ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x).eventually hlax₁
  rw [zeroCurvatureOp_eq_laxResidual_comm (contDiffAt_oneFoldDarbouxU_const 1 hU hψ₁ hψ₁_ne)
      (contDiffAt_oneFoldDarbouxV_const 1 hU hV hψ₁ hψ₁_ne)
      (contDiffAt_oneFoldDarbouxEigen hψ₁ hψ hψ₁_ne) h0d h1d one_ne_zero,
    laxYResidual_congr_nhds EventuallyEq.rfl EventuallyEq.rfl hevT,
    laxTResidual_congr_nhds EventuallyEq.rfl EventuallyEq.rfl hevY,
    laxYResidual_oneFoldDarbouxEigen (differentiableAt_sliceX hU) (differentiableAt_sliceX hV)
      hψ₁ hRT hψ₁_ne hlax_slice0,
    laxTResidual_oneFoldDarbouxEigen (differentiableAt_sliceX hU) (differentiableAt_sliceX hV)
      hψ₁ hRY hψ₁_ne hlax_slice0]
  have hdY_RT := differentiableAt_sliceX (contDiffAt_laxYResidual_zero_one hU hV hRT)
  have hdT_RY := differentiableAt_sliceX (contDiffAt_laxTResidual_zero_one hU hV hRY)
  simp only [oneFoldDarbouxEigen_apply, partialX_apply]
  rw [(hdY_RT.hasDerivAt.fun_sub hdT_RY.hasDerivAt).deriv]
  ring

/-- **Zero-curvature operator intertwining** on constant-coefficient `(0, 1)` potentials: when `ψ₁`
solves the Lax pair on a neighborhood of `(x, y, t)` with `ψ₁(x, y, t) ≠ 0`, the dressed
zero-curvature operator on `oneFoldDarbouxEigen ψ₁ ψ` equals `oneFoldDarbouxEigen ψ₁` applied to
the undressed zero-curvature operator on `ψ`. -/
theorem zeroCurvatureOp_oneFoldDarbouxEigen {U V ψ₁ ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hU : ∀ᶠ p in 𝓝 (x, y, t), ContDiffAt ℝ ∞ (uncurry3 U) p)
    (hV : ∀ᶠ p in 𝓝 (x, y, t), ContDiffAt ℝ ∞ (uncurry3 V) p)
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t))
    (hψ : ∀ᶠ p in 𝓝 (x, y, t), ContDiffAt ℝ ∞ (uncurry3 ψ) p)
    (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hlax₁ : ∀ᶠ p in 𝓝 (x, y, t), IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V ψ₁ p.1 p.2.1 p.2.2) :
    zeroCurvatureOp 0 (fun _ ↦ 1) (oneFoldDarbouxU (fun _ ↦ 1) U ψ₁)
        (oneFoldDarbouxV (fun _ ↦ 1) U V ψ₁) (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      oneFoldDarbouxEigen ψ₁ (zeroCurvatureOp 0 (fun _ ↦ 1) U V ψ) x y t := by
  have h0d : DifferentiableAt ℝ (0 : ℝ → ℝ) t := differentiableAt_const 0
  rw [zeroCurvatureOp_eq_oneFoldDarbouxEigen_comm hU.self_of_nhds hV.self_of_nhds hψ₁
    hψ.self_of_nhds hψ₁_ne hlax₁]
  refine (oneFoldDarbouxEigen_congr_sliceX ?_).symm
  have hc : ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hc.eventually hU, hc.eventually hV, hc.eventually hψ] with x' hUx hVx hψx
  exact zeroCurvatureOp_eq_laxResidual_comm hUx hVx hψx h0d (differentiableAt_const 1) one_ne_zero

/-- Finite-order evaluation of the `(0, 1)` Lax-residual commutator on any spatial quadratic
`ψ(z, _, _) = c₁ (z - x₀) + (c₂ / 2) (z - x₀)²`, requiring only `C³` regularity of `U` and `V`
at `(x', y, t)`. -/
private lemma laxResidual_comm_quadratic {U V : ℝ → ℝ → ℝ → ℝ} {x₀ x' y t : ℝ} (c₁ c₂ : ℝ)
    (hU : ContDiffAt ℝ 3 (uncurry3 U) (x', y, t)) (hV : ContDiffAt ℝ 3 (uncurry3 V) (x', y, t)) :
    let p : ℝ → ℝ := fun z ↦ c₁ * (z - x₀) + c₂ * ((1 / 2 : ℝ) * (z - x₀) ^ 2)
    let ψ : ℝ → ℝ → ℝ → ℝ := fun z _ _ ↦ p z
    laxYResidual 0 (fun _ ↦ 1) U V (laxTResidual 0 (fun _ ↦ 1) U V ψ) x' y t -
        laxTResidual 0 (fun _ ↦ 1) U V (laxYResidual 0 (fun _ ↦ 1) U V ψ) x' y t =
      dfcbEq1Residual 0 (fun _ ↦ 1) U V x' y t * (c₁ + c₂ * (x' - x₀)) +
        dfcbEq2Residual 0 (fun _ ↦ 1) U V x' y t * p x' := by
  intro p ψ
  let q : ℝ → ℝ := fun z ↦ c₁ + c₂ * (z - x₀)
  have hp1 : deriv p = q := by
    ext z
    have hd1 := (hasDerivAt_id' z).sub_const x₀
    exact (((hd1.const_mul c₁).fun_add
      ((hd1.fun_pow 2).const_mul (1 / 2 : ℝ) |>.const_mul c₂)).deriv).trans (by
        simp only [q, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hq1 : deriv q = fun _ ↦ c₂ := by
    ext z
    exact (((hasDerivAt_const z c₁).fun_add
      (((hasDerivAt_id' z).sub_const x₀).const_mul c₂)).deriv).trans (by ring)
  have hpx : partialX ψ = fun z _ _ ↦ q z := by ext z _ _; exact congrFun hp1 z
  have hpxx : partialX (partialX ψ) = fun _ _ _ ↦ c₂ := by ext z _ _; rw [hpx]; exact congrFun hq1 z
  have hpxxx : partialX (partialX (partialX ψ)) = fun _ _ _ ↦ 0 := by
    ext z _ _; rw [hpxx, partialX_apply, deriv_const]
  have hRY_eq : laxYResidual 0 (fun _ ↦ 1) U V ψ =
      fun z y' t' ↦ -(U z y' t' * q z + V z y' t' * p z) := by
    ext z y' t'; rw [laxYResidual_apply, laxL_apply, hpxxx, hpx]
    simp only [partialY_apply, ψ, deriv_const, Pi.zero_apply, sub_zero, div_one]; ring
  have hRT_eq : laxTResidual 0 (fun _ ↦ 1) U V ψ =
      fun z y' t' ↦ -((3 / 2 : ℝ) * c₂ + U z y' t' * q z + (U z y' t' + V z y' t') * p z) := by
    ext z y' t'; rw [laxTResidual_apply, laxM_apply, hpxxx, hpxx, hpx]
    simp only [partialT_apply, partialY_apply, ψ, deriv_const, Pi.zero_apply, sub_zero, mul_zero,
      div_one]; ring
  have hp_cd : ContDiffAt ℝ 3 p x' :=
    (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).add
      (contDiffAt_const.mul (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow 2)))
  have hq_cd : ContDiffAt ℝ 3 q x' :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
  have hu_cd := contDiffAt_sliceX hU; have hv_cd := contDiffAt_sliceX hV
  obtain ⟨huq1, huq2, huq3⟩ := deriv_three_mul hu_cd hq_cd
  obtain ⟨hvp1, hvp2, hvp3⟩ := deriv_three_mul hv_cd hp_cd
  obtain ⟨huvp1, _, huvp3⟩ := deriv_three_mul (hu_cd.add hv_cd) hp_cd
  have hduv := deriv_three_add_local hu_cd hv_cd
  have hdUy := ((contDiffAt_sliceY hU).differentiableAt (by simp)).hasDerivAt
  have hdVy := ((contDiffAt_sliceY hV).differentiableAt (by simp)).hasDerivAt
  have hdUt := ((contDiffAt_sliceT hU).differentiableAt (by simp)).hasDerivAt
  have hdVt := ((contDiffAt_sliceT hV).differentiableAt (by simp)).hasDerivAt
  have hRT_y : partialY (laxTResidual 0 (fun _ ↦ 1) U V ψ) x' y t =
      -(partialY U x' y t * q x' + (partialY U x' y t + partialY V x' y t) * p x') := by
    rw [hRT_eq, partialY_apply]
    exact ((((hasDerivAt_const y ((3 / 2 : ℝ) * c₂)).fun_add (hdUy.mul_const (q x'))).fun_add
      ((hdUy.fun_add hdVy).mul_const (p x'))).fun_neg.deriv).trans
        (by simp only [partialY_apply]; ring)
  have hRY_t : partialT (laxYResidual 0 (fun _ ↦ 1) U V ψ) x' y t =
      -(partialT U x' y t * q x' + partialT V x' y t * p x') := by
    rw [hRY_eq, partialT_apply]
    exact (((hdUt.mul_const (q x')).fun_add (hdVt.mul_const (p x'))).fun_neg.deriv).trans
      (by simp only [partialT_apply])
  have hRY_y : partialY (laxYResidual 0 (fun _ ↦ 1) U V ψ) x' y t =
      -(partialY U x' y t * q x' + partialY V x' y t * p x') := by
    rw [hRY_eq, partialY_apply]
    exact (((hdUy.mul_const (q x')).fun_add (hdVy.mul_const (p x'))).fun_neg.deriv).trans
      (by simp only [partialY_apply])
  obtain ⟨hry1_add, hry2_add, hry3_add⟩ := deriv_three_add_local (hu_cd.mul hq_cd) (hv_cd.mul hp_cd)
  obtain ⟨hrt1_add, _, hrt3_add⟩ :=
    deriv_three_add_local (hu_cd.mul hq_cd) ((hu_cd.add hv_cd).mul hp_cd)
  have hRY_x : partialX (laxYResidual 0 (fun _ ↦ 1) U V ψ) x' y t =
      -(deriv (fun z ↦ U z y t * q z) x' + deriv (fun z ↦ V z y t * p z) x') := by
    rw [hRY_eq, partialX_apply, deriv.fun_neg, hry1_add]
  have hRY_xx : partialX (partialX (laxYResidual 0 (fun _ ↦ 1) U V ψ)) x' y t =
      -(deriv (deriv fun z ↦ U z y t * q z) x' + deriv (deriv fun z ↦ V z y t * p z) x') := by
    rw [hRY_eq]; simp only [partialX_apply, deriv.fun_neg', hry2_add]
  have hRY_xxx : partialX (partialX (partialX (laxYResidual 0 (fun _ ↦ 1) U V ψ))) x' y t =
      -(deriv (deriv (deriv fun z ↦ U z y t * q z)) x' +
        deriv (deriv (deriv fun z ↦ V z y t * p z)) x') := by
    rw [hRY_eq]; simp only [partialX_apply, deriv.fun_neg', hry3_add]
  have hRT_sub : (fun z ↦ laxTResidual 0 (fun _ ↦ 1) U V ψ z y t) =
      fun z ↦ -((U z y t * q z + (U z y t + V z y t) * p z) + (3 / 2 : ℝ) * c₂) := by
    ext z; rw [hRT_eq]; ring
  have hRT_x : partialX (laxTResidual 0 (fun _ ↦ 1) U V ψ) x' y t =
      -(deriv (fun z ↦ U z y t * q z) x' +
        deriv (fun z ↦ (U z y t + V z y t) * p z) x') := by
    rw [partialX_apply, hRT_sub, deriv.fun_neg,
      deriv_add_const ((3 / 2 : ℝ) * c₂) (f := fun z ↦ U z y t * q z + (U z y t + V z y t) * p z),
      hrt1_add]
  have hRT_xxx : partialX (partialX (partialX (laxTResidual 0 (fun _ ↦ 1) U V ψ))) x' y t =
      -(deriv (deriv (deriv fun z ↦ U z y t * q z)) x' +
        deriv (deriv (deriv fun z ↦ (U z y t + V z y t) * p z)) x') := by
    change deriv (deriv (deriv fun z ↦ laxTResidual 0 (fun _ ↦ 1) U V ψ z y t)) x' = _
    rw [hRT_sub]; simp only [deriv.fun_neg', deriv_add_const', hrt3_add]
  rw [laxYResidual_apply, laxL_apply, hRT_y, hRT_xxx, hRT_x, hRT_eq,
    laxTResidual_apply, laxM_apply, hRY_t, hRY_xxx, hRY_xx, hRY_x, hRY_y, hRY_eq,
    huq1, huq2, huq3, hvp1, hvp2, hvp3, huvp1, huvp3,
    hduv.1, hduv.2.1, hduv.2.2, hp1, hq1,
    dfcbEq1Residual_apply, dfcbEq2Residual_apply]
  simp only [partialX_apply, coeffP_apply, coeffR_apply, coeffS_apply, coeffT_apply,
    Pi.zero_apply, deriv_const, deriv_const', deriv_zero, neg_zero, div_one, one_mul, zero_mul,
    add_zero, sub_zero, q]
  ring

/-- **Pointwise one-fold Darboux invariance of the DFCB system**: if `(u, v)` solves the DFCB
system along the `x`-slice near `x` and `ψ₁` solves the Lax pair on a neighborhood of `(x, y, t)`
with `ψ₁(x, y, t) ≠ 0`, then `(oneFoldDarbouxU Λ u ψ₁, oneFoldDarbouxV Λ u v ψ₁)` solves the DFCB
system at `(x, y, t)` (requiring only `DifferentiableAt` of `H, Λ` at `t`). -/
theorem isDfcbSolutionAt_oneFoldDarboux {H Λ : ℝ → ℝ} {u v ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t)
    (hu : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ u)) (x, y, t))
    (hv : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ v)) (x, y, t))
    (hψ₁ : ContDiffAt ℝ ∞ (uncurry3 ψ₁) (x, y, t)) (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hdfcb : ∀ᶠ x' in 𝓝 x, IsDfcbSolutionAt H Λ u v x' y t)
    (hlax₁ : ∀ᶠ p in 𝓝 (x, y, t), IsLaxPairSolutionAt H Λ u v ψ₁ p.1 p.2.1 p.2.2) :
    IsDfcbSolutionAt H Λ (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxV Λ u v ψ₁) x y t := by
  have hΛ0 : Λ t ≠ 0 := hlax₁.self_of_nhds.1
  have h0d : DifferentiableAt ℝ (0 : ℝ → ℝ) t := differentiableAt_const 0
  have h1d : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) t := differentiableAt_const 1
  let U := normPotential H Λ u; let V := normPotential H Λ v
  let U₁ := oneFoldDarbouxU (fun _ ↦ 1) U ψ₁; let V₁ := oneFoldDarbouxV (fun _ ↦ 1) U V ψ₁
  have hU₁ := contDiffAt_oneFoldDarbouxU_const 1 hu hψ₁ hψ₁_ne
  have hV₁ := contDiffAt_oneFoldDarbouxV_const 1 hu hv hψ₁ hψ₁_ne
  have hquad_cd (c₁ c₂ : ℝ) : ContDiff ℝ ∞ (uncurry3 fun x' _ _ : ℝ ↦
      c₁ * (x' - x) + c₂ * ((1 / 2 : ℝ) * (x' - x) ^ 2)) :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).add
      (contDiff_const.mul (contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 2)))
  have hz_quad (c₁ c₂ : ℝ) : zeroCurvatureOp 0 (fun _ ↦ 1) U₁ V₁
      (oneFoldDarbouxEigen ψ₁ fun x' _ _ ↦
        c₁ * (x' - x) + c₂ * ((1 / 2 : ℝ) * (x' - x) ^ 2)) x y t = 0 := by
    let ψ : ℝ → ℝ → ℝ → ℝ := fun x' _ _ ↦ c₁ * (x' - x) + c₂ * ((1 / 2 : ℝ) * (x' - x) ^ 2)
    rw [zeroCurvatureOp_eq_oneFoldDarbouxEigen_comm hu hv hψ₁ (hquad_cd c₁ c₂).contDiffAt
      hψ₁_ne (hlax₁.mono fun _ hp ↦ hp.to_normPotential)]
    have hc : ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x :=
      continuousAt_id.prodMk continuousAt_const
    refine oneFoldDarbouxEigen_eq_zero_of_eventuallyEq_zero ?_
    filter_upwards [hdfcb, hc.eventually ((hu.of_le (m := 3) (by simp)).eventually (by simp)),
      hc.eventually ((hv.of_le (m := 3) (by simp)).eventually (by simp))] with x' hsol hUx hVx
    have hsol_norm := (isDfcbSolutionAt_iff_normPotential hH hΛ hΛ0).mp hsol
    rw [laxResidual_comm_quadratic c₁ c₂ hUx hVx,
      hsol_norm.2.2.2.2.2.2.2.2.2.1, hsol_norm.2.2.2.2.2.2.2.2.2.2]
    ring
  have hR₁ : dfcbEq1Residual 0 (fun _ ↦ 1) U₁ V₁ x y t = 0 := by
    let ψq : ℝ → ℝ → ℝ → ℝ := fun x' _ _ ↦
      (0 : ℝ) * (x' - x) + (1 : ℝ) * ((1 / 2 : ℝ) * (x' - x) ^ 2)
    have h0 := hz_quad 0 1
    rw [zeroCurvatureOp_eq_dfcbResiduals hU₁ hV₁
      (contDiffAt_oneFoldDarbouxEigen hψ₁ (hquad_cd 0 1).contDiffAt hψ₁_ne) h0d h1d one_ne_zero]
      at h0
    have hdx_q (x' : ℝ) : partialX ψq x' y t = x' - x := by
      simp only [partialX_apply, ψq, zero_mul, one_mul, zero_add]
      exact ((((hasDerivAt_id' x').sub_const x).fun_pow 2).const_mul (1 / 2 : ℝ)).deriv.trans
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    have hval : oneFoldDarbouxEigen ψ₁ ψq x y t = 0 := by
      rw [oneFoldDarbouxEigen_eq_add_darbouxCoeff, hdx_q]; simp [ψq]
    have hdval : partialX (oneFoldDarbouxEigen ψ₁ ψq) x y t = 1 := by
      have heq : (fun x' ↦ oneFoldDarbouxEigen ψ₁ ψq x' y t) =
          fun x' ↦ (x' - x) + darbouxCoeff ψ₁ x' y t * ((1 / 2 : ℝ) * (x' - x) ^ 2) := by
        ext x'; rw [oneFoldDarbouxEigen_eq_add_darbouxCoeff, hdx_q]
        simp only [ψq, zero_mul, one_mul, zero_add]
      have hd1 := (hasDerivAt_id' x).sub_const x
      have hdB := (differentiableAt_sliceX (contDiffAt_darbouxCoeff hψ₁ hψ₁_ne)).hasDerivAt
      rw [partialX_apply, heq,
        (hd1.fun_add (hdB.fun_mul ((hd1.fun_pow 2).const_mul (1 / 2 : ℝ)))).deriv]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rw [hval, hdval] at h0; linear_combination h0
  have hR₂ : dfcbEq2Residual 0 (fun _ ↦ 1) U₁ V₁ x y t = 0 := by
    let ψl : ℝ → ℝ → ℝ → ℝ := fun x' _ _ ↦
      (1 : ℝ) * (x' - x) + (0 : ℝ) * ((1 / 2 : ℝ) * (x' - x) ^ 2)
    have h0 := hz_quad 1 0
    rw [zeroCurvatureOp_eq_dfcbResiduals hU₁ hV₁
      (contDiffAt_oneFoldDarbouxEigen hψ₁ (hquad_cd 1 0).contDiffAt hψ₁_ne) h0d h1d one_ne_zero]
      at h0
    have hval : oneFoldDarbouxEigen ψ₁ ψl x y t = 1 := by
      rw [oneFoldDarbouxEigen_eq_add_darbouxCoeff]
      simp only [partialX_apply, ψl, one_mul, zero_mul, add_zero, deriv_sub_const, deriv_id'']
      ring
    rw [hR₁, hval] at h0; linear_combination h0
  have ht_ne : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (x, y, t), Λ p.2.2 ≠ 0 :=
    (continuousAt_snd.snd : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (x, y, t)).eventually
      (hΛ.continuousAt.tendsto.eventually_ne hΛ0)
  exact (isDfcbSolutionAt_iff_normPotential hH hΛ hΛ0).mpr
    ((isDfcbSolutionAt_of_contDiffAt one_ne_zero h0d h1d hU₁ hV₁ hR₁ hR₂).congr_nhds
      (ht_ne.mono fun _ hp ↦ (normPotential_oneFoldDarbouxU hp).symm)
      (ht_ne.mono fun _ hp ↦ (normPotential_oneFoldDarbouxV hp).symm))

/-- **Global one-fold Darboux invariance of the DFCB system**: if `(u, v)` is a global DFCB
solution whose gauge-normalized potentials `(u - H)/Λ` and `(v - H)/Λ` are smooth and `ψ₁` is a
nowhere-vanishing smooth Lax pair solution, then `(oneFoldDarbouxU Λ u ψ₁,
oneFoldDarbouxV Λ u v ψ₁)` is a global classical solution of the DFCB system (requiring only
`Differentiable ℝ H` and `Differentiable ℝ Λ`). -/
theorem isDfcbSolution_oneFoldDarboux {H Λ : ℝ → ℝ} {u v ψ₁ : ℝ → ℝ → ℝ → ℝ}
    (hH : Differentiable ℝ H)
    (hΛ : Differentiable ℝ Λ)
    (hu : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ u)))
    (hv : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ v)))
    (hψ₁ : ContDiff ℝ ∞ (uncurry3 ψ₁))
    (hψ₁_ne : ∀ x y t, ψ₁ x y t ≠ 0)
    (hdfcb : IsDfcbSolution H Λ u v)
    (hlax₁ : IsLaxPairSolution H Λ u v ψ₁) :
    IsDfcbSolution H Λ (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxV Λ u v ψ₁) := fun x y t ↦
  isDfcbSolutionAt_oneFoldDarboux (hH t) (hΛ t) hu.contDiffAt hv.contDiffAt hψ₁.contDiffAt
    (hψ₁_ne x y t) (Eventually.of_forall fun x' ↦ hdfcb x' y t)
    (Eventually.of_forall fun p ↦ hlax₁ p.1 p.2.1 p.2.2)

/-- **Global one-fold Darboux invariance of the DFCB system for smooth coefficients**: corollary of
`isDfcbSolution_oneFoldDarboux` when `u, v, H, Λ` are all `C^∞`. -/
theorem isDfcbSolution_oneFoldDarboux_of_smooth {H Λ : ℝ → ℝ} {u v ψ₁ : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (uncurry3 u))
    (hv : ContDiff ℝ ∞ (uncurry3 v))
    (hH : ContDiff ℝ ∞ H)
    (hΛ : ContDiff ℝ ∞ Λ)
    (hψ₁ : ContDiff ℝ ∞ (uncurry3 ψ₁))
    (hψ₁_ne : ∀ x y t, ψ₁ x y t ≠ 0)
    (hdfcb : IsDfcbSolution H Λ u v)
    (hlax₁ : IsLaxPairSolution H Λ u v ψ₁) :
    IsDfcbSolution H Λ (oneFoldDarbouxU Λ u ψ₁) (oneFoldDarbouxV Λ u v ψ₁) := by
  have hΛ0 : ∀ p : ℝ × ℝ × ℝ, Λ p.2.2 ≠ 0 := fun p ↦ (hdfcb 0 0 p.2.2).1
  have hHc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ H p.2.2) := hH.comp contDiff_snd.snd
  have hΛc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ Λ p.2.2) := hΛ.comp contDiff_snd.snd
  exact isDfcbSolution_oneFoldDarboux (hH.differentiable (by simp)) (hΛ.differentiable (by simp))
    ((hu.sub hHc).div hΛc hΛ0) ((hv.sub hHc).div hΛc hΛ0) hψ₁ hψ₁_ne hdfcb hlax₁

end OneFoldDarbouxCovariance

end Papers.arxiv_2601_13634
