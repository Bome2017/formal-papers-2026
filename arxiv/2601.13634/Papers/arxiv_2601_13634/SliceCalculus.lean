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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Variable Slice Calculus and the (2+1)-Dimensional DFCB System

This module formalizes three-variable real slice calculus (`x`, `y`, `t`), the time-dependent
damping and forcing coefficients, and the `(2+1)`-dimensional damping forcing coupled Burgers
(DFCB) system in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2601_13634.uncurry3`, `Papers.arxiv_2601_13634.partialX`,
  `Papers.arxiv_2601_13634.partialY`, `Papers.arxiv_2601_13634.partialT`,
  `Papers.arxiv_2601_13634.partialX_iterate_apply`: coordinate slice partial derivatives on
  `ℝ → ℝ → ℝ → ℝ`, iterated `x`-derivatives, smoothness stability, Schwarz mixed-partial
  commutation, and time-factor commutation.
- `Papers.arxiv_2601_13634.coeffP`, `Papers.arxiv_2601_13634.coeffR`,
  `Papers.arxiv_2601_13634.coeffS`, `Papers.arxiv_2601_13634.coeffT`,
  `Papers.arxiv_2601_13634.dfcbEq1Residual`, `Papers.arxiv_2601_13634.dfcbEq2Residual`,
  `Papers.arxiv_2601_13634.IsDfcbSolutionAt`, `Papers.arxiv_2601_13634.IsDfcbSolution`:
  the `(2+1)`-dimensional DFCB residuals and pointwise/global classical solution predicates,
  together with the spatially homogeneous seed solution `u = v = H(t)` and a negative witness.

## Source correspondence

- `Damping_FC_Burger..tex`, Section 1 (`\label{dfcb}`, lines
  81–87): `coeffP`, `coeffR`, `coeffS`, `coeffT`, `dfcbEq1Residual`, `dfcbEq2Residual`,
  `IsDfcbSolutionAt`, `IsDfcbSolution`.
- `Damping_FC_Burger..tex`, Section 4.1 (line 277):
  `isDfcbSolutionAt_seed`, `isDfcbSolution_seed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_13634

open Filter
open scoped ContDiff Topology

/-! ### Three-Variable Slice Calculus and Smoothness -/

section SliceCalculus

/-- Uncurries a three-variable real function `f : ℝ → ℝ → ℝ → ℝ` to `ℝ × ℝ × ℝ → ℝ`. -/
def uncurry3 (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := f p.1 p.2.1 p.2.2

theorem uncurry3_def (f : ℝ → ℝ → ℝ → ℝ) : uncurry3 f = fun p ↦ f p.1 p.2.1 p.2.2 := rfl

@[simp, grind =]
theorem uncurry3_apply (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : uncurry3 f p = f p.1 p.2.1 p.2.2 := rfl

/-- Partial derivative with respect to the first spatial coordinate `x` via slice `deriv`. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun x' ↦ f x' y t) x

theorem partialX_def (f : ℝ → ℝ → ℝ → ℝ) :
    partialX f = fun x y t ↦ deriv (fun x' ↦ f x' y t) x := rfl

@[simp, grind =]
theorem partialX_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialX f x y t = deriv (fun x' ↦ f x' y t) x := rfl

/-- Partial derivative with respect to the second spatial coordinate `y` via slice `deriv`. -/
noncomputable def partialY (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun y' ↦ f x y' t) y

theorem partialY_def (f : ℝ → ℝ → ℝ → ℝ) :
    partialY f = fun x y t ↦ deriv (fun y' ↦ f x y' t) y := rfl

@[simp, grind =]
theorem partialY_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialY f x y t = deriv (fun y' ↦ f x y' t) y := rfl

/-- Partial derivative with respect to the temporal coordinate `t` via slice `deriv`. -/
noncomputable def partialT (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun t' ↦ f x y t') t

theorem partialT_def (f : ℝ → ℝ → ℝ → ℝ) :
    partialT f = fun x y t ↦ deriv (fun t' ↦ f x y t') t := rfl

@[simp, grind =]
theorem partialT_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialT f x y t = deriv (fun t' ↦ f x y t') t := rfl

/-- Iterating `partialX` `n` times coincides pointwise with iterating 1D `deriv` on the
`x`-slice. -/
@[simp]
theorem partialX_iterate_apply (n : ℕ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    (partialX^[n] f) x y t = deriv^[n] (fun x' ↦ f x' y t) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', partialX_apply, Function.iterate_succ_apply']
    congr 1; ext x'; exact ih x'

/-- Restriction of a 3D neighborhood germ equality to the `x`-slice. -/
theorem eventuallyEq_sliceX {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : uncurry3 f =ᶠ[𝓝 (x, y, t)] uncurry3 g) :
    (fun x' ↦ f x' y t) =ᶠ[𝓝 x] (fun x' ↦ g x' y t) :=
  (continuousAt_id.prodMk continuousAt_const :
    ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x).eventually h

/-- Restriction of a 3D neighborhood germ equality to the `y`-slice. -/
theorem eventuallyEq_sliceY {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : uncurry3 f =ᶠ[𝓝 (x, y, t)] uncurry3 g) :
    (fun y' ↦ f x y' t) =ᶠ[𝓝 y] (fun y' ↦ g x y' t) :=
  (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const) :
    ContinuousAt (fun y' : ℝ ↦ (x, y', t)) y).eventually h

/-- Restriction of a 3D neighborhood germ equality to the `t`-slice. -/
theorem eventuallyEq_sliceT {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : uncurry3 f =ᶠ[𝓝 (x, y, t)] uncurry3 g) :
    (fun t' ↦ f x y t') =ᶠ[𝓝 t] (fun t' ↦ g x y t') :=
  (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id) :
    ContinuousAt (fun t' : ℝ ↦ (x, y, t')) t).eventually h

private lemma deriv_iterate_eventuallyEq {f g : ℝ → ℝ} {x : ℝ} (n : ℕ) (h : f =ᶠ[𝓝 x] g) :
    deriv^[n] f =ᶠ[𝓝 x] deriv^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [Function.iterate_succ_apply'] using ih.deriv

/-- One-dimensional germ congruence for `partialX`. -/
theorem partialX_congr_slice {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : (fun x' ↦ f x' y t) =ᶠ[𝓝 x] (fun x' ↦ g x' y t)) :
    partialX f x y t = partialX g x y t := h.deriv_eq

/-- One-dimensional germ congruence for `partialY`. -/
theorem partialY_congr_slice {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : (fun y' ↦ f x y' t) =ᶠ[𝓝 y] (fun y' ↦ g x y' t)) :
    partialY f x y t = partialY g x y t := h.deriv_eq

/-- One-dimensional germ congruence for `partialT`. -/
theorem partialT_congr_slice {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : (fun t' ↦ f x y t') =ᶠ[𝓝 t] (fun t' ↦ g x y t')) :
    partialT f x y t = partialT g x y t := h.deriv_eq

/-- Three-dimensional neighborhood germ congruence for `partialX`. -/
theorem partialX_congr_nhds {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : uncurry3 f =ᶠ[𝓝 (x, y, t)] uncurry3 g) :
    partialX f x y t = partialX g x y t := (eventuallyEq_sliceX h).deriv_eq

/-- Three-dimensional neighborhood germ congruence for `partialY`. -/
theorem partialY_congr_nhds {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : uncurry3 f =ᶠ[𝓝 (x, y, t)] uncurry3 g) :
    partialY f x y t = partialY g x y t := (eventuallyEq_sliceY h).deriv_eq

/-- Three-dimensional neighborhood germ congruence for `partialT`. -/
theorem partialT_congr_nhds {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : uncurry3 f =ᶠ[𝓝 (x, y, t)] uncurry3 g) :
    partialT f x y t = partialT g x y t := (eventuallyEq_sliceT h).deriv_eq

/-- Three-dimensional neighborhood germ congruence for iterated `partialX`. -/
theorem partialX_iterate_congr_nhds {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (n : ℕ)
    (h : uncurry3 f =ᶠ[𝓝 (x, y, t)] uncurry3 g) :
    (partialX^[n] f) x y t = (partialX^[n] g) x y t := by
  simp only [partialX_iterate_apply]
  exact (deriv_iterate_eventuallyEq n (eventuallyEq_sliceX h)).self_of_nhds

private noncomputable def dirDeriv (w : ℝ × ℝ × ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  fderiv ℝ (uncurry3 f) (x, y, t) w

private lemma hasDerivAt_sliceX_of_differentiableAt {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun x' ↦ f x' y t) (fderiv ℝ (uncurry3 f) (x, y, t) (1, 0, 0)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x (l := uncurry3 f)
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x (y, t)) :
      HasDerivAt (fun x' : ℝ ↦ (x', y, t)) (1, 0, 0) x)

private lemma hasDerivAt_sliceY_of_differentiableAt {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun y' ↦ f x y' t) (fderiv ℝ (uncurry3 f) (x, y, t) (0, 1, 0)) y :=
  hf.hasFDerivAt.comp_hasDerivAt y (l := uncurry3 f)
    ((hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y t)) :
      HasDerivAt (fun y' : ℝ ↦ (x, y', t)) (0, 1, 0) y)

private lemma hasDerivAt_sliceT_of_differentiableAt {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun t' ↦ f x y t') (fderiv ℝ (uncurry3 f) (x, y, t) (0, 0, 1)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (l := uncurry3 f)
    ((hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t)) :
      HasDerivAt (fun t' : ℝ ↦ (x, y, t')) (0, 0, 1) t)

/-- `C^n` smoothness of `uncurry3 f` at `(x, y, t)` restricts to the `x`-slice. -/
theorem contDiffAt_sliceX {n : ℕ∞ω} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ n (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ n (fun x' ↦ f x' y t) x :=
  hf.comp x (contDiffAt_id.prodMk contDiffAt_const)

/-- `C^n` smoothness of `uncurry3 f` at `(x, y, t)` restricts to the `y`-slice. -/
theorem contDiffAt_sliceY {n : ℕ∞ω} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ n (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ n (fun y' ↦ f x y' t) y :=
  hf.comp y (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

/-- `C^n` smoothness of `uncurry3 f` at `(x, y, t)` restricts to the `t`-slice. -/
theorem contDiffAt_sliceT {n : ℕ∞ω} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ n (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ n (fun t' ↦ f x y t') t :=
  ContDiffAt.comp t (g := uncurry3 f) hf
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

/-- Differentiability of `uncurry3 f` at `(x, y, t)` implies differentiability of the `x`-slice. -/
theorem differentiableAt_sliceX_of_differentiableAt {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    DifferentiableAt ℝ (fun x' ↦ f x' y t) x :=
  (hasDerivAt_sliceX_of_differentiableAt hf).differentiableAt

/-- Differentiability of `uncurry3 f` at `(x, y, t)` implies differentiability of the `y`-slice. -/
theorem differentiableAt_sliceY_of_differentiableAt {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    DifferentiableAt ℝ (fun y' ↦ f x y' t) y :=
  (hasDerivAt_sliceY_of_differentiableAt hf).differentiableAt

/-- Differentiability of `uncurry3 f` at `(x, y, t)` implies differentiability of the `t`-slice. -/
theorem differentiableAt_sliceT_of_differentiableAt {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    DifferentiableAt ℝ (fun t' ↦ f x y t') t :=
  (hasDerivAt_sliceT_of_differentiableAt hf).differentiableAt

/-- Smoothness of `uncurry3 f` at `(x, y, t)` implies differentiability of the `x`-slice. -/
theorem differentiableAt_sliceX {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) : DifferentiableAt ℝ (fun x' ↦ f x' y t) x :=
  (contDiffAt_sliceX hf).differentiableAt (by simp)

/-- Smoothness of `uncurry3 f` at `(x, y, t)` implies differentiability of the `y`-slice. -/
theorem differentiableAt_sliceY {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) : DifferentiableAt ℝ (fun y' ↦ f x y' t) y :=
  (contDiffAt_sliceY hf).differentiableAt (by simp)

/-- Smoothness of `uncurry3 f` at `(x, y, t)` implies differentiability of the `t`-slice. -/
theorem differentiableAt_sliceT {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) : DifferentiableAt ℝ (fun t' ↦ f x y t') t :=
  (contDiffAt_sliceT hf).differentiableAt (by simp)

private lemma contDiffAt_dirDeriv {m n : ℕ∞ω} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (w : ℝ × ℝ × ℝ)
    (hf : ContDiffAt ℝ n (uncurry3 f) (x, y, t)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (uncurry3 (dirDeriv w f)) (x, y, t) :=
  (ContinuousLinearMap.apply ℝ ℝ w).contDiff.contDiffAt.comp (x, y, t) (hf.fderiv_right hmn)

private lemma eventuallyEq_partialX_dirDeriv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h1 : ContDiffAt ℝ 1 (uncurry3 f) (x, y, t)) :
    uncurry3 (partialX f) =ᶠ[𝓝 (x, y, t)] uncurry3 (dirDeriv (1, 0, 0) f) := by
  filter_upwards [h1.eventually (by simp)] with q hq
  exact (hasDerivAt_sliceX_of_differentiableAt (hq.differentiableAt one_ne_zero)).deriv

private lemma eventuallyEq_partialY_dirDeriv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h1 : ContDiffAt ℝ 1 (uncurry3 f) (x, y, t)) :
    uncurry3 (partialY f) =ᶠ[𝓝 (x, y, t)] uncurry3 (dirDeriv (0, 1, 0) f) := by
  filter_upwards [h1.eventually (by simp)] with q hq
  exact (hasDerivAt_sliceY_of_differentiableAt (hq.differentiableAt one_ne_zero)).deriv

private lemma eventuallyEq_partialT_dirDeriv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h1 : ContDiffAt ℝ 1 (uncurry3 f) (x, y, t)) :
    uncurry3 (partialT f) =ᶠ[𝓝 (x, y, t)] uncurry3 (dirDeriv (0, 0, 1) f) := by
  filter_upwards [h1.eventually (by simp)] with q hq
  exact (hasDerivAt_sliceT_of_differentiableAt (hq.differentiableAt one_ne_zero)).deriv

private lemma contDiffAt_partialX_of_le {m n : ℕ∞ω} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ n (uncurry3 f) (x, y, t)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (uncurry3 (partialX f)) (x, y, t) :=
  (contDiffAt_dirDeriv (1, 0, 0) hf hmn).congr_of_eventuallyEq
    (eventuallyEq_partialX_dirDeriv (hf.of_le ((le_add_of_nonneg_left bot_le).trans hmn)))

private lemma contDiffAt_partialY_of_le {m n : ℕ∞ω} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ n (uncurry3 f) (x, y, t)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (uncurry3 (partialY f)) (x, y, t) :=
  (contDiffAt_dirDeriv (0, 1, 0) hf hmn).congr_of_eventuallyEq
    (eventuallyEq_partialY_dirDeriv (hf.of_le ((le_add_of_nonneg_left bot_le).trans hmn)))

private lemma contDiffAt_partialT_of_le {m n : ℕ∞ω} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ n (uncurry3 f) (x, y, t)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (uncurry3 (partialT f)) (x, y, t) :=
  (contDiffAt_dirDeriv (0, 0, 1) hf hmn).congr_of_eventuallyEq
    (eventuallyEq_partialT_dirDeriv (hf.of_le ((le_add_of_nonneg_left bot_le).trans hmn)))

private lemma contDiffAt_partialX_iterate_nat (n k : ℕ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + n : ℕ) (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ k (uncurry3 (partialX^[n] f)) (x, y, t) := by
  induction n generalizing f k with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih k (contDiffAt_partialX_of_le hf (by norm_cast))

/-- `partialX` preserves `C^∞` smoothness at `(x, y, t)`. -/
theorem contDiffAt_partialX {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ ∞ (uncurry3 (partialX f)) (x, y, t) := contDiffAt_partialX_of_le hf (by simp)

/-- `partialY` preserves `C^∞` smoothness at `(x, y, t)`. -/
theorem contDiffAt_partialY {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ ∞ (uncurry3 (partialY f)) (x, y, t) := contDiffAt_partialY_of_le hf (by simp)

/-- `partialT` preserves `C^∞` smoothness at `(x, y, t)`. -/
theorem contDiffAt_partialT {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ ∞ (uncurry3 (partialT f)) (x, y, t) := contDiffAt_partialT_of_le hf (by simp)

/-- Iterated `partialX` preserves `C^∞` smoothness at `(x, y, t)`. -/
theorem contDiffAt_partialX_iterate (n : ℕ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ ∞ (uncurry3 (partialX^[n] f)) (x, y, t) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact contDiffAt_partialX ih

/-- `partialX` preserves global `C^∞` smoothness. -/
theorem contDiff_partialX {f : ℝ → ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (uncurry3 f)) :
    ContDiff ℝ ∞ (uncurry3 (partialX f)) :=
  contDiff_iff_contDiffAt.mpr fun ⟨_, _, _⟩ ↦ contDiffAt_partialX hf.contDiffAt

/-- `partialY` preserves global `C^∞` smoothness. -/
theorem contDiff_partialY {f : ℝ → ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (uncurry3 f)) :
    ContDiff ℝ ∞ (uncurry3 (partialY f)) :=
  contDiff_iff_contDiffAt.mpr fun ⟨_, _, _⟩ ↦ contDiffAt_partialY hf.contDiffAt

/-- `partialT` preserves global `C^∞` smoothness. -/
theorem contDiff_partialT {f : ℝ → ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (uncurry3 f)) :
    ContDiff ℝ ∞ (uncurry3 (partialT f)) :=
  contDiff_iff_contDiffAt.mpr fun ⟨_, _, _⟩ ↦ contDiffAt_partialT hf.contDiffAt

/-- Iterated `partialX` preserves global `C^∞` smoothness. -/
theorem contDiff_partialX_iterate (n : ℕ) {f : ℝ → ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (uncurry3 f)) :
    ContDiff ℝ ∞ (uncurry3 (partialX^[n] f)) :=
  contDiff_iff_contDiffAt.mpr fun ⟨_, _, _⟩ ↦ contDiffAt_partialX_iterate n hf.contDiffAt

private lemma sndFDeriv_dirDeriv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) (w : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (uncurry3 (dirDeriv w f)) (x, y, t) ∧
      ∀ v : ℝ × ℝ × ℝ, dirDeriv v (dirDeriv w f) x y t =
        fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) v w := by
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ev : ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hd : HasFDerivAt (uncurry3 (dirDeriv w f))
      (ev.comp (fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t))) (x, y, t) :=
    ev.hasFDerivAt.comp (x, y, t) hf'.hasFDerivAt
  exact ⟨hd.differentiableAt, fun v ↦ by rw [dirDeriv, hd.fderiv]; rfl⟩

private lemma partialX_partialY_comm_two {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialX (partialY f) x y t = partialY (partialX f) x y t := by
  have h1 := hf.of_le (m := 1) (by norm_num)
  obtain ⟨hdY, hfY⟩ := sndFDeriv_dirDeriv hf (0, 1, 0)
  obtain ⟨hdX, hfX⟩ := sndFDeriv_dirDeriv hf (1, 0, 0)
  rw [partialX_congr_nhds (eventuallyEq_partialY_dirDeriv h1), partialX_apply,
    (hasDerivAt_sliceX_of_differentiableAt hdY).deriv, ← dirDeriv, hfY,
    partialY_congr_nhds (eventuallyEq_partialX_dirDeriv h1), partialY_apply,
    (hasDerivAt_sliceY_of_differentiableAt hdX).deriv, ← dirDeriv, hfX]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (1, 0, 0) (0, 1, 0)

private lemma partialX_partialT_comm_two {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialX (partialT f) x y t = partialT (partialX f) x y t := by
  have h1 := hf.of_le (m := 1) (by norm_num)
  obtain ⟨hdT, hfT⟩ := sndFDeriv_dirDeriv hf (0, 0, 1)
  obtain ⟨hdX, hfX⟩ := sndFDeriv_dirDeriv hf (1, 0, 0)
  rw [partialX_congr_nhds (eventuallyEq_partialT_dirDeriv h1), partialX_apply,
    (hasDerivAt_sliceX_of_differentiableAt hdT).deriv, ← dirDeriv, hfT,
    partialT_congr_nhds (eventuallyEq_partialX_dirDeriv h1), partialT_apply,
    (hasDerivAt_sliceT_of_differentiableAt hdX).deriv, ← dirDeriv, hfX]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (1, 0, 0) (0, 0, 1)

private lemma partialY_partialT_comm_two {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialY (partialT f) x y t = partialT (partialY f) x y t := by
  have h1 := hf.of_le (m := 1) (by norm_num)
  obtain ⟨hdT, hfT⟩ := sndFDeriv_dirDeriv hf (0, 0, 1)
  obtain ⟨hdY, hfY⟩ := sndFDeriv_dirDeriv hf (0, 1, 0)
  rw [partialY_congr_nhds (eventuallyEq_partialT_dirDeriv h1), partialY_apply,
    (hasDerivAt_sliceY_of_differentiableAt hdT).deriv, ← dirDeriv, hfT,
    partialT_congr_nhds (eventuallyEq_partialY_dirDeriv h1), partialT_apply,
    (hasDerivAt_sliceT_of_differentiableAt hdY).deriv, ← dirDeriv, hfY]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (0, 1, 0) (0, 0, 1)

/-- Schwarz mixed-partial commutation between `partialX` and `partialY` at a smooth point. -/
theorem partialX_partialY_comm {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    partialX (partialY f) x y t = partialY (partialX f) x y t :=
  partialX_partialY_comm_two (hf.of_le (by simp))

/-- Schwarz mixed-partial commutation between `partialX` and `partialT` at a smooth point. -/
theorem partialX_partialT_comm {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    partialX (partialT f) x y t = partialT (partialX f) x y t :=
  partialX_partialT_comm_two (hf.of_le (by simp))

/-- Schwarz mixed-partial commutation between `partialY` and `partialT` at a smooth point. -/
theorem partialY_partialT_comm {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    partialY (partialT f) x y t = partialT (partialY f) x y t :=
  partialY_partialT_comm_two (hf.of_le (by simp))

private lemma partialX_iterate_partialY_comm_nat (n : ℕ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    (partialX^[n] (partialY f)) x y t = partialY (partialX^[n] f) x y t := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hev : (fun x' ↦ (partialX^[n] (partialY f)) x' y t) =ᶠ[𝓝 x]
        (fun x' ↦ partialY (partialX^[n] f) x' y t) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const :
        ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x).eventually (hf.eventually (by simp))] with
          x' hx'
      exact ih (hx'.of_le (by norm_cast; omega))
    rw [partialX_congr_slice hev]
    exact partialX_partialY_comm_two (contDiffAt_partialX_iterate_nat n 2
      (hf.of_le (by norm_cast; omega)))

private lemma partialX_iterate_partialT_comm_nat (n : ℕ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    (partialX^[n] (partialT f)) x y t = partialT (partialX^[n] f) x y t := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hev : (fun x' ↦ (partialX^[n] (partialT f)) x' y t) =ᶠ[𝓝 x]
        (fun x' ↦ partialT (partialX^[n] f) x' y t) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const :
        ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x).eventually (hf.eventually (by simp))] with
          x' hx'
      exact ih (hx'.of_le (by norm_cast; omega))
    rw [partialX_congr_slice hev]
    exact partialX_partialT_comm_two (contDiffAt_partialX_iterate_nat n 2
      (hf.of_le (by norm_cast; omega)))

/-- Iterated `partialX` commutes with `partialY` at a smooth point. -/
theorem partialX_iterate_partialY_comm (n : ℕ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    (partialX^[n] (partialY f)) x y t = partialY (partialX^[n] f) x y t :=
  partialX_iterate_partialY_comm_nat n (hf.of_le (by simp))

/-- Iterated `partialX` commutes with `partialT` at a smooth point. -/
theorem partialX_iterate_partialT_comm (n : ℕ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    (partialX^[n] (partialT f)) x y t = partialT (partialX^[n] f) x y t :=
  partialX_iterate_partialT_comm_nat n (hf.of_le (by simp))

/-- Purely temporal factors pull out of `partialX` without any smoothness assumption on `g`. -/
theorem partialX_time_mul (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialX (fun x' y' t' ↦ g t' * f x' y' t') x y t = g t * partialX f x y t := by
  simp only [partialX_apply, deriv_const_mul_field]

/-- Purely temporal factors pull out of iterated `partialX` without any assumption on `g`. -/
theorem partialX_iterate_time_mul (n : ℕ) (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    (partialX^[n] (fun x' y' t' ↦ g t' * f x' y' t')) x y t = g t * (partialX^[n] f) x y t := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', partialX_apply]
    simp_rw [ih]; rw [deriv_const_mul_field, partialX_apply]

/-- Purely temporal factors pull out of `partialY` without any smoothness assumption on `g`. -/
theorem partialY_time_mul (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialY (fun x' y' t' ↦ g t' * f x' y' t') x y t = g t * partialY f x y t := by
  simp only [partialY_apply, deriv_const_mul_field]

/-- A product `t' ↦ g t' * f x y t'` of a differentiable temporal factor and a smooth 3D field is
differentiable at `t`. -/
theorem differentiableAt_time_mul {g : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    DifferentiableAt ℝ (fun t' ↦ g t' * f x y t') t :=
  hg.mul (differentiableAt_sliceT hf)

/-- Product rule for `partialT` on a purely temporal factor `g` times a smooth 3D field `f`. -/
theorem partialT_time_mul {g : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    partialT (fun x' y' t' ↦ g t' * f x' y' t') x y t =
      deriv g t * f x y t + g t * partialT f x y t := by
  simpa only [partialT_apply] using deriv_fun_mul hg (differentiableAt_sliceT hf)

/-- Mixed-partial commutation between `partialX` and `partialT` on `g(t) * f(x, y, t)` requiring
only `DifferentiableAt ℝ g t` and smoothness of `f` at `(x, y, t)`. -/
theorem partialX_partialT_time_mul {g : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    partialX (partialT (fun x' y' t' ↦ g t' * f x' y' t')) x y t =
      partialT (partialX (fun x' y' t' ↦ g t' * f x' y' t')) x y t := by
  have hf1 : ContDiffAt ℝ 1 (uncurry3 f) (x, y, t) := hf.of_le (by simp)
  have hev : (fun x' ↦ partialT (fun x'' y'' t' ↦ g t' * f x'' y'' t') x' y t) =ᶠ[𝓝 x]
      (fun x' ↦ deriv g t * f x' y t + g t * partialT f x' y t) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const :
      ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x).eventually (hf1.eventually (by simp))] with
        x' hx'
    have hft : DifferentiableAt ℝ (fun t' ↦ f x' y t') t :=
      differentiableAt_sliceT_of_differentiableAt (hx'.differentiableAt one_ne_zero)
    exact (deriv_fun_mul hg hft : deriv (fun t' ↦ g t' * f x' y t') t = _)
  rw [partialX_apply, hev.deriv_eq,
    deriv_fun_add ((differentiableAt_sliceX hf).const_mul _)
      ((differentiableAt_sliceX (contDiffAt_partialT hf)).const_mul _),
    deriv_const_mul_field, deriv_const_mul_field, ← partialX_apply, ← partialX_apply,
    partialX_partialT_comm hf]
  have hrhs : partialT (partialX (fun x' y' t' ↦ g t' * f x' y' t')) x y t =
      partialT (fun x' y' t' ↦ g t' * partialX f x' y' t') x y t := by
    simp only [partialT_apply, partialX_time_mul]
  rw [hrhs, partialT_time_mul hg (contDiffAt_partialX hf)]

/-- Mixed-partial commutation between `partialY` and `partialT` on `g(t) * f(x, y, t)` requiring
only `DifferentiableAt ℝ g t` and smoothness of `f` at `(x, y, t)`. -/
theorem partialY_partialT_time_mul {g : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hf : ContDiffAt ℝ ∞ (uncurry3 f) (x, y, t)) :
    partialY (partialT (fun x' y' t' ↦ g t' * f x' y' t')) x y t =
      partialT (partialY (fun x' y' t' ↦ g t' * f x' y' t')) x y t := by
  have hf1 : ContDiffAt ℝ 1 (uncurry3 f) (x, y, t) := hf.of_le (by simp)
  have hev : (fun y' ↦ partialT (fun x'' y'' t' ↦ g t' * f x'' y'' t') x y' t) =ᶠ[𝓝 y]
      (fun y' ↦ deriv g t * f x y' t + g t * partialT f x y' t) := by
    filter_upwards [(continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const) :
      ContinuousAt (fun y' : ℝ ↦ (x, y', t)) y).eventually (hf1.eventually (by simp))] with
        y' hy'
    have hft : DifferentiableAt ℝ (fun t' ↦ f x y' t') t :=
      differentiableAt_sliceT_of_differentiableAt (hy'.differentiableAt one_ne_zero)
    exact (deriv_fun_mul hg hft : deriv (fun t' ↦ g t' * f x y' t') t = _)
  rw [partialY_apply, hev.deriv_eq,
    deriv_fun_add ((differentiableAt_sliceY hf).const_mul _)
      ((differentiableAt_sliceY (contDiffAt_partialT hf)).const_mul _),
    deriv_const_mul_field, deriv_const_mul_field, ← partialY_apply, ← partialY_apply,
    partialY_partialT_comm hf]
  have hrhs : partialT (partialY (fun x' y' t' ↦ g t' * f x' y' t')) x y t =
      partialT (fun x' y' t' ↦ g t' * partialY f x' y' t') x y t := by
    simp only [partialT_apply, partialY_time_mul]
  rw [hrhs, partialT_time_mul hg (contDiffAt_partialY hf)]

end SliceCalculus

/-! ### Damping/Forcing Coefficients and the (2+1)-Dimensional DFCB System -/

section DfcbSystem

/-- Nonlinearity scaling coefficient `P(t) = 1 / Λ(t)` in the DFCB system. -/
noncomputable def coeffP (Λ : ℝ → ℝ) (t : ℝ) : ℝ := 1 / Λ t

theorem coeffP_def (Λ : ℝ → ℝ) : coeffP Λ = fun t ↦ 1 / Λ t := rfl

@[simp, grind =]
theorem coeffP_apply (Λ : ℝ → ℝ) (t : ℝ) : coeffP Λ t = 1 / Λ t := rfl

/-- Linear transport coefficient `R(t) = -H(t) / Λ(t)` in the DFCB system. -/
noncomputable def coeffR (H Λ : ℝ → ℝ) (t : ℝ) : ℝ := -H t / Λ t

theorem coeffR_def (H Λ : ℝ → ℝ) : coeffR H Λ = fun t ↦ -H t / Λ t := rfl

@[simp, grind =]
theorem coeffR_apply (H Λ : ℝ → ℝ) (t : ℝ) : coeffR H Λ t = -H t / Λ t := rfl

/-- Damping coefficient `S(t) = Λ'(t) / Λ(t)` in the DFCB system. -/
noncomputable def coeffS (Λ : ℝ → ℝ) (t : ℝ) : ℝ := deriv Λ t / Λ t

theorem coeffS_def (Λ : ℝ → ℝ) : coeffS Λ = fun t ↦ deriv Λ t / Λ t := rfl

@[simp, grind =]
theorem coeffS_apply (Λ : ℝ → ℝ) (t : ℝ) : coeffS Λ t = deriv Λ t / Λ t := rfl

/-- Forcing term `T(t) = H'(t) - S(t) H(t)` in the DFCB system. -/
noncomputable def coeffT (H Λ : ℝ → ℝ) (t : ℝ) : ℝ := deriv H t - coeffS Λ t * H t

theorem coeffT_def (H Λ : ℝ → ℝ) : coeffT H Λ = fun t ↦ deriv H t - coeffS Λ t * H t := rfl

@[simp, grind =]
theorem coeffT_apply (H Λ : ℝ → ℝ) (t : ℝ) : coeffT H Λ t = deriv H t - coeffS Λ t * H t := rfl

/-- Pointwise residual of the first equation `u_t - 2 u_y + (3/2) u_{xx} - 3 v_x - S u - T`
of the `(2+1)`-dimensional damping forcing coupled Burgers system. -/
noncomputable def dfcbEq1Residual (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT u x y t - 2 * partialY u x y t + (3 / 2 : ℝ) * partialX (partialX u) x y t -
    3 * partialX v x y t - coeffS Λ t * u x y t - coeffT H Λ t

theorem dfcbEq1Residual_def (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) :
    dfcbEq1Residual H Λ u v = fun x y t ↦
      partialT u x y t - 2 * partialY u x y t + (3 / 2 : ℝ) * partialX (partialX u) x y t -
        3 * partialX v x y t - coeffS Λ t * u x y t - coeffT H Λ t := rfl

@[simp, grind =]
theorem dfcbEq1Residual_apply (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dfcbEq1Residual H Λ u v x y t =
      partialT u x y t - 2 * partialY u x y t + (3 / 2 : ℝ) * partialX (partialX u) x y t -
        3 * partialX v x y t - coeffS Λ t * u x y t - coeffT H Λ t := rfl

/-- Pointwise residual of the second equation
`v_t - 2 v_y - u_y + u_{xxx} + P u u_x - (3/2) v_{xx} + R u_x - S v - T`
of the `(2+1)`-dimensional damping forcing coupled Burgers system. -/
noncomputable def dfcbEq2Residual (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT v x y t - 2 * partialY v x y t - partialY u x y t +
    partialX (partialX (partialX u)) x y t + coeffP Λ t * u x y t * partialX u x y t -
    (3 / 2 : ℝ) * partialX (partialX v) x y t + coeffR H Λ t * partialX u x y t -
    coeffS Λ t * v x y t - coeffT H Λ t

theorem dfcbEq2Residual_def (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) :
    dfcbEq2Residual H Λ u v = fun x y t ↦
      partialT v x y t - 2 * partialY v x y t - partialY u x y t +
        partialX (partialX (partialX u)) x y t + coeffP Λ t * u x y t * partialX u x y t -
        (3 / 2 : ℝ) * partialX (partialX v) x y t + coeffR H Λ t * partialX u x y t -
        coeffS Λ t * v x y t - coeffT H Λ t := rfl

@[simp, grind =]
theorem dfcbEq2Residual_apply (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dfcbEq2Residual H Λ u v x y t =
      partialT v x y t - 2 * partialY v x y t - partialY u x y t +
        partialX (partialX (partialX u)) x y t + coeffP Λ t * u x y t * partialX u x y t -
        (3 / 2 : ℝ) * partialX (partialX v) x y t + coeffR H Λ t * partialX u x y t -
        coeffS Λ t * v x y t - coeffT H Λ t := rfl

/-- Neighborhood germ congruence for `dfcbEq1Residual`. -/
theorem dfcbEq1Residual_congr_nhds {H Λ : ℝ → ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : uncurry3 u₁ =ᶠ[𝓝 (x, y, t)] uncurry3 u₂)
    (hv : uncurry3 v₁ =ᶠ[𝓝 (x, y, t)] uncurry3 v₂) :
    dfcbEq1Residual H Λ u₁ v₁ x y t = dfcbEq1Residual H Λ u₂ v₂ x y t := by
  have hu0 : u₁ x y t = u₂ x y t := hu.self_of_nhds
  have huxx : partialX (partialX u₁) x y t = partialX (partialX u₂) x y t :=
    partialX_iterate_congr_nhds 2 hu
  rw [dfcbEq1Residual_apply, dfcbEq1Residual_apply, partialT_congr_nhds hu,
    partialY_congr_nhds hu, huxx, partialX_congr_nhds hv, hu0]

/-- Neighborhood germ congruence for `dfcbEq2Residual`. -/
theorem dfcbEq2Residual_congr_nhds {H Λ : ℝ → ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : uncurry3 u₁ =ᶠ[𝓝 (x, y, t)] uncurry3 u₂)
    (hv : uncurry3 v₁ =ᶠ[𝓝 (x, y, t)] uncurry3 v₂) :
    dfcbEq2Residual H Λ u₁ v₁ x y t = dfcbEq2Residual H Λ u₂ v₂ x y t := by
  have hu0 : u₁ x y t = u₂ x y t := hu.self_of_nhds
  have hv0 : v₁ x y t = v₂ x y t := hv.self_of_nhds
  have huxxx : partialX (partialX (partialX u₁)) x y t =
      partialX (partialX (partialX u₂)) x y t := partialX_iterate_congr_nhds 3 hu
  have hvxx : partialX (partialX v₁) x y t = partialX (partialX v₂) x y t :=
    partialX_iterate_congr_nhds 2 hv
  rw [dfcbEq2Residual_apply, dfcbEq2Residual_apply, partialT_congr_nhds hv,
    partialY_congr_nhds hv, partialY_congr_nhds hu, huxxx, hu0, partialX_congr_nhds hu, hvxx, hv0]

/-- Pointwise classical solution predicate for the `(2+1)`-dimensional DFCB system at `(x, y, t)`,
including nonvanishing of `Λ(t)`, differentiability of `H` and `Λ`, coordinate slice regularity of
`u` and `v` matching the highest partial derivatives in the PDE, and vanishing of both residuals. -/
def IsDfcbSolutionAt (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  Λ t ≠ 0 ∧ DifferentiableAt ℝ H t ∧ DifferentiableAt ℝ Λ t ∧
    DifferentiableAt ℝ (fun t' ↦ u x y t') t ∧ DifferentiableAt ℝ (fun y' ↦ u x y' t) y ∧
    ContDiffAt ℝ 3 (fun x' ↦ u x' y t) x ∧ DifferentiableAt ℝ (fun t' ↦ v x y t') t ∧
    DifferentiableAt ℝ (fun y' ↦ v x y' t) y ∧ ContDiffAt ℝ 2 (fun x' ↦ v x' y t) x ∧
    dfcbEq1Residual H Λ u v x y t = 0 ∧ dfcbEq2Residual H Λ u v x y t = 0

theorem isDfcbSolutionAt_def (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsDfcbSolutionAt H Λ u v x y t =
      (Λ t ≠ 0 ∧ DifferentiableAt ℝ H t ∧ DifferentiableAt ℝ Λ t ∧
        DifferentiableAt ℝ (fun t' ↦ u x y t') t ∧ DifferentiableAt ℝ (fun y' ↦ u x y' t) y ∧
        ContDiffAt ℝ 3 (fun x' ↦ u x' y t) x ∧ DifferentiableAt ℝ (fun t' ↦ v x y t') t ∧
        DifferentiableAt ℝ (fun y' ↦ v x y' t) y ∧ ContDiffAt ℝ 2 (fun x' ↦ v x' y t) x ∧
        dfcbEq1Residual H Λ u v x y t = 0 ∧ dfcbEq2Residual H Λ u v x y t = 0) := rfl

@[grind =]
theorem isDfcbSolutionAt_iff (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsDfcbSolutionAt H Λ u v x y t ↔
      Λ t ≠ 0 ∧ DifferentiableAt ℝ H t ∧ DifferentiableAt ℝ Λ t ∧
        DifferentiableAt ℝ (fun t' ↦ u x y t') t ∧ DifferentiableAt ℝ (fun y' ↦ u x y' t) y ∧
        ContDiffAt ℝ 3 (fun x' ↦ u x' y t) x ∧ DifferentiableAt ℝ (fun t' ↦ v x y t') t ∧
        DifferentiableAt ℝ (fun y' ↦ v x y' t) y ∧ ContDiffAt ℝ 2 (fun x' ↦ v x' y t) x ∧
        dfcbEq1Residual H Λ u v x y t = 0 ∧ dfcbEq2Residual H Λ u v x y t = 0 := Iff.rfl

/-- Neighborhood germ congruence for `IsDfcbSolutionAt`. -/
theorem IsDfcbSolutionAt.congr_nhds {H Λ : ℝ → ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : IsDfcbSolutionAt H Λ u₁ v₁ x y t)
    (hu : uncurry3 u₁ =ᶠ[𝓝 (x, y, t)] uncurry3 u₂)
    (hv : uncurry3 v₁ =ᶠ[𝓝 (x, y, t)] uncurry3 v₂) :
    IsDfcbSolutionAt H Λ u₂ v₂ x y t := by
  rcases h with ⟨hΛ0, hH, hΛ, hut, huy, hux, hvt, hvy, hvx, hres1, hres2⟩
  refine ⟨hΛ0, hH, hΛ, hut.congr_of_eventuallyEq (eventuallyEq_sliceT hu.symm),
    huy.congr_of_eventuallyEq (eventuallyEq_sliceY hu.symm),
    hux.congr_of_eventuallyEq (eventuallyEq_sliceX hu.symm),
    hvt.congr_of_eventuallyEq (eventuallyEq_sliceT hv.symm),
    hvy.congr_of_eventuallyEq (eventuallyEq_sliceY hv.symm),
    hvx.congr_of_eventuallyEq (eventuallyEq_sliceX hv.symm), ?_, ?_⟩
  · rwa [← dfcbEq1Residual_congr_nhds hu hv]
  · rwa [← dfcbEq2Residual_congr_nhds hu hv]

/-- Constructs `IsDfcbSolutionAt` from `C^∞` smoothness of `u` and `v` at `(x, y, t)` together
with coefficient regularity and vanishing of both DFCB residuals. -/
theorem isDfcbSolutionAt_of_contDiffAt {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hΛ0 : Λ t ≠ 0) (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t)
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hv : ContDiffAt ℝ ∞ (uncurry3 v) (x, y, t))
    (hres1 : dfcbEq1Residual H Λ u v x y t = 0)
    (hres2 : dfcbEq2Residual H Λ u v x y t = 0) :
    IsDfcbSolutionAt H Λ u v x y t :=
  ⟨hΛ0, hH, hΛ, differentiableAt_sliceT hu, differentiableAt_sliceY hu,
    (contDiffAt_sliceX hu).of_le (by simp), differentiableAt_sliceT hv,
    differentiableAt_sliceY hv, (contDiffAt_sliceX hv).of_le (by simp), hres1, hres2⟩

/-- Global classical solution predicate for the `(2+1)`-dimensional DFCB system on `ℝ³`. -/
def IsDfcbSolution (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, IsDfcbSolutionAt H Λ u v x y t

theorem isDfcbSolution_def (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) :
    IsDfcbSolution H Λ u v = ∀ x y t, IsDfcbSolutionAt H Λ u v x y t := rfl

@[simp, grind =]
theorem isDfcbSolution_iff (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) :
    IsDfcbSolution H Λ u v ↔ ∀ x y t, IsDfcbSolutionAt H Λ u v x y t := Iff.rfl

/-- The spatially homogeneous background fields `u(x, y, t) = H(t)` and `v(x, y, t) = H(t)` solve
the DFCB system pointwise whenever `Λ(t) ≠ 0` and `H, Λ` are differentiable at `t`. -/
theorem isDfcbSolutionAt_seed {H Λ : ℝ → ℝ} {x y t : ℝ}
    (hΛ0 : Λ t ≠ 0) (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) :
    IsDfcbSolutionAt H Λ (fun _ _ t' ↦ H t') (fun _ _ t' ↦ H t') x y t := by
  refine ⟨hΛ0, hH, hΛ, hH, differentiableAt_const _, contDiffAt_const, hH,
    differentiableAt_const _, contDiffAt_const, ?_, ?_⟩
  · simp only [dfcbEq1Residual_apply, partialT_apply, partialY_apply, partialX_apply,
      coeffT_apply, deriv_const]; ring
  · simp only [dfcbEq2Residual_apply, partialT_apply, partialY_apply, partialX_apply,
      coeffT_apply, deriv_const]; ring

/-- Global version of the spatially homogeneous seed solution `u(x, y, t) = H(t)`,
`v(x, y, t) = H(t)` for differentiable `H, Λ` with nowhere-vanishing `Λ`. -/
theorem isDfcbSolution_seed {H Λ : ℝ → ℝ}
    (hΛ0 : ∀ t, Λ t ≠ 0) (hH : Differentiable ℝ H) (hΛ : Differentiable ℝ Λ) :
    IsDfcbSolution H Λ (fun _ _ t' ↦ H t') (fun _ _ t' ↦ H t') :=
  fun _ _ t ↦ isDfcbSolutionAt_seed (hΛ0 t) (hH t) (hΛ t)

/-- Negative non-tautology benchmark: `u = 0`, `v(x, y, t) = x`, `H = 0`, `Λ = 1` does not satisfy
the DFCB system at `(0, 0, 0)` because the `-3 v_x` coupling term yields residual `-3 ≠ 0`. -/
theorem not_isDfcbSolutionAt_zero_linearX :
    ¬ IsDfcbSolutionAt (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun x _ _ ↦ x) 0 0 0 := by
  intro h
  have h1 := h.2.2.2.2.2.2.2.2.2.1
  simp only [dfcbEq1Residual_apply, partialT_apply, partialY_apply, partialX_apply,
    coeffS_apply, coeffT_apply, deriv_const, deriv_id''] at h1
  norm_num at h1

end DfcbSystem

end Papers.arxiv_2601_13634
