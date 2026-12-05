module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Rogers, Adriana C. Briozzo, "Hybrid
   Ermakov-Ray-Reid/Painlevé II Symmetry Reduction: Application to a Class of Moving Boundary
   Problems", arXiv:2605.26939, https://arxiv.org/abs/2605.26939. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coupled mKdV System and Similarity Reduction

This module formalizes under standard Lean axioms the extended two-component coupled modified
Korteweg--de Vries (mKdV) system with de Broglie--Bohm type reciprocal-ratio potentials and
temporal modulation, the similarity coordinate and scaling ansatz, spatial and temporal derivative
chain rules, and the general-exponent scaling expansion identifying `(m, n, μ) = (-1/3, 1/3, -2)`.

## Main declarations

* `Papers.arxiv_2605_26939.coupledFluxFirst`,
  `Papers.arxiv_2605_26939.coupledFluxSecond`: reciprocal-ratio potential terms
  `S(v / u) / (u^2 * v)` and `T(u / v) / (v^2 * u)`.
* `Papers.arxiv_2605_26939.mkdvCoupledFirstResidual`,
  `Papers.arxiv_2605_26939.mkdvCoupledSecondResidual`,
  `Papers.arxiv_2605_26939.IsCoupledMKdVSolutionOn`: PDE residual operators and classical
  nonvanishing open-domain solution predicate for the extended coupled mKdV system.
* `Papers.arxiv_2605_26939.similarityVar`, `Papers.arxiv_2605_26939.similarityAnsatz`,
  `Papers.arxiv_2605_26939.similarityDomain`: similarity coordinate `ξ = x / (t + a)^n`,
  scaling ansatz `(t + a)^m * Φ(x / (t + a)^n)`, and associated open spacetime similarity cone,
  with spatial iterated-derivative and temporal-derivative chain rules.
* `Papers.arxiv_2605_26939.mkdvCoupledFirstResidual_similarityAnsatz`,
  `Papers.arxiv_2605_26939.mkdvCoupledFirstResidual_similarityAnsatz_of_ne_zero`,
  `Papers.arxiv_2605_26939.mkdvCoupledSecondResidual_similarityAnsatz`,
  `Papers.arxiv_2605_26939.scaling_exponents_iff`: general-exponent PDE residual expansions under
  the similarity ansatz and unique balance `(m, n, μ) = (-1 / 3, 1 / 3, -2)` with common power
  `-4 / 3`.

## Source correspondence

`Roger_Briozzo_2026.tex` (lines 102--139):
* Extended coupled two-component mKdV system `\eqref{2.1}`: `coupledFluxFirst`,
  `coupledFluxSecond`, `mkdvCoupledFirstResidual`, `mkdvCoupledSecondResidual`,
  `IsCoupledMKdVSolutionOn`.
* Symmetry reduction ansätze `\eqref{2.2}`--`\eqref{2.3}`: `similarityVar`, `similarityAnsatz`,
  `similarityDomain`, and spatial/temporal chain-rule scaling lemmas.
* Insertion expansion `\eqref{2.4}` and exponent balance `m = -1/3`, `n = 1/3`, `μ = -2`:
  `mkdvCoupledFirstResidual_similarityAnsatz`,
  `mkdvCoupledFirstResidual_similarityAnsatz_of_ne_zero`,
  `mkdvCoupledSecondResidual_similarityAnsatz`, `scaling_exponents_iff`,
  `matched_scaling_exponent`.

## Formalization Notes

None (the reduced third-order ODEs, integration to the hybrid Ermakov--Ray--Reid / Painlevé II
system, and comparison with the printed `\eqref{2.5}` leading term are formalized in
`Papers.arxiv_2605_26939.SymmetryReductionODE`).
-/

@[expose] public section

noncomputable section

open Real Set
open scoped Topology ContDiff

namespace Papers.arxiv_2605_26939

/-! ### Coupled mKdV flux potentials and PDE residuals -/

/-- First reciprocal-ratio potential term `S(v(x) / u(x)) / (u(x)^2 * v(x))` appearing inside the
spatial derivative of the first component of the extended coupled mKdV system. -/
def coupledFluxFirst (S : ℝ → ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  S (v x / u x) / ((u x) ^ 2 * v x)

/-- Explicit formula for `coupledFluxFirst`. -/
theorem coupledFluxFirst_def (S : ℝ → ℝ) (u v : ℝ → ℝ) :
    coupledFluxFirst S u v = fun x ↦ S (v x / u x) / ((u x) ^ 2 * v x) :=
  rfl

/-- Pointwise evaluation of `coupledFluxFirst`. -/
@[simp, grind =]
theorem coupledFluxFirst_apply (S : ℝ → ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    coupledFluxFirst S u v x = S (v x / u x) / ((u x) ^ 2 * v x) :=
  rfl

/-- Second reciprocal-ratio potential term `T(u(x) / v(x)) / (v(x)^2 * u(x))` appearing inside the
spatial derivative of the second component of the extended coupled mKdV system. -/
def coupledFluxSecond (T : ℝ → ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  T (u x / v x) / ((v x) ^ 2 * u x)

/-- Explicit formula for `coupledFluxSecond`. -/
theorem coupledFluxSecond_def (T : ℝ → ℝ) (u v : ℝ → ℝ) :
    coupledFluxSecond T u v = fun x ↦ T (u x / v x) / ((v x) ^ 2 * u x) :=
  rfl

/-- Pointwise evaluation of `coupledFluxSecond`. -/
@[simp, grind =]
theorem coupledFluxSecond_apply (T : ℝ → ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    coupledFluxSecond T u v x = T (u x / v x) / ((v x) ^ 2 * u x) :=
  rfl

/-- Symmetry between `coupledFluxFirst` and `coupledFluxSecond` under swapping the two components
`u` and `v`. -/
theorem coupledFluxSecond_eq_coupledFluxFirst_swap (T : ℝ → ℝ) (u v : ℝ → ℝ) :
    coupledFluxSecond T u v = coupledFluxFirst T v u :=
  rfl

/-- Residual of the first evolution equation
`u_t + u_{xxx} + α ((u^2 + v^2) u)_x + lam (t + a)^μ (S(v / u) / (u^2 v))_x`
evaluated at `(t, x)`, with time `t` first and spatial coordinate `x` second. -/
def mkdvCoupledFirstResidual (α lam a μ : ℝ) (S : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t + iteratedDeriv 3 (u t) x +
    α * deriv (fun y ↦ ((u t y) ^ 2 + (v t y) ^ 2) * u t y) x +
    lam * (t + a) ^ μ * deriv (coupledFluxFirst S (u t) (v t)) x

/-- Explicit formula for `mkdvCoupledFirstResidual`. -/
theorem mkdvCoupledFirstResidual_def (α lam a μ : ℝ) (S : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    mkdvCoupledFirstResidual α lam a μ S u v t x =
      deriv (fun s ↦ u s x) t + iteratedDeriv 3 (u t) x +
        α * deriv (fun y ↦ ((u t y) ^ 2 + (v t y) ^ 2) * u t y) x +
        lam * (t + a) ^ μ * deriv (coupledFluxFirst S (u t) (v t)) x :=
  rfl

/-- Pointwise evaluation of `mkdvCoupledFirstResidual`. -/
@[simp, grind =]
theorem mkdvCoupledFirstResidual_apply (α lam a μ : ℝ) (S : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    mkdvCoupledFirstResidual α lam a μ S u v t x =
      deriv (fun s ↦ u s x) t + iteratedDeriv 3 (u t) x +
        α * deriv (fun y ↦ ((u t y) ^ 2 + (v t y) ^ 2) * u t y) x +
        lam * (t + a) ^ μ * deriv (coupledFluxFirst S (u t) (v t)) x :=
  rfl

/-- Residual of the second evolution equation
`v_t + v_{xxx} + α ((u^2 + v^2) v)_x + lam (t + a)^μ (T(u / v) / (v^2 u))_x`
evaluated at `(t, x)`, with time `t` first and spatial coordinate `x` second. -/
def mkdvCoupledSecondResidual (α lam a μ : ℝ) (T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ v s x) t + iteratedDeriv 3 (v t) x +
    α * deriv (fun y ↦ ((u t y) ^ 2 + (v t y) ^ 2) * v t y) x +
    lam * (t + a) ^ μ * deriv (coupledFluxSecond T (u t) (v t)) x

/-- Explicit formula for `mkdvCoupledSecondResidual`. -/
theorem mkdvCoupledSecondResidual_def (α lam a μ : ℝ) (T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    mkdvCoupledSecondResidual α lam a μ T u v t x =
      deriv (fun s ↦ v s x) t + iteratedDeriv 3 (v t) x +
        α * deriv (fun y ↦ ((u t y) ^ 2 + (v t y) ^ 2) * v t y) x +
        lam * (t + a) ^ μ * deriv (coupledFluxSecond T (u t) (v t)) x :=
  rfl

/-- Pointwise evaluation of `mkdvCoupledSecondResidual`. -/
@[simp, grind =]
theorem mkdvCoupledSecondResidual_apply (α lam a μ : ℝ) (T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    mkdvCoupledSecondResidual α lam a μ T u v t x =
      deriv (fun s ↦ v s x) t + iteratedDeriv 3 (v t) x +
        α * deriv (fun y ↦ ((u t y) ^ 2 + (v t y) ^ 2) * v t y) x +
        lam * (t + a) ^ μ * deriv (coupledFluxSecond T (u t) (v t)) x :=
  rfl

/-- Symmetry expressing `mkdvCoupledSecondResidual` as `mkdvCoupledFirstResidual` with `u` and `v`
interchanged. -/
theorem mkdvCoupledSecondResidual_eq_first_swap (α lam a μ : ℝ) (T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (t x : ℝ) :
    mkdvCoupledSecondResidual α lam a μ T u v t x =
      mkdvCoupledFirstResidual α lam a μ T v u t x := by
  simp only [mkdvCoupledSecondResidual_apply, mkdvCoupledFirstResidual_apply,
    coupledFluxSecond_eq_coupledFluxFirst_swap]
  congr 2
  congr 1
  have hfun : (fun y ↦ ((u t y) ^ 2 + (v t y) ^ 2) * v t y) =
      (fun y ↦ ((v t y) ^ 2 + (u t y) ^ 2) * v t y) := by
    ext y; ring
  rw [hfun]

/-- Predicate asserting that `(u, v)` is a classical nonvanishing solution of the extended
two-component coupled mKdV system on an open spacetime set `Ω ⊆ ℝ × ℝ` (with coordinates `(t, x)`),
including positivity of `t + a` for real-exponent temporal modulation `(t + a)^μ`, nonvanishing of
`u` and `v`, temporal differentiability, third-order spatial `C^3` regularity, differentiability of
`S` and `T` along the ratios `v / u` and `u / v`, and vanishing of both PDE residuals on `Ω`. -/
def IsCoupledMKdVSolutionOn (α lam a μ : ℝ) (S T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  IsOpen Ω ∧
    (∀ p ∈ Ω, 0 < p.1 + a) ∧
    (∀ p ∈ Ω, u p.1 p.2 ≠ 0 ∧ v p.1 p.2 ≠ 0) ∧
    (∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ u s p.2) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ v s p.2) p.1) ∧
    (∀ p ∈ Ω, ContDiffAt ℝ 3 (u p.1) p.2 ∧ ContDiffAt ℝ 3 (v p.1) p.2) ∧
    (∀ p ∈ Ω, DifferentiableAt ℝ S (v p.1 p.2 / u p.1 p.2) ∧
      DifferentiableAt ℝ T (u p.1 p.2 / v p.1 p.2)) ∧
    (∀ p ∈ Ω, mkdvCoupledFirstResidual α lam a μ S u v p.1 p.2 = 0 ∧
      mkdvCoupledSecondResidual α lam a μ T u v p.1 p.2 = 0)

/-- Explicit unfolding of `IsCoupledMKdVSolutionOn`. -/
theorem isCoupledMKdVSolutionOn_def (α lam a μ : ℝ) (S T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) :
    IsCoupledMKdVSolutionOn α lam a μ S T u v Ω =
      (IsOpen Ω ∧
        (∀ p ∈ Ω, 0 < p.1 + a) ∧
        (∀ p ∈ Ω, u p.1 p.2 ≠ 0 ∧ v p.1 p.2 ≠ 0) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ u s p.2) p.1 ∧
          DifferentiableAt ℝ (fun s ↦ v s p.2) p.1) ∧
        (∀ p ∈ Ω, ContDiffAt ℝ 3 (u p.1) p.2 ∧ ContDiffAt ℝ 3 (v p.1) p.2) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ S (v p.1 p.2 / u p.1 p.2) ∧
          DifferentiableAt ℝ T (u p.1 p.2 / v p.1 p.2)) ∧
        (∀ p ∈ Ω, mkdvCoupledFirstResidual α lam a μ S u v p.1 p.2 = 0 ∧
          mkdvCoupledSecondResidual α lam a μ T u v p.1 p.2 = 0)) :=
  rfl

/-- Equivalence characterization of `IsCoupledMKdVSolutionOn`. -/
@[simp, grind =]
theorem isCoupledMKdVSolutionOn_iff (α lam a μ : ℝ) (S T : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) :
    IsCoupledMKdVSolutionOn α lam a μ S T u v Ω ↔
      IsOpen Ω ∧
        (∀ p ∈ Ω, 0 < p.1 + a) ∧
        (∀ p ∈ Ω, u p.1 p.2 ≠ 0 ∧ v p.1 p.2 ≠ 0) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ u s p.2) p.1 ∧
          DifferentiableAt ℝ (fun s ↦ v s p.2) p.1) ∧
        (∀ p ∈ Ω, ContDiffAt ℝ 3 (u p.1) p.2 ∧ ContDiffAt ℝ 3 (v p.1) p.2) ∧
        (∀ p ∈ Ω, DifferentiableAt ℝ S (v p.1 p.2 / u p.1 p.2) ∧
          DifferentiableAt ℝ T (u p.1 p.2 / v p.1 p.2)) ∧
        (∀ p ∈ Ω, mkdvCoupledFirstResidual α lam a μ S u v p.1 p.2 = 0 ∧
          mkdvCoupledSecondResidual α lam a μ T u v p.1 p.2 = 0) :=
  Iff.rfl

/-- Openness of the spacetime domain of a coupled mKdV solution. -/
theorem IsCoupledMKdVSolutionOn.isOpen {α lam a μ : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω) : IsOpen Ω :=
  h.1

/-- Shifted-time positivity `0 < t + a` at any point `(t, x) ∈ Ω` of a coupled mKdV solution. -/
theorem IsCoupledMKdVSolutionOn.time_shift_pos {α lam a μ : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω) {t x : ℝ}
    (hp : (t, x) ∈ Ω) : 0 < t + a :=
  h.2.1 (t, x) hp

/-- Nonvanishing of the first component `u t x` on `Ω`. -/
theorem IsCoupledMKdVSolutionOn.first_ne_zero {α lam a μ : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω) {t x : ℝ}
    (hp : (t, x) ∈ Ω) : u t x ≠ 0 :=
  (h.2.2.1 (t, x) hp).1

/-- Nonvanishing of the second component `v t x` on `Ω`. -/
theorem IsCoupledMKdVSolutionOn.second_ne_zero {α lam a μ : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω) {t x : ℝ}
    (hp : (t, x) ∈ Ω) : v t x ≠ 0 :=
  (h.2.2.1 (t, x) hp).2

/-- Temporal differentiability of `s ↦ u s x` at `(t, x) ∈ Ω`. -/
theorem IsCoupledMKdVSolutionOn.differentiableAt_time_first {α lam a μ : ℝ} {S T : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω)
    {t x : ℝ} (hp : (t, x) ∈ Ω) : DifferentiableAt ℝ (fun s ↦ u s x) t :=
  (h.2.2.2.1 (t, x) hp).1

/-- Temporal differentiability of `s ↦ v s x` at `(t, x) ∈ Ω`. -/
theorem IsCoupledMKdVSolutionOn.differentiableAt_time_second {α lam a μ : ℝ} {S T : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω)
    {t x : ℝ} (hp : (t, x) ∈ Ω) : DifferentiableAt ℝ (fun s ↦ v s x) t :=
  (h.2.2.2.1 (t, x) hp).2

/-- Spatial `C^3` regularity of `u t` at `(t, x) ∈ Ω`. -/
theorem IsCoupledMKdVSolutionOn.contDiffAt_space_first {α lam a μ : ℝ} {S T : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω)
    {t x : ℝ} (hp : (t, x) ∈ Ω) : ContDiffAt ℝ 3 (u t) x :=
  (h.2.2.2.2.1 (t, x) hp).1

/-- Spatial `C^3` regularity of `v t` at `(t, x) ∈ Ω`. -/
theorem IsCoupledMKdVSolutionOn.contDiffAt_space_second {α lam a μ : ℝ} {S T : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω)
    {t x : ℝ} (hp : (t, x) ∈ Ω) : ContDiffAt ℝ 3 (v t) x :=
  (h.2.2.2.2.1 (t, x) hp).2

/-- Differentiability of `S` at the ratio `v t x / u t x` for `(t, x) ∈ Ω`. -/
theorem IsCoupledMKdVSolutionOn.differentiableAt_first_coupling {α lam a μ : ℝ} {S T : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω)
    {t x : ℝ} (hp : (t, x) ∈ Ω) : DifferentiableAt ℝ S (v t x / u t x) :=
  (h.2.2.2.2.2.1 (t, x) hp).1

/-- Differentiability of `T` at the ratio `u t x / v t x` for `(t, x) ∈ Ω`. -/
theorem IsCoupledMKdVSolutionOn.differentiableAt_second_coupling {α lam a μ : ℝ} {S T : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω)
    {t x : ℝ} (hp : (t, x) ∈ Ω) : DifferentiableAt ℝ T (u t x / v t x) :=
  (h.2.2.2.2.2.1 (t, x) hp).2

/-- Vanishing of the first coupled mKdV residual at `(t, x) ∈ Ω`. -/
theorem IsCoupledMKdVSolutionOn.first_residual_eq_zero {α lam a μ : ℝ} {S T : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω)
    {t x : ℝ} (hp : (t, x) ∈ Ω) : mkdvCoupledFirstResidual α lam a μ S u v t x = 0 :=
  (h.2.2.2.2.2.2 (t, x) hp).1

/-- Vanishing of the second coupled mKdV residual at `(t, x) ∈ Ω`. -/
theorem IsCoupledMKdVSolutionOn.second_residual_eq_zero {α lam a μ : ℝ} {S T : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω)
    {t x : ℝ} (hp : (t, x) ∈ Ω) : mkdvCoupledSecondResidual α lam a μ T u v t x = 0 :=
  (h.2.2.2.2.2.2 (t, x) hp).2

/-- Restriction of a coupled mKdV solution to a smaller open spacetime subset `Ω' ⊆ Ω`. -/
theorem IsCoupledMKdVSolutionOn.mono {α lam a μ : ℝ} {S T : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} (h : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω) (hsub : Ω' ⊆ Ω)
    (hopen : IsOpen Ω') : IsCoupledMKdVSolutionOn α lam a μ S T u v Ω' :=
  ⟨hopen, fun p hp ↦ h.2.1 p (hsub hp), fun p hp ↦ h.2.2.1 p (hsub hp),
    fun p hp ↦ h.2.2.2.1 p (hsub hp), fun p hp ↦ h.2.2.2.2.1 p (hsub hp),
    fun p hp ↦ h.2.2.2.2.2.1 p (hsub hp), fun p hp ↦ h.2.2.2.2.2.2 p (hsub hp)⟩

/-! ### Similarity variables, symmetry reduction ansatz, and chain-rule scaling -/

/-- Similarity variable `ξ = x / (t + a)^n`. -/
def similarityVar (a n t x : ℝ) : ℝ :=
  x / (t + a) ^ n

/-- Explicit formula for `similarityVar`. -/
theorem similarityVar_def (a n t x : ℝ) : similarityVar a n t x = x / (t + a) ^ n :=
  rfl

/-- Pointwise evaluation of `similarityVar`. -/
@[simp, grind =]
theorem similarityVar_apply (a n t x : ℝ) : similarityVar a n t x = x / (t + a) ^ n :=
  rfl

/-- Symmetry reduction ansatz `u(t, x) = (t + a)^m * Φ(x / (t + a)^n)` with time `t` first and
spatial coordinate `x` second. -/
def similarityAnsatz (a m n : ℝ) (Φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (t + a) ^ m * Φ (similarityVar a n t x)

/-- Explicit formula for `similarityAnsatz`. -/
theorem similarityAnsatz_def (a m n : ℝ) (Φ : ℝ → ℝ) :
    similarityAnsatz a m n Φ = fun t x ↦ (t + a) ^ m * Φ (similarityVar a n t x) :=
  rfl

/-- Pointwise evaluation of `similarityAnsatz`. -/
@[simp, grind =]
theorem similarityAnsatz_apply (a m n : ℝ) (Φ : ℝ → ℝ) (t x : ℝ) :
    similarityAnsatz a m n Φ t x = (t + a) ^ m * Φ (similarityVar a n t x) :=
  rfl

/-- Open spacetime similarity domain `{(t, x) | 0 < t + a ∧ x / (t + a)^n ∈ U}` associated with a
profile domain `U ⊆ ℝ`. -/
def similarityDomain (a n : ℝ) (U : Set ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 + a ∧ similarityVar a n p.1 p.2 ∈ U}

/-- Explicit set-builder formula for `similarityDomain`. -/
theorem similarityDomain_def (a n : ℝ) (U : Set ℝ) :
    similarityDomain a n U = {p : ℝ × ℝ | 0 < p.1 + a ∧ similarityVar a n p.1 p.2 ∈ U} :=
  rfl

/-- Membership characterization for `similarityDomain`. -/
@[simp, grind =]
theorem mem_similarityDomain_iff (a n : ℝ) (U : Set ℝ) (p : ℝ × ℝ) :
    p ∈ similarityDomain a n U ↔ 0 < p.1 + a ∧ similarityVar a n p.1 p.2 ∈ U :=
  Iff.rfl

/-- Monotonicity of `similarityDomain` in the profile set `U`. -/
theorem similarityDomain_mono {a n : ℝ} {U V : Set ℝ} (hUV : U ⊆ V) :
    similarityDomain a n U ⊆ similarityDomain a n V :=
  fun _ hp ↦ ⟨hp.1, hUV hp.2⟩

/-- At shifted time `t = 1 - a`, `t + a = 1` and `similarityVar a n (1 - a) ξ = ξ`, so `(1 - a, ξ)`
lies in `similarityDomain a n U` for every `ξ ∈ U`. -/
theorem mk_one_sub_mem_similarityDomain {a n : ℝ} {U : Set ℝ} {ξ : ℝ} (hξ : ξ ∈ U) :
    (1 - a, ξ) ∈ similarityDomain a n U := by
  simp [similarityDomain, similarityVar, hξ]

/-- If `U` is open in `ℝ`, then `similarityDomain a n U` is open in `ℝ × ℝ`. -/
theorem isOpen_similarityDomain {a n : ℝ} {U : Set ℝ} (hU : IsOpen U) :
    IsOpen (similarityDomain a n U) := by
  let S₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 + a}
  have hS₀ : IsOpen S₀ := isOpen_lt continuous_const (continuous_fst.add continuous_const)
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ similarityVar a n p.1 p.2) S₀ := by
    intro p hp
    have hpos : 0 < p.1 + a := hp
    have hne : p.1 + a ≠ 0 := hpos.ne'
    have hrpow_ne : (p.1 + a) ^ n ≠ 0 := (rpow_pos_of_pos hpos n).ne'
    have h1 : ContinuousWithinAt (fun q : ℝ × ℝ ↦ q.2) S₀ p :=
      continuous_snd.continuousWithinAt
    have h2 : ContinuousWithinAt (fun q : ℝ × ℝ ↦ (q.1 + a) ^ n) S₀ p :=
      ((continuous_fst.add continuous_const).continuousWithinAt).rpow_const (Or.inl hne)
    exact h1.div h2 hrpow_ne
  have heq : similarityDomain a n U = S₀ ∩ (fun p : ℝ × ℝ ↦ similarityVar a n p.1 p.2) ⁻¹' U :=
    rfl
  rw [heq]
  exact hcont.isOpen_inter_preimage hS₀ hU

/-- Nonvanishing of `similarityAnsatz a m n Φ t x` when `0 < t + a` is equivalent to nonvanishing
of `Φ` at `similarityVar a n t x`. -/
theorem similarityAnsatz_ne_zero_iff {a m n : ℝ} {Φ : ℝ → ℝ} {t x : ℝ} (ht : 0 < t + a) :
    similarityAnsatz a m n Φ t x ≠ 0 ↔ Φ (similarityVar a n t x) ≠ 0 :=
  mul_ne_zero_iff_left (rpow_pos_of_pos ht m).ne'

/-- Ratio invariance under the similarity ansatz: `(t + a)^m` cancels identically when `0 < t + a`,
leaving `Ψ(ξ) / Φ(ξ)`. -/
theorem similarityAnsatz_div_similarityAnsatz {a m n : ℝ} (Φ Ψ : ℝ → ℝ) {t x : ℝ}
    (ht : 0 < t + a) :
    similarityAnsatz a m n Ψ t x / similarityAnsatz a m n Φ t x =
      Ψ (similarityVar a n t x) / Φ (similarityVar a n t x) := by
  simp only [similarityAnsatz_apply]
  exact mul_div_mul_left _ _ (rpow_pos_of_pos ht m).ne'

/-- Scaling of `coupledFluxFirst` under the similarity ansatz when `0 < t + a`. -/
theorem coupledFluxFirst_similarityAnsatz {a m n : ℝ} (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) {t x : ℝ}
    (ht : 0 < t + a) :
    coupledFluxFirst S (similarityAnsatz a m n Φ t) (similarityAnsatz a m n Ψ t) x =
      (t + a) ^ (-3 * m) * coupledFluxFirst S Φ Ψ (similarityVar a n t x) := by
  have hpos : 0 < t + a := ht
  have hpow : ((t + a) ^ m) ^ 2 * (t + a) ^ m = (t + a) ^ (3 * m) := by
    rw [sq, ← rpow_add hpos, ← rpow_add hpos]
    congr 1
    ring
  have hrneg : (t + a) ^ (-3 * m) = ((t + a) ^ (3 * m))⁻¹ := by
    rw [show -3 * m = -(3 * m) by ring, rpow_neg hpos.le]
  rw [coupledFluxFirst_apply, similarityAnsatz_div_similarityAnsatz Φ Ψ hpos,
    similarityAnsatz_apply, similarityAnsatz_apply, coupledFluxFirst_apply, hrneg]
  set r := (t + a) ^ m
  set B := Φ (similarityVar a n t x)
  set C := Ψ (similarityVar a n t x)
  have hden : (r * B) ^ 2 * (r * C) = (r ^ 2 * r) * (B ^ 2 * C) := by ring
  rw [hden, hpow, div_mul_eq_div_div_swap, inv_mul_eq_div]

/-- Scaling of `coupledFluxSecond` under the similarity ansatz when `0 < t + a`. -/
theorem coupledFluxSecond_similarityAnsatz {a m n : ℝ} (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) {t x : ℝ}
    (ht : 0 < t + a) :
    coupledFluxSecond T (similarityAnsatz a m n Φ t) (similarityAnsatz a m n Ψ t) x =
      (t + a) ^ (-3 * m) * coupledFluxSecond T Φ Ψ (similarityVar a n t x) :=
  coupledFluxFirst_similarityAnsatz T Ψ Φ ht

/-- General iterated spatial derivative of the rescaled composition `y ↦ f (y / c)` for `k : ℕ`,
proved without global smoothness assumptions via local induction on `ContDiffAt ℝ k f (x / c)`. -/
private theorem iteratedDeriv_comp_div_const_at :
    ∀ (k : ℕ) {f : ℝ → ℝ} {c x : ℝ}, ContDiffAt ℝ k f (x / c) →
      iteratedDeriv k (fun y ↦ f (y / c)) x = c⁻¹ ^ k * iteratedDeriv k f (x / c)
  | 0, f, c, x, _ => by simp
  | k + 1, f, c, x, hf => by
    have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k + 1 : ℕ) f (y / c) := by
      have hcont : ContinuousAt (fun y : ℝ ↦ y / c) x :=
        continuousAt_id.div_const c
      exact hcont.eventually (hf.eventually (by simp))
    have heq : (iteratedDeriv k (fun y ↦ f (y / c))) =ᶠ[𝓝 x]
        fun y ↦ c⁻¹ ^ k * iteratedDeriv k f (y / c) := by
      filter_upwards [hev] with y hy
      exact iteratedDeriv_comp_div_const_at k (hy.of_le (by norm_cast; omega))
    have hdiff_k : DifferentiableAt ℝ (iteratedDeriv k f) (x / c) := by
      obtain ⟨u, hu_mem, hfu⟩ := hf.contDiffOn (m := (k + 1 : ℕ)) le_rfl (by simp)
      obtain ⟨v, hv_sub, hv_open, hxv⟩ := mem_nhds_iff.mp hu_mem
      have hfu' : ContDiffOn ℝ (k + 1 : ℕ) f v := hfu.mono hv_sub
      have hd_within : DifferentiableOn ℝ (iteratedDerivWithin k f v) v :=
        hfu'.differentiableOn_iteratedDerivWithin (by norm_cast; omega) hv_open.uniqueDiffOn
      have hd_at : DifferentiableAt ℝ (iteratedDerivWithin k f v) (x / c) :=
        (hd_within (x / c) hxv).differentiableAt (hv_open.mem_nhds hxv)
      refine hd_at.congr_of_eventuallyEq ?_
      filter_upwards [hv_open.mem_nhds hxv] with z hz
      exact (iteratedDerivWithin_of_isOpen hv_open hz).symm
    have hlin : HasDerivAt (fun y : ℝ ↦ y / c) c⁻¹ x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const c⁻¹
    have hcomp : HasDerivAt (fun y ↦ iteratedDeriv k f (y / c))
        (deriv (iteratedDeriv k f) (x / c) * c⁻¹) x := by
      change HasDerivAt (iteratedDeriv k f ∘ fun y ↦ y / c)
        (deriv (iteratedDeriv k f) (x / c) * c⁻¹) x
      exact hdiff_k.hasDerivAt.comp x hlin
    have hcomp' : HasDerivAt (fun y ↦ c⁻¹ ^ k * iteratedDeriv k f (y / c))
        (c⁻¹ ^ k * (deriv (iteratedDeriv k f) (x / c) * c⁻¹)) x :=
      hcomp.const_mul (c⁻¹ ^ k)
    rw [iteratedDeriv_succ, heq.deriv_eq, hcomp'.deriv, ← iteratedDeriv_succ, pow_succ]
    ring

/-- Spatial `C^k` regularity of `similarityAnsatz a m n Φ t` at `x` follows from `C^k` regularity
of `Φ` at `similarityVar a n t x`. -/
theorem similarityAnsatz_space_contDiffAt {k : ℕ∞ω} {a m n : ℝ} {Φ : ℝ → ℝ} {t x : ℝ}
    (hΦ : ContDiffAt ℝ k Φ (similarityVar a n t x)) :
    ContDiffAt ℝ k (similarityAnsatz a m n Φ t) x := by
  have hlin : ContDiffAt ℝ k (fun y : ℝ ↦ similarityVar a n t y) x := by
    change ContDiffAt ℝ k (fun y : ℝ ↦ y / (t + a) ^ n) x
    fun_prop
  exact contDiffAt_const.mul (hΦ.fun_comp x hlin)

/-- General `k`-th spatial derivative scaling of `similarityAnsatz a m n Φ t` at `x` when
`0 < t + a`. -/
theorem iteratedDeriv_similarityAnsatz_space (k : ℕ) {a m n : ℝ} {Φ : ℝ → ℝ} {t x : ℝ}
    (ht : 0 < t + a) (hΦ : ContDiffAt ℝ k Φ (similarityVar a n t x)) :
    iteratedDeriv k (similarityAnsatz a m n Φ t) x =
      (t + a) ^ (m - (k : ℝ) * n) * iteratedDeriv k Φ (similarityVar a n t x) := by
  have hfun : similarityAnsatz a m n Φ t = fun y ↦ (t + a) ^ m * Φ (y / (t + a) ^ n) := rfl
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_div_const_at k hΦ]
  have hpow : (((t + a) ^ n)⁻¹) ^ k = (t + a) ^ (-(k : ℝ) * n) := by
    rw [← rpow_neg ht.le, ← rpow_natCast ((t + a) ^ (-n)) k, ← rpow_mul ht.le]
    congr 1
    ring
  rw [hpow, ← mul_assoc, ← rpow_add ht]
  congr 2
  ring

/-- First spatial derivative of `similarityAnsatz a m n Φ t` at `x` under `DifferentiableAt`:
`∂_x u(t, x) = (t + a)^(m - n) * Φ'(ξ)`. -/
theorem deriv_similarityAnsatz_space {a m n : ℝ} {Φ : ℝ → ℝ} {t x : ℝ} (ht : 0 < t + a)
    (hΦ : DifferentiableAt ℝ Φ (similarityVar a n t x)) :
    deriv (similarityAnsatz a m n Φ t) x =
      (t + a) ^ (m - n) * deriv Φ (similarityVar a n t x) := by
  have hlin : HasDerivAt (fun y : ℝ ↦ similarityVar a n t y) (((t + a) ^ n)⁻¹) x := by
    simpa [similarityVar, div_eq_mul_inv] using (hasDerivAt_id x).mul_const (((t + a) ^ n)⁻¹)
  have hcomp : HasDerivAt (similarityAnsatz a m n Φ t)
      ((t + a) ^ m * (deriv Φ (similarityVar a n t x) * ((t + a) ^ n)⁻¹)) x :=
    (hΦ.hasDerivAt.comp x hlin).const_mul ((t + a) ^ m)
  rw [hcomp.deriv, ← rpow_neg ht.le]
  calc
    (t + a) ^ m * (deriv Φ (similarityVar a n t x) * (t + a) ^ (-n)) =
        ((t + a) ^ m * (t + a) ^ (-n)) * deriv Φ (similarityVar a n t x) := by ring
    _ = (t + a) ^ (m - n) * deriv Φ (similarityVar a n t x) := by
      rw [← rpow_add ht, sub_eq_add_neg]

/-- Second spatial derivative of `similarityAnsatz a m n Φ t` at `x` when `0 < t + a`:
`∂_{xx} u(t, x) = (t + a)^(m - 2 * n) * Φ''(ξ)`. -/
theorem iteratedDeriv_two_similarityAnsatz_space {a m n : ℝ} {Φ : ℝ → ℝ} {t x : ℝ}
    (ht : 0 < t + a) (hΦ : ContDiffAt ℝ 2 Φ (similarityVar a n t x)) :
    iteratedDeriv 2 (similarityAnsatz a m n Φ t) x =
      (t + a) ^ (m - 2 * n) * iteratedDeriv 2 Φ (similarityVar a n t x) := by
  simpa using iteratedDeriv_similarityAnsatz_space 2 ht hΦ

/-- Third spatial derivative of `similarityAnsatz a m n Φ t` at `x` when `0 < t + a`:
`∂_{xxx} u(t, x) = (t + a)^(m - 3 * n) * Φ'''(ξ)`. -/
theorem iteratedDeriv_three_similarityAnsatz_space {a m n : ℝ} {Φ : ℝ → ℝ} {t x : ℝ}
    (ht : 0 < t + a) (hΦ : ContDiffAt ℝ 3 Φ (similarityVar a n t x)) :
    iteratedDeriv 3 (similarityAnsatz a m n Φ t) x =
      (t + a) ^ (m - 3 * n) * iteratedDeriv 3 Φ (similarityVar a n t x) := by
  simpa using iteratedDeriv_similarityAnsatz_space 3 ht hΦ

/-- Exact `HasDerivAt` formula for the temporal evolution `s ↦ similarityVar a n s x` at `t` when
`0 < t + a`. -/
theorem hasDerivAt_similarityVar_time {a n t x : ℝ} (ht : 0 < t + a) :
    HasDerivAt (fun s ↦ similarityVar a n s x)
      (-n * similarityVar a n t x * (t + a) ^ (-1 : ℝ)) t := by
  have hshift : HasDerivAt (fun s : ℝ ↦ s + a) 1 t := (hasDerivAt_id t).add_const a
  have hrpow : HasDerivAt (fun s : ℝ ↦ (s + a) ^ n) (1 * n * (t + a) ^ (n - 1)) t :=
    hshift.rpow_const (Or.inl ht.ne')
  have hdiv : HasDerivAt (fun s : ℝ ↦ x / (s + a) ^ n)
      (-(x * (1 * n * (t + a) ^ (n - 1))) / ((t + a) ^ n) ^ 2) t :=
    (hasDerivAt_const t x).div hrpow (rpow_pos_of_pos ht n).ne' |>.congr_deriv (by ring)
  refine hdiv.congr_deriv ?_
  have hsub : (t + a) ^ (n - 1) = (t + a) ^ n * (t + a) ^ (-1 : ℝ) := by
    rw [← rpow_add ht]
    congr 1
  rw [one_mul, hsub]
  simp only [similarityVar_apply]
  have hposn : (t + a) ^ n ≠ 0 := (rpow_pos_of_pos ht n).ne'
  field_simp [hposn]

/-- Temporal differentiability of `s ↦ similarityAnsatz a m n Φ s x` at `t` when `0 < t + a` and
`Φ` is differentiable at `similarityVar a n t x`. -/
theorem differentiableAt_similarityAnsatz_time {a m n : ℝ} {Φ : ℝ → ℝ} {t x : ℝ}
    (ht : 0 < t + a) (hΦ : DifferentiableAt ℝ Φ (similarityVar a n t x)) :
    DifferentiableAt ℝ (fun s ↦ similarityAnsatz a m n Φ s x) t := by
  have hshift : HasDerivAt (fun s : ℝ ↦ s + a) 1 t := (hasDerivAt_id t).add_const a
  have hr1 : DifferentiableAt ℝ (fun s : ℝ ↦ (s + a) ^ m) t :=
    (hshift.rpow_const (Or.inl ht.ne')).differentiableAt
  have hr2 : DifferentiableAt ℝ (fun s ↦ Φ (similarityVar a n s x)) t :=
    (hΦ.hasDerivAt.comp t (hasDerivAt_similarityVar_time ht)).differentiableAt
  exact hr1.mul hr2

/-- Exact temporal derivative of the similarity ansatz:
`∂_t u(t, x) = m * (t + a)^(m - 1) * Φ(ξ) - n * ξ * (t + a)^(m - 1) * Φ'(ξ)`. -/
theorem deriv_similarityAnsatz_time {a m n : ℝ} {Φ : ℝ → ℝ} {t x : ℝ} (ht : 0 < t + a)
    (hΦ : DifferentiableAt ℝ Φ (similarityVar a n t x)) :
    deriv (fun s ↦ similarityAnsatz a m n Φ s x) t =
      m * (t + a) ^ (m - 1) * Φ (similarityVar a n t x) -
        n * similarityVar a n t x * (t + a) ^ (m - 1) * deriv Φ (similarityVar a n t x) := by
  have hshift : HasDerivAt (fun s : ℝ ↦ s + a) 1 t := (hasDerivAt_id t).add_const a
  have hr1 : HasDerivAt (fun s : ℝ ↦ (s + a) ^ m) (1 * m * (t + a) ^ (m - 1)) t :=
    hshift.rpow_const (Or.inl ht.ne')
  have hr2 : HasDerivAt (fun s ↦ Φ (similarityVar a n s x))
      (deriv Φ (similarityVar a n t x) * (-n * similarityVar a n t x * (t + a) ^ (-1 : ℝ))) t :=
    hΦ.hasDerivAt.comp t (hasDerivAt_similarityVar_time ht)
  have hmul : HasDerivAt (fun s ↦ similarityAnsatz a m n Φ s x)
      (1 * m * (t + a) ^ (m - 1) * Φ (similarityVar a n t x) +
        (t + a) ^ m *
          (deriv Φ (similarityVar a n t x) * (-n * similarityVar a n t x * (t + a) ^ (-1 : ℝ))))
      t :=
    hr1.mul hr2
  rw [hmul.deriv]
  have hadd : (t + a) ^ m * (t + a) ^ (-1 : ℝ) = (t + a) ^ (m - 1) := by
    rw [← rpow_add ht, sub_eq_add_neg]
  calc
    1 * m * (t + a) ^ (m - 1) * Φ (similarityVar a n t x) +
        (t + a) ^ m *
          (deriv Φ (similarityVar a n t x) * (-n * similarityVar a n t x * (t + a) ^ (-1 : ℝ))) =
        m * (t + a) ^ (m - 1) * Φ (similarityVar a n t x) -
          n * similarityVar a n t x * ((t + a) ^ m * (t + a) ^ (-1 : ℝ)) *
            deriv Φ (similarityVar a n t x) := by ring
    _ = m * (t + a) ^ (m - 1) * Φ (similarityVar a n t x) -
          n * similarityVar a n t x * (t + a) ^ (m - 1) * deriv Φ (similarityVar a n t x) := by
      rw [hadd]

/-- Spatial derivative scaling for the coupled cubic term `((u^2 + v^2) u)_x` under the similarity
ansatz when `0 < t + a`. -/
theorem deriv_cubic_similarityAnsatz_space {a m n : ℝ} {Φ Ψ : ℝ → ℝ} {t x : ℝ} (ht : 0 < t + a)
    (hΦ : DifferentiableAt ℝ Φ (similarityVar a n t x))
    (hΨ : DifferentiableAt ℝ Ψ (similarityVar a n t x)) :
    deriv (fun y ↦ ((similarityAnsatz a m n Φ t y) ^ 2 + (similarityAnsatz a m n Ψ t y) ^ 2) *
        similarityAnsatz a m n Φ t y) x =
      (t + a) ^ (3 * m - n) *
        deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) (similarityVar a n t x) := by
  have hcubic : (fun y ↦
      ((similarityAnsatz a m n Φ t y) ^ 2 + (similarityAnsatz a m n Ψ t y) ^ 2) *
        similarityAnsatz a m n Φ t y) =
      fun y ↦ (t + a) ^ (3 * m) *
        (((Φ (similarityVar a n t y)) ^ 2 + (Ψ (similarityVar a n t y)) ^ 2) *
          Φ (similarityVar a n t y)) := by
    ext y
    simp only [similarityAnsatz_apply]
    have hpow : ((t + a) ^ m) ^ 3 = (t + a) ^ (3 * m) := by
      rw [← rpow_natCast ((t + a) ^ m) 3, ← rpow_mul ht.le]
      congr 1
      ring
    calc
      (((t + a) ^ m * Φ (similarityVar a n t y)) ^ 2 +
          ((t + a) ^ m * Ψ (similarityVar a n t y)) ^ 2) *
          ((t + a) ^ m * Φ (similarityVar a n t y)) =
          ((t + a) ^ m) ^ 3 *
            ((Φ (similarityVar a n t y) ^ 2 + Ψ (similarityVar a n t y) ^ 2) *
              Φ (similarityVar a n t y)) := by ring
      _ = (t + a) ^ (3 * m) *
            ((Φ (similarityVar a n t y) ^ 2 + Ψ (similarityVar a n t y) ^ 2) *
              Φ (similarityVar a n t y)) := by rw [hpow]
  rw [hcubic, deriv_const_mul_field]
  let g : ℝ → ℝ := fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ
  have hg : DifferentiableAt ℝ g (similarityVar a n t x) := by
    change DifferentiableAt ℝ (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) (similarityVar a n t x)
    fun_prop
  have hlin : HasDerivAt (fun y : ℝ ↦ similarityVar a n t y) (((t + a) ^ n)⁻¹) x := by
    simpa [similarityVar, div_eq_mul_inv] using (hasDerivAt_id x).mul_const (((t + a) ^ n)⁻¹)
  have hcomp : HasDerivAt (fun y ↦ g (similarityVar a n t y))
      (deriv g (similarityVar a n t x) * ((t + a) ^ n)⁻¹) x :=
    hg.hasDerivAt.comp x hlin
  change (t + a) ^ (3 * m) * deriv (fun y ↦ g (similarityVar a n t y)) x =
    (t + a) ^ (3 * m - n) * deriv g (similarityVar a n t x)
  rw [hcomp.deriv, ← rpow_neg ht.le]
  calc
    (t + a) ^ (3 * m) * (deriv g (similarityVar a n t x) * (t + a) ^ (-n)) =
        ((t + a) ^ (3 * m) * (t + a) ^ (-n)) * deriv g (similarityVar a n t x) := by ring
    _ = (t + a) ^ (3 * m - n) * deriv g (similarityVar a n t x) := by
      rw [← rpow_add ht, sub_eq_add_neg]

/-- Spatial derivative scaling for the coupled flux term `(S(v / u) / (u^2 v))_x` under the
similarity ansatz when `0 < t + a`. -/
theorem deriv_coupledFluxFirst_similarityAnsatz {a m n : ℝ} {S : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {t x : ℝ}
    (ht : 0 < t + a) (hΦ_diff : DifferentiableAt ℝ Φ (similarityVar a n t x))
    (hΨ_diff : DifferentiableAt ℝ Ψ (similarityVar a n t x))
    (hΦ_ne : Φ (similarityVar a n t x) ≠ 0) (hΨ_ne : Ψ (similarityVar a n t x) ≠ 0)
    (hS : DifferentiableAt ℝ S (Ψ (similarityVar a n t x) / Φ (similarityVar a n t x))) :
    deriv (coupledFluxFirst S (similarityAnsatz a m n Φ t) (similarityAnsatz a m n Ψ t)) x =
      (t + a) ^ (-3 * m - n) * deriv (coupledFluxFirst S Φ Ψ) (similarityVar a n t x) := by
  have hfun : coupledFluxFirst S (similarityAnsatz a m n Φ t) (similarityAnsatz a m n Ψ t) =
      fun y ↦ (t + a) ^ (-3 * m) * coupledFluxFirst S Φ Ψ (similarityVar a n t y) := by
    ext y
    exact coupledFluxFirst_similarityAnsatz S Φ Ψ ht
  rw [hfun, deriv_const_mul_field]
  have hflux : DifferentiableAt ℝ (coupledFluxFirst S Φ Ψ) (similarityVar a n t x) := by
    change DifferentiableAt ℝ (fun ζ ↦ S (Ψ ζ / Φ ζ) / (Φ ζ ^ 2 * Ψ ζ)) (similarityVar a n t x)
    have hdiv : DifferentiableAt ℝ (fun ζ ↦ Ψ ζ / Φ ζ) (similarityVar a n t x) :=
      hΨ_diff.div hΦ_diff hΦ_ne
    have hnum : DifferentiableAt ℝ (fun ζ ↦ S (Ψ ζ / Φ ζ)) (similarityVar a n t x) :=
      hS.comp (similarityVar a n t x) hdiv
    have hden : DifferentiableAt ℝ (fun ζ ↦ Φ ζ ^ 2 * Ψ ζ) (similarityVar a n t x) := by
      fun_prop
    have hden_ne : Φ (similarityVar a n t x) ^ 2 * Ψ (similarityVar a n t x) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hΦ_ne) hΨ_ne
    exact hnum.div hden hden_ne
  have hlin : HasDerivAt (fun y : ℝ ↦ similarityVar a n t y) (((t + a) ^ n)⁻¹) x := by
    simpa [similarityVar, div_eq_mul_inv] using (hasDerivAt_id x).mul_const (((t + a) ^ n)⁻¹)
  have hcomp : HasDerivAt (fun y ↦ coupledFluxFirst S Φ Ψ (similarityVar a n t y))
      (deriv (coupledFluxFirst S Φ Ψ) (similarityVar a n t x) * ((t + a) ^ n)⁻¹) x :=
    hflux.hasDerivAt.comp x hlin
  rw [hcomp.deriv, ← rpow_neg ht.le]
  calc
    (t + a) ^ (-3 * m) *
        (deriv (coupledFluxFirst S Φ Ψ) (similarityVar a n t x) * (t + a) ^ (-n)) =
        ((t + a) ^ (-3 * m) * (t + a) ^ (-n)) *
          deriv (coupledFluxFirst S Φ Ψ) (similarityVar a n t x) := by ring
    _ = (t + a) ^ (-3 * m - n) * deriv (coupledFluxFirst S Φ Ψ) (similarityVar a n t x) := by
      rw [← rpow_add ht, sub_eq_add_neg]

/-- Spatial derivative scaling for the second coupled flux term `(T(u / v) / (v^2 u))_x` under the
similarity ansatz when `0 < t + a`. -/
theorem deriv_coupledFluxSecond_similarityAnsatz {a m n : ℝ} {T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {t x : ℝ}
    (ht : 0 < t + a) (hΦ_diff : DifferentiableAt ℝ Φ (similarityVar a n t x))
    (hΨ_diff : DifferentiableAt ℝ Ψ (similarityVar a n t x))
    (hΦ_ne : Φ (similarityVar a n t x) ≠ 0) (hΨ_ne : Ψ (similarityVar a n t x) ≠ 0)
    (hT : DifferentiableAt ℝ T (Φ (similarityVar a n t x) / Ψ (similarityVar a n t x))) :
    deriv (coupledFluxSecond T (similarityAnsatz a m n Φ t) (similarityAnsatz a m n Ψ t)) x =
      (t + a) ^ (-3 * m - n) * deriv (coupledFluxSecond T Φ Ψ) (similarityVar a n t x) :=
  deriv_coupledFluxFirst_similarityAnsatz ht hΨ_diff hΦ_diff hΨ_ne hΦ_ne hT

/-! ### Scaling expansion and exponent matching -/

/-- General-exponent scaling expansion of the first coupled mKdV residual under the similarity
ansatz when `0 < t + a`. -/
theorem mkdvCoupledFirstResidual_similarityAnsatz {α lam a μ m n : ℝ} {S : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    {t x : ℝ} (ht : 0 < t + a) (hΦ : ContDiffAt ℝ 3 Φ (similarityVar a n t x))
    (hΨ : ContDiffAt ℝ 3 Ψ (similarityVar a n t x)) :
    mkdvCoupledFirstResidual α lam a μ S (similarityAnsatz a m n Φ) (similarityAnsatz a m n Ψ)
        t x =
      m * (t + a) ^ (m - 1) * Φ (similarityVar a n t x) -
        n * similarityVar a n t x * (t + a) ^ (m - 1) * deriv Φ (similarityVar a n t x) +
        (t + a) ^ (m - 3 * n) * iteratedDeriv 3 Φ (similarityVar a n t x) +
        α * (t + a) ^ (3 * m - n) *
          deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) (similarityVar a n t x) +
        lam * (t + a) ^ μ *
          deriv
            (coupledFluxFirst S (similarityAnsatz a m n Φ t) (similarityAnsatz a m n Ψ t)) x := by
  have hΦ1 : DifferentiableAt ℝ Φ (similarityVar a n t x) := hΦ.differentiableAt (by simp)
  have hΨ1 : DifferentiableAt ℝ Ψ (similarityVar a n t x) := hΨ.differentiableAt (by simp)
  rw [mkdvCoupledFirstResidual_apply,
    deriv_similarityAnsatz_time ht hΦ1,
    iteratedDeriv_three_similarityAnsatz_space ht hΦ,
    deriv_cubic_similarityAnsatz_space ht hΦ1 hΨ1]
  ring

/-- Refined general-exponent scaling expansion of the first coupled mKdV residual under
nonvanishing profiles and differentiable coupling `S`. -/
theorem mkdvCoupledFirstResidual_similarityAnsatz_of_ne_zero {α lam a μ m n : ℝ} {S : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {t x : ℝ} (ht : 0 < t + a) (hΦ : ContDiffAt ℝ 3 Φ (similarityVar a n t x))
    (hΨ : ContDiffAt ℝ 3 Ψ (similarityVar a n t x)) (hΦ_ne : Φ (similarityVar a n t x) ≠ 0)
    (hΨ_ne : Ψ (similarityVar a n t x) ≠ 0)
    (hS : DifferentiableAt ℝ S (Ψ (similarityVar a n t x) / Φ (similarityVar a n t x))) :
    mkdvCoupledFirstResidual α lam a μ S (similarityAnsatz a m n Φ) (similarityAnsatz a m n Ψ)
        t x =
      m * (t + a) ^ (m - 1) * Φ (similarityVar a n t x) -
        n * similarityVar a n t x * (t + a) ^ (m - 1) * deriv Φ (similarityVar a n t x) +
        (t + a) ^ (m - 3 * n) * iteratedDeriv 3 Φ (similarityVar a n t x) +
        α * (t + a) ^ (3 * m - n) *
          deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) (similarityVar a n t x) +
        lam * (t + a) ^ (μ - 3 * m - n) *
          deriv (coupledFluxFirst S Φ Ψ) (similarityVar a n t x) := by
  have hΦ1 : DifferentiableAt ℝ Φ (similarityVar a n t x) := hΦ.differentiableAt (by simp)
  have hΨ1 : DifferentiableAt ℝ Ψ (similarityVar a n t x) := hΨ.differentiableAt (by simp)
  rw [mkdvCoupledFirstResidual_similarityAnsatz ht hΦ hΨ,
    deriv_coupledFluxFirst_similarityAnsatz ht hΦ1 hΨ1 hΦ_ne hΨ_ne hS]
  have hrpow : (t + a) ^ μ * (t + a) ^ (-3 * m - n) = (t + a) ^ (μ - 3 * m - n) := by
    rw [← rpow_add ht]
    congr 1
    ring
  calc
    m * (t + a) ^ (m - 1) * Φ (similarityVar a n t x) -
        n * similarityVar a n t x * (t + a) ^ (m - 1) * deriv Φ (similarityVar a n t x) +
        (t + a) ^ (m - 3 * n) * iteratedDeriv 3 Φ (similarityVar a n t x) +
        α * (t + a) ^ (3 * m - n) *
          deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) (similarityVar a n t x) +
        lam * (t + a) ^ μ *
          ((t + a) ^ (-3 * m - n) * deriv (coupledFluxFirst S Φ Ψ) (similarityVar a n t x)) =
      m * (t + a) ^ (m - 1) * Φ (similarityVar a n t x) -
        n * similarityVar a n t x * (t + a) ^ (m - 1) * deriv Φ (similarityVar a n t x) +
        (t + a) ^ (m - 3 * n) * iteratedDeriv 3 Φ (similarityVar a n t x) +
        α * (t + a) ^ (3 * m - n) *
          deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) (similarityVar a n t x) +
        lam * ((t + a) ^ μ * (t + a) ^ (-3 * m - n)) *
          deriv (coupledFluxFirst S Φ Ψ) (similarityVar a n t x) := by ring
    _ = _ := by rw [hrpow]

/-- Refined general-exponent scaling expansion of the second coupled mKdV residual under
nonvanishing profiles and differentiable coupling `T`. -/
theorem mkdvCoupledSecondResidual_similarityAnsatz {α lam a μ m n : ℝ} {T : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {t x : ℝ} (ht : 0 < t + a) (hΦ : ContDiffAt ℝ 3 Φ (similarityVar a n t x))
    (hΨ : ContDiffAt ℝ 3 Ψ (similarityVar a n t x)) (hΦ_ne : Φ (similarityVar a n t x) ≠ 0)
    (hΨ_ne : Ψ (similarityVar a n t x) ≠ 0)
    (hT : DifferentiableAt ℝ T (Φ (similarityVar a n t x) / Ψ (similarityVar a n t x))) :
    mkdvCoupledSecondResidual α lam a μ T (similarityAnsatz a m n Φ) (similarityAnsatz a m n Ψ)
        t x =
      m * (t + a) ^ (m - 1) * Ψ (similarityVar a n t x) -
        n * similarityVar a n t x * (t + a) ^ (m - 1) * deriv Ψ (similarityVar a n t x) +
        (t + a) ^ (m - 3 * n) * iteratedDeriv 3 Ψ (similarityVar a n t x) +
        α * (t + a) ^ (3 * m - n) *
          deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Ψ ζ) (similarityVar a n t x) +
        lam * (t + a) ^ (μ - 3 * m - n) *
          deriv (coupledFluxSecond T Φ Ψ) (similarityVar a n t x) := by
  rw [mkdvCoupledSecondResidual_eq_first_swap,
    mkdvCoupledFirstResidual_similarityAnsatz_of_ne_zero ht hΨ hΦ hΨ_ne hΦ_ne hT]
  congr 1
  congr 1
  have hfun : (fun ζ ↦ ((Ψ ζ) ^ 2 + (Φ ζ) ^ 2) * Ψ ζ) =
      (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Ψ ζ) := by
    ext ζ
    ring
  rw [hfun]

/-- Matching all four powers of `t + a` in the similarity reduction expansion uniquely determines
the scaling exponents `(m, n, μ) = (-1 / 3, 1 / 3, -2)`. -/
theorem scaling_exponents_iff (m n μ : ℝ) :
    (m - 1 = m - 3 * n ∧ m - 3 * n = 3 * m - n ∧ 3 * m - n = μ - 3 * m - n) ↔
      m = -1 / 3 ∧ n = 1 / 3 ∧ μ = -2 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hn : n = 1 / 3 := by linarith
    have hm : m = -1 / 3 := by linarith
    have hmu : μ = -2 := by linarith
    exact ⟨hm, hn, hmu⟩
  · rintro ⟨rfl, rfl, rfl⟩
    constructor <;> [norm_num; constructor <;> norm_num]

/-- Common power of `t + a` at the matched scaling exponents `(m, n, μ) = (-1 / 3, 1 / 3, -2)`
is `-4 / 3`. -/
theorem matched_scaling_exponent :
    (-1 / 3 : ℝ) - 1 = -4 / 3 ∧ (-1 / 3 : ℝ) - 3 * (1 / 3) = -4 / 3 ∧
      3 * (-1 / 3 : ℝ) - (1 / 3) = -4 / 3 ∧ (-2 : ℝ) - 3 * (-1 / 3) - (1 / 3) = -4 / 3 := by
  norm_num

end Papers.arxiv_2605_26939
