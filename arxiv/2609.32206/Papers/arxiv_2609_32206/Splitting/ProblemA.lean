module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Operator Splitting: Problem A (Constant-Coefficient Free Streaming) and Lemma 1

Formalization under standard Lean axioms of the free-streaming subproblem (Problem $\mathcal{A}$,
Section 3.1) of Gambo and Rossmanith, *Positivity-preserving
semi-Lagrangian discontinuous Galerkin methods for multi-species Vlasov–Ampère models of plasma*
(`arXiv:2609.32206v1`).

## Main declarations

* `IsProblemASol`, `problemACharSol`, `isProblemASol_charSol`,
  `eq_problemACharSol_of_isProblemASol`.
* `momentHierarchy`, `moment_hierarchy_pde`, `problemA_invariant`,
  `problemACharSol_period_invariant`, `problemACharSol_mass_momentum_energy_invariant`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`), Section 3.1:
  - Problem $\mathcal{A}$ `\eqref{eq:free-streaming}` and `\eqref{eqn:char-method-A}`:
    `IsProblemASol`, `problemACharSol`, `isProblemASol_charSol`,
    `eq_problemACharSol_of_isProblemASol`.
  - Lemma 1: `momentHierarchy`, `moment_hierarchy_pde`,
    `problemA_invariant`, `problemACharSol_period_invariant`,
    `problemACharSol_mass_momentum_energy_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2609_32206

/-! ### Problem A: Constant-Coefficient Free-Streaming Subproblem -/

section ProblemA

/-- Solution predicate for the multi-species 1D1V free-streaming subproblem (Problem A):
`f_{s,t} + v * f_{s,x} = 0` for every species `s` and `E_{,t} = 0`, with explicit
differentiability guards in `t` and `x`. -/
def IsProblemASol {S : ℕ} (f : Fin S → ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) : Prop :=
  (∀ s t x v,
      DifferentiableAt ℝ (fun τ ↦ f s τ x v) t ∧
      DifferentiableAt ℝ (fun y ↦ f s t y v) x ∧
      deriv (fun τ ↦ f s τ x v) t + v * deriv (fun y ↦ f s t y v) x = 0) ∧
    (∀ t x, DifferentiableAt ℝ (fun τ ↦ E τ x) t ∧ deriv (fun τ ↦ E τ x) t = 0)

/-- Explicit defining formula for `IsProblemASol`. -/
theorem isProblemASol_def {S : ℕ} (f : Fin S → ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) :
    IsProblemASol f E =
      ((∀ s t x v,
          DifferentiableAt ℝ (fun τ ↦ f s τ x v) t ∧
          DifferentiableAt ℝ (fun y ↦ f s t y v) x ∧
          deriv (fun τ ↦ f s τ x v) t + v * deriv (fun y ↦ f s t y v) x = 0) ∧
        (∀ t x, DifferentiableAt ℝ (fun τ ↦ E τ x) t ∧ deriv (fun τ ↦ E τ x) t = 0)) := rfl

/-- Characterization of `IsProblemASol`. -/
@[simp, grind =]
theorem isProblemASol_iff {S : ℕ} (f : Fin S → ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) :
    IsProblemASol f E ↔
      (∀ s t x v,
          DifferentiableAt ℝ (fun τ ↦ f s τ x v) t ∧
          DifferentiableAt ℝ (fun y ↦ f s t y v) x ∧
          deriv (fun τ ↦ f s τ x v) t + v * deriv (fun y ↦ f s t y v) x = 0) ∧
        (∀ t x, DifferentiableAt ℝ (fun τ ↦ E τ x) t ∧ deriv (fun τ ↦ E τ x) t = 0) :=
  Iff.rfl

/-- Exact characteristic solution of Problem A over step `dt` from initial datum `f0`. -/
def problemACharSol (f0 : ℝ → ℝ → ℝ) (dt x v : ℝ) : ℝ :=
  f0 (x - v * dt) v

/-- Explicit defining formula for `problemACharSol`. -/
theorem problemACharSol_def (f0 : ℝ → ℝ → ℝ) :
    problemACharSol f0 = fun dt x v ↦ f0 (x - v * dt) v := rfl

/-- Evaluation formula for `problemACharSol`. -/
@[simp, grind =]
theorem problemACharSol_apply (f0 : ℝ → ℝ → ℝ) (dt x v : ℝ) :
    problemACharSol f0 dt x v = f0 (x - v * dt) v := rfl

/-- Zero time step leaves the distribution unchanged in `problemACharSol`. -/
@[grind =]
theorem problemACharSol_zero (f0 : ℝ → ℝ → ℝ) (x v : ℝ) :
    problemACharSol f0 0 x v = f0 x v := by
  simp [problemACharSol_apply]

/-- Semigroup property of `problemACharSol` under addition of time steps. -/
theorem problemACharSol_add (f0 : ℝ → ℝ → ℝ) (dt₁ dt₂ x v : ℝ) :
    problemACharSol (fun x' v' ↦ problemACharSol f0 dt₁ x' v') dt₂ x v =
      problemACharSol f0 (dt₁ + dt₂) x v := by
  simp only [problemACharSol_apply]
  congr 1
  ring

/-- The characteristic solution `(s, t, x, v) ↦ problemACharSol (f0 s) (t - tn) x v` together
with a time-independent electric field `E0` solves Problem A whenever each slice `x ↦ f0 s x v`
is differentiable. -/
theorem isProblemASol_charSol {S : ℕ} (f0 : Fin S → ℝ → ℝ → ℝ) (E0 : ℝ → ℝ) (tn : ℝ)
    (hf0 : ∀ s v, Differentiable ℝ (fun x ↦ f0 s x v)) :
    IsProblemASol (fun s t x v ↦ problemACharSol (f0 s) (t - tn) x v) (fun _ x ↦ E0 x) := by
  refine ⟨fun s t x v ↦ ?_, fun t x ↦ ⟨differentiableAt_const _, deriv_const t (E0 x)⟩⟩
  have hdt : HasDerivAt (fun τ ↦ f0 s (x - v * (τ - tn)) v)
      (deriv (fun y ↦ f0 s y v) (x - v * (t - tn)) * (-v)) t := by
    have hin : HasDerivAt (fun τ ↦ x - v * (τ - tn)) (-v) t := by
      have hlin := ((hasDerivAt_id t).sub_const tn).const_mul v
      simpa using hlin.const_sub x
    exact (hf0 s v (x - v * (t - tn))).hasDerivAt.comp t hin
  have hdx : HasDerivAt (fun y ↦ f0 s (y - v * (t - tn)) v)
      (deriv (fun y ↦ f0 s y v) (x - v * (t - tn)) * 1) x := by
    have hin : HasDerivAt (fun y ↦ y - v * (t - tn)) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (v * (t - tn))
    exact (hf0 s v (x - v * (t - tn))).hasDerivAt.comp x hin
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [show (fun τ ↦ problemACharSol (f0 s) (τ - tn) x v) =
      fun τ ↦ f0 s (x - v * (τ - tn)) v from rfl, hdt.deriv,
    show (fun y ↦ problemACharSol (f0 s) (t - tn) y v) =
      fun y ↦ f0 s (y - v * (t - tn)) v from rfl, hdx.deriv]
  ring

/-- Uniqueness along characteristics for Problem A: any jointly differentiable solution `(f, E)`
satisfies `f s t x v = problemACharSol (f s tn) (t - tn) x v` and `E t x = E tn x`. -/
theorem eq_problemACharSol_of_isProblemASol {S : ℕ} {f : Fin S → ℝ → ℝ → ℝ → ℝ}
    {E : ℝ → ℝ → ℝ} (hsol : IsProblemASol f E)
    (hdiff : ∀ s v τ y, DifferentiableAt ℝ (Function.uncurry (fun t' x' ↦ f s t' x' v)) (τ, y))
    (s : Fin S) (tn t x v : ℝ) :
    f s t x v = problemACharSol (f s tn) (t - tn) x v ∧ E t x = E tn x := by
  constructor
  · let x₀ : ℝ := x - v * t
    let γ : ℝ → ℝ := fun τ ↦ f s τ (x₀ + v * τ) v
    have hγ : ∀ τ, HasDerivAt γ 0 τ := fun τ ↦ by
      let L := fderiv ℝ (Function.uncurry (fun t' x' ↦ f s t' x' v)) (τ, x₀ + v * τ)
      have hL : HasFDerivAt (Function.uncurry (fun t' x' ↦ f s t' x' v)) L (τ, x₀ + v * τ) :=
        (hdiff s v τ (x₀ + v * τ)).hasFDerivAt
      have ht : HasDerivAt (fun r ↦ f s r (x₀ + v * τ) v) (L (1, 0)) τ := by
        simpa [Function.comp_def, Function.uncurry] using
          hL.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (x₀ + v * τ)))
      have hx : HasDerivAt (fun y ↦ f s τ y v) (L (0, 1)) (x₀ + v * τ) := by
        simpa [Function.comp_def, Function.uncurry] using
          hL.comp_hasDerivAt (x₀ + v * τ)
            ((hasDerivAt_const (x₀ + v * τ) τ).prodMk (hasDerivAt_id (x₀ + v * τ)))
      have hcurve : HasDerivAt (fun r ↦ (r, x₀ + v * r)) (1, v) τ := by
        have hxlin : HasDerivAt (fun r ↦ x₀ + v * r) v τ := by
          simpa using ((hasDerivAt_id τ).const_mul v).const_add x₀
        exact (hasDerivAt_id τ).prodMk hxlin
      have hcomp : HasDerivAt γ (L (1, v)) τ := by
        simpa [γ, Function.comp_def, Function.uncurry] using hL.comp_hasDerivAt τ hcurve
      refine hcomp.congr_deriv ?_
      have hvec : ((1 : ℝ), v) = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
        ← ht.deriv, ← hx.deriv]
      exact (hsol.1 s τ (x₀ + v * τ) v).2.2
    have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hγ τ).differentiableAt)
      (fun τ ↦ (hγ τ).deriv) t tn
    have hx_t : x₀ + v * t = x := by dsimp [x₀]; ring
    have hx_tn : x₀ + v * tn = x - v * (t - tn) := by dsimp [x₀]; ring
    simpa [γ, hx_t, hx_tn, problemACharSol_apply] using hconst
  · exact is_const_of_deriv_eq_zero (fun τ ↦ (hsol.2 τ x).1) (fun τ ↦ (hsol.2 τ x).2) t tn

/-- Mass-weighted `p`-th velocity moment hierarchy `M_p(t, x) = ∑ s, m_s ∫ v^p f_s(t,x,v) dv`. -/
def momentHierarchy {S : ℕ} (m : Fin S → ℝ) (f : Fin S → ℝ → ℝ → ℝ → ℝ)
    (p : ℕ) (t x : ℝ) : ℝ :=
  ∑ s, m s * ∫ v : ℝ, v ^ p * f s t x v

/-- Explicit defining formula for `momentHierarchy`. -/
theorem momentHierarchy_def {S : ℕ} (m : Fin S → ℝ) (f : Fin S → ℝ → ℝ → ℝ → ℝ)
    (p : ℕ) :
    momentHierarchy m f p = fun t x ↦ ∑ s, m s * ∫ v : ℝ, v ^ p * f s t x v := rfl

/-- Evaluation formula for `momentHierarchy`. -/
@[simp, grind =]
theorem momentHierarchy_apply {S : ℕ} (m : Fin S → ℝ) (f : Fin S → ℝ → ℝ → ℝ → ℝ)
    (p : ℕ) (t x : ℝ) :
    momentHierarchy m f p t x = ∑ s, m s * ∫ v : ℝ, v ^ p * f s t x v := rfl

private lemma hasDerivAt_weighted_moment {w : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {gx : ℝ → ℝ → ℝ}
    {x₀ : ℝ} {bound : ℝ → ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀)
    (hmeas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun v ↦ w v * g x v) volume)
    (hint0 : Integrable (fun v ↦ w v * g x₀ v) volume)
    (hmeas' : AEStronglyMeasurable (fun v ↦ w v * gx x₀ v) volume)
    (hbound : ∀ᵐ v ∂volume, ∀ x ∈ s, |w v * gx x v| ≤ bound v)
    (hbound_int : Integrable bound volume)
    (hdiff : ∀ᵐ v ∂volume, ∀ x ∈ s, HasDerivAt (fun y ↦ g y v) (gx x v) x) :
    Integrable (fun v ↦ w v * gx x₀ v) volume ∧
      HasDerivAt (fun x ↦ ∫ v : ℝ, w v * g x v) (∫ v : ℝ, w v * gx x₀ v) x₀ := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x v ↦ w v * g x v)
    (F' := fun x v ↦ w v * gx x v) hs hmeas hint0 hmeas' ?_ hbound_int ?_
  · filter_upwards [hbound] with v hv x hx; simpa only [Real.norm_eq_abs] using hv x hx
  · filter_upwards [hdiff] with v hv x hx; exact (hv x hx).const_mul (w v)

/-- Moment hierarchy PDE `M_{p,t} + M_{p+1,x} = 0` for Problem A under dominated differentiation
under the `v`-integral. -/
theorem moment_hierarchy_pde {S : ℕ} (m : Fin S → ℝ) (f : Fin S → ℝ → ℝ → ℝ → ℝ)
    (E : ℝ → ℝ → ℝ) (hsol : IsProblemASol f E) (p : ℕ) (t x : ℝ)
    {st sx : Set ℝ} (hst : st ∈ 𝓝 t) (hsx : sx ∈ 𝓝 x) {bt bx : Fin S → ℝ → ℝ}
    (ht_meas : ∀ s, ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun v ↦ v ^ p * f s τ x v) volume)
    (hx_meas : ∀ s, ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun v ↦ v ^ (p + 1) * f s t y v) volume)
    (ht_int : ∀ s, Integrable (fun v ↦ v ^ p * f s t x v) volume)
    (hx_int : ∀ s, Integrable (fun v ↦ v ^ (p + 1) * f s t x v) volume)
    (ht_dmeas : ∀ s, AEStronglyMeasurable
      (fun v ↦ v ^ p * deriv (fun τ ↦ f s τ x v) t) volume)
    (hx_dmeas : ∀ s, AEStronglyMeasurable
      (fun v ↦ v ^ (p + 1) * deriv (fun y ↦ f s t y v) x) volume)
    (ht_bound : ∀ s, ∀ᵐ v ∂volume, ∀ τ ∈ st,
      |v ^ p * deriv (fun r ↦ f s r x v) τ| ≤ bt s v)
    (hx_bound : ∀ s, ∀ᵐ v ∂volume, ∀ y ∈ sx,
      |v ^ (p + 1) * deriv (fun z ↦ f s t z v) y| ≤ bx s v)
    (ht_bint : ∀ s, Integrable (bt s) volume)
    (hx_bint : ∀ s, Integrable (bx s) volume) :
    HasDerivAt (fun τ ↦ momentHierarchy m f p τ x)
      (∑ s, m s * ∫ v : ℝ, v ^ p * deriv (fun τ ↦ f s τ x v) t) t ∧
    HasDerivAt (fun y ↦ momentHierarchy m f (p + 1) t y)
      (∑ s, m s * ∫ v : ℝ, v ^ (p + 1) * deriv (fun y ↦ f s t y v) x) x ∧
    deriv (fun τ ↦ momentHierarchy m f p τ x) t +
      deriv (fun y ↦ momentHierarchy m f (p + 1) t y) x = 0 := by
  have ht_spec : ∀ s, Integrable (fun v ↦ v ^ p * deriv (fun τ ↦ f s τ x v) t) volume ∧
      HasDerivAt (fun τ ↦ ∫ v : ℝ, v ^ p * f s τ x v)
        (∫ v : ℝ, v ^ p * deriv (fun τ ↦ f s τ x v) t) t := fun s ↦
    hasDerivAt_weighted_moment hst (ht_meas s) (ht_int s) (ht_dmeas s) (ht_bound s)
      (ht_bint s) (ae_of_all _ fun v τ _ ↦ (hsol.1 s τ x v).1.hasDerivAt)
  have hx_spec : ∀ s, Integrable (fun v ↦ v ^ (p + 1) * deriv (fun y ↦ f s t y v) x) volume ∧
      HasDerivAt (fun y ↦ ∫ v : ℝ, v ^ (p + 1) * f s t y v)
        (∫ v : ℝ, v ^ (p + 1) * deriv (fun y ↦ f s t y v) x) x := fun s ↦
    hasDerivAt_weighted_moment hsx (hx_meas s) (hx_int s) (hx_dmeas s) (hx_bound s)
      (hx_bint s) (ae_of_all _ fun v y _ ↦ (hsol.1 s t y v).2.1.hasDerivAt)
  have hMt : HasDerivAt (fun τ ↦ momentHierarchy m f p τ x)
      (∑ s, m s * ∫ v : ℝ, v ^ p * deriv (fun τ ↦ f s τ x v) t) t := by
    change HasDerivAt (fun τ ↦ ∑ s : Fin S, m s * ∫ v : ℝ, v ^ p * f s τ x v) _ t
    exact HasDerivAt.fun_sum fun s _ ↦ (ht_spec s).2.const_mul (m s)
  have hMx : HasDerivAt (fun y ↦ momentHierarchy m f (p + 1) t y)
      (∑ s, m s * ∫ v : ℝ, v ^ (p + 1) * deriv (fun y ↦ f s t y v) x) x := by
    change HasDerivAt (fun y ↦ ∑ s : Fin S, m s * ∫ v : ℝ, v ^ (p + 1) * f s t y v) _ x
    exact HasDerivAt.fun_sum fun s _ ↦ (hx_spec s).2.const_mul (m s)
  refine ⟨hMt, hMx, ?_⟩
  rw [hMt.deriv, hMx.deriv, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← mul_add, ← integral_add (ht_spec s).1 (hx_spec s).1]
  have hzero : (fun v ↦ (v ^ p * deriv (fun τ ↦ f s τ x v) t) +
      v ^ (p + 1) * deriv (fun y ↦ f s t y v) x) = 0 := by
    ext v
    have hpde := (hsol.1 s t x v).2.2
    calc v ^ p * deriv (fun τ ↦ f s τ x v) t + v ^ (p + 1) * deriv (fun y ↦ f s t y v) x
        = v ^ p * (deriv (fun τ ↦ f s τ x v) t + v * deriv (fun y ↦ f s t y v) x) := by
          rw [pow_succ]; ring
      _ = 0 := by rw [hpde, mul_zero]
  rw [hzero, Pi.zero_def, integral_zero, mul_zero]

/-- Global PDE invariants for Problem A: for any `C¹` Problem A solution satisfying
dominated velocity decay near `t₀` and `[xMin, xMax]` and zero-flux boundary condition
`M_{p+1}(t₀, xMax) = M_{p+1}(t₀, xMin)` (e.g. periodic or compactly supported in `x`), the
spatial integral `∫ x in xMin..xMax, M_p(t, x) dx` and field energy `∫ x in xMin..xMax, E^2/2`
each have zero time derivative at `t₀`, yielding exact conservation of total mass (`p = 0`),
momentum (`p = 1`), and kinetic + field energy (`1/2 E^2 + 1/2 M_2`). -/
theorem problemA_invariant {S : ℕ} (m : Fin S → ℝ) (f : Fin S → ℝ → ℝ → ℝ → ℝ)
    (E : ℝ → ℝ → ℝ) (hsol : IsProblemASol f E)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f s q.1 q.2.1 q.2.2))
    (xMin xMax : ℝ) (p : ℕ) (t₀ : ℝ)
    (hdom : ∀ s, ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ t ∈ Metric.ball t₀ δ,
        ∀ x ∈ Set.Ioo (min xMin xMax - δ) (max xMin xMax + δ), ∀ v : ℝ,
          (1 + |v|) ^ (p + 1) *
            (|f s t x v| + |deriv (fun τ ↦ f s τ x v) t| +
              |deriv (fun y ↦ f s t y v) x|) ≤ b v)
    (hflux : momentHierarchy m f (p + 1) t₀ xMax = momentHierarchy m f (p + 1) t₀ xMin) :
    HasDerivAt (fun t ↦ ∫ x in xMin..xMax, momentHierarchy m f p t x) 0 t₀ ∧
    HasDerivAt (fun t ↦ ∫ x in xMin..xMax, (E t x ^ 2 / 2)) 0 t₀ := by
  have hE_const : (fun t ↦ ∫ x in xMin..xMax, (E t x ^ 2 / 2)) =
      fun _ ↦ ∫ x in xMin..xMax, (E t₀ x ^ 2 / 2) := by
    ext t
    congr 1
    ext x
    have hEx : E t x = E t₀ x :=
      is_const_of_deriv_eq_zero (fun τ ↦ (hsol.2 τ x).1) (fun τ ↦ (hsol.2 τ x).2) t t₀
    rw [hEx]
  refine ⟨?_, hE_const ▸ hasDerivAt_const t₀ _⟩
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · have hM0 : (fun t ↦ ∫ x in xMin..xMax, momentHierarchy m f p t x) =
        fun _ ↦ ∫ _ in xMin..xMax, (0 : ℝ) := by
      ext t; simp [momentHierarchy]
    rw [hM0]; exact hasDerivAt_const t₀ _
  · have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    choose δ hδ b hb hdom_b using hdom
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hδ s
    have hδ₀_le : ∀ s, δ₀ ≤ δ s := fun s ↦ Finset.inf'_le δ (Finset.mem_univ s)
    let st : Set ℝ := Metric.ball t₀ δ₀
    let sx : Set ℝ := Set.Ioo (min xMin xMax - δ₀) (max xMin xMax + δ₀)
    have hst : st ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ₀
    have hsub_t : ∀ s, st ⊆ Metric.ball t₀ (δ s) := fun s ↦
      Metric.ball_subset_ball (hδ₀_le s)
    have hsub_x : ∀ s, sx ⊆ Set.Ioo (min xMin xMax - δ s) (max xMin xMax + δ s) :=
      fun s x hx ↦ ⟨by linarith [hx.1, hδ₀_le s], by linarith [hx.2, hδ₀_le s]⟩
    have huIcc_sub : [[xMin, xMax]] ⊆ sx := fun x hx ↦ by
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [min_le_left xMin xMax], by linarith [le_max_right xMin xMax]⟩
      · exact ⟨by linarith [min_le_right xMin xMax], by linarith [le_max_left xMin xMax]⟩
    have hf_cont3 : ∀ s, Continuous fun q : ℝ × ℝ × ℝ ↦ f s q.1 q.2.1 q.2.2 :=
      fun s ↦ (hf_cd s).continuous
    have hft_cont3 : ∀ s, Continuous fun q : ℝ × ℝ × ℝ ↦
        deriv (fun τ ↦ f s τ q.2.1 q.2.2) q.1 := fun s ↦ by
      have heq : (fun q : ℝ × ℝ × ℝ ↦ deriv (fun τ ↦ f s τ q.2.1 q.2.2) q.1) =
          fun q ↦ fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ f s r.1 r.2.1 r.2.2) q (1, 0, 0) := by
        ext ⟨τ, x, v⟩
        have hd : HasDerivAt (fun r ↦ (r, x, v)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) τ :=
          (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (x, v))
        exact (((hf_cd s).differentiable one_ne_zero (τ, x, v)).hasFDerivAt.comp_hasDerivAt
          τ hd).deriv
      rw [heq]; exact ((hf_cd s).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hfx_cont3 : ∀ s, Continuous fun q : ℝ × ℝ × ℝ ↦
        deriv (fun y ↦ f s q.1 y q.2.2) q.2.1 := fun s ↦ by
      have heq : (fun q : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ f s q.1 y q.2.2) q.2.1) =
          fun q ↦ fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ f s r.1 r.2.1 r.2.2) q (0, 1, 0) := by
        ext ⟨τ, x, v⟩
        have hd : HasDerivAt (fun y ↦ (τ, y, v)) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) x :=
          (hasDerivAt_const x τ).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))
        exact (((hf_cd s).differentiable one_ne_zero (τ, x, v)).hasFDerivAt.comp_hasDerivAt
          x hd).deriv
      rw [heq]; exact ((hf_cd s).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hpow_le : ∀ {k : ℕ} (hk : k ≤ p + 1) (v : ℝ), |v ^ k| ≤ (1 + |v|) ^ (p + 1) := by
      intro k hk v
      rw [abs_pow]
      have h1 : |v| ^ k ≤ (1 + |v|) ^ k :=
        pow_le_pow_left₀ (abs_nonneg v) (by linarith [abs_nonneg v]) k
      have h2 : (1 + |v|) ^ k ≤ (1 + |v|) ^ (p + 1) :=
        pow_le_pow_right₀ (by linarith [abs_nonneg v]) hk
      exact h1.trans h2
    have hbound_f : ∀ s t x v, t ∈ st → x ∈ sx → ∀ {k : ℕ}, k ≤ p + 1 →
        ‖v ^ k * f s t x v‖ ≤ b s v := fun s t x v ht hx {k} hk ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := mul_le_mul_of_nonneg_right (hpow_le hk v) (abs_nonneg (f s t x v))
      have h2 : (1 + |v|) ^ (p + 1) * |f s t x v| ≤
          (1 + |v|) ^ (p + 1) *
            (|f s t x v| + |deriv (fun τ ↦ f s τ x v) t| + |deriv (fun y ↦ f s t y v) x|) :=
        mul_le_mul_of_nonneg_left
          (by linarith [abs_nonneg (deriv (fun τ ↦ f s τ x v) t),
            abs_nonneg (deriv (fun y ↦ f s t y v) x)]) (by positivity)
      exact h1.trans (h2.trans (hdom_b s t (hsub_t s ht) x (hsub_x s hx) v))
    have hbound_ft : ∀ s t x v, t ∈ st → x ∈ sx → ∀ {k : ℕ}, k ≤ p + 1 →
        ‖v ^ k * deriv (fun τ ↦ f s τ x v) t‖ ≤ b s v := fun s t x v ht hx {k} hk ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := mul_le_mul_of_nonneg_right (hpow_le hk v)
        (abs_nonneg (deriv (fun τ ↦ f s τ x v) t))
      have h2 : (1 + |v|) ^ (p + 1) * |deriv (fun τ ↦ f s τ x v) t| ≤
          (1 + |v|) ^ (p + 1) *
            (|f s t x v| + |deriv (fun τ ↦ f s τ x v) t| + |deriv (fun y ↦ f s t y v) x|) :=
        mul_le_mul_of_nonneg_left
          (by linarith [abs_nonneg (f s t x v),
            abs_nonneg (deriv (fun y ↦ f s t y v) x)]) (by positivity)
      exact h1.trans (h2.trans (hdom_b s t (hsub_t s ht) x (hsub_x s hx) v))
    have hbound_fx : ∀ s t x v, t ∈ st → x ∈ sx → ∀ {k : ℕ}, k ≤ p + 1 →
        ‖v ^ k * deriv (fun y ↦ f s t y v) x‖ ≤ b s v := fun s t x v ht hx {k} hk ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := mul_le_mul_of_nonneg_right (hpow_le hk v)
        (abs_nonneg (deriv (fun y ↦ f s t y v) x))
      have h2 : (1 + |v|) ^ (p + 1) * |deriv (fun y ↦ f s t y v) x| ≤
          (1 + |v|) ^ (p + 1) *
            (|f s t x v| + |deriv (fun τ ↦ f s τ x v) t| + |deriv (fun y ↦ f s t y v) x|) :=
        mul_le_mul_of_nonneg_left
          (by linarith [abs_nonneg (f s t x v),
            abs_nonneg (deriv (fun τ ↦ f s τ x v) t)]) (by positivity)
      exact h1.trans (h2.trans (hdom_b s t (hsub_t s ht) x (hsub_x s hx) v))
    have hcont_f_v : ∀ s τ y, Continuous fun v ↦ f s τ y v := fun s τ y ↦
      (hf_cont3 s).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hcont_ft_v : ∀ s τ y, Continuous fun v ↦ deriv (fun r ↦ f s r y v) τ := fun s τ y ↦
      (hft_cont3 s).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hcont_fx_v : ∀ s τ y, Continuous fun v ↦ deriv (fun z ↦ f s τ z v) y := fun s τ y ↦
      (hfx_cont3 s).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hpde_sx : ∀ t ∈ st, ∀ x ∈ sx,
        HasDerivAt (fun τ ↦ momentHierarchy m f p τ x)
          (∑ s, m s * ∫ v : ℝ, v ^ p * deriv (fun τ ↦ f s τ x v) t) t ∧
        HasDerivAt (fun y ↦ momentHierarchy m f (p + 1) t y)
          (∑ s, m s * ∫ v : ℝ, v ^ (p + 1) * deriv (fun y ↦ f s t y v) x) x ∧
        deriv (fun τ ↦ momentHierarchy m f p τ x) t +
          deriv (fun y ↦ momentHierarchy m f (p + 1) t y) x = 0 := fun t ht x hx ↦ by
      have ht_nhds : st ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds ht
      have hx_nhds : sx ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
      refine moment_hierarchy_pde m f E hsol p t x ht_nhds hx_nhds ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hb
      · exact fun s ↦ Eventually.of_forall fun τ ↦
          ((continuous_pow p).mul (hcont_f_v s τ x)).aestronglyMeasurable
      · exact fun s ↦ Eventually.of_forall fun y ↦
          ((continuous_pow (p + 1)).mul (hcont_f_v s t y)).aestronglyMeasurable
      · exact fun s ↦ (hb s).mono'
          ((continuous_pow p).mul (hcont_f_v s t x)).aestronglyMeasurable
          (ae_of_all _ fun v ↦ hbound_f s t x v ht hx (Nat.le_succ p))
      · exact fun s ↦ (hb s).mono'
          ((continuous_pow (p + 1)).mul (hcont_f_v s t x)).aestronglyMeasurable
          (ae_of_all _ fun v ↦ hbound_f s t x v ht hx le_rfl)
      · exact fun s ↦ ((continuous_pow p).mul (hcont_ft_v s t x)).aestronglyMeasurable
      · exact fun s ↦ ((continuous_pow (p + 1)).mul (hcont_fx_v s t x)).aestronglyMeasurable
      · exact fun s ↦ ae_of_all _ fun v τ hτ ↦
          by simpa only [Real.norm_eq_abs] using hbound_ft s τ x v hτ hx (Nat.le_succ p)
      · exact fun s ↦ ae_of_all _ fun v y hy ↦
          by simpa only [Real.norm_eq_abs] using hbound_fx s t y v ht hy le_rfl
    have hsum_contOn : ∀ (g : Fin S → ℝ → ℝ), (∀ s, ContinuousOn (g s) sx) →
        ContinuousOn (fun x ↦ ∑ s : Fin S, g s x) sx := fun g hg ↦ by
      induction (Finset.univ : Finset (Fin S)) using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert _ _ ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hg _).add ih
    have hM_cont : ∀ t ∈ st, ContinuousOn (fun x ↦ momentHierarchy m f p t x) sx := fun t ht ↦ by
      refine hsum_contOn _ fun s ↦ continuousOn_const.mul ?_
      refine continuousOn_of_dominated
        (fun x _ ↦ ((continuous_pow p).mul (hcont_f_v s t x)).aestronglyMeasurable)
        (fun x hx ↦ ae_of_all _ fun v ↦ hbound_f s t x v ht hx (Nat.le_succ p))
        (hb s) (ae_of_all _ fun v ↦ Continuous.continuousOn ?_)
      exact continuous_const.mul ((hf_cont3 s).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    have ht₀ : t₀ ∈ st := Metric.mem_ball_self hδ₀
    have hMt_cont : ContinuousOn
        (fun x ↦ ∑ s : Fin S, m s * ∫ v : ℝ, v ^ p * deriv (fun τ ↦ f s τ x v) t₀) sx := by
      refine hsum_contOn _ fun s ↦ continuousOn_const.mul ?_
      refine continuousOn_of_dominated
        (fun x _ ↦ ((continuous_pow p).mul (hcont_ft_v s t₀ x)).aestronglyMeasurable)
        (fun x hx ↦ ae_of_all _ fun v ↦ hbound_ft s t₀ x v ht₀ hx (Nat.le_succ p))
        (hb s) (ae_of_all _ fun v ↦ Continuous.continuousOn ?_)
      exact continuous_const.mul ((hft_cont3 s).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    have hMx_cont : ContinuousOn
        (fun x ↦ ∑ s : Fin S, m s * ∫ v : ℝ, v ^ (p + 1) * deriv (fun y ↦ f s t₀ y v) x) sx := by
      refine hsum_contOn _ fun s ↦ continuousOn_const.mul ?_
      refine continuousOn_of_dominated
        (fun x _ ↦ ((continuous_pow (p + 1)).mul (hcont_fx_v s t₀ x)).aestronglyMeasurable)
        (fun x hx ↦ ae_of_all _ fun v ↦ hbound_fx s t₀ x v ht₀ hx le_rfl)
        (hb s) (ae_of_all _ fun v ↦ Continuous.continuousOn ?_)
      exact continuous_const.mul ((hfx_cont3 s).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    have hM_meas : ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (fun x ↦ momentHierarchy m f p t x)
          (volume.restrict (Ι xMin xMax)) :=
      Filter.eventually_of_mem hst fun t ht ↦
        ((hM_cont t ht).mono huIcc_sub).intervalIntegrable.def'.aestronglyMeasurable
    have hM_int : IntervalIntegrable (fun x ↦ momentHierarchy m f p t₀ x) volume xMin xMax :=
      ((hM_cont t₀ ht₀).mono huIcc_sub).intervalIntegrable
    have hMt_eq_sum : ∀ t ∈ st, ∀ x ∈ sx,
        deriv (fun τ ↦ momentHierarchy m f p τ x) t =
          ∑ s : Fin S, m s * ∫ v : ℝ, v ^ p * deriv (fun τ ↦ f s τ x v) t :=
      fun t ht x hx ↦ (hpde_sx t ht x hx).1.deriv
    have hMx_eq_sum : ∀ x ∈ sx,
        deriv (fun y ↦ momentHierarchy m f (p + 1) t₀ y) x =
          ∑ s : Fin S, m s * ∫ v : ℝ, v ^ (p + 1) * deriv (fun y ↦ f s t₀ y v) x :=
      fun x hx ↦ (hpde_sx t₀ ht₀ x hx).2.1.deriv
    have hMt_meas : AEStronglyMeasurable
        (fun x ↦ deriv (fun τ ↦ momentHierarchy m f p τ x) t₀)
        (volume.restrict (Ι xMin xMax)) := by
      refine ((hMt_cont.mono huIcc_sub).intervalIntegrable.def'.aestronglyMeasurable).congr ?_
      exact ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦
        (hMt_eq_sum t₀ ht₀ x (huIcc_sub (Set.uIoc_subset_uIcc hx))).symm
    let C : ℝ := ∑ s : Fin S, |m s| * ∫ v : ℝ, b s v
    have hMt_bound : ∀ᵐ x ∂volume, x ∈ Ι xMin xMax → ∀ t ∈ st,
        ‖deriv (fun τ ↦ momentHierarchy m f p τ x) t‖ ≤ C :=
      ae_of_all _ fun x hx t ht ↦ by
        have hxsx : x ∈ sx := huIcc_sub (Set.uIoc_subset_uIcc hx)
        rw [hMt_eq_sum t ht x hxsx, Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (m s))
        rw [← Real.norm_eq_abs (∫ v : ℝ, v ^ p * deriv (fun τ ↦ f s τ x v) t)]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hint_lhs : Integrable (fun v ↦ ‖v ^ p * deriv (fun τ ↦ f s τ x v) t‖) :=
          ((hb s).mono'
            ((continuous_pow p).mul (hcont_ft_v s t x)).aestronglyMeasurable
            (ae_of_all _ fun v ↦ hbound_ft s t x v ht hxsx (Nat.le_succ p))).norm
        exact integral_mono hint_lhs (hb s) fun v ↦ hbound_ft s t x v ht hxsx (Nat.le_succ p)
    have hM_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x ↦ momentHierarchy m f p t x)
      (F' := fun t x ↦ deriv (fun τ ↦ momentHierarchy m f p τ x) t)
      hst hM_meas hM_int hMt_meas hMt_bound intervalIntegrable_const
      (ae_of_all _ fun x hx t ht ↦
        (hpde_sx t ht x (huIcc_sub (Set.uIoc_subset_uIcc hx))).1.congr_deriv
          (hMt_eq_sum t ht x (huIcc_sub (Set.uIoc_subset_uIcc hx))).symm)
    have hMx_int : IntervalIntegrable
        (fun x ↦ ∑ s : Fin S, m s * ∫ v : ℝ, v ^ (p + 1) * deriv (fun y ↦ f s t₀ y v) x)
        volume xMin xMax :=
      (hMx_cont.mono huIcc_sub).intervalIntegrable
    have hflux_int :
        (∫ x in xMin..xMax,
          ∑ s : Fin S, m s * ∫ v : ℝ, v ^ (p + 1) * deriv (fun y ↦ f s t₀ y v) x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ (hpde_sx t₀ ht₀ x (huIcc_sub hx)).2.1) hMx_int, hflux, sub_self]
    have hMt_eq :
        (∫ x in xMin..xMax, deriv (fun τ ↦ momentHierarchy m f p τ x) t₀) = 0 := by
      have hcongr : EqOn (fun x ↦ deriv (fun τ ↦ momentHierarchy m f p τ x) t₀)
          (fun x ↦ -∑ s : Fin S, m s * ∫ v : ℝ, v ^ (p + 1) * deriv (fun y ↦ f s t₀ y v) x)
          [[xMin, xMax]] := fun x hx ↦ by
        dsimp only
        rw [← hMx_eq_sum x (huIcc_sub hx)]
        exact eq_neg_of_add_eq_zero_left (hpde_sx t₀ ht₀ x (huIcc_sub hx)).2.2
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, hflux_int,
        neg_zero]
    exact hMt_eq ▸ hM_deriv.2

/-- Direct Fubini + periodic shift invariance for the exact characteristic solution
`problemACharSol`: for any `(xMax - xMin)`-periodic integrable `f0`, the spatial integral over
`[xMin, xMax]` of every `p`-th velocity moment `∫ v^p f_s(x - v dt, v) dv` is strictly invariant
for every step size `dt : ℝ`. -/
theorem problemACharSol_period_invariant {S : ℕ} (m : Fin S → ℝ) (f0 : Fin S → ℝ → ℝ → ℝ)
    (xMin xMax dt : ℝ) (p : ℕ)
    (hper : ∀ s v, Function.Periodic (fun x ↦ f0 s x v) (xMax - xMin))
    (hint : ∀ s, Integrable (fun q : ℝ × ℝ ↦ q.2 ^ p * f0 s q.1 q.2)
      ((volume.restrict (Ι xMin xMax)).prod volume))
    (hint_shift : ∀ s, Integrable (fun q : ℝ × ℝ ↦ q.2 ^ p * f0 s (q.1 - q.2 * dt) q.2)
      ((volume.restrict (Ι xMin xMax)).prod volume)) :
    (∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, v ^ p * problemACharSol (f0 s) dt x v) =
      (∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, v ^ p * f0 s x v) := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [intervalIntegral_integral_swap (hint_shift s), intervalIntegral_integral_swap (hint s)]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hper_v : Function.Periodic (fun x ↦ v ^ p * f0 s x v) (xMax - xMin) := by
    intro x; dsimp only; exact congrArg (v ^ p * ·) (hper s v x)
  have hper_eq := hper_v.intervalIntegral_add_eq (xMin - v * dt) xMin
  rw [show xMin - v * dt + (xMax - xMin) = xMax - v * dt by ring,
    show xMin + (xMax - xMin) = xMax by ring,
    ← intervalIntegral.integral_comp_sub_right (fun x ↦ v ^ p * f0 s x v) (v * dt)] at hper_eq
  exact hper_eq

/-- Conservation of total mass (`p = 0`), momentum (`p = 1`), and total energy
(`1/2 E^2 + 1/2 M_2`) under the exact Problem A characteristic update on a periodic domain. -/
theorem problemACharSol_mass_momentum_energy_invariant {S : ℕ} (m : Fin S → ℝ)
    (f0 : Fin S → ℝ → ℝ → ℝ) (E0 : ℝ → ℝ) (xMin xMax dt : ℝ)
    (hper : ∀ s v, Function.Periodic (fun x ↦ f0 s x v) (xMax - xMin))
    (hint : ∀ p ∈ ({0, 1, 2} : Finset ℕ), ∀ s,
      Integrable (fun q : ℝ × ℝ ↦ q.2 ^ p * f0 s q.1 q.2)
        ((volume.restrict (Ι xMin xMax)).prod volume))
    (hint_shift : ∀ p ∈ ({0, 1, 2} : Finset ℕ), ∀ s,
      Integrable (fun q : ℝ × ℝ ↦ q.2 ^ p * f0 s (q.1 - q.2 * dt) q.2)
        ((volume.restrict (Ι xMin xMax)).prod volume)) :
    (∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, problemACharSol (f0 s) dt x v =
      ∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, f0 s x v) ∧
    (∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, v * problemACharSol (f0 s) dt x v =
      ∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, v * f0 s x v) ∧
    ((∫ x in xMin..xMax, E0 x ^ 2 / 2) +
        (∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 / 2 * problemACharSol (f0 s) dt x v) =
      (∫ x in xMin..xMax, E0 x ^ 2 / 2) +
        (∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 / 2 * f0 s x v)) := by
  have h0 := problemACharSol_period_invariant m f0 xMin xMax dt 0 hper
    (hint 0 (by simp)) (hint_shift 0 (by simp))
  have h1 := problemACharSol_period_invariant m f0 xMin xMax dt 1 hper
    (hint 1 (by simp)) (hint_shift 1 (by simp))
  have h2 := problemACharSol_period_invariant m f0 xMin xMax dt 2 hper
    (hint 2 (by simp)) (hint_shift 2 (by simp))
  refine ⟨by simpa using h0, by simpa using h1, ?_⟩
  have he2 :
      (∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 / 2 * problemACharSol (f0 s) dt x v) =
        (∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 / 2 * f0 s x v) := by
    have hdiv : ∀ (g : Fin S → ℝ → ℝ → ℝ),
        (∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 / 2 * g s x v) =
          (1 / 2 : ℝ) * ∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 * g s x v := fun g ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hlin :
          (∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 / 2 * g s x v) =
            (1 / 2 : ℝ) * ∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 * g s x v := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun v ↦ by ring)
      rw [hlin]; ring
    rw [hdiv (fun s x v ↦ problemACharSol (f0 s) dt x v), hdiv f0, h2]
  rw [he2]

end ProblemA

end Papers.arxiv_2609_32206

end
