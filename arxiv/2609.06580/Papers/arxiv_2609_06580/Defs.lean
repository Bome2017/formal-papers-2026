/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cortild, Mathias Staudigl, Juan
   Peypouquet, Coralia Cartis, "Stochastic Nonconvex Bilevel Optimization: Improved Rates
   Without Rare-Visit Assumption", arXiv:2609.06580 (v1), https://arxiv.org/abs/2609.06580v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Problem Setup, Stationarity, Dynamic Barrier Multipliers, and Preliminary Bounds

Core definitions and deterministic algebraic lemmas for Stochastic Dynamic Barrier Gradient Descent
(SDBGD) on smooth, possibly nonconvex simple bilevel optimization problems over a real Hilbert
space `H`:

1. **Problem `(P)` and `(\varepsilon_f, \varepsilon_g)`-stationarity**: lower-level minimizer set
   `Papers.arxiv_2609_06580.argminSet`, bilevel global optimality
   `Papers.arxiv_2609_06580.IsBilevelOptimal`, and first-order stationarity
   `Papers.arxiv_2609_06580.IsEpsStationary`.
2. **Assumptions 2.1 and 2.2**: stochastic simple bilevel well-posedness and unbiased gradient
   expectations `Papers.arxiv_2609_06580.IsBilevelProblem`, together with `L_f`/`L_g`-smoothness,
   uniform upper-level gradient bound `G_f`, and uniformly bounded variance
   `Papers.arxiv_2609_06580.HasSmoothBoundedVariance`.
3. **DBGD and SDBGD multipliers and directions**: deterministic DBGD multiplier
   `Papers.arxiv_2609_06580.dbgdMultiplier`, direction `Papers.arxiv_2609_06580.dbgdDir`,
   and the Lagrangian minimax / primal projection characterization `dbgdLagrangian`;
   denominator-only regularized SDBGD multiplier `Papers.arxiv_2609_06580.sdbgdMultiplier` and
   direction `Papers.arxiv_2609_06580.sdbgdDir`.
4. **Preliminary bounds and analysis shorthands**: quadratic inequality
   `le_two_mul_add_sq_of_le_add_mul_sqrt`, multiplier inequalities `(5a)`–`(5d)`, and the shorthand
   constants `deltaF`, `deltaG`, `nuSq`, `tauSq`, `tauConst`, `upperErrConst`, `lowerErrConst`,
   and `combinedErrConst`.

## Main declarations

- `Papers.arxiv_2609_06580.argminSet`, `Papers.arxiv_2609_06580.IsBilevelOptimal`,
  `Papers.arxiv_2609_06580.IsEpsStationary`.
- `Papers.arxiv_2609_06580.IsBilevelProblem`,
  `Papers.arxiv_2609_06580.HasSmoothBoundedVariance`.
- `Papers.arxiv_2609_06580.dbgdMultiplier`, `Papers.arxiv_2609_06580.dbgdDir`,
  `Papers.arxiv_2609_06580.dbgdLagrangian`,
  `Papers.arxiv_2609_06580.isMinOn_dbgdLagrangian`,
  `Papers.arxiv_2609_06580.isMaxOn_dbgdLagrangian_min`,
  `Papers.arxiv_2609_06580.isMinOn_half_norm_sq_dbgdDir`.
- `Papers.arxiv_2609_06580.sdbgdMultiplier`, `Papers.arxiv_2609_06580.sdbgdDir`,
  `Papers.arxiv_2609_06580.le_two_mul_add_sq_of_le_add_mul_sqrt`,
  `Papers.arxiv_2609_06580.inner_sdbgdDir_ge`,
  `Papers.arxiv_2609_06580.sdbgdMultiplier_mul_inner_sdbgdDir`,
  `Papers.arxiv_2609_06580.sdbgdMultiplier_le`,
  `Papers.arxiv_2609_06580.sdbgdMultiplier_mul_norm_sq_le`,
  `Papers.arxiv_2609_06580.norm_sdbgdDir_le`.
- `Papers.arxiv_2609_06580.deltaF`, `Papers.arxiv_2609_06580.deltaG`,
  `Papers.arxiv_2609_06580.nuSq`, `Papers.arxiv_2609_06580.tauSq`,
  `Papers.arxiv_2609_06580.tauConst`, `Papers.arxiv_2609_06580.upperErrConst`,
  `Papers.arxiv_2609_06580.lowerErrConst`, `Papers.arxiv_2609_06580.combinedErrConst`.

## Source correspondence

From `arXiv:2609.06580v1`:

- `S2_Problem.tex`: `\eqref{eq:SSNBP}` (`argminSet`, `IsBilevelOptimal`),
  `\label{ass:problem}` (`IsBilevelProblem`), `\label{ass:main}` (`HasSmoothBoundedVariance`),
  `\label{def:stationarity}` (`IsEpsStationary`).
- `S3_Algorithm.tex`: `\eqref{eq:projection_mult}` (`dbgdMultiplier`, `dbgdDir`, `dbgdLagrangian`,
  `isMinOn_dbgdLagrangian`, `isMaxOn_dbgdLagrangian_min`, `isMinOn_half_norm_sq_dbgdDir`),
  `\eqref{eq:mult}` (`sdbgdMultiplier`, `sdbgdDir`).
- `SA_Proofs.tex`: `\label{lem:quad}` (`le_two_mul_add_sq_of_le_add_mul_sqrt`),
  `\label{lem:helpful}` (`inner_sdbgdDir_ge`, `sdbgdMultiplier_mul_inner_sdbgdDir`,
  `sdbgdMultiplier_le`, `sdbgdMultiplier_mul_norm_sq_le`), and shorthand constants (`deltaF`,
  `deltaG`, `nuSq`, `tauSq`, `tauConst`, `upperErrConst`, `lowerErrConst`, `combinedErrConst`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2609_06580

/-! ### Problem `(P)`, stationarity, and standing assumptions -/

section ProblemDefs

/-- The global minimizer set `\arg\min_{y \in H} g(y)` of a real-valued objective `g : H → ℝ`. -/
def argminSet {H : Type*} (g : H → ℝ) : Set H :=
  {x : H | IsMinOn g Set.univ x}

/-- Definitional formula for `Papers.arxiv_2609_06580.argminSet`. -/
theorem argminSet_def {H : Type*} (g : H → ℝ) :
    argminSet g = {x : H | IsMinOn g Set.univ x} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2609_06580.argminSet`. -/
@[simp, grind =]
theorem mem_argminSet_iff {H : Type*} {g : H → ℝ} {x : H} :
    x ∈ argminSet g ↔ IsMinOn g Set.univ x :=
  Iff.rfl

/-- Global optimality for the simple bilevel problem `\min_{x} \{ f(x) : x ∈ \arg\min g \}`. -/
def IsBilevelOptimal {H : Type*} (f g : H → ℝ) (x : H) : Prop :=
  x ∈ argminSet g ∧ IsMinOn f (argminSet g) x

/-- Definitional formula for `Papers.arxiv_2609_06580.IsBilevelOptimal`. -/
theorem isBilevelOptimal_def {H : Type*} (f g : H → ℝ) (x : H) :
    IsBilevelOptimal f g x = (x ∈ argminSet g ∧ IsMinOn f (argminSet g) x) :=
  rfl

/-- Equivalence characterization for `Papers.arxiv_2609_06580.IsBilevelOptimal`. -/
@[simp, grind =]
theorem isBilevelOptimal_iff {H : Type*} {f g : H → ℝ} {x : H} :
    IsBilevelOptimal f g x ↔ x ∈ argminSet g ∧ IsMinOn f (argminSet g) x :=
  Iff.rfl

section Stationarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A point `x ∈ H` is `(εf, εg)`-stationary for `(P)` if there exists `lam ≥ 0` such that
`‖∇ f x + lam • ∇ g x‖ ^ 2 ≤ εf` and `‖∇ g x‖ ^ 2 ≤ εg`. -/
def IsEpsStationary (f g : H → ℝ) (εf εg : ℝ) (x : H) : Prop :=
  ∃ lam : ℝ, 0 ≤ lam ∧ ‖∇ f x + lam • ∇ g x‖ ^ 2 ≤ εf ∧ ‖∇ g x‖ ^ 2 ≤ εg

/-- Definitional formula for `Papers.arxiv_2609_06580.IsEpsStationary`. -/
theorem isEpsStationary_def (f g : H → ℝ) (εf εg : ℝ) (x : H) :
    IsEpsStationary f g εf εg x =
      (∃ lam : ℝ, 0 ≤ lam ∧ ‖∇ f x + lam • ∇ g x‖ ^ 2 ≤ εf ∧ ‖∇ g x‖ ^ 2 ≤ εg) :=
  rfl

/-- Equivalence characterization for `Papers.arxiv_2609_06580.IsEpsStationary`. -/
@[simp, grind =]
theorem isEpsStationary_iff {f g : H → ℝ} {εf εg : ℝ} {x : H} :
    IsEpsStationary f g εf εg x ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ‖∇ f x + lam • ∇ g x‖ ^ 2 ≤ εf ∧ ‖∇ g x‖ ^ 2 ≤ εg :=
  Iff.rfl

/-- Monotonicity of `(εf, εg)`-stationarity in the tolerances `εf` and `εg`. -/
theorem isEpsStationary_mono {f g : H → ℝ} {εf εf' εg εg' : ℝ} {x : H}
    (h : IsEpsStationary f g εf εg x) (hf : εf ≤ εf') (hg : εg ≤ εg') :
    IsEpsStationary f g εf' εg' x := by
  obtain ⟨lam, hlam, h1, h2⟩ := h
  exact ⟨lam, hlam, h1.trans hf, h2.trans hg⟩

end Stationarity

section Assumptions

variable {H Ξ Ζ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- Standing well-posedness and unbiased expectation assumption for the stochastic simple bilevel
problem: the stochastic realizations `fStoc ξ` and `gStoc ζ` are differentiable, `f` and `g` and
their gradients are expectations under probability measures `μξ` and `μζ`, `argminSet g` is
nonempty, and `f` is bounded below. -/
def IsBilevelProblem (μξ : Measure Ξ) (μζ : Measure Ζ) (f g : H → ℝ)
    (fStoc : Ξ → H → ℝ) (gStoc : Ζ → H → ℝ) : Prop :=
  (∀ ξ x, DifferentiableAt ℝ (fStoc ξ) x) ∧
  (∀ ζ x, DifferentiableAt ℝ (gStoc ζ) x) ∧
  (∀ x, Integrable (fun ξ ↦ fStoc ξ x) μξ ∧ f x = ∫ ξ, fStoc ξ x ∂μξ) ∧
  (∀ x, Integrable (fun ζ ↦ gStoc ζ x) μζ ∧ g x = ∫ ζ, gStoc ζ x ∂μζ) ∧
  Differentiable ℝ f ∧ Differentiable ℝ g ∧
  (∀ x, Integrable (fun ξ ↦ ∇ (fStoc ξ) x) μξ ∧ ∇ f x = ∫ ξ, ∇ (fStoc ξ) x ∂μξ) ∧
  (∀ x, Integrable (fun ζ ↦ ∇ (gStoc ζ) x) μζ ∧ ∇ g x = ∫ ζ, ∇ (gStoc ζ) x ∂μζ) ∧
  (argminSet g).Nonempty ∧
  BddBelow (Set.range f)

/-- Definitional formula for `Papers.arxiv_2609_06580.IsBilevelProblem`. -/
theorem isBilevelProblem_def (μξ : Measure Ξ) (μζ : Measure Ζ) (f g : H → ℝ)
    (fStoc : Ξ → H → ℝ) (gStoc : Ζ → H → ℝ) :
    IsBilevelProblem μξ μζ f g fStoc gStoc =
      ((∀ ξ x, DifferentiableAt ℝ (fStoc ξ) x) ∧
      (∀ ζ x, DifferentiableAt ℝ (gStoc ζ) x) ∧
      (∀ x, Integrable (fun ξ ↦ fStoc ξ x) μξ ∧ f x = ∫ ξ, fStoc ξ x ∂μξ) ∧
      (∀ x, Integrable (fun ζ ↦ gStoc ζ x) μζ ∧ g x = ∫ ζ, gStoc ζ x ∂μζ) ∧
      Differentiable ℝ f ∧ Differentiable ℝ g ∧
      (∀ x, Integrable (fun ξ ↦ ∇ (fStoc ξ) x) μξ ∧ ∇ f x = ∫ ξ, ∇ (fStoc ξ) x ∂μξ) ∧
      (∀ x, Integrable (fun ζ ↦ ∇ (gStoc ζ) x) μζ ∧ ∇ g x = ∫ ζ, ∇ (gStoc ζ) x ∂μζ) ∧
      (argminSet g).Nonempty ∧
      BddBelow (Set.range f)) :=
  rfl

namespace IsBilevelProblem

variable {μξ : Measure Ξ} {μζ : Measure Ζ} {f g : H → ℝ}
  {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}

/-- Every upper-level realization `fStoc ξ` is differentiable at every point `x`. -/
theorem differentiableAt_fStoc (h : IsBilevelProblem μξ μζ f g fStoc gStoc) (ξ : Ξ) (x : H) :
    DifferentiableAt ℝ (fStoc ξ) x :=
  h.1 ξ x

/-- Every lower-level realization `gStoc ζ` is differentiable at every point `x`. -/
theorem differentiableAt_gStoc (h : IsBilevelProblem μξ μζ f g fStoc gStoc) (ζ : Ζ) (x : H) :
    DifferentiableAt ℝ (gStoc ζ) x :=
  h.2.1 ζ x

/-- Integrability of `ξ ↦ fStoc ξ x` under `μξ`. -/
theorem integrable_fStoc (h : IsBilevelProblem μξ μζ f g fStoc gStoc) (x : H) :
    Integrable (fun ξ ↦ fStoc ξ x) μξ :=
  (h.2.2.1 x).1

/-- Expectation identity `f x = ∫ ξ, fStoc ξ x ∂μξ`. -/
theorem f_eq_integral (h : IsBilevelProblem μξ μζ f g fStoc gStoc) (x : H) :
    f x = ∫ ξ, fStoc ξ x ∂μξ :=
  (h.2.2.1 x).2

/-- Integrability of `ζ ↦ gStoc ζ x` under `μζ`. -/
theorem integrable_gStoc (h : IsBilevelProblem μξ μζ f g fStoc gStoc) (x : H) :
    Integrable (fun ζ ↦ gStoc ζ x) μζ :=
  (h.2.2.2.1 x).1

/-- Expectation identity `g x = ∫ ζ, gStoc ζ x ∂μζ`. -/
theorem g_eq_integral (h : IsBilevelProblem μξ μζ f g fStoc gStoc) (x : H) :
    g x = ∫ ζ, gStoc ζ x ∂μζ :=
  (h.2.2.2.1 x).2

/-- Differentiability of `f`. -/
theorem differentiable_f (h : IsBilevelProblem μξ μζ f g fStoc gStoc) :
    Differentiable ℝ f :=
  h.2.2.2.2.1

/-- Differentiability of `g`. -/
theorem differentiable_g (h : IsBilevelProblem μξ μζ f g fStoc gStoc) :
    Differentiable ℝ g :=
  h.2.2.2.2.2.1

/-- Integrability of `ξ ↦ ∇ (fStoc ξ) x` under `μξ`. -/
theorem integrable_grad_fStoc (h : IsBilevelProblem μξ μζ f g fStoc gStoc) (x : H) :
    Integrable (fun ξ ↦ ∇ (fStoc ξ) x) μξ :=
  (h.2.2.2.2.2.2.1 x).1

/-- Unbiasedness of the upper-level stochastic gradient: `∇ f x = ∫ ξ, ∇ (fStoc ξ) x ∂μξ`. -/
theorem grad_f_eq_integral (h : IsBilevelProblem μξ μζ f g fStoc gStoc) (x : H) :
    ∇ f x = ∫ ξ, ∇ (fStoc ξ) x ∂μξ :=
  (h.2.2.2.2.2.2.1 x).2

/-- Integrability of `ζ ↦ ∇ (gStoc ζ) x` under `μζ`. -/
theorem integrable_grad_gStoc (h : IsBilevelProblem μξ μζ f g fStoc gStoc) (x : H) :
    Integrable (fun ζ ↦ ∇ (gStoc ζ) x) μζ :=
  (h.2.2.2.2.2.2.2.1 x).1

/-- Unbiasedness of the lower-level stochastic gradient: `∇ g x = ∫ ζ, ∇ (gStoc ζ) x ∂μζ`. -/
theorem grad_g_eq_integral (h : IsBilevelProblem μξ μζ f g fStoc gStoc) (x : H) :
    ∇ g x = ∫ ζ, ∇ (gStoc ζ) x ∂μζ :=
  (h.2.2.2.2.2.2.2.1 x).2

/-- Nonemptiness of the lower-level minimizer set `argminSet g`. -/
theorem argminSet_nonempty (h : IsBilevelProblem μξ μζ f g fStoc gStoc) :
    (argminSet g).Nonempty :=
  h.2.2.2.2.2.2.2.2.1

/-- Boundedness below of the range of `f`. -/
theorem bddBelow_range_f (h : IsBilevelProblem μξ μζ f g fStoc gStoc) :
    BddBelow (Set.range f) :=
  h.2.2.2.2.2.2.2.2.2

/-- Nonemptiness of `argminSet g` implies `g` is bounded below on `H`. -/
theorem bddBelow_range_g (h : IsBilevelProblem μξ μζ f g fStoc gStoc) :
    BddBelow (Set.range g) := by
  obtain ⟨xStar, hxStar⟩ := h.argminSet_nonempty
  refine ⟨g xStar, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hxStar (Set.mem_univ y)

end IsBilevelProblem

/-- Main smoothness, bounded gradient, and uniformly bounded variance assumption: `f` and `g` are
`Lf`- and `Lg`-smooth (`0 < Lf`, `0 < Lg`), `‖∇ f x‖ ≤ Gf` (`0 < Gf`), and the squared stochastic
gradient deviations have integrable norms bounded in expectation by `σfSq ≥ 0` and `σgSq ≥ 0`. -/
def HasSmoothBoundedVariance (μξ : Measure Ξ) (μζ : Measure Ζ) (f g : H → ℝ)
    (fStoc : Ξ → H → ℝ) (gStoc : Ζ → H → ℝ) (Lf Lg Gf σfSq σgSq : ℝ) : Prop :=
  0 < Lf ∧ 0 < Lg ∧ 0 < Gf ∧ 0 ≤ σfSq ∧ 0 ≤ σgSq ∧
  TauCeti.HasLipschitzGrad Lf f (∇ f) ∧
  TauCeti.HasLipschitzGrad Lg g (∇ g) ∧
  (∀ x : H, ‖∇ f x‖ ≤ Gf) ∧
  (∀ x : H, Integrable (fun ξ ↦ ‖∇ (fStoc ξ) x - ∇ f x‖ ^ 2) μξ ∧
    ∫ ξ, ‖∇ (fStoc ξ) x - ∇ f x‖ ^ 2 ∂μξ ≤ σfSq) ∧
  (∀ x : H, Integrable (fun ζ ↦ ‖∇ (gStoc ζ) x - ∇ g x‖ ^ 2) μζ ∧
    ∫ ζ, ‖∇ (gStoc ζ) x - ∇ g x‖ ^ 2 ∂μζ ≤ σgSq)

/-- Definitional formula for `Papers.arxiv_2609_06580.HasSmoothBoundedVariance`. -/
theorem hasSmoothBoundedVariance_def (μξ : Measure Ξ) (μζ : Measure Ζ) (f g : H → ℝ)
    (fStoc : Ξ → H → ℝ) (gStoc : Ζ → H → ℝ) (Lf Lg Gf σfSq σgSq : ℝ) :
    HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq =
      (0 < Lf ∧ 0 < Lg ∧ 0 < Gf ∧ 0 ≤ σfSq ∧ 0 ≤ σgSq ∧
      TauCeti.HasLipschitzGrad Lf f (∇ f) ∧
      TauCeti.HasLipschitzGrad Lg g (∇ g) ∧
      (∀ x : H, ‖∇ f x‖ ≤ Gf) ∧
      (∀ x : H, Integrable (fun ξ ↦ ‖∇ (fStoc ξ) x - ∇ f x‖ ^ 2) μξ ∧
        ∫ ξ, ‖∇ (fStoc ξ) x - ∇ f x‖ ^ 2 ∂μξ ≤ σfSq) ∧
      (∀ x : H, Integrable (fun ζ ↦ ‖∇ (gStoc ζ) x - ∇ g x‖ ^ 2) μζ ∧
        ∫ ζ, ‖∇ (gStoc ζ) x - ∇ g x‖ ^ 2 ∂μζ ≤ σgSq)) :=
  rfl

namespace HasSmoothBoundedVariance

variable {μξ : Measure Ξ} {μζ : Measure Ζ} {f g : H → ℝ}
  {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ} {Lf Lg Gf σfSq σgSq : ℝ}

/-- Strict positivity `0 < Lf`. -/
theorem lf_pos (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq) :
    0 < Lf :=
  h.1

/-- Strict positivity `0 < Lg`. -/
theorem lg_pos (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq) :
    0 < Lg :=
  h.2.1

/-- Strict positivity `0 < Gf`. -/
theorem gf_pos (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq) :
    0 < Gf :=
  h.2.2.1

/-- Nonnegativity `0 ≤ σfSq`. -/
theorem σfSq_nonneg (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq) :
    0 ≤ σfSq :=
  h.2.2.2.1

/-- Nonnegativity `0 ≤ σgSq`. -/
theorem σgSq_nonneg (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq) :
    0 ≤ σgSq :=
  h.2.2.2.2.1

/-- `Lf`-smoothness of the upper-level objective `f`. -/
theorem hasLipschitzGrad_f (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq) :
    TauCeti.HasLipschitzGrad Lf f (∇ f) :=
  h.2.2.2.2.2.1

/-- `Lg`-smoothness of the lower-level objective `g`. -/
theorem hasLipschitzGrad_g (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq) :
    TauCeti.HasLipschitzGrad Lg g (∇ g) :=
  h.2.2.2.2.2.2.1

/-- Uniform upper-level gradient bound `‖∇ f x‖ ≤ Gf`. -/
theorem norm_grad_f_le (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (x : H) : ‖∇ f x‖ ≤ Gf :=
  h.2.2.2.2.2.2.2.1 x

/-- Integrability of the squared upper-level stochastic gradient deviation. -/
theorem integrable_norm_sq_fStoc
    (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq) (x : H) :
    Integrable (fun ξ ↦ ‖∇ (fStoc ξ) x - ∇ f x‖ ^ 2) μξ :=
  (h.2.2.2.2.2.2.2.2.1 x).1

/-- Uniform variance bound `∫ ξ, ‖∇ (fStoc ξ) x - ∇ f x‖ ^ 2 ∂μξ ≤ σfSq`. -/
theorem variance_fStoc_le (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (x : H) : ∫ ξ, ‖∇ (fStoc ξ) x - ∇ f x‖ ^ 2 ∂μξ ≤ σfSq :=
  (h.2.2.2.2.2.2.2.2.1 x).2

/-- Integrability of the squared lower-level stochastic gradient deviation. -/
theorem integrable_norm_sq_gStoc
    (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq) (x : H) :
    Integrable (fun ζ ↦ ‖∇ (gStoc ζ) x - ∇ g x‖ ^ 2) μζ :=
  (h.2.2.2.2.2.2.2.2.2 x).1

/-- Uniform variance bound `∫ ζ, ‖∇ (gStoc ζ) x - ∇ g x‖ ^ 2 ∂μζ ≤ σgSq`. -/
theorem variance_gStoc_le (h : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (x : H) : ∫ ζ, ‖∇ (gStoc ζ) x - ∇ g x‖ ^ 2 ∂μζ ≤ σgSq :=
  (h.2.2.2.2.2.2.2.2.2 x).2

end HasSmoothBoundedVariance

end Assumptions

end ProblemDefs

/-! ### Deterministic DBGD multiplier, Lagrangian saddle point, and primal projection -/

section DBGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Deterministic DBGD dual multiplier `[β * ‖b‖ ^ 2 - ⟪a, b⟫]_+ / ‖b‖ ^ 2` (evaluating to `0`
at `b = 0` via totalized division). -/
def dbgdMultiplier (β : ℝ) (a b : H) : ℝ :=
  max 0 (β * ‖b‖ ^ 2 - ⟪a, b⟫) / ‖b‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2609_06580.dbgdMultiplier`. -/
theorem dbgdMultiplier_def (β : ℝ) (a b : H) :
    dbgdMultiplier β a b = max 0 (β * ‖b‖ ^ 2 - ⟪a, b⟫) / ‖b‖ ^ 2 :=
  rfl

/-- At `b = 0`, `dbgdMultiplier` vanishes. -/
@[simp, grind =]
theorem dbgdMultiplier_zero_right (β : ℝ) (a : H) :
    dbgdMultiplier β a 0 = 0 := by
  simp [dbgdMultiplier_def]

/-- Nonnegativity of `dbgdMultiplier`. -/
theorem dbgdMultiplier_nonneg (β : ℝ) (a b : H) :
    0 ≤ dbgdMultiplier β a b :=
  div_nonneg (le_max_left _ _) (sq_nonneg _)

/-- Deterministic DBGD update direction `a + dbgdMultiplier β a b • b`. -/
def dbgdDir (β : ℝ) (a b : H) : H :=
  a + dbgdMultiplier β a b • b

/-- Definitional formula for `Papers.arxiv_2609_06580.dbgdDir`. -/
theorem dbgdDir_def (β : ℝ) (a b : H) :
    dbgdDir β a b = a + dbgdMultiplier β a b • b :=
  rfl

/-- At `b = 0`, `dbgdDir β a 0` equals `a`. -/
@[simp, grind =]
theorem dbgdDir_zero_right (β : ℝ) (a : H) :
    dbgdDir β a 0 = a := by
  simp [dbgdDir_def]

/-- Lagrangian `(1 / 2) * ‖a - d‖ ^ 2 + lam * (β * ‖b‖ ^ 2 - ⟪d, b⟫)` for the dynamic-barrier
projection problem. -/
def dbgdLagrangian (β : ℝ) (a b d : H) (lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖a - d‖ ^ 2 + lam * (β * ‖b‖ ^ 2 - ⟪d, b⟫)

/-- Definitional formula for `Papers.arxiv_2609_06580.dbgdLagrangian`. -/
theorem dbgdLagrangian_def (β : ℝ) (a b d : H) (lam : ℝ) :
    dbgdLagrangian β a b d lam =
      (1 / 2 : ℝ) * ‖a - d‖ ^ 2 + lam * (β * ‖b‖ ^ 2 - ⟪d, b⟫) :=
  rfl

/-- Exact quadratic expansion of `dbgdLagrangian` around `d₀ = a + lam • b`. -/
theorem dbgdLagrangian_eq (β : ℝ) (a b d : H) (lam : ℝ) :
    dbgdLagrangian β a b d lam =
      dbgdLagrangian β a b (a + lam • b) lam + (1 / 2 : ℝ) * ‖(a + lam • b) - d‖ ^ 2 := by
  rw [dbgdLagrangian_def, dbgdLagrangian_def]
  have h1 : a - d = -(lam • b) + ((a + lam • b) - d) := by abel
  have h2 : a - (a + lam • b) = -(lam • b) := by abel
  have hnorm1 : ‖-(lam • b) + ((a + lam • b) - d)‖ ^ 2 =
      lam ^ 2 * ‖b‖ ^ 2 - 2 * lam * ⟪b, (a + lam • b) - d⟫ + ‖(a + lam • b) - d‖ ^ 2 := by
    rw [norm_add_sq_real, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_neg_left, real_inner_smul_left]
    ring
  have hnorm2 : ‖-(lam • b)‖ ^ 2 = lam ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hin : ⟪d, b⟫ = ⟪a + lam • b, b⟫ - ⟪(a + lam • b) - d, b⟫ := by
    rw [← inner_sub_left]
    simp [sub_sub_cancel]
  rw [h1, h2, hnorm1, hnorm2, hin, real_inner_comm ((a + lam • b) - d) b]
  ring

/-- Exact closed form of the inner minimum value of `dbgdLagrangian`:
`-(1 / 2) * ‖b‖ ^ 2 * lam ^ 2 + (β * ‖b‖ ^ 2 - ⟪a, b⟫) * lam`. -/
theorem dbgdLagrangian_min_val (β : ℝ) (a b : H) (lam : ℝ) :
    dbgdLagrangian β a b (a + lam • b) lam =
      -(1 / 2 : ℝ) * ‖b‖ ^ 2 * lam ^ 2 + (β * ‖b‖ ^ 2 - ⟪a, b⟫) * lam := by
  rw [dbgdLagrangian_def]
  have hsub : a - (a + lam • b) = -(lam • b) := by abel
  have hnorm : ‖-(lam • b)‖ ^ 2 = lam ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsub, hnorm, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- For every `lam : ℝ`, `d ↦ dbgdLagrangian β a b d lam` attains its global minimum at
`a + lam • b`. -/
theorem isMinOn_dbgdLagrangian (β : ℝ) (a b : H) (lam : ℝ) :
    IsMinOn (fun d ↦ dbgdLagrangian β a b d lam) Set.univ (a + lam • b) := by
  intro d _
  change dbgdLagrangian β a b (a + lam • b) lam ≤ dbgdLagrangian β a b d lam
  rw [dbgdLagrangian_eq β a b d lam]
  linarith [sq_nonneg ‖(a + lam • b) - d‖]

/-- Any global minimizer of `d ↦ dbgdLagrangian β a b d lam` equals `a + lam • b`. -/
theorem eq_of_isMinOn_dbgdLagrangian {β : ℝ} {a b d : H} {lam : ℝ}
    (hd : IsMinOn (fun d' ↦ dbgdLagrangian β a b d' lam) Set.univ d) :
    d = a + lam • b := by
  have hle : dbgdLagrangian β a b d lam ≤ dbgdLagrangian β a b (a + lam • b) lam :=
    hd (Set.mem_univ _)
  rw [dbgdLagrangian_eq β a b d lam] at hle
  have hsq : ‖(a + lam • b) - d‖ ^ 2 ≤ 0 := by linarith
  have h0 : (a + lam • b) - d = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
  exact (sub_eq_zero.1 h0).symm

/-- `dbgdMultiplier β a b` maximizes the dual objective
`lam ↦ dbgdLagrangian β a b (a + lam • b) lam` over `lam ≥ 0`. -/
theorem isMaxOn_dbgdLagrangian_min (β : ℝ) (a b : H) :
    IsMaxOn (fun lam ↦ dbgdLagrangian β a b (a + lam • b) lam) (Set.Ici 0)
      (dbgdMultiplier β a b) := by
  intro lam hlam
  have hlam_nn : 0 ≤ lam := hlam
  change dbgdLagrangian β a b (a + lam • b) lam ≤
    dbgdLagrangian β a b (a + dbgdMultiplier β a b • b) (dbgdMultiplier β a b)
  rw [dbgdLagrangian_min_val, dbgdLagrangian_min_val]
  by_cases hb : b = 0
  · subst hb
    simp [dbgdMultiplier_zero_right]
  · have hb_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hb)
    set c : ℝ := β * ‖b‖ ^ 2 - ⟪a, b⟫
    by_cases hc : c ≤ 0
    · have hmult : dbgdMultiplier β a b = 0 := by
        rw [dbgdMultiplier_def, max_eq_left hc, zero_div]
      rw [hmult]
      have hquad : 0 ≤ (1 / 2 : ℝ) * ‖b‖ ^ 2 * lam ^ 2 := by positivity
      have hlin : c * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hlam_nn
      nlinarith
    · have hc_pos : 0 < c := lt_of_not_ge hc
      have hmult : dbgdMultiplier β a b = c / ‖b‖ ^ 2 := by
        rw [dbgdMultiplier_def, max_eq_right hc_pos.le]
      rw [hmult]
      have hdiff :
          (-(1 / 2 : ℝ) * ‖b‖ ^ 2 * (c / ‖b‖ ^ 2) ^ 2 + c * (c / ‖b‖ ^ 2)) -
            (-(1 / 2 : ℝ) * ‖b‖ ^ 2 * lam ^ 2 + c * lam) =
              (1 / 2 : ℝ) * ‖b‖ ^ 2 * (lam - c / ‖b‖ ^ 2) ^ 2 := by
        field_simp [hb_pos.ne']
        ring
      have hpos : 0 ≤ (1 / 2 : ℝ) * ‖b‖ ^ 2 * (lam - c / ‖b‖ ^ 2) ^ 2 := by positivity
      linarith

/-- When `b ≠ 0`, `dbgdMultiplier β a b` is the unique maximizer on `lam ≥ 0` of
`lam ↦ dbgdLagrangian β a b (a + lam • b) lam`. -/
theorem eq_dbgdMultiplier_of_isMaxOn_dbgdLagrangian_min {β : ℝ} {a b : H} (hb : b ≠ 0)
    {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hmax : IsMaxOn (fun lam' ↦ dbgdLagrangian β a b (a + lam' • b) lam') (Set.Ici 0) lam) :
    lam = dbgdMultiplier β a b := by
  have hb_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hb)
  have hge :
      dbgdLagrangian β a b (a + dbgdMultiplier β a b • b) (dbgdMultiplier β a b) ≤
        dbgdLagrangian β a b (a + lam • b) lam :=
    hmax (show dbgdMultiplier β a b ∈ Set.Ici (0 : ℝ) from dbgdMultiplier_nonneg β a b)
  rw [dbgdLagrangian_min_val, dbgdLagrangian_min_val] at hge
  set c : ℝ := β * ‖b‖ ^ 2 - ⟪a, b⟫
  rcases le_or_gt c 0 with hc | hc_pos
  · have hmult : dbgdMultiplier β a b = 0 := by
      rw [dbgdMultiplier_def, max_eq_left hc, zero_div]
    rw [hmult]
    have hsum : (1 / 2 : ℝ) * ‖b‖ ^ 2 * lam ^ 2 + (-c) * lam ≤ 0 := by
      rw [hmult] at hge
      simp only [mul_zero, zero_pow two_ne_zero, add_zero] at hge
      linarith
    have h1 : (1 / 2 : ℝ) * ‖b‖ ^ 2 * lam ^ 2 ≤ 0 := by
      linarith [mul_nonneg (neg_nonneg.2 hc) hlam0]
    by_contra hne
    have hpos : 0 < (1 / 2 : ℝ) * ‖b‖ ^ 2 * lam ^ 2 := by positivity
    linarith
  · have hmult : dbgdMultiplier β a b = c / ‖b‖ ^ 2 := by
      rw [dbgdMultiplier_def, max_eq_right hc_pos.le]
    rw [hmult]
    rw [hmult] at hge
    have hdiff :
        (-(1 / 2 : ℝ) * ‖b‖ ^ 2 * (c / ‖b‖ ^ 2) ^ 2 + c * (c / ‖b‖ ^ 2)) -
          (-(1 / 2 : ℝ) * ‖b‖ ^ 2 * lam ^ 2 + c * lam) =
            (1 / 2 : ℝ) * ‖b‖ ^ 2 * (lam - c / ‖b‖ ^ 2) ^ 2 := by
      field_simp [hb_pos.ne']
      ring
    have hmul : (1 / 2 : ℝ) * ‖b‖ ^ 2 * (lam - c / ‖b‖ ^ 2) ^ 2 ≤ 0 := by linarith
    by_contra hne
    have hsub : lam - c / ‖b‖ ^ 2 ≠ 0 := sub_ne_zero.2 hne
    have hpos : 0 < (1 / 2 : ℝ) * ‖b‖ ^ 2 * (lam - c / ‖b‖ ^ 2) ^ 2 := by positivity
    linarith

/-- The deterministic DBGD direction satisfies the dynamic-barrier inner-product lower bound
`β * ‖b‖ ^ 2 ≤ ⟪b, dbgdDir β a b⟫`. -/
theorem inner_dbgdDir_ge (β : ℝ) (a b : H) :
    β * ‖b‖ ^ 2 ≤ ⟪b, dbgdDir β a b⟫ := by
  rw [dbgdDir_def, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm]
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hb)
    rw [dbgdMultiplier_def, div_mul_cancel₀ _ hb_pos.ne']
    linarith [le_max_right (0 : ℝ) (β * ‖b‖ ^ 2 - ⟪a, b⟫)]

/-- `dbgdDir β a b` solves the primal projection problem
`\min_d \{ (1 / 2) * ‖a - d‖ ^ 2 : β * ‖b‖ ^ 2 ≤ ⟪d, b⟫ \}`. -/
theorem isMinOn_half_norm_sq_dbgdDir (β : ℝ) (a b : H) :
    IsMinOn (fun d ↦ (1 / 2 : ℝ) * ‖a - d‖ ^ 2)
      {d : H | β * ‖b‖ ^ 2 ≤ ⟪d, b⟫} (dbgdDir β a b) := by
  intro d hd
  have hd_mem : β * ‖b‖ ^ 2 ≤ ⟪d, b⟫ := hd
  change (1 / 2 : ℝ) * ‖a - dbgdDir β a b‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖a - d‖ ^ 2
  set dStar := dbgdDir β a b
  set lamStar := dbgdMultiplier β a b
  have hexp :
      (1 / 2 : ℝ) * ‖a - d‖ ^ 2 =
        (1 / 2 : ℝ) * ‖a - dStar‖ ^ 2 + (1 / 2 : ℝ) * ‖dStar - d‖ ^ 2 +
          ⟪a - dStar, dStar - d⟫ := by
    have hadd : a - d = (a - dStar) + (dStar - d) := by abel
    rw [hadd, norm_add_sq_real]
    ring
  have hcomp : 0 ≤ ⟪a - dStar, dStar - d⟫ := by
    have had : a - dStar = -(lamStar • b) := by simp [dStar, lamStar, dbgdDir_def]
    rw [had, inner_neg_left, real_inner_smul_left, inner_sub_right, real_inner_comm dStar b,
      real_inner_comm d b]
    have hlam_nn : 0 ≤ lamStar := dbgdMultiplier_nonneg β a b
    have hcs : lamStar * ⟪dStar, b⟫ = lamStar * (β * ‖b‖ ^ 2) := by
      by_cases hb : b = 0
      · subst hb; simp [lamStar, dbgdMultiplier_zero_right]
      · have hb_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hb)
        rcases le_or_gt (β * ‖b‖ ^ 2 - ⟪a, b⟫) 0 with hc | hc_pos
        · have h0 : lamStar = 0 := by
            simp [lamStar, dbgdMultiplier_def, max_eq_left hc]
          simp [h0]
        · have heq : ⟪dStar, b⟫ = β * ‖b‖ ^ 2 := by
            simp only [dStar, dbgdDir_def, dbgdMultiplier_def, max_eq_right hc_pos.le]
            rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
              div_mul_cancel₀ _ hb_pos.ne']
            ring
          rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hd_mem hlam_nn
    linarith
  linarith [sq_nonneg ‖dStar - d‖]

end DBGD

/-! ### SDBGD multiplier, direction, and preliminary inequalities -/

section SDBGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Denominator-regularized SDBGD dual multiplier
`[β * ‖b‖ ^ 2 - ⟪a, b⟫]_+ / (‖b‖ ^ 2 + ρ)`. -/
def sdbgdMultiplier (β ρ : ℝ) (a b : H) : ℝ :=
  max 0 (β * ‖b‖ ^ 2 - ⟪a, b⟫) / (‖b‖ ^ 2 + ρ)

/-- Definitional formula for `Papers.arxiv_2609_06580.sdbgdMultiplier`. -/
theorem sdbgdMultiplier_def (β ρ : ℝ) (a b : H) :
    sdbgdMultiplier β ρ a b = max 0 (β * ‖b‖ ^ 2 - ⟪a, b⟫) / (‖b‖ ^ 2 + ρ) :=
  rfl

/-- At `b = 0`, `sdbgdMultiplier` vanishes. -/
@[simp, grind =]
theorem sdbgdMultiplier_zero_right (β ρ : ℝ) (a : H) :
    sdbgdMultiplier β ρ a 0 = 0 := by
  simp [sdbgdMultiplier_def]

/-- Nonnegativity of `sdbgdMultiplier` for `0 ≤ ρ`. -/
theorem sdbgdMultiplier_nonneg (β : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : H) :
    0 ≤ sdbgdMultiplier β ρ a b :=
  div_nonneg (le_max_left _ _) (add_nonneg (sq_nonneg _) hρ)

/-- Denominator-regularized SDBGD direction `a + sdbgdMultiplier β ρ a b • b`. -/
def sdbgdDir (β ρ : ℝ) (a b : H) : H :=
  a + sdbgdMultiplier β ρ a b • b

/-- Definitional formula for `Papers.arxiv_2609_06580.sdbgdDir`. -/
theorem sdbgdDir_def (β ρ : ℝ) (a b : H) :
    sdbgdDir β ρ a b = a + sdbgdMultiplier β ρ a b • b :=
  rfl

/-- At `b = 0`, `sdbgdDir β ρ a 0` equals `a`. -/
@[simp, grind =]
theorem sdbgdDir_zero_right (β ρ : ℝ) (a : H) :
    sdbgdDir β ρ a 0 = a := by
  simp [sdbgdDir_def]

/-- At `(a, b) = (0, 0)`, `sdbgdDir β ρ 0 0` equals `0`. -/
theorem sdbgdDir_zero_zero (β ρ : ℝ) :
    sdbgdDir β ρ (0 : H) 0 = 0 := by
  simp

/-- Quadratic bound: for `0 ≤ x` and any `C D : ℝ`, if `x ≤ C + D * √x`, then
`x ≤ 2 * C + D ^ 2`. -/
theorem le_two_mul_add_sq_of_le_add_mul_sqrt {C D x : ℝ} (hx : 0 ≤ x)
    (h : x ≤ C + D * Real.sqrt x) : x ≤ 2 * C + D ^ 2 := by
  have hsq : 0 ≤ (D - Real.sqrt x) ^ 2 := sq_nonneg _
  have hsqrt : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  linarith

/-- Lower bound `β * ‖b‖ ^ 2 - ρ * λ ≤ ⟪b, d⟫` on the inner product of `b` with `sdbgdDir β ρ a b`
for `0 < ρ`. -/
theorem inner_sdbgdDir_ge (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (a b : H) :
    β * ‖b‖ ^ 2 - ρ * sdbgdMultiplier β ρ a b ≤ ⟪b, sdbgdDir β ρ a b⟫ := by
  have hden : 0 < ‖b‖ ^ 2 + ρ := by positivity
  rw [sdbgdDir_def, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm]
  rcases le_or_gt (β * ‖b‖ ^ 2 - ⟪a, b⟫) 0 with h | h
  · have hlam : sdbgdMultiplier β ρ a b = 0 := by
      simp [sdbgdMultiplier_def, max_eq_left h]
    rw [hlam]
    linarith
  · have hlam : sdbgdMultiplier β ρ a b * (‖b‖ ^ 2 + ρ) = β * ‖b‖ ^ 2 - ⟪a, b⟫ := by
      rw [sdbgdMultiplier_def, max_eq_right h.le, div_mul_cancel₀ _ hden.ne']
    linarith

/-- Complementarity identity `λ * ⟪b, d⟫ = β * λ * ‖b‖ ^ 2 - ρ * λ ^ 2` for `sdbgdMultiplier` and
`sdbgdDir` when `0 < ρ`. -/
theorem sdbgdMultiplier_mul_inner_sdbgdDir (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (a b : H) :
    sdbgdMultiplier β ρ a b * ⟪b, sdbgdDir β ρ a b⟫ =
      β * sdbgdMultiplier β ρ a b * ‖b‖ ^ 2 - ρ * (sdbgdMultiplier β ρ a b) ^ 2 := by
  have hden : 0 < ‖b‖ ^ 2 + ρ := by positivity
  rw [sdbgdDir_def, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm]
  rcases le_or_gt (β * ‖b‖ ^ 2 - ⟪a, b⟫) 0 with h | h
  · have hlam : sdbgdMultiplier β ρ a b = 0 := by
      simp [sdbgdMultiplier_def, max_eq_left h]
    simp [hlam]
  · have hlam : sdbgdMultiplier β ρ a b * (‖b‖ ^ 2 + ρ) = β * ‖b‖ ^ 2 - ⟪a, b⟫ := by
      rw [sdbgdMultiplier_def, max_eq_right h.le, div_mul_cancel₀ _ hden.ne']
    nlinarith

/-- Upper bound `sdbgdMultiplier β ρ a b ≤ β + ‖a‖ / (2 * √ρ)` for `0 ≤ β` and `0 < ρ`. -/
theorem sdbgdMultiplier_le {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (a b : H) :
    sdbgdMultiplier β ρ a b ≤ β + ‖a‖ / (2 * Real.sqrt ρ) := by
  have hden : 0 < ‖b‖ ^ 2 + ρ := by positivity
  have hsqrt : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  rcases le_or_gt (β * ‖b‖ ^ 2 - ⟪a, b⟫) 0 with h | h
  · have hlam : sdbgdMultiplier β ρ a b = 0 := by
      simp [sdbgdMultiplier_def, max_eq_left h]
    rw [hlam]
    positivity
  · rw [sdbgdMultiplier_def, max_eq_right h.le, div_le_iff₀ hden]
    have hcs : -⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := by
      linarith [abs_real_inner_le_norm a b, neg_abs_le ⟪a, b⟫]
    have hamgm : 2 * Real.sqrt ρ * ‖b‖ ≤ ‖b‖ ^ 2 + ρ := by
      have hsq : 0 ≤ (‖b‖ - Real.sqrt ρ) ^ 2 := sq_nonneg _
      have hr : (Real.sqrt ρ) ^ 2 = ρ := Real.sq_sqrt hρ.le
      linarith
    have hdiv : ‖b‖ / (‖b‖ ^ 2 + ρ) ≤ 1 / (2 * Real.sqrt ρ) := by
      rw [div_le_div_iff₀ hden (by positivity)]
      linarith
    have hterm1 : β * ‖b‖ ^ 2 ≤ β * (‖b‖ ^ 2 + ρ) := by nlinarith
    have hterm2 : ‖a‖ * ‖b‖ ≤ ‖a‖ / (2 * Real.sqrt ρ) * (‖b‖ ^ 2 + ρ) := by
      have hmul := mul_le_mul_of_nonneg_left hdiv (norm_nonneg a)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hden.le
      have hlhs : ‖a‖ * (‖b‖ / (‖b‖ ^ 2 + ρ)) * (‖b‖ ^ 2 + ρ) = ‖a‖ * ‖b‖ := by
        field_simp [hden.ne']
      have hrhs : ‖a‖ * (1 / (2 * Real.sqrt ρ)) * (‖b‖ ^ 2 + ρ) =
          ‖a‖ / (2 * Real.sqrt ρ) * (‖b‖ ^ 2 + ρ) := by
        ring
      linarith
    linarith

/-- Squared-norm bound `sdbgdMultiplier β ρ a b * ‖b‖ ^ 2 ≤ β * ‖b‖ ^ 2 + ‖a‖ * ‖b‖` for `0 ≤ β`
and `0 < ρ`. -/
theorem sdbgdMultiplier_mul_norm_sq_le {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (a b : H) :
    sdbgdMultiplier β ρ a b * ‖b‖ ^ 2 ≤ β * ‖b‖ ^ 2 + ‖a‖ * ‖b‖ := by
  have hden : 0 < ‖b‖ ^ 2 + ρ := by positivity
  rcases le_or_gt (β * ‖b‖ ^ 2 - ⟪a, b⟫) 0 with h | h
  · have hlam : sdbgdMultiplier β ρ a b = 0 := by
      simp [sdbgdMultiplier_def, max_eq_left h]
    rw [hlam, zero_mul]
    positivity
  · have hratio : ‖b‖ ^ 2 / (‖b‖ ^ 2 + ρ) ≤ 1 := (div_le_one hden).2 (by linarith)
    have hcs : -⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := by
      linarith [abs_real_inner_le_norm a b, neg_abs_le ⟪a, b⟫]
    have hnum : 0 ≤ β * ‖b‖ ^ 2 - ⟪a, b⟫ := h.le
    rw [sdbgdMultiplier_def, max_eq_right hnum, div_mul_eq_mul_div, mul_div_assoc]
    calc (β * ‖b‖ ^ 2 - ⟪a, b⟫) * (‖b‖ ^ 2 / (‖b‖ ^ 2 + ρ))
        ≤ (β * ‖b‖ ^ 2 - ⟪a, b⟫) * 1 := mul_le_mul_of_nonneg_left hratio hnum
      _ ≤ β * ‖b‖ ^ 2 + ‖a‖ * ‖b‖ := by linarith

/-- Linear norm bound `‖sdbgdDir β ρ a b‖ ≤ 2 * ‖a‖ + β * ‖b‖` for `0 ≤ β` and `0 < ρ`. -/
theorem norm_sdbgdDir_le {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (a b : H) :
    ‖sdbgdDir β ρ a b‖ ≤ 2 * ‖a‖ + β * ‖b‖ := by
  have hden : 0 < ‖b‖ ^ 2 + ρ := by positivity
  rw [sdbgdDir_def]
  refine (norm_add_le a (sdbgdMultiplier β ρ a b • b)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (sdbgdMultiplier_nonneg β hρ.le a b)]
  rcases le_or_gt (β * ‖b‖ ^ 2 - ⟪a, b⟫) 0 with h | h
  · have hlam : sdbgdMultiplier β ρ a b = 0 := by
      simp [sdbgdMultiplier_def, max_eq_left h]
    rw [hlam, zero_mul]
    linarith [norm_nonneg a, mul_nonneg hβ (norm_nonneg b)]
  · have hcs : -⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := by
      linarith [abs_real_inner_le_norm a b, neg_abs_le ⟪a, b⟫]
    have hmul : sdbgdMultiplier β ρ a b * ‖b‖ ≤ β * ‖b‖ + ‖a‖ := by
      rw [sdbgdMultiplier_def, max_eq_right h.le, div_mul_eq_mul_div, div_le_iff₀ hden]
      have h1 : (β * ‖b‖ ^ 2 - ⟪a, b⟫) * ‖b‖ ≤ (β * ‖b‖ ^ 2 + ‖a‖ * ‖b‖) * ‖b‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg b)
      have h2 : (β * ‖b‖ ^ 2 + ‖a‖ * ‖b‖) * ‖b‖ =
          (β * ‖b‖ + ‖a‖) * ‖b‖ ^ 2 := by ring
      have h3 : (β * ‖b‖ + ‖a‖) * ‖b‖ ^ 2 ≤ (β * ‖b‖ + ‖a‖) * (‖b‖ ^ 2 + ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith

end SDBGD

/-! ### Shorthand constants for convergence analysis -/

section Shorthands

/-- Initial upper-level optimality gap `\Delta_f = f(x_0) - \inf f`. -/
def deltaF {H : Type*} (f : H → ℝ) (x₀ : H) : ℝ :=
  f x₀ - sInf (Set.range f)

/-- Definitional formula for `Papers.arxiv_2609_06580.deltaF`. -/
theorem deltaF_def {H : Type*} (f : H → ℝ) (x₀ : H) :
    deltaF f x₀ = f x₀ - sInf (Set.range f) :=
  rfl

/-- Nonnegativity of `deltaF` when `Set.range f` is bounded below. -/
theorem deltaF_nonneg {H : Type*} {f : H → ℝ} (hf : BddBelow (Set.range f)) (x₀ : H) :
    0 ≤ deltaF f x₀ := by
  rw [deltaF_def, sub_nonneg]
  exact csInf_le hf (Set.mem_range_self x₀)

private lemma sInf_range_le_of_bddBelow {H : Type*} {f : H → ℝ} (hf : BddBelow (Set.range f))
    (x : H) : sInf (Set.range f) ≤ f x :=
  csInf_le hf (Set.mem_range_self x)

/-- Initial lower-level optimality gap `\Delta_g = g(x_0) - \inf g`. -/
def deltaG {H : Type*} (g : H → ℝ) (x₀ : H) : ℝ :=
  g x₀ - sInf (Set.range g)

/-- Definitional formula for `Papers.arxiv_2609_06580.deltaG`. -/
theorem deltaG_def {H : Type*} (g : H → ℝ) (x₀ : H) :
    deltaG g x₀ = g x₀ - sInf (Set.range g) :=
  rfl

/-- Nonnegativity of `deltaG` when `Set.range g` is bounded below. -/
theorem deltaG_nonneg {H : Type*} {g : H → ℝ} (hg : BddBelow (Set.range g)) (x₀ : H) :
    0 ≤ deltaG g x₀ := by
  rw [deltaG_def, sub_nonneg]
  exact csInf_le hg (Set.mem_range_self x₀)

/-- Mini-batch variance scale `\nu^2 = \sigma^2 / B`. -/
def nuSq (σSq : ℝ) (B : ℕ) : ℝ :=
  σSq / B

/-- Definitional formula for `Papers.arxiv_2609_06580.nuSq`. -/
theorem nuSq_def (σSq : ℝ) (B : ℕ) : nuSq σSq B = σSq / B :=
  rfl

/-- Nonnegativity of `nuSq` when `0 ≤ σSq`. -/
theorem nuSq_nonneg {σSq : ℝ} (hσ : 0 ≤ σSq) (B : ℕ) : 0 ≤ nuSq σSq B :=
  div_nonneg hσ (Nat.cast_nonneg B)

/-- Direction conditional mean-squared error bound `\tau^2`. -/
def tauSq (β ρ Gf σfSq σgSq : ℝ) (Bf Bg : ℕ) : ℝ :=
  2 * nuSq σfSq Bf + 2 * (3 * β / 2 + 2 * Gf / Real.sqrt ρ) ^ 2 * nuSq σgSq Bg

/-- Definitional formula for `Papers.arxiv_2609_06580.tauSq`. -/
theorem tauSq_def (β ρ Gf σfSq σgSq : ℝ) (Bf Bg : ℕ) :
    tauSq β ρ Gf σfSq σgSq Bf Bg =
      2 * nuSq σfSq Bf + 2 * (3 * β / 2 + 2 * Gf / Real.sqrt ρ) ^ 2 * nuSq σgSq Bg :=
  rfl

/-- Nonnegativity of `tauSq` when `0 ≤ σfSq` and `0 ≤ σgSq`. -/
theorem tauSq_nonneg (β ρ Gf : ℝ) {σfSq σgSq : ℝ} (hf : 0 ≤ σfSq) (hg : 0 ≤ σgSq)
    (Bf Bg : ℕ) : 0 ≤ tauSq β ρ Gf σfSq σgSq Bf Bg := by
  rw [tauSq_def]
  refine add_nonneg (mul_nonneg zero_le_two (nuSq_nonneg hf Bf)) ?_
  exact mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (nuSq_nonneg hg Bg)

/-- Square-root error constant `\tau = \sqrt{\tau^2}`. -/
def tauConst (β ρ Gf σfSq σgSq : ℝ) (Bf Bg : ℕ) : ℝ :=
  Real.sqrt (tauSq β ρ Gf σfSq σgSq Bf Bg)

/-- Definitional formula for `Papers.arxiv_2609_06580.tauConst`. -/
theorem tauConst_def (β ρ Gf σfSq σgSq : ℝ) (Bf Bg : ℕ) :
    tauConst β ρ Gf σfSq σgSq Bf Bg = Real.sqrt (tauSq β ρ Gf σfSq σgSq Bf Bg) :=
  rfl

/-- Nonnegativity of `tauConst`. -/
theorem tauConst_nonneg (β ρ Gf σfSq σgSq : ℝ) (Bf Bg : ℕ) :
    0 ≤ tauConst β ρ Gf σfSq σgSq Bf Bg :=
  Real.sqrt_nonneg _

/-- Squaring `tauConst` recovers `tauSq` when `0 ≤ σfSq` and `0 ≤ σgSq`. -/
theorem tauConst_sq (β ρ Gf : ℝ) {σfSq σgSq : ℝ} (hf : 0 ≤ σfSq) (hg : 0 ≤ σgSq)
    (Bf Bg : ℕ) :
    (tauConst β ρ Gf σfSq σgSq Bf Bg) ^ 2 = tauSq β ρ Gf σfSq σgSq Bf Bg :=
  Real.sq_sqrt (tauSq_nonneg β ρ Gf hf hg Bf Bg)

/-- Upper-level descent error constant `C_{f,k} = G_f \tau_k + L_f \eta_k \tau_k^2`. -/
def upperErrConst (Lf Gf η τ : ℝ) : ℝ :=
  Gf * τ + Lf * η * τ ^ 2

/-- Definitional formula for `Papers.arxiv_2609_06580.upperErrConst`. -/
theorem upperErrConst_def (Lf Gf η τ : ℝ) :
    upperErrConst Lf Gf η τ = Gf * τ + Lf * η * τ ^ 2 :=
  rfl

/-- Nonnegativity of `upperErrConst` for nonnegative `Lf`, `Gf`, `η`, `τ`. -/
theorem upperErrConst_nonneg {Lf Gf η τ : ℝ} (hLf : 0 ≤ Lf) (hGf : 0 ≤ Gf) (hη : 0 ≤ η)
    (hτ : 0 ≤ τ) : 0 ≤ upperErrConst Lf Gf η τ := by
  rw [upperErrConst_def]
  positivity

/-- Lower-level descent error constant
`C_{g,k} = \beta_k \rho_k + (G_f / 2) \sqrt{\rho_k} + \tau_k^2 / (2 \beta_k) +`
`L_g \eta_k \tau_k^2`. -/
def lowerErrConst (Lg Gf η β ρ τ : ℝ) : ℝ :=
  β * ρ + Gf / 2 * Real.sqrt ρ + τ ^ 2 / (2 * β) + Lg * η * τ ^ 2

/-- Definitional formula for `Papers.arxiv_2609_06580.lowerErrConst`. -/
theorem lowerErrConst_def (Lg Gf η β ρ τ : ℝ) :
    lowerErrConst Lg Gf η β ρ τ =
      β * ρ + Gf / 2 * Real.sqrt ρ + τ ^ 2 / (2 * β) + Lg * η * τ ^ 2 :=
  rfl

/-- Nonnegativity of `lowerErrConst` for nonnegative parameters. -/
theorem lowerErrConst_nonneg {Lg Gf η β ρ : ℝ} (τ : ℝ) (hLg : 0 ≤ Lg) (hGf : 0 ≤ Gf)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) : 0 ≤ lowerErrConst Lg Gf η β ρ τ := by
  rw [lowerErrConst_def]
  positivity

/-- Combined descent error constant
`R_k = 4 C_{f,k} + 8 \beta_k C_{g,k} + C_{g,k} / (L_g \eta_k) + 8 \beta_k L_g \eta_k G_f^2`. -/
def combinedErrConst (Lg Gf η β Cf Cg : ℝ) : ℝ :=
  4 * Cf + 8 * β * Cg + Cg / (Lg * η) + 8 * β * Lg * η * Gf ^ 2

/-- Definitional formula for `Papers.arxiv_2609_06580.combinedErrConst`. -/
theorem combinedErrConst_def (Lg Gf η β Cf Cg : ℝ) :
    combinedErrConst Lg Gf η β Cf Cg =
      4 * Cf + 8 * β * Cg + Cg / (Lg * η) + 8 * β * Lg * η * Gf ^ 2 :=
  rfl

/-- Nonnegativity of `combinedErrConst` for nonnegative parameters. -/
theorem combinedErrConst_nonneg {Lg Gf η β Cf Cg : ℝ} (hLg : 0 ≤ Lg) (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg) : 0 ≤ combinedErrConst Lg Gf η β Cf Cg := by
  rw [combinedErrConst_def]
  positivity

end Shorthands

/-! ### Concrete sanity evaluations on `ℝ` -/

section SanityChecks

/-- Concrete evaluation of `dbgdMultiplier` and `sdbgdMultiplier` on `ℝ` exercising both the
inactive (`β * b ^ 2 - ⟪a, b⟫ ≤ 0`) and active (`0 < β * b ^ 2 - ⟪a, b⟫`) branches. -/
theorem multiplier_branches_real_witness :
    dbgdMultiplier 1 (1 : ℝ) 1 = 0 ∧
      dbgdMultiplier 1 (-1 : ℝ) 1 = 2 ∧
      sdbgdMultiplier 1 1 (1 : ℝ) 1 = 0 ∧
      sdbgdMultiplier 1 1 (-1 : ℝ) 1 = 1 ∧
      sdbgdDir 1 1 (-1 : ℝ) 1 = 0 := by
  simp only [dbgdMultiplier_def, sdbgdMultiplier_def, sdbgdDir_def,
    RCLike.inner_apply, conj_trivial]
  norm_num

end SanityChecks

end Papers.arxiv_2609_06580

end
