module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14812.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Similarity
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
public import PaperLib.Analysis.Semigroups.Duhamel

import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# TDLPT Hierarchy, Exponential Bell Expansion, and Dyson Bootstrap

This module formalizes the foundational logarithmic perturbation hierarchy from Sections 2–3
and the Dyson / Neumann bootstrap correspondence from Appendix B (`app:connection`) of
del Valle, Bergold, and Kropielnicka (`arXiv:2604.14812v2`, `TDLPT-revised_v2.tex`).

## Main declarations

* `Papers.«arxiv-2604.14812».exp_ansatz_tdse_iff_nonlinear`: equivalence between the time-dependent
  Schrödinger equation for `ψ = exp Φ` and the nonlinear phase PDE.
* `Papers.«arxiv-2604.14812».groundState_eigen_iff_riccati`,
  `Papers.«arxiv-2604.14812».freeEvolution_solves_tdse`: ground-state Riccati equivalence and
  free evolution solution `Φ₀(x, t) = -φ₀(x) - i E₀ t`.
* `Papers.«arxiv-2604.14812».partialPhase`,
  `Papers.«arxiv-2604.14812».truncated_series_nonlinear_residual`,
  `Papers.«arxiv-2604.14812».exact_tdse_of_truncated_hierarchy`: exact polynomial residual and
  exact TDSE criterion when the quadratic tail vanishes.
* `Papers.«arxiv-2604.14812».gauge_intertwining_pointwise`,
  `Papers.«arxiv-2604.14812».psi0Sq_mul_gaugeOp_eq_divergence`: pointwise gauge conjugation
  identity and divergence representation of `ψ₀² L u`.
* `Papers.«arxiv-2604.14812».omegaPartition`,
  `Papers.«arxiv-2604.14812».coeff_subst_exp_sum`,
  `Papers.«arxiv-2604.14812».coeff_subst_exp_sum_one`,
  `Papers.«arxiv-2604.14812».coeff_subst_exp_sum_two`,
  `Papers.«arxiv-2604.14812».exp_sum_eq_sum_omegaPartition_add_isBigO`: Bell-partition formal and
  asymptotic expansions of the exponential ansatz.
* `Papers.«arxiv-2604.14812».dysonIter`, `Papers.«arxiv-2604.14812».dysonTerm`,
  `Papers.«arxiv-2604.14812».dyson_bootstrap_eq`,
  `Papers.«arxiv-2604.14812».tdlpt_eq_dyson_order_one`: iterated Duhamel/Dyson bootstrap and
  first-order TDLPT-Dyson coincidence.

## Source correspondence

* `TDLPT-revised_v2.tex` Sections 2–3 (`lines 212–479`, `536–559`): `eq:main`, `eq:ExpRep`,
  `eq:non-linear`, `eq:FreeEvolution`, `eq:defphi0`, `eq:Riccati`, `eq:main_series`, `eq:nth`,
  `eq:Qn`, `eq:L`, `eq:formula_LR`, `eq:alternative`, `eq:formal_sol`, and divergence identity.
* `TDLPT-revised_v2.tex` Appendix B (`app:connection`, `lines 1240–1301`): `eq:Dyson`,
  `eq:bootstrap`, `eq:expansion_of_ansatz`, `Ω_n`, and `n = 1` TDLPT-Dyson comparison.
-/

public section

namespace Papers.arxiv_2604_14812

open scoped BigOperators

section ExponentialAnsatzAndRiccati

variable {d : ℕ}

private lemma differentiableAt_ofReal_comp {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    DifferentiableAt ℝ (fun y ↦ (φ y : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x hφ

private lemma hasFDerivAt_cexp_real {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {u' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : HasFDerivAt u u' x) :
    HasFDerivAt (fun y ↦ Complex.exp (u y)) (Complex.exp (u x) • u') x := by
  have hexp : HasFDerivAt Complex.exp
      (Complex.exp (u x) • ContinuousLinearMap.id ℝ ℂ) (u x) := by
    convert (Complex.hasDerivAt_exp (u x)).hasFDerivAt.restrictScalars ℝ using 1
    ext1 v; simp [smul_eq_mul, mul_comm]
  exact (hexp.comp x hu).congr_fderiv (by ext1 v; simp)

private lemma partialDir_ofReal_neg {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDir i (fun y ↦ -(φ₀ y : ℂ)) x = -partialDir i (fun y ↦ (φ₀ y : ℂ)) x :=
  partialDir_neg i (fun y ↦ (φ₀ y : ℂ)) x

private lemma partialDir_sub_const (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℂ) (c : ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDir i (fun y ↦ u y - c) x = partialDir i u x := by
  simp only [partialDir_def, fderiv_sub_const]

private lemma laplacian_neg (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun y ↦ -u y) x = -laplacian u x := by
  simp only [laplacian_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : partialDir i (fun y ↦ -u y) = fun y ↦ -partialDir i u y :=
    funext (partialDir_neg i u)
  rw [h1, partialDir_neg]

private lemma laplacian_sub_const (u : EuclideanSpace ℝ (Fin d) → ℂ) (c : ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun y ↦ u y - c) x = laplacian u x := by
  simp only [laplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : partialDir i (fun y ↦ u y - c) = partialDir i u :=
    funext (partialDir_sub_const i u c)
  rw [h1]

/-- Time derivative of the exponential wave-function ansatz `ψ(x, s) = exp(Φ(x, s))`
as a `HasDerivAt` statement. -/
theorem exp_ansatz_hasDerivAt_t {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} {Φ_t : ℂ}
    (hΦt : HasDerivAt (fun s ↦ Φ x s) Φ_t t) :
    HasDerivAt (fun s ↦ Complex.exp (Φ x s)) (Complex.exp (Φ x t) * Φ_t) t :=
  hΦt.cexp

/-- Time derivative of the exponential wave-function ansatz `ψ(x, s) = exp(Φ(x, s))`. -/
theorem exp_ansatz_deriv_t {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} {Φ_t : ℂ}
    (hΦt : HasDerivAt (fun s ↦ Φ x s) Φ_t t) :
    deriv (fun s ↦ Complex.exp (Φ x s)) t = Complex.exp (Φ x t) * Φ_t :=
  (exp_ansatz_hasDerivAt_t hΦt).deriv

/-- Spatial first partial derivative of `y ↦ exp(Φ(y, t))`. -/
theorem exp_ansatz_partialDir (i : Fin d) {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΦx : DifferentiableAt ℝ (fun y ↦ Φ y t) x) :
    partialDir i (fun y ↦ Complex.exp (Φ y t)) x =
      Complex.exp (Φ x t) * partialDir i (fun y ↦ Φ y t) x := by
  have hf := hasFDerivAt_cexp_real hΦx.hasFDerivAt
  simp only [partialDir_def, hf.fderiv, smul_apply, smul_eq_mul]

/-- Spatial Laplacian of `y ↦ exp(Φ(y, t))`, yielding `exp(Φ) * (ΔΦ + ∇Φ · ∇Φ)`. -/
theorem exp_ansatz_laplacian {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΦx : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ Φ z t) y)
    (hΦ2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ Φ y t)) x) :
    laplacian (fun y ↦ Complex.exp (Φ y t)) x =
      Complex.exp (Φ x t) *
        (laplacian (fun y ↦ Φ y t) x + gradDot (fun y ↦ Φ y t) (fun y ↦ Φ y t) x) := by
  simp only [laplacian_def, gradDot_def]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : partialDir i (fun y ↦ Complex.exp (Φ y t)) =ᶠ[nhds x]
      fun y ↦ Complex.exp (Φ y t) * partialDir i (fun z ↦ Φ z t) y := by
    filter_upwards [hΦx] with y hy
    exact exp_ansatz_partialDir i hy
  rw [partialDir_congr_eventuallyEq heq]
  have hcexp : DifferentiableAt ℝ (fun y ↦ Complex.exp (Φ y t)) x :=
    (hasFDerivAt_cexp_real hΦx.self_of_nhds.hasFDerivAt).differentiableAt
  rw [partialDir_mul i hcexp (hΦ2 i), exp_ansatz_partialDir i hΦx.self_of_nhds]
  ring

/-- Equivalence between the linear time-dependent Schrödinger equation for `ψ = exp Φ` and the
nonlinear logarithmic phase PDE. -/
theorem exp_ansatz_tdse_iff_nonlinear {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_int : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {lam : ℝ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {Φ_t : ℂ} (hΦt : HasDerivAt (fun s ↦ Φ x s) Φ_t t)
    (hΦx : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ Φ z t) y)
    (hΦ2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ Φ y t)) x) :
    Complex.I * deriv (fun s ↦ Complex.exp (Φ x s)) t =
        schrodingerOp (fun y ↦ V₀ y + lam * V_int y t)
          (fun y ↦ Complex.exp (Φ y t)) x ↔
      Complex.I * Φ_t =
        -(1 / 2 : ℂ) *
            (laplacian (fun y ↦ Φ y t) x + gradDot (fun y ↦ Φ y t) (fun y ↦ Φ y t) x) +
          (V₀ x : ℂ) + (lam : ℂ) * (V_int x t : ℂ) := by
  rw [exp_ansatz_deriv_t hΦt, schrodingerOp_def, exp_ansatz_laplacian hΦx hΦ2]
  have h1 : Complex.I * (Complex.exp (Φ x t) * Φ_t) =
      Complex.exp (Φ x t) * (Complex.I * Φ_t) := by ring
  have h2 : -(1 / 2 : ℂ) * (Complex.exp (Φ x t) *
        (laplacian (fun y ↦ Φ y t) x + gradDot (fun y ↦ Φ y t) (fun y ↦ Φ y t) x)) +
      ((V₀ x + lam * V_int x t : ℝ) : ℂ) * Complex.exp (Φ x t) =
      Complex.exp (Φ x t) * (-(1 / 2 : ℂ) *
        (laplacian (fun y ↦ Φ y t) x + gradDot (fun y ↦ Φ y t) (fun y ↦ Φ y t) x) +
        (V₀ x : ℂ) + (lam : ℂ) * (V_int x t : ℂ)) := by
    push_cast; ring
  rw [h1, h2]
  exact mul_right_inj' (Complex.exp_ne_zero _)

/-- Equivalence between the stationary ground-state eigenvalue equation
`H₀ ψ₀ = E₀ ψ₀` for `ψ₀ = exp(-φ₀)` and the Riccati equation `Δφ₀ - (∇φ₀)² = 2(E₀ - V₀)`. -/
theorem groundState_eigen_iff_riccati {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x) :
    schrodingerOp V₀ (fun y ↦ (Real.exp (-φ₀ y) : ℂ)) x =
        (E₀ : ℂ) * (Real.exp (-φ₀ x) : ℂ) ↔
      laplacian (fun y ↦ (φ₀ y : ℂ)) x -
          gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
        2 * ((E₀ : ℂ) - (V₀ x : ℂ)) := by
  have hpsi : (fun y ↦ (Real.exp (-φ₀ y) : ℂ)) = fun y ↦ Complex.exp (-(φ₀ y : ℂ)) := by
    ext y; rw [Complex.ofReal_exp, Complex.ofReal_neg]
  have hpsix : (Real.exp (-φ₀ x) : ℂ) = Complex.exp (-(φ₀ x : ℂ)) := congrFun hpsi x
  rw [hpsi, hpsix, schrodingerOp_def]
  have hnegx : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ -(φ₀ z : ℂ)) y := by
    filter_upwards [hφ₀x] with y hy; exact (differentiableAt_ofReal_comp hy).neg
  have hneg2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ -(φ₀ y : ℂ))) x := by
    intro i
    rw [show partialDir i (fun y ↦ -(φ₀ y : ℂ)) = fun y ↦ -partialDir i (fun z ↦ (φ₀ z : ℂ)) y
      from funext (partialDir_ofReal_neg i)]
    exact (hφ₀2 i).neg
  rw [exp_ansatz_laplacian (Φ := fun y _ ↦ -(φ₀ y : ℂ)) (t := (0 : ℝ)) hnegx hneg2,
    laplacian_neg]
  have hg : gradDot (fun y ↦ -(φ₀ y : ℂ)) (fun y ↦ -(φ₀ y : ℂ)) x =
      gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x := by
    simp only [gradDot_def, partialDir_ofReal_neg, neg_mul_neg]
  rw [hg]
  have hl : -(1 / 2 : ℂ) * (Complex.exp (-(φ₀ x : ℂ)) *
        (-laplacian (fun y ↦ (φ₀ y : ℂ)) x +
          gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x)) +
      (V₀ x : ℂ) * Complex.exp (-(φ₀ x : ℂ)) =
      Complex.exp (-(φ₀ x : ℂ)) *
        ((1 / 2 : ℂ) * (laplacian (fun y ↦ (φ₀ y : ℂ)) x -
          gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x) + (V₀ x : ℂ)) := by ring
  have hr : (E₀ : ℂ) * Complex.exp (-(φ₀ x : ℂ)) = Complex.exp (-(φ₀ x : ℂ)) * (E₀ : ℂ) := by ring
  rw [hl, hr, mul_right_inj' (Complex.exp_ne_zero _)]
  exact ⟨fun h ↦ by linear_combination 2 * h, fun h ↦ by linear_combination (1 / 2 : ℂ) * h⟩

private lemma hasDerivAt_freePhase (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (E₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(φ₀ x : ℂ) - Complex.I * (E₀ : ℂ) * (s : ℂ))
      (-Complex.I * (E₀ : ℂ)) t := by
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  convert (hasDerivAt_const t (-(φ₀ x : ℂ))).fun_sub
    (hid.const_mul (Complex.I * (E₀ : ℂ))) using 1
  ring

/-- The unperturbed phase `Φ₀(y, s) = -φ₀(y) - i E₀ s` satisfies the `λ = 0` nonlinear
phase PDE whenever `φ₀` solves the Riccati equation. -/
theorem freeEvolution_solves_nonlinear {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ))) :
    Complex.I * deriv (fun s : ℝ ↦ -(φ₀ x : ℂ) - Complex.I * (E₀ : ℂ) * (s : ℂ)) t =
      -(1 / 2 : ℂ) *
          (laplacian (fun y ↦ -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (t : ℂ)) x +
            gradDot (fun y ↦ -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (t : ℂ))
              (fun y ↦ -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (t : ℂ)) x) +
        (V₀ x : ℂ) := by
  rw [(hasDerivAt_freePhase φ₀ E₀ x t).deriv, laplacian_sub_const, laplacian_neg]
  have hg : gradDot (fun y ↦ -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (t : ℂ))
      (fun y ↦ -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (t : ℂ)) x =
      gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x := by
    simp only [gradDot_def, partialDir_sub_const, partialDir_ofReal_neg, neg_mul_neg]
  have hi : Complex.I * (-Complex.I * (E₀ : ℂ)) = (E₀ : ℂ) := by
    calc Complex.I * (-Complex.I * (E₀ : ℂ))
        = -(Complex.I * Complex.I) * (E₀ : ℂ) := by ring
      _ = (E₀ : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hg, hi]
  linear_combination -(1 / 2 : ℂ) * hRiccati

/-- The unperturbed wave function `exp(Φ₀(y, s))` solves the free time-dependent Schrödinger
equation when `φ₀` solves the Riccati equation. -/
theorem freeEvolution_solves_tdse {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ))) :
    Complex.I * deriv (fun s : ℝ ↦
        Complex.exp (-(φ₀ x : ℂ) - Complex.I * (E₀ : ℂ) * (s : ℂ))) t =
      schrodingerOp V₀
        (fun y ↦ Complex.exp (-(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (t : ℂ))) x := by
  let Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ :=
    fun y s ↦ -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (s : ℂ)
  have hΦt : HasDerivAt (fun s ↦ Φ₀ x s) (-Complex.I * (E₀ : ℂ)) t :=
    hasDerivAt_freePhase φ₀ E₀ x t
  have hΦx : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ Φ₀ z t) y := by
    filter_upwards [hφ₀x] with y hy; exact (differentiableAt_ofReal_comp hy).neg.sub_const _
  have hΦ2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ Φ₀ y t)) x := by
    intro i
    rw [show partialDir i (fun y ↦ Φ₀ y t) = fun y ↦ -partialDir i (fun z ↦ (φ₀ z : ℂ)) y from
      funext fun y ↦ by rw [partialDir_sub_const, partialDir_ofReal_neg]]
    exact (hφ₀2 i).neg
  have hnl := freeEvolution_solves_nonlinear (V₀ := V₀) (φ₀ := φ₀) (E₀ := E₀)
    (x := x) (t := t) hRiccati
  rw [hΦt.deriv] at hnl
  simpa using (exp_ansatz_tdse_iff_nonlinear (V₀ := V₀) (V_int := fun _ _ ↦ 0) (lam := 0)
    hΦt hΦx hΦ2).mpr (by simpa using hnl)

end ExponentialAnsatzAndRiccati

section PerturbativeHierarchy

variable {d : ℕ}

/-- Truncated TDLPT phase series `∑_{n=0}^N λ^n Φ_n(y, s)`. -/
noncomputable def partialPhase (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n * Φ n y s

/-- Definitional unfolding of `partialPhase`. -/
theorem partialPhase_def (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    partialPhase Φ N lam y s = ∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n * Φ n y s :=
  (rfl)

/-- Zeroth-order truncation `partialPhase Φ 0 lam` equals `Φ 0`. -/
@[simp]
theorem partialPhase_zero (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    partialPhase Φ 0 lam y s = Φ 0 y s := by
  simp [partialPhase_def]

private lemma partialDir_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) (i : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    partialDir i (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, partialDir i (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' : ∀ b ∈ s, DifferentiableAt ℝ (f b) x := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    rw [partialDir_add i ha' (DifferentiableAt.fun_sum hs'), ih hs']

private lemma laplacian_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ a ∈ s, ∀ᶠ y in nhds x, DifferentiableAt ℝ (f a) y)
    (hf2 : ∀ a ∈ s, ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (f a)) x) :
    laplacian (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, laplacian (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_nhd : ∀ b ∈ s, ∀ᶠ y in nhds x, DifferentiableAt ℝ (f b) y :=
      fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hs_all := (Filter.eventually_all_finset s).mpr hs_nhd
    have hs_sum_nhd : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ ∑ b ∈ s, f b z) y := by
      filter_upwards [hs_all] with y hy; exact DifferentiableAt.fun_sum hy
    have hs2 : ∀ b ∈ s, ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (f b)) x :=
      fun b hb i ↦ hf2 b (Finset.mem_insert_of_mem hb) i
    have hs_sum2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ ∑ b ∈ s, f b y)) x := by
      intro i
      have heq : partialDir i (fun y ↦ ∑ b ∈ s, f b y) =ᶠ[nhds x]
          fun y ↦ ∑ b ∈ s, partialDir i (f b) y := by
        filter_upwards [hs_all] with y hy; exact partialDir_finset_sum s f i hy
      exact (DifferentiableAt.fun_sum fun b hb ↦ hs2 b hb i).congr_of_eventuallyEq heq
    rw [show (fun y ↦ ∑ b ∈ insert a s, f b y) = fun y ↦ f a y + ∑ b ∈ s, f b y from
        funext fun y ↦ Finset.sum_insert ha,
      laplacian_add (hf a (Finset.mem_insert_self a s)) hs_sum_nhd
        (hf2 a (Finset.mem_insert_self a s)) hs_sum2, ih hs_nhd hs2, Finset.sum_insert ha]

private lemma gradDot_finset_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    gradDot (fun y ↦ ∑ a ∈ s, f a y) g x = ∑ a ∈ s, gradDot (f a) g x := by
  simp only [gradDot_def, partialDir_finset_sum s f _ hf, Finset.sum_mul]
  exact Finset.sum_comm

private lemma gradDot_finset_sum_right {ι : Type*} (s : Finset ι)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (g : ι → EuclideanSpace ℝ (Fin d) → ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) x) :
    gradDot f (fun y ↦ ∑ a ∈ s, g a y) x = ∑ a ∈ s, gradDot f (g a) x := by
  rw [gradDot_comm, gradDot_finset_sum_left s g f hg]
  exact Finset.sum_congr rfl fun a _ ↦ gradDot_comm (g a) f x

private lemma sum_range_succ_eq_zero_add_Icc {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), f n = f 0 + ∑ n ∈ Finset.Icc 1 N, f n := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N),
    show Finset.Ico 1 (N + 1) = Finset.Icc 1 N from by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]

private lemma partialPhase_hasDerivAt_t {Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ} {N : ℕ} {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} {Φ_t : ℕ → ℂ}
    (hΦ₀ : ∀ y s, Φ 0 y s = -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (s : ℂ))
    (hΦt : ∀ n ∈ Finset.Icc 1 N, HasDerivAt (fun s ↦ Φ n x s) (Φ_t n) t) :
    HasDerivAt (fun s ↦ partialPhase Φ N lam x s)
      (-Complex.I * (E₀ : ℂ) + ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * Φ_t n) t := by
  have hfun : (fun s : ℝ ↦ partialPhase Φ N lam x s) = fun s : ℝ ↦
      (-(φ₀ x : ℂ) - Complex.I * (E₀ : ℂ) * (s : ℂ)) +
        ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * Φ n x s := by
    ext s
    rw [partialPhase_def, sum_range_succ_eq_zero_add_Icc, pow_zero, one_mul, hΦ₀ x s]
  rw [hfun]
  exact (hasDerivAt_freePhase φ₀ E₀ x t).add
    (HasDerivAt.fun_sum fun n hn ↦ (hΦt n hn).const_mul ((lam : ℂ) ^ n))

private lemma partialPhase_spatial_reg {Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ} {N : ℕ} {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΦ₀ : ∀ y s, Φ 0 y s = -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (s : ℂ))
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hΦx : ∀ n ∈ Finset.Icc 1 N, ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ Φ n z t) y)
    (hΦ2 : ∀ n ∈ Finset.Icc 1 N, ∀ i : Fin d,
      DifferentiableAt ℝ (partialDir i (fun y ↦ Φ n y t)) x) :
    (∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ partialPhase Φ N lam z t) y) ∧
      (∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ partialPhase Φ N lam y t)) x) := by
  have hterm_nhd : ∀ n ∈ Finset.range (N + 1),
      ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ (lam : ℂ) ^ n * Φ n z t) y := by
    intro n hn
    cases n with
    | zero =>
      filter_upwards [hφ₀x] with y hy
      rw [show (fun z ↦ (lam : ℂ) ^ 0 * Φ 0 z t) =
          fun z ↦ -(φ₀ z : ℂ) - Complex.I * (E₀ : ℂ) * (t : ℂ) from
        funext fun z ↦ by rw [pow_zero, one_mul, hΦ₀ z t]]
      exact (differentiableAt_ofReal_comp hy).neg.sub_const _
    | succ m =>
      have hm : m + 1 ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)⟩
      filter_upwards [hΦx (m + 1) hm] with y hy
      exact hy.const_mul ((lam : ℂ) ^ (m + 1))
  have hall := (Filter.eventually_all_finset (Finset.range (N + 1))).mpr hterm_nhd
  refine ⟨?_, fun i ↦ ?_⟩
  · filter_upwards [hall] with y hy; simp only [partialPhase_def]; exact DifferentiableAt.fun_sum hy
  · have heq : partialDir i (fun y ↦ partialPhase Φ N lam y t) =ᶠ[nhds x]
        fun y ↦ ∑ n ∈ Finset.range (N + 1),
          partialDir i (fun z ↦ (lam : ℂ) ^ n * Φ n z t) y := by
      filter_upwards [hall] with y hy
      exact partialDir_finset_sum _ (fun n z ↦ (lam : ℂ) ^ n * Φ n z t) i hy
    refine (DifferentiableAt.fun_sum fun n hn ↦ ?_).congr_of_eventuallyEq heq
    cases n with
    | zero =>
      rw [show partialDir i (fun z ↦ (lam : ℂ) ^ 0 * Φ 0 z t) =
          fun z ↦ -partialDir i (fun w ↦ (φ₀ w : ℂ)) z from funext fun z ↦ by
        rw [show (fun w ↦ (lam : ℂ) ^ 0 * Φ 0 w t) =
            fun w ↦ -(φ₀ w : ℂ) - Complex.I * (E₀ : ℂ) * (t : ℂ) from
          funext fun w ↦ by rw [pow_zero, one_mul, hΦ₀ w t],
          partialDir_sub_const, partialDir_ofReal_neg]]
      exact (hφ₀2 i).neg
    | succ m =>
      have hm : m + 1 ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)⟩
      have heq_m : partialDir i (fun z ↦ (lam : ℂ) ^ (m + 1) * Φ (m + 1) z t) =ᶠ[nhds x]
          fun z ↦ (lam : ℂ) ^ (m + 1) * partialDir i (fun w ↦ Φ (m + 1) w t) z := by
        filter_upwards [hΦx (m + 1) hm] with z hz
        exact partialDir_const_smul i ((lam : ℂ) ^ (m + 1)) hz
      exact ((hΦ2 (m + 1) hm i).const_mul ((lam : ℂ) ^ (m + 1))).congr_of_eventuallyEq heq_m

private lemma sum_Icc_gradDot_split {N : ℕ} (hN : 1 ≤ N)
    (V_int : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (lam : ℂ) ^ (j + k) * gradDot (fun y ↦ Φ j y t) (fun y ↦ Φ k y t) x -
      (lam : ℂ) * (V_int x t : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n *
          (-pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t) +
        (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          if N < j + k then
            (lam : ℂ) ^ (j + k) * gradDot (fun y ↦ Φ j y t) (fun y ↦ Φ k y t) x
          else 0 := by
  let g : ℕ → ℕ → ℂ := fun j k ↦
    (lam : ℂ) ^ (j + k) * gradDot (fun y ↦ Φ j y t) (fun y ↦ Φ k y t) x
  have hsplit : ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, g j k =
      (∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if j + k ≤ N then g j k else 0) +
        (∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if N < j + k then g j k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by
        by_cases hjk : j + k ≤ N
        · simp [hjk, show ¬ N < j + k by omega]
        · simp [hjk, show N < j + k by omega]
  have hlow : (1 / 2 : ℂ) *
      (∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if j + k ≤ N then g j k else 0) =
      ∑ n ∈ Finset.Icc 2 N, (lam : ℂ) ^ n *
        (-pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t) := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
    have hfib : ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) k =
        ∑ jk ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun jk ↦ jk.1 + jk.2 ≤ N),
          g jk.1 jk.2 := by
      rw [← Finset.sum_sigma (s := Finset.Icc 2 N) (t := fun n ↦ Finset.Icc 1 (n - 1))
        (f := fun nk ↦ g (nk.1 - nk.2) nk.2)]
      refine Finset.sum_bij (fun (nk : Σ _ : ℕ, ℕ) _ ↦ (nk.1 - nk.2, nk.2)) ?_ ?_ ?_ ?_
      · intro nk hnk
        rw [Finset.mem_sigma] at hnk
        have hn := Finset.mem_Icc.mp hnk.1
        have hk := Finset.mem_Icc.mp hnk.2
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hk.1, by omega⟩⟩, by omega⟩
      · intro ⟨a₁, b₁⟩ hnk₁ ⟨a₂, b₂⟩ hnk₂ heq
        rw [Finset.mem_sigma] at hnk₁ hnk₂
        dsimp only at hnk₁ hnk₂ heq
        have hk₁ := Finset.mem_Icc.mp hnk₁.2
        have hk₂ := Finset.mem_Icc.mp hnk₂.2
        have h2 : b₁ = b₂ := congrArg Prod.snd heq
        have h1 : a₁ - b₁ = a₂ - b₂ := congrArg Prod.fst heq
        have ha : a₁ = a₂ := by omega
        subst ha; subst h2; rfl
      · intro jk hjk
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hjk
        refine ⟨⟨jk.1 + jk.2, jk.2⟩, Finset.mem_sigma.mpr ?_, by ext <;> simp⟩
        dsimp only
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · intro nk _; rfl
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := (Finset.mem_Icc.mp hn).1; omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, pseudopotential_add_two, neg_mul, neg_neg, ← mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m + 2 := by have := (Finset.mem_Icc.mp hk).2; omega
    dsimp [g]; rw [Nat.sub_add_cancel hk_le]; ring
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hrhs : ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n *
        (-pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t) =
      (lam : ℂ) * (-(V_int x t : ℂ)) +
        ∑ n ∈ Finset.Icc 2 N, (lam : ℂ) ^ n *
          (-pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t) := by
    rw [hIcc, Finset.sum_insert (by simp), pow_one, pseudopotential_one]
  rw [hsplit, mul_add, hlow, hrhs]
  ring

/-- Exact nonlinear PDE residual of the truncated phase `partialPhase Φ N lam`.
For `1 ≤ N`, the residual decomposes into the `O(λ)` through `O(λ^N)` linear hierarchy defects
plus the explicit `O(λ^{N+1})` quadratic gradient tail. -/
theorem truncated_series_nonlinear_residual {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_int : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {E₀ : ℝ} {Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {N : ℕ} (hN : 1 ≤ N) {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} {Φ_t : ℕ → ℂ}
    (hΦ₀ : ∀ y s, Φ 0 y s = -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (s : ℂ))
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ)))
    (hΦt : ∀ n ∈ Finset.Icc 1 N, HasDerivAt (fun s ↦ Φ n x s) (Φ_t n) t)
    (hΦx : ∀ n ∈ Finset.Icc 1 N, ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ Φ n z t) y)
    (hΦ2 : ∀ n ∈ Finset.Icc 1 N, ∀ i : Fin d,
      DifferentiableAt ℝ (partialDir i (fun y ↦ Φ n y t)) x) :
    Complex.I * deriv (fun s ↦ partialPhase Φ N lam x s) t -
        (-(1 / 2 : ℂ) *
            (laplacian (fun y ↦ partialPhase Φ N lam y t) x +
              gradDot (fun y ↦ partialPhase Φ N lam y t)
                (fun y ↦ partialPhase Φ N lam y t) x) +
          (V₀ x : ℂ) + (lam : ℂ) * (V_int x t : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n *
          (Complex.I * Φ_t n - gaugeOp φ₀ (fun y ↦ Φ n y t) x -
            pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t) +
        (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          if N < j + k then
            (lam : ℂ) ^ (j + k) * gradDot (fun y ↦ Φ j y t) (fun y ↦ Φ k y t) x
          else 0 := by
  have hdt := partialPhase_hasDerivAt_t (lam := lam) hΦ₀ hΦt
  rw [hdt.deriv]
  let f₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (t : ℂ)
  let u : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * Φ n y t
  have hS_split : (fun y ↦ partialPhase Φ N lam y t) = fun y ↦ f₀ y + u y := funext fun y ↦ by
    rw [partialPhase_def, sum_range_succ_eq_zero_add_Icc, pow_zero, one_mul, hΦ₀ y t]
  have h0x : ∀ᶠ y in nhds x, DifferentiableAt ℝ f₀ y := by
    filter_upwards [hφ₀x] with y hy; exact (differentiableAt_ofReal_comp hy).neg.sub_const _
  have h02 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i f₀) x := fun i ↦ by
    rw [show partialDir i f₀ = fun y ↦ -partialDir i (fun z ↦ (φ₀ z : ℂ)) y from
      funext fun y ↦ by rw [partialDir_sub_const, partialDir_ofReal_neg]]
    exact (hφ₀2 i).neg
  have hux_term : ∀ n ∈ Finset.Icc 1 N,
      ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ (lam : ℂ) ^ n * Φ n z t) y := fun n hn ↦ by
    filter_upwards [hΦx n hn] with y hy; exact hy.const_mul ((lam : ℂ) ^ n)
  have hu_all := (Filter.eventually_all_finset (Finset.Icc 1 N)).mpr hux_term
  have hux : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y := by
    filter_upwards [hu_all] with y hy; exact DifferentiableAt.fun_sum hy
  have hu2_term : ∀ n ∈ Finset.Icc 1 N, ∀ i : Fin d,
      DifferentiableAt ℝ (partialDir i (fun y ↦ (lam : ℂ) ^ n * Φ n y t)) x := fun n hn i ↦ by
    have heq : partialDir i (fun y ↦ (lam : ℂ) ^ n * Φ n y t) =ᶠ[nhds x]
        fun y ↦ (lam : ℂ) ^ n * partialDir i (fun z ↦ Φ n z t) y := by
      filter_upwards [hΦx n hn] with y hy; exact partialDir_const_smul i ((lam : ℂ) ^ n) hy
    exact ((hΦ2 n hn i).const_mul ((lam : ℂ) ^ n)).congr_of_eventuallyEq heq
  have hu2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i u) x := fun i ↦ by
    have heq : partialDir i u =ᶠ[nhds x]
        fun y ↦ ∑ n ∈ Finset.Icc 1 N, partialDir i (fun z ↦ (lam : ℂ) ^ n * Φ n z t) y := by
      filter_upwards [hu_all] with y hy
      exact partialDir_finset_sum (Finset.Icc 1 N) (fun n z ↦ (lam : ℂ) ^ n * Φ n z t) i hy
    exact (DifferentiableAt.fun_sum fun n hn ↦ hu2_term n hn i).congr_of_eventuallyEq heq
  have hlap : laplacian (fun y ↦ partialPhase Φ N lam y t) x =
      -laplacian (fun y ↦ (φ₀ y : ℂ)) x +
        ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * laplacian (fun y ↦ Φ n y t) x := by
    rw [hS_split, laplacian_add h0x hux h02 hu2, laplacian_sub_const, laplacian_neg,
      laplacian_finset_sum (Finset.Icc 1 N) (fun n z ↦ (lam : ℂ) ^ n * Φ n z t) hux_term hu2_term]
    exact congrArg _ (Finset.sum_congr rfl fun n hn ↦
      laplacian_const_smul ((lam : ℂ) ^ n) (hΦx n hn) (hΦ2 n hn))
  have hux_self : ∀ n ∈ Finset.Icc 1 N,
      DifferentiableAt ℝ (fun z ↦ (lam : ℂ) ^ n * Φ n z t) x :=
    fun n hn ↦ (hux_term n hn).self_of_nhds
  have h0u : gradDot f₀ u x =
      -∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ Φ n y t) x := by
    rw [gradDot_finset_sum_right (Finset.Icc 1 N) _ _ hux_self, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [show gradDot f₀ (fun y ↦ (lam : ℂ) ^ n * Φ n y t) x =
        -gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (lam : ℂ) ^ n * Φ n y t) x from by
      simp only [f₀, gradDot_def, partialDir_sub_const, partialDir_ofReal_neg, neg_mul,
        Finset.sum_neg_distrib], gradDot_smul_right ((lam : ℂ) ^ n) (hΦx n hn).self_of_nhds]
  have hgd : gradDot (fun y ↦ partialPhase Φ N lam y t)
      (fun y ↦ partialPhase Φ N lam y t) x =
      gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x -
        2 * ∑ n ∈ Finset.Icc 1 N,
          (lam : ℂ) ^ n * gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ Φ n y t) x +
        ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          (lam : ℂ) ^ (j + k) * gradDot (fun y ↦ Φ j y t) (fun y ↦ Φ k y t) x := by
    rw [hS_split, gradDot_add_left h0x.self_of_nhds hux.self_of_nhds,
      gradDot_add_right h0x.self_of_nhds hux.self_of_nhds,
      gradDot_add_right h0x.self_of_nhds hux.self_of_nhds]
    have h00 : gradDot f₀ f₀ x = gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x := by
      simp only [f₀, gradDot_def, partialDir_sub_const, partialDir_ofReal_neg, neg_mul_neg]
    have huu : gradDot u u x = ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (lam : ℂ) ^ (j + k) * gradDot (fun y ↦ Φ j y t) (fun y ↦ Φ k y t) x := by
      rw [gradDot_finset_sum_left (Finset.Icc 1 N) _ _ hux_self]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [gradDot_finset_sum_right (Finset.Icc 1 N) _ _ hux_self]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [gradDot_smul_left ((lam : ℂ) ^ j) (hΦx j hj).self_of_nhds,
        gradDot_smul_right ((lam : ℂ) ^ k) (hΦx k hk).self_of_nhds, pow_add]; ring
    rw [h00, h0u, gradDot_comm u f₀ x, h0u, huu]; ring
  have hgauge : ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n *
      (Complex.I * Φ_t n - gaugeOp φ₀ (fun y ↦ Φ n y t) x -
        pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t) =
      (∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * (Complex.I * Φ_t n) +
        (1 / 2 : ℂ) * (∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * laplacian (fun y ↦ Φ n y t) x -
          2 * ∑ n ∈ Finset.Icc 1 N,
            (lam : ℂ) ^ n * gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ Φ n y t) x)) +
      ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n *
        (-pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t) := by
    have hterm : ∀ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n *
        (Complex.I * Φ_t n - gaugeOp φ₀ (fun y ↦ Φ n y t) x -
          pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t) =
        ((lam : ℂ) ^ n * (Complex.I * Φ_t n) +
          ((1 / 2 : ℂ) * ((lam : ℂ) ^ n * laplacian (fun y ↦ Φ n y t) x) -
            (lam : ℂ) ^ n * gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ Φ n y t) x)) +
          (lam : ℂ) ^ n * (-pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t) := by
      intro n _; rw [gaugeOp_def]; ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hi : Complex.I * (-Complex.I * (E₀ : ℂ)) = (E₀ : ℂ) := by
    calc Complex.I * (-Complex.I * (E₀ : ℂ))
        = -(Complex.I * Complex.I) * (E₀ : ℂ) := by ring
      _ = (E₀ : ℂ) := by rw [Complex.I_mul_I]; ring
  have hlin : Complex.I * (-Complex.I * (E₀ : ℂ) +
      ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * Φ_t n) =
      (E₀ : ℂ) + ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * (Complex.I * Φ_t n) := by
    rw [mul_add, hi, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ by ring)
  have hsp := sum_Icc_gradDot_split hN V_int Φ lam x t
  rw [hlap, hgd, hlin, hgauge]
  linear_combination -(1 / 2 : ℂ) * hRiccati + hsp

/-- If the first `K` perturbative equations hold at `(x, t)` and every cross-term
`∇Φ_j · ∇Φ_k` with `j + k > K` vanishes, then `exp(partialPhase Φ K lam)` solves the exact
time-dependent Schrödinger equation at `(x, t)` for every coupling constant `lam`. -/
theorem exact_tdse_of_truncated_hierarchy {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_int : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {E₀ : ℝ} {Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {K : ℕ} (hK : 1 ≤ K) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} {Φ_t : ℕ → ℂ}
    (hΦ₀ : ∀ y s, Φ 0 y s = -(φ₀ y : ℂ) - Complex.I * (E₀ : ℂ) * (s : ℂ))
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ)))
    (hΦt : ∀ n ∈ Finset.Icc 1 K, HasDerivAt (fun s ↦ Φ n x s) (Φ_t n) t)
    (hΦx : ∀ n ∈ Finset.Icc 1 K, ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ Φ n z t) y)
    (hΦ2 : ∀ n ∈ Finset.Icc 1 K, ∀ i : Fin d,
      DifferentiableAt ℝ (partialDir i (fun y ↦ Φ n y t)) x)
    (hpde : ∀ n ∈ Finset.Icc 1 K,
      Complex.I * Φ_t n = gaugeOp φ₀ (fun y ↦ Φ n y t) x +
        pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t)
    (htail : ∀ j ∈ Finset.Icc 1 K, ∀ k ∈ Finset.Icc 1 K, K < j + k →
      gradDot (fun y ↦ Φ j y t) (fun y ↦ Φ k y t) x = 0) :
    Complex.I * deriv (fun s ↦ Complex.exp (partialPhase Φ K lam x s)) t =
      schrodingerOp (fun y ↦ V₀ y + lam * V_int y t)
        (fun y ↦ Complex.exp (partialPhase Φ K lam y t)) x := by
  have hdt := partialPhase_hasDerivAt_t (lam := lam) hΦ₀ hΦt
  obtain ⟨hx_nhd, hx2⟩ := partialPhase_spatial_reg (lam := lam) hΦ₀ hφ₀x hφ₀2 hΦx hΦ2
  refine (exp_ansatz_tdse_iff_nonlinear hdt hx_nhd hx2).mpr ?_
  have hres := truncated_series_nonlinear_residual (V₀ := V₀) (V_int := V_int) hK
    (lam := lam) hΦ₀ hφ₀x hφ₀2 hRiccati hΦt hΦx hΦ2
  have hzero_lin : ∑ n ∈ Finset.Icc 1 K, (lam : ℂ) ^ n *
      (Complex.I * Φ_t n - gaugeOp φ₀ (fun y ↦ Φ n y t) x -
        pseudopotential (fun y s ↦ (V_int y s : ℂ)) Φ n x t) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by rw [hpde n hn]; ring
  have hzero_tail : ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K,
      (if K < j + k then (lam : ℂ) ^ (j + k) * gradDot (fun y ↦ Φ j y t) (fun y ↦ Φ k y t) x
       else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ by
      split_ifs with hjk
      · rw [htail j hj k hk hjk, mul_zero]
      · rfl
  rw [hzero_lin, hzero_tail, mul_zero, add_zero, hdt.deriv] at hres
  exact sub_eq_zero.mp hres

private lemma laplacian_mul {a b : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (ha : ∀ᶠ y in nhds x, DifferentiableAt ℝ a y)
    (hb : ∀ᶠ y in nhds x, DifferentiableAt ℝ b y)
    (ha2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i a) x)
    (hb2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i b) x) :
    laplacian (fun y ↦ a y * b y) x =
      a x * laplacian b x + 2 * gradDot a b x + laplacian a x * b x := by
  simp only [laplacian_def, gradDot_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : partialDir i (fun y ↦ a y * b y) =ᶠ[nhds x]
      fun y ↦ a y * partialDir i b y + partialDir i a y * b y := by
    filter_upwards [ha, hb] with y hay hby; exact partialDir_mul i hay hby
  rw [partialDir_congr_eventuallyEq heq,
    partialDir_add i (ha.self_of_nhds.fun_mul (hb2 i)) ((ha2 i).fun_mul hb.self_of_nhds),
    partialDir_mul i ha.self_of_nhds (hb2 i), partialDir_mul i (ha2 i) hb.self_of_nhds]
  ring

/-- Pointwise gauge intertwining identity: under the Riccati equation for `φ₀`,
`(H₀ - E₀)(exp(-φ₀) u) = exp(-φ₀) L u`. -/
theorem gauge_intertwining_pointwise {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hux : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y)
    (hu2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i u) x)
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ))) :
    schrodingerOp (fun y ↦ V₀ y - E₀) (fun y ↦ Complex.exp (-(φ₀ y : ℂ)) * u y) x =
      Complex.exp (-(φ₀ x : ℂ)) * gaugeOp φ₀ u x := by
  let ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ Complex.exp (-(φ₀ y : ℂ))
  have hψx : ∀ᶠ y in nhds x, DifferentiableAt ℝ ψ₀ y := by
    filter_upwards [hφ₀x] with y hy
    exact (hasFDerivAt_cexp_real (differentiableAt_ofReal_comp hy).neg.hasFDerivAt).differentiableAt
  have hψ2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i ψ₀) x := fun i ↦ by
    have heq : partialDir i ψ₀ =ᶠ[nhds x]
        fun y ↦ ψ₀ y * (-partialDir i (fun z ↦ (φ₀ z : ℂ)) y) := by
      filter_upwards [hφ₀x] with y hy
      rw [exp_ansatz_partialDir i (Φ := fun z _ ↦ -(φ₀ z : ℂ)) (t := (0 : ℝ))
        (differentiableAt_ofReal_comp hy).neg, partialDir_ofReal_neg]
    exact (hψx.self_of_nhds.mul (hφ₀2 i).neg).congr_of_eventuallyEq heq
  have hlap_ψ : laplacian ψ₀ x = ψ₀ x * (-laplacian (fun y ↦ (φ₀ y : ℂ)) x +
      gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x) := by
    have hnegx : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ -(φ₀ z : ℂ)) y := by
      filter_upwards [hφ₀x] with y hy; exact (differentiableAt_ofReal_comp hy).neg
    have hneg2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ -(φ₀ y : ℂ))) x :=
      fun i ↦ by
        rw [show partialDir i (fun y ↦ -(φ₀ y : ℂ)) =
          fun y ↦ -partialDir i (fun z ↦ (φ₀ z : ℂ)) y from funext (partialDir_ofReal_neg i)]
        exact (hφ₀2 i).neg
    rw [exp_ansatz_laplacian (Φ := fun y _ ↦ -(φ₀ y : ℂ)) (t := (0 : ℝ)) hnegx hneg2,
      laplacian_neg]
    congr 2; simp only [gradDot_def, partialDir_ofReal_neg, neg_mul_neg]
  have hgd_ψu : gradDot ψ₀ u x = -ψ₀ x * gradDot (fun y ↦ (φ₀ y : ℂ)) u x := by
    simp only [gradDot_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [exp_ansatz_partialDir i (Φ := fun z _ ↦ -(φ₀ z : ℂ)) (t := (0 : ℝ))
      (differentiableAt_ofReal_comp hφ₀x.self_of_nhds).neg, partialDir_ofReal_neg]; ring
  rw [schrodingerOp_def, laplacian_mul hψx hux hψ2 hu2, hlap_ψ, hgd_ψu, gaugeOp_def]
  push_cast
  linear_combination (1 / 2 : ℂ) * ψ₀ x * u x * hRiccati

/-- Pointwise divergence identity `ψ₀(x)^2 * L u(x) = -(1 / 2) ∑_i ∂_i(ψ₀^2 ∂_i u)(x)` for
`ψ₀(y) = exp(-φ₀(y))`. -/
theorem psi0Sq_mul_gaugeOp_eq_divergence {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ₀x : DifferentiableAt ℝ φ₀ x)
    (hu2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i u) x) :
    ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * gaugeOp φ₀ u x =
      -(1 / 2 : ℂ) * ∑ i : Fin d,
        partialDir i (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i u y) x := by
  have hsq : (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ)) =
      fun y ↦ Complex.exp (-2 * (φ₀ y : ℂ)) := funext fun y ↦ by
    rw [Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg, sq, ← Complex.exp_add]
    congr 1; ring
  have hsq_x : ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) = Complex.exp (-2 * (φ₀ x : ℂ)) :=
    congrFun hsq x
  have hsq_diff : DifferentiableAt ℝ (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ)) x := by
    rw [hsq]
    exact (hasFDerivAt_cexp_real
      ((differentiableAt_ofReal_comp hφ₀x).const_mul (-2 : ℂ)).hasFDerivAt).differentiableAt
  have hsq_dir : ∀ i : Fin d,
      partialDir i (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ)) x =
        ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * (-2 * partialDir i (fun y ↦ (φ₀ y : ℂ)) x) := fun i ↦ by
    rw [hsq, hsq_x]
    have h1 := exp_ansatz_partialDir i (Φ := fun y _ ↦ -2 * (φ₀ y : ℂ)) (t := (0 : ℝ))
      ((differentiableAt_ofReal_comp hφ₀x).const_mul (-2 : ℂ))
    rwa [partialDir_const_smul i (-2 : ℂ) (differentiableAt_ofReal_comp hφ₀x)] at h1
  rw [gaugeOp_def, laplacian_def, gradDot_def]
  simp only [Finset.mul_sum]
  have hsub : ∀ i : Fin d,
      partialDir i (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i u y) x =
      ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * partialDir i (partialDir i u) x +
        ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) *
          (-2 * partialDir i (fun y ↦ (φ₀ y : ℂ)) x) * partialDir i u x := fun i ↦ by
    rw [partialDir_mul i hsq_diff (hu2 i), hsq_dir i]
  simp_rw [hsub]
  simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end PerturbativeHierarchy

section BellPartitionAndExpansion

/-- Multi-index partition set `Ω_n = {k : Fin n → ℕ | ∑ j : Fin n, (j + 1) * k j = n}`. -/
def omegaPartition (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
    (fun k ↦ ∑ j : Fin n, (j.1 + 1) * k j = n)

/-- Definitional unfolding of `omegaPartition`. -/
theorem omegaPartition_def (n : ℕ) :
    omegaPartition n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
        (fun k ↦ ∑ j : Fin n, (j.1 + 1) * k j = n) :=
  (rfl)

/-- Membership characterization for `omegaPartition n`: `k ∈ omegaPartition n` if and only if
`∑ j : Fin n, (j.1 + 1) * k j = n`. -/
@[simp]
theorem mem_omegaPartition_iff {n : ℕ} {k : Fin n → ℕ} :
    k ∈ omegaPartition n ↔ ∑ j : Fin n, (j.1 + 1) * k j = n := by
  simp only [omegaPartition_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hk j
  have hle : (j.1 + 1) * k j ≤ ∑ j' : Fin n, (j'.1 + 1) * k j' :=
    Finset.single_le_sum (f := fun j' : Fin n ↦ (j'.1 + 1) * k j')
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hkj : k j ≤ (j.1 + 1) * k j := Nat.le_mul_of_pos_left (k j) (Nat.succ_pos j.1)
  omega

/-- At order `0`, `omegaPartition 0` is the singleton `{Fin.elim0}`. -/
@[simp]
theorem omegaPartition_zero : omegaPartition 0 = {Fin.elim0} := by
  ext k; simp [Subsingleton.elim k Fin.elim0]

/-- At order `1`, `omegaPartition 1` is the singleton `{fun _ ↦ 1}`. -/
@[simp]
theorem omegaPartition_one : omegaPartition 1 = {fun _ ↦ 1} := by
  ext k
  simp only [mem_omegaPartition_iff, Finset.mem_singleton, Fin.sum_univ_one, Fin.val_zero,
    zero_add, one_mul]
  exact ⟨fun hk ↦ funext fun j ↦ by fin_cases j; exact hk, fun hk ↦ by rw [hk]⟩

/-- Evaluation of the Bell partition sum at order `1`. -/
theorem omegaPartition_sum_one (a : ℕ → ℂ) :
    (∑ k ∈ omegaPartition 1, ∏ j : Fin 1, a (j.1 + 1) ^ k j / ((k j).factorial : ℂ)) =
      a 1 := by
  rw [omegaPartition_one, Finset.sum_singleton, Fin.prod_univ_one]; simp

/-- At order `2`, `omegaPartition 2` consists of `(2, 0)` and `(0, 1)`. -/
theorem omegaPartition_two : omegaPartition 2 = {![2, 0], ![0, 1]} := by
  ext k
  simp only [mem_omegaPartition_iff, Fin.sum_univ_two, Fin.val_zero, zero_add, one_mul,
    Fin.val_one, Nat.reduceAdd, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hk
    have hk1 : k 1 ≤ 1 := by omega
    interval_cases h1 : k 1
    · left; ext i; fin_cases i
      · simp; omega
      · simp [h1]
    · right; ext i; fin_cases i
      · simp; omega
      · simp [h1]
  · rintro (rfl | rfl) <;> simp

/-- Evaluation of the Bell partition sum at order `2`. -/
theorem omegaPartition_sum_two (a : ℕ → ℂ) :
    (∑ k ∈ omegaPartition 2, ∏ j : Fin 2, a (j.1 + 1) ^ k j / ((k j).factorial : ℂ)) =
      a 2 + a 1 ^ 2 / 2 := by
  rw [omegaPartition_two]
  have hne : (![2, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by
    have := congrFun h 0; simp at this
  rw [Finset.sum_pair hne, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, Fin.val_zero,
    Fin.val_one, zero_add, Nat.reduceAdd]
  ring

private lemma subst_exp_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 0) :
    (PowerSeries.exp ℂ).subst (∑ i ∈ s, f i) = ∏ i ∈ s, (PowerSeries.exp ℂ).subst (f i) := by
  have h1 : ∀ i ∈ s, PowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst (f i)) = 1 :=
    fun i hi ↦ PowerSeries.constantCoeff_subst_exp (hf i hi)
  have hprod1 : PowerSeries.constantCoeff (∏ i ∈ s, (PowerSeries.exp ℂ).subst (f i)) = 1 := by
    rw [map_prod, Finset.prod_eq_one h1]
  rw [← PowerSeries.subst_exp_logOf hprod1, PowerSeries.logOf_prod h1]
  exact congrArg (PowerSeries.subst · (PowerSeries.exp ℂ))
    (Finset.sum_congr rfl fun i hi ↦ (PowerSeries.logOf_subst_exp (hf i hi)).symm)

private lemma subst_exp_C_mul_X_pow (c : ℂ) {p : ℕ} (hp : p ≠ 0) :
    (PowerSeries.exp ℂ).subst (PowerSeries.C c * PowerSeries.X ^ p) =
      PowerSeries.expand p hp (PowerSeries.rescale c (PowerSeries.exp ℂ)) := by
  have hXp : PowerSeries.HasSubst (PowerSeries.X ^ p : PowerSeries ℂ) := .X_pow hp
  rw [← PowerSeries.X_subst (PowerSeries.expand p hp _), PowerSeries.subst_expand p hp .X',
    PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply (.smul_X' c) hXp,
    PowerSeries.subst_smul hXp, PowerSeries.subst_X hXp, PowerSeries.smul_eq_C_mul]

/-- Formal power series expansion of `exp(∑_{j=1}^N a_j X^j)` in terms of `omegaPartition n`. -/
theorem coeff_subst_exp_sum (a : ℕ → ℂ) (N n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℂ).subst
        (∑ j ∈ Finset.Icc 1 N, PowerSeries.C (a j) * PowerSeries.X ^ j)) =
      ∑ k ∈ omegaPartition n, ∏ j : Fin n,
        (if j.1 + 1 ≤ N then a (j.1 + 1) ^ k j / ((k j).factorial : ℂ)
         else if k j = 0 then 1 else 0) := by
  let b : ℕ → ℂ := fun i ↦ if i < N then a (i + 1) else 0
  let m : ℕ → ℕ+ := fun i ↦ ⟨i + 1, Nat.succ_pos i⟩
  have hsum : (∑ j ∈ Finset.Icc 1 N, PowerSeries.C (a j) * PowerSeries.X ^ j) =
      ∑ i ∈ Finset.range (max N n), PowerSeries.C (b i) * PowerSeries.X ^ (m i : ℕ) := by
    have hbij : (∑ j ∈ Finset.Icc 1 N, PowerSeries.C (a j) * PowerSeries.X ^ j) =
        ∑ i ∈ Finset.range N, PowerSeries.C (a (i + 1)) * PowerSeries.X ^ (i + 1) :=
      Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩,
          by omega⟩)
        (fun j hj ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1])
    rw [hbij, ← Finset.sum_subset (Finset.range_mono (le_max_left N n))]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [b, m, Finset.mem_range.mp hi]
    · intro i _ hi_not; simp [b, Finset.mem_range.not.mp hi_not]
  have hc0 : ∀ i ∈ Finset.range (max N n),
      PowerSeries.constantCoeff (PowerSeries.C (b i) * PowerSeries.X ^ (m i : ℕ)) = 0 :=
    fun i _ ↦ by
      rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (m i).ne_zero, mul_zero]
  rw [hsum, subst_exp_sum _ _ hc0,
    Finset.prod_congr rfl fun i _ ↦ subst_exp_C_mul_X_pow (b i) (m i).ne_zero,
    PowerSeries.coeff_prod_expand_of_subset (m := m) (Finset.range_mono (le_max_right N n))
      (fun i _ hi ↦ Nat.lt_succ_of_le (not_lt.mp (Finset.mem_range.not.mp hi)))
      (fun i _ _ ↦ by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero,
          one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]),
    PowerSeries.coeff_prod_expand]
  refine Finset.sum_bij (fun (l : ℕ →₀ ℕ) _ (j : Fin n) ↦ l j.1)
    (fun l hl ↦ by
      rw [Finset.mem_weightedFinsuppAntidiag] at hl
      rw [mem_omegaPartition_iff, Fin.sum_univ_eq_sum_range (fun i ↦ (i + 1) * l i)]; exact hl.2)
    (fun l₁ hl₁ l₂ hl₂ hEq ↦ by
      rw [Finset.mem_weightedFinsuppAntidiag] at hl₁ hl₂; ext i
      by_cases hi : i < n
      · exact congrFun hEq ⟨i, hi⟩
      · have h1 := Finsupp.notMem_support_iff.mp fun h ↦ hi (Finset.mem_range.mp (hl₁.1 h))
        have h2 := Finsupp.notMem_support_iff.mp fun h ↦ hi (Finset.mem_range.mp (hl₂.1 h))
        rw [h1, h2])
    (fun k hk ↦ by
      rw [mem_omegaPartition_iff] at hk
      let l : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range n)
        (fun i ↦ if h : i < n then k ⟨i, h⟩ else 0)
        (fun i hi ↦ by
          by_contra hnot; exact hi (by simp [Finset.mem_range.not.mp hnot]))
      refine ⟨l, Finset.mem_weightedFinsuppAntidiag.mpr ⟨Finsupp.support_onFinset_subset, ?_⟩,
        funext fun j ↦ by simp [l, j.2]⟩
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (m i : ℕ) * l i)]
      exact (Finset.sum_congr rfl fun j _ ↦ by simp [l, m, j.2]).trans hk)
    (fun l _ ↦ by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast,
        ← div_eq_mul_inv]
      by_cases hj : j.1 < N
      · simp [b, hj]
      · have hj' : ¬ j.1 + 1 ≤ N := by omega
        simp only [b, hj, hj', ↓reduceIte]
        rcases Nat.eq_zero_or_pos (l j.1) with h0 | hpos
        · simp [h0]
        · simp [hpos.ne', zero_pow hpos.ne'])

/-- Simplified power series coefficient of `exp(∑_{j=1}^N a_j X^j)` when `n ≤ N`. -/
theorem coeff_subst_exp_sum_of_le (a : ℕ → ℂ) {N n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n ((PowerSeries.exp ℂ).subst
        (∑ j ∈ Finset.Icc 1 N, PowerSeries.C (a j) * PowerSeries.X ^ j)) =
      ∑ k ∈ omegaPartition n, ∏ j : Fin n, a (j.1 + 1) ^ k j / ((k j).factorial : ℂ) := by
  rw [coeff_subst_exp_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ by
    simp only [Nat.le_trans j.2 hn, ↓reduceIte]

/-- First-order power series coefficient of `exp(∑_{j=1}^N a_j X^j)` equals `a 1` for `1 ≤ N`. -/
theorem coeff_subst_exp_sum_one (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    PowerSeries.coeff 1 ((PowerSeries.exp ℂ).subst
        (∑ j ∈ Finset.Icc 1 N, PowerSeries.C (a j) * PowerSeries.X ^ j)) = a 1 := by
  rw [coeff_subst_exp_sum_of_le a hN, omegaPartition_sum_one]

/-- Second-order power series coefficient of `exp(∑_{j=1}^N a_j X^j)` equals
`a 2 + a 1 ^ 2 / 2` for `2 ≤ N`. -/
theorem coeff_subst_exp_sum_two (a : ℕ → ℂ) {N : ℕ} (hN : 2 ≤ N) :
    PowerSeries.coeff 2 ((PowerSeries.exp ℂ).subst
        (∑ j ∈ Finset.Icc 1 N, PowerSeries.C (a j) * PowerSeries.X ^ j)) =
      a 2 + a 1 ^ 2 / 2 := by
  rw [coeff_subst_exp_sum_of_le a hN, omegaPartition_sum_two]

private lemma polynomial_eval_div_factorial_eq_coeff (a : ℕ → ℂ) (N : ℕ) :
    let Ppoly : Polynomial ℂ := ∑ j ∈ Finset.Icc 1 N, Polynomial.C (a j) * Polynomial.X ^ j
    let Spoly : Polynomial ℂ :=
      ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℂ)⁻¹) • Ppoly ^ m
    ∀ n ∈ Finset.range (N + 1),
      Spoly.coeff n = ∑ k ∈ omegaPartition n,
        ∏ j : Fin n, a (j.1 + 1) ^ k j / ((k j).factorial : ℂ) := by
  intro Ppoly Spoly n hn
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [← coeff_subst_exp_sum_of_le a hnN]
  let Q : PowerSeries ℂ := ∑ j ∈ Finset.Icc 1 N, PowerSeries.C (a j) * PowerSeries.X ^ j
  have hPQ : (Ppoly : PowerSeries ℂ) = Q := by
    rw [show (Ppoly : PowerSeries ℂ) = Polynomial.coeToPowerSeries.ringHom
        (∑ j ∈ Finset.Icc 1 N, Polynomial.C (a j) * Polynomial.X ^ j) from rfl, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((Polynomial.C (a j) * Polynomial.X ^ j : Polynomial ℂ) : PowerSeries ℂ) = _
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  have hSQ : (Spoly : PowerSeries ℂ) =
      ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℂ)⁻¹) • Q ^ m := by
    rw [show (Spoly : PowerSeries ℂ) = Polynomial.coeToPowerSeries.ringHom
        (∑ m ∈ Finset.range (N + 1), ((m.factorial : ℂ)⁻¹) • Ppoly ^ m) from rfl, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change ((((m.factorial : ℂ)⁻¹ • Ppoly ^ m : Polynomial ℂ) : PowerSeries ℂ)) = _
    rw [Polynomial.coe_smul, Polynomial.coe_pow, hPQ]
  rw [← Polynomial.coeff_coe, hSQ, map_sum]
  have hQ0 : PowerSeries.constantCoeff Q = 0 := by
    dsimp [Q]
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1), mul_zero]
  change _ = PowerSeries.coeff n ((PowerSeries.exp ℂ).subst Q)
  rw [PowerSeries.coeff_subst_eq_sum_range _ hQ0 n]
  have hsplit : ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff n (((m.factorial : ℂ)⁻¹) • Q ^ m) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (((m.factorial : ℂ)⁻¹) • Q ^ m) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnN))]
    intro m _ hm_not
    have hnm : n < m := by rw [Finset.mem_range] at hm_not; omega
    obtain ⟨R, hR⟩ := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hQ0) m
    rw [PowerSeries.coeff_smul, smul_eq_mul, hR, PowerSeries.coeff_X_pow_mul']
    simp [show ¬ m ≤ n by omega]
  rw [hsplit]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_exp, one_div, smul_eq_mul]
  congr 1; simp

/-- Asymptotic Bell-partition expansion of `exp(∑_{j=1}^N λ^j a_j)` as `λ → 0` over `ℝ`,
with `O(λ^{N+1})` remainder. -/
theorem exp_sum_eq_sum_omegaPartition_add_isBigO (a : ℕ → ℂ) (N : ℕ) :
    (fun lam : ℝ ↦
      Complex.exp (∑ j ∈ Finset.Icc 1 N, (lam : ℂ) ^ j * a j) -
        ∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n *
          ∑ k ∈ omegaPartition n, ∏ j : Fin n, a (j.1 + 1) ^ k j / ((k j).factorial : ℂ))
    =O[nhds (0 : ℝ)] fun lam : ℝ ↦ lam ^ (N + 1) := by
  let Ppoly : Polynomial ℂ := ∑ j ∈ Finset.Icc 1 N, Polynomial.C (a j) * Polynomial.X ^ j
  let Spoly : Polynomial ℂ :=
    ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℂ)⁻¹) • Ppoly ^ m
  have hP_eval : ∀ z : ℂ, Ppoly.eval z = ∑ j ∈ Finset.Icc 1 N, z ^ j * a j := fun z ↦ by
    rw [show Ppoly.eval z = Polynomial.evalRingHom z
        (∑ j ∈ Finset.Icc 1 N, Polynomial.C (a j) * Polynomial.X ^ j) from rfl, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change Polynomial.eval z (Polynomial.C (a j) * Polynomial.X ^ j) = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hS_eval : ∀ z : ℂ,
      Spoly.eval z = ∑ m ∈ Finset.range (N + 1), (Ppoly.eval z) ^ m / (m.factorial : ℂ) :=
    fun z ↦ by
      rw [show Spoly.eval z = Polynomial.evalRingHom z
          (∑ m ∈ Finset.range (N + 1), ((m.factorial : ℂ)⁻¹) • Ppoly ^ m) from rfl, map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        change Polynomial.eval z (((m.factorial : ℂ)⁻¹) • Ppoly ^ m) = _
        rw [Polynomial.eval_smul, Polynomial.eval_pow, smul_eq_mul, div_eq_inv_mul]
  have hO1 : (fun lam : ℝ ↦ Complex.exp (Ppoly.eval (lam : ℂ)) - Spoly.eval (lam : ℂ))
      =O[nhds (0 : ℝ)] fun lam : ℝ ↦ lam ^ (N + 1) := by
    let C : ℝ := ∑ j ∈ Finset.Icc 1 N, ‖a j‖
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    let δ : ℝ := min 1 (((N + 1).succ : ℝ) / (2 * (C + 1)))
    have hδ : 0 < δ := lt_min one_pos (div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (by linarith))
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C ^ (N + 1) / ((N + 1).factorial : ℝ), ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with lam hlam
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlam
    have hlam1 : |lam| ≤ 1 := (lt_of_lt_of_le hlam (min_le_left _ _)).le
    have hP_le : ‖Ppoly.eval (lam : ℂ)‖ ≤ |lam| * C := by
      rw [hP_eval]
      calc ‖∑ j ∈ Finset.Icc 1 N, (lam : ℂ) ^ j * a j‖
          ≤ ∑ j ∈ Finset.Icc 1 N, ‖(lam : ℂ) ^ j * a j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.Icc 1 N, |lam| ^ j * ‖a j‖ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ j ∈ Finset.Icc 1 N, |lam| * ‖a j‖ := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right
              (pow_le_of_le_one (abs_nonneg lam) hlam1 (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1))
              (norm_nonneg _)
        _ = |lam| * C := by rw [← Finset.mul_sum]
    have hdiv : ‖Ppoly.eval (lam : ℂ)‖ / ((N + 1).succ : ℝ) ≤ 1 / 2 := by
      have hsucc : (0 : ℝ) < ((N + 1).succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hlam2 : |lam| ≤ ((N + 1).succ : ℝ) / (2 * (C + 1)) :=
        (lt_of_lt_of_le hlam (min_le_right _ _)).le
      have hmul : |lam| * C ≤ ((N + 1).succ : ℝ) / 2 := by
        calc |lam| * C ≤ (((N + 1).succ : ℝ) / (2 * (C + 1))) * C :=
              mul_le_mul_of_nonneg_right hlam2 hC0
          _ = ((N + 1).succ : ℝ) * (C / (2 * (C + 1))) := by ring
          _ ≤ ((N + 1).succ : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left
              ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)) hsucc.le
          _ = ((N + 1).succ : ℝ) / 2 := by ring
      exact (div_le_iff₀ hsucc).mpr (by linarith)
    rw [hS_eval]
    calc ‖Complex.exp (Ppoly.eval (lam : ℂ)) -
            ∑ m ∈ Finset.range (N + 1), Ppoly.eval (lam : ℂ) ^ m / (m.factorial : ℂ)‖
        ≤ ‖Ppoly.eval (lam : ℂ)‖ ^ (N + 1) / ((N + 1).factorial : ℝ) * 2 := Complex.exp_bound' hdiv
      _ ≤ (|lam| * C) ^ (N + 1) / ((N + 1).factorial : ℝ) * 2 := by gcongr
      _ = (2 * C ^ (N + 1) / ((N + 1).factorial : ℝ)) * ‖lam ^ (N + 1)‖ := by
          rw [mul_pow, norm_pow, Real.norm_eq_abs]; ring
  let M : ℕ := max N Spoly.natDegree
  have hS_split : ∀ z : ℂ, Spoly.eval z -
      ∑ n ∈ Finset.range (N + 1), z ^ n *
        ∑ k ∈ omegaPartition n, ∏ j : Fin n, a (j.1 + 1) ^ k j / ((k j).factorial : ℂ) =
      ∑ n ∈ Finset.Ico (N + 1) (M + 1), Spoly.coeff n * z ^ n := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right N Spoly.natDegree))]
    have hrange : Finset.range (M + 1) = Finset.range (N + 1) ∪ Finset.Ico (N + 1) (M + 1) := by
      ext n; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have hNM : N ≤ M := le_max_left N Spoly.natDegree; omega
    have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) (M + 1)) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      rw [Finset.mem_range] at hn1; rw [Finset.mem_Ico] at hn2; omega
    rw [hrange, Finset.sum_union hdisj]
    have hhead : ∑ n ∈ Finset.range (N + 1), Spoly.coeff n * z ^ n =
        ∑ n ∈ Finset.range (N + 1), z ^ n *
          ∑ k ∈ omegaPartition n, ∏ j : Fin n, a (j.1 + 1) ^ k j / ((k j).factorial : ℂ) :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [polynomial_eval_div_factorial_eq_coeff a N n hn, mul_comm]
    rw [hhead]; ring
  have hO2 : (fun lam : ℝ ↦ Spoly.eval (lam : ℂ) -
      ∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n *
        ∑ k ∈ omegaPartition n, ∏ j : Fin n, a (j.1 + 1) ^ k j / ((k j).factorial : ℂ))
      =O[nhds (0 : ℝ)] fun lam : ℝ ↦ lam ^ (N + 1) := by
    have hsum_O : (∑ n ∈ Finset.Ico (N + 1) (M + 1),
        fun lam : ℝ ↦ Spoly.coeff n * (lam : ℂ) ^ n) =O[nhds (0 : ℝ)]
        fun lam : ℝ ↦ lam ^ (N + 1) := by
      refine Asymptotics.IsBigO.sum fun n hn ↦ ?_
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖Spoly.coeff n‖, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with lam hlam
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlam
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (abs_nonneg lam) hlam.le (Finset.mem_Ico.mp hn).1) (norm_nonneg _)
    refine hsum_O.congr' (Filter.Eventually.of_forall fun lam ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    simp only [Finset.sum_apply]; exact (hS_split (lam : ℂ)).symm
  have hfun : (fun lam : ℝ ↦
      Complex.exp (∑ j ∈ Finset.Icc 1 N, (lam : ℂ) ^ j * a j) -
        ∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n *
          ∑ k ∈ omegaPartition n, ∏ j : Fin n, a (j.1 + 1) ^ k j / ((k j).factorial : ℂ)) =
      (fun lam : ℝ ↦ Complex.exp (Ppoly.eval (lam : ℂ)) - Spoly.eval (lam : ℂ)) +
        (fun lam : ℝ ↦ Spoly.eval (lam : ℂ) -
          ∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n *
            ∑ k ∈ omegaPartition n,
              ∏ j : Fin n, a (j.1 + 1) ^ k j / ((k j).factorial : ℂ)) :=
    funext fun lam ↦ by simp only [Pi.add_apply, hP_eval]; ring
  rw [hfun]
  exact hO1.add hO2

end BellPartitionAndExpansion

section DysonBootstrap

open TauCeti.Semigroups

section DysonAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Single Duhamel/Dyson integral step `(I_{U₀, V} φ)(t) = ∫₀ᵗ U₀(t - s) V(s) φ(s) ds`. -/
noncomputable def dysonStep (U₀ : StronglyContinuousSemigroup X)
    (V_int : ℝ → X →L[ℂ] X) (φ : ℝ → X) (t : ℝ) : X :=
  ∫ s in (0 : ℝ)..t, U₀.realOperator (t - s) (V_int s (φ s))

/-- Definitional unfolding of `dysonStep`. -/
theorem dysonStep_def (U₀ : StronglyContinuousSemigroup X)
    (V_int : ℝ → X →L[ℂ] X) (φ : ℝ → X) (t : ℝ) :
    dysonStep U₀ V_int φ t =
      ∫ s in (0 : ℝ)..t, U₀.realOperator (t - s) (V_int s (φ s)) :=
  (rfl)

/-- `n`-fold iterated Dyson integral operator acting on curves `φ : ℝ → X`. -/
noncomputable def dysonIter (U₀ : StronglyContinuousSemigroup X)
    (V_int : ℝ → X →L[ℂ] X) : ℕ → (ℝ → X) → ℝ → X
  | 0, φ => φ
  | n + 1, φ => dysonStep U₀ V_int (dysonIter U₀ V_int n φ)

/-- Zero-fold Dyson iterate equals the input curve. -/
@[simp]
theorem dysonIter_zero (U₀ : StronglyContinuousSemigroup X)
    (V_int : ℝ → X →L[ℂ] X) (φ : ℝ → X) :
    dysonIter U₀ V_int 0 φ = φ :=
  (rfl)

/-- Recursive `(n + 1)`-fold Dyson iterate as `dysonStep` applied to the `n`-fold iterate. -/
@[simp]
theorem dysonIter_succ (U₀ : StronglyContinuousSemigroup X)
    (V_int : ℝ → X →L[ℂ] X) (n : ℕ) (φ : ℝ → X) :
    dysonIter U₀ V_int (n + 1) φ = dysonStep U₀ V_int (dysonIter U₀ V_int n φ) :=
  (rfl)

/-- The `n`-th Dyson series term `dysonIter U₀ V_int n (fun s ↦ U₀(s) ψ₀) t` without the
`(-i λ)^n` scalar prefactor. -/
noncomputable def dysonTerm (U₀ : StronglyContinuousSemigroup X)
    (V_int : ℝ → X →L[ℂ] X) (ψ₀ : X) (n : ℕ) (t : ℝ) : X :=
  dysonIter U₀ V_int n (fun s ↦ U₀.realOperator s ψ₀) t

/-- Definitional unfolding of `dysonTerm`. -/
theorem dysonTerm_def (U₀ : StronglyContinuousSemigroup X)
    (V_int : ℝ → X →L[ℂ] X) (ψ₀ : X) (n : ℕ) (t : ℝ) :
    dysonTerm U₀ V_int ψ₀ n t = dysonIter U₀ V_int n (fun s ↦ U₀.realOperator s ψ₀) t :=
  (rfl)

/-- Zeroth Dyson term equals `U₀(t) ψ₀`. -/
@[simp]
theorem dysonTerm_zero (U₀ : StronglyContinuousSemigroup X)
    (V_int : ℝ → X →L[ℂ] X) (ψ₀ : X) (t : ℝ) :
    dysonTerm U₀ V_int ψ₀ 0 t = U₀.realOperator t ψ₀ :=
  (rfl)

/-- First-order Dyson term `∫₀ᵗ U₀(t - s) V(s) U₀(s) ψ₀ ds`. -/
theorem dysonTerm_one (U₀ : StronglyContinuousSemigroup X)
    (V_int : ℝ → X →L[ℂ] X) (ψ₀ : X) (t : ℝ) :
    dysonTerm U₀ V_int ψ₀ 1 t =
      ∫ s in (0 : ℝ)..t, U₀.realOperator (t - s) (V_int s (U₀.realOperator s ψ₀)) :=
  (rfl)

end DysonAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma dysonStep_eq_duhamel_of_nonneg (U₀ : StronglyContinuousSemigroup X)
    (V_int : ℝ → X →L[ℂ] X) (φ : ℝ → X) {t : ℝ} (ht : 0 ≤ t) :
    dysonStep U₀ V_int φ t = U₀.duhamel (fun s ↦ V_int s (φ s)) 0 t := by
  rw [U₀.duhamel_eq_add_intervalIntegral _ 0 ht, map_zero, zero_add, dysonStep_def]

/-- Continuity on `[0, ∞)` is preserved by `dysonStep` when `V_int` is continuous on `[0, ∞)`. -/
theorem dysonStep_continuousOn (U₀ : StronglyContinuousSemigroup X)
    {V_int : ℝ → X →L[ℂ] X} (hV : ContinuousOn V_int (Set.Ici 0))
    {φ : ℝ → X} (hφ : ContinuousOn φ (Set.Ici 0)) :
    ContinuousOn (dysonStep U₀ V_int φ) (Set.Ici 0) :=
  (U₀.continuousOn_duhamel (hV.clm_apply hφ) 0).congr fun _ ht ↦
    dysonStep_eq_duhamel_of_nonneg U₀ V_int φ (Set.mem_Ici.mp ht)

/-- Continuity on `[0, ∞)` is preserved by every iterate `dysonIter U₀ V_int n`. -/
theorem dysonIter_continuousOn (U₀ : StronglyContinuousSemigroup X)
    {V_int : ℝ → X →L[ℂ] X} (hV : ContinuousOn V_int (Set.Ici 0))
    (n : ℕ) {φ : ℝ → X} (hφ : ContinuousOn φ (Set.Ici 0)) :
    ContinuousOn (dysonIter U₀ V_int n φ) (Set.Ici 0) := by
  induction n with
  | zero => exact hφ
  | succ n ih => exact dysonStep_continuousOn U₀ hV ih

private lemma intervalIntegrable_dysonIntegrand (U₀ : StronglyContinuousSemigroup X)
    {V_int : ℝ → X →L[ℂ] X} (hV : ContinuousOn V_int (Set.Ici 0))
    {φ : ℝ → X} (hφ : ContinuousOn φ (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ U₀.realOperator (t - s) (V_int s (φ s)))
      MeasureTheory.volume 0 t := by
  have hcont : ContinuousOn (fun s ↦ U₀.realOperator (t - s) (V_int s (φ s))) (Set.Icc 0 t) :=
    U₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      ((hV.clm_apply hφ).mono Set.Icc_subset_Ici_self)
  rw [← Set.uIcc_of_le ht] at hcont
  exact hcont.intervalIntegrable

omit [NormedSpace ℂ X] [CompleteSpace X] in
private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → X)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hfn]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace X] in
private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → X) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self i s)
    have hs' : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hfn, intervalIntegral.integral_add hi' (intervalIntegrable_finset_sum s f a b hs'),
      ih hs', Finset.sum_insert hi]

/-- Second-order Dyson term expressed as the explicit double nested integral
`∫₀ᵗ ∫₀^{s₁} U₀(t - s₁) V(s₁) U₀(s₁ - s₂) V(s₂) U₀(s₂) ψ₀ ds₂ ds₁`. -/
theorem dysonTerm_two_eq (U₀ : StronglyContinuousSemigroup X)
    {V_int : ℝ → X →L[ℂ] X} (hV : ContinuousOn V_int (Set.Ici 0))
    (ψ₀ : X) {t : ℝ} (ht : 0 ≤ t) :
    dysonTerm U₀ V_int ψ₀ 2 t =
      ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..s₁,
        U₀.realOperator (t - s₁)
          (V_int s₁ (U₀.realOperator (s₁ - s₂) (V_int s₂ (U₀.realOperator s₂ ψ₀)))) := by
  rw [dysonTerm_def, dysonIter_succ, dysonIter_succ, dysonIter_zero, dysonStep_def]
  refine intervalIntegral.integral_congr fun s₁ hs₁ ↦ ?_
  have hs₁0 : 0 ≤ s₁ := (Set.uIcc_of_le ht ▸ hs₁).1
  let L : X →L[ℝ] X := (U₀.realOperator (t - s₁)).comp ((V_int s₁).restrictScalars ℝ)
  have hint := intervalIntegrable_dysonIntegrand U₀ hV (U₀.realOperator_continuousOn_Ici ψ₀) hs₁0
  simpa [L, dysonStep_def] using (L.intervalIntegral_comp_comm hint).symm

/-- `N`-step Dyson/Neumann bootstrap expansion of the Duhamel integral equation
`ψ(t) = U₀(t) ψ₀ - i λ ∫₀ᵗ U₀(t - s) V_int(s) ψ(s) ds`. -/
theorem dyson_bootstrap_eq (U₀ : StronglyContinuousSemigroup X)
    (hU₀_smul : ∀ t (c : ℂ) (x : X), U₀.realOperator t (c • x) = c • U₀.realOperator t x)
    {V_int : ℝ → X →L[ℂ] X} (hV : ContinuousOn V_int (Set.Ici 0))
    (lam : ℝ) (ψ₀ : X) {ψ : ℝ → X} (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_duhamel : ∀ t : ℝ, 0 ≤ t →
      ψ t = U₀.duhamel (fun s ↦ (-Complex.I * (lam : ℂ)) • V_int s (ψ s)) ψ₀ t)
    (N : ℕ) :
    ∀ t : ℝ, 0 ≤ t →
      ψ t = U₀.realOperator t ψ₀ +
        ∑ n ∈ Finset.Icc 1 N,
          (-Complex.I * (lam : ℂ)) ^ n • dysonTerm U₀ V_int ψ₀ n t +
        (-Complex.I * (lam : ℂ)) ^ (N + 1) • dysonIter U₀ V_int (N + 1) ψ t := by
  let c : ℂ := -Complex.I * (lam : ℂ)
  have hstep_base : ∀ t : ℝ, 0 ≤ t → ψ t = U₀.realOperator t ψ₀ + c • dysonStep U₀ V_int ψ t := by
    intro t ht
    rw [hψ_duhamel t ht, U₀.duhamel_eq_add_intervalIntegral _ ψ₀ ht, dysonStep_def]
    congr 1
    have hsmul : (fun s ↦ U₀.realOperator (t - s) (c • V_int s (ψ s))) =
        fun s ↦ c • U₀.realOperator (t - s) (V_int s (ψ s)) :=
      funext fun s ↦ hU₀_smul (t - s) c (V_int s (ψ s))
    change ∫ s in (0 : ℝ)..t, U₀.realOperator (t - s) (c • V_int s (ψ s)) = _
    rw [hsmul, intervalIntegral.integral_smul]
  induction N with
  | zero => intro t ht; simpa [c] using hstep_base t ht
  | succ N ih =>
    intro t ht
    have hψ_expand : ∀ s ∈ Set.uIcc 0 t, ψ s = U₀.realOperator s ψ₀ +
        ∑ n ∈ Finset.Icc 1 N, c ^ n • dysonTerm U₀ V_int ψ₀ n s +
        c ^ (N + 1) • dysonIter U₀ V_int (N + 1) ψ s :=
      fun s hs ↦ ih s (Set.uIcc_of_le ht ▸ hs).1
    have hdstep : dysonStep U₀ V_int ψ t = dysonTerm U₀ V_int ψ₀ 1 t +
        ∑ n ∈ Finset.Icc 1 N, c ^ n • dysonTerm U₀ V_int ψ₀ (n + 1) t +
        c ^ (N + 1) • dysonIter U₀ V_int (N + 2) ψ t := by
      rw [dysonStep_def]
      have hcongr : ∫ s in (0 : ℝ)..t, U₀.realOperator (t - s) (V_int s (ψ s)) =
          ∫ s in (0 : ℝ)..t,
            (U₀.realOperator (t - s) (V_int s (U₀.realOperator s ψ₀)) +
              (∑ n ∈ Finset.Icc 1 N, c ^ n • U₀.realOperator (t - s)
                (V_int s (dysonTerm U₀ V_int ψ₀ n s))) +
              c ^ (N + 1) • U₀.realOperator (t - s)
                (V_int s (dysonIter U₀ V_int (N + 1) ψ s))) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [hψ_expand s hs, ContinuousLinearMap.map_add, ContinuousLinearMap.map_add,
          ContinuousLinearMap.map_add, ContinuousLinearMap.map_add,
          map_sum, map_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [map_smul, hU₀_smul]
        · rw [map_smul, hU₀_smul]
      rw [hcongr]
      have hi0 := intervalIntegrable_dysonIntegrand U₀ hV (U₀.realOperator_continuousOn_Ici ψ₀) ht
      have hin : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable
          (fun s ↦ c ^ n • U₀.realOperator (t - s) (V_int s (dysonTerm U₀ V_int ψ₀ n s)))
          MeasureTheory.volume 0 t := fun n _ ↦
        (intervalIntegrable_dysonIntegrand U₀ hV
          (dysonIter_continuousOn U₀ hV n (U₀.realOperator_continuousOn_Ici ψ₀)) ht).smul (c ^ n)
      have hisum := intervalIntegrable_finset_sum (Finset.Icc 1 N) _ 0 t hin
      have hirem : IntervalIntegrable
          (fun s ↦ c ^ (N + 1) • U₀.realOperator (t - s)
            (V_int s (dysonIter U₀ V_int (N + 1) ψ s)))
          MeasureTheory.volume 0 t :=
        (intervalIntegrable_dysonIntegrand U₀ hV
          (dysonIter_continuousOn U₀ hV (N + 1) hψ_cont) ht).smul (c ^ (N + 1))
      rw [intervalIntegral.integral_add (hi0.add hisum) hirem,
        intervalIntegral.integral_add hi0 hisum,
        intervalIntegral_finset_sum (Finset.Icc 1 N) _ 0 t hin]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun n _ ↦ by rw [intervalIntegral.integral_smul]; rfl
      · rw [intervalIntegral.integral_smul]; rfl
    rw [hstep_base t ht, hdstep, smul_add, smul_add, Finset.smul_sum]
    have hshift : ∑ n ∈ Finset.Icc 1 N, c • (c ^ n • dysonTerm U₀ V_int ψ₀ (n + 1) t) =
        ∑ n ∈ Finset.Icc 2 (N + 1), c ^ n • dysonTerm U₀ V_int ψ₀ n t := by
      refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
      · intro n₁ _ n₂ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; rw [smul_smul, pow_succ']
    have hIcc : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hshift, hIcc, Finset.sum_insert (by simp), pow_one, smul_smul, ← pow_succ']
    dsimp only [c]
    abel

/-- First-order TDLPT-Dyson identity: the Duhamel solution `Φ₁` of the gauge-rotated generator
yields `exp(-i E₀ t) • e⁻¹(Φ₁(t)) = -i • dysonTerm U₀ V_int ψ₀ 1 t`. -/
theorem tdlpt_eq_dyson_order_one {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y]
    (U₀ U_shifted : StronglyContinuousSemigroup X)
    (e : X ≃L[ℂ] Y) (V_int : ℝ → X →L[ℂ] X) (ψ₀ : X) (Q₁ : ℝ → Y) (E₀ : ℝ)
    (h_shifted : ∀ r : ℝ, 0 ≤ r → ∀ v : X,
      U_shifted.realOperator r v =
        Complex.exp (Complex.I * (E₀ : ℂ) * (r : ℂ)) • U₀.realOperator r v)
    (h_eigen : ∀ t : ℝ, 0 ≤ t →
      U₀.realOperator t ψ₀ = Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • ψ₀)
    (hU₀_smul : ∀ t (c : ℂ) (x : X), U₀.realOperator t (c • x) = c • U₀.realOperator t x)
    (hV : ContinuousOn V_int (Set.Ici 0))
    (hQ₁ : ∀ s : ℝ, 0 ≤ s → e.symm (Q₁ s) = V_int s ψ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let Φ₁ : ℝ → Y :=
      (U_shifted.similar (e.restrictScalars' ℝ)).duhamel (fun s ↦ (-Complex.I) • Q₁ s) 0
    Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • e.symm (Φ₁ t) =
      (-Complex.I) • dysonTerm U₀ V_int ψ₀ 1 t := by
  intro Φ₁
  let L_sg := U_shifted.similar (e.restrictScalars' ℝ)
  have hQ₁_cont : ContinuousOn (fun s ↦ (-Complex.I) • Q₁ s) (Set.Ici 0) := by
    have heQ : ContinuousOn (fun s ↦ e (V_int s ψ₀)) (Set.Ici 0) :=
      e.continuous.comp_continuousOn (hV.clm_apply continuousOn_const)
    have hsm : ContinuousOn (fun s ↦ (-Complex.I) • e (V_int s ψ₀)) (Set.Ici 0) :=
      (continuousOn_const (c := (-Complex.I : ℂ))).smul heQ
    exact hsm.congr fun s hs ↦ by
      dsimp only; rw [← hQ₁ s (Set.mem_Ici.mp hs), e.apply_symm_apply]
  have hΦ₁_int : IntervalIntegrable
      (fun s ↦ L_sg.realOperator (t - s) ((-Complex.I) • Q₁ s)) MeasureTheory.volume 0 t := by
    have hcont : ContinuousOn (fun s ↦ L_sg.realOperator (t - s) ((-Complex.I) • Q₁ s))
        (Set.Icc 0 t) :=
      L_sg.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (hQ₁_cont.mono Set.Icc_subset_Ici_self)
    rw [← Set.uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hΦ₁_eq : Φ₁ t = ∫ s in (0 : ℝ)..t, L_sg.realOperator (t - s) ((-Complex.I) • Q₁ s) := by
    dsimp [Φ₁]; rw [L_sg.duhamel_eq_add_intervalIntegral _ 0 ht, map_zero, zero_add]
  rw [hΦ₁_eq]
  let E_symm : Y →L[ℝ] X := (e.symm : Y →L[ℂ] X).restrictScalars ℝ
  have hcomm : e.symm (∫ s in (0 : ℝ)..t, L_sg.realOperator (t - s) ((-Complex.I) • Q₁ s)) =
      ∫ s in (0 : ℝ)..t, e.symm (L_sg.realOperator (t - s) ((-Complex.I) • Q₁ s)) :=
    (E_symm.intervalIntegral_comp_comm hΦ₁_int).symm
  rw [hcomm, ← intervalIntegral.integral_smul, dysonTerm_one, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs0 : 0 ≤ s := (Set.uIcc_of_le ht ▸ hs).1
  have hst0 : 0 ≤ t - s := sub_nonneg.mpr (Set.uIcc_of_le ht ▸ hs).2
  have hL_apply : e.symm (L_sg.realOperator (t - s) ((-Complex.I) • Q₁ s)) =
      U_shifted.realOperator (t - s) (e.symm ((-Complex.I) • Q₁ s)) := by
    dsimp [L_sg]
    rw [U_shifted.similar_realOperator_apply (e.restrictScalars' ℝ) (t - s) ((-Complex.I) • Q₁ s),
      ContinuousLinearEquiv.coe_restrictScalars',
      ContinuousLinearEquiv.coe_restrictScalars'_symm, e.symm_apply_apply]
  rw [hL_apply, map_smul, hQ₁ s hs0, h_shifted (t - s) hst0,
    hU₀_smul (t - s) (-Complex.I) (V_int s ψ₀), h_eigen s hs0, map_smul, hU₀_smul,
    smul_smul, smul_smul, smul_smul]
  congr 1
  have hexp : Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (E₀ : ℂ) * ((t - s : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (E₀ : ℂ) * (s : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (E₀ : ℂ) * ((t - s : ℝ) : ℂ)) * (-Complex.I)
      = (-Complex.I) * (Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (E₀ : ℂ) * ((t - s : ℝ) : ℂ))) := by ring
    _ = (-Complex.I) * Complex.exp (-Complex.I * (E₀ : ℂ) * (s : ℂ)) := by rw [hexp]

end DysonBootstrap

end Papers.arxiv_2604_14812
