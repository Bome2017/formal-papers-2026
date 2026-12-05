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

public import Papers.arxiv_2605_26939.SymmetryReduction
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Hybrid Ermakov--Ray--Reid / Painlevé II Reduced ODE System

This module formalizes under standard Lean axioms the reduced third-order ordinary differential
system arising from the similarity reduction of the extended two-component coupled mKdV system,
its first integration to the coupled second-order hybrid Ermakov--Ray--Reid / Painlevé II system,
full bidirectional PDE--ODE equivalence on the open similarity cone, the explicit counterexample to
the printed intermediate leading term in `\eqref{2.5}`, and the concluding temporal-modulation
specialization.

## Main declarations

* `Papers.arxiv_2605_26939.reducedThirdOrderGenResidual`,
  `Papers.arxiv_2605_26939.reducedThirdOrderFirstResidual`,
  `Papers.arxiv_2605_26939.reducedThirdOrderSecondResidual`: reduced third-order ODE residuals
  and exact PDE-to-ODE factorization at `(m, n, μ) = (-1 / 3, 1 / 3, -2)`.
* `Papers.arxiv_2605_26939.printedEq25Residual`,
  `Papers.arxiv_2605_26939.printedEq25Residual_sub_reducedThirdOrderGenResidual`,
  `Papers.arxiv_2605_26939.exists_solution_printedEq25Residual_ne_zero`: comparison with the
  printed leading third-derivative term and concrete smooth nonvanishing polynomial/rational
  solution counterexample on `{(t, x) | 0 < t + a ∧ 0 < x}`.
* `Papers.arxiv_2605_26939.errPainleveFirstLHS`,
  `Papers.arxiv_2605_26939.errPainleveSecondLHS`,
  `Papers.arxiv_2605_26939.IsERRPainleveIISolutionOn`,
  `Papers.arxiv_2605_26939.exists_isERRPainleveIISolutionOn_of_reducedThirdOrder`,
  `Papers.arxiv_2605_26939.IsERRPainleveIISolutionOn.isCoupledMKdVSolutionOn`,
  `Papers.arxiv_2605_26939.isCoupledMKdVSolutionOn_similarityAnsatz_iff`: hybrid
  Ermakov--Ray--Reid / Painlevé II second-order ODE system, integration on preconnected open sets,
  lifting to the coupled mKdV PDE on the similarity cone, and full bidirectional PDE-ODE
  equivalence.
* `Papers.arxiv_2605_26939.temporalModulationCoupling`,
  `Papers.arxiv_2605_26939.temporalModulationInverseCoupling`: algebraic simplifications for the
  temporal-modulation linear coupling `r ↦ -(1 / 3) * r` (yielding decoupled `-1 / (3 * u^3)` and
  `-1 / (3 * v^3)` de Broglie--Bohm potentials) and the reciprocal reading `r ↦ -(1 / 3) * r⁻¹`.

## Source correspondence

`Roger_Briozzo_2026.tex` (lines 136--159 and 253--254):
* Reduced third-order ODEs `\eqref{2.5}`--`\eqref{2.7}`: `reducedThirdOrderGenResidual`,
  `reducedThirdOrderFirstResidual`, `reducedThirdOrderSecondResidual`, `printedEq25Residual`,
  `mkdvCoupledFirstResidual_matched_similarityAnsatz`,
  `mkdvCoupledSecondResidual_matched_similarityAnsatz`.
* Integrated hybrid Ermakov--Ray--Reid / Painlevé II system `\eqref{2.8}`--`\eqref{2.9}`:
  `errPainleveFirstLHS`, `errPainleveSecondLHS`, `IsERRPainleveIISolutionOn`,
  `exists_isERRPainleveIISolutionOn_of_reducedThirdOrder`,
  `IsERRPainleveIISolutionOn.isCoupledMKdVSolutionOn`,
  `isCoupledMKdVSolutionOn_similarityAnsatz_iff`.
* Concluding temporal-modulation specialization (Section 3, lines 253--254):
  `temporalModulationCoupling`, `coupledFluxFirst_temporalModulationCoupling`,
  `coupledFluxSecond_temporalModulationCoupling`, `errPainleveFirstLHS_temporalModulationCoupling`,
  `errPainleveSecondLHS_temporalModulationCoupling`, `temporalModulationInverseCoupling`,
  `coupledFluxSecond_temporalModulationInverseCoupling`.

## Formalization Notes

* In `\eqref{2.5}` (`Roger_Briozzo_2026.tex`, line 139), the leading third-derivative term obtained
  from `\eqref{2.4}` (line 132) is printed as `\Psi'''` rather than `\Phi'''` (which is silently
  restored in `\eqref{2.6}` on line 144). `reducedThirdOrderGenResidual` formalizes the repaired
  general-`(m, n)` expression with `Φ'''`, while `printedEq25Residual`,
  `printedEq25Residual_sub_reducedThirdOrderGenResidual`, and
  `exists_solution_printedEq25Residual_ne_zero` exhibit an exact smooth nonvanishing solution of
  `\eqref{2.1}` via `\eqref{2.2}`--`\eqref{2.3}` and `\eqref{2.8}`--`\eqref{2.9}` (`α_I = α_II = 0`)
  for which the printed expression evaluates to `6 ≠ 0` at every `ξ > 0`.
-/

@[expose] public section

noncomputable section

open Real Set
open scoped Topology ContDiff

namespace Papers.arxiv_2605_26939

/-! ### Reduced third-order ODEs and exact PDE-to-ODE factorization -/

/-- General-`(m, n)` third-order ODE residual obtained after factoring out the matched power of
`t + a` in the first similarity reduction equation (using `Φ'''` as the leading derivative). -/
def reducedThirdOrderGenResidual (α lam m n : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 3 Φ ξ + (m + n) * Φ ξ - n * deriv (fun ζ ↦ ζ * Φ ζ) ξ +
    α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) ξ +
    lam * deriv (coupledFluxFirst S Φ Ψ) ξ

/-- Explicit formula for `reducedThirdOrderGenResidual`. -/
theorem reducedThirdOrderGenResidual_def (α lam m n : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    reducedThirdOrderGenResidual α lam m n S Φ Ψ ξ =
      iteratedDeriv 3 Φ ξ + (m + n) * Φ ξ - n * deriv (fun ζ ↦ ζ * Φ ζ) ξ +
        α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) ξ +
        lam * deriv (coupledFluxFirst S Φ Ψ) ξ :=
  rfl

/-- Pointwise evaluation of `reducedThirdOrderGenResidual`. -/
@[simp, grind =]
theorem reducedThirdOrderGenResidual_apply (α lam m n : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    reducedThirdOrderGenResidual α lam m n S Φ Ψ ξ =
      iteratedDeriv 3 Φ ξ + (m + n) * Φ ξ - n * deriv (fun ζ ↦ ζ * Φ ζ) ξ +
        α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) ξ +
        lam * deriv (coupledFluxFirst S Φ Ψ) ξ :=
  rfl

/-- Product-rule expansion showing `m * Φ ξ - n * ξ * Φ' ξ = (m + n) * Φ ξ - n * (ξ * Φ)' ξ`
whenever `Φ` is differentiable at `ξ`. -/
theorem similarity_linear_terms_eq {m n : ℝ} {Φ : ℝ → ℝ} {ξ : ℝ}
    (hΦ : DifferentiableAt ℝ Φ ξ) :
    m * Φ ξ - n * ξ * deriv Φ ξ = (m + n) * Φ ξ - n * deriv (fun ζ ↦ ζ * Φ ζ) ξ := by
  have hprod : HasDerivAt (fun ζ ↦ ζ * Φ ζ) (1 * Φ ξ + ξ * deriv Φ ξ) ξ :=
    (hasDerivAt_id ξ).mul hΦ.hasDerivAt
  rw [hprod.deriv]
  ring

/-- Third-order reduced ODE residual for the first component at the matched scaling exponents
`(m, n, μ) = (-1 / 3, 1 / 3, -2)`. -/
def reducedThirdOrderFirstResidual (α lam : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 3 Φ ξ - (1 / 3 : ℝ) * deriv (fun ζ ↦ ζ * Φ ζ) ξ +
    α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) ξ +
    lam * deriv (coupledFluxFirst S Φ Ψ) ξ

/-- Explicit formula for `reducedThirdOrderFirstResidual`. -/
theorem reducedThirdOrderFirstResidual_def (α lam : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    reducedThirdOrderFirstResidual α lam S Φ Ψ ξ =
      iteratedDeriv 3 Φ ξ - (1 / 3 : ℝ) * deriv (fun ζ ↦ ζ * Φ ζ) ξ +
        α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) ξ +
        lam * deriv (coupledFluxFirst S Φ Ψ) ξ :=
  rfl

/-- Pointwise evaluation of `reducedThirdOrderFirstResidual`. -/
@[simp, grind =]
theorem reducedThirdOrderFirstResidual_apply (α lam : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    reducedThirdOrderFirstResidual α lam S Φ Ψ ξ =
      iteratedDeriv 3 Φ ξ - (1 / 3 : ℝ) * deriv (fun ζ ↦ ζ * Φ ζ) ξ +
        α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) ξ +
        lam * deriv (coupledFluxFirst S Φ Ψ) ξ :=
  rfl

/-- Specialization of `reducedThirdOrderGenResidual` at `m = -1 / 3`, `n = 1 / 3` equals
`reducedThirdOrderFirstResidual`. -/
theorem reducedThirdOrderGenResidual_matched (α lam : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    reducedThirdOrderGenResidual α lam (-1 / 3 : ℝ) (1 / 3 : ℝ) S Φ Ψ ξ =
      reducedThirdOrderFirstResidual α lam S Φ Ψ ξ := by
  simp only [reducedThirdOrderGenResidual_apply, reducedThirdOrderFirstResidual_apply]
  norm_num

/-- Third-order reduced ODE residual for the second component at the matched scaling exponents
`(m, n, μ) = (-1 / 3, 1 / 3, -2)`. -/
def reducedThirdOrderSecondResidual (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 3 Ψ ξ - (1 / 3 : ℝ) * deriv (fun ζ ↦ ζ * Ψ ζ) ξ +
    α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Ψ ζ) ξ +
    lam * deriv (coupledFluxSecond T Φ Ψ) ξ

/-- Explicit formula for `reducedThirdOrderSecondResidual`. -/
theorem reducedThirdOrderSecondResidual_def (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    reducedThirdOrderSecondResidual α lam T Φ Ψ ξ =
      iteratedDeriv 3 Ψ ξ - (1 / 3 : ℝ) * deriv (fun ζ ↦ ζ * Ψ ζ) ξ +
        α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Ψ ζ) ξ +
        lam * deriv (coupledFluxSecond T Φ Ψ) ξ :=
  rfl

/-- Pointwise evaluation of `reducedThirdOrderSecondResidual`. -/
@[simp, grind =]
theorem reducedThirdOrderSecondResidual_apply (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    reducedThirdOrderSecondResidual α lam T Φ Ψ ξ =
      iteratedDeriv 3 Ψ ξ - (1 / 3 : ℝ) * deriv (fun ζ ↦ ζ * Ψ ζ) ξ +
        α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Ψ ζ) ξ +
        lam * deriv (coupledFluxSecond T Φ Ψ) ξ :=
  rfl

/-- Symmetry expressing `reducedThirdOrderSecondResidual` as `reducedThirdOrderFirstResidual` with
`Φ` and `Ψ` swapped. -/
theorem reducedThirdOrderSecondResidual_eq_first_swap (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ)
    (ξ : ℝ) :
    reducedThirdOrderSecondResidual α lam T Φ Ψ ξ =
      reducedThirdOrderFirstResidual α lam T Ψ Φ ξ := by
  simp only [reducedThirdOrderSecondResidual_apply, reducedThirdOrderFirstResidual_apply,
    coupledFluxSecond_eq_coupledFluxFirst_swap]
  congr 1
  congr 1
  have hfun : (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Ψ ζ) =
      (fun ζ ↦ ((Ψ ζ) ^ 2 + (Φ ζ) ^ 2) * Ψ ζ) := by
    ext ζ
    ring
  rw [hfun]

/-- Exact factorization of the first coupled mKdV residual at the matched scaling exponents
`(m, n, μ) = (-1 / 3, 1 / 3, -2)`:
`R_1(u, v)(t, x) = (t + a)^(-4 / 3) * R_ODE,1(Φ, Ψ)(ξ)`. -/
theorem mkdvCoupledFirstResidual_matched_similarityAnsatz {α lam a : ℝ} {S : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {t x : ℝ} (ht : 0 < t + a)
    (hΦ : ContDiffAt ℝ 3 Φ (similarityVar a (1 / 3 : ℝ) t x))
    (hΨ : ContDiffAt ℝ 3 Ψ (similarityVar a (1 / 3 : ℝ) t x))
    (hΦ_ne : Φ (similarityVar a (1 / 3 : ℝ) t x) ≠ 0)
    (hΨ_ne : Ψ (similarityVar a (1 / 3 : ℝ) t x) ≠ 0)
    (hS : DifferentiableAt ℝ S
      (Ψ (similarityVar a (1 / 3 : ℝ) t x) / Φ (similarityVar a (1 / 3 : ℝ) t x))) :
    mkdvCoupledFirstResidual α lam a (-2 : ℝ) S
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t x =
      (t + a) ^ (-4 / 3 : ℝ) *
        reducedThirdOrderFirstResidual α lam S Φ Ψ (similarityVar a (1 / 3 : ℝ) t x) := by
  have hΦ1 : DifferentiableAt ℝ Φ (similarityVar a (1 / 3 : ℝ) t x) :=
    hΦ.differentiableAt (by simp)
  rw [mkdvCoupledFirstResidual_similarityAnsatz_of_ne_zero ht hΦ hΨ hΦ_ne hΨ_ne hS]
  have h1 : (-1 / 3 : ℝ) - 1 = -4 / 3 := by norm_num
  have h2 : (-1 / 3 : ℝ) - 3 * (1 / 3 : ℝ) = -4 / 3 := by norm_num
  have h3 : 3 * (-1 / 3 : ℝ) - (1 / 3 : ℝ) = -4 / 3 := by norm_num
  have h4 : (-2 : ℝ) - 3 * (-1 / 3 : ℝ) - (1 / 3 : ℝ) = -4 / 3 := by norm_num
  rw [h1, h2, h3, h4]
  have hlin := similarity_linear_terms_eq (m := (-1 / 3 : ℝ)) (n := (1 / 3 : ℝ)) hΦ1
  have hlin' : -(1 / 3 : ℝ) * Φ (similarityVar a (1 / 3 : ℝ) t x) -
      (1 / 3 : ℝ) * similarityVar a (1 / 3 : ℝ) t x *
        deriv Φ (similarityVar a (1 / 3 : ℝ) t x) =
      -(1 / 3 : ℝ) * deriv (fun ζ ↦ ζ * Φ ζ) (similarityVar a (1 / 3 : ℝ) t x) := by
    nlinarith
  rw [reducedThirdOrderFirstResidual_apply]
  calc
    (-1 / 3 : ℝ) * (t + a) ^ (-4 / 3 : ℝ) * Φ (similarityVar a (1 / 3 : ℝ) t x) -
        (1 / 3 : ℝ) * similarityVar a (1 / 3 : ℝ) t x * (t + a) ^ (-4 / 3 : ℝ) *
          deriv Φ (similarityVar a (1 / 3 : ℝ) t x) +
        (t + a) ^ (-4 / 3 : ℝ) * iteratedDeriv 3 Φ (similarityVar a (1 / 3 : ℝ) t x) +
        α * (t + a) ^ (-4 / 3 : ℝ) *
          deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) (similarityVar a (1 / 3 : ℝ) t x) +
        lam * (t + a) ^ (-4 / 3 : ℝ) *
          deriv (coupledFluxFirst S Φ Ψ) (similarityVar a (1 / 3 : ℝ) t x) =
      (t + a) ^ (-4 / 3 : ℝ) *
        (iteratedDeriv 3 Φ (similarityVar a (1 / 3 : ℝ) t x) +
          (-(1 / 3 : ℝ) * Φ (similarityVar a (1 / 3 : ℝ) t x) -
            (1 / 3 : ℝ) * similarityVar a (1 / 3 : ℝ) t x *
              deriv Φ (similarityVar a (1 / 3 : ℝ) t x)) +
          α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) (similarityVar a (1 / 3 : ℝ) t x) +
          lam * deriv (coupledFluxFirst S Φ Ψ) (similarityVar a (1 / 3 : ℝ) t x)) := by ring
    _ = (t + a) ^ (-4 / 3 : ℝ) *
        (iteratedDeriv 3 Φ (similarityVar a (1 / 3 : ℝ) t x) -
          (1 / 3 : ℝ) * deriv (fun ζ ↦ ζ * Φ ζ) (similarityVar a (1 / 3 : ℝ) t x) +
          α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) (similarityVar a (1 / 3 : ℝ) t x) +
          lam * deriv (coupledFluxFirst S Φ Ψ) (similarityVar a (1 / 3 : ℝ) t x)) := by
      rw [hlin']
      ring

/-- Exact factorization of the second coupled mKdV residual at the matched scaling exponents
`(m, n, μ) = (-1 / 3, 1 / 3, -2)`:
`R_2(u, v)(t, x) = (t + a)^(-4 / 3) * R_ODE,2(Φ, Ψ)(ξ)`. -/
theorem mkdvCoupledSecondResidual_matched_similarityAnsatz {α lam a : ℝ} {T : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {t x : ℝ} (ht : 0 < t + a)
    (hΦ : ContDiffAt ℝ 3 Φ (similarityVar a (1 / 3 : ℝ) t x))
    (hΨ : ContDiffAt ℝ 3 Ψ (similarityVar a (1 / 3 : ℝ) t x))
    (hΦ_ne : Φ (similarityVar a (1 / 3 : ℝ) t x) ≠ 0)
    (hΨ_ne : Ψ (similarityVar a (1 / 3 : ℝ) t x) ≠ 0)
    (hT : DifferentiableAt ℝ T
      (Φ (similarityVar a (1 / 3 : ℝ) t x) / Ψ (similarityVar a (1 / 3 : ℝ) t x))) :
    mkdvCoupledSecondResidual α lam a (-2 : ℝ) T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) t x =
      (t + a) ^ (-4 / 3 : ℝ) *
        reducedThirdOrderSecondResidual α lam T Φ Ψ (similarityVar a (1 / 3 : ℝ) t x) := by
  rw [mkdvCoupledSecondResidual_eq_first_swap,
    mkdvCoupledFirstResidual_matched_similarityAnsatz ht hΨ hΦ hΨ_ne hΦ_ne hT,
    reducedThirdOrderSecondResidual_eq_first_swap]

/-! ### Printed intermediate third-order expression -/

/-- Expression matching the printed intermediate general-`(m, n)` third-order equation in the
source, where the leading third-derivative term appears as `Ψ'''` rather than `Φ'''`. -/
def printedEq25Residual (α lam m n : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 3 Ψ ξ + (m + n) * Φ ξ - n * deriv (fun ζ ↦ ζ * Φ ζ) ξ +
    α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) ξ +
    lam * deriv (coupledFluxFirst S Φ Ψ) ξ

/-- Explicit formula for `printedEq25Residual`. -/
theorem printedEq25Residual_def (α lam m n : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    printedEq25Residual α lam m n S Φ Ψ ξ =
      iteratedDeriv 3 Ψ ξ + (m + n) * Φ ξ - n * deriv (fun ζ ↦ ζ * Φ ζ) ξ +
        α * deriv (fun ζ ↦ ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) ξ +
        lam * deriv (coupledFluxFirst S Φ Ψ) ξ :=
  rfl

/-- Exact difference between `printedEq25Residual` and the repaired `reducedThirdOrderGenResidual`:
`Ψ'''(ξ) - Φ'''(ξ)`. -/
theorem printedEq25Residual_sub_reducedThirdOrderGenResidual (α lam m n : ℝ) (S : ℝ → ℝ)
    (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    printedEq25Residual α lam m n S Φ Ψ ξ - reducedThirdOrderGenResidual α lam m n S Φ Ψ ξ =
      iteratedDeriv 3 Ψ ξ - iteratedDeriv 3 Φ ξ := by
  simp only [printedEq25Residual_def, reducedThirdOrderGenResidual_apply]
  ring

/-! ### First integrals: Hybrid Ermakov--Ray--Reid / Painlevé II system -/

/-- Left-hand side of the first integrated second-order hybrid Ermakov--Ray--Reid / Painlevé II
equation:
`Φ''(ξ) - (1 / 3) ξ Φ(ξ) + α (Φ(ξ)^2 + Ψ(ξ)^2) Φ(ξ) + lam S(Ψ(ξ) / Φ(ξ)) / (Φ(ξ)^2 Ψ(ξ))`. -/
def errPainleveFirstLHS (α lam : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 2 Φ ξ - (1 / 3 : ℝ) * ξ * Φ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Φ ξ +
    lam * coupledFluxFirst S Φ Ψ ξ

/-- Explicit formula for `errPainleveFirstLHS`. -/
theorem errPainleveFirstLHS_def (α lam : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) :
    errPainleveFirstLHS α lam S Φ Ψ = fun ξ ↦
      iteratedDeriv 2 Φ ξ - (1 / 3 : ℝ) * ξ * Φ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Φ ξ +
        lam * coupledFluxFirst S Φ Ψ ξ :=
  rfl

/-- Pointwise evaluation of `errPainleveFirstLHS`. -/
@[simp, grind =]
theorem errPainleveFirstLHS_apply (α lam : ℝ) (S : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    errPainleveFirstLHS α lam S Φ Ψ ξ =
      iteratedDeriv 2 Φ ξ - (1 / 3 : ℝ) * ξ * Φ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Φ ξ +
        lam * coupledFluxFirst S Φ Ψ ξ :=
  rfl

/-- Left-hand side of the second integrated second-order hybrid Ermakov--Ray--Reid / Painlevé II
equation:
`Ψ''(ξ) - (1 / 3) ξ Ψ(ξ) + α (Φ(ξ)^2 + Ψ(ξ)^2) Ψ(ξ) + lam T(Φ(ξ) / Ψ(ξ)) / (Ψ(ξ)^2 Φ(ξ))`. -/
def errPainleveSecondLHS (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 2 Ψ ξ - (1 / 3 : ℝ) * ξ * Ψ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Ψ ξ +
    lam * coupledFluxSecond T Φ Ψ ξ

/-- Explicit formula for `errPainleveSecondLHS`. -/
theorem errPainleveSecondLHS_def (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) :
    errPainleveSecondLHS α lam T Φ Ψ = fun ξ ↦
      iteratedDeriv 2 Ψ ξ - (1 / 3 : ℝ) * ξ * Ψ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Ψ ξ +
        lam * coupledFluxSecond T Φ Ψ ξ :=
  rfl

/-- Pointwise evaluation of `errPainleveSecondLHS`. -/
@[simp, grind =]
theorem errPainleveSecondLHS_apply (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    errPainleveSecondLHS α lam T Φ Ψ ξ =
      iteratedDeriv 2 Ψ ξ - (1 / 3 : ℝ) * ξ * Ψ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Ψ ξ +
        lam * coupledFluxSecond T Φ Ψ ξ :=
  rfl

/-- Symmetry expressing `errPainleveSecondLHS` as `errPainleveFirstLHS` with `Φ` and `Ψ`
swapped. -/
theorem errPainleveSecondLHS_eq_first_swap (α lam : ℝ) (T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (ξ : ℝ) :
    errPainleveSecondLHS α lam T Φ Ψ ξ = errPainleveFirstLHS α lam T Ψ Φ ξ := by
  simp only [errPainleveSecondLHS_apply, errPainleveFirstLHS_apply,
    coupledFluxSecond_eq_coupledFluxFirst_swap]
  ring

/-- Solution predicate for the coupled second-order hybrid Ermakov--Ray--Reid / Painlevé II system
on an open domain `U ⊆ ℝ` with integration constants `(αI, αII)`. -/
def IsERRPainleveIISolutionOn (α lam αI αII : ℝ) (S T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ) (U : Set ℝ) :
    Prop :=
  IsOpen U ∧
    ContDiffOn ℝ 2 Φ U ∧
    ContDiffOn ℝ 2 Ψ U ∧
    (∀ ξ ∈ U, Φ ξ ≠ 0 ∧ Ψ ξ ≠ 0) ∧
    (∀ ξ ∈ U, errPainleveFirstLHS α lam S Φ Ψ ξ = αI ∧ errPainleveSecondLHS α lam T Φ Ψ ξ = αII)

/-- Explicit unfolding of `IsERRPainleveIISolutionOn`. -/
theorem isERRPainleveIISolutionOn_def (α lam αI αII : ℝ) (S T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ)
    (U : Set ℝ) :
    IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U =
      (IsOpen U ∧
        ContDiffOn ℝ 2 Φ U ∧
        ContDiffOn ℝ 2 Ψ U ∧
        (∀ ξ ∈ U, Φ ξ ≠ 0 ∧ Ψ ξ ≠ 0) ∧
        (∀ ξ ∈ U, errPainleveFirstLHS α lam S Φ Ψ ξ = αI ∧
          errPainleveSecondLHS α lam T Φ Ψ ξ = αII)) :=
  rfl

/-- Equivalence characterization of `IsERRPainleveIISolutionOn`. -/
@[simp, grind =]
theorem isERRPainleveIISolutionOn_iff (α lam αI αII : ℝ) (S T : ℝ → ℝ) (Φ Ψ : ℝ → ℝ)
    (U : Set ℝ) :
    IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U ↔
      IsOpen U ∧
        ContDiffOn ℝ 2 Φ U ∧
        ContDiffOn ℝ 2 Ψ U ∧
        (∀ ξ ∈ U, Φ ξ ≠ 0 ∧ Ψ ξ ≠ 0) ∧
        (∀ ξ ∈ U, errPainleveFirstLHS α lam S Φ Ψ ξ = αI ∧
          errPainleveSecondLHS α lam T Φ Ψ ξ = αII) :=
  Iff.rfl

/-- Openness of the profile domain `U` of an `IsERRPainleveIISolutionOn`. -/
theorem IsERRPainleveIISolutionOn.isOpen {α lam αI αII : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    {U : Set ℝ} (h : IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U) : IsOpen U :=
  h.1

/-- Second-order `C^2` regularity of `Φ` on `U`. -/
theorem IsERRPainleveIISolutionOn.contDiffOn_first {α lam αI αII : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    {U : Set ℝ} (h : IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U) : ContDiffOn ℝ 2 Φ U :=
  h.2.1

/-- Second-order `C^2` regularity of `Ψ` on `U`. -/
theorem IsERRPainleveIISolutionOn.contDiffOn_second {α lam αI αII : ℝ} {S T : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {U : Set ℝ} (h : IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U) :
    ContDiffOn ℝ 2 Ψ U :=
  h.2.2.1

/-- Nonvanishing of `Φ ξ` for `ξ ∈ U`. -/
theorem IsERRPainleveIISolutionOn.first_ne_zero {α lam αI αII : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    {U : Set ℝ} (h : IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U) {ξ : ℝ} (hξ : ξ ∈ U) :
    Φ ξ ≠ 0 :=
  (h.2.2.2.1 ξ hξ).1

/-- Nonvanishing of `Ψ ξ` for `ξ ∈ U`. -/
theorem IsERRPainleveIISolutionOn.second_ne_zero {α lam αI αII : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    {U : Set ℝ} (h : IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U) {ξ : ℝ} (hξ : ξ ∈ U) :
    Ψ ξ ≠ 0 :=
  (h.2.2.2.1 ξ hξ).2

/-- First integrated ODE identity `errPainleveFirstLHS α lam S Φ Ψ ξ = αI` for `ξ ∈ U`. -/
theorem IsERRPainleveIISolutionOn.first_eq {α lam αI αII : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    {U : Set ℝ} (h : IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U) {ξ : ℝ} (hξ : ξ ∈ U) :
    errPainleveFirstLHS α lam S Φ Ψ ξ = αI :=
  (h.2.2.2.2 ξ hξ).1

/-- Second integrated ODE identity `errPainleveSecondLHS α lam T Φ Ψ ξ = αII` for `ξ ∈ U`. -/
theorem IsERRPainleveIISolutionOn.second_eq {α lam αI αII : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    {U : Set ℝ} (h : IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U) {ξ : ℝ} (hξ : ξ ∈ U) :
    errPainleveSecondLHS α lam T Φ Ψ ξ = αII :=
  (h.2.2.2.2 ξ hξ).2

/-- Restriction of a hybrid Ermakov--Ray--Reid / Painlevé II solution to a smaller open set
`V ⊆ U`. -/
theorem IsERRPainleveIISolutionOn.mono {α lam αI αII : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    {U V : Set ℝ} (h : IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U) (hsub : V ⊆ U)
    (hopen : IsOpen V) : IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ V :=
  ⟨hopen, h.2.1.mono hsub, h.2.2.1.mono hsub,
    fun ξ hξ ↦ h.2.2.2.1 ξ (hsub hξ), fun ξ hξ ↦ h.2.2.2.2 ξ (hsub hξ)⟩

/-- Helper lemma: `ContDiffAt ℝ 3 Φ ξ` implies `DifferentiableAt ℝ (iteratedDeriv 2 Φ) ξ`. -/
private theorem differentiableAt_iteratedDeriv_two_of_contDiffAt_three {Φ : ℝ → ℝ} {ξ : ℝ}
    (hΦ : ContDiffAt ℝ 3 Φ ξ) : DifferentiableAt ℝ (iteratedDeriv 2 Φ) ξ := by
  obtain ⟨u, hu_mem, hfu⟩ := hΦ.contDiffOn (m := (3 : ℕ)) le_rfl (by simp)
  obtain ⟨v, hv_sub, hv_open, hξv⟩ := mem_nhds_iff.mp hu_mem
  have hfu' : ContDiffOn ℝ (3 : ℕ) Φ v := hfu.mono hv_sub
  have hd_within : DifferentiableOn ℝ (iteratedDerivWithin 2 Φ v) v :=
    hfu'.differentiableOn_iteratedDerivWithin (by norm_num) hv_open.uniqueDiffOn
  have hd_at : DifferentiableAt ℝ (iteratedDerivWithin 2 Φ v) ξ :=
    (hd_within ξ hξv).differentiableAt (hv_open.mem_nhds hξv)
  refine hd_at.congr_of_eventuallyEq ?_
  filter_upwards [hv_open.mem_nhds hξv] with z hz
  exact (iteratedDerivWithin_of_isOpen hv_open hz).symm

/-- Differentiability of `errPainleveFirstLHS α lam S Φ Ψ` at `ξ`. -/
theorem differentiableAt_errPainleveFirstLHS {α lam : ℝ} {S : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {ξ : ℝ}
    (hΦ : ContDiffAt ℝ 3 Φ ξ) (hΨ : ContDiffAt ℝ 3 Ψ ξ) (hΦ_ne : Φ ξ ≠ 0) (hΨ_ne : Ψ ξ ≠ 0)
    (hS : DifferentiableAt ℝ S (Ψ ξ / Φ ξ)) :
    DifferentiableAt ℝ (errPainleveFirstLHS α lam S Φ Ψ) ξ := by
  have hΦ2 : DifferentiableAt ℝ (iteratedDeriv 2 Φ) ξ :=
    differentiableAt_iteratedDeriv_two_of_contDiffAt_three hΦ
  have hΦ1 : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by simp)
  have hΨ1 : DifferentiableAt ℝ Ψ ξ := hΨ.differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (fun ζ ↦ iteratedDeriv 2 Φ ζ - (1 / 3 : ℝ) * ζ * Φ ζ) ξ :=
    hΦ2.sub ((differentiableAt_const _ |>.mul differentiableAt_id).mul hΦ1)
  have h2 : DifferentiableAt ℝ (fun ζ ↦ α * ((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) ξ := by
    fun_prop
  have hflux : DifferentiableAt ℝ (coupledFluxFirst S Φ Ψ) ξ := by
    change DifferentiableAt ℝ (fun ζ ↦ S (Ψ ζ / Φ ζ) / (Φ ζ ^ 2 * Ψ ζ)) ξ
    have hdiv : DifferentiableAt ℝ (fun ζ ↦ Ψ ζ / Φ ζ) ξ := hΨ1.div hΦ1 hΦ_ne
    have hnum : DifferentiableAt ℝ (fun ζ ↦ S (Ψ ζ / Φ ζ)) ξ := hS.comp ξ hdiv
    have hden : DifferentiableAt ℝ (fun ζ ↦ Φ ζ ^ 2 * Ψ ζ) ξ := by fun_prop
    exact hnum.div hden (mul_ne_zero (pow_ne_zero 2 hΦ_ne) hΨ_ne)
  exact (h1.add h2).add (hflux.const_mul lam)

/-- Differentiability of `errPainleveSecondLHS α lam T Φ Ψ` at `ξ`. -/
theorem differentiableAt_errPainleveSecondLHS {α lam : ℝ} {T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {ξ : ℝ}
    (hΦ : ContDiffAt ℝ 3 Φ ξ) (hΨ : ContDiffAt ℝ 3 Ψ ξ) (hΦ_ne : Φ ξ ≠ 0) (hΨ_ne : Ψ ξ ≠ 0)
    (hT : DifferentiableAt ℝ T (Φ ξ / Ψ ξ)) :
    DifferentiableAt ℝ (errPainleveSecondLHS α lam T Φ Ψ) ξ := by
  have heq : errPainleveSecondLHS α lam T Φ Ψ = errPainleveFirstLHS α lam T Ψ Φ := by
    ext ζ
    exact errPainleveSecondLHS_eq_first_swap α lam T Φ Ψ ζ
  rw [heq]
  exact differentiableAt_errPainleveFirstLHS hΨ hΦ hΨ_ne hΦ_ne hT

/-- Differentiating the first integrated equation recovers the first third-order reduced ODE
residual: `d/dξ (errPainleveFirstLHS α lam S Φ Ψ) = reducedThirdOrderFirstResidual α lam S Φ Ψ`. -/
theorem deriv_errPainleveFirstLHS {α lam : ℝ} {S : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {ξ : ℝ}
    (hΦ : ContDiffAt ℝ 3 Φ ξ) (hΨ : ContDiffAt ℝ 3 Ψ ξ) (hΦ_ne : Φ ξ ≠ 0) (hΨ_ne : Ψ ξ ≠ 0)
    (hS : DifferentiableAt ℝ S (Ψ ξ / Φ ξ)) :
    deriv (errPainleveFirstLHS α lam S Φ Ψ) ξ = reducedThirdOrderFirstResidual α lam S Φ Ψ ξ := by
  have hΦ2 : DifferentiableAt ℝ (iteratedDeriv 2 Φ) ξ :=
    differentiableAt_iteratedDeriv_two_of_contDiffAt_three hΦ
  have hΦ1 : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by simp)
  have hΨ1 : DifferentiableAt ℝ Ψ ξ := hΨ.differentiableAt (by simp)
  have hlin : DifferentiableAt ℝ (fun ζ ↦ (1 / 3 : ℝ) * (ζ * Φ ζ)) ξ :=
    (differentiableAt_id.mul hΦ1).const_mul (1 / 3 : ℝ)
  have hcub : DifferentiableAt ℝ (fun ζ ↦ α * (((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ)) ξ := by
    fun_prop
  have hflux : DifferentiableAt ℝ (coupledFluxFirst S Φ Ψ) ξ := by
    change DifferentiableAt ℝ (fun ζ ↦ S (Ψ ζ / Φ ζ) / (Φ ζ ^ 2 * Ψ ζ)) ξ
    exact ((hS.comp ξ (hΨ1.div hΦ1 hΦ_ne))).div (by fun_prop)
      (mul_ne_zero (pow_ne_zero 2 hΦ_ne) hΨ_ne)
  have hfun : errPainleveFirstLHS α lam S Φ Ψ = fun ζ ↦
      (iteratedDeriv 2 Φ ζ - (1 / 3 : ℝ) * (ζ * Φ ζ)) +
        (α * (((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) + lam * coupledFluxFirst S Φ Ψ ζ) := by
    ext ζ
    simp only [errPainleveFirstLHS_apply]
    ring
  have h1 : DifferentiableAt ℝ (fun ζ ↦ iteratedDeriv 2 Φ ζ - (1 / 3 : ℝ) * (ζ * Φ ζ)) ξ :=
    hΦ2.sub hlin
  have h2 : DifferentiableAt ℝ
      (fun ζ ↦ α * (((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) + lam * coupledFluxFirst S Φ Ψ ζ) ξ :=
    hcub.add (hflux.const_mul lam)
  rw [hfun]
  change deriv
      ((fun ζ ↦ iteratedDeriv 2 Φ ζ - (1 / 3 : ℝ) * (ζ * Φ ζ)) +
        fun ζ ↦ α * (((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ) + lam * coupledFluxFirst S Φ Ψ ζ) ξ =
    reducedThirdOrderFirstResidual α lam S Φ Ψ ξ
  rw [deriv_add h1 h2]
  change deriv (iteratedDeriv 2 Φ - fun ζ ↦ (1 / 3 : ℝ) * (ζ * Φ ζ)) ξ +
      deriv ((fun ζ ↦ α * (((Φ ζ) ^ 2 + (Ψ ζ) ^ 2) * Φ ζ)) +
        fun ζ ↦ lam * coupledFluxFirst S Φ Ψ ζ) ξ =
    reducedThirdOrderFirstResidual α lam S Φ Ψ ξ
  rw [deriv_sub hΦ2 hlin, deriv_add hcub (hflux.const_mul lam),
    deriv_const_mul_field (1 / 3 : ℝ), deriv_const_mul_field α, deriv_const_mul_field lam,
    ← iteratedDeriv_succ, reducedThirdOrderFirstResidual_apply]
  ring

/-- Differentiating the second integrated equation recovers the second third-order reduced ODE
residual:
`d/dξ (errPainleveSecondLHS α lam T Φ Ψ) = reducedThirdOrderSecondResidual α lam T Φ Ψ`. -/
theorem deriv_errPainleveSecondLHS {α lam : ℝ} {T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ} {ξ : ℝ}
    (hΦ : ContDiffAt ℝ 3 Φ ξ) (hΨ : ContDiffAt ℝ 3 Ψ ξ) (hΦ_ne : Φ ξ ≠ 0) (hΨ_ne : Ψ ξ ≠ 0)
    (hT : DifferentiableAt ℝ T (Φ ξ / Ψ ξ)) :
    deriv (errPainleveSecondLHS α lam T Φ Ψ) ξ =
      reducedThirdOrderSecondResidual α lam T Φ Ψ ξ := by
  have heq : errPainleveSecondLHS α lam T Φ Ψ = errPainleveFirstLHS α lam T Ψ Φ := by
    ext ζ
    exact errPainleveSecondLHS_eq_first_swap α lam T Φ Ψ ζ
  rw [heq, deriv_errPainleveFirstLHS hΨ hΦ hΨ_ne hΦ_ne hT,
    ← reducedThirdOrderSecondResidual_eq_first_swap]

/-- Forward integration on a preconnected open set `U ⊆ ℝ`: any `C^3` nonvanishing solution of the
third-order reduced system on `U` integrates to a solution of the second-order hybrid
Ermakov--Ray--Reid / Painlevé II system for some integration constants `(αI, αII)`. -/
theorem exists_isERRPainleveIISolutionOn_of_reducedThirdOrder {α lam : ℝ} {S T : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hΦ : ContDiffOn ℝ 3 Φ U) (hΨ : ContDiffOn ℝ 3 Ψ U) (hne : ∀ ξ ∈ U, Φ ξ ≠ 0 ∧ Ψ ξ ≠ 0)
    (hST : ∀ ξ ∈ U, DifferentiableAt ℝ S (Ψ ξ / Φ ξ) ∧ DifferentiableAt ℝ T (Φ ξ / Ψ ξ))
    (hode : ∀ ξ ∈ U, reducedThirdOrderFirstResidual α lam S Φ Ψ ξ = 0 ∧
      reducedThirdOrderSecondResidual α lam T Φ Ψ ξ = 0) :
    ∃ αI αII : ℝ, IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U := by
  have hd1 : DifferentiableOn ℝ (errPainleveFirstLHS α lam S Φ Ψ) U := fun ξ hξ ↦
    (differentiableAt_errPainleveFirstLHS (hΦ.contDiffAt (hU.mem_nhds hξ))
      (hΨ.contDiffAt (hU.mem_nhds hξ)) (hne ξ hξ).1 (hne ξ hξ).2
      (hST ξ hξ).1).differentiableWithinAt
  have hd2 : DifferentiableOn ℝ (errPainleveSecondLHS α lam T Φ Ψ) U := fun ξ hξ ↦
    (differentiableAt_errPainleveSecondLHS (hΦ.contDiffAt (hU.mem_nhds hξ))
      (hΨ.contDiffAt (hU.mem_nhds hξ)) (hne ξ hξ).1 (hne ξ hξ).2
      (hST ξ hξ).2).differentiableWithinAt
  have hz1 : U.EqOn (deriv (errPainleveFirstLHS α lam S Φ Ψ)) 0 := fun ξ hξ ↦ by
    rw [Pi.zero_apply, deriv_errPainleveFirstLHS (hΦ.contDiffAt (hU.mem_nhds hξ))
      (hΨ.contDiffAt (hU.mem_nhds hξ)) (hne ξ hξ).1 (hne ξ hξ).2 (hST ξ hξ).1]
    exact (hode ξ hξ).1
  have hz2 : U.EqOn (deriv (errPainleveSecondLHS α lam T Φ Ψ)) 0 := fun ξ hξ ↦ by
    rw [Pi.zero_apply, deriv_errPainleveSecondLHS (hΦ.contDiffAt (hU.mem_nhds hξ))
      (hΨ.contDiffAt (hU.mem_nhds hξ)) (hne ξ hξ).1 (hne ξ hξ).2 (hST ξ hξ).2]
    exact (hode ξ hξ).2
  obtain ⟨αI, hαI⟩ := hU.exists_is_const_of_deriv_eq_zero hconn hd1 hz1
  obtain ⟨αII, hαII⟩ := hU.exists_is_const_of_deriv_eq_zero hconn hd2 hz2
  refine ⟨αI, αII, hU, hΦ.of_le (by norm_num), hΨ.of_le (by norm_num), hne, fun ξ hξ ↦ ?_⟩
  exact ⟨hαI ξ hξ, hαII ξ hξ⟩

/-- Lifting from the integrated hybrid Ermakov--Ray--Reid / Painlevé II system to the coupled mKdV
PDE on the open spacetime similarity cone `similarityDomain a (1 / 3) U`. -/
theorem IsERRPainleveIISolutionOn.isCoupledMKdVSolutionOn {α lam αI αII a : ℝ} {S T : ℝ → ℝ}
    {Φ Ψ : ℝ → ℝ} {U : Set ℝ} (hsol : IsERRPainleveIISolutionOn α lam αI αII S T Φ Ψ U)
    (hΦ3 : ContDiffOn ℝ 3 Φ U) (hΨ3 : ContDiffOn ℝ 3 Ψ U)
    (hST : ∀ ξ ∈ U, DifferentiableAt ℝ S (Ψ ξ / Φ ξ) ∧ DifferentiableAt ℝ T (Φ ξ / Ψ ξ)) :
    IsCoupledMKdVSolutionOn α lam a (-2 : ℝ) S T
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ)
      (similarityDomain a (1 / 3 : ℝ) U) := by
  refine ⟨isOpen_similarityDomain hsol.isOpen, fun p hp ↦ hp.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨(similarityAnsatz_ne_zero_iff hp.1).mpr (hsol.first_ne_zero hp.2),
      (similarityAnsatz_ne_zero_iff hp.1).mpr (hsol.second_ne_zero hp.2)⟩
  · intro p hp
    have hΦ1 : DifferentiableAt ℝ Φ (similarityVar a (1 / 3 : ℝ) p.1 p.2) :=
      (hΦ3.contDiffAt (hsol.isOpen.mem_nhds hp.2)).differentiableAt (by simp)
    have hΨ1 : DifferentiableAt ℝ Ψ (similarityVar a (1 / 3 : ℝ) p.1 p.2) :=
      (hΨ3.contDiffAt (hsol.isOpen.mem_nhds hp.2)).differentiableAt (by simp)
    exact ⟨differentiableAt_similarityAnsatz_time hp.1 hΦ1,
      differentiableAt_similarityAnsatz_time hp.1 hΨ1⟩
  · intro p hp
    exact ⟨similarityAnsatz_space_contDiffAt (hΦ3.contDiffAt (hsol.isOpen.mem_nhds hp.2)),
      similarityAnsatz_space_contDiffAt (hΨ3.contDiffAt (hsol.isOpen.mem_nhds hp.2))⟩
  · intro p hp
    rw [similarityAnsatz_div_similarityAnsatz Φ Ψ hp.1,
      similarityAnsatz_div_similarityAnsatz Ψ Φ hp.1]
    exact hST (similarityVar a (1 / 3 : ℝ) p.1 p.2) hp.2
  · intro p hp
    have hΦ_at : ContDiffAt ℝ 3 Φ (similarityVar a (1 / 3 : ℝ) p.1 p.2) :=
      hΦ3.contDiffAt (hsol.isOpen.mem_nhds hp.2)
    have hΨ_at : ContDiffAt ℝ 3 Ψ (similarityVar a (1 / 3 : ℝ) p.1 p.2) :=
      hΨ3.contDiffAt (hsol.isOpen.mem_nhds hp.2)
    have h1_const : deriv (errPainleveFirstLHS α lam S Φ Ψ)
        (similarityVar a (1 / 3 : ℝ) p.1 p.2) = 0 := by
      have hev : errPainleveFirstLHS α lam S Φ Ψ =ᶠ[𝓝 (similarityVar a (1 / 3 : ℝ) p.1 p.2)]
          fun _ ↦ αI := by
        filter_upwards [hsol.isOpen.mem_nhds hp.2] with ζ hζ
        exact hsol.first_eq hζ
      rw [hev.deriv_eq, deriv_const]
    have h2_const : deriv (errPainleveSecondLHS α lam T Φ Ψ)
        (similarityVar a (1 / 3 : ℝ) p.1 p.2) = 0 := by
      have hev : errPainleveSecondLHS α lam T Φ Ψ =ᶠ[𝓝 (similarityVar a (1 / 3 : ℝ) p.1 p.2)]
          fun _ ↦ αII := by
        filter_upwards [hsol.isOpen.mem_nhds hp.2] with ζ hζ
        exact hsol.second_eq hζ
      rw [hev.deriv_eq, deriv_const]
    have hode1 : reducedThirdOrderFirstResidual α lam S Φ Ψ
        (similarityVar a (1 / 3 : ℝ) p.1 p.2) = 0 := by
      rw [← deriv_errPainleveFirstLHS hΦ_at hΨ_at (hsol.first_ne_zero hp.2)
        (hsol.second_ne_zero hp.2) (hST _ hp.2).1]
      exact h1_const
    have hode2 : reducedThirdOrderSecondResidual α lam T Φ Ψ
        (similarityVar a (1 / 3 : ℝ) p.1 p.2) = 0 := by
      rw [← deriv_errPainleveSecondLHS hΦ_at hΨ_at (hsol.first_ne_zero hp.2)
        (hsol.second_ne_zero hp.2) (hST _ hp.2).2]
      exact h2_const
    rw [mkdvCoupledFirstResidual_matched_similarityAnsatz hp.1 hΦ_at hΨ_at
        (hsol.first_ne_zero hp.2) (hsol.second_ne_zero hp.2) (hST _ hp.2).1,
      mkdvCoupledSecondResidual_matched_similarityAnsatz hp.1 hΦ_at hΨ_at
        (hsol.first_ne_zero hp.2) (hsol.second_ne_zero hp.2) (hST _ hp.2).2,
      hode1, hode2]
    exact ⟨mul_zero _, mul_zero _⟩

/-- Full bidirectional PDE--ODE equivalence on the similarity cone: under `C^3` regularity on an
open set `U`, nonvanishing of `Φ, Ψ`, and differentiability of `S, T` along the ratios, the
matched similarity ansatz `(u, v)` solves the coupled mKdV system on `similarityDomain a (1 / 3) U`
if and only if `(Φ, Ψ)` solves the coupled third-order reduced ODE system on `U`. -/
theorem isCoupledMKdVSolutionOn_similarityAnsatz_iff {α lam a : ℝ} {S T : ℝ → ℝ} {Φ Ψ : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hΦ3 : ContDiffOn ℝ 3 Φ U) (hΨ3 : ContDiffOn ℝ 3 Ψ U)
    (hne : ∀ ξ ∈ U, Φ ξ ≠ 0 ∧ Ψ ξ ≠ 0)
    (hST : ∀ ξ ∈ U, DifferentiableAt ℝ S (Ψ ξ / Φ ξ) ∧ DifferentiableAt ℝ T (Φ ξ / Ψ ξ)) :
    IsCoupledMKdVSolutionOn α lam a (-2 : ℝ) S T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ)
        (similarityDomain a (1 / 3 : ℝ) U) ↔
      ∀ ξ ∈ U, reducedThirdOrderFirstResidual α lam S Φ Ψ ξ = 0 ∧
        reducedThirdOrderSecondResidual α lam T Φ Ψ ξ = 0 := by
  constructor
  · intro hpde ξ hξ
    have hmem : (1 - a, ξ) ∈ similarityDomain a (1 / 3 : ℝ) U :=
      mk_one_sub_mem_similarityDomain hξ
    have ht1 : 0 < (1 - a) + a := by linarith
    have hxi : similarityVar a (1 / 3 : ℝ) (1 - a) ξ = ξ := by
      simp [similarityVar_apply]
    have hΦ_at : ContDiffAt ℝ 3 Φ ξ := hΦ3.contDiffAt (hU.mem_nhds hξ)
    have hΨ_at : ContDiffAt ℝ 3 Ψ ξ := hΨ3.contDiffAt (hU.mem_nhds hξ)
    have hrpow_pos : ((1 - a) + a) ^ (-4 / 3 : ℝ) ≠ 0 :=
      (rpow_pos_of_pos ht1 (-4 / 3 : ℝ)).ne'
    have hf1 := hpde.first_residual_eq_zero hmem
    have hf2 := hpde.second_residual_eq_zero hmem
    rw [mkdvCoupledFirstResidual_matched_similarityAnsatz ht1 (by rwa [hxi]) (by rwa [hxi])
        (by rw [hxi]; exact (hne ξ hξ).1) (by rw [hxi]; exact (hne ξ hξ).2)
        (by rw [hxi]; exact (hST ξ hξ).1), hxi, mul_eq_zero] at hf1
    rw [mkdvCoupledSecondResidual_matched_similarityAnsatz ht1 (by rwa [hxi]) (by rwa [hxi])
        (by rw [hxi]; exact (hne ξ hξ).1) (by rw [hxi]; exact (hne ξ hξ).2)
        (by rw [hxi]; exact (hST ξ hξ).2), hxi, mul_eq_zero] at hf2
    exact ⟨hf1.resolve_left hrpow_pos, hf2.resolve_left hrpow_pos⟩
  · intro hode
    refine ⟨isOpen_similarityDomain hU, fun p hp ↦ hp.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨(similarityAnsatz_ne_zero_iff hp.1).mpr (hne _ hp.2).1,
        (similarityAnsatz_ne_zero_iff hp.1).mpr (hne _ hp.2).2⟩
    · intro p hp
      have hΦ1 : DifferentiableAt ℝ Φ (similarityVar a (1 / 3 : ℝ) p.1 p.2) :=
        (hΦ3.contDiffAt (hU.mem_nhds hp.2)).differentiableAt (by simp)
      have hΨ1 : DifferentiableAt ℝ Ψ (similarityVar a (1 / 3 : ℝ) p.1 p.2) :=
        (hΨ3.contDiffAt (hU.mem_nhds hp.2)).differentiableAt (by simp)
      exact ⟨differentiableAt_similarityAnsatz_time hp.1 hΦ1,
        differentiableAt_similarityAnsatz_time hp.1 hΨ1⟩
    · intro p hp
      exact ⟨similarityAnsatz_space_contDiffAt (hΦ3.contDiffAt (hU.mem_nhds hp.2)),
        similarityAnsatz_space_contDiffAt (hΨ3.contDiffAt (hU.mem_nhds hp.2))⟩
    · intro p hp
      rw [similarityAnsatz_div_similarityAnsatz Φ Ψ hp.1,
        similarityAnsatz_div_similarityAnsatz Ψ Φ hp.1]
      exact hST _ hp.2
    · intro p hp
      have hΦ_at : ContDiffAt ℝ 3 Φ (similarityVar a (1 / 3 : ℝ) p.1 p.2) :=
        hΦ3.contDiffAt (hU.mem_nhds hp.2)
      have hΨ_at : ContDiffAt ℝ 3 Ψ (similarityVar a (1 / 3 : ℝ) p.1 p.2) :=
        hΨ3.contDiffAt (hU.mem_nhds hp.2)
      rw [mkdvCoupledFirstResidual_matched_similarityAnsatz hp.1 hΦ_at hΨ_at
          (hne _ hp.2).1 (hne _ hp.2).2 (hST _ hp.2).1,
        mkdvCoupledSecondResidual_matched_similarityAnsatz hp.1 hΦ_at hΨ_at
          (hne _ hp.2).1 (hne _ hp.2).2 (hST _ hp.2).2,
        (hode _ hp.2).1, (hode _ hp.2).2]
      exact ⟨mul_zero _, mul_zero _⟩

/-! ### Explicit smooth nonvanishing counterexample to printed intermediate Eq. (2.5) -/

/-- Counterexample witness showing that an exact smooth nonvanishing solution of the coupled mKdV
system `IsCoupledMKdVSolutionOn 1 1 a (-2) S T u v (similarityDomain a (1 / 3) (Ioi 0))` arising
from a homogeneous `IsERRPainleveIISolutionOn 1 1 0 0 S T Φ Ψ (Ioi 0)` via the similarity ansatz
can fail the printed intermediate third-order relation `printedEq25Residual` identically (`= 6 ≠ 0`
for all `ξ > 0`), because its leading term prints `Ψ'''` in place of `Φ'''`. -/
theorem exists_solution_printedEq25Residual_ne_zero (a : ℝ) :
    ∃ (S T Φ Ψ : ℝ → ℝ),
      IsERRPainleveIISolutionOn 1 1 0 0 S T Φ Ψ (Ioi 0) ∧
      IsCoupledMKdVSolutionOn 1 1 a (-2 : ℝ) S T
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ)
        (similarityDomain a (1 / 3 : ℝ) (Ioi 0)) ∧
      (∀ ξ ∈ Ioi (0 : ℝ),
        reducedThirdOrderGenResidual 1 1 (-1 / 3 : ℝ) (1 / 3 : ℝ) S Φ Ψ ξ = 0) ∧
      (∀ ξ ∈ Ioi (0 : ℝ),
        printedEq25Residual 1 1 (-1 / 3 : ℝ) (1 / 3 : ℝ) S Φ Ψ ξ = 6 ∧
        printedEq25Residual 1 1 (-1 / 3 : ℝ) (1 / 3 : ℝ) S Φ Ψ ξ ≠ 0) := by
  let Φ : ℝ → ℝ := fun ξ ↦ ξ ^ 2
  let Ψ : ℝ → ℝ := fun ξ ↦ ξ ^ 3
  let S : ℝ → ℝ := fun w ↦ -(w ^ 7 * (2 - (1 / 3 : ℝ) * w ^ 3 + w ^ 6 + w ^ 8))
  let T : ℝ → ℝ := fun z ↦ -(z⁻¹ ^ 8 * (6 * z⁻¹ - (1 / 3 : ℝ) * z⁻¹ ^ 4 + z⁻¹ ^ 7 + z⁻¹ ^ 9))
  have hΦ_smooth : ContDiff ℝ 3 Φ := by fun_prop
  have hΨ_smooth : ContDiff ℝ 3 Ψ := by fun_prop
  have hS_smooth : ContDiff ℝ 3 S := by fun_prop
  have hne : ∀ ξ ∈ Ioi (0 : ℝ), Φ ξ ≠ 0 ∧ Ψ ξ ≠ 0 := fun ξ hξ ↦
    ⟨pow_ne_zero 2 hξ.ne', pow_ne_zero 3 hξ.ne'⟩
  have hiterΦ2 : ∀ ξ : ℝ, iteratedDeriv 2 Φ ξ = 2 := by
    intro ξ
    change iteratedDeriv 2 (fun ζ : ℝ ↦ ζ ^ 2) ξ = 2
    rw [iteratedDeriv_pow]
    norm_num
  have hiterΦ3 : ∀ ξ : ℝ, iteratedDeriv 3 Φ ξ = 0 := by
    intro ξ
    change iteratedDeriv 3 (fun ζ : ℝ ↦ ζ ^ 2) ξ = 0
    rw [iteratedDeriv_pow]
    norm_num
  have hiterΨ2 : ∀ ξ : ℝ, iteratedDeriv 2 Ψ ξ = 6 * ξ := by
    intro ξ
    change iteratedDeriv 2 (fun ζ : ℝ ↦ ζ ^ 3) ξ = 6 * ξ
    rw [iteratedDeriv_pow]
    norm_num
  have hiterΨ3 : ∀ ξ : ℝ, iteratedDeriv 3 Ψ ξ = 6 := by
    intro ξ
    change iteratedDeriv 3 (fun ζ : ℝ ↦ ζ ^ 3) ξ = 6
    rw [iteratedDeriv_pow]
    norm_num
  have hsol : IsERRPainleveIISolutionOn 1 1 0 0 S T Φ Ψ (Ioi 0) := by
    refine ⟨isOpen_Ioi, hΦ_smooth.contDiffOn.of_le (by norm_num),
      hΨ_smooth.contDiffOn.of_le (by norm_num), hne, fun ξ hξ ↦ ?_⟩
    have hξ0 : ξ ≠ 0 := hξ.ne'
    have hratio1 : Ψ ξ / Φ ξ = ξ := by
      dsimp [Φ, Ψ]
      field_simp [hξ0]
    have hratio2 : Φ ξ / Ψ ξ = ξ⁻¹ := by
      dsimp [Φ, Ψ]
      field_simp [hξ0]
    constructor
    · simp only [errPainleveFirstLHS_apply, coupledFluxFirst_apply, hiterΦ2, hratio1]
      dsimp [Φ, Ψ, S]
      field_simp [hξ0]
      ring
    · simp only [errPainleveSecondLHS_apply, coupledFluxSecond_apply, hiterΨ2, hratio2]
      dsimp [Φ, Ψ, T]
      rw [inv_inv]
      field_simp [hξ0]
      ring
  have hST : ∀ ξ ∈ Ioi (0 : ℝ),
      DifferentiableAt ℝ S (Ψ ξ / Φ ξ) ∧ DifferentiableAt ℝ T (Φ ξ / Ψ ξ) := by
    intro ξ hξ
    have hratio_ne : Φ ξ / Ψ ξ ≠ 0 := div_ne_zero (hne ξ hξ).1 (hne ξ hξ).2
    refine ⟨(hS_smooth.differentiable (by simp)) _, ?_⟩
    change DifferentiableAt ℝ
      (fun z : ℝ ↦ -(z⁻¹ ^ 8 * (6 * z⁻¹ - (1 / 3 : ℝ) * z⁻¹ ^ 4 + z⁻¹ ^ 7 + z⁻¹ ^ 9)))
      (Φ ξ / Ψ ξ)
    have hinv : DifferentiableAt ℝ Inv.inv (Φ ξ / Ψ ξ) := differentiableAt_inv hratio_ne
    fun_prop (disch := exact hratio_ne)
  have hpde : IsCoupledMKdVSolutionOn 1 1 a (-2 : ℝ) S T
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ)
      (similarityDomain a (1 / 3 : ℝ) (Ioi 0)) :=
    hsol.isCoupledMKdVSolutionOn hΦ_smooth.contDiffOn hΨ_smooth.contDiffOn hST
  have hred : ∀ ξ ∈ Ioi (0 : ℝ),
      reducedThirdOrderGenResidual 1 1 (-1 / 3 : ℝ) (1 / 3 : ℝ) S Φ Ψ ξ = 0 := by
    intro ξ hξ
    rw [reducedThirdOrderGenResidual_matched,
      ← deriv_errPainleveFirstLHS hΦ_smooth.contDiffAt hΨ_smooth.contDiffAt
        (hne ξ hξ).1 (hne ξ hξ).2 (hST ξ hξ).1]
    have hev : errPainleveFirstLHS 1 1 S Φ Ψ =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hξ] with ζ hζ
      exact hsol.first_eq hζ
    rw [hev.deriv_eq, deriv_const]
  refine ⟨S, T, Φ, Ψ, hsol, hpde, hred, fun ξ hξ ↦ ?_⟩
  have hdiff := printedEq25Residual_sub_reducedThirdOrderGenResidual
    1 1 (-1 / 3 : ℝ) (1 / 3 : ℝ) S Φ Ψ ξ
  rw [hred ξ hξ, sub_zero, hiterΨ3, hiterΦ3, sub_zero] at hdiff
  exact ⟨hdiff, by linarith⟩

/-! ### Concluding temporal-modulation specialization -/

/-- Linear reciprocal-ratio coupling `r ↦ -(1 / 3) * r` appearing in the concluding
temporal-modulation specialization of the extended coupled mKdV system. -/
def temporalModulationCoupling (r : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * r

/-- Explicit formula for `temporalModulationCoupling`. -/
theorem temporalModulationCoupling_def (r : ℝ) :
    temporalModulationCoupling r = -(1 / 3 : ℝ) * r :=
  rfl

/-- Pointwise evaluation of `temporalModulationCoupling`. -/
@[simp, grind =]
theorem temporalModulationCoupling_apply (r : ℝ) :
    temporalModulationCoupling r = -(1 / 3 : ℝ) * r :=
  rfl

/-- `temporalModulationCoupling` is `C^∞` everywhere on `ℝ`. -/
theorem contDiff_temporalModulationCoupling {k : ℕ∞ω} :
    ContDiff ℝ k temporalModulationCoupling := by
  change ContDiff ℝ k (fun r : ℝ ↦ -(1 / 3 : ℝ) * r)
  fun_prop

/-- Under `S(r) = -(1 / 3) * r`, the first reciprocal-ratio flux simplifies to the decoupled
de Broglie--Bohm potential `-(1 / 3) / u(x)^3` whenever `v(x) ≠ 0`. -/
theorem coupledFluxFirst_temporalModulationCoupling {u v : ℝ → ℝ} {x : ℝ} (hv : v x ≠ 0) :
    coupledFluxFirst temporalModulationCoupling u v x = -(1 / 3 : ℝ) / (u x) ^ 3 := by
  simp only [coupledFluxFirst_apply, temporalModulationCoupling_apply]
  field_simp [hv]

/-- Under `T(r) = -(1 / 3) * r`, the second reciprocal-ratio flux simplifies symmetrically to the
decoupled de Broglie--Bohm potential `-(1 / 3) / v(x)^3` whenever `u(x) ≠ 0`. -/
theorem coupledFluxSecond_temporalModulationCoupling {u v : ℝ → ℝ} {x : ℝ} (hu : u x ≠ 0) :
    coupledFluxSecond temporalModulationCoupling u v x = -(1 / 3 : ℝ) / (v x) ^ 3 :=
  coupledFluxFirst_temporalModulationCoupling hu

/-- Hybrid Ermakov--Painlevé II reduction for the first component under
`S = temporalModulationCoupling`:
`errPainleveFirstLHS α lam temporalModulationCoupling Φ Ψ ξ =
  Φ''(ξ) - (1 / 3) ξ Φ(ξ) + α (Φ(ξ)^2 + Ψ(ξ)^2) Φ(ξ) - (lam / 3) / Φ(ξ)^3`
whenever `Ψ ξ ≠ 0`. -/
theorem errPainleveFirstLHS_temporalModulationCoupling {α lam : ℝ} {Φ Ψ : ℝ → ℝ} {ξ : ℝ}
    (hΨ : Ψ ξ ≠ 0) :
    errPainleveFirstLHS α lam temporalModulationCoupling Φ Ψ ξ =
      iteratedDeriv 2 Φ ξ - (1 / 3 : ℝ) * ξ * Φ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Φ ξ -
        (lam / 3 : ℝ) / (Φ ξ) ^ 3 := by
  rw [errPainleveFirstLHS_apply, coupledFluxFirst_temporalModulationCoupling hΨ]
  ring

/-- Hybrid Ermakov--Painlevé II reduction for the second component under
`T = temporalModulationCoupling`:
`errPainleveSecondLHS α lam temporalModulationCoupling Φ Ψ ξ =
  Ψ''(ξ) - (1 / 3) ξ Ψ(ξ) + α (Φ(ξ)^2 + Ψ(ξ)^2) Ψ(ξ) - (lam / 3) / Ψ(ξ)^3`
whenever `Φ ξ ≠ 0`. -/
theorem errPainleveSecondLHS_temporalModulationCoupling {α lam : ℝ} {Φ Ψ : ℝ → ℝ} {ξ : ℝ}
    (hΦ : Φ ξ ≠ 0) :
    errPainleveSecondLHS α lam temporalModulationCoupling Φ Ψ ξ =
      iteratedDeriv 2 Ψ ξ - (1 / 3 : ℝ) * ξ * Ψ ξ + α * ((Φ ξ) ^ 2 + (Ψ ξ) ^ 2) * Ψ ξ -
        (lam / 3 : ℝ) / (Ψ ξ) ^ 3 := by
  rw [errPainleveSecondLHS_apply, coupledFluxSecond_temporalModulationCoupling hΦ]
  ring

/-- Reciprocal-argument reading `z ↦ -(1 / 3) * z⁻¹` corresponding to substituting
`-(1 / 3) (v / u)` literally as a function of `u / v`. -/
def temporalModulationInverseCoupling (r : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * r⁻¹

/-- Explicit formula for `temporalModulationInverseCoupling`. -/
theorem temporalModulationInverseCoupling_def (r : ℝ) :
    temporalModulationInverseCoupling r = -(1 / 3 : ℝ) * r⁻¹ :=
  rfl

/-- Pointwise evaluation of `temporalModulationInverseCoupling`. -/
@[simp, grind =]
theorem temporalModulationInverseCoupling_apply (r : ℝ) :
    temporalModulationInverseCoupling r = -(1 / 3 : ℝ) * r⁻¹ :=
  rfl

/-- Under the reciprocal reading `T(z) = -(1 / 3) * z⁻¹`, the second flux evaluates to
`-(1 / 3) / (u(x)^2 * v(x))` whenever `u(x) ≠ 0` and `v(x) ≠ 0`. -/
theorem coupledFluxSecond_temporalModulationInverseCoupling {u v : ℝ → ℝ} {x : ℝ} (hu : u x ≠ 0)
    (hv : v x ≠ 0) :
    coupledFluxSecond temporalModulationInverseCoupling u v x =
      -(1 / 3 : ℝ) / ((u x) ^ 2 * v x) := by
  simp only [coupledFluxSecond_apply, temporalModulationInverseCoupling_apply]
  field_simp [hu, hv]

end Papers.arxiv_2605_26939
