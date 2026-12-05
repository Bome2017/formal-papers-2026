module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Serkan Gugercin, Till
   Peters, "Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality
   Conditions for Model Reduction, and Algorithmic Solutions", arXiv:2607.19507v1,
   https://arxiv.org/abs/2607.19507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19507.H2Norm

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Adjoint Optimality Equations, Lagrangian, and Frobenius Gradients for BQO Model Reduction

Formalization of the adjoint generalized Lyapunov and Sylvester equations (`\eqref{eq:lyap_pi1}`,
`\eqref{eq:lyap_pi2}`), the first-order necessary optimality conditions
(`\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`), and the constrained optimization Lagrangian
`\mathfrak{L}` with its exact Frobenius gradients (`\eqref{eq:gradC}`–`\eqref{eq:gradM}`) from
Section 6.1 (`\label{sec:6}`, `\label{thm:grad}`) of `arXiv:2607.19507` (*Bilinear Systems with
Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality Conditions for Model Reduction, and
Algorithmic Solutions* by Heike Faßbender, Serkan Gugercin, and Till Peters).

## Main declarations

* `optAdjLyapSol`, `optAdjSylvSol`: adjoint generalized Lyapunov and Sylvester solutions `\Psi`
  and `\Pi` solving `\eqref{eq:lyap_pi1}` and `\eqref{eq:lyap_pi2}`.
* `H2OptimalityConditions`: the five first-order necessary $\mathcal{H}_2$ optimality conditions
  `\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`.
* `h2Lagrange`: the constrained optimization Lagrangian `\mathfrak{L}` and its exact Frobenius
  gradients with respect to `\widehat{C}`, `\widehat{M}_j`, `\widehat{P}`, `X`, `\widehat{A}`,
  `\widehat{B}`, and `\widehat{N}_k` (`\eqref{eq:gradC}`–`\eqref{eq:gradM}`).

## Source correspondence

* Section 6.1 (`\label{sec:6}`):
  - `\eqref{eq:lyap_pi1}`–`\eqref{eq:lyap_pi2}`: `optAdjLyapSol`, `optAdjSylvSol`,
    `optAdjLyapSol_eq_of_isUnit`, `optAdjSylvSol_eq_of_isUnit`.
  - `\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`: `H2OptimalityConditions`.
  - Lagrangian `\mathfrak{L}` and gradients `\eqref{eq:gradC}`–`\eqref{eq:gradM}`: `h2Lagrange`,
    `gradient_h2Lagrange_C`, `gradient_h2Lagrange_M`, `gradient_h2Lagrange_Phat`,
    `gradient_h2Lagrange_X`, `gradient_h2Lagrange_A`, `gradient_h2Lagrange_B`,
    `gradient_h2Lagrange_N`.

## Formalization notes

In the printed formula for `\nabla_{\widehat{P}}\mathfrak{L}` in Section 5.1 of
`arXiv:2607.19507`, the transpose was written on `\Lambda_1` in all three linear terms
(`\Lambda_1^T \widehat{A} + \widehat{A}^T \Lambda_1^T +
\sum_{k=1}^m \widehat{N}_k^T \Lambda_1^T \widehat{N}_k`);
the exact Frobenius gradient of
`\mathrm{tr}(\Lambda_1^T (\widehat{A}\widehat{P} + \widehat{P}\widehat{A}^T +
\sum_k \widehat{N}_k \widehat{P} \widehat{N}_k^T))`
is `\widehat{A}^T \Lambda_1 + \Lambda_1 \widehat{A} +
\sum_{k=1}^m \widehat{N}_k^T \Lambda_1 \widehat{N}_k`.
Both expressions coincide once `\Lambda_1 = \Lambda_1^T = \Psi` is substituted.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_19507

open Filter MeasureTheory Topology
open scoped Kronecker Matrix Matrix.Norms.Frobenius InnerProductSpace

section OptimalityDefinitions

variable {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r]

/-- Adjoint generalized Lyapunov solution `\Psi` solving `\eqref{eq:lyap_pi1}`:
`\widehat{A}^T \Psi + \Psi \widehat{A} + \sum_k \widehat{N}_k^T \Psi \widehat{N}_k +
2 \sum_j \widehat{M}_j \widehat{P} \widehat{M}_j + \widehat{C}^T \widehat{C} = 0`. -/
def optAdjLyapSol (Shat : BqoRealization r m p) : Matrix r r ℝ :=
  biquadSylvSolve Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)
    ((2 : ℝ) • ∑ j : p, Shat.M j * reachGramian Shat * Shat.M j + Shat.Cᵀ * Shat.C)

theorem optAdjLyapSol_def (Shat : BqoRealization r m p) :
    optAdjLyapSol Shat =
      biquadSylvSolve Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)
        ((2 : ℝ) • ∑ j : p, Shat.M j * reachGramian Shat * Shat.M j + Shat.Cᵀ * Shat.C) :=
  rfl

theorem optAdjLyapSol_eq_of_isUnit {Shat : BqoRealization r m p}
    (hu : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ))) :
    Shat.Aᵀ * optAdjLyapSol Shat + optAdjLyapSol Shat * Shat.A +
        ∑ k : m, (Shat.N k)ᵀ * optAdjLyapSol Shat * Shat.N k +
        (2 : ℝ) • ∑ j : p, Shat.M j * reachGramian Shat * Shat.M j + Shat.Cᵀ * Shat.C = 0 := by
  have h := biquadSylvOp_biquadSylvSolve_of_isUnit hu
    ((2 : ℝ) • ∑ j : p, Shat.M j * reachGramian Shat * Shat.M j + Shat.Cᵀ * Shat.C)
  simpa [optAdjLyapSol_def, biquadSylvOp_apply, Matrix.transpose_transpose, add_assoc] using h

theorem existsUnique_optAdjLyapSol_of_isUnit {Shat : BqoRealization r m p}
    (hu : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ))) :
    ∃! Ψ : Matrix r r ℝ,
      Shat.Aᵀ * Ψ + Ψ * Shat.A + ∑ k : m, (Shat.N k)ᵀ * Ψ * Shat.N k +
        (2 : ℝ) • ∑ j : p, Shat.M j * reachGramian Shat * Shat.M j + Shat.Cᵀ * Shat.C = 0 := by
  simpa [Matrix.transpose_transpose, add_assoc] using
    existsUnique_biquadSylv_of_isUnit hu
      ((2 : ℝ) • ∑ j : p, Shat.M j * reachGramian Shat * Shat.M j + Shat.Cᵀ * Shat.C)

theorem isSymm_optAdjLyapSol_of_isUnit {Shat : BqoRealization r m p}
    (huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N))
    (huΨ : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    (hMhat : ∀ j, (Shat.M j).IsSymm) :
    (optAdjLyapSol Shat).IsSymm := by
  have hPsymm : (reachGramian Shat).IsSymm := by
    refine isSymm_biquadSylvSolve_of_isUnit huP ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine isSymm_biquadSylvSolve_of_isUnit huΨ ?_
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sum,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (hMhat j).eq, hPsymm.eq, Matrix.mul_assoc]

/-- Adjoint generalized Sylvester solution `\Pi` solving `\eqref{eq:lyap_pi2}`:
`A^T \Pi + \Pi \widehat{A} + \sum_k N_k^T \Pi \widehat{N}_k +
2 \sum_j M_j X \widehat{M}_j + C^T \widehat{C} = 0`. -/
def optAdjSylvSol (S : BqoRealization n m p) (Shat : BqoRealization r m p) : Matrix n r ℝ :=
  biquadSylvSolve S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)
    ((2 : ℝ) • ∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j + S.Cᵀ * Shat.C)

theorem optAdjSylvSol_def (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    optAdjSylvSol S Shat =
      biquadSylvSolve S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)
        ((2 : ℝ) • ∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j + S.Cᵀ * Shat.C) :=
  rfl

theorem optAdjSylvSol_eq_of_isUnit {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    (hu : IsUnit (biquadSylvOp S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ))) :
    S.Aᵀ * optAdjSylvSol S Shat + optAdjSylvSol S Shat * Shat.A +
        ∑ k : m, (S.N k)ᵀ * optAdjSylvSol S Shat * Shat.N k +
        (2 : ℝ) • ∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j + S.Cᵀ * Shat.C = 0 := by
  have h := biquadSylvOp_biquadSylvSolve_of_isUnit hu
    ((2 : ℝ) • ∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j + S.Cᵀ * Shat.C)
  simpa [optAdjSylvSol_def, biquadSylvOp_apply, Matrix.transpose_transpose, add_assoc] using h

theorem existsUnique_optAdjSylvSol_of_isUnit {S : BqoRealization n m p}
    {Shat : BqoRealization r m p}
    (hu : IsUnit (biquadSylvOp S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ))) :
    ∃! PiMat : Matrix n r ℝ,
      S.Aᵀ * PiMat + PiMat * Shat.A + ∑ k : m, (S.N k)ᵀ * PiMat * Shat.N k +
        (2 : ℝ) • ∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j + S.Cᵀ * Shat.C = 0 := by
  simpa [Matrix.transpose_transpose, add_assoc] using
    existsUnique_biquadSylv_of_isUnit hu
      ((2 : ℝ) • ∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j + S.Cᵀ * Shat.C)

/-- First-order necessary $\mathcal{H}_2$ optimality conditions
`\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`
from Theorem `\label{thm:grad}`. -/
def H2OptimalityConditions (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ)
    (Ψ : Matrix r r ℝ) (PiMat : Matrix n r ℝ) : Prop :=
  Ψ * Phat - PiMatᵀ * X = 0 ∧
  Ψ * Shat.B - PiMatᵀ * S.B = 0 ∧
  (∀ k : m, Ψ * Shat.N k * Phat - PiMatᵀ * S.N k * X = 0) ∧
  Shat.C * Phat - S.C * X = 0 ∧
  ∀ j : p, Phat * Shat.M j * Phat - Xᵀ * S.M j * X = 0

omit [Fintype m] [Fintype p] in
theorem h2OptimalityConditions_def (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ)
    (Ψ : Matrix r r ℝ) (PiMat : Matrix n r ℝ) :
    H2OptimalityConditions S Shat Phat X Ψ PiMat =
      (Ψ * Phat - PiMatᵀ * X = 0 ∧
        Ψ * Shat.B - PiMatᵀ * S.B = 0 ∧
        (∀ k : m, Ψ * Shat.N k * Phat - PiMatᵀ * S.N k * X = 0) ∧
        Shat.C * Phat - S.C * X = 0 ∧
        ∀ j : p, Phat * Shat.M j * Phat - Xᵀ * S.M j * X = 0) :=
  rfl

omit [Fintype m] [Fintype p] in
@[simp]
theorem h2OptimalityConditions_iff (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ)
    (Ψ : Matrix r r ℝ) (PiMat : Matrix n r ℝ) :
    H2OptimalityConditions S Shat Phat X Ψ PiMat ↔
      Ψ * Phat - PiMatᵀ * X = 0 ∧
      Ψ * Shat.B - PiMatᵀ * S.B = 0 ∧
      (∀ k : m, Ψ * Shat.N k * Phat - PiMatᵀ * S.N k * X = 0) ∧
      Shat.C * Phat - S.C * X = 0 ∧
      ∀ j : p, Phat * Shat.M j * Phat - Xᵀ * S.M j * X = 0 :=
  Iff.rfl

/-- Lagrange function
`\mathfrak{L}(\widehat{A},\widehat{B},\widehat{C},\widehat{N}_k,\widehat{M}_j,
\widehat{P},X,\Lambda_1,\Lambda_2)`
for the constrained $\mathcal{H}_2$ model reduction problem in Section 6.1. -/
def h2Lagrange (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ)
    (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) : ℝ :=
  (Shat.C * Phat * Shat.Cᵀ).trace - 2 * (S.C * X * Shat.Cᵀ).trace +
    ∑ j : p, ((Phat * Shat.M j * Phat * Shat.M j).trace -
      2 * (Xᵀ * S.M j * X * Shat.M j).trace) +
    (Λ₁ᵀ * (Shat.A * Phat + Phat * Shat.Aᵀ +
      ∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ + Shat.B * Shat.Bᵀ)).trace +
    (Λ₂ᵀ * (S.A * X + X * Shat.Aᵀ +
      ∑ k : m, S.N k * X * (Shat.N k)ᵀ + S.B * Shat.Bᵀ)).trace

theorem h2Lagrange_def (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ)
    (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    h2Lagrange S Shat Phat X Λ₁ Λ₂ =
      (Shat.C * Phat * Shat.Cᵀ).trace - 2 * (S.C * X * Shat.Cᵀ).trace +
        ∑ j : p, ((Phat * Shat.M j * Phat * Shat.M j).trace -
          2 * (Xᵀ * S.M j * X * Shat.M j).trace) +
        (Λ₁ᵀ * (Shat.A * Phat + Phat * Shat.Aᵀ +
          ∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ + Shat.B * Shat.Bᵀ)).trace +
        (Λ₂ᵀ * (S.A * X + X * Shat.Aᵀ +
          ∑ k : m, S.N k * X * (Shat.N k)ᵀ + S.B * Shat.Bᵀ)).trace :=
  rfl

end OptimalityDefinitions

/-! ### 2. Frobenius Matrix-Trace Gradient Helpers and Lagrangian Gradients -/

section TraceGradientHelpers

/-- Pointwise addition rule for `HasGradientAt`. -/
theorem hasGradientAt_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f g : F → ℝ} {f' g' x : F}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  have h := ((hf.hasFDerivAt.add hg.hasFDerivAt).congr_fderiv
    (map_add (InnerProductSpace.toDual ℝ F) f' g').symm).hasGradientAt
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

/-- Pointwise subtraction rule for `HasGradientAt`. -/
theorem hasGradientAt_sub {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f g : F → ℝ} {f' g' x : F}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  have h := ((hf.hasFDerivAt.sub hg.hasFDerivAt).congr_fderiv
    (map_sub (InnerProductSpace.toDual ℝ F) f' g').symm).hasGradientAt
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

/-- Constant-multiple rule for `HasGradientAt`. -/
theorem hasGradientAt_const_mul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {f' x : F} (hf : HasGradientAt f f' x) (c : ℝ) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  have h := ((hf.hasFDerivAt.const_smul c).congr_fderiv
    (map_smul (InnerProductSpace.toDual ℝ F) c f').symm).hasGradientAt
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

/-- Right-constant addition rule for `HasGradientAt`. -/
theorem hasGradientAt_add_const {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {f' x : F} (hf : HasGradientAt f f' x) (c : ℝ) :
    HasGradientAt (fun y ↦ f y + c) f' x := by
  have h := (hf.hasFDerivAt.add_const c).hasGradientAt
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

/-- Right-constant subtraction rule for `HasGradientAt`. -/
theorem hasGradientAt_sub_const {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {f' x : F} (hf : HasGradientAt f f' x) (c : ℝ) :
    HasGradientAt (fun y ↦ f y - c) f' x := by
  have h := (hf.hasFDerivAt.sub_const c).hasGradientAt
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

private lemma frobenius_inner_eq_trace_transpose_mul {a b : Type*} [Fintype a] [Fintype b]
    (U V : Matrix a b ℝ) : ⟪U, V⟫_ℝ = (Uᵀ * V).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Frobenius gradient of `Y ↦ tr(A * Y)` is `Aᵀ`. -/
theorem hasGradientAt_trace_mul {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix b a ℝ) (X : Matrix a b ℝ) :
    HasGradientAt (fun Y : Matrix a b ℝ ↦ (A * Y).trace) Aᵀ X := by
  have h : (fun Y : Matrix a b ℝ ↦ (A * Y).trace) = fun Y ↦ (Aᵀ * Yᵀ).trace := by
    ext Y
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.trace_mul_comm]
  rw [h]
  exact hasGradientAt_trace_mul_transpose Aᵀ X

/-- Frobenius gradient of `Y ↦ tr(P * Y * Q * Y)` is `Pᵀ * Xᵀ * Qᵀ + Qᵀ * Xᵀ * Pᵀ`. -/
theorem hasGradientAt_trace_mul_mul_no_transpose {a b : Type*} [Fintype a] [Fintype b]
    (P : Matrix a b ℝ) (Q : Matrix a b ℝ) (X : Matrix b a ℝ) :
    HasGradientAt (fun Y : Matrix b a ℝ ↦ (P * Y * Q * Y).trace)
      (Pᵀ * Xᵀ * Qᵀ + Qᵀ * Xᵀ * Pᵀ) X := by
  have _ : CompleteSpace (Matrix b a ℝ) := inferInstanceAs (CompleteSpace (b → a → ℝ))
  rw [hasGradientAt_iff_isLittleO]
  have hrem : (fun Y : Matrix b a ℝ ↦ (P * Y * Q * Y).trace - (P * X * Q * X).trace -
      ⟪Pᵀ * Xᵀ * Qᵀ + Qᵀ * Xᵀ * Pᵀ, Y - X⟫_ℝ) =
      fun Y ↦ ⟪(P * (Y - X) * Q)ᵀ, Y - X⟫_ℝ := by
    ext Y
    set H := Y - X
    have hY : Y = X + H := (add_sub_cancel X Y).symm
    have h1 : ((Pᵀ * Xᵀ * Qᵀ)ᵀ * H).trace = (P * H * Q * X).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q X (P * H), Matrix.trace_mul_comm (Q * X) (P * H), Matrix.mul_assoc]
    have h2 : ((Qᵀ * Xᵀ * Pᵀ)ᵀ * H).trace = (P * X * Q * H).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    have h3 : ((P * H * Q)ᵀᵀ * H).trace = (P * H * Q * H).trace := by
      rw [Matrix.transpose_transpose]
    have hexp : (P * Y * Q * Y).trace = (P * X * Q * X).trace + (P * X * Q * H).trace +
        (P * H * Q * X).trace + (P * H * Q * H).trace := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc]
      ring
    rw [hexp, inner_add_left, frobenius_inner_eq_trace_transpose_mul (Pᵀ * Xᵀ * Qᵀ) H,
      frobenius_inner_eq_trace_transpose_mul (Qᵀ * Xᵀ * Pᵀ) H,
      frobenius_inner_eq_trace_transpose_mul (P * H * Q)ᵀ H, h1, h2, h3]
    ring
  have hbigO : (fun Y : Matrix b a ℝ ↦ ⟪(P * (Y - X) * Q)ᵀ, Y - X⟫_ℝ) =O[𝓝 X]
      (fun Y ↦ ‖Y - X‖ * ‖Y - X‖) := by
    refine Asymptotics.IsBigO.of_bound (‖P‖ * ‖Q‖) (Eventually.of_forall fun Y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Real.norm_eq_abs]
    have htr : ((P * (Y - X) * Q) * (Y - X)).trace =
        ⟪(P * (Y - X) * Q)ᵀ, Y - X⟫_ℝ := by
      rw [frobenius_inner_eq_trace_transpose_mul, Matrix.transpose_transpose]
    have hnormT : ‖(P * (Y - X) * Q)ᵀ‖ = ‖P * (Y - X) * Q‖ := by
      have hsq : ‖(P * (Y - X) * Q)ᵀ‖ ^ 2 = ‖P * (Y - X) * Q‖ ^ 2 := by
        rw [← frobNormSq_eq_frobenius_norm_sq, ← frobNormSq_eq_frobenius_norm_sq,
          frobNormSq_def, frobNormSq_def, Matrix.transpose_transpose]
        exact Matrix.trace_mul_comm _ _
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    calc |⟪(P * (Y - X) * Q)ᵀ, Y - X⟫_ℝ|
        ≤ ‖(P * (Y - X) * Q)ᵀ‖ * ‖Y - X‖ := abs_real_inner_le_norm _ _
      _ = ‖P * (Y - X) * Q‖ * ‖Y - X‖ := by rw [hnormT]
      _ ≤ (‖P * (Y - X)‖ * ‖Q‖) * ‖Y - X‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖P‖ * ‖Y - X‖) * ‖Q‖) * ‖Y - X‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖P‖ * ‖Q‖ * (‖Y - X‖ * ‖Y - X‖) := by ring
  have h1 : (fun Y : Matrix b a ℝ ↦ ‖Y - X‖) =o[𝓝 X] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id)
  rw [hrem]
  exact hbigO.trans_isLittleO (by
    simpa only [one_mul, Asymptotics.isLittleO_norm_right] using
      h1.mul_isBigO (Asymptotics.isBigO_refl (fun Y ↦ ‖Y - X‖) (𝓝 X)))

/-- Finite-sum rule for `HasGradientAt`. -/
theorem hasGradientAt_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {ι : Type*} (s : Finset ι) {f : ι → F → ℝ} {f' : ι → F} {x : F}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasGradientAt_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact hasGradientAt_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_single_update {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : ι → F → ℝ} {g' : F} {u : ι → F} (i₀ : ι)
    (hg : HasGradientAt (g i₀) g' (u i₀)) :
    HasGradientAt (fun y : F ↦ ∑ i : ι, g i (Function.update u i₀ y i)) g' (u i₀) := by
  have heq : (fun y : F ↦ ∑ i : ι, g i (Function.update u i₀ y i)) =
      fun y : F ↦ g i₀ y + ∑ i ∈ Finset.univ.erase i₀, g i (u i) := by
    ext y
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [heq]
  simpa using hasGradientAt_add_const hg (∑ i ∈ Finset.univ.erase i₀, g i (u i))

end TraceGradientHelpers

section LagrangeGradients

variable {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r]

/-- Gradient of `\mathfrak{L}` with respect to `\widehat{C}` (`\eqref{eq:gradC}`). -/
theorem hasGradientAt_h2Lagrange_C
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    {Phat : Matrix r r ℝ} (hPsymm : Phat.IsSymm) (X : Matrix n r ℝ)
    (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    HasGradientAt (fun Chat' : Matrix p r ℝ ↦
        h2Lagrange S { Shat with C := Chat' } Phat X Λ₁ Λ₂)
      ((2 : ℝ) • (Shat.C * Phat - S.C * X)) Shat.C := by
  classical
  have h1 : HasGradientAt (fun Chat' : Matrix p r ℝ ↦
      ((1 : Matrix p p ℝ) * Chat' * Phat * Chat'ᵀ).trace)
      ((1 : Matrix p p ℝ) * Shat.C * Phat + (1 : Matrix p p ℝ)ᵀ * Shat.C * Phatᵀ) Shat.C :=
    hasGradientAt_trace_mul_mul_transpose 1 Phat Shat.C
  have h1' : HasGradientAt (fun Chat' : Matrix p r ℝ ↦ (Chat' * Phat * Chat'ᵀ).trace)
      ((2 : ℝ) • (Shat.C * Phat)) Shat.C := by
    convert h1 using 1
    · ext Chat'; simp [Matrix.one_mul]
    · simp [hPsymm.eq, two_smul]
  have h2 : HasGradientAt (fun Chat' : Matrix p r ℝ ↦ ((S.C * X) * Chat'ᵀ).trace)
      (S.C * X) Shat.C :=
    hasGradientAt_trace_mul_transpose (S.C * X) Shat.C
  have h12 : HasGradientAt (fun Chat' : Matrix p r ℝ ↦
      (Chat' * Phat * Chat'ᵀ).trace - 2 * ((S.C * X) * Chat'ᵀ).trace)
      ((2 : ℝ) • (Shat.C * Phat) - (2 : ℝ) • (S.C * X)) Shat.C := by
    convert hasGradientAt_sub h1' (hasGradientAt_const_mul h2 (2 : ℝ)) using 1
    ext i j; simp [two_smul]
  have hc := hasGradientAt_add_const h12
    ((∑ j : p, ((Phat * Shat.M j * Phat * Shat.M j).trace -
        2 * (Xᵀ * S.M j * X * Shat.M j).trace)) +
      (Λ₁ᵀ * (Shat.A * Phat + Phat * Shat.Aᵀ +
        ∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ + Shat.B * Shat.Bᵀ)).trace +
      (Λ₂ᵀ * (S.A * X + X * Shat.Aᵀ +
        ∑ k : m, S.N k * X * (Shat.N k)ᵀ + S.B * Shat.Bᵀ)).trace)
  convert hc using 1
  · ext Chat'; simp only [h2Lagrange_def]; ring
  · rw [smul_sub]

theorem gradient_h2Lagrange_C (S : BqoRealization n m p)
    (Shat : BqoRealization r m p)
    {Phat : Matrix r r ℝ} (hPsymm : Phat.IsSymm) (X : Matrix n r ℝ)
    (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    gradient (fun Chat' : Matrix p r ℝ ↦
        h2Lagrange S { Shat with C := Chat' } Phat X Λ₁ Λ₂) Shat.C =
      (2 : ℝ) • (Shat.C * Phat - S.C * X) :=
  (hasGradientAt_h2Lagrange_C S Shat hPsymm X Λ₁ Λ₂).gradient

/-- Gradient of `\mathfrak{L}` with respect to `\widehat{M}_j` (`\eqref{eq:gradM}`). -/
theorem hasGradientAt_h2Lagrange_M [DecidableEq p]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    {Phat : Matrix r r ℝ} (hPsymm : Phat.IsSymm)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (X : Matrix n r ℝ) (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) (j : p) :
    HasGradientAt (fun Mj' : Matrix r r ℝ ↦
        h2Lagrange S { Shat with M := Function.update Shat.M j Mj' } Phat X Λ₁ Λ₂)
      ((2 : ℝ) • (Phat * Shat.M j * Phat - Xᵀ * S.M j * X)) (Shat.M j) := by
  have hj_term : HasGradientAt (fun Mj' : Matrix r r ℝ ↦
      (Phat * Mj' * Phat * Mj').trace - 2 * (Xᵀ * S.M j * X * Mj').trace)
      ((2 : ℝ) • (Phat * Shat.M j * Phat - Xᵀ * S.M j * X)) (Shat.M j) := by
    have h1 := hasGradientAt_trace_mul_mul_no_transpose Phat Phat (Shat.M j)
    have h2 := hasGradientAt_trace_mul (Xᵀ * S.M j * X) (Shat.M j)
    convert hasGradientAt_sub h1 (hasGradientAt_const_mul h2 (2 : ℝ)) using 1
    rw [hPsymm.eq, (hMhat j).eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hM j).eq, smul_sub, two_smul]
    ext a b; simp [Matrix.mul_assoc, two_smul]
  have hsum := hasGradientAt_single_update (u := Shat.M)
    (g := fun j' Mj' ↦ (Phat * Mj' * Phat * Mj').trace - 2 * (Xᵀ * S.M j' * X * Mj').trace)
    j hj_term
  have hc := hasGradientAt_add_const
    (hasGradientAt_add (hasGradientAt_const (c := (Shat.C * Phat * Shat.Cᵀ).trace -
      2 * (S.C * X * Shat.Cᵀ).trace) (Shat.M j)) hsum)
    ((Λ₁ᵀ * (Shat.A * Phat + Phat * Shat.Aᵀ +
        ∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ + Shat.B * Shat.Bᵀ)).trace +
      (Λ₂ᵀ * (S.A * X + X * Shat.Aᵀ +
        ∑ k : m, S.N k * X * (Shat.N k)ᵀ + S.B * Shat.Bᵀ)).trace)
  convert hc using 1
  · ext Mj'; simp only [h2Lagrange_def]; ring
  · simp

theorem gradient_h2Lagrange_M [DecidableEq p] (S : BqoRealization n m p)
    (Shat : BqoRealization r m p)
    {Phat : Matrix r r ℝ} (hPsymm : Phat.IsSymm)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (X : Matrix n r ℝ) (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) (j : p) :
    gradient (fun Mj' : Matrix r r ℝ ↦
        h2Lagrange S { Shat with M := Function.update Shat.M j Mj' } Phat X Λ₁ Λ₂) (Shat.M j) =
      (2 : ℝ) • (Phat * Shat.M j * Phat - Xᵀ * S.M j * X) :=
  (hasGradientAt_h2Lagrange_M S Shat hPsymm hM hMhat X Λ₁ Λ₂ j).gradient

/-- Gradient of `\mathfrak{L}` with respect to `\widehat{P}`. -/
theorem hasGradientAt_h2Lagrange_Phat
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    {Phat : Matrix r r ℝ} (hPsymm : Phat.IsSymm)
    (hMhat : ∀ j, (Shat.M j).IsSymm) (X : Matrix n r ℝ)
    (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    HasGradientAt (fun P' : Matrix r r ℝ ↦ h2Lagrange S Shat P' X Λ₁ Λ₂)
      (Shat.Cᵀ * Shat.C + (2 : ℝ) • ∑ j : p, Shat.M j * Phat * Shat.M j +
        Shat.Aᵀ * Λ₁ + Λ₁ * Shat.A + ∑ k : m, (Shat.N k)ᵀ * Λ₁ * Shat.N k) Phat := by
  have hC : HasGradientAt (fun P' : Matrix r r ℝ ↦ (Shat.C * P' * Shat.Cᵀ).trace)
      (Shat.Cᵀ * Shat.C) Phat := by
    convert hasGradientAt_trace_mul (Shat.Cᵀ * Shat.C) Phat using 1
    · ext P'; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hM : HasGradientAt (fun P' : Matrix r r ℝ ↦
      ∑ j : p, ((P' * Shat.M j * P' * Shat.M j).trace - 2 * (Xᵀ * S.M j * X * Shat.M j).trace))
      ((2 : ℝ) • ∑ j : p, Shat.M j * Phat * Shat.M j) Phat := by
    have hsum := hasGradientAt_sum (Finset.univ : Finset p) fun j _ ↦
      hasGradientAt_sub_const
        (hasGradientAt_trace_mul_mul_no_transpose (Shat.M j) (Shat.M j) Phat)
        (2 * (Xᵀ * S.M j * X * Shat.M j).trace)
    convert hsum using 1
    · ext P'; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.trace_mul_comm (P' * Shat.M j * P') (Shat.M j)]
      simp only [Matrix.mul_assoc]
    · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hMhat j).eq, hPsymm.eq, two_smul]
  have hL1A : HasGradientAt (fun P' : Matrix r r ℝ ↦ (Λ₁ᵀ * (Shat.A * P' + P' * Shat.Aᵀ)).trace)
      (Shat.Aᵀ * Λ₁ + Λ₁ * Shat.A) Phat := by
    convert hasGradientAt_add (hasGradientAt_trace_mul (Λ₁ᵀ * Shat.A) Phat)
      (hasGradientAt_trace_mul_transpose (Λ₁ * Shat.A) Phat) using 1
    · ext P'
      have htr : (Λ₁ᵀ * (P' * Shat.Aᵀ)).trace = (Λ₁ * Shat.A * P'ᵀ).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.trace_mul_comm,
          ← Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.trace_add, htr, ← Matrix.mul_assoc Λ₁ᵀ Shat.A P']
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, add_comm]
  have hL1N : HasGradientAt (fun P' : Matrix r r ℝ ↦
      (Λ₁ᵀ * ∑ k : m, Shat.N k * P' * (Shat.N k)ᵀ).trace)
      (∑ k : m, (Shat.N k)ᵀ * Λ₁ * Shat.N k) Phat := by
    convert hasGradientAt_sum (Finset.univ : Finset m) fun k _ ↦
      hasGradientAt_trace_mul ((Shat.N k)ᵀ * Λ₁ᵀ * Shat.N k) Phat using 1
    · ext P'; rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : (Λ₁ᵀ * (Shat.N k * P' * (Shat.N k)ᵀ)).trace =
          ((Λ₁ᵀ * Shat.N k * P') * (Shat.N k)ᵀ).trace := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
  have hall := hasGradientAt_add_const
    (hasGradientAt_add
      (hasGradientAt_add (hasGradientAt_sub_const hC (2 * (S.C * X * Shat.Cᵀ).trace)) hM)
      (hasGradientAt_add_const (hasGradientAt_add hL1A hL1N) (Λ₁ᵀ * (Shat.B * Shat.Bᵀ)).trace))
    (Λ₂ᵀ * (S.A * X + X * Shat.Aᵀ +
      ∑ k : m, S.N k * X * (Shat.N k)ᵀ + S.B * Shat.Bᵀ)).trace
  convert hall using 1
  · ext P'; simp only [h2Lagrange_def, Matrix.mul_add, Matrix.trace_add]
  · abel

theorem gradient_h2Lagrange_Phat (S : BqoRealization n m p)
    (Shat : BqoRealization r m p) {Phat : Matrix r r ℝ} (hPsymm : Phat.IsSymm)
    (hMhat : ∀ j, (Shat.M j).IsSymm)
    (X : Matrix n r ℝ) (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    gradient (fun P' : Matrix r r ℝ ↦ h2Lagrange S Shat P' X Λ₁ Λ₂) Phat =
      Shat.Cᵀ * Shat.C + (2 : ℝ) • ∑ j : p, Shat.M j * Phat * Shat.M j +
        Shat.Aᵀ * Λ₁ + Λ₁ * Shat.A + ∑ k : m, (Shat.N k)ᵀ * Λ₁ * Shat.N k :=
  (hasGradientAt_h2Lagrange_Phat S Shat hPsymm hMhat X Λ₁ Λ₂).gradient

/-- Counterexample showing that the printed intermediate expression for
`\\nabla_{\\widehat{P}} \\mathfrak{L}` in Section 6.1 (`H2bqo_arxiv.tex:818`), which places a
transpose on `\\Lambda_1` in all three linear terms, differs from the true gradient whenever
`\\Lambda_1` is asymmetric and does not commute with `\\widehat{A}^T`. -/
theorem gradient_h2Lagrange_Phat_asymmetric_counterexample :
    ∃ (S Shat : BqoRealization (Fin 2) (Fin 1) (Fin 1))
      (Phat X Λ₁ Λ₂ : Matrix (Fin 2) (Fin 2) ℝ),
      Phat.IsSymm ∧ (∀ j, (Shat.M j).IsSymm) ∧
      gradient (fun P' : Matrix (Fin 2) (Fin 2) ℝ ↦ h2Lagrange S Shat P' X Λ₁ Λ₂) Phat ≠
        Shat.Cᵀ * Shat.C + (2 : ℝ) • ∑ j : Fin 1, Shat.M j * Phat * Shat.M j +
          Λ₁ᵀ * Shat.A + Shat.Aᵀ * Λ₁ᵀ + ∑ k : Fin 1, (Shat.N k)ᵀ * Λ₁ᵀ * Shat.N k := by
  let Ahat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  let Λ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else 0
  let S : BqoRealization (Fin 2) (Fin 1) (Fin 1) :=
    { A := 0, B := 0, C := 0, N := fun _ ↦ 0, M := fun _ ↦ 0 }
  let Shat : BqoRealization (Fin 2) (Fin 1) (Fin 1) :=
    { A := Ahat, B := 0, C := 0, N := fun _ ↦ 0, M := fun _ ↦ 0 }
  refine ⟨S, Shat, 0, 0, Λ₁, 0, Matrix.isSymm_zero, fun _ ↦ Matrix.isSymm_zero, fun heq ↦ ?_⟩
  rw [gradient_h2Lagrange_Phat S Shat Matrix.isSymm_zero (fun _ ↦ Matrix.isSymm_zero)] at heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
  simp [Shat, Ahat, Λ₁, Matrix.mul_apply, Function.swap] at h01
  norm_num at h01

/-- Gradient of `\mathfrak{L}` with respect to `X`. -/
theorem hasGradientAt_h2Lagrange_X (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ)
    (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    HasGradientAt (fun X' : Matrix n r ℝ ↦ h2Lagrange S Shat Phat X' Λ₁ Λ₂)
      (-(2 : ℝ) • (S.Cᵀ * Shat.C) - (4 : ℝ) • ∑ j : p, S.M j * X * Shat.M j +
        S.Aᵀ * Λ₂ + Λ₂ * Shat.A + ∑ k : m, (S.N k)ᵀ * Λ₂ * Shat.N k) X := by
  have hC : HasGradientAt (fun X' : Matrix n r ℝ ↦ (S.C * X' * Shat.Cᵀ).trace)
      (S.Cᵀ * Shat.C) X := by
    convert hasGradientAt_trace_mul (Shat.Cᵀ * S.C) X using 1
    · ext X'
      have h1 : (S.C * X' * Shat.Cᵀ).trace = ((S.C * X') * Shat.Cᵀ).trace := by
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hMsum : HasGradientAt (fun X' : Matrix n r ℝ ↦
      ∑ j : p, ((Phat * Shat.M j * Phat * Shat.M j).trace -
        2 * (X'ᵀ * S.M j * X' * Shat.M j).trace))
      (-(4 : ℝ) • ∑ j : p, S.M j * X * Shat.M j) X := by
    have hsum := hasGradientAt_sum (Finset.univ : Finset p) fun j _ ↦
      hasGradientAt_sub
        (hasGradientAt_const (c := (Phat * Shat.M j * Phat * Shat.M j).trace) X)
        (hasGradientAt_const_mul
          (hasGradientAt_trace_mul_mul_transpose (S.M j) (Shat.M j) X) (2 : ℝ))
    convert hsum using 1
    · ext X'; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htr : (X'ᵀ * S.M j * X' * Shat.M j).trace = (S.M j * X' * Shat.M j * X'ᵀ).trace := by
        have h1 : (X'ᵀ * S.M j * X' * Shat.M j).trace =
            (X'ᵀ * (S.M j * X' * Shat.M j)).trace := by simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_comm]
      rw [htr]
    · rw [neg_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zero_sub, (hM j).eq, (hMhat j).eq, ← two_smul ℝ]
      ext a b; simp [two_smul]; ring
  have hL2A : HasGradientAt (fun X' : Matrix n r ℝ ↦ (Λ₂ᵀ * (S.A * X' + X' * Shat.Aᵀ)).trace)
      (S.Aᵀ * Λ₂ + Λ₂ * Shat.A) X := by
    convert hasGradientAt_add (hasGradientAt_trace_mul (Λ₂ᵀ * S.A) X)
      (hasGradientAt_trace_mul_transpose (Λ₂ * Shat.A) X) using 1
    · ext X'
      have htr : (Λ₂ᵀ * (X' * Shat.Aᵀ)).trace = (Λ₂ * Shat.A * X'ᵀ).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.trace_mul_comm,
          ← Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.trace_add, htr, ← Matrix.mul_assoc Λ₂ᵀ S.A X']
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, add_comm]
  have hL2N : HasGradientAt (fun X' : Matrix n r ℝ ↦
      (Λ₂ᵀ * ∑ k : m, S.N k * X' * (Shat.N k)ᵀ).trace)
      (∑ k : m, (S.N k)ᵀ * Λ₂ * Shat.N k) X := by
    convert hasGradientAt_sum (Finset.univ : Finset m) fun k _ ↦
      hasGradientAt_trace_mul ((Shat.N k)ᵀ * Λ₂ᵀ * S.N k) X using 1
    · ext X'; rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : (Λ₂ᵀ * (S.N k * X' * (Shat.N k)ᵀ)).trace =
          ((Λ₂ᵀ * S.N k * X') * (Shat.N k)ᵀ).trace := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
  have hall := hasGradientAt_add
    (hasGradientAt_add_const
      (hasGradientAt_add
        (hasGradientAt_sub (hasGradientAt_const (c := (Shat.C * Phat * Shat.Cᵀ).trace) X)
          (hasGradientAt_const_mul hC (2 : ℝ))) hMsum)
      (Λ₁ᵀ * (Shat.A * Phat + Phat * Shat.Aᵀ +
        ∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ + Shat.B * Shat.Bᵀ)).trace)
    (hasGradientAt_add_const (hasGradientAt_add hL2A hL2N) (Λ₂ᵀ * (S.B * Shat.Bᵀ)).trace)
  convert hall using 1
  · ext X'; simp only [h2Lagrange_def, Matrix.mul_add, Matrix.trace_add]
  · ext a b; simp [sub_eq_add_neg, two_smul]; ring

theorem gradient_h2Lagrange_X (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ) (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    gradient (fun X' : Matrix n r ℝ ↦ h2Lagrange S Shat Phat X' Λ₁ Λ₂) X =
      -(2 : ℝ) • (S.Cᵀ * Shat.C) - (4 : ℝ) • ∑ j : p, S.M j * X * Shat.M j +
        S.Aᵀ * Λ₂ + Λ₂ * Shat.A + ∑ k : m, (S.N k)ᵀ * Λ₂ * Shat.N k :=
  (hasGradientAt_h2Lagrange_X S Shat hM hMhat Phat X Λ₁ Λ₂).gradient

/-- Gradient of `\mathfrak{L}` with respect to `\widehat{A}`. -/
theorem hasGradientAt_h2Lagrange_A (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ) (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    HasGradientAt (fun Ahat' : Matrix r r ℝ ↦
        h2Lagrange S { Shat with A := Ahat' } Phat X Λ₁ Λ₂)
      (Λ₁ * Phatᵀ + Λ₁ᵀ * Phat + Λ₂ᵀ * X) Shat.A := by
  have h1 : HasGradientAt (fun Ahat' : Matrix r r ℝ ↦ (Λ₁ᵀ * (Ahat' * Phat)).trace)
      (Λ₁ * Phatᵀ) Shat.A := by
    convert hasGradientAt_trace_mul (Phat * Λ₁ᵀ) Shat.A using 1
    · ext Ahat'
      have htr : (Λ₁ᵀ * (Ahat' * Phat)).trace = ((Λ₁ᵀ * Ahat') * Phat).trace := by
        simp only [Matrix.mul_assoc]
      rw [htr, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have h2 : HasGradientAt (fun Ahat' : Matrix r r ℝ ↦ (Λ₁ᵀ * (Phat * Ahat'ᵀ)).trace)
      (Λ₁ᵀ * Phat) Shat.A := by
    convert hasGradientAt_trace_mul_transpose (Λ₁ᵀ * Phat) Shat.A using 1
    ext Ahat'; simp only [Matrix.mul_assoc]
  have h3 : HasGradientAt (fun Ahat' : Matrix r r ℝ ↦ (Λ₂ᵀ * (X * Ahat'ᵀ)).trace)
      (Λ₂ᵀ * X) Shat.A := by
    convert hasGradientAt_trace_mul_transpose (Λ₂ᵀ * X) Shat.A using 1
    ext Ahat'; simp only [Matrix.mul_assoc]
  have hall := hasGradientAt_add
    (hasGradientAt_const (c := (Shat.C * Phat * Shat.Cᵀ).trace -
      2 * (S.C * X * Shat.Cᵀ).trace +
      ∑ j : p, ((Phat * Shat.M j * Phat * Shat.M j).trace -
        2 * (Xᵀ * S.M j * X * Shat.M j).trace)) Shat.A)
    (hasGradientAt_add
      (hasGradientAt_add_const (hasGradientAt_add h1 h2)
        (Λ₁ᵀ * (∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ + Shat.B * Shat.Bᵀ)).trace)
      (hasGradientAt_add_const h3
        (Λ₂ᵀ * (S.A * X + ∑ k : m, S.N k * X * (Shat.N k)ᵀ + S.B * Shat.Bᵀ)).trace))
  convert hall using 1
  · ext Ahat'; simp only [h2Lagrange_def, Matrix.mul_add, Matrix.trace_add]; ring
  · simp [add_assoc]

theorem gradient_h2Lagrange_A (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ) (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    gradient (fun Ahat' : Matrix r r ℝ ↦
        h2Lagrange S { Shat with A := Ahat' } Phat X Λ₁ Λ₂) Shat.A =
      Λ₁ * Phatᵀ + Λ₁ᵀ * Phat + Λ₂ᵀ * X :=
  (hasGradientAt_h2Lagrange_A S Shat Phat X Λ₁ Λ₂).gradient

/-- Gradient of `\mathfrak{L}` with respect to `\widehat{B}`. -/
theorem hasGradientAt_h2Lagrange_B
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ) (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    HasGradientAt (fun Bhat' : Matrix r m ℝ ↦
        h2Lagrange S { Shat with B := Bhat' } Phat X Λ₁ Λ₂)
      ((Λ₁ + Λ₁ᵀ) * Shat.B + Λ₂ᵀ * S.B) Shat.B := by
  classical
  have h1 : HasGradientAt (fun Bhat' : Matrix r m ℝ ↦ (Λ₁ᵀ * (Bhat' * Bhat'ᵀ)).trace)
      (Λ₁ᵀ * Shat.B + Λ₁ * Shat.B) Shat.B := by
    convert hasGradientAt_trace_mul_mul_transpose Λ₁ᵀ (1 : Matrix m m ℝ) Shat.B using 1
    · ext Bhat'; simp [Matrix.mul_assoc]
    · simp [Matrix.mul_one]
  have h2 : HasGradientAt (fun Bhat' : Matrix r m ℝ ↦ (Λ₂ᵀ * (S.B * Bhat'ᵀ)).trace)
      (Λ₂ᵀ * S.B) Shat.B := by
    convert hasGradientAt_trace_mul_transpose (Λ₂ᵀ * S.B) Shat.B using 1
    ext Bhat'; simp only [Matrix.mul_assoc]
  have hall := hasGradientAt_add
    (hasGradientAt_const (c := (Shat.C * Phat * Shat.Cᵀ).trace -
      2 * (S.C * X * Shat.Cᵀ).trace +
      ∑ j : p, ((Phat * Shat.M j * Phat * Shat.M j).trace -
        2 * (Xᵀ * S.M j * X * Shat.M j).trace)) Shat.B)
    (hasGradientAt_add
      (hasGradientAt_add_const h1 (Λ₁ᵀ * (Shat.A * Phat + Phat * Shat.Aᵀ +
        ∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ)).trace)
      (hasGradientAt_add_const h2 (Λ₂ᵀ * (S.A * X + X * Shat.Aᵀ +
        ∑ k : m, S.N k * X * (Shat.N k)ᵀ)).trace))
  convert hall using 1
  · ext Bhat'; simp only [h2Lagrange_def, Matrix.mul_add, Matrix.trace_add]; ring
  · simp [Matrix.add_mul, add_comm, add_left_comm]

theorem gradient_h2Lagrange_B (S : BqoRealization n m p)
    (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ) (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) :
    gradient (fun Bhat' : Matrix r m ℝ ↦
        h2Lagrange S { Shat with B := Bhat' } Phat X Λ₁ Λ₂) Shat.B =
      (Λ₁ + Λ₁ᵀ) * Shat.B + Λ₂ᵀ * S.B :=
  (hasGradientAt_h2Lagrange_B S Shat Phat X Λ₁ Λ₂).gradient

/-- Gradient of `\mathfrak{L}` with respect to `\widehat{N}_k`. -/
theorem hasGradientAt_h2Lagrange_N [DecidableEq m]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ) (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) (k : m) :
    HasGradientAt (fun Nk' : Matrix r r ℝ ↦
        h2Lagrange S { Shat with N := Function.update Shat.N k Nk' } Phat X Λ₁ Λ₂)
      (Λ₁ᵀ * Shat.N k * Phat + Λ₁ * Shat.N k * Phatᵀ + Λ₂ᵀ * S.N k * X) (Shat.N k) := by
  have hk_term : HasGradientAt (fun Nk' : Matrix r r ℝ ↦
      (Λ₁ᵀ * (Nk' * Phat * Nk'ᵀ)).trace + (Λ₂ᵀ * (S.N k * X * Nk'ᵀ)).trace)
      (Λ₁ᵀ * Shat.N k * Phat + Λ₁ * Shat.N k * Phatᵀ + Λ₂ᵀ * S.N k * X) (Shat.N k) := by
    convert hasGradientAt_add (hasGradientAt_trace_mul_mul_transpose Λ₁ᵀ Phat (Shat.N k))
      (hasGradientAt_trace_mul_transpose (Λ₂ᵀ * S.N k * X) (Shat.N k)) using 1
    · ext Nk'; simp only [Matrix.mul_assoc]
    · simp only [Matrix.transpose_transpose]
  have hsum := hasGradientAt_single_update (u := Shat.N)
    (g := fun k' Nk' ↦ (Λ₁ᵀ * (Nk' * Phat * Nk'ᵀ)).trace + (Λ₂ᵀ * (S.N k' * X * Nk'ᵀ)).trace)
    k hk_term
  have hall := hasGradientAt_add
    (hasGradientAt_const (c := (Shat.C * Phat * Shat.Cᵀ).trace -
      2 * (S.C * X * Shat.Cᵀ).trace +
      ∑ j : p, ((Phat * Shat.M j * Phat * Shat.M j).trace -
        2 * (Xᵀ * S.M j * X * Shat.M j).trace) +
      (Λ₁ᵀ * (Shat.A * Phat + Phat * Shat.Aᵀ + Shat.B * Shat.Bᵀ)).trace +
      (Λ₂ᵀ * (S.A * X + X * Shat.Aᵀ + S.B * Shat.Bᵀ)).trace) (Shat.N k))
    hsum
  convert hall using 1
  · ext Nk'
    simp only [h2Lagrange_def, Matrix.mul_add, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_sum,
      Finset.sum_add_distrib]
    abel
  · simp

theorem gradient_h2Lagrange_N [DecidableEq m] (S : BqoRealization n m p)
    (Shat : BqoRealization r m p)
    (Phat : Matrix r r ℝ) (X : Matrix n r ℝ) (Λ₁ : Matrix r r ℝ) (Λ₂ : Matrix n r ℝ) (k : m) :
    gradient (fun Nk' : Matrix r r ℝ ↦
        h2Lagrange S { Shat with N := Function.update Shat.N k Nk' } Phat X Λ₁ Λ₂) (Shat.N k) =
      Λ₁ᵀ * Shat.N k * Phat + Λ₁ * Shat.N k * Phatᵀ + Λ₂ᵀ * S.N k * X :=
  (hasGradientAt_h2Lagrange_N S Shat Phat X Λ₁ Λ₂ k).gradient

end LagrangeGradients

end Papers.arxiv_2607_19507
