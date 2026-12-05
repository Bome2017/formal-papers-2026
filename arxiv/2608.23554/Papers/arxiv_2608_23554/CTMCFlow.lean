module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.Remasking
public import PaperLib.Probability.MarkovProcess.RateEvolution

import Mathlib.Analysis.Calculus.MeanValue

/-!
# CTMC Semigroup Bridges, Flow Equivalence, and Forward Kolmogorov Equations

This module connects the single-coordinate and product transition kernels of `Setup.lean` and
`Remasking.lean` (`uniformTransition`, `remaskTransition`, `productTransition`) to the canonical
continuous-time Markov chain machinery in `PaperLib.Probability.MarkovProcess`:

1. **Exponential semigroup identification**:
   - `eq_exp_smul_of_hasDerivAt`: uniqueness of differentiable solutions to
     $\frac{\mathrm{d}}{\mathrm{d}t} P_t = P_t Q$, $P_0 = I$, via
     $s \mapsto P_s \exp((t - s) Q)$.
   - `uniformTransition_eq_exp` and `remaskTransition_eq_exp`: exact identification of
     `uniformTransition S t` and `remaskTransition S pM t` with `NormedSpace.exp (t • Q)`.
   - `hasDerivAt_exp_smul_apply` and `hasDerivAt_exp_smul_left_apply`: entrywise forward and
     backward Kolmogorov derivatives for `NormedSpace.exp (t • Q)`.

## Main declarations

- `Papers.arxiv_2608_23554.eq_exp_smul_of_hasDerivAt`,
  `Papers.arxiv_2608_23554.uniformTransition_eq_exp`,
  `Papers.arxiv_2608_23554.remaskTransition_eq_exp`,
  `Papers.arxiv_2608_23554.hasDerivAt_exp_smul_apply`,
  `Papers.arxiv_2608_23554.hasDerivAt_exp_smul_left_apply`.

## Source correspondence

- `setting.tex`:
  - Definition 1 (`\label{def:ctmc}`, lines 10–29) and Forward Process (lines 31–55):
    `uniformTransition_eq_exp`, `remaskTransition_eq_exp`.
- `appendix/proofs_main.tex`:
  - Section C.1 (lines 69–145): `eq_exp_smul_of_hasDerivAt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Matrix Exponential Identification for Forward Transition Semigroups -/

section MatrixExpBridges

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Entrywise derivative of `s ↦ NormedSpace.exp (s • Q)` is `(exp (s • Q) * Q) a b`. -/
theorem hasDerivAt_exp_smul_apply (Q : Matrix S S ℝ) (t : ℝ) (a b : S) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Q) a b)
      ((NormedSpace.exp (t • Q) * Q) a b) t := by
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Q)) (NormedSpace.exp (t • Q) * Q) t :=
    Matrix.hasDerivAt_exp_smul Q t
  exact HasFDerivAtFilter.of_isLittleOTVS ((h1.isLittleOTVS.proj a).proj b)

/-- Entrywise backward derivative of `s ↦ NormedSpace.exp (s • Q)` is `(Q * exp (s • Q)) a b`. -/
theorem hasDerivAt_exp_smul_left_apply (Q : Matrix S S ℝ) (t : ℝ) (a b : S) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Q) a b)
      ((Q * NormedSpace.exp (t • Q)) a b) t := by
  rw [← Matrix.exp_smul_mul_self Q t]
  exact hasDerivAt_exp_smul_apply Q t a b

/-- Entrywise derivative of `s ↦ NormedSpace.exp ((t - s) • Q)` is `-(Q * exp ((t - s) • Q))`. -/
private lemma hasDerivAt_exp_sub_smul_apply (Q : Matrix S S ℝ) (t s : ℝ) (a b : S) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • Q) a b)
      (-(Q * NormedSpace.exp ((t - s) • Q)) a b) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub t
  have h2 := (hasDerivAt_exp_smul_left_apply Q (t - s) a b).comp s h1
  convert h2 using 1
  · ext r; rfl
  · simp

/-- **Uniqueness of matrix-valued Kolmogorov forward solutions**:
if $P : \mathbb{R} \to \mathrm{Matrix}\, S\, S\, \mathbb{R}$ satisfies $P_0 = I$ and
$\frac{\mathrm{d}}{\mathrm{d}s} P_s(a, b) = (P_s Q)(a, b)$ for all $s \in \mathbb{R}$, then
$P_t = \exp(t Q)$ for every $t \in \mathbb{R}$. -/
theorem eq_exp_smul_of_hasDerivAt (Q : Matrix S S ℝ) (P : ℝ → Matrix S S ℝ)
    (hP0 : P 0 = 1)
    (hP : ∀ (s : ℝ) (a b : S), HasDerivAt (fun r ↦ P r a b) ((P s * Q) a b) s)
    (t : ℝ) :
    P t = NormedSpace.exp (t • Q) := by
  ext a b
  let F : ℝ → ℝ := fun s ↦ (P s * NormedSpace.exp ((t - s) • Q)) a b
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have hsum : HasDerivAt (fun r ↦ ∑ c : S, P r a c * NormedSpace.exp ((t - r) • Q) c b)
        (∑ c : S, (((P s * Q) a c) * NormedSpace.exp ((t - s) • Q) c b +
          P s a c * (-(Q * NormedSpace.exp ((t - s) • Q)) c b))) s :=
      HasDerivAt.fun_sum fun c _ ↦
        (hP s a c).mul (hasDerivAt_exp_sub_smul_apply Q t s c b)
    convert hsum using 1
    · ext r
      exact Matrix.mul_apply
    · simp only [Matrix.mul_apply, mul_neg, sum_add_distrib, ← sum_neg_distrib, sum_mul, mul_sum,
        mul_assoc]
      rw [sum_comm]
      simp
  have hconst : F t = F 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hF_deriv s).differentiableAt)
    (fun s ↦ (hF_deriv s).deriv) t 0
  have hFt : F t = P t a b := by
    simp [F, sub_self, NormedSpace.exp_zero]
  have hF0 : F 0 = NormedSpace.exp (t • Q) a b := by
    simp [F, hP0]
  rw [← hFt, hconst, hF0]

/-- `uniformTransition S t` equals the matrix exponential
$\exp(t \, \mathrm{coordRateMatrix}(\mathcal{Q}_{\mathrm{unif}}))$. -/
theorem uniformTransition_eq_exp (S : ℕ) [NeZero S] (t : ℝ) :
    uniformTransition S t = NormedSpace.exp (t • coordRateMatrix (uniformQtok S)) :=
  eq_exp_smul_of_hasDerivAt (coordRateMatrix (uniformQtok S)) (uniformTransition S)
    (uniformTransition_zero S) (hasDerivAt_uniformTransition S) t

/-- `remaskTransition S pM t` equals the matrix exponential
$\exp(t \, \mathrm{coordRateMatrix}(\mathcal{Q}_{\mathrm{remask}}))$ for all $p_M \le 1$. -/
theorem remaskTransition_eq_exp (S : ℕ) [NeZero S] {pM : ℝ} (hp1 : pM ≤ 1) (t : ℝ) :
    remaskTransition S pM t = NormedSpace.exp (t • coordRateMatrix (remaskQtok S pM)) :=
  eq_exp_smul_of_hasDerivAt (coordRateMatrix (remaskQtok S pM)) (remaskTransition S pM)
    (remaskTransition_zero S pM) (hasDerivAt_remaskTransition S hp1) t

/-- **Infinitesimal transition asymptotics (`\label{def:ctmc}`, `setting.tex`, line 16)**:
at $\Delta t = 0$, the derivative of $\Delta t \mapsto \exp(\Delta t \, Q)(x, y)$ equals $Q(x, y)$,
i.e., $\exp(\Delta t \, Q)(x, y) = \mathbf{1}\{y = x\} + Q(x, y) \Delta t + o(\Delta t)$ as
$\Delta t \to 0$. -/
theorem hasDerivAt_exp_smul_zero_apply (Q : Matrix S S ℝ) (x y : S) :
    HasDerivAt (fun Δt : ℝ ↦ NormedSpace.exp (Δt • Q) x y) (Q x y) 0 := by
  have h := hasDerivAt_exp_smul_apply Q 0 x y
  simpa [NormedSpace.exp_zero] using h

end MatrixExpBridges

end Papers.arxiv_2608_23554
