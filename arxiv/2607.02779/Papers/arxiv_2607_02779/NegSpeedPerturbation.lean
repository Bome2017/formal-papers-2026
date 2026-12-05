module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia R. Weatherley, Adrianne L. Jenner,
   Michael C. Dallaston, "Invading and receding travelling waves of the Fisher-KPP equation with
   a mass-conserving, moving boundary", arXiv:2607.02779, https://arxiv.org/abs/2607.02779v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Large Negative Wave-Speed Perturbation Expansion ($c \to -\infty$)

This module formalizes the $c \to -\infty$ asymptotic perturbation analysis of the phase-plane ODE
$$
W(U) \frac{\mathrm{d}W}{\mathrm{d}U} = -c W(U) - U(1 - U), \qquad W(1) = 0,
$$
and the resulting mass-conserving boundary-condition matching $W(U^*) = -c U^*$ for the
nondimensional Fisher–KPP moving-boundary model:

1. Order-by-order expansion
   $W(U) = c W_0(U) + W_1(U) + c^{-1} W_2(U) + c^{-2} W_3(U) + c^{-3} W_4(U) + \mathcal{O}(c^{-4})$
   and uniqueness of the coefficients $W_0, \dots, W_4$ from the perturbation ODEs and $W_k(1) = 0$.
2. Exact ODE residual identity and $\mathcal{O}(c^{-4})$ residual bound for the
   $\mathcal{O}(c^{-3})$ truncation `negPertTrunc3`.
3. Coefficient matching $U^* = -\sqrt{2}\,c + \frac{1}{3} + \mathcal{O}(c^{-1})$, IVT existence
   of a root $U^*(c) > 1$ of $-c U^* = W_{\mathrm{tr}}(c, U^*)$ for sufficiently negative $c$,
   and asymptotic inversion $c = -U^*/\sqrt{2} + 1/(3\sqrt{2}) + \mathcal{O}(1/U^*)$.

## Main declarations

* `Papers.arxiv_2607_02779.negPertW0`, `Papers.arxiv_2607_02779.negPertW1`,
  `Papers.arxiv_2607_02779.negPertW2`, `Papers.arxiv_2607_02779.negPertW3`,
  `Papers.arxiv_2607_02779.negPertW4`, `Papers.arxiv_2607_02779.negPertTrunc1`,
  `Papers.arxiv_2607_02779.negPertTrunc3`
* `Papers.arxiv_2607_02779.negPertW0_eq_of_ode`,
  `Papers.arxiv_2607_02779.negPertW1_eq_zero_of_ode`,
  `Papers.arxiv_2607_02779.negPertW2_eq_of_ode`,
  `Papers.arxiv_2607_02779.negPertW3_eq_zero_of_ode`,
  `Papers.arxiv_2607_02779.negPertW4_eq_of_ode`
* `Papers.arxiv_2607_02779.negPertTrunc3_ode_residual`,
  `Papers.arxiv_2607_02779.negPertTrunc3_ode_residual_isBigO`
* `Papers.arxiv_2607_02779.negPertFront_coeff_unique`,
  `Papers.arxiv_2607_02779.negPertFront_coeff_unique_of_isBigO`,
  `Papers.arxiv_2607_02779.exists_negPertTrunc3_root_isBigO`,
  `Papers.arxiv_2607_02779.negPertFront_inversion`

## Source correspondence

Formalizes Section 2.3 of
Georgia R. Weatherley, Adrianne L. Jenner, and Michael C. Dallaston,
*Invading and receding travelling waves of the Fisher-KPP equation with a mass-conserving,
moving boundary* (`arXiv:2607.02779`).

## Formalization Notes

None.
-/

public section

open Filter Topology Asymptotics

namespace Papers.arxiv_2607_02779

/-! ### 1. Coefficients and truncations for $c \to -\infty$ -/

/-- Leading-order ($\mathcal{O}(c)$) coefficient $W_0(U) = 1 - U$ in the $c \to -\infty$
perturbation expansion of $W(U)$. -/
def negPertW0 (U : ℝ) : ℝ := 1 - U

/-- First-order ($\mathcal{O}(1)$) coefficient $W_1(U) = 0$ in the $c \to -\infty$
perturbation expansion of $W(U)$. -/
def negPertW1 (_ : ℝ) : ℝ := 0

/-- Second-order ($\mathcal{O}(c^{-1})$) coefficient $W_2(U) = -U^2 / 2 + 1 / 2$ in the
$c \to -\infty$ perturbation expansion of $W(U)$. -/
noncomputable def negPertW2 (U : ℝ) : ℝ := -U ^ 2 / 2 + 1 / 2

/-- Third-order ($\mathcal{O}(c^{-2})$) coefficient $W_3(U) = 0$ in the $c \to -\infty$
perturbation expansion of $W(U)$. -/
def negPertW3 (_ : ℝ) : ℝ := 0

/-- Fourth-order ($\mathcal{O}(c^{-3})$) coefficient $W_4(U) = U^2 / 4 + U^3 / 6 - 5 / 12$
in the $c \to -\infty$ perturbation expansion of $W(U)$. -/
noncomputable def negPertW4 (U : ℝ) : ℝ := U ^ 2 / 4 + U ^ 3 / 6 - 5 / 12

/-- The $\mathcal{O}(c^{-1})$ truncation $c W_0(U) + c^{-1} W_2(U)$ of the $c \to -\infty$
perturbation expansion of $W(U)$. -/
noncomputable def negPertTrunc1 (c U : ℝ) : ℝ := c * negPertW0 U + negPertW2 U / c

/-- The $\mathcal{O}(c^{-3})$ truncation $c W_0(U) + c^{-1} W_2(U) + c^{-3} W_4(U)$ of the
$c \to -\infty$ perturbation expansion of $W(U)$. -/
noncomputable def negPertTrunc3 (c U : ℝ) : ℝ :=
  c * negPertW0 U + negPertW2 U / c + negPertW4 U / c ^ 3

lemma negPertW0_def (U : ℝ) : negPertW0 U = 1 - U := by rfl

lemma negPertW1_def (U : ℝ) : negPertW1 U = 0 := by rfl

lemma negPertW2_def (U : ℝ) : negPertW2 U = -U ^ 2 / 2 + 1 / 2 := by rfl

lemma negPertW3_def (U : ℝ) : negPertW3 U = 0 := by rfl

lemma negPertW4_def (U : ℝ) : negPertW4 U = U ^ 2 / 4 + U ^ 3 / 6 - 5 / 12 := by rfl

lemma negPertTrunc1_def (c U : ℝ) :
    negPertTrunc1 c U = c * negPertW0 U + negPertW2 U / c := by
  rfl

lemma negPertTrunc3_def (c U : ℝ) :
    negPertTrunc3 c U = c * negPertW0 U + negPertW2 U / c + negPertW4 U / c ^ 3 := by
  rfl

@[simp]
lemma negPertW0_one : negPertW0 1 = 0 := by
  rw [negPertW0_def]
  ring

@[simp]
lemma negPertW1_eq_zero (U : ℝ) : negPertW1 U = 0 := by
  rw [negPertW1_def]

@[simp]
lemma negPertW2_one : negPertW2 1 = 0 := by
  rw [negPertW2_def]
  ring

@[simp]
lemma negPertW3_eq_zero (U : ℝ) : negPertW3 U = 0 := by
  rw [negPertW3_def]

@[simp]
lemma negPertW4_one : negPertW4 1 = 0 := by
  rw [negPertW4_def]
  ring

@[simp]
lemma negPertTrunc1_one (c : ℝ) : negPertTrunc1 c 1 = 0 := by
  rw [negPertTrunc1_def, negPertW0_one, negPertW2_one]
  ring

@[simp]
lemma negPertTrunc3_one (c : ℝ) : negPertTrunc3 c 1 = 0 := by
  rw [negPertTrunc3_def, negPertW0_one, negPertW2_one, negPertW4_one]
  ring

/-! ### 2. Derivatives, perturbation ODEs, and uniqueness -/

/-- Derivative of `negPertW0`. -/
lemma hasDerivAt_negPertW0 (U : ℝ) : HasDerivAt negPertW0 (-1) U := by
  have h : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (0 - 1) U :=
    (hasDerivAt_const U (1 : ℝ)).sub (hasDerivAt_id U)
  have hfn : (fun x : ℝ ↦ (1 : ℝ) - x) = negPertW0 := by
    ext x
    rw [negPertW0_def]
  rw [hfn] at h
  convert h using 1
  ring

/-- Derivative of `negPertW2`. -/
lemma hasDerivAt_negPertW2 (U : ℝ) : HasDerivAt negPertW2 (-U) U := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2 + 1 / 2)
      (-((2 : ℕ) * U ^ (2 - 1)) / 2 + 0) U :=
    (((hasDerivAt_pow 2 U).neg).div_const 2).add (hasDerivAt_const U (1 / 2 : ℝ))
  have hfn : (fun x : ℝ ↦ -x ^ 2 / 2 + 1 / 2) = negPertW2 := by
    ext x
    rw [negPertW2_def]
  rw [hfn] at h1
  convert h1 using 1
  ring

/-- Derivative of `negPertW4`. -/
lemma hasDerivAt_negPertW4 (U : ℝ) :
    HasDerivAt negPertW4 (U / 2 + U ^ 2 / 2) U := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4 + x ^ 3 / 6 - 5 / 12)
      (((2 : ℕ) * U ^ (2 - 1)) / 4 + ((3 : ℕ) * U ^ (3 - 1)) / 6 - 0) U :=
    (((hasDerivAt_pow 2 U).div_const 4).add ((hasDerivAt_pow 3 U).div_const 6)).sub
      (hasDerivAt_const U (5 / 12 : ℝ))
  have hfn : (fun x : ℝ ↦ x ^ 2 / 4 + x ^ 3 / 6 - 5 / 12) = negPertW4 := by
    ext x
    rw [negPertW4_def]
  rw [hfn] at h1
  convert h1 using 1
  ring

/-- Derivative of `negPertTrunc3 c` with respect to `U`. -/
lemma hasDerivAt_negPertTrunc3 (c U : ℝ) :
    HasDerivAt (negPertTrunc3 c)
      (c * (-1) + (-U) / c + (U / 2 + U ^ 2 / 2) / c ^ 3) U := by
  have h := (((hasDerivAt_negPertW0 U).const_mul c).add
    ((hasDerivAt_negPertW2 U).div_const c)).add
    ((hasDerivAt_negPertW4 U).div_const (c ^ 3))
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ negPertTrunc3_def c x)

/-- `negPertW0` satisfies the $\mathcal{O}(c^2)$ perturbation ODE $W_0 (W_0' + 1) = 0$. -/
theorem negPertW0_ode (U : ℝ) :
    negPertW0 U * (deriv negPertW0 U + 1) = 0 := by
  rw [(hasDerivAt_negPertW0 U).deriv]
  ring

/-- `negPertW1` satisfies the $\mathcal{O}(c)$ perturbation ODE $(1 - U) W_1'(U) = 0$. -/
theorem negPertW1_ode (U : ℝ) :
    (1 - U) * deriv negPertW1 U = 0 := by
  have hfn : (fun _ : ℝ ↦ (0 : ℝ)) = negPertW1 := by
    ext x
    rw [negPertW1_def]
  have h : HasDerivAt negPertW1 0 U := by
    rw [← hfn]
    exact hasDerivAt_const U (0 : ℝ)
  rw [h.deriv, mul_zero]

/-- `negPertW2` satisfies the $\mathcal{O}(1)$ perturbation ODE
$(1 - U) W_2'(U) + U (1 - U) = 0$. -/
theorem negPertW2_ode (U : ℝ) :
    (1 - U) * deriv negPertW2 U + U * (1 - U) = 0 := by
  rw [(hasDerivAt_negPertW2 U).deriv]
  ring

/-- `negPertW3` satisfies the $\mathcal{O}(c^{-1})$ perturbation ODE $(1 - U) W_3'(U) = 0$. -/
theorem negPertW3_ode (U : ℝ) :
    (1 - U) * deriv negPertW3 U = 0 := by
  have hfn : (fun _ : ℝ ↦ (0 : ℝ)) = negPertW3 := by
    ext x
    rw [negPertW3_def]
  have h : HasDerivAt negPertW3 0 U := by
    rw [← hfn]
    exact hasDerivAt_const U (0 : ℝ)
  rw [h.deriv, mul_zero]

/-- `negPertW4` satisfies the $\mathcal{O}(c^{-2})$ perturbation ODE
$(1 - U) W_4'(U) + W_2(U) W_2'(U) = 0$. -/
theorem negPertW4_ode (U : ℝ) :
    (1 - U) * deriv negPertW4 U + negPertW2 U * deriv negPertW2 U = 0 := by
  rw [(hasDerivAt_negPertW4 U).deriv, (hasDerivAt_negPertW2 U).deriv, negPertW2_def]
  ring

private lemma eq_of_deriv_eq_of_one {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h1 : f 1 = g 1) (hd : ∀ U ≠ 1, deriv f U = deriv g U) :
    ∀ U, f U = g U := by
  have hdiff : Differentiable ℝ (fun x ↦ f x - g x) := hf.sub hg
  have hcont : Continuous (fun x ↦ f x - g x) := hdiff.continuous
  have hzero_ne : ∀ U ≠ 1, deriv (fun x ↦ f x - g x) U = 0 := by
    intro U hU
    have hsub : HasDerivAt (fun x ↦ f x - g x) (deriv f U - deriv g U) U :=
      (hf U).hasDerivAt.sub (hg U).hasDerivAt
    rw [hsub.deriv, hd U hU, sub_self]
  have hleft : ∀ U < 1, f U - g U = f 1 - g 1 := by
    intro U hU
    have ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun x ↦ f x - g x) hU
      hcont.continuousOn (hdiff.differentiableOn.mono Set.Ioo_subset_Icc_self)
    have hξne : ξ ≠ 1 := ne_of_lt hξ.2
    rw [hzero_ne ξ hξne] at hslope
    have hsub : 1 - U ≠ 0 := sub_ne_zero.mpr (ne_of_gt hU)
    have hnum : (f 1 - g 1) - (f U - g U) = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right hsub
    linarith
  have hright : ∀ U > 1, f U - g U = f 1 - g 1 := by
    intro U hU
    have ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun x ↦ f x - g x) hU
      hcont.continuousOn (hdiff.differentiableOn.mono Set.Ioo_subset_Icc_self)
    have hξne : ξ ≠ 1 := ne_of_gt hξ.1
    rw [hzero_ne ξ hξne] at hslope
    have hsub : U - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hU)
    have hnum : (f U - g U) - (f 1 - g 1) = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right hsub
    linarith
  intro U
  rcases lt_trichotomy U 1 with hU | rfl | hU
  · linarith [hleft U hU, h1]
  · exact h1
  · linarith [hright U hU, h1]

/-- Uniqueness of the non-trivial leading branch $W_0(U) = 1 - U$ from $W_0(1) = 0$ and
$W_0'(U) = -1$ (the non-trivial branch of $W_0(W_0' + 1) = 0$). -/
theorem negPertW0_eq_of_ode {W0 : ℝ → ℝ} (hdiff : Differentiable ℝ W0)
    (hbc : W0 1 = 0) (hode : ∀ U, deriv W0 U = -1) :
    ∀ U, W0 U = negPertW0 U := by
  refine eq_of_deriv_eq_of_one hdiff (fun U ↦ (hasDerivAt_negPertW0 U).differentiableAt) ?_ ?_
  · rw [hbc, negPertW0_one]
  · intro U _
    rw [hode U, (hasDerivAt_negPertW0 U).deriv]

/-- Uniqueness of $W_1 \equiv 0$ from $(1 - U) W_1'(U) = 0$ and $W_1(1) = 0$. -/
theorem negPertW1_eq_zero_of_ode {W1 : ℝ → ℝ} (hdiff : Differentiable ℝ W1)
    (hbc : W1 1 = 0) (hode : ∀ U, (1 - U) * deriv W1 U = 0) :
    ∀ U, W1 U = negPertW1 U := by
  have hfn : (fun _ : ℝ ↦ (0 : ℝ)) = negPertW1 := by
    ext x
    rw [negPertW1_def]
  refine eq_of_deriv_eq_of_one hdiff ?_ ?_ ?_
  · rw [← hfn]
    exact differentiable_const (0 : ℝ)
  · rw [hbc, negPertW1_eq_zero]
  · intro U hU
    have hne : 1 - U ≠ 0 := sub_ne_zero.mpr hU.symm
    have hd : deriv W1 U = 0 := (mul_eq_zero.mp (hode U)).resolve_left hne
    rw [hd, ← hfn, (hasDerivAt_const U (0 : ℝ)).deriv]

/-- Uniqueness of $W_2(U) = -U^2/2 + 1/2$ from $(1 - U) W_2'(U) + U(1 - U) = 0$ and
$W_2(1) = 0$. -/
theorem negPertW2_eq_of_ode {W2 : ℝ → ℝ} (hdiff : Differentiable ℝ W2)
    (hbc : W2 1 = 0) (hode : ∀ U, (1 - U) * deriv W2 U + U * (1 - U) = 0) :
    ∀ U, W2 U = negPertW2 U := by
  refine eq_of_deriv_eq_of_one hdiff (fun U ↦ (hasDerivAt_negPertW2 U).differentiableAt) ?_ ?_
  · rw [hbc, negPertW2_one]
  · intro U hU
    have hne : 1 - U ≠ 0 := sub_ne_zero.mpr hU.symm
    have hfac : (1 - U) * (deriv W2 U + U) = 0 := by linarith [hode U]
    have hd : deriv W2 U = -U := by linarith [(mul_eq_zero.mp hfac).resolve_left hne]
    rw [hd, (hasDerivAt_negPertW2 U).deriv]

/-- Uniqueness of $W_3 \equiv 0$ from $(1 - U) W_3'(U) = 0$ and $W_3(1) = 0$. -/
theorem negPertW3_eq_zero_of_ode {W3 : ℝ → ℝ} (hdiff : Differentiable ℝ W3)
    (hbc : W3 1 = 0) (hode : ∀ U, (1 - U) * deriv W3 U = 0) :
    ∀ U, W3 U = negPertW3 U :=
  negPertW1_eq_zero_of_ode hdiff hbc hode

/-- Uniqueness of $W_4(U) = U^2/4 + U^3/6 - 5/12$ from
$(1 - U) W_4'(U) + W_2(U) W_2'(U) = 0$ and $W_4(1) = 0$. -/
theorem negPertW4_eq_of_ode {W4 : ℝ → ℝ} (hdiff : Differentiable ℝ W4)
    (hbc : W4 1 = 0)
    (hode : ∀ U, (1 - U) * deriv W4 U + negPertW2 U * deriv negPertW2 U = 0) :
    ∀ U, W4 U = negPertW4 U := by
  refine eq_of_deriv_eq_of_one hdiff (fun U ↦ (hasDerivAt_negPertW4 U).differentiableAt) ?_ ?_
  · rw [hbc, negPertW4_one]
  · intro U hU
    have hne : 1 - U ≠ 0 := sub_ne_zero.mpr hU.symm
    have h2 := hode U
    rw [(hasDerivAt_negPertW2 U).deriv, negPertW2_def] at h2
    have hfac : (1 - U) * (deriv W4 U - (U / 2 + U ^ 2 / 2)) = 0 := by linarith
    have hd : deriv W4 U = U / 2 + U ^ 2 / 2 := by
      linarith [(mul_eq_zero.mp hfac).resolve_left hne]
    rw [hd, (hasDerivAt_negPertW4 U).deriv]

/-! ### 3. Truncation ODE residual -/

/-- Exact ODE residual identity for the $\mathcal{O}(c^{-3})$ truncation `negPertTrunc3`:
for every $c \ne 0$ and $U \in \mathbb{R}$,
$$
W_{\mathrm{tr}}(U) W_{\mathrm{tr}}'(U) + c W_{\mathrm{tr}}(U) + U (1 - U)
  = \frac{W_2(U) W_4'(U) + W_4(U) W_2'(U)}{c^4} + \frac{W_4(U) W_4'(U)}{c^6}.
$$ -/
theorem negPertTrunc3_ode_residual {c : ℝ} (hc : c ≠ 0) (U : ℝ) :
    negPertTrunc3 c U * deriv (negPertTrunc3 c) U + c * negPertTrunc3 c U + U * (1 - U) =
      (negPertW2 U * deriv negPertW4 U + negPertW4 U * deriv negPertW2 U) / c ^ 4 +
        (negPertW4 U * deriv negPertW4 U) / c ^ 6 := by
  rw [(hasDerivAt_negPertTrunc3 c U).deriv, (hasDerivAt_negPertW2 U).deriv,
    (hasDerivAt_negPertW4 U).deriv, negPertTrunc3_def, negPertW0_def, negPertW2_def, negPertW4_def]
  field_simp [hc]
  ring

/-- For each fixed $U \in \mathbb{R}$, the ODE residual of `negPertTrunc3 c` is
$\mathcal{O}(c^{-4})$ as $c \to -\infty$. -/
theorem negPertTrunc3_ode_residual_isBigO (U : ℝ) :
    (fun c : ℝ ↦
      negPertTrunc3 c U * deriv (negPertTrunc3 c) U + c * negPertTrunc3 c U + U * (1 - U))
      =O[atBot] (fun c : ℝ ↦ 1 / c ^ 4) := by
  set A : ℝ := negPertW2 U * deriv negPertW4 U + negPertW4 U * deriv negPertW2 U
  set B : ℝ := negPertW4 U * deriv negPertW4 U
  rw [Asymptotics.isBigO_iff]
  refine ⟨|A| + |B|, ?_⟩
  filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with c hc
  have hc_ne : c ≠ 0 := by linarith
  have hc4_pos : (0 : ℝ) < c ^ 4 := by positivity
  rw [negPertTrunc3_ode_residual hc_ne U, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |A / c ^ 4 + B / c ^ 6| ≤ |A / c ^ 4| + |B / c ^ 6| := abs_add_le _ _
  have h2 : |A / c ^ 4| = |A| * (1 / c ^ 4) := by
    rw [abs_div, abs_of_pos hc4_pos, div_eq_mul_inv, one_div]
  have h3 : |B / c ^ 6| ≤ |B| * (1 / c ^ 4) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < c ^ 6)]
    have hle : (1 : ℝ) / c ^ 6 ≤ 1 / c ^ 4 := by
      rw [one_div_le_one_div (by positivity) hc4_pos]
      have hc2 : 1 ≤ c ^ 2 := by nlinarith
      nlinarith
    calc |B| / c ^ 6 = |B| * (1 / c ^ 6) := by ring
      _ ≤ |B| * (1 / c ^ 4) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have h4 : |1 / c ^ 4| = 1 / c ^ 4 := abs_of_pos (by positivity)
  rw [h4]
  linarith

/-! ### 4. Boundary-condition matching, IVT root, and asymptotic inversion -/

/-- Equivalent simplified form of the boundary-condition equation
$-c U^* = W_{\mathrm{tr}}(c, U^*)$ for $c \ne 0$. -/
lemma negPertTrunc3_bc_iff {c : ℝ} (hc : c ≠ 0) (U : ℝ) :
    -c * U = negPertTrunc3 c U ↔
      c + (1 - U ^ 2) / (2 * c) + (U ^ 2 / 4 + U ^ 3 / 6 - 5 / 12) / c ^ 3 = 0 := by
  rw [negPertTrunc3_def, negPertW0_def, negPertW2_def, negPertW4_def]
  have heq : c * (1 - U) + (-U ^ 2 / 2 + 1 / 2) / c +
      (U ^ 2 / 4 + U ^ 3 / 6 - 5 / 12) / c ^ 3 + c * U =
      c + (1 - U ^ 2) / (2 * c) + (U ^ 2 / 4 + U ^ 3 / 6 - 5 / 12) / c ^ 3 := by
    field_simp [hc]
    ring
  constructor <;> intro h <;> linarith

/-- Exact algebraic decomposition of the truncated boundary-condition residual
$W_{\mathrm{tr}}(c, u_0 c + u_1) + c (u_0 c + u_1)$ in powers of $c$ for $c \ne 0$. -/
lemma negPertTrunc3_bc_linear_expansion {c : ℝ} (hc : c ≠ 0) (u0 u1 : ℝ) :
    negPertTrunc3 c (u0 * c + u1) + c * (u0 * c + u1) =
      (1 - u0 ^ 2 / 2) * c + (-u0 * u1 + u0 ^ 3 / 6) +
        (1 / 2 - u1 ^ 2 / 2 + u0 ^ 2 / 4 + u0 ^ 2 * u1 / 2) / c +
        (u0 * u1 / 2 + u0 * u1 ^ 2 / 2) / c ^ 2 +
        (u1 ^ 2 / 4 + u1 ^ 3 / 6 - 5 / 12) / c ^ 3 := by
  rw [negPertTrunc3_def, negPertW0_def, negPertW2_def, negPertW4_def]
  field_simp [hc]
  ring

/-- Coefficient matching for $U^*(c) = u_0 c + u_1$ as $c \to -\infty$:
requiring the $\mathcal{O}(c)$ and $\mathcal{O}(1)$ coefficients of the boundary-condition
residual $W_{\mathrm{tr}}(c, u_0 c + u_1) + c (u_0 c + u_1)$ to vanish with $u_0 < 0$
(corresponding to positive front density $U^* > 0$ for $c < 0$) uniquely determines
$u_0 = -\sqrt{2}$ and $u_1 = 1/3$. -/
theorem negPertFront_coeff_unique {u0 u1 : ℝ} (hu0 : u0 < 0)
    (h1 : 1 - u0 ^ 2 / 2 = 0) (h0 : -u0 * u1 + u0 ^ 3 / 6 = 0) :
    u0 = -Real.sqrt 2 ∧ u1 = 1 / 3 := by
  have hu0_sq : u0 ^ 2 = 2 := by linarith
  have hu0_eq : u0 = -Real.sqrt 2 := by
    have hsq : (-u0) ^ 2 = 2 := by nlinarith
    have hpos : 0 ≤ -u0 := by linarith
    have hrt : Real.sqrt ((-u0) ^ 2) = Real.sqrt 2 := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq hpos] at hrt
    linarith
  have hu0_ne : u0 ≠ 0 := ne_of_lt hu0
  have hu1_eq : u1 = 1 / 3 := by
    have hfac : u0 * (-u1 + u0 ^ 2 / 6) = 0 := by linarith
    have hlin : -u1 + u0 ^ 2 / 6 = 0 := (mul_eq_zero.mp hfac).resolve_left hu0_ne
    linarith
  exact ⟨hu0_eq, hu1_eq⟩

private lemma negPert_linear_bound_of_isBigO {u0 u1 C M : ℝ}
    (hM : ∀ b ≤ M, ‖negPertTrunc3 b (u0 * b + u1) + b * (u0 * b + u1)‖ ≤ C * ‖1 / b‖) :
    let A : ℝ := 1 - u0 ^ 2 / 2
    let B : ℝ := -u0 * u1 + u0 ^ 3 / 6
    let K : ℝ := |1 / 2 - u1 ^ 2 / 2 + u0 ^ 2 / 4 + u0 ^ 2 * u1 / 2| +
      |u0 * u1 / 2 + u0 * u1 ^ 2 / 2| + |u1 ^ 2 / 4 + u1 ^ 3 / 6 - 5 / 12|
    ∀ c ≤ min M (-1), |A * c + B| ≤ (C + K) / (-c) := by
  intro A B K c hc
  have hcM : c ≤ M := le_trans hc (min_le_left _ _)
  have hc1 : c ≤ -1 := le_trans hc (min_le_right _ _)
  have hc_ne : c ≠ 0 := by linarith
  have hc_neg : c < 0 := by linarith
  have hmc : 0 < -c := by linarith
  have hMc := hM c hcM
  rw [Real.norm_eq_abs, Real.norm_eq_abs, negPertTrunc3_bc_linear_expansion hc_ne u0 u1] at hMc
  have h1c : |1 / c| = 1 / (-c) := by
    rw [abs_div, abs_one, abs_of_neg hc_neg]
  rw [h1c] at hMc
  set R1 : ℝ := (1 / 2 - u1 ^ 2 / 2 + u0 ^ 2 / 4 + u0 ^ 2 * u1 / 2) / c
  set R2 : ℝ := (u0 * u1 / 2 + u0 * u1 ^ 2 / 2) / c ^ 2
  set R3 : ℝ := (u1 ^ 2 / 4 + u1 ^ 3 / 6 - 5 / 12) / c ^ 3
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  have hR1 : |R1| = |1 / 2 - u1 ^ 2 / 2 + u0 ^ 2 / 4 + u0 ^ 2 * u1 / 2| / (-c) := by
    rw [abs_div, show |c| = -c from abs_of_neg hc_neg]
  have hR2 : |R2| ≤ |u0 * u1 / 2 + u0 * u1 ^ 2 / 2| / (-c) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < c ^ 2)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hmc (by nlinarith)
  have hc3_neg : c ^ 3 < 0 := by nlinarith
  have hc3_le : -c ≤ -(c ^ 3) := by nlinarith
  have hR3 : |R3| ≤ |u1 ^ 2 / 4 + u1 ^ 3 / 6 - 5 / 12| / (-c) := by
    rw [abs_div, show |c ^ 3| = -(c ^ 3) from abs_of_neg hc3_neg]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hmc hc3_le
  have htri : |R1 + R2 + R3| ≤ |R1| + |R2| + |R3| :=
    by linarith [abs_add_le (R1 + R2) R3, abs_add_le R1 R2]
  have hsum : |1 / 2 - u1 ^ 2 / 2 + u0 ^ 2 / 4 + u0 ^ 2 * u1 / 2| / (-c) +
      |u0 * u1 / 2 + u0 * u1 ^ 2 / 2| / (-c) +
      |u1 ^ 2 / 4 + u1 ^ 3 / 6 - 5 / 12| / (-c) = K / (-c) := by
    dsimp only [K]
    ring
  have hR : |R1 + R2 + R3| ≤ K / (-c) := by linarith
  have htri2 : |A * c + B| ≤ |A * c + B + R1 + R2 + R3| + |R1 + R2 + R3| := by
    have h := abs_sub (A * c + B + R1 + R2 + R3) (R1 + R2 + R3)
    have heq : (A * c + B + R1 + R2 + R3) - (R1 + R2 + R3) = A * c + B := by ring
    rwa [heq] at h
  have hEq : A * c + B + R1 + R2 + R3 =
      (1 - u0 ^ 2 / 2) * c + (-u0 * u1 + u0 ^ 3 / 6) + R1 + R2 + R3 := rfl
  rw [hEq] at htri2
  have hC' : C * (1 / (-c)) = C / (-c) := by ring
  have hsumCK : (C + K) / (-c) = C / (-c) + K / (-c) := by ring
  linarith

/-- Equivalent asymptotic characterization of `negPertFront_coeff_unique`:
if $W_{\mathrm{tr}}(c, u_0 c + u_1) + c (u_0 c + u_1) = \mathcal{O}(c^{-1})$ as $c \to -\infty$
and $u_0 < 0$, then $u_0 = -\sqrt{2}$ and $u_1 = 1/3$. -/
theorem negPertFront_coeff_unique_of_isBigO {u0 u1 : ℝ} (hu0 : u0 < 0)
    (hO : (fun c : ℝ ↦ negPertTrunc3 c (u0 * c + u1) + c * (u0 * c + u1))
      =O[atBot] (fun c : ℝ ↦ 1 / c)) :
    u0 = -Real.sqrt 2 ∧ u1 = 1 / 3 := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atBot] at hC
  obtain ⟨M, hM⟩ := hC
  set A : ℝ := 1 - u0 ^ 2 / 2
  set B : ℝ := -u0 * u1 + u0 ^ 3 / 6
  set K : ℝ := |1 / 2 - u1 ^ 2 / 2 + u0 ^ 2 / 4 + u0 ^ 2 * u1 / 2| +
    |u0 * u1 / 2 + u0 * u1 ^ 2 / 2| + |u1 ^ 2 / 4 + u1 ^ 3 / 6 - 5 / 12|
  have hbound : ∀ c ≤ min M (-1), |A * c + B| ≤ (C + K) / (-c) :=
    negPert_linear_bound_of_isBigO hM
  have hA : A = 0 := by
    by_contra hAne
    have hApos : 0 < |A| := abs_pos.mpr hAne
    set c0 : ℝ := min (min M (-1)) (-((|B| + |C + K| + 1) / |A|))
    have hc0 : c0 ≤ min M (-1) := min_le_left _ _
    have hmc0 : 1 ≤ -c0 := by linarith [le_trans hc0 (min_le_right _ _)]
    have hmc0_pos : 0 < -c0 := by linarith
    have hb := hbound c0 hc0
    have hle1 : (C + K) / (-c0) ≤ |C + K| := by
      calc (C + K) / (-c0) ≤ |C + K| / (-c0) :=
            div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hmc0_pos)
        _ ≤ |C + K| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hmc0
        _ = |C + K| := div_one _
    have hAc : |A| * (-c0) ≤ |A * c0 + B| + |B| := by
      have hmul : |A| * (-c0) = |A * c0| := by
        rw [abs_mul, show |c0| = -c0 from abs_of_neg (by linarith : c0 < 0)]
      rw [hmul]
      have h := abs_sub (A * c0 + B) B
      have hsub : (A * c0 + B) - B = A * c0 := by ring
      rwa [hsub] at h
    have h1 : (|B| + |C + K| + 1) / |A| ≤ -c0 := by
      have := min_le_right (min M (-1)) (-((|B| + |C + K| + 1) / |A|))
      linarith
    have hbig : |B| + |C + K| + 1 ≤ |A| * (-c0) := by
      linarith [(div_le_iff₀ hApos).mp h1]
    linarith
  have hB : B = 0 := by
    by_contra hBne
    have hBpos : 0 < |B| := abs_pos.mpr hBne
    set c0 : ℝ := min (min M (-1)) (-((|C + K| + 1) / |B|))
    have hc0 : c0 ≤ min M (-1) := min_le_left _ _
    have hmc0_pos : 0 < -c0 := by linarith [le_trans hc0 (min_le_right _ _)]
    have hb := hbound c0 hc0
    rw [hA, zero_mul, zero_add] at hb
    have h1 : (|C + K| + 1) / |B| ≤ -c0 := by
      have := min_le_right (min M (-1)) (-((|C + K| + 1) / |B|))
      linarith
    have h2 : |C + K| + 1 ≤ |B| * (-c0) := by
      linarith [(div_le_iff₀ hBpos).mp h1]
    have h3 : |B| * (-c0) ≤ C + K := (le_div_iff₀ hmc0_pos).mp hb
    have h4 : C + K ≤ |C + K| := le_abs_self _
    linarith
  exact negPertFront_coeff_unique hu0 hA hB

private lemma negPertTrunc3_bc_shift_eval {c : ℝ} (hc : c ≠ 0) (δ : ℝ) :
    negPertTrunc3 c (-Real.sqrt 2 * c + 1 / 3 + δ / c) +
        c * (-Real.sqrt 2 * c + 1 / 3 + δ / c) =
      (Real.sqrt 2 * δ + 23 / 18) / c +
        (2 / 3 * δ - 2 * Real.sqrt 2 / 9) / c ^ 2 +
        (-δ ^ 2 / 2 - 5 * Real.sqrt 2 * δ / 6 - 31 / 81) / c ^ 3 +
        (-Real.sqrt 2 * δ ^ 2 / 2 + 2 / 9 * δ) / c ^ 4 +
        (5 * δ ^ 2 / 12) / c ^ 5 +
        (δ ^ 3 / 6) / c ^ 6 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hs2]
  rw [negPertTrunc3_def, negPertW0_def, negPertW2_def, negPertW4_def]
  field_simp [hc]
  ring_nf
  rw [hs3, hs2]
  ring

private lemma negPertTrunc3_bc_left_nonpos {c : ℝ} (hc : c ≤ -20)
    (hs2_gt1 : 1 < Real.sqrt 2) (hs2_lt2 : Real.sqrt 2 < 2) :
    negPertTrunc3 c (-Real.sqrt 2 * c + 1 / 3 + 2 / c) +
      c * (-Real.sqrt 2 * c + 1 / 3 + 2 / c) ≤ 0 := by
  have hc_ne : c ≠ 0 := by linarith
  have hmc : 0 < -c := by linarith
  have hpow : 0 < (-c) ^ 6 := by positivity
  rw [negPertTrunc3_bc_shift_eval hc_ne 2]
  suffices h :
      ((Real.sqrt 2 * 2 + 23 / 18) / c +
        (2 / 3 * 2 - 2 * Real.sqrt 2 / 9) / c ^ 2 +
        (-(2 : ℝ) ^ 2 / 2 - 5 * Real.sqrt 2 * 2 / 6 - 31 / 81) / c ^ 3 +
        (-Real.sqrt 2 * 2 ^ 2 / 2 + 2 / 9 * 2) / c ^ 4 +
        (5 * (2 : ℝ) ^ 2 / 12) / c ^ 5 +
        ((2 : ℝ) ^ 3 / 6) / c ^ 6) * (-c) ^ 6 ≤ 0 from
    nonpos_of_mul_nonpos_left h hpow
  set t : ℝ := -c
  have hclear :
      ((Real.sqrt 2 * 2 + 23 / 18) / c +
        (2 / 3 * 2 - 2 * Real.sqrt 2 / 9) / c ^ 2 +
        (-(2 : ℝ) ^ 2 / 2 - 5 * Real.sqrt 2 * 2 / 6 - 31 / 81) / c ^ 3 +
        (-Real.sqrt 2 * 2 ^ 2 / 2 + 2 / 9 * 2) / c ^ 4 +
        (5 * (2 : ℝ) ^ 2 / 12) / c ^ 5 +
        ((2 : ℝ) ^ 3 / 6) / c ^ 6) * (-c) ^ 6 =
      -(2 * Real.sqrt 2 + 23 / 18) * t ^ 5 +
        (4 / 3 - 2 * Real.sqrt 2 / 9) * t ^ 4 +
        (5 * Real.sqrt 2 / 3 + 193 / 81) * t ^ 3 +
        (4 / 9 - 2 * Real.sqrt 2) * t ^ 2 -
        (5 / 3) * t + 4 / 3 := by
    dsimp only [t]
    field_simp [hc_ne]
    ring
  rw [hclear]
  have ht : 20 ≤ t := by dsimp only [t]; linarith
  have ht_nonneg : 0 ≤ t := by linarith
  have h1 : -(2 * Real.sqrt 2 + 23 / 18) * t ^ 5 ≤ -3 * t ^ 5 := by
    nlinarith [pow_nonneg ht_nonneg 5]
  have h2 : (4 / 3 - 2 * Real.sqrt 2 / 9) * t ^ 4 ≤ 2 * t ^ 4 := by
    nlinarith [pow_nonneg ht_nonneg 4]
  have h3 : (5 * Real.sqrt 2 / 3 + 193 / 81) * t ^ 3 ≤ 6 * t ^ 3 := by
    nlinarith [pow_nonneg ht_nonneg 3]
  have h4 : (4 / 9 - 2 * Real.sqrt 2) * t ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg t]
  have h5 : -(5 / 3 : ℝ) * t + 4 / 3 ≤ 0 := by linarith
  have hpoly : -3 * t ^ 5 + 2 * t ^ 4 + 6 * t ^ 3 ≤ 0 := by
    have ht2 : 2 * t + 6 ≤ 3 * t ^ 2 := by nlinarith
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht_nonneg 3
    nlinarith
  linarith

private lemma negPertTrunc3_bc_right_nonneg {c : ℝ} (hc : c ≤ -20)
    (hs2_gt1 : 1 < Real.sqrt 2) (hs2_lt2 : Real.sqrt 2 < 2) :
    0 ≤ negPertTrunc3 c (-Real.sqrt 2 * c + 1 / 3 - 2 / c) +
      c * (-Real.sqrt 2 * c + 1 / 3 - 2 / c) := by
  have hc_ne : c ≠ 0 := by linarith
  have hmc : 0 < -c := by linarith
  have hsub : -Real.sqrt 2 * c + 1 / 3 - 2 / c = -Real.sqrt 2 * c + 1 / 3 + (-2) / c := by ring
  rw [hsub, negPertTrunc3_bc_shift_eval hc_ne (-2)]
  have hpow : 0 < (-c) ^ 6 := by positivity
  suffices h : 0 ≤
      ((Real.sqrt 2 * (-2) + 23 / 18) / c +
        (2 / 3 * (-2) - 2 * Real.sqrt 2 / 9) / c ^ 2 +
        (-((-2 : ℝ) ^ 2) / 2 - 5 * Real.sqrt 2 * (-2) / 6 - 31 / 81) / c ^ 3 +
        (-Real.sqrt 2 * (-2) ^ 2 / 2 + 2 / 9 * (-2)) / c ^ 4 +
        (5 * (-2 : ℝ) ^ 2 / 12) / c ^ 5 +
        ((-2 : ℝ) ^ 3 / 6) / c ^ 6) * (-c) ^ 6 from
    nonneg_of_mul_nonneg_left h hpow
  set t : ℝ := -c
  have hclear :
      ((Real.sqrt 2 * (-2) + 23 / 18) / c +
        (2 / 3 * (-2) - 2 * Real.sqrt 2 / 9) / c ^ 2 +
        (-((-2 : ℝ) ^ 2) / 2 - 5 * Real.sqrt 2 * (-2) / 6 - 31 / 81) / c ^ 3 +
        (-Real.sqrt 2 * (-2) ^ 2 / 2 + 2 / 9 * (-2)) / c ^ 4 +
        (5 * (-2 : ℝ) ^ 2 / 12) / c ^ 5 +
        ((-2 : ℝ) ^ 3 / 6) / c ^ 6) * (-c) ^ 6 =
      (2 * Real.sqrt 2 - 23 / 18) * t ^ 5 +
        (-4 / 3 - 2 * Real.sqrt 2 / 9) * t ^ 4 +
        (193 / 81 - 5 * Real.sqrt 2 / 3) * t ^ 3 +
        (-2 * Real.sqrt 2 - 4 / 9) * t ^ 2 -
        (5 / 3) * t - 4 / 3 := by
    dsimp only [t]
    field_simp [hc_ne]
    ring
  rw [hclear]
  have ht : 20 ≤ t := by dsimp only [t]; linarith
  have ht_nonneg : 0 ≤ t := by linarith
  have h1 : (1 / 2 : ℝ) * t ^ 5 ≤ (2 * Real.sqrt 2 - 23 / 18) * t ^ 5 := by
    nlinarith [pow_nonneg ht_nonneg 5]
  have h2 : -2 * t ^ 4 ≤ (-4 / 3 - 2 * Real.sqrt 2 / 9) * t ^ 4 := by
    nlinarith [pow_nonneg ht_nonneg 4]
  have h3 : -2 * t ^ 3 ≤ (193 / 81 - 5 * Real.sqrt 2 / 3) * t ^ 3 := by
    nlinarith [pow_nonneg ht_nonneg 3]
  have h4 : -5 * t ^ 2 ≤ (-2 * Real.sqrt 2 - 4 / 9) * t ^ 2 := by
    nlinarith [sq_nonneg t]
  have hpoly1 : 2 * t ^ 4 ≤ (1 / 4 : ℝ) * t ^ 5 := by
    nlinarith [pow_nonneg ht_nonneg 4]
  have hpoly2 : 2 * t ^ 3 + 5 * t ^ 2 + (5 / 3) * t + 4 / 3 ≤ (1 / 4 : ℝ) * t ^ 5 := by
    have hlow : 5 * t ^ 2 + (5 / 3) * t + 4 / 3 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
    have hhi : 3 * t ^ 3 ≤ (1 / 4 : ℝ) * t ^ 5 := by
      have : 12 ≤ t ^ 2 := by nlinarith
      nlinarith [pow_nonneg ht_nonneg 3]
    linarith
  linarith

/-- Existence of a front-density root $U^*(c) > 1$ of the $\mathcal{O}(c^{-3})$ truncated
boundary-condition equation $-c U^* = W_{\mathrm{tr}}(c, U^*)$ for sufficiently negative $c$,
satisfying $U^*(c) = -\sqrt{2}\,c + \frac{1}{3} + \mathcal{O}(c^{-1})$ as $c \to -\infty$. -/
theorem exists_negPertTrunc3_root_isBigO :
    ∃ Ustar : ℝ → ℝ,
      (∀ᶠ c in atBot, 1 < Ustar c ∧ -c * Ustar c = negPertTrunc3 c (Ustar c)) ∧
      (fun c ↦ Ustar c - (-Real.sqrt 2 * c + 1 / 3)) =O[atBot] (fun c ↦ 1 / c) := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [hs2_sq]; norm_num
    nlinarith
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by rw [hs2_sq]; norm_num
    nlinarith
  have hroot : ∀ c : ℝ, c ≤ -20 →
      ∃ U ∈ Set.Icc (-Real.sqrt 2 * c + 1 / 3 + 2 / c) (-Real.sqrt 2 * c + 1 / 3 - 2 / c),
        negPertTrunc3 c U + c * U = 0 := by
    intro c hc
    have hc_neg : c < 0 := by linarith
    have hab : -Real.sqrt 2 * c + 1 / 3 + 2 / c ≤ -Real.sqrt 2 * c + 1 / 3 - 2 / c := by
      have : 2 / c < 0 := div_neg_of_pos_of_neg (by norm_num) hc_neg
      linarith
    have hcont : ContinuousOn (fun U ↦ negPertTrunc3 c U + c * U)
        (Set.Icc (-Real.sqrt 2 * c + 1 / 3 + 2 / c) (-Real.sqrt 2 * c + 1 / 3 - 2 / c)) := by
      have hfn : (fun U ↦ negPertTrunc3 c U + c * U) =
          (fun U ↦ (c * (1 - U) + (-U ^ 2 / 2 + 1 / 2) / c +
            (U ^ 2 / 4 + U ^ 3 / 6 - 5 / 12) / c ^ 3) + c * U) := by
        ext U
        rw [negPertTrunc3_def, negPertW0_def, negPertW2_def, negPertW4_def]
      rw [hfn]
      fun_prop
    exact intermediate_value_Icc hab hcont
      ⟨negPertTrunc3_bc_left_nonpos hc hs2_gt1 hs2_lt2,
       negPertTrunc3_bc_right_nonneg hc hs2_gt1 hs2_lt2⟩
  classical
  let Ustar : ℝ → ℝ := fun c ↦
    if hc : c ≤ -20 then (hroot c hc).choose else 2
  refine ⟨Ustar, ?_, ?_⟩
  · filter_upwards [Filter.eventually_le_atBot (-20 : ℝ)] with c hc
    have hspec := (hroot c hc).choose_spec
    have hUeq : Ustar c = (hroot c hc).choose := by
      dsimp only [Ustar]
      rw [dite_eq_left hc]
    rw [hUeq]
    have hmem := hspec.1
    have hzero := hspec.2
    have hgt1 : 1 < (hroot c hc).choose := by
      have hlow := hmem.1
      have h2c : -1 ≤ 2 / c := by
        rw [le_div_iff_of_neg (by linarith)]
        linarith
      nlinarith
    exact ⟨hgt1, by linarith⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [Filter.eventually_le_atBot (-20 : ℝ)] with c hc
    have hspec := (hroot c hc).choose_spec
    have hUeq : Ustar c = (hroot c hc).choose := by
      dsimp only [Ustar]
      rw [dite_eq_left hc]
    rw [hUeq, Real.norm_eq_abs, Real.norm_eq_abs]
    have hmem := hspec.1
    have h1c : |1 / c| = -(1 / c) := by
      rw [abs_of_neg (div_neg_of_pos_of_neg zero_lt_one (by linarith))]
    have hlo : -(2 * -(1 / c)) = 2 / c := by ring
    have hhi : 2 * -(1 / c) = -(2 / c) := by ring
    rw [h1c, abs_le]
    exact ⟨by linarith [hmem.1, hlo], by linarith [hmem.2, hhi]⟩

/-- Asymptotic inversion of the $c \to -\infty$ front-density expansion:
for any function $U^*(c)$ satisfying $U^*(c) = -\sqrt{2}\,c + \frac{1}{3} + \mathcal{O}(c^{-1})$
as $c \to -\infty$, we have
$$
c = -\frac{U^*(c)}{\sqrt{2}} + \frac{1}{3\sqrt{2}} + \mathcal{O}\left(\frac{1}{U^*(c)}\right)
\qquad (c \to -\infty).
$$ -/
theorem negPertFront_inversion {Ustar : ℝ → ℝ}
    (hU : (fun c : ℝ ↦ Ustar c - (-Real.sqrt 2 * c + 1 / 3)) =O[atBot] (fun c : ℝ ↦ 1 / c)) :
    (fun c : ℝ ↦ c - (-Ustar c / Real.sqrt 2 + 1 / (3 * Real.sqrt 2)))
      =O[atBot] (fun c : ℝ ↦ 1 / Ustar c) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [hs2_sq]; norm_num
    nlinarith
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by rw [hs2_sq]; norm_num
    nlinarith
  rw [Asymptotics.isBigO_iff] at hU ⊢
  obtain ⟨C, hC⟩ := hU
  rw [Filter.eventually_atBot] at hC
  obtain ⟨M, hM⟩ := hC
  refine ⟨2 * |C|, ?_⟩
  rw [Filter.eventually_atBot]
  refine ⟨min M (min (-1) (-(|C| + 1))), ?_⟩
  intro c hc
  have hcM : c ≤ M := le_trans hc (min_le_left _ _)
  have hc1 : c ≤ -1 := le_trans hc (le_trans (min_le_right _ _) (min_le_left _ _))
  have hcC : c ≤ -(|C| + 1) := le_trans hc (le_trans (min_le_right _ _) (min_le_right _ _))
  have hc_neg : c < 0 := by linarith
  have hmc_pos : 0 < -c := by linarith
  have hmc1 : 1 ≤ -c := by linarith
  have hMc := hM c hcM
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMc ⊢
  have h1c : |1 / c| = 1 / (-c) := by
    rw [abs_div, abs_one, abs_of_neg hc_neg]
  rw [h1c] at hMc
  have hdiff : c - (-Ustar c / Real.sqrt 2 + 1 / (3 * Real.sqrt 2)) =
      (Ustar c - (-Real.sqrt 2 * c + 1 / 3)) / Real.sqrt 2 := by
    field_simp [hs2_ne]
    ring
  rw [hdiff, abs_div, abs_of_pos hs2_pos]
  have herr_le : |Ustar c - (-Real.sqrt 2 * c + 1 / 3)| ≤ |C| / (-c) := by
    have hC1 : C * (1 / (-c)) ≤ |C| * (1 / (-c)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have hC2 : |C| * (1 / (-c)) = |C| / (-c) := by ring
    linarith
  have herr_le_C : |Ustar c - (-Real.sqrt 2 * c + 1 / 3)| ≤ |C| := by
    calc |Ustar c - (-Real.sqrt 2 * c + 1 / 3)| ≤ |C| / (-c) := herr_le
      _ ≤ |C| / 1 := div_le_div_of_nonneg_left (abs_nonneg C) zero_lt_one hmc1
      _ = |C| := div_one _
  have hU_abs := abs_le.mp herr_le_C
  have hU_pos : 0 < Ustar c := by nlinarith [hU_abs.1]
  have hU_upper : Ustar c ≤ 2 * Real.sqrt 2 * (-c) := by nlinarith [hU_abs.2]
  have hinv_le : 1 / (Real.sqrt 2 * (-c)) ≤ 2 / Ustar c := by
    rw [div_le_div_iff₀ (mul_pos hs2_pos hmc_pos) hU_pos]
    linarith
  have h1U : |1 / Ustar c| = 1 / Ustar c := abs_of_pos (div_pos zero_lt_one hU_pos)
  rw [h1U]
  calc |Ustar c - (-Real.sqrt 2 * c + 1 / 3)| / Real.sqrt 2
      ≤ (|C| / (-c)) / Real.sqrt 2 :=
        div_le_div_of_nonneg_right herr_le (le_of_lt hs2_pos)
    _ = |C| * (1 / (Real.sqrt 2 * (-c))) := by field_simp [hs2_ne, ne_of_gt hmc_pos]
    _ ≤ |C| * (2 / Ustar c) := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg C)
    _ = 2 * |C| * (1 / Ustar c) := by ring

end Papers.arxiv_2607_02779
