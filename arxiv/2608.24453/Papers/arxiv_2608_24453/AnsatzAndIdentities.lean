module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2608_24453.KuramotoModel

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Discretized Ott-Antonsen Ansatz, Trigonometric Identities, and Estimates

This module formalizes the continuous and discrete ansatz functions and the structural identities
used in Kuehn and Landi, *Unstable Manifolds for the Kuramoto Model: Convergence to the
Ott-Antonsen Manifold* (`arXiv:2608.24453`):

- Smooth global form of the continuous and discrete ansatz (`ansatzVarphi`, `ansatzPhi`,
  `ansatzNode`, `ansatzPhiNode`, `ansatzPhiVec`, `ansatzVarphiVec`) and its equivalence with the
  piecewise `2 arctan(((1 - β) / (1 + β)) tan(πξ + A)) + 2πk` expression.
- The finite-$N$ coupling coefficients `kuramotoBN` ($B_N(A, \beta)$) and `kuramotoDN`
  ($D_N(A, \beta)$), together with their uniform lower/upper and asymptotic error bounds.
- Lemma `\label{discrete_lemma}` (`discrete_lemma`, `kuramotoField_ansatzPhiVec`) evaluating the
  Kuramoto vector field on the ansatz.
- Lemma `\label{chain_rule}` (`hasDerivAt_ansatzPhi_alpha`, `hasDerivAt_ansatzPhi_beta`,
  `hasDerivAt_ansatzPhi_A`, `hasDerivAt_ansatzPhi_xi`) and uniform Lipschitz/monotonicity bounds.
- Monotonicity and $2\pi$-spread bounds `\eqref{phi_prop_1}`–`\eqref{phi_prop_2}`.
- Lemma `\label{first_int}` (`prod_cexp_ansatzPhiNode`, `first_int_express`, `first_int_A_express`)
  expressing $A$ from the conserved mean phase.
- Lemma `\label{inf_constrain}` (`midpoint_riemann_sum_sub_integral_le`, `integral_ansatzPhi`,
  `mean_ansatzPhiNode_sub_limit_le`, `tendsto_mean_ansatzPhiNode`).

## Source correspondence (`arXiv:2608.24453`)

- `Unstable_Man.tex`: `\eqref{continuous_ansatz}`, Lemma `\ref{discrete_lemma}`
  (`\eqref{fin_N_ansatz}`, `\eqref{discrete_formula}`, `\eqref{exp_expression}`), Lemma
  (`\eqref{phi_prop_1}`, `\eqref{phi_prop_2}`), and lower bound on $B_N(A, \beta)$.
- `Appendix.tex` (Section A): Lemma `\ref{first_int}` (`\eqref{first_int_express}`,
  `\eqref{A_express}`) and Lemma `\ref{chain_rule}` (`\eqref{der_alpha}`, `\eqref{der_beta}`,
  `\eqref{der_A}`).
- `MFL_CL_connection.tex`: Lemma `\ref{inf_constrain}`, midpoint Riemann sum estimate, and
  asymptotic bounds on $B_N(A, \beta)$ and $D_N(A, \beta)$.
-/

public section

open Filter Function Metric Polynomial Set Topology
open scoped NNReal

namespace Papers.arxiv_2608_24453

private lemma cexp_I_mul_re (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private lemma cexp_I_mul_im (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

private lemma cexp_I_mul_norm (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

private lemma cexp_I_mul_add_neg (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-(Complex.I * (x : ℂ))) =
      ((2 * Real.cos x : ℝ) : ℂ) := by
  have hneg : -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
  apply Complex.ext
  · rw [Complex.add_re, hneg, cexp_I_mul_re, cexp_I_mul_re, Real.cos_neg, Complex.ofReal_re]; ring
  · rw [Complex.add_im, hneg, cexp_I_mul_im, cexp_I_mul_im, Real.sin_neg, Complex.ofReal_im]; ring

private lemma one_add_mul_cexp_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    1 + (r : ℂ) * Complex.exp (Complex.I * (x : ℂ)) ≠ 0 := by
  intro h
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right h)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, cexp_I_mul_norm,
    mul_one, norm_neg, norm_one] at hn
  exact hr1.ne hn

private lemma one_sub_mul_cexp_div_eq_cexp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (γ : ℝ) :
    (1 - (r : ℂ) * Complex.exp (-Complex.I * (γ : ℂ))) /
        (1 - (r : ℂ) * Complex.exp (Complex.I * (γ : ℂ))) =
      Complex.exp
        (Complex.I * ((2 * Real.arctan (r * Real.sin γ / (1 - r * Real.cos γ)) : ℝ) : ℂ)) := by
  set w : ℂ := (1 - (r : ℂ) * Complex.exp (-Complex.I * (γ : ℂ))) /
    (1 - (r : ℂ) * Complex.exp (Complex.I * (γ : ℂ)))
  have hden : 1 - (r : ℂ) * Complex.exp (Complex.I * (γ : ℂ)) ≠ 0 := by
    have h := one_add_mul_cexp_ne_zero hr0 hr1 (γ + Real.pi)
    convert h using 1
    rw [show Complex.I * ((γ + Real.pi : ℝ) : ℂ) =
      Complex.I * (γ : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hw_norm : ‖w‖ = 1 := by
    have hconj : (starRingEnd ℂ) (1 - (r : ℂ) * Complex.exp (Complex.I * (γ : ℂ))) =
        1 - (r : ℂ) * Complex.exp (-Complex.I * (γ : ℂ)) := by
      simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp
    dsimp [w]; rw [← hconj, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden)]
  have h := (Complex.norm_mul_exp_arg_mul_I w).symm
  rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm (w.arg : ℂ) Complex.I,
    arg_one_sub_mul_cexp_div hr0 hr1 γ] at h
  exact h

private lemma eq_of_cexp_I_mul_eq {a b : ℝ}
    (h : Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ))) :
    ∃ k : ℤ, a = b + (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  have h1 : (Complex.I * (a : ℂ)).im = a := by simp
  have h2 : (Complex.I * (b : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
      b + (k : ℝ) * (2 * Real.pi) := by
    rw [show Complex.I * (b : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      Complex.I * ((b + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring]; simp
  linarith

/-! ### 1. Continuous and Discrete Ansatz Definitions and Exact Equivalence -/

section AnsatzDefinitions

/-- Smooth global phase-shift part `\varphi(\beta, A, \xi) = \phi(\alpha, \beta, A, \xi) + \alpha`
of the continuous ansatz `\eqref{continuous_ansatz}`, removing the removable poles of `tan`. -/
noncomputable def ansatzVarphi (β A ξ : ℝ) : ℝ :=
  2 * (Real.pi * ξ + A) -
    2 * Real.arctan (β * Real.sin (2 * (Real.pi * ξ + A)) /
      (1 + β * Real.cos (2 * (Real.pi * ξ + A))))

theorem ansatzVarphi_def (β A ξ : ℝ) :
    ansatzVarphi β A ξ = 2 * (Real.pi * ξ + A) -
      2 * Real.arctan (β * Real.sin (2 * (Real.pi * ξ + A)) /
        (1 + β * Real.cos (2 * (Real.pi * ξ + A)))) := by rfl

/-- Continuous ansatz function `\phi(\alpha, \beta, A, \xi)` of `\eqref{continuous_ansatz}`. -/
noncomputable def ansatzPhi (α β A ξ : ℝ) : ℝ := ansatzVarphi β A ξ - α

theorem ansatzPhi_def (α β A ξ : ℝ) : ansatzPhi α β A ξ = ansatzVarphi β A ξ - α := by rfl

/-- Uniform midpoint quadrature nodes `\xi_i = (2i + 1) / (2N)` for `0`-indexed `i : Fin N`. -/
noncomputable def ansatzNode (N : ℕ) (i : Fin N) : ℝ := (2 * (i : ℝ) + 1) / (2 * N)

theorem ansatzNode_def (N : ℕ) (i : Fin N) : ansatzNode N i = (2 * (i : ℝ) + 1) / (2 * N) := by rfl

/-- Discrete ansatz component `\phi_i(\alpha, \beta, A) = \phi(\alpha, \beta, A, \xi_i)` of
`\eqref{fin_N_ansatz}`. -/
noncomputable def ansatzPhiNode (N : ℕ) (α β A : ℝ) (i : Fin N) : ℝ :=
  ansatzPhi α β A (ansatzNode N i)

theorem ansatzPhiNode_def (N : ℕ) (α β A : ℝ) (i : Fin N) :
    ansatzPhiNode N α β A i = ansatzPhi α β A (ansatzNode N i) := by rfl

/-- Discrete ansatz vector `\phi(\alpha, \beta, A)` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def ansatzPhiVec (N : ℕ) (α β A : ℝ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm (ansatzPhiNode N α β A)

theorem ansatzPhiVec_def (N : ℕ) (α β A : ℝ) :
    ansatzPhiVec N α β A = (WithLp.equiv 2 (Fin N → ℝ)).symm (ansatzPhiNode N α β A) := by rfl

@[simp, grind =]
theorem ansatzPhiVec_apply (N : ℕ) (α β A : ℝ) (i : Fin N) :
    ansatzPhiVec N α β A i = ansatzPhiNode N α β A i := by rfl

/-- Shifted discrete ansatz vector `\varphi(\beta, A)` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def ansatzVarphiVec (N : ℕ) (β A : ℝ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ ansatzVarphi β A (ansatzNode N i))

theorem ansatzVarphiVec_def (N : ℕ) (β A : ℝ) :
    ansatzVarphiVec N β A =
      (WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ ansatzVarphi β A (ansatzNode N i)) := by rfl

@[simp, grind =]
theorem ansatzVarphiVec_apply (N : ℕ) (β A : ℝ) (i : Fin N) :
    ansatzVarphiVec N β A i = ansatzVarphi β A (ansatzNode N i) := by rfl

private lemma one_add_beta_cos_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ : ℝ) :
    0 < 1 + β * Real.cos θ := by
  nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]

private lemma poisson_denom_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ : ℝ) :
    0 < 1 + 2 * β * Real.cos θ + β ^ 2 := by
  nlinarith [Real.neg_one_le_cos θ, sq_pos_of_pos (sub_pos.mpr hβ1)]

private lemma hasDerivAt_ansatzVarphi_aux {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : ℝ) :
    HasDerivAt
      (fun x ↦ 2 * x - 2 * Real.arctan (β * Real.sin (2 * x) / (1 + β * Real.cos (2 * x))))
      (2 * (1 - β ^ 2) / (1 + 2 * β * Real.cos (2 * u) + β ^ 2)) u := by
  set c := Real.cos (2 * u); set s := Real.sin (2 * u)
  have hden : 1 + β * c ≠ 0 := (one_add_beta_cos_pos hβ0 hβ1 (2 * u)).ne'
  have hD : 1 + 2 * β * c + β ^ 2 ≠ 0 := (poisson_denom_pos hβ0 hβ1 (2 * u)).ne'
  have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hsin : HasDerivAt (fun x ↦ β * Real.sin (2 * x)) (β * (c * 2)) u :=
    ((Real.hasDerivAt_sin (2 * u)).comp u h2x).const_mul β
  have hcos : HasDerivAt (fun x ↦ 1 + β * Real.cos (2 * x)) (β * (-s * 2)) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_add
      (((Real.hasDerivAt_cos (2 * u)).comp u h2x).const_mul β)
  refine (h2x.fun_sub (((hsin.fun_div hcos hden).arctan).const_mul (2 : ℝ))).congr_deriv ?_
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * u)
  have hsq : 1 + (β * s / (1 + β * c)) ^ 2 = (1 + 2 * β * c + β ^ 2) / (1 + β * c) ^ 2 := by
    field_simp [hden]; nlinarith [hsc]
  change 2 - 2 * (1 / (1 + (β * s / (1 + β * c)) ^ 2) *
    ((β * (c * 2) * (1 + β * c) - β * s * (β * (-s * 2))) / (1 + β * c) ^ 2)) = _
  rw [hsq]; field_simp [hden, hD]; nlinarith [hsc]

/-- On every open interval `π * ξ + A ∈ (π(k - 1/2), π(k + 1/2))`, `ansatzVarphi β A ξ` coincides
identically with the piecewise formula `2 arctan(((1 - β) / (1 + β)) tan(πξ + A)) + 2πk` of
`\eqref{continuous_ansatz}`. -/
theorem ansatzVarphi_eq_two_arctan_tan {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A ξ : ℝ) (k : ℤ)
    (hk : Real.pi * ξ + A ∈
      Set.Ioo (Real.pi * ((k : ℝ) - 1 / 2)) (Real.pi * ((k : ℝ) + 1 / 2))) :
    ansatzVarphi β A ξ =
      2 * Real.arctan ((1 - β) / (1 + β) * Real.tan (Real.pi * ξ + A)) +
        2 * Real.pi * (k : ℝ) := by
  set v : ℝ := Real.pi * ξ + A - Real.pi * (k : ℝ)
  have hv_mem : v ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hf_eq : ansatzVarphi β A ξ =
      (2 * v - 2 * Real.arctan (β * Real.sin (2 * v) / (1 + β * Real.cos (2 * v)))) +
        2 * Real.pi * (k : ℝ) := by
    rw [ansatzVarphi_def, show 2 * (Real.pi * ξ + A) = 2 * v + (k : ℝ) * (2 * Real.pi) by
      dsimp [v]; ring, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]; ring
  rw [hf_eq, show Real.pi * ξ + A = v + (k : ℝ) * Real.pi by dsimp [v]; ring,
    Real.tan_add_int_mul_pi]
  congr 1
  let f : ℝ → ℝ := fun x ↦
    2 * x - 2 * Real.arctan (β * Real.sin (2 * x) / (1 + β * Real.cos (2 * x)))
  let g : ℝ → ℝ := fun x ↦ 2 * Real.arctan ((1 - β) / (1 + β) * Real.tan x)
  have hderiv_g : ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt g (2 * (1 - β ^ 2) / (1 + 2 * β * Real.cos (2 * x) + β ^ 2)) x := by
    intro x hx
    have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
    have h1p : 0 < 1 + β := by linarith
    refine ((((Real.hasDerivAt_tan hcos_pos.ne').const_mul
      ((1 - β) / (1 + β))).arctan).const_mul (2 : ℝ)).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    have hcos2 : Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 := by
      linarith [Real.cos_two_mul x, Real.cos_sq_add_sin_sq x]
    have hcs : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
    have hden_pos : 0 < (1 + β) ^ 2 * Real.cos x ^ 2 + (1 - β) ^ 2 * Real.sin x ^ 2 := by
      have ha : 0 < (1 + β) ^ 2 * Real.cos x ^ 2 := by positivity
      have hb : 0 ≤ (1 - β) ^ 2 * Real.sin x ^ 2 := by positivity
      linarith
    have hsq : 1 + ((1 - β) / (1 + β) * (Real.sin x / Real.cos x)) ^ 2 =
        ((1 + β) ^ 2 * Real.cos x ^ 2 + (1 - β) ^ 2 * Real.sin x ^ 2) /
          ((1 + β) ^ 2 * Real.cos x ^ 2) := by field_simp [h1p.ne', hcos_pos.ne']
    have hident : 1 + 2 * β * (Real.cos x ^ 2 - Real.sin x ^ 2) + β ^ 2 =
        (1 + β) ^ 2 * Real.cos x ^ 2 + (1 - β) ^ 2 * Real.sin x ^ 2 := by nlinarith [hcs]
    rw [hsq, hcos2, hident]; field_simp [h1p.ne', hcos_pos.ne', hden_pos.ne']; ring
  change f v = g v
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo (x := (0 : ℝ))
    (fun x _ ↦ (hasDerivAt_ansatzVarphi_aux hβ0 hβ1 x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hderiv_g x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hasDerivAt_ansatzVarphi_aux hβ0 hβ1 x).deriv, (hderiv_g x hx).deriv])
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by simp [g]) hv_mem

theorem ansatzVarphi_shift_one (β A ξ : ℝ) :
    ansatzVarphi β A (ξ + 1) = ansatzVarphi β A ξ + 2 * Real.pi := by
  simp only [ansatzVarphi_def, show 2 * (Real.pi * (ξ + 1) + A) =
    2 * (Real.pi * ξ + A) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

theorem ansatzVarphi_shift_pi (β A ξ : ℝ) :
    ansatzVarphi β (A + Real.pi) ξ = ansatzVarphi β A ξ + 2 * Real.pi := by
  simp only [ansatzVarphi_def, show 2 * (Real.pi * ξ + (A + Real.pi)) =
    2 * (Real.pi * ξ + A) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

theorem ansatzPhi_shift_two_pi_pi (α β A ξ : ℝ) :
    ansatzPhi (α + 2 * Real.pi) β (A + Real.pi) ξ = ansatzPhi α β A ξ := by
  rw [ansatzPhi_def, ansatzPhi_def, ansatzVarphi_shift_pi]; ring

@[simp]
theorem ansatzVarphi_beta_zero (A ξ : ℝ) : ansatzVarphi 0 A ξ = 2 * (Real.pi * ξ + A) := by
  simp [ansatzVarphi_def]

theorem ansatzPhi_beta_zero_incoherent (N : ℕ) (q A : ℝ) (i : Fin N) :
    ansatzPhi (-q + 2 * A + Real.pi) 0 A (ansatzNode N i) = incoherentEquilibrium N q i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [ansatzPhi_def, ansatzVarphi_beta_zero, ansatzNode_def, incoherentEquilibrium_apply]
  field_simp [hN]; ring

/-- Nonvanishing of the Möbius denominator `1 + β exp(2iA) exp(2πiξ)` for `β ∈ [0, 1)`. -/
theorem one_add_beta_mul_cexp_ne_zero {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A ξ : ℝ) :
    1 + (β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ≠ 0 := by
  have h := one_add_mul_cexp_ne_zero hβ0 hβ1 (2 * (Real.pi * ξ + A))
  convert h using 2
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma cexp_ansatzVarphi {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A ξ : ℝ) :
    Complex.exp (Complex.I * (ansatzVarphi β A ξ : ℂ)) =
      (Complex.exp (2 * Complex.I * (A : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) + (β : ℂ)) /
        (1 + (β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))) := by
  set u : ℝ := Real.pi * ξ + A
  set E : ℂ := Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ))
  set Ebar : ℂ := Complex.exp (-(Complex.I * ((2 * u : ℝ) : ℂ)))
  have hE_split : E = Complex.exp (2 * Complex.I * (A : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) := by
    dsimp [E, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hEEbar : E * Ebar = 1 := by
    dsimp [E, Ebar]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hw := one_sub_mul_cexp_div_eq_cexp hβ0 hβ1 (2 * u + Real.pi)
  have hp1 : Complex.exp (Complex.I * ((2 * u + Real.pi : ℝ) : ℂ)) = -E := by
    dsimp [E]; rw [show Complex.I * ((2 * u + Real.pi : ℝ) : ℂ) =
      Complex.I * ((2 * u : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hp2 : Complex.exp (-Complex.I * ((2 * u + Real.pi : ℝ) : ℂ)) = -Ebar := by
    have hnegpi : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    dsimp [Ebar]; rw [show -Complex.I * ((2 * u + Real.pi : ℝ) : ℂ) =
      -(Complex.I * ((2 * u : ℝ) : ℂ)) + -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, hnegpi]; ring
  rw [hp1, hp2, Real.sin_add_pi, Real.cos_add_pi,
    show β * -Real.sin (2 * u) / (1 - β * -Real.cos (2 * u)) =
      -(β * Real.sin (2 * u) / (1 + β * Real.cos (2 * u))) by ring, Real.arctan_neg] at hw
  rw [ansatzVarphi_def]
  change Complex.exp (Complex.I * ((2 * u - 2 * Real.arctan (β * Real.sin (2 * u) /
    (1 + β * Real.cos (2 * u))) : ℝ) : ℂ)) = _
  rw [show Complex.I * ((2 * u - 2 * Real.arctan (β * Real.sin (2 * u) /
      (1 + β * Real.cos (2 * u))) : ℝ) : ℂ) =
      Complex.I * ((2 * u : ℝ) : ℂ) + Complex.I * ((2 * -Real.arctan (β * Real.sin (2 * u) /
        (1 + β * Real.cos (2 * u))) : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, ← hw]
  change E * ((1 - (β : ℂ) * -Ebar) / (1 - (β : ℂ) * -E)) = _
  rw [mul_assoc (β : ℂ), ← hE_split, mul_div_assoc', show 1 - (β : ℂ) * -Ebar =
    1 + (β : ℂ) * Ebar by ring, show 1 - (β : ℂ) * -E = 1 + (β : ℂ) * E by ring,
    mul_add, mul_one, ← mul_assoc, mul_comm E (β : ℂ), mul_assoc, hEEbar, mul_one]

/-- Exponential identity `\eqref{exp_expression}` for the continuous ansatz. -/
theorem cexp_ansatzPhi {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A ξ : ℝ) :
    Complex.exp (Complex.I * (ansatzPhi α β A ξ : ℂ)) =
      Complex.exp (-Complex.I * (α : ℂ)) *
        (Complex.exp (2 * Complex.I * (A : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) + (β : ℂ)) /
        (1 + (β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))) := by
  rw [ansatzPhi_def, show Complex.I * ((ansatzVarphi β A ξ - α : ℝ) : ℂ) =
    -Complex.I * (α : ℂ) + Complex.I * (ansatzVarphi β A ξ : ℂ) by push_cast; ring,
    Complex.exp_add, cexp_ansatzVarphi hβ0 hβ1 A ξ, mul_div_assoc']

end AnsatzDefinitions

/-! ### 2. Coefficients `B_N(A, β)` and `D_N(A, β)` and Bounds -/

section CoefficientsBNDN

/-- Common denominator `1 + β^{2N} + 2(-β)^N cos(2AN)` of `B_N(A, β)` and `D_N(A, β)`. -/
noncomputable def kuramotoDenom (N : ℕ) (A β : ℝ) : ℝ :=
  1 + β ^ (2 * N) + 2 * (-β) ^ N * Real.cos (2 * A * N)

theorem kuramotoDenom_def (N : ℕ) (A β : ℝ) :
    kuramotoDenom N A β = 1 + β ^ (2 * N) + 2 * (-β) ^ N * Real.cos (2 * A * N) := by rfl

/-- Finite-$N$ radial coupling coefficient `B_N(A, β)` from Lemma `\ref{discrete_lemma}`. -/
noncomputable def kuramotoBN (N : ℕ) (A β : ℝ) : ℝ :=
  (1 + β ^ (2 * N - 2) + Real.cos (2 * A * N) * (-β) ^ (N - 2) * (1 + β ^ 2)) /
    kuramotoDenom N A β

theorem kuramotoBN_def (N : ℕ) (A β : ℝ) :
    kuramotoBN N A β =
      (1 + β ^ (2 * N - 2) + Real.cos (2 * A * N) * (-β) ^ (N - 2) * (1 + β ^ 2)) /
        kuramotoDenom N A β := by rfl

/-- Finite-$N$ angular coupling coefficient `D_N(A, β)` from Lemma `\ref{discrete_lemma}`. -/
noncomputable def kuramotoDN (N : ℕ) (A β : ℝ) : ℝ :=
  (Real.sin (2 * A * N) * (-β) ^ (N - 2) * (β ^ 2 - 1)) / kuramotoDenom N A β

theorem kuramotoDN_def (N : ℕ) (A β : ℝ) :
    kuramotoDN N A β =
      (Real.sin (2 * A * N) * (-β) ^ (N - 2) * (β ^ 2 - 1)) / kuramotoDenom N A β := by rfl

private lemma abs_neg_one_pow_mul_cos_le_one (N : ℕ) (x : ℝ) :
    |(-1 : ℝ) ^ N * Real.cos x| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact Real.abs_cos_le_one x

theorem kuramotoDenom_ge_sq (N : ℕ) (A : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) :
    (1 - β ^ N) ^ 2 ≤ kuramotoDenom N A β := by
  rw [kuramotoDenom_def, show β ^ (2 * N) = (β ^ N) ^ 2 by rw [mul_comm, pow_mul],
    show (-β) ^ N = (-1 : ℝ) ^ N * β ^ N by rw [neg_eq_neg_one_mul, mul_pow]]
  have hr := (abs_le.mp (abs_neg_one_pow_mul_cos_le_one N (2 * A * N))).1
  nlinarith [pow_nonneg hβ0 N]

theorem kuramotoDenom_pos {N : ℕ} (hN : 1 ≤ N) (A : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    0 < kuramotoDenom N A β :=
  lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 (by omega))))
    (kuramotoDenom_ge_sq N A hβ0)

@[simp]
theorem kuramotoBN_beta_zero {N : ℕ} (hN : 3 ≤ N) (A : ℝ) : kuramotoBN N A 0 = 1 := by
  rw [kuramotoBN_def, kuramotoDenom_def]
  simp [zero_pow (by omega : 2 * N - 2 ≠ 0), zero_pow (by omega : N - 2 ≠ 0),
    zero_pow (by omega : 2 * N ≠ 0), zero_pow (by omega : N ≠ 0)]

@[simp]
theorem kuramotoDN_beta_zero {N : ℕ} (hN : 3 ≤ N) (A : ℝ) : kuramotoDN N A 0 = 0 := by
  rw [kuramotoDN_def, kuramotoDenom_def]
  simp [zero_pow (by omega : N - 2 ≠ 0), zero_pow (by omega : 2 * N ≠ 0),
    zero_pow (by omega : N ≠ 0)]

private lemma kuramotoBN_quad_form (m : ℕ) (A β : ℝ) :
    let r : ℝ := (-1 : ℝ) ^ m * Real.cos (2 * A * ((m + 2 : ℕ) : ℝ))
    kuramotoDenom (m + 2) A β = 1 + β ^ m * β ^ m * β ^ 4 + 2 * β ^ m * β ^ 2 * r ∧
      kuramotoBN (m + 2) A β =
        (1 + β ^ m * β ^ m * β ^ 2 + β ^ m * (1 + β ^ 2) * r) /
          kuramotoDenom (m + 2) A β := by
  dsimp only
  have h1 : β ^ (2 * (m + 2) - 2) = β ^ m * β ^ m * β ^ 2 := by
    rw [show 2 * (m + 2) - 2 = m + m + 2 by omega, pow_add, pow_add]
  have h2 : β ^ (2 * (m + 2)) = β ^ m * β ^ m * β ^ 4 := by
    rw [show 2 * (m + 2) = m + m + 4 by omega, pow_add, pow_add]
  have h3 : (-β) ^ (m + 2) = (-1 : ℝ) ^ m * β ^ m * β ^ 2 := by
    rw [pow_add, neg_eq_neg_one_mul, mul_pow]; ring
  have h4 : (-β) ^ m = (-1 : ℝ) ^ m * β ^ m := by rw [neg_eq_neg_one_mul, mul_pow]
  refine ⟨?_, ?_⟩
  · rw [kuramotoDenom_def, h2, h3]; ring
  · rw [kuramotoBN_def, Nat.add_sub_cancel, h1, h4]; congr 1; ring

/-- Lower bound `(N - 2) / N ≤ (1 - β^{N-2}) / (1 - β^N) ≤ B_N(A, β)` and `1 / 3 ≤ B_N(A, β)`. -/
theorem kuramotoBN_lower_bound {N : ℕ} (hN : 3 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A : ℝ) :
    ((N : ℝ) - 2) / N ≤ (1 - β ^ (N - 2)) / (1 - β ^ N) ∧
      (1 - β ^ (N - 2)) / (1 - β ^ N) ≤ kuramotoBN N A β ∧
      1 / 3 ≤ kuramotoBN N A β := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hNpos : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1βN : 0 < 1 - β ^ (m + 2) := sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 (by omega))
  have hden : 0 < kuramotoDenom (m + 2) A β := kuramotoDenom_pos (by omega) A hβ0 hβ1
  simp only [Nat.add_sub_cancel]
  have hpart1 : (((m + 2 : ℕ) : ℝ) - 2) / (m + 2 : ℕ) ≤ (1 - β ^ m) / (1 - β ^ (m + 2)) := by
    rw [div_le_div_iff₀ hNpos h1βN]
    have hg1 : (1 - β) * ∑ k ∈ Finset.range m, β ^ k = 1 - β ^ m := by
      linarith [geom_sum_mul_neg β m]
    have hg2 : (1 - β) * ∑ k ∈ Finset.range (m + 2), β ^ k = 1 - β ^ (m + 2) := by
      linarith [geom_sum_mul_neg β (m + 2)]
    rw [← hg1, ← hg2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum_le : (m : ℝ) * (β ^ m + β ^ (m + 1)) ≤ 2 * ∑ k ∈ Finset.range m, β ^ k := by
      calc (m : ℝ) * (β ^ m + β ^ (m + 1))
          = ∑ _k ∈ Finset.range m, (β ^ m + β ^ (m + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range m, (2 * β ^ k) := Finset.sum_le_sum fun k hk ↦ by
            rw [Finset.mem_range] at hk
            linarith [pow_le_pow_of_le_one hβ0 hβ1.le (by omega : k ≤ m),
              pow_le_pow_of_le_one hβ0 hβ1.le (by omega : k ≤ m + 1)]
        _ = 2 * ∑ k ∈ Finset.range m, β ^ k := by rw [← Finset.mul_sum]
    push_cast; nlinarith
  have hpart2 : (1 - β ^ m) / (1 - β ^ (m + 2)) ≤ kuramotoBN (m + 2) A β := by
    obtain ⟨hd, hb⟩ := kuramotoBN_quad_form m A β
    set r : ℝ := (-1 : ℝ) ^ m * Real.cos (2 * A * ((m + 2 : ℕ) : ℝ))
    have hr : -1 ≤ r := (abs_le.mp (abs_neg_one_pow_mul_cos_le_one m _)).1
    rw [hb, div_le_div_iff₀ h1βN hden, hd, pow_add β m 2]
    have hnn : 0 ≤ β ^ m * (1 - β ^ 2) * (1 + β ^ m * β ^ 2) * (1 + r) := by
      have ha : 0 ≤ 1 - β ^ 2 := by nlinarith
      have hb' : 0 ≤ 1 + r := by linarith
      positivity
    linarith
  have hpart3 : 1 / 3 ≤ kuramotoBN (m + 2) A β := by
    have h3 : (1 : ℝ) / 3 ≤ (((m + 2 : ℕ) : ℝ) - 2) / (m + 2 : ℕ) := by
      rw [div_le_div_iff₀ (by norm_num) hNpos]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      push_cast; linarith
    exact h3.trans (hpart1.trans hpart2)
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Upper bound `B_N(A, β) ≤ (1 + β^{N-2}) / (1 + β^N) ≤ (N + 1) / N` and `B_N(A, β) ≤ 4 / 3`. -/
theorem kuramotoBN_upper_bound {N : ℕ} (hN : 3 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A : ℝ) :
    kuramotoBN N A β ≤ (1 + β ^ (N - 2)) / (1 + β ^ N) ∧
      (1 + β ^ (N - 2)) / (1 + β ^ N) ≤ ((N : ℝ) + 1) / N ∧
      kuramotoBN N A β ≤ 4 / 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hNpos : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1pβN : 0 < 1 + β ^ (m + 2) := by positivity
  have hden : 0 < kuramotoDenom (m + 2) A β := kuramotoDenom_pos (by omega) A hβ0 hβ1
  simp only [Nat.add_sub_cancel]
  have hpart1 : kuramotoBN (m + 2) A β ≤ (1 + β ^ m) / (1 + β ^ (m + 2)) := by
    obtain ⟨hd, hb⟩ := kuramotoBN_quad_form m A β
    set r : ℝ := (-1 : ℝ) ^ m * Real.cos (2 * A * ((m + 2 : ℕ) : ℝ))
    have hr : r ≤ 1 := (abs_le.mp (abs_neg_one_pow_mul_cos_le_one m _)).2
    rw [hb, div_le_div_iff₀ hden h1pβN, hd, pow_add β m 2]
    have hnn : 0 ≤ β ^ m * (1 - β ^ 2) * (1 - β ^ m * β ^ 2) * (1 - r) := by
      have ha : 0 ≤ 1 - β ^ 2 := by nlinarith
      have hb' : 0 ≤ 1 - β ^ m * β ^ 2 := by
        rw [← pow_add]; exact sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1.le)
      have hc : 0 ≤ 1 - r := by linarith
      positivity
    linarith
  have hpart2 : (1 + β ^ m) / (1 + β ^ (m + 2)) ≤ (((m + 2 : ℕ) : ℝ) + 1) / (m + 2 : ℕ) := by
    rw [div_le_div_iff₀ h1pβN hNpos]
    suffices hkey : ((m + 2 : ℕ) : ℝ) * β ^ m ≤ 1 + (((m + 2 : ℕ) : ℝ) + 1) * β ^ (m + 2) by
      linarith
    rcases eq_or_lt_of_le hβ0 with rfl | hβpos
    · rw [zero_pow (by omega : m ≠ 0), mul_zero]; positivity
    · have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      set n : ℝ := ((m + 2 : ℕ) : ℝ)
      set w₁ : ℝ := 2 / n; set w₂ : ℝ := (m : ℝ) / n
      set a : ℝ := n / 2; set b : ℝ := n * (n + 1) / (m : ℝ) * β ^ (m + 2)
      have hn_eq : n = (m : ℝ) + 2 := by dsimp [n]; push_cast; ring
      have hw : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hNpos.ne']; linarith
      have hamgm : a ^ w₁ * b ^ w₂ ≤ 1 + (n + 1) * β ^ (m + 2) := by
        have h := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁)
          (by positivity : 0 ≤ w₂) (by positivity : 0 ≤ a) (by positivity : 0 ≤ b) hw
        have hrhs : w₁ * a + w₂ * b = 1 + (n + 1) * β ^ (m + 2) := by
          dsimp [w₁, w₂, a, b]; field_simp [hNpos.ne', hmpos.ne']
        rwa [hrhs] at h
      have hbern : (4 : ℝ) ≤ ((n + 1) / (m : ℝ)) ^ m := by
        rw [show (n + 1) / (m : ℝ) = 1 + 3 / (m : ℝ) by field_simp [hmpos.ne']; linarith]
        have h3m : (0 : ℝ) ≤ 3 / (m : ℝ) := by positivity
        have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 3 / (m : ℝ)) m
        have h4 : 1 + (m : ℝ) * (3 / (m : ℝ)) = 4 := by field_simp [hmpos.ne']; ring
        linarith
      have hpow_le : (n * β ^ m) ^ (m + 2) ≤ (a ^ w₁ * b ^ w₂) ^ (m + 2) := by
        conv_rhs =>
          rw [mul_pow, ← Real.rpow_natCast (a ^ w₁), ← Real.rpow_natCast (b ^ w₂),
            ← Real.rpow_mul (by positivity : 0 ≤ a), ← Real.rpow_mul (by positivity : 0 ≤ b)]
        have hw1 : w₁ * ((m + 2 : ℕ) : ℝ) = (2 : ℕ) := by dsimp [w₁, n]; field_simp [hNpos.ne']
        have hw2 : w₂ * ((m + 2 : ℕ) : ℝ) = (m : ℝ) := by dsimp [w₂, n]; field_simp [hNpos.ne']
        rw [hw1, hw2, Real.rpow_natCast, Real.rpow_natCast]
        have hlhs : (n * β ^ m) ^ (m + 2) = n ^ (m + 2) * (β ^ (m + 2)) ^ m := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m (m + 2)]
        have hrhs : a ^ 2 * b ^ m =
            (((n + 1) / (m : ℝ)) ^ m / 4) * (n ^ (m + 2) * (β ^ (m + 2)) ^ m) := by
          dsimp [a, b]
          rw [pow_add n m 2, mul_pow, show n * (n + 1) / (m : ℝ) = n * ((n + 1) / (m : ℝ)) by ring,
            mul_pow, div_pow]; ring
        rw [hlhs, hrhs]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ ((n + 1) / (m : ℝ)) ^ m / 4)
            (by positivity : 0 ≤ n ^ (m + 2) * (β ^ (m + 2)) ^ m)
      exact (le_of_pow_le_pow_left₀ (by omega : m + 2 ≠ 0) (by positivity) hpow_le).trans hamgm
  have hpart3 : kuramotoBN (m + 2) A β ≤ 4 / 3 := by
    have h4 : (((m + 2 : ℕ) : ℝ) + 1) / (m + 2 : ℕ) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      push_cast; linarith
    exact (hpart1.trans hpart2).trans h4
  exact ⟨hpart1, hpart2, hpart3⟩

theorem abs_kuramotoBN_sub_one_le {N : ℕ} (hN : 3 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (A : ℝ) :
    |kuramotoBN N A β - 1| ≤ 2 * β ^ (N - 2) / (1 - β ^ N) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hden : 0 < kuramotoDenom (m + 2) A β := kuramotoDenom_pos (by omega) A hβ0 hβ1
  have hsq_pos : 0 < (1 - β ^ (m + 2)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 (by omega)))
  simp only [Nat.add_sub_cancel]
  have hsub : kuramotoBN (m + 2) A β - 1 =
      (1 - β ^ 2) * (β ^ (2 * m + 2) + (-β) ^ m * Real.cos (2 * A * ((m + 2 : ℕ) : ℝ))) /
        kuramotoDenom (m + 2) A β := by
    rw [kuramotoBN_def, div_sub_one hden.ne', kuramotoDenom_def, Nat.add_sub_cancel,
      show 2 * (m + 2) - 2 = 2 * m + 2 by omega, show 2 * (m + 2) = (2 * m + 2) + 2 by omega,
      pow_add β (2 * m + 2) 2, pow_add (-β) m 2]
    congr 1; ring
  rw [hsub, abs_div, abs_of_pos hden]
  have hnum : |(1 - β ^ 2) * (β ^ (2 * m + 2) +
      (-β) ^ m * Real.cos (2 * A * ((m + 2 : ℕ) : ℝ)))| ≤ 2 * β ^ m := by
    rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 1 - β ^ 2)]
    have htri :
        |β ^ (2 * m + 2) + (-β) ^ m * Real.cos (2 * A * ((m + 2 : ℕ) : ℝ))| ≤ 2 * β ^ m := by
      calc |β ^ (2 * m + 2) + (-β) ^ m * Real.cos (2 * A * ((m + 2 : ℕ) : ℝ))|
          ≤ |β ^ (2 * m + 2)| + |(-β) ^ m * Real.cos (2 * A * ((m + 2 : ℕ) : ℝ))| := abs_add_le _ _
        _ = β ^ (2 * m + 2) + β ^ m * |Real.cos (2 * A * ((m + 2 : ℕ) : ℝ))| := by
            rw [abs_of_nonneg (pow_nonneg hβ0 _), abs_mul, abs_pow, abs_neg, abs_of_nonneg hβ0]
        _ ≤ β ^ m + β ^ m * 1 :=
            add_le_add (pow_le_pow_of_le_one hβ0 hβ1.le (by omega))
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hβ0 _))
        _ = 2 * β ^ m := by ring
    exact (mul_le_mul (by nlinarith : 1 - β ^ 2 ≤ 1) htri (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  exact (div_le_div_of_nonneg_right hnum hden.le).trans
    (div_le_div_of_nonneg_left (by positivity) hsq_pos (kuramotoDenom_ge_sq (m + 2) A hβ0))

theorem abs_kuramotoDN_le {N : ℕ} (hN : 3 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A : ℝ) :
    |kuramotoDN N A β| ≤ β ^ (N - 2) / (1 - β ^ N) ^ 2 := by
  have hden : 0 < kuramotoDenom N A β := kuramotoDenom_pos (by omega) A hβ0 hβ1
  have hsq_pos : 0 < (1 - β ^ N) ^ 2 := sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 (by omega)))
  rw [kuramotoDN_def, abs_div, abs_of_pos hden]
  have hnum : |Real.sin (2 * A * N) * (-β) ^ (N - 2) * (β ^ 2 - 1)| ≤ β ^ (N - 2) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hβ0, abs_sub_comm,
      abs_of_nonneg (by nlinarith : 0 ≤ 1 - β ^ 2)]
    calc |Real.sin (2 * A * N)| * β ^ (N - 2) * (1 - β ^ 2)
        ≤ 1 * β ^ (N - 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (pow_nonneg hβ0 _))
            (by nlinarith) (by nlinarith) (by positivity)
      _ = β ^ (N - 2) := by ring
  exact (div_le_div_of_nonneg_right hnum hden.le).trans
    (div_le_div_of_nonneg_left (pow_nonneg hβ0 _) hsq_pos (kuramotoDenom_ge_sq N A hβ0))

end CoefficientsBNDN

/-! ### 3. Lemma `discrete_lemma`: Kuramoto Vector Field on the Ansatz -/

section DiscreteLemma

private noncomputable def ansatzRoot (N : ℕ) (j : Fin N) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ansatzNode N j : ℂ))

private lemma ansatzRoot_pow_N {N : ℕ} (hN : 1 ≤ N) (j : Fin N) : ansatzRoot N j ^ N = -1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [ansatzRoot]
  rw [← Complex.exp_nat_mul, ansatzNode_def,
    show (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((2 * (j : ℝ) + 1) / (2 * N) : ℝ) : ℂ)) =
      (Real.pi : ℂ) * Complex.I + ((j : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; field_simp [hN0]; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
    one_pow, mul_one]

private lemma complex_geom_sum_fin {r : ℂ} (N : ℕ) :
    (1 - r) * ∑ k : Fin N, r ^ (k : ℕ) = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [mul_add, ih]; ring

private lemma sum_ansatzRoot_pow_eq_zero {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    ∑ j : Fin N, ansatzRoot N j ^ k = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / N : ℝ) : ℂ))
  have hζ1 : ζ ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    have hre : 2 * Real.pi * (k : ℝ) / N = (m : ℝ) * (2 * Real.pi) := by
      simpa [mul_comm] using congrArg Complex.im hm
    have hki : (k : ℤ) = m * (N : ℤ) := by
      exact_mod_cast (by nlinarith [Real.pi_pos, (div_eq_iff hN0).mp hre] : (k : ℝ) = (m : ℝ) * N)
    have hle : (N : ℤ) ≤ (k : ℤ) := Int.le_of_dvd (by omega) ⟨m, by linarith⟩
    omega
  have hζN : ζ ^ N = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul,
      show (N : ℂ) * (Complex.I * ((2 * Real.pi * (k : ℝ) / N : ℝ) : ℂ)) =
        ((k : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hN0c],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hgeom : ∑ j : Fin N, ζ ^ (j : ℕ) = 0 := by
    have h := complex_geom_sum_fin (r := ζ) N; rw [hζN, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hζ1.symm)
  let c₀ : ℂ := Complex.exp (Complex.I * ((Real.pi * (k : ℝ) / N : ℝ) : ℂ))
  have hterm : ∀ j : Fin N, ansatzRoot N j ^ k = c₀ * ζ ^ (j : ℕ) := fun j ↦ by
    dsimp [ansatzRoot, c₀, ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ansatzNode_def]
    congr 1; push_cast; field_simp [hN0c]; ring
  simp_rw [hterm, ← Finset.mul_sum, hgeom, mul_zero]

/-- Complex exponential average `S_N = N⁻¹ ∑_j exp(i φ_j)` for the discrete ansatz. -/
theorem mean_cexp_ansatzPhiNode {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (α A : ℝ) :
    (N : ℂ)⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (ansatzPhiNode N α β A j : ℂ)) =
      Complex.exp (-Complex.I * (α : ℂ)) * (β : ℂ) *
        (1 + Complex.exp (2 * Complex.I * (A : ℂ) * (N : ℂ)) * (-(β : ℂ)) ^ (N - 2)) /
        (1 + (-(β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ))) ^ N) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hN1 : 1 ≤ m + 2 := by omega
  have hN0c : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Nat.add_sub_cancel]
  set C : ℂ := Complex.exp (2 * Complex.I * (A : ℂ))
  set w : ℂ := (β : ℂ) * C
  have hC_norm : ‖C‖ = 1 := by
    rw [show C = Complex.exp (Complex.I * ((2 * A : ℝ) : ℂ)) by dsimp [C]; congr 1; push_cast; ring]
    exact cexp_I_mul_norm (2 * A)
  have hden_ne : 1 + (-w) ^ (m + 2) ≠ 0 := by
    intro h
    have hn := congrArg norm (eq_neg_of_add_eq_zero_right h)
    rw [norm_pow, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ0,
      hC_norm, mul_one, norm_neg, norm_one] at hn
    exact (pow_lt_one₀ hβ0 hβ1 (by omega)).ne hn
  have hterm_ne : ∀ j : Fin (m + 2), 1 + w * ansatzRoot (m + 2) j ≠ 0 := fun j ↦ by
    simpa [w, C, ansatzRoot, mul_assoc] using
      one_add_beta_mul_cexp_ne_zero hβ0 hβ1 A (ansatzNode (m + 2) j)
  have hinv : ∀ j : Fin (m + 2),
      (1 + (-w) ^ (m + 2)) * (1 + w * ansatzRoot (m + 2) j)⁻¹ =
        ∑ k : Fin (m + 2), (-w) ^ (k : ℕ) * ansatzRoot (m + 2) j ^ (k : ℕ) := fun j ↦ by
    have hg := complex_geom_sum_fin (r := -(w * ansatzRoot (m + 2) j)) (m + 2)
    have hrN : (-(w * ansatzRoot (m + 2) j)) ^ (m + 2) = -(-w) ^ (m + 2) := by
      rw [show -(w * ansatzRoot (m + 2) j) = (-w) * ansatzRoot (m + 2) j by ring, mul_pow,
        ansatzRoot_pow_N hN1 j]; ring
    rw [hrN, sub_neg_eq_add, sub_neg_eq_add] at hg
    rw [← hg, mul_comm (1 + w * ansatzRoot (m + 2) j), mul_assoc, mul_inv_cancel₀ (hterm_ne j),
      mul_one]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show -(w * ansatzRoot (m + 2) j) = (-w) * ansatzRoot (m + 2) j by ring, mul_pow]
  have hS1 : (1 + (-w) ^ (m + 2)) * ∑ j : Fin (m + 2), (1 + w * ansatzRoot (m + 2) j)⁻¹ =
      ((m + 2 : ℕ) : ℂ) := by
    rw [Finset.mul_sum]; simp_rw [hinv]; rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (m + 2)) (fun k _ hk ↦ by
      rw [← Finset.mul_sum, sum_ansatzRoot_pow_eq_zero hN1
        (Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)) k.isLt, mul_zero]) (by simp)]
    simp
  have hS2 : (1 + (-w) ^ (m + 2)) *
      ∑ j : Fin (m + 2), ansatzRoot (m + 2) j * (1 + w * ansatzRoot (m + 2) j)⁻¹ =
      -((m + 2 : ℕ) : ℂ) * (-w) ^ (m + 1) := by
    rw [Finset.mul_sum]
    have hstep : ∀ j : Fin (m + 2),
        (1 + (-w) ^ (m + 2)) * (ansatzRoot (m + 2) j * (1 + w * ansatzRoot (m + 2) j)⁻¹) =
          ∑ k : Fin (m + 2), (-w) ^ (k : ℕ) * ansatzRoot (m + 2) j ^ ((k : ℕ) + 1) := fun j ↦ by
      rw [mul_left_comm, hinv j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    simp_rw [hstep]; rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (⟨m + 1, by omega⟩ : Fin (m + 2)) (fun k _ hk ↦ by
      rw [← Finset.mul_sum]
      have hne : k.val ≠ m + 1 := fun h ↦ hk (Fin.ext h)
      have hklt : k.val + 1 < m + 2 := by have := k.isLt; omega
      rw [sum_ansatzRoot_pow_eq_zero hN1 (Nat.succ_pos _) hklt, mul_zero]) (by simp)]
    rw [← Finset.mul_sum]; simp_rw [ansatzRoot_pow_N hN1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_phi :
      ∑ j : Fin (m + 2), Complex.exp (Complex.I * (ansatzPhiNode (m + 2) α β A j : ℂ)) =
        Complex.exp (-Complex.I * (α : ℂ)) *
          (C * ∑ j : Fin (m + 2), ansatzRoot (m + 2) j * (1 + w * ansatzRoot (m + 2) j)⁻¹ +
            (β : ℂ) * ∑ j : Fin (m + 2), (1 + w * ansatzRoot (m + 2) j)⁻¹) := by
    have hterm : ∀ j : Fin (m + 2),
        Complex.exp (Complex.I * (ansatzPhiNode (m + 2) α β A j : ℂ)) =
          Complex.exp (-Complex.I * (α : ℂ)) *
            (C * (ansatzRoot (m + 2) j * (1 + w * ansatzRoot (m + 2) j)⁻¹) +
              (β : ℂ) * (1 + w * ansatzRoot (m + 2) j)⁻¹) := fun j ↦ by
      rw [ansatzPhiNode_def, cexp_ansatzPhi hβ0 hβ1 α A (ansatzNode (m + 2) j)]
      change Complex.exp (-Complex.I * (α : ℂ)) * (C * ansatzRoot (m + 2) j + (β : ℂ)) /
          (1 + w * ansatzRoot (m + 2) j) = _
      rw [div_eq_mul_inv]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hCN : C ^ (m + 2) = Complex.exp (2 * Complex.I * (A : ℂ) * ((m + 2 : ℕ) : ℂ)) := by
    dsimp [C]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hnum_eq :
      (C * ∑ j : Fin (m + 2), ansatzRoot (m + 2) j * (1 + w * ansatzRoot (m + 2) j)⁻¹ +
          (β : ℂ) * ∑ j : Fin (m + 2), (1 + w * ansatzRoot (m + 2) j)⁻¹) * (1 + (-w) ^ (m + 2)) =
        ((m + 2 : ℕ) : ℂ) * (β : ℂ) * (1 + C ^ (m + 2) * (-(β : ℂ)) ^ m) := by
    rw [add_mul, show C * (∑ j, ansatzRoot (m + 2) j * (1 + w * ansatzRoot (m + 2) j)⁻¹) *
        (1 + (-w) ^ (m + 2)) = C * ((1 + (-w) ^ (m + 2)) *
        ∑ j, ansatzRoot (m + 2) j * (1 + w * ansatzRoot (m + 2) j)⁻¹) by ring,
      show (β : ℂ) * (∑ j, (1 + w * ansatzRoot (m + 2) j)⁻¹) * (1 + (-w) ^ (m + 2)) =
        (β : ℂ) * ((1 + (-w) ^ (m + 2)) * ∑ j, (1 + w * ansatzRoot (m + 2) j)⁻¹) by ring,
      hS2, hS1]
    have hpow : -C * (-w) ^ (m + 1) = (β : ℂ) * (C ^ (m + 2) * (-(β : ℂ)) ^ m) := by
      dsimp [w]
      rw [show -((β : ℂ) * C) = (-(β : ℂ)) * C by ring, mul_pow, pow_succ, pow_succ, pow_succ]
      ring
    calc C * (-((m + 2 : ℕ) : ℂ) * (-w) ^ (m + 1)) + (β : ℂ) * ((m + 2 : ℕ) : ℂ)
        = ((m + 2 : ℕ) : ℂ) * (-C * (-w) ^ (m + 1) + (β : ℂ)) := by ring
      _ = ((m + 2 : ℕ) : ℂ) * (β : ℂ) * (1 + C ^ (m + 2) * (-(β : ℂ)) ^ m) := by rw [hpow]; ring
  rw [hsum_phi, eq_div_of_mul_eq hden_ne hnum_eq, hCN]
  dsimp [w, C]
  field_simp [hN0c]

/-- Lemma `\ref{discrete_lemma}` (`\eqref{discrete_formula}`): action of the finite-$N$ Kuramoto
sine sum on the discrete ansatz `\phi_i(\alpha, \beta, A)`. -/
theorem discrete_lemma {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (α A : ℝ) (i : Fin N) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (ansatzPhiNode N α β A j - ansatzPhiNode N α β A i) =
      -β * Real.sin (ansatzPhiNode N α β A i + α) * kuramotoBN N A β -
        β * Real.cos (ansatzPhiNode N α β A i + α) * kuramotoDN N A β := by
  set φi : ℝ := ansatzPhiNode N α β A i
  set θ : ℝ := φi + α
  have him_sum : (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (ansatzPhiNode N α β A j - φi) =
      (Complex.exp (-Complex.I * (φi : ℂ)) *
        ((N : ℂ)⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (ansatzPhiNode N α β A j : ℂ)))).im := by
    rw [mul_comm (Complex.exp _) _, mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    congr 1; rw [Finset.sum_mul, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_add, show Complex.I * (ansatzPhiNode N α β A j : ℂ) +
      -Complex.I * (φi : ℂ) =
      Complex.I * ((ansatzPhiNode N α β A j - φi : ℝ) : ℂ) by push_cast; ring, cexp_I_mul_im]
  rw [him_sum, mean_cexp_ansatzPhiNode hN hβ0 hβ1 α A]
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  set x : ℝ := 2 * A * ((m + 2 : ℕ) : ℝ)
  set E : ℂ := Complex.exp (Complex.I * (x : ℂ))
  set Ebar : ℂ := Complex.exp (-(Complex.I * (x : ℂ)))
  have hE_eq : Complex.exp (2 * Complex.I * (A : ℂ) * ((m + 2 : ℕ) : ℂ)) = E := by
    dsimp [E, x]; congr 1; push_cast; ring
  have hEEbar : E * Ebar = 1 := by
    dsimp [E, Ebar]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hEbar_ne : 1 + (-(β : ℂ)) ^ (m + 2) * Ebar ≠ 0 := by
    intro h; have hn := congrArg norm (eq_neg_of_add_eq_zero_right h)
    have hEn : ‖Ebar‖ = 1 := by
      rw [show Ebar = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) by
        dsimp [Ebar]; congr 1; push_cast; ring]; exact cexp_I_mul_norm (-x)
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ0,
      hEn, mul_one, norm_neg, norm_one] at hn
    exact (pow_lt_one₀ hβ0 hβ1 (by omega)).ne hn
  have hden_prod : (1 + (-(β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ))) ^ (m + 2)) *
      (1 + (-(β : ℂ)) ^ (m + 2) * Ebar) = (kuramotoDenom (m + 2) A β : ℂ) := by
    rw [mul_pow, ← Complex.exp_nat_mul, show ((m + 2 : ℕ) : ℂ) * (2 * Complex.I * (A : ℂ)) =
      2 * Complex.I * (A : ℂ) * ((m + 2 : ℕ) : ℂ) by ring, hE_eq, kuramotoDenom_def]
    have hβ2N : (-(β : ℂ)) ^ (m + 2) * (-(β : ℂ)) ^ (m + 2) = (β : ℂ) ^ (2 * (m + 2)) := by
      rw [← pow_add, ← two_mul, pow_mul, neg_sq, ← pow_mul, mul_comm]
    calc (1 + (-(β : ℂ)) ^ (m + 2) * E) * (1 + (-(β : ℂ)) ^ (m + 2) * Ebar)
        = 1 + (-(β : ℂ)) ^ (m + 2) * (-(β : ℂ)) ^ (m + 2) * (E * Ebar) +
            (-(β : ℂ)) ^ (m + 2) * (E + Ebar) := by ring
      _ = _ := by rw [hβ2N, hEEbar, mul_one, cexp_I_mul_add_neg x]; dsimp [x]; push_cast; ring
  have hprod_num : (1 + E * (-(β : ℂ)) ^ m) * (1 + (-(β : ℂ)) ^ (m + 2) * Ebar) =
      1 + (β : ℂ) ^ (2 * (m + 2) - 2) + (-(β : ℂ)) ^ (m + 2) * Ebar + (-(β : ℂ)) ^ m * E := by
    have hpow2 : (-(β : ℂ)) ^ m * (-(β : ℂ)) ^ (m + 2) = (β : ℂ) ^ (2 * (m + 2) - 2) := by
      rw [← pow_add, show m + (m + 2) = 2 * (m + 1) by omega, pow_mul, neg_sq, ← pow_mul,
        show 2 * (m + 1) = 2 * (m + 2) - 2 by omega]
    calc (1 + E * (-(β : ℂ)) ^ m) * (1 + (-(β : ℂ)) ^ (m + 2) * Ebar)
        = 1 + (-(β : ℂ)) ^ m * (-(β : ℂ)) ^ (m + 2) * (E * Ebar) +
            (-(β : ℂ)) ^ (m + 2) * Ebar + (-(β : ℂ)) ^ m * E := by ring
      _ = _ := by rw [hpow2, hEEbar, mul_one]
  have hmul_den :
      (1 + E * (-(β : ℂ)) ^ m) /
          (1 + (-(β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ))) ^ (m + 2)) =
        (1 + (β : ℂ) ^ (2 * (m + 2) - 2) + (-(β : ℂ)) ^ (m + 2) * Ebar + (-(β : ℂ)) ^ m * E) /
          (kuramotoDenom (m + 2) A β : ℂ) := by
    rw [← hprod_num, ← hden_prod, mul_div_mul_right _ _ hEbar_ne]
  have hexp_θ : Complex.exp (-Complex.I * (φi : ℂ)) * Complex.exp (-Complex.I * (α : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]; dsimp [θ]; congr 1; push_cast; ring
  rw [hE_eq, show Complex.exp (-Complex.I * (φi : ℂ)) *
        (Complex.exp (-Complex.I * (α : ℂ)) * (β : ℂ) * (1 + E * (-(β : ℂ)) ^ m) /
          (1 + (-(β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ))) ^ (m + 2))) =
      (((β / kuramotoDenom (m + 2) A β : ℝ) : ℂ)) * (Complex.exp (-Complex.I * (θ : ℂ)) *
        (1 + (β : ℂ) ^ (2 * (m + 2) - 2) + (-(β : ℂ)) ^ (m + 2) * Ebar + (-(β : ℂ)) ^ m * E)) by
      rw [show Complex.exp (-Complex.I * (φi : ℂ)) *
          (Complex.exp (-Complex.I * (α : ℂ)) * (β : ℂ) * (1 + E * (-(β : ℂ)) ^ m) /
            (1 + (-(β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ))) ^ (m + 2))) =
          (Complex.exp (-Complex.I * (φi : ℂ)) * Complex.exp (-Complex.I * (α : ℂ))) * (β : ℂ) *
            ((1 + E * (-(β : ℂ)) ^ m) /
              (1 + (-(β : ℂ) * Complex.exp (2 * Complex.I * (A : ℂ))) ^ (m + 2))) by ring,
        hexp_θ, hmul_den]; push_cast; ring,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have him_neg : ∀ y : ℝ, (Complex.exp (-Complex.I * (y : ℂ))).im = -Real.sin y := fun y ↦ by
    rw [show -Complex.I * (y : ℂ) = Complex.I * ((-y : ℝ) : ℂ) by push_cast; ring,
      cexp_I_mul_im, Real.sin_neg]
  have he1 : Complex.exp (-Complex.I * (θ : ℂ)) * Ebar =
      Complex.exp (-Complex.I * ((θ + x : ℝ) : ℂ)) := by
    dsimp [Ebar]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp (-Complex.I * (θ : ℂ)) * E =
      Complex.exp (-Complex.I * ((θ - x : ℝ) : ℂ)) := by
    dsimp [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [show Complex.exp (-Complex.I * (θ : ℂ)) *
      (1 + (β : ℂ) ^ (2 * (m + 2) - 2) + (-(β : ℂ)) ^ (m + 2) * Ebar + (-(β : ℂ)) ^ m * E) =
    (((1 + β ^ (2 * (m + 2) - 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) +
      ((((-β) ^ (m + 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((θ + x : ℝ) : ℂ))) +
      ((((-β) ^ m : ℝ) : ℂ) * Complex.exp (-Complex.I * ((θ - x : ℝ) : ℂ))) by
    rw [← he1, ← he2]; push_cast; ring]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, him_neg]
  change (β / kuramotoDenom (m + 2) A β) * _ =
    -β * Real.sin θ * kuramotoBN (m + 2) A β - β * Real.cos θ * kuramotoDN (m + 2) A β
  rw [Real.sin_add θ x, Real.sin_sub θ x, kuramotoBN_def, kuramotoDN_def, Nat.add_sub_cancel,
    pow_add (-β) m 2]
  change (β / kuramotoDenom (m + 2) A β) * _ =
    -β * Real.sin θ * ((1 + β ^ (2 * (m + 2) - 2) + Real.cos x * (-β) ^ m * (1 + β ^ 2)) /
      kuramotoDenom (m + 2) A β) -
    β * Real.cos θ * ((Real.sin x * (-β) ^ m * (β ^ 2 - 1)) / kuramotoDenom (m + 2) A β)
  ring

/-- Corollary of `discrete_lemma` giving the exact value of `kuramotoField` on `ansatzPhiVec`. -/
theorem kuramotoField_ansatzPhiVec (K : ℝ) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (α A : ℝ) (i : Fin N) :
    kuramotoField K N (ansatzPhiVec N α β A) i =
      K * (-β * Real.sin (ansatzPhiNode N α β A i + α) * kuramotoBN N A β -
        β * Real.cos (ansatzPhiNode N α β A i + α) * kuramotoDN N A β) := by
  rw [kuramotoField_apply]; simp only [ansatzPhiVec_apply]
  rw [div_eq_mul_inv, mul_assoc, discrete_lemma hN hβ0 hβ1 α A i]

end DiscreteLemma

/-! ### 4. Lemma `chain_rule`, Trig Identities, and Derivatives in `ξ` -/

section ChainRuleAndDeriv

private lemma cexp_ansatzVarphi_rat {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A ξ : ℝ) :
    Complex.exp (Complex.I * (ansatzVarphi β A ξ : ℂ)) =
      (Complex.exp (Complex.I * ((2 * (Real.pi * ξ + A) : ℝ) : ℂ)) + 2 * (β : ℂ) +
          (β : ℂ) ^ 2 * Complex.exp (-(Complex.I * ((2 * (Real.pi * ξ + A) : ℝ) : ℂ)))) /
        ((1 + 2 * β * Real.cos (2 * (Real.pi * ξ + A)) + β ^ 2 : ℝ) : ℂ) := by
  set u : ℝ := Real.pi * ξ + A
  set E : ℂ := Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ))
  set Ebar : ℂ := Complex.exp (-(Complex.I * ((2 * u : ℝ) : ℂ)))
  have hEEbar : E * Ebar = 1 := by
    dsimp [E, Ebar]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hEbar_ne : 1 + (β : ℂ) * Ebar ≠ 0 := by
    have h := one_add_mul_cexp_ne_zero hβ0 hβ1 (-(2 * u))
    convert h using 3; dsimp [Ebar]; congr 1; push_cast; ring
  have hE : Complex.exp (2 * Complex.I * (A : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) = E := by
    dsimp [E, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [cexp_ansatzVarphi hβ0 hβ1 A ξ, mul_assoc (β : ℂ), hE,
    ← mul_div_mul_right (E + (β : ℂ)) (1 + (β : ℂ) * E) hEbar_ne]
  congr 1
  · calc (E + (β : ℂ)) * (1 + (β : ℂ) * Ebar)
        = E + (β : ℂ) * (E * Ebar) + (β : ℂ) + (β : ℂ) ^ 2 * Ebar := by ring
      _ = _ := by rw [hEEbar]; ring
  · calc (1 + (β : ℂ) * E) * (1 + (β : ℂ) * Ebar)
        = 1 + (β : ℂ) * (E + Ebar) + (β : ℂ) ^ 2 * (E * Ebar) := by ring
      _ = _ := by rw [cexp_I_mul_add_neg (2 * u), hEEbar]; push_cast; ring

/-- Sine of `\varphi(\beta, A, \xi)` in terms of `2(πξ + A)`. -/
theorem sin_ansatzVarphi {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A ξ : ℝ) :
    Real.sin (ansatzVarphi β A ξ) =
      (1 - β ^ 2) * Real.sin (2 * (Real.pi * ξ + A)) /
        (1 + 2 * β * Real.cos (2 * (Real.pi * ξ + A)) + β ^ 2) := by
  have hbar : (Complex.exp (-(Complex.I * ((2 * (Real.pi * ξ + A) : ℝ) : ℂ)))).im =
      -Real.sin (2 * (Real.pi * ξ + A)) := by
    rw [show -(Complex.I * ((2 * (Real.pi * ξ + A) : ℝ) : ℂ)) =
      Complex.I * ((-(2 * (Real.pi * ξ + A)) : ℝ) : ℂ) by push_cast; ring,
      cexp_I_mul_im, Real.sin_neg]
  rw [← cexp_I_mul_im, cexp_ansatzVarphi_rat hβ0 hβ1 A ξ, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [← Complex.ofReal_pow, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, cexp_I_mul_im, hbar, div_eq_mul_inv]
  ring

/-- Cosine of `\varphi(\beta, A, \xi)` in terms of `2(πξ + A)`. -/
theorem cos_ansatzVarphi {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A ξ : ℝ) :
    Real.cos (ansatzVarphi β A ξ) =
      ((1 + β ^ 2) * Real.cos (2 * (Real.pi * ξ + A)) + 2 * β) /
        (1 + 2 * β * Real.cos (2 * (Real.pi * ξ + A)) + β ^ 2) := by
  have hbar : (Complex.exp (-(Complex.I * ((2 * (Real.pi * ξ + A) : ℝ) : ℂ)))).re =
      Real.cos (2 * (Real.pi * ξ + A)) := by
    rw [show -(Complex.I * ((2 * (Real.pi * ξ + A) : ℝ) : ℂ)) =
      Complex.I * ((-(2 * (Real.pi * ξ + A)) : ℝ) : ℂ) by push_cast; ring,
      cexp_I_mul_re, Real.cos_neg]
  rw [← cexp_I_mul_re, cexp_ansatzVarphi_rat hβ0 hβ1 A ξ, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [← Complex.ofReal_pow, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, cexp_I_mul_re, hbar, div_eq_mul_inv]
  ring

/-- Reciprocal Poisson-kernel identity relating `\cos(\phi + \alpha)` and `\cos(2(\pi\xi + A))`. -/
theorem one_sub_sq_div_eq_cos_ansatzPhi {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A ξ : ℝ) :
    (1 - β ^ 2) / (1 + 2 * β * Real.cos (2 * (Real.pi * ξ + A)) + β ^ 2) =
      (1 - 2 * β * Real.cos (ansatzPhi α β A ξ + α) + β ^ 2) / (1 - β ^ 2) := by
  set c : ℝ := Real.cos (2 * (Real.pi * ξ + A))
  have h1β : 1 - β ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - β ^ 2).ne'
  have hD : 1 + 2 * β * c + β ^ 2 ≠ 0 := (poisson_denom_pos hβ0 hβ1 _).ne'
  rw [ansatzPhi_def, sub_add_cancel, cos_ansatzVarphi hβ0 hβ1 A ξ]
  change (1 - β ^ 2) / (1 + 2 * β * c + β ^ 2) =
    (1 - 2 * β * (((1 + β ^ 2) * c + 2 * β) / (1 + 2 * β * c + β ^ 2)) + β ^ 2) / (1 - β ^ 2)
  rw [div_eq_div_iff hD h1β]
  have hmul : (1 - 2 * β * (((1 + β ^ 2) * c + 2 * β) / (1 + 2 * β * c + β ^ 2)) + β ^ 2) *
      (1 + 2 * β * c + β ^ 2) = (1 - β ^ 2) * (1 - β ^ 2) := by
    rw [add_mul, sub_mul, mul_assoc (2 * β), div_mul_cancel₀ _ hD]; ring
  exact hmul.symm

/-- Equation `\eqref{der_alpha}` of Lemma `\ref{chain_rule}`: `\partial_\alpha \phi = -1`. -/
theorem hasDerivAt_ansatzPhi_alpha (α β A ξ : ℝ) :
    HasDerivAt (fun a ↦ ansatzPhi a β A ξ) (-1) α := by
  rw [show (fun a ↦ ansatzPhi a β A ξ) = fun a ↦ ansatzVarphi β A ξ - a from
    funext fun a ↦ ansatzPhi_def a β A ξ]
  simpa using (hasDerivAt_const α (ansatzVarphi β A ξ)).fun_sub (hasDerivAt_id α)

/-- Equation `\eqref{der_beta}` of Lemma `\ref{chain_rule}`:
`\partial_\beta \phi = -2 \sin(\phi + \alpha) / (1 - \beta^2)`. -/
theorem hasDerivAt_ansatzPhi_beta {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A ξ : ℝ) :
    HasDerivAt (fun b ↦ ansatzPhi α b A ξ)
      (-2 * Real.sin (ansatzPhi α β A ξ + α) / (1 - β ^ 2)) β := by
  set θ : ℝ := 2 * (Real.pi * ξ + A)
  have hden : 1 + β * Real.cos θ ≠ 0 := (one_add_beta_cos_pos hβ0 hβ1 θ).ne'
  have hD : 1 + 2 * β * Real.cos θ + β ^ 2 ≠ 0 := (poisson_denom_pos hβ0 hβ1 θ).ne'
  have h1β : 1 - β ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - β ^ 2).ne'
  rw [show (fun b ↦ ansatzPhi α b A ξ) =
    fun b ↦ (θ - α) - 2 * Real.arctan (b * Real.sin θ / (1 + b * Real.cos θ)) by
      ext b; rw [ansatzPhi_def, ansatzVarphi_def]; dsimp [θ]; ring]
  have hnum : HasDerivAt (fun b : ℝ ↦ b * Real.sin θ) (Real.sin θ) β := by
    simpa using (hasDerivAt_id β).mul_const (Real.sin θ)
  have hbot : HasDerivAt (fun b : ℝ ↦ 1 + b * Real.cos θ) (Real.cos θ) β := by
    simpa using (hasDerivAt_const β (1 : ℝ)).fun_add ((hasDerivAt_id β).mul_const (Real.cos θ))
  refine ((hasDerivAt_const β (θ - α)).fun_sub
    (((hnum.fun_div hbot hden).arctan).const_mul (2 : ℝ))).congr_deriv ?_
  rw [ansatzPhi_def, sub_add_cancel, sin_ansatzVarphi hβ0 hβ1 A ξ]
  have hsq : 1 + (β * Real.sin θ / (1 + β * Real.cos θ)) ^ 2 =
      (1 + 2 * β * Real.cos θ + β ^ 2) / (1 + β * Real.cos θ) ^ 2 := by
    field_simp [hden]; nlinarith [Real.sin_sq_add_cos_sq θ]
  change 0 - 2 * (1 / (1 + (β * Real.sin θ / (1 + β * Real.cos θ)) ^ 2) *
    ((Real.sin θ * (1 + β * Real.cos θ) - β * Real.sin θ * Real.cos θ) /
      (1 + β * Real.cos θ) ^ 2)) =
    -2 * ((1 - β ^ 2) * Real.sin θ / (1 + 2 * β * Real.cos θ + β ^ 2)) / (1 - β ^ 2)
  rw [hsq]; field_simp [hden, hD, h1β]; ring

/-- Equation `\eqref{der_A}` of Lemma `\ref{chain_rule}`:
`\partial_A \phi = 2(1 - 2\beta \cos(\phi + \alpha) + \beta^2) / (1 - \beta^2)`. -/
theorem hasDerivAt_ansatzPhi_A {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A ξ : ℝ) :
    HasDerivAt (fun a ↦ ansatzPhi α β a ξ)
      (2 * (1 - 2 * β * Real.cos (ansatzPhi α β A ξ + α) + β ^ 2) / (1 - β ^ 2)) A := by
  rw [show (fun a ↦ ansatzPhi α β a ξ) =
    fun a ↦ (fun u ↦ 2 * u - 2 * Real.arctan (β * Real.sin (2 * u) / (1 + β * Real.cos (2 * u))))
      (Real.pi * ξ + a) - α by ext a; rw [ansatzPhi_def, ansatzVarphi_def]]
  have hlin : HasDerivAt (fun a : ℝ ↦ Real.pi * ξ + a) 1 A := by
    simpa using (hasDerivAt_const A (Real.pi * ξ)).fun_add (hasDerivAt_id A)
  refine (((hasDerivAt_ansatzVarphi_aux hβ0 hβ1 (Real.pi * ξ + A)).comp A hlin).fun_sub
    (hasDerivAt_const A α)).congr_deriv ?_
  rw [sub_zero, mul_one, mul_div_assoc, one_sub_sq_div_eq_cos_ansatzPhi hβ0 hβ1 α A ξ,
    mul_div_assoc]

/-- Spatial derivative `\partial_\xi \phi(\alpha, \beta, A, \xi)`. -/
theorem hasDerivAt_ansatzPhi_xi {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A ξ : ℝ) :
    HasDerivAt (fun x ↦ ansatzPhi α β A x)
      (2 * Real.pi * (1 - β ^ 2) / (1 + 2 * β * Real.cos (2 * (Real.pi * ξ + A)) + β ^ 2)) ξ := by
  rw [show (fun x ↦ ansatzPhi α β A x) =
    fun x ↦ (fun u ↦ 2 * u - 2 * Real.arctan (β * Real.sin (2 * u) / (1 + β * Real.cos (2 * u))))
      (Real.pi * x + A) - α by ext x; rw [ansatzPhi_def, ansatzVarphi_def]]
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x + A) Real.pi ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul Real.pi).fun_add (hasDerivAt_const ξ A)
  refine (((hasDerivAt_ansatzVarphi_aux hβ0 hβ1 (Real.pi * ξ + A)).comp ξ hlin).fun_sub
    (hasDerivAt_const ξ α)).congr_deriv ?_
  ring

/-- Uniform positive lower and upper bounds on `deriv (ansatzPhi α β A) ξ`. -/
theorem deriv_ansatzPhi_xi_bounds {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A ξ : ℝ) :
    0 < 2 * Real.pi * (1 - β) / (1 + β) ∧
      2 * Real.pi * (1 - β) / (1 + β) ≤ deriv (ansatzPhi α β A) ξ ∧
      deriv (ansatzPhi α β A) ξ ≤ 2 * Real.pi * (1 + β) / (1 - β) := by
  rw [(hasDerivAt_ansatzPhi_xi hβ0 hβ1 α A ξ).deriv]
  have h1m : 0 < 1 - β := sub_pos.mpr hβ1
  have h1p : 0 < 1 + β := by linarith
  have hD : 0 < 1 + 2 * β * Real.cos (2 * (Real.pi * ξ + A)) + β ^ 2 :=
    poisson_denom_pos hβ0 hβ1 _
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ h1p hD,
      show 2 * Real.pi * (1 - β ^ 2) * (1 + β) = 2 * Real.pi * (1 - β) * (1 + β) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.cos_le_one (2 * (Real.pi * ξ + A))])
      (by positivity)
  · rw [div_le_div_iff₀ hD h1m,
      show 2 * Real.pi * (1 - β ^ 2) * (1 - β) = 2 * Real.pi * (1 + β) * (1 - β) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.neg_one_le_cos (2 * (Real.pi * ξ + A))])
      (by positivity)

/-- Global Lipschitz bound `2π(1 + β)/(1 - β)` for `ξ ↦ ansatzPhi α β A ξ`. -/
theorem lipschitzWith_ansatzPhi_xi {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A : ℝ) :
    LipschitzWith
      ⟨2 * Real.pi * (1 + β) / (1 - β),
        div_nonneg (by positivity) (sub_nonneg.mpr hβ1.le)⟩
      (ansatzPhi α β A) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun ξ ↦ (hasDerivAt_ansatzPhi_xi hβ0 hβ1 α A ξ).differentiableAt) fun ξ ↦ ?_
  have hb := deriv_ansatzPhi_xi_bounds hβ0 hβ1 α A ξ
  change ‖deriv (ansatzPhi α β A) ξ‖ ≤ 2 * Real.pi * (1 + β) / (1 - β)
  rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hb.1 hb.2.1)]
  exact hb.2.2

/-- Strict monotonicity of `ξ ↦ ansatzPhi α β A ξ` for `β ∈ [0, 1)`. -/
theorem strictMono_ansatzPhi_xi {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A : ℝ) :
    StrictMono (ansatzPhi α β A) :=
  strictMono_of_deriv_pos fun ξ ↦
    let hb := deriv_ansatzPhi_xi_bounds hβ0 hβ1 α A ξ; lt_of_lt_of_le hb.1 hb.2.1

end ChainRuleAndDeriv

/-! ### 5. Ordering and `2π`-Spread Properties (`\eqref{phi_prop_1}`, `\eqref{phi_prop_2}`) -/

section DiscreteOrdering

theorem ansatzNode_strictMono (N : ℕ) : StrictMono (ansatzNode N) := fun i j hij ↦ by
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by
    have : 0 < N := lt_of_le_of_lt (Nat.zero_le _) j.isLt; positivity
  rw [ansatzNode_def, ansatzNode_def]
  exact div_lt_div_of_pos_right (by linarith [Nat.cast_lt (α := ℝ).mpr hij]) hNpos

/-- Strict ordering `\phi_i < \phi_j` for `i < j` (strengthening `\eqref{phi_prop_1}`). -/
theorem ansatzPhiNode_strictMono (N : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A : ℝ) :
    StrictMono (ansatzPhiNode N α β A) :=
  (strictMono_ansatzPhi_xi hβ0 hβ1 α A).comp (ansatzNode_strictMono N)

/-- Monotonicity `\phi_i \le \phi_j` for `i \le j` (`\eqref{phi_prop_1}`). -/
theorem ansatzPhiNode_mono (N : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A : ℝ) :
    Monotone (ansatzPhiNode N α β A) :=
  (ansatzPhiNode_strictMono N hβ0 hβ1 α A).monotone

/-- Spread bound `0 ≤ \phi_{N-1} - \phi_0 < 2π` (`\eqref{phi_prop_2}`). -/
theorem ansatzPhiNode_last_sub_first_bounds {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (α A : ℝ) :
    0 ≤ ansatzPhiNode N α β A ⟨N - 1, by omega⟩ - ansatzPhiNode N α β A ⟨0, by omega⟩ ∧
      ansatzPhiNode N α β A ⟨N - 1, by omega⟩ - ansatzPhiNode N α β A ⟨0, by omega⟩ <
        2 * Real.pi := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsm := strictMono_ansatzPhi_xi hβ0 hβ1 α A
  refine ⟨sub_nonneg.mpr (ansatzPhiNode_mono N hβ0 hβ1 α A (Fin.mk_le_mk.mpr (Nat.zero_le _))), ?_⟩
  have h0 : (0 : ℝ) < ansatzNode N ⟨0, by omega⟩ := by
    rw [ansatzNode_def]; simp only [Nat.cast_zero, mul_zero, zero_add]; positivity
  have h1 : ansatzNode N ⟨N - 1, by omega⟩ < 1 := by
    rw [ansatzNode_def, Fin.val_mk, Nat.cast_sub hN, Nat.cast_one, div_lt_one (by positivity)]
    linarith
  have hshift : ansatzPhi α β A 1 - ansatzPhi α β A 0 = 2 * Real.pi := by
    rw [ansatzPhi_def, ansatzPhi_def, show (1 : ℝ) = 0 + 1 by norm_num, ansatzVarphi_shift_one]
    ring
  rw [ansatzPhiNode_def, ansatzPhiNode_def]; linarith [hsm h0, hsm h1]

end DiscreteOrdering

/-! ### 6. Lemma `first_int`: Product Formula and Explicit `A_N(α, β)` -/

section FirstIntegral

private lemma ansatzRoot_injective (N : ℕ) : Function.Injective (ansatzRoot N) := by
  intro i j hij
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hij' : Complex.exp (Complex.I * ((2 * Real.pi * ansatzNode N i : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * ansatzNode N j : ℝ) : ℂ)) := by
    have hrew : ∀ k : Fin N, Complex.exp (Complex.I * ((2 * Real.pi * ansatzNode N k : ℝ) : ℂ)) =
        ansatzRoot N k := fun k ↦ by dsimp [ansatzRoot]; congr 1; push_cast; ring
    rw [hrew i, hrew j, hij]
  obtain ⟨m, hm⟩ := eq_of_cexp_I_mul_eq hij'
  have hdiff : ansatzNode N i - ansatzNode N j = (m : ℝ) := by nlinarith [Real.pi_pos]
  have hlt : |ansatzNode N i - ansatzNode N j| < 1 := by
    rw [ansatzNode_def, ansatzNode_def, show (2 * (i : ℝ) + 1) / (2 * N) -
      (2 * (j : ℝ) + 1) / (2 * N) = ((i : ℝ) - (j : ℝ)) / N by field_simp [hN0]; ring,
      abs_div, Nat.abs_cast, div_lt_one (Nat.cast_pos.mpr hNpos), abs_lt]
    constructor <;> linarith [Nat.cast_lt (α := ℝ).mpr i.isLt, Nat.cast_lt (α := ℝ).mpr j.isLt,
      Nat.cast_nonneg (α := ℝ) (i : ℕ), Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  rw [hdiff] at hlt
  have hm0 : m = 0 := by have := abs_lt.mp (show |m| < 1 by exact_mod_cast hlt); omega
  rw [hm0, Int.cast_zero, sub_eq_zero] at hdiff
  exact (ansatzNode_strictMono N).injective hdiff

private lemma prod_sub_ansatzRoot {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    ∏ j : Fin N, (z - ansatzRoot N j) = z ^ N + 1 := by
  classical
  let s : Finset ℂ := Finset.univ.image (ansatzRoot N)
  have hcard : s.card = N := by
    rw [Finset.card_image_of_injective _ (ansatzRoot_injective N), Finset.card_univ,
      Fintype.card_fin]
  let P : ℂ[X] := X ^ N + 1
  let Q : ℂ[X] := ∏ a ∈ s, (X - Polynomial.C a)
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
  have hQ_deg : Q.natDegree = N := by
    dsimp [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ ↦ Polynomial.monic_X_sub_C a)]
    simp [hcard]
  have hQdvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C
      Function.injective_id hab) fun a ha ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp [P, ansatzRoot_pow_N hN j]
  have hQP : Q = P := by
    have hP_deg : P.natDegree = N := by dsimp [P]; exact Polynomial.natDegree_X_pow_add_C
    have h := Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      hQ_monic hQdvd (by rw [hP_deg, hQ_deg])
    rw [hP_monic.leadingCoeff, map_one, one_mul] at h; exact h.symm
  have heval := congrArg (Polynomial.eval z) hQP
  simp only [Q, P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one] at heval
  rwa [Finset.prod_image (fun a _ b _ h ↦ ansatzRoot_injective N h)] at heval

private lemma prod_mul_ansatzRoot_add {N : ℕ} (hN : 1 ≤ N) (C β : ℂ) (hC : C ≠ 0) :
    ∏ j : Fin N, (C * ansatzRoot N j + β) = β ^ N + (-1 : ℂ) ^ N * C ^ N := by
  simp_rw [show ∀ j : Fin N, C * ansatzRoot N j + β = (-C) * ((-β / C) - ansatzRoot N j) from
      fun j ↦ by field_simp [hC]; ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_sub_ansatzRoot hN (-β / C)]
  rw [div_pow, mul_add, mul_one, show (-C) ^ N = (-1 : ℂ) ^ N * C ^ N by
    rw [neg_eq_neg_one_mul, mul_pow], show (-β) ^ N = (-1 : ℂ) ^ N * β ^ N by
    rw [neg_eq_neg_one_mul, mul_pow]]
  have hneg1 : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by rw [← mul_pow]; norm_num
  field_simp [pow_ne_zero N hC]
  rw [mul_add, ← mul_assoc, hneg1, one_mul]

private lemma prod_one_add_mul_ansatzRoot {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    ∏ j : Fin N, (1 + w * ansatzRoot N j) = 1 + (-w) ^ N := by
  by_cases hw : w = 0
  · subst hw; simp [zero_pow (by omega : N ≠ 0)]
  · rw [Finset.prod_congr rfl fun j _ ↦ add_comm (1 : ℂ) _, prod_mul_ansatzRoot_add hN w 1 hw,
      one_pow, show (-w) ^ N = (-1 : ℂ) ^ N * w ^ N by rw [neg_eq_neg_one_mul, mul_pow]]

/-- Product of `exp(i φ_i)` over `i : Fin N` (used in Lemma `\ref{first_int}`). -/
theorem prod_cexp_ansatzPhiNode {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (α A : ℝ) :
    ∏ i : Fin N, Complex.exp (Complex.I * (ansatzPhiNode N α β A i : ℂ)) =
      Complex.exp (-Complex.I * (N : ℂ) * (α : ℂ)) *
        ((β : ℂ) ^ N + (-1 : ℂ) ^ N * Complex.exp (2 * Complex.I * (N : ℂ) * (A : ℂ))) /
        (1 + (-(β : ℂ)) ^ N * Complex.exp (2 * Complex.I * (N : ℂ) * (A : ℂ))) := by
  set C : ℂ := Complex.exp (2 * Complex.I * (A : ℂ))
  have hCN : C ^ N = Complex.exp (2 * Complex.I * (N : ℂ) * (A : ℂ)) := by
    dsimp [C]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hterm : ∀ i : Fin N, Complex.exp (Complex.I * (ansatzPhiNode N α β A i : ℂ)) =
      Complex.exp (-Complex.I * (α : ℂ)) * (C * ansatzRoot N i + (β : ℂ)) /
        (1 + ((β : ℂ) * C) * ansatzRoot N i) := fun i ↦ by
    rw [ansatzPhiNode_def, cexp_ansatzPhi hβ0 hβ1 α A (ansatzNode N i)]; dsimp [C, ansatzRoot]
  simp_rw [hterm]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, prod_mul_ansatzRoot_add hN C (β : ℂ) (Complex.exp_ne_zero _),
    prod_one_add_mul_ansatzRoot hN ((β : ℂ) * C), ← Complex.exp_nat_mul,
    show (N : ℂ) * (-Complex.I * (α : ℂ)) = -Complex.I * (N : ℂ) * (α : ℂ) by ring,
    show -((β : ℂ) * C) = (-(β : ℂ)) * C by ring, mul_pow, hCN]

/-- Equation `\eqref{first_int_express}` of Lemma `\ref{first_int}`: conserved product formula
`exp(i N q)` in the `(α, β, A)` coordinates. -/
theorem first_int_express {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {α A q : ℝ} (hq : kuramotoMeanPhase (ansatzPhiVec N α β A) = q) :
    Complex.exp (Complex.I * (N : ℂ) * (q : ℂ)) =
      Complex.exp (-Complex.I * (N : ℂ) * (α : ℂ)) *
        ((β : ℂ) ^ N + (-1 : ℂ) ^ N * Complex.exp (2 * Complex.I * (N : ℂ) * (A : ℂ))) /
        (1 + (-(β : ℂ)) ^ N * Complex.exp (2 * Complex.I * (N : ℂ) * (A : ℂ))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ i : Fin N, ansatzPhiNode N α β A i = (N : ℝ) * q := by
    rw [kuramotoMeanPhase_def] at hq; simp only [ansatzPhiVec_apply] at hq
    have hmul := congrArg (fun x ↦ (N : ℝ) * x) hq; rwa [mul_inv_cancel_left₀ hN0] at hmul
  rw [← prod_cexp_ansatzPhiNode hN hβ0 hβ1 α A, ← Complex.exp_sum, ← Finset.mul_sum,
    ← Complex.ofReal_sum, hsum]
  congr 1; push_cast; ring

/-- Equation `\eqref{A_express}` of Lemma `\ref{first_int}`: explicit determination of `A` modulo
`π / N` as a function of `α`, `β`, and mean phase `q`. -/
theorem first_int_A_express {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {α A q : ℝ} (hq : kuramotoMeanPhase (ansatzPhiVec N α β A) = q) :
    ∃ k : ℤ,
      A = (α + q + Real.pi) / 2 +
        (N : ℝ)⁻¹ * Real.arctan
          (β ^ N * Real.sin ((N : ℝ) * (α + q)) / (1 - β ^ N * Real.cos ((N : ℝ) * (α + q)))) +
        (k : ℝ) * (Real.pi / N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβN0 : 0 ≤ β ^ N := pow_nonneg hβ0 N
  have hβN1 : β ^ N < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
  set γ : ℝ := (N : ℝ) * (α + q)
  set u : ℂ := Complex.exp (Complex.I * (γ : ℂ))
  set E : ℂ := Complex.exp (2 * Complex.I * (N : ℂ) * (A : ℂ))
  set b : ℂ := ((β ^ N : ℝ) : ℂ)
  have hneg1 : (-1 : ℂ) ^ N = Complex.exp (Complex.I * (N : ℂ) * (Real.pi : ℂ)) := by
    rw [show Complex.I * (N : ℂ) * (Real.pi : ℂ) = (N : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hden1 : 1 + (-(β : ℂ)) ^ N * E ≠ 0 := by
    have h := one_add_mul_cexp_ne_zero hβN0 hβN1 (2 * (N : ℝ) * A + (N : ℝ) * Real.pi)
    have hβ_eq : (-(β : ℂ)) ^ N = b * (-1 : ℂ) ^ N := by
      dsimp [b]; rw [neg_eq_neg_one_mul, mul_pow]; push_cast; ring
    convert h using 2
    rw [hβ_eq, hneg1, mul_assoc]
    congr 1; dsimp [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hden2 : 1 - b * u ≠ 0 := by
    have h := one_add_mul_cexp_ne_zero hβN0 hβN1 (γ + Real.pi)
    convert h using 1
    rw [show Complex.I * ((γ + Real.pi : ℝ) : ℂ) =
      Complex.I * (γ : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; dsimp [u, b]; ring
  have hstep1 : u * (1 + (-1 : ℂ) ^ N * b * E) = b + (-1 : ℂ) ^ N * E := by
    have hmul := congrArg (fun z ↦ Complex.exp (Complex.I * (N : ℂ) * (α : ℂ)) *
      (1 + (-(β : ℂ)) ^ N * E) * z) (first_int_express hN hβ0 hβ1 hq)
    have hL : Complex.exp (Complex.I * (N : ℂ) * (α : ℂ)) * (1 + (-(β : ℂ)) ^ N * E) *
        Complex.exp (Complex.I * (N : ℂ) * (q : ℂ)) = u * (1 + (-1 : ℂ) ^ N * b * E) := by
      have hu_eq : Complex.exp (Complex.I * (N : ℂ) * (α : ℂ)) *
          Complex.exp (Complex.I * (N : ℂ) * (q : ℂ)) = u := by
        dsimp [u, γ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hb_eq : (-(β : ℂ)) ^ N = (-1 : ℂ) ^ N * b := by
        dsimp [b]; rw [neg_eq_neg_one_mul, mul_pow]; push_cast; ring
      rw [← hu_eq, hb_eq]; ring
    have hR : Complex.exp (Complex.I * (N : ℂ) * (α : ℂ)) * (1 + (-(β : ℂ)) ^ N * E) *
        (Complex.exp (-Complex.I * (N : ℂ) * (α : ℂ)) *
          ((β : ℂ) ^ N + (-1 : ℂ) ^ N * E) / (1 + (-(β : ℂ)) ^ N * E)) = b + (-1 : ℂ) ^ N * E := by
      rw [show Complex.exp (Complex.I * (N : ℂ) * (α : ℂ)) * (1 + (-(β : ℂ)) ^ N * E) *
          (Complex.exp (-Complex.I * (N : ℂ) * (α : ℂ)) *
            ((β : ℂ) ^ N + (-1 : ℂ) ^ N * E) / (1 + (-(β : ℂ)) ^ N * E)) =
          (Complex.exp (Complex.I * (N : ℂ) * (α : ℂ)) *
            Complex.exp (-Complex.I * (N : ℂ) * (α : ℂ))) *
          (((β : ℂ) ^ N + (-1 : ℂ) ^ N * E) * (1 + (-(β : ℂ)) ^ N * E) /
            (1 + (-(β : ℂ)) ^ N * E)) by ring,
        mul_div_cancel_right₀ _ hden1, ← Complex.exp_add,
        show Complex.I * (N : ℂ) * (α : ℂ) + -Complex.I * (N : ℂ) * (α : ℂ) = 0 by ring,
        Complex.exp_zero, one_mul]
      dsimp [b]; push_cast; ring
    rwa [hL, hR] at hmul
  set w : ℂ := (1 - b * Complex.exp (-Complex.I * (γ : ℂ))) /
    (1 - b * Complex.exp (Complex.I * (γ : ℂ)))
  have hE_eq : E = Complex.exp (Complex.I * ((N : ℝ) * (α + q + Real.pi) : ℝ)) * w := by
    have hneg1_sq : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by rw [← mul_pow]; norm_num
    have hE_sol : E * (1 - b * u) = (-1 : ℂ) ^ N * (u - b) := by
      have hsub : (-1 : ℂ) ^ N * E * (1 - b * u) = u - b := by linear_combination -hstep1
      calc E * (1 - b * u) = ((-1 : ℂ) ^ N * (-1 : ℂ) ^ N) * (E * (1 - b * u)) := by
            rw [hneg1_sq, one_mul]
        _ = (-1 : ℂ) ^ N * ((-1 : ℂ) ^ N * E * (1 - b * u)) := by ring
        _ = (-1 : ℂ) ^ N * (u - b) := by rw [hsub]
    have hu_inv : u * Complex.exp (-Complex.I * (γ : ℂ)) = 1 := by
      dsimp [u]; rw [← Complex.exp_add]; simp
    have hnum_w : (-1 : ℂ) ^ N * (u - b) =
        Complex.exp (Complex.I * ((N : ℝ) * (α + q + Real.pi) : ℝ)) *
          (1 - b * Complex.exp (-Complex.I * (γ : ℂ))) := by
      rw [show Complex.exp (Complex.I * ((N : ℝ) * (α + q + Real.pi) : ℝ)) = (-1 : ℂ) ^ N * u by
        rw [hneg1]; dsimp [u, γ]; rw [← Complex.exp_add]; congr 1; push_cast; ring]
      calc (-1 : ℂ) ^ N * (u - b) = (-1 : ℂ) ^ N * (u - b * 1) := by ring
        _ = (-1 : ℂ) ^ N * (u - b * (u * Complex.exp (-Complex.I * (γ : ℂ)))) := by rw [hu_inv]
        _ = (-1 : ℂ) ^ N * u * (1 - b * Complex.exp (-Complex.I * (γ : ℂ))) := by ring
    dsimp [w]; rw [eq_div_of_mul_eq hden2 hE_sol, hnum_w, mul_div_assoc]
  have hw := one_sub_mul_cexp_div_eq_cexp hβN0 hβN1 γ
  have hE_eq' : Complex.exp (Complex.I * ((2 * (N : ℝ) * A : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((N : ℝ) * (α + q + Real.pi) +
        2 * Real.arctan (β ^ N * Real.sin γ / (1 - β ^ N * Real.cos γ)) : ℝ) : ℂ)) := by
    have hL : Complex.exp (Complex.I * ((2 * (N : ℝ) * A : ℝ) : ℂ)) = E := by
      dsimp [E]; congr 1; push_cast; ring
    rw [hL, hE_eq, show w = Complex.exp (Complex.I *
      ((2 * Real.arctan (β ^ N * Real.sin γ / (1 - β ^ N * Real.cos γ)) : ℝ) : ℂ)) from hw,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  obtain ⟨k, hk⟩ := eq_of_cexp_I_mul_eq hE_eq'
  exact ⟨k, by field_simp [hN0]; linarith⟩

end FirstIntegral

/-! ### 7. Lemma `inf_constrain` and Midpoint Riemann Sum Estimate -/

section InfConstrain

private lemma integral_abs_midpoint (a b : ℝ) (hab : a ≤ b) :
    ∫ x in a..b, |(a + b) / 2 - x| = (b - a) ^ 2 / 4 := by
  set m : ℝ := (a + b) / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hcont : Continuous (fun x : ℝ ↦ |m - x|) := (continuous_const.sub continuous_id).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a m) (hcont.intervalIntegrable m b)]
  have h1 : ∫ x in a..m, |m - x| = ∫ x in a..m, (m - x) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le ham] at hx; exact abs_of_nonneg (by linarith [hx.2])
  have h2 : ∫ x in m..b, |m - x| = ∫ x in m..b, (x - m) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hmb] at hx; rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hx.1])
  have hid : ∀ c d : ℝ, IntervalIntegrable (fun x : ℝ ↦ x) MeasureTheory.volume c d :=
    fun c d ↦ (continuous_id : Continuous fun x : ℝ ↦ x).intervalIntegrable c d
  rw [h1, h2, intervalIntegral.integral_sub intervalIntegrable_const (hid a m),
    intervalIntegral.integral_sub (hid m b) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, integral_id, integral_id]
  dsimp [m]; ring

/-- Midpoint Riemann sum error bound for any `L`-Lipschitz function on `[0, 1]`
(`MFL_CL_connection.tex`, lines 89–92). -/
theorem midpoint_riemann_sum_sub_integral_le {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h)
    {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ i : Fin N, h (ansatzNode N i) - ∫ x in (0 : ℝ)..1, h x| ≤
      (L : ℝ) / (4 * N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hcont : Continuous h := hh.continuous
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / N
  have hsplit : ∫ x in (0 : ℝ)..1, h x =
      ∑ i : Fin N, ∫ x in a (i : ℕ)..a ((i : ℕ) + 1), h x := by
    rw [show (0 : ℝ) = a 0 by simp [a], show (1 : ℝ) = a N by simp [a, div_self hNpos.ne'],
      ← intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ ↦ hcont.intervalIntegrable _ _)]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in a k..a (k + 1), h x) N).symm
  have hconst : ∀ i : Fin N, (N : ℝ)⁻¹ * h (ansatzNode N i) =
      ∫ _x in a (i : ℕ)..a ((i : ℕ) + 1), h (ansatzNode N i) := fun i ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    congr 1; dsimp [a]; push_cast; field_simp [hNpos.ne']; ring
  have hdiff : (N : ℝ)⁻¹ * ∑ i : Fin N, h (ansatzNode N i) - ∫ x in (0 : ℝ)..1, h x =
      ∑ i : Fin N, ∫ x in a (i : ℕ)..a ((i : ℕ) + 1), (h (ansatzNode N i) - h x) := by
    rw [hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hconst i, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hcont.intervalIntegrable _ _)]
  rw [hdiff]
  have hterm : ∀ i : Fin N,
      |∫ x in a (i : ℕ)..a ((i : ℕ) + 1), (h (ansatzNode N i) - h x)| ≤
        (L : ℝ) / (4 * (N : ℝ) ^ 2) := fun i ↦ by
    have hab : a (i : ℕ) ≤ a ((i : ℕ) + 1) := by dsimp [a]; gcongr; exact Nat.le_succ _
    have hmid : (a (i : ℕ) + a ((i : ℕ) + 1)) / 2 = ansatzNode N i := by
      dsimp [a]; rw [ansatzNode_def]; push_cast; field_simp [hNpos.ne']; ring
    have hsub_len : a ((i : ℕ) + 1) - a (i : ℕ) = 1 / (N : ℝ) := by
      dsimp [a]; push_cast; field_simp [hNpos.ne']; ring
    calc |∫ x in a (i : ℕ)..a ((i : ℕ) + 1), (h (ansatzNode N i) - h x)|
        ≤ ∫ x in a (i : ℕ)..a ((i : ℕ) + 1), |h (ansatzNode N i) - h x| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a (i : ℕ)..a ((i : ℕ) + 1), (L : ℝ) * |ansatzNode N i - x| :=
          intervalIntegral.integral_mono_on hab
            ((continuous_const.sub hcont).abs.intervalIntegrable _ _)
            ((continuous_const.mul (continuous_const.sub continuous_id).abs).intervalIntegrable _ _)
            fun x _ ↦ by simpa [Real.dist_eq] using hh.dist_le_mul (ansatzNode N i) x
      _ = (L : ℝ) * ∫ x in a (i : ℕ)..a ((i : ℕ) + 1), |(a (i : ℕ) + a ((i : ℕ) + 1)) / 2 - x| := by
          rw [intervalIntegral.integral_const_mul, hmid]
      _ = (L : ℝ) * ((a ((i : ℕ) + 1) - a (i : ℕ)) ^ 2 / 4) := by rw [integral_abs_midpoint _ _ hab]
      _ = (L : ℝ) / (4 * (N : ℝ) ^ 2) := by rw [hsub_len]; field_simp [hNpos.ne']
  calc |∑ i : Fin N, ∫ x in a (i : ℕ)..a ((i : ℕ) + 1), (h (ansatzNode N i) - h x)|
      ≤ ∑ i : Fin N, |∫ x in a (i : ℕ)..a ((i : ℕ) + 1), (h (ansatzNode N i) - h x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, (L : ℝ) / (4 * (N : ℝ) ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (L : ℝ) / (4 * N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-- Exact integral of the continuous ansatz over `[0, 1]`:
`∫_0^1 \phi(\alpha, \beta, A, \xi) d\xi = -\alpha + 2A + \pi`. -/
theorem integral_ansatzPhi {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A : ℝ) :
    ∫ ξ in (0 : ℝ)..1, ansatzPhi α β A ξ = -α + 2 * A + Real.pi := by
  let g : ℝ → ℝ := fun θ ↦ Real.arctan (β * Real.sin θ / (1 + β * Real.cos θ))
  have hg_cont : Continuous g :=
    Real.continuous_arctan.comp ((continuous_const.mul Real.continuous_sin).div
      (continuous_const.add (continuous_const.mul Real.continuous_cos)) fun θ ↦
        (one_add_beta_cos_pos hβ0 hβ1 θ).ne')
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp [g]; rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hg_odd : ∀ θ : ℝ, g (-θ) = -g θ := fun θ ↦ by
    dsimp [g]; rw [Real.sin_neg, Real.cos_neg, mul_neg, neg_div, Real.arctan_neg]
  have hg_int_zero : ∫ θ in (-Real.pi)..Real.pi, g θ = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) g
    simp only [neg_neg] at hcomp
    have hodd : ∫ x in (-Real.pi)..Real.pi, g (-x) = -(∫ x in (-Real.pi)..Real.pi, g x) := by
      simp_rw [hg_odd, intervalIntegral.integral_neg]
    linarith
  have hg_comp_zero : ∫ ξ in (0 : ℝ)..1, g (2 * Real.pi * ξ + 2 * A) = 0 := by
    have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (c := 2 * Real.pi) (d := 2 * A) (f := g) Real.two_pi_pos.ne'
    simp only [mul_zero, zero_add, mul_one] at hsub
    have hper := hg_per.intervalIntegral_add_eq (2 * A) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, hg_int_zero] at hper
    rw [show 2 * Real.pi + 2 * A = 2 * A + 2 * Real.pi by ring, hper, smul_zero] at hsub
    exact hsub
  rw [show (fun ξ ↦ ansatzPhi α β A ξ) =
    fun ξ ↦ (2 * Real.pi * ξ + (2 * A - α)) - 2 * g (2 * Real.pi * ξ + 2 * A) by
      ext ξ; rw [ansatzPhi_def, ansatzVarphi_def]; dsimp [g]
      rw [show 2 * (Real.pi * ξ + A) = 2 * Real.pi * ξ + 2 * A by ring]; ring]
  have hi_mul : IntervalIntegrable (fun ξ : ℝ ↦ 2 * Real.pi * ξ) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_id : Continuous fun x : ℝ ↦ x)).intervalIntegrable 0 1
  have hi_g : IntervalIntegrable (fun ξ : ℝ ↦ 2 * g (2 * Real.pi * ξ + 2 * A))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hg_cont.comp ((continuous_const.mul continuous_id).add
      continuous_const))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (hi_mul.add intervalIntegrable_const) hi_g,
    intervalIntegral.integral_const_mul, hg_comp_zero, mul_zero, sub_zero,
    intervalIntegral.integral_add hi_mul intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Quantitative error bound for the discrete mean phase against its `N → ∞` limit. -/
theorem mean_ansatzPhiNode_sub_limit_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (α A : ℝ) :
    |(N : ℝ)⁻¹ * ∑ i : Fin N, ansatzPhiNode N α β A i - (-α + 2 * A + Real.pi)| ≤
      (Real.pi * (1 + β) / (1 - β)) / (2 * N) := by
  have hbound := midpoint_riemann_sum_sub_integral_le (lipschitzWith_ansatzPhi_xi hβ0 hβ1 α A) hN
  rw [integral_ansatzPhi hβ0 hβ1 α A] at hbound
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1m : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  simp_rw [ansatzPhiNode_def]
  refine hbound.trans_eq ?_
  change (2 * Real.pi * (1 + β) / (1 - β)) / (4 * (N : ℝ)) = _
  field_simp [hNpos.ne', h1m]; ring

/-- Lemma `\ref{inf_constrain}`:
`lim_{N → ∞} N⁻¹ ∑_i \phi_i(\alpha, \beta, A) = -\alpha + 2A + \pi`. -/
theorem tendsto_mean_ansatzPhiNode {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α A : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ansatzPhiNode N α β A i)
      atTop (𝓝 (-α + 2 * A + Real.pi)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := Real.pi * (1 + β) / (1 - β) / 2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNgt : C / ε < N := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))
  rw [Real.dist_eq]
  refine (mean_ansatzPhiNode_sub_limit_le hN1 hβ0 hβ1 α A).trans_lt ?_
  rw [show (Real.pi * (1 + β) / (1 - β)) / (2 * (N : ℝ)) = C / (N : ℝ) by dsimp [C]; ring,
    div_lt_iff₀ hNpos]
  exact ((div_lt_iff₀ hε).mp hNgt).trans_eq (mul_comm _ _)

end InfConstrain

end Papers.arxiv_2608_24453
