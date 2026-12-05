module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.Examples
public import Papers.arxiv_2609_18118.WFRFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Closed-Form 1D Gaussian Feynman--Kac--Girsanov Flow and Convergence

This module establishes the closed-form single-step and $N$-step Feynman--Kac--Girsanov
potential recursions for the 1D Gaussian target $V_\pi(x) = x^2 / 4$ (`fkWPotentialStep_gaussian`,
`fkWTerminalPotential_gaussian_iter`), proves rigorous $O(1/M)$ convergence as $M \to \infty$
(`tendsto_fkWTerminalPotential_gaussian`), and verifies that the closed-form quadratic Wasserstein
flow operator `gaussianSW` equals this Feynman--Kac--Girsanov limit
(`tendsto_fkWTerminalPotential_gaussianSW`).

## Main declarations

- `Papers.arxiv_2609_18118.fkWPotentialStep_gaussian`: single-step closed form for
  $\mathcal{E}_1^{(\tau)}$ on centered 1D quadratics.
- `Papers.arxiv_2609_18118.gaussianFKShiftIter`,
  `Papers.arxiv_2609_18118.fkWTerminalPotential_gaussian_iter`: closed-form $N$-step
  Feynman--Kac--Girsanov terminal potential $\mathcal{E}_N^{(\tau)}$.
- `Papers.arxiv_2609_18118.tendsto_fkWTerminalPotential_gaussian`: pointwise limit as
  $M \to \infty$ with step size $2t/M$.
- `Papers.arxiv_2609_18118.gaussianSW`,
  `Papers.arxiv_2609_18118.tendsto_fkWTerminalPotential_gaussianSW`: exact Wasserstein flow
  operator on 1D centered quadratic potentials matching the Feynman--Kac--Girsanov limit.

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 3 (`\label{lem:Wlogconc}`, Remark 1) & Appendix A.1:
    closed-form 1D Gaussian Feynman--Kac--Girsanov limit.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ODE Set Topology

namespace Papers.arxiv_2609_18118

section GaussianFeynmanKacConvergence

/-- Second-order Taylor bound $|e^{-\tau} - (1 - \tau)| \le \tau^2$ for $\tau \in [0, 1]$. -/
theorem abs_exp_neg_sub_one_sub_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    |Real.exp (-τ) - (1 - τ)| ≤ τ ^ 2 := by
  have h_eq : Real.exp (-τ) - (1 - τ) =
      Real.exp (-(0 + τ)) - Real.exp (-0) - τ * (-Real.exp (-0)) := by simp; ring
  rw [h_eq]
  refine (ODE.second_deriv_mvt_bound (f := fun s : ℝ ↦ Real.exp (-s))
    (f' := fun s : ℝ ↦ -Real.exp (-s)) (f'' := fun s : ℝ ↦ Real.exp (-s)) (a := 0) (b := 1)
    (M := 1) ?_ ?_ zero_le_one ?_ ⟨le_rfl, zero_le_one⟩ hτ0 ⟨by linarith, by linarith⟩).trans_eq
    (one_mul _)
  · intro s _; simpa using (hasDerivAt_id s).neg.exp
  · intro s _
    exact ((((hasDerivAt_id s).neg.exp).const_mul (-1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)
  · intro s hs
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hs.1])

private lemma abs_log_one_add_sub_le {x : ℝ} (hx0 : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have h_hi : Real.log (1 + x) ≤ x := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  let f : ℝ → ℝ := fun s ↦ Real.log (1 + s) - (s - s ^ 2)
  let f' : ℝ → ℝ := fun s ↦ (1 + s)⁻¹ - (1 - 2 * s)
  have hf_d : ∀ s ∈ Set.Icc 0 x, HasDerivAt f (f' s) s := fun s hs ↦
    ((((hasDerivAt_id s).const_add 1).log (by have := hs.1; dsimp; linarith)).sub
      ((hasDerivAt_id s).sub (hasDerivAt_pow 2 s))).congr_deriv (by
        simp [f', Nat.cast_ofNat, pow_one])
  have hf_mono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun s hs ↦ (hf_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hf_d s (interior_subset hs)).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have hden : 0 < 1 + s := by linarith
        dsimp only [f']
        rw [← one_div, sub_nonneg, le_div_iff₀ hden]
        nlinarith)
  have h_lo : x - x ^ 2 ≤ Real.log (1 + x) := by
    have h := hf_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [f, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Second-order Taylor bound $|\log(1 - x) + x| \le 2 x^2$ for $x \in [0, 1/2]$. -/
theorem abs_log_one_sub_add_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have h_hi : Real.log (1 - x) ≤ -x := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - x)
  let f : ℝ → ℝ := fun s ↦ Real.log (1 - s) + s + 2 * s ^ 2
  let f' : ℝ → ℝ := fun s ↦ -(1 - s)⁻¹ + 1 + 4 * s
  have hf_d : ∀ s ∈ Set.Icc 0 x, HasDerivAt f (f' s) s := fun s hs ↦
    (((((hasDerivAt_id s).const_sub 1).log (by have := hs.2; dsimp; linarith [hx1])).add
      (hasDerivAt_id s)).add ((hasDerivAt_pow 2 s).const_mul 2)).congr_deriv (by
        simp only [f', id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring)
  have hf_mono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun s hs ↦ (hf_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hf_d s (interior_subset hs)).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have hs1 : s ≤ 1 / 2 := (interior_subset hs).2.trans hx1
        have hden : 0 < 1 - s := by linarith
        dsimp only [f']
        have h_eq : -(1 - s)⁻¹ + 1 + 4 * s = s * (3 - 4 * s) / (1 - s) := by
          field_simp [hden.ne']; ring
        rw [h_eq]
        exact div_nonneg (mul_nonneg hs0 (by linarith)) hden.le)
  have h_lo : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
    have h := hf_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [f, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at h
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Discrete error-accumulation induction: step local error $C_1 h^2$ yields global bound
$k C_1 h^2$ for all $k \le N$. -/
theorem recur_error_bound {c_disc c_cont : ℕ → ℝ} {N : ℕ} {h C₁ : ℝ} (_hC₁ : 0 ≤ C₁)
    (h0 : c_disc 0 = c_cont 0)
    (hstep : ∀ k < N, |c_disc (k + 1) - c_cont (k + 1)| ≤ |c_disc k - c_cont k| + C₁ * h ^ 2) :
    ∀ k ≤ N, |c_disc k - c_cont k| ≤ (k : ℝ) * C₁ * h ^ 2 := by
  intro k
  induction k with
  | zero => intro _; simp [h0]
  | succ k ih =>
    intro hk
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    have h1 := (hstep k hk_lt).trans (add_le_add (ih hk_lt.le) le_rfl)
    push_cast
    linarith

private lemma schrodingerKinetic_target2 (z : ℝ) :
    schrodingerKinetic (quadraticInitialPotential 2) z = -(1 / 4 : ℝ) + z ^ 2 / 16 := by
  rw [schrodingerKinetic_apply, laplacian_real_eq_deriv2, gradient_real_eq_deriv,
    deriv2_quadraticInitialPotential, deriv_quadraticInitialPotential, Real.norm_eq_abs, sq_abs]
  ring

/-- Single-step closed-form Gaussian Feynman--Kac--Girsanov update for target
$V_\pi(x) = x^2 / 4$ and quadratic input $\mathcal{G}(z) = d + \frac{c}{2} z^2$:
$$\mathcal{G}_{\mathrm{next}}(y) = d - \frac{\tau}{8} + \frac{1}{2} \log\bigl(1 + \tau(c +
\tau/16)\bigr) + \frac{\mathrm{riccatiWStep}(\tau, 1/8, c)}{2} y^2.$$ -/
theorem fkWPotentialStep_gaussian (d : ℝ) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (y : ℝ) :
    fkWPotentialStep (quadraticInitialPotential 2) τ (fun z : ℝ ↦ d + (c / 2) * z ^ 2) y =
      (d - τ / 8 + (1 / 2) * Real.log (1 + τ * (c + τ / 16))) +
        (riccatiWStep τ (1 / 8) c / 2) * y ^ 2 := by
  set a : ℝ := c + τ / 16
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hden_pos : 0 < 1 + τ * a := by positivity
  set A : ℝ := (1 + τ * a) / (2 * τ)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set z₀ : ℝ := y / (1 + τ * a)
  set K : ℝ := d - τ / 8 + (riccatiWStep τ (1 / 8) c / 2) * y ^ 2
  have h_integrand : ∀ z : ℝ,
      fkWStepIntegrand (quadraticInitialPotential 2) τ (fun w : ℝ ↦ d + (c / 2) * w ^ 2) y z =
        K + A * (z - z₀) ^ 2 := by
    intro z
    dsimp [K, A, z₀, a]
    rw [fkWStepIntegrand_def, schrodingerKinetic_target2, Real.norm_eq_abs, sq_abs,
      riccatiWStep_def]
    have h_a_eq : c + τ / 2 * (1 / 8) = c + τ / 16 := by ring
    rw [h_a_eq]
    field_simp [hτ.ne', hden_pos.ne']
    ring
  have h_int_eq : (∫ z : ℝ, Real.exp (-fkWStepIntegrand (quadraticInitialPotential 2) τ
      (fun w : ℝ ↦ d + (c / 2) * w ^ 2) y z) ∂volume) =
      Real.exp (-K) * Real.sqrt (2 * Real.pi * τ / (1 + τ * a)) := by
    have hpt : (fun z : ℝ ↦ Real.exp (-fkWStepIntegrand (quadraticInitialPotential 2) τ
        (fun w : ℝ ↦ d + (c / 2) * w ^ 2) y z)) =
        fun z : ℝ ↦ Real.exp (-K) * Real.exp (-A * (z - z₀) ^ 2) := by
      ext z
      rw [h_integrand z, neg_add, Real.exp_add]
      congr 1
      ring_nf
    rw [hpt, integral_const_mul]
    congr 1
    rw [integral_sub_right_eq_self (fun w : ℝ ↦ Real.exp (-A * w ^ 2)) z₀,
      integral_gaussian A]
    congr 1
    dsimp [A]
    field_simp [hden_pos.ne']
  rw [fkWPotentialStep_def, h_int_eq, Module.finrank_self]
  have h2piτ : 0 < 2 * Real.pi * τ := by positivity
  have hpre : (2 * Real.pi * τ) ^ (-(1 : ℕ) / (2 : ℝ)) *
      Real.sqrt (2 * Real.pi * τ / (1 + τ * a)) = (Real.sqrt (1 + τ * a))⁻¹ := by
    rw [Nat.cast_one, neg_div, Real.rpow_neg h2piτ.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_div h2piτ.le, ← mul_div_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr h2piτ).ne',
      one_div]
  have harg : (2 * Real.pi * τ) ^ (-(1 : ℕ) / (2 : ℝ)) * (Real.exp (-K) *
      Real.sqrt (2 * Real.pi * τ / (1 + τ * a))) = Real.exp (-K) * (Real.sqrt (1 + τ * a))⁻¹ := by
    rw [← mul_assoc, mul_right_comm, hpre, mul_comm]
  rw [harg, Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero (Real.sqrt_pos.mpr hden_pos).ne'),
    Real.log_exp, Real.log_inv, Real.log_sqrt hden_pos.le]
  dsimp [K, a]
  ring

/-- Constant-shift recursion for the discrete Gaussian Feynman--Kac--Girsanov iteration. -/
@[expose] def gaussianFKShiftIter (τ c₀ d₀ : ℝ) : ℕ → ℝ
  | 0 => d₀
  | k + 1 => gaussianFKShiftIter τ c₀ d₀ k - τ / 8 +
      (1 / 2) * Real.log (1 + τ * (riccatiWIter τ (1 / 8) c₀ k + τ / 16))

/-- Definitional base case for `gaussianFKShiftIter`. -/
@[simp]
theorem gaussianFKShiftIter_zero (τ c₀ d₀ : ℝ) : gaussianFKShiftIter τ c₀ d₀ 0 = d₀ :=
  rfl

/-- Recursive step of `gaussianFKShiftIter`. -/
@[simp]
theorem gaussianFKShiftIter_succ (τ c₀ d₀ : ℝ) (k : ℕ) :
    gaussianFKShiftIter τ c₀ d₀ (k + 1) =
      gaussianFKShiftIter τ c₀ d₀ k - τ / 8 +
        (1 / 2) * Real.log (1 + τ * (riccatiWIter τ (1 / 8) c₀ k + τ / 16)) :=
  rfl

private lemma riccatiWIter_gauss_bounds {c₀ h : ℝ} (hc₀ : 0 < c₀) (hh0 : 0 ≤ h) (_hh4 : h ≤ 4) :
    ∀ k : ℕ, 0 < riccatiWIter h (1 / 8) c₀ k ∧ riccatiWIter h (1 / 8) c₀ k ≤ max c₀ (1 / 4) := by
  set B : ℝ := max c₀ (1 / 4)
  have hB_ge : 1 / 4 ≤ B := le_max_right _ _
  intro k
  induction k with
  | zero => exact ⟨hc₀, le_max_left _ _⟩
  | succ k ih =>
    rw [riccatiWIter_succ, riccatiWStep_def]
    set u : ℝ := riccatiWIter h (1 / 8) c₀ k
    have hnum_pos : 0 < u + h / 2 * (1 / 8) := by linarith [ih.1]
    have hden_pos : 0 < 1 + h * (u + h / 2 * (1 / 8)) := by positivity
    refine ⟨div_pos hnum_pos hden_pos, ?_⟩
    rw [div_le_iff₀ hden_pos]
    rcases le_or_gt u (1 / 4) with hu | hu
    · have h1 : u + h / 2 * (1 / 8) ≤ (1 / 4) * (1 + h * (u + h / 2 * (1 / 8))) := by
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hB_ge hden_pos.le)
    · have hBu : 1 / 16 ≤ B * u := by nlinarith
      have h_mul : 0 ≤ h * (B * u - 1 / 16) := mul_nonneg hh0 (by linarith)
      nlinarith [ih.2, hB_ge, h_mul, sq_nonneg h]

/-- Closed-form $N$-step terminal Feynman--Kac--Girsanov potential for the 1D Gaussian target
$V_\pi(x) = x^2 / 4$ initialized at $V_0(x) = d_0 + \frac{c_0 + 1/4}{2} x^2$. -/
theorem fkWTerminalPotential_gaussian_iter (d₀ : ℝ) {c₀ τ : ℝ} (hc₀ : 0 < c₀) (hτ : 0 < τ)
    (N : ℕ) (y : ℝ) :
    fkWTerminalPotential (quadraticInitialPotential 2)
        (fun z : ℝ ↦ d₀ + (c₀ / 2) * z ^ 2 + (1 / 2) * quadraticInitialPotential 2 z) τ N y =
      (1 / 2) * quadraticInitialPotential 2 y +
        gaussianFKShiftIter τ c₀ d₀ N + (riccatiWIter τ (1 / 8) c₀ N / 2) * y ^ 2 := by
  have h_iter : ∀ k : ℕ, ∀ z : ℝ,
      fkWPotentialIter (quadraticInitialPotential 2)
          (fun w : ℝ ↦ d₀ + (c₀ / 2) * w ^ 2 + (1 / 2) * quadraticInitialPotential 2 w) τ k z =
        gaussianFKShiftIter τ c₀ d₀ k + (riccatiWIter τ (1 / 8) c₀ k / 2) * z ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro z
      simp [fkWPotentialIter_zero]
    | succ k ih =>
      intro z
      have hck_pos : 0 < riccatiWIter τ (1 / 8) c₀ k := by
        clear ih z
        induction k with
        | zero => exact hc₀
        | succ m ihm =>
          rw [riccatiWIter_succ, riccatiWStep_def]
          exact div_pos (by positivity) (by positivity)
      rw [fkWPotentialIter_succ, show fkWPotentialIter (quadraticInitialPotential 2)
          (fun w : ℝ ↦ d₀ + (c₀ / 2) * w ^ 2 + (1 / 2) * quadraticInitialPotential 2 w) τ k =
          fun w : ℝ ↦ gaussianFKShiftIter τ c₀ d₀ k +
            (riccatiWIter τ (1 / 8) c₀ k / 2) * w ^ 2 from funext ih]
      rw [fkWPotentialStep_gaussian _ hck_pos hτ z, gaussianFKShiftIter_succ, riccatiWIter_succ]
  rw [fkWTerminalPotential_def, h_iter N y]
  ring

/-- Uniform upper and positivity bounds $0 < \mathrm{riccatiWHypSol}(1/4, c_0, s) \le
\max(c_0, 1/4)$ for $s \ge 0$ and $c_0 > 0$. -/
theorem riccatiWHypSol_quarter_bounds {c₀ s : ℝ} (hc₀ : 0 < c₀) (hs : 0 ≤ s) :
    0 < riccatiWHypSol (1 / 4) c₀ s ∧ riccatiWHypSol (1 / 4) c₀ s ≤ max c₀ (1 / 4) := by
  refine ⟨riccatiWHypSol_pos (by norm_num) hc₀ hs, ?_⟩
  rw [riccatiWHypSol_def]
  set E : ℝ := Real.exp (-4 * (1 / 4) * s)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hden : 0 < (1 / 4 + c₀) + E * (1 / 4 - c₀) := by
    rcases le_total c₀ (1 / 4) with h | h
    · nlinarith
    · have : 1 * (1 / 4 - c₀) ≤ E * (1 / 4 - c₀) := mul_le_mul_of_nonpos_right hE_le (by linarith)
      linarith
  rw [mul_div_assoc', div_le_iff₀ hden]
  rcases le_total c₀ (1 / 4) with h | h
  · have h1 : (1 / 4) * ((1 / 4 + c₀) - E * (1 / 4 - c₀)) ≤
        (1 / 4) * ((1 / 4 + c₀) + E * (1 / 4 - c₀)) := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hden.le)
  · have h2 : (1 / 4) * ((1 / 4 + c₀) - E * (1 / 4 - c₀)) ≤
        c₀ * ((1 / 4 + c₀) + E * (1 / 4 - c₀)) := by
      have hid : c₀ * ((1 / 4 + c₀) + E * (1 / 4 - c₀)) -
          (1 / 4) * ((1 / 4 + c₀) - E * (1 / 4 - c₀)) =
          (c₀ - 1 / 4) * (c₀ + 1 / 4) * (1 - E) := by ring
      have hpos : 0 ≤ (c₀ - 1 / 4) * (c₀ + 1 / 4) * (1 - E) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hden.le)

/-- Convergence of the $M$-step Feynman--Kac--Girsanov terminal potential for the 1D Gaussian
target $V_\pi(x) = x^2 / 4$ as $M \to \infty$ with step size $h_M = 2 t / M$:
$$\lim_{M \to \infty} \mathcal{E}_M^{(2t/M)}(y) =
  \frac{y^2}{8} + d_0 + \frac{1}{2}\log\bigl((\tfrac{1}{2} + 2 c_0) + (\tfrac{1}{2} - 2 c_0)
  e^{-t}\bigr) + \frac{c_W(t)}{2} y^2.$$ -/
theorem tendsto_fkWTerminalPotential_gaussian (d₀ : ℝ) {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht : 0 < t)
    (y : ℝ) :
    Tendsto
      (fun M : ℕ ↦
        fkWTerminalPotential (quadraticInitialPotential 2)
          (fun z : ℝ ↦ d₀ + (c₀ / 2) * z ^ 2 + (1 / 2) * quadraticInitialPotential 2 z)
          (2 * t / (M : ℝ)) M y)
      atTop
      (𝓝 ((1 / 2) * quadraticInitialPotential 2 y +
        (d₀ + (1 / 2) * Real.log ((1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * Real.exp (-t))) +
        (riccatiWHypSol (1 / 4) c₀ t / 2) * y ^ 2)) := by
  set B : ℝ := max c₀ (1 / 4)
  have hB_ge : 1 / 4 ≤ B := le_max_right _ _
  have hB_pos : 0 < B := by linarith
  set c_W : ℝ → ℝ := fun s ↦ riccatiWHypSol (1 / 4) c₀ s
  set yc : ℝ → ℝ := fun s ↦ c_W (s / 2)
  set yc' : ℝ → ℝ := fun s ↦ 1 / 16 - (yc s) ^ 2
  set yc'' : ℝ → ℝ := fun s ↦ -2 * yc s * yc' s
  have hyc_d : ∀ s ∈ Set.Icc 0 (2 * t), HasDerivAt yc (yc' s) s := fun s hs ↦ by
    have hd := (hasDerivAt_riccatiWHypSol (b := 1 / 4) (c₀ := c₀) (t := s / 2)
      (by norm_num) hc₀ (by linarith [hs.1])).comp s ((hasDerivAt_id s).div_const 2)
    refine hd.congr_deriv ?_
    dsimp [yc', yc, c_W]
    ring
  have hyc_bounds : ∀ s ∈ Set.Icc 0 (2 * t), 0 < yc s ∧ yc s ≤ B := fun s hs ↦
    riccatiWHypSol_quarter_bounds hc₀ (by linarith [hs.1])
  have hyc'_d : ∀ s ∈ Set.Icc 0 (2 * t), HasDerivAt yc' (yc'' s) s := fun s hs ↦ by
    have hd := ((hyc_d s hs).pow 2).const_sub (1 / 16 : ℝ)
    refine hd.congr_deriv ?_
    dsimp [yc'', yc']; ring
  set Mc : ℝ := 2 * B * (1 / 16 + B ^ 2)
  have hyc''_b : ∀ s ∈ Set.Icc 0 (2 * t), |yc'' s| ≤ Mc := fun s hs ↦ by
    have h1 := hyc_bounds s hs
    have hyc_abs : |yc s| ≤ B := by rw [abs_of_pos h1.1]; exact h1.2
    have h2 : |yc' s| ≤ 1 / 16 + B ^ 2 := by
      calc |1 / 16 - (yc s) ^ 2| ≤ |1 / 16| + |(yc s) ^ 2| := abs_sub _ _
        _ = 1 / 16 + (yc s) ^ 2 := by
            rw [abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg _)]
        _ ≤ 1 / 16 + B ^ 2 := by
            gcongr
            · exact h1.1.le
            · exact h1.2
    dsimp [yc'']
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hyc_abs zero_le_two) h2 (abs_nonneg _)
      (by positivity)
  set Mstep_c : ℝ := (1 / 16) * B + (B + 1 / 16) * (1 / 16 + B ^ 2)
  have h_loc_c : ∀ {u h : ℝ}, 0 ≤ u → u ≤ B → 0 ≤ h → h ≤ 1 →
      |riccatiWStep h (1 / 8) u - (u + h * (1 / 16 - u ^ 2))| ≤ Mstep_c * h ^ 2 := by
    intro u h hu0 huB hh0 hh1
    have hden1 : 1 ≤ 1 + h * (u + h / 2 * (1 / 8)) := by nlinarith
    have hden_pos : 0 < 1 + h * (u + h / 2 * (1 / 8)) := by linarith
    have hid : riccatiWStep h (1 / 8) u - (u + h * (1 / 16 - u ^ 2)) =
        -(h ^ 2 * ((1 / 16) * u + (u + h / 16) * (1 / 16 - u ^ 2))) /
          (1 + h * (u + h / 2 * (1 / 8))) := by
      rw [riccatiWStep_def]
      field_simp [hden_pos.ne']
      ring
    rw [hid, abs_div, abs_neg, abs_mul, abs_of_pos hden_pos, abs_of_nonneg (sq_nonneg h),
      mul_comm (h ^ 2)]
    refine (div_le_self (by positivity) hden1).trans ?_
    gcongr
    have h1 : |(1 / 16) * u| ≤ (1 / 16) * B := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hu0]
      exact mul_le_mul_of_nonneg_left huB (by positivity)
    have h2 : |u + h / 16| ≤ B + 1 / 16 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h3 : |1 / 16 - u ^ 2| ≤ 1 / 16 + B ^ 2 := by
      calc |1 / 16 - u ^ 2| ≤ |1 / 16| + |u ^ 2| := abs_sub _ _
        _ = 1 / 16 + u ^ 2 := by rw [abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg u)]
        _ ≤ 1 / 16 + B ^ 2 := by gcongr
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
  set ψ : ℝ → ℝ := fun s ↦
    d₀ + (1 / 2) * Real.log ((1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * Real.exp (-s / 2))
  set ψ' : ℝ → ℝ := fun s ↦ (1 / 2) * (yc s - 1 / 4)
  set ψ'' : ℝ → ℝ := fun s ↦ (1 / 2) * yc' s
  have hD_pos : ∀ s : ℝ, 0 ≤ s →
      0 < (1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * Real.exp (-s / 2) := by
    intro s hs
    have hE_pos : 0 < Real.exp (-s / 2) := Real.exp_pos _
    have hE_le : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hid : (1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * Real.exp (-s / 2) =
        (1 / 2) * (1 + Real.exp (-s / 2)) + 2 * c₀ * (1 - Real.exp (-s / 2)) := by ring
    rw [hid]
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * c₀) (by linarith : 0 ≤ 1 - Real.exp (-s / 2))]
  have hψ_d : ∀ s ∈ Set.Icc 0 (2 * t), HasDerivAt ψ (ψ' s) s := by
    intro s hs
    have hE_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-r / 2))
        (-(1 / 2) * Real.exp (-s / 2)) s :=
      (((hasDerivAt_id s).neg).div_const 2).exp.congr_deriv (by simp; ring)
    have hD_d : HasDerivAt
        (fun r : ℝ ↦ (1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * Real.exp (-r / 2))
        ((1 / 2 - 2 * c₀) * (-(1 / 2) * Real.exp (-s / 2))) s :=
      (hE_d.const_mul _).const_add _
    have hlog_d := ((hD_d.log (hD_pos s hs.1).ne').const_mul (1 / 2 : ℝ)).const_add d₀
    refine hlog_d.congr_deriv ?_
    dsimp [ψ', yc, c_W]
    rw [riccatiWHypSol_def]
    have h4b : -4 * (1 / 4 : ℝ) * (s / 2) = -s / 2 := by ring
    rw [h4b]
    set E := Real.exp (-s / 2)
    have hden1 : (1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * E ≠ 0 := (hD_pos s hs.1).ne'
    have hden3 : 1 + c₀ * 4 - c₀ * E * 4 + E ≠ 0 := by
      intro h0
      apply hden1
      linarith
    have hid1 : (1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * E =
        (1 + c₀ * 4 - c₀ * E * 4 + E) / 2 := by ring
    have hid2 : 1 / 4 + c₀ + E * (1 / 4 - c₀) =
        (1 + c₀ * 4 - c₀ * E * 4 + E) / 4 := by ring
    rw [hid1, hid2]
    field_simp [hden3]
    ring
  have hψ'_d : ∀ s ∈ Set.Icc 0 (2 * t), HasDerivAt ψ' (ψ'' s) s := fun s hs ↦
    ((hyc_d s hs).sub_const (1 / 4)).const_mul (1 / 2)
  set Mψ : ℝ := (1 / 2) * (1 / 16 + B ^ 2)
  have hψ''_b : ∀ s ∈ Set.Icc 0 (2 * t), |ψ'' s| ≤ Mψ := fun s hs ↦ by
    have h1 := hyc_bounds s hs
    dsimp [ψ'', yc', Mψ]
    rw [abs_mul, abs_of_pos (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |1 / 16 - (yc s) ^ 2| ≤ |1 / 16| + |(yc s) ^ 2| := abs_sub _ _
      _ = 1 / 16 + (yc s) ^ 2 := by rw [abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg _)]
      _ ≤ 1 / 16 + B ^ 2 := by
          gcongr
          · exact h1.1.le
          · exact h1.2
  set Cc : ℝ := Mstep_c + Mc
  set Cd : ℝ := (B + 1) ^ 2 / 2 + 1 / 32 + Mψ
  have hCc_nn : 0 ≤ Cc := by positivity
  have hCd_nn : 0 ≤ Cd := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (2 * t) 1)
  have hd_err : ∀ M : ℕ, M₀ ≤ M →
      |gaussianFKShiftIter (2 * t / (M : ℝ)) c₀ d₀ M -
          (d₀ + (1 / 2) * Real.log ((1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * Real.exp (-t)))| ≤
        (M : ℝ) * (t * Cc + Cd) * (2 * t / (M : ℝ)) ^ 2 := by
    intro M hM
    have hM_gt : max (2 * t) 1 < (M : ℝ) := lt_of_lt_of_le hM₀ (Nat.cast_le.mpr hM)
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (by positivity) hM_gt
    set h : ℝ := 2 * t / (M : ℝ)
    have hh0 : 0 < h := div_pos (by positivity) hM_pos
    have hh1 : h ≤ 1 := (div_le_one hM_pos).mpr (le_trans (le_max_left _ _) hM_gt.le)
    have hmem : ∀ k ≤ M, (k : ℝ) * h ∈ Set.Icc 0 (2 * t) := fun k hk ↦ by
      refine ⟨by positivity, ?_⟩
      calc (k : ℝ) * h ≤ (M : ℝ) * h :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh0.le
        _ = 2 * t := by dsimp [h]; field_simp [hM_pos.ne']
    have hcb : ∀ k : ℕ, 0 < riccatiWIter h (1 / 8) c₀ k ∧ riccatiWIter h (1 / 8) c₀ k ≤ B :=
      riccatiWIter_gauss_bounds hc₀ hh0.le (by linarith)
    have hc_err : ∀ k ≤ M,
        |riccatiWIter h (1 / 8) c₀ k - yc ((k : ℝ) * h)| ≤ (k : ℝ) * Cc * h ^ 2 := by
      refine recur_error_bound hCc_nn (by simp [yc, c_W, riccatiWHypSol_zero]) fun k hk ↦ ?_
      have hk_m := hmem k hk.le
      have hk1_m : (k : ℝ) * h + h ∈ Set.Icc 0 (2 * t) := by
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hmem (k + 1) hk
      have h1 := riccatiWStep_nonexpansive hh0.le
        (by linarith [(hcb k).1] : 0 ≤ riccatiWIter h (1 / 8) c₀ k + h / 2 * (1 / 8))
        (by linarith [(hyc_bounds _ hk_m).1] : 0 ≤ yc ((k : ℝ) * h) + h / 2 * (1 / 8))
      have h2 := h_loc_c (hyc_bounds _ hk_m).1.le (hyc_bounds _ hk_m).2 hh0.le hh1
      have h3 := ODE.second_deriv_mvt_bound hyc_d hyc'_d (by positivity) hyc''_b hk_m hh0.le hk1_m
      have h_eq1 : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
      have h_neg : |(yc ((k : ℝ) * h) + h * yc' ((k : ℝ) * h)) - yc ((k : ℝ) * h + h)| =
          |yc ((k : ℝ) * h + h) - yc ((k : ℝ) * h) - h * yc' ((k : ℝ) * h)| := by
        rw [← abs_neg]; congr 1; ring
      rw [h_eq1, riccatiWIter_succ]
      calc |riccatiWStep h (1 / 8) (riccatiWIter h (1 / 8) c₀ k) - yc ((k : ℝ) * h + h)|
          ≤ |riccatiWStep h (1 / 8) (riccatiWIter h (1 / 8) c₀ k) -
                riccatiWStep h (1 / 8) (yc ((k : ℝ) * h))| +
              (|riccatiWStep h (1 / 8) (yc ((k : ℝ) * h)) -
                  (yc ((k : ℝ) * h) + h * yc' ((k : ℝ) * h))| +
                |yc ((k : ℝ) * h + h) - yc ((k : ℝ) * h) - h * yc' ((k : ℝ) * h)|) := by
            linarith [abs_sub_le (riccatiWStep h (1 / 8) (riccatiWIter h (1 / 8) c₀ k))
              (riccatiWStep h (1 / 8) (yc ((k : ℝ) * h))) (yc ((k : ℝ) * h + h)),
              abs_sub_le (riccatiWStep h (1 / 8) (yc ((k : ℝ) * h)))
                (yc ((k : ℝ) * h) + h * yc' ((k : ℝ) * h)) (yc ((k : ℝ) * h + h)),
              h_neg]
        _ ≤ |riccatiWIter h (1 / 8) c₀ k - yc ((k : ℝ) * h)| + (Mstep_c * h ^ 2 + Mc * h ^ 2) :=
            add_le_add h1 (add_le_add h2 h3)
        _ = |riccatiWIter h (1 / 8) c₀ k - yc ((k : ℝ) * h)| + Cc * h ^ 2 := by dsimp [Cc]; ring
    have hd_all : ∀ k ≤ M,
        |gaussianFKShiftIter h c₀ d₀ k - ψ ((k : ℝ) * h)| ≤
          (k : ℝ) * (t * Cc + Cd) * h ^ 2 := by
      have h0_eq : gaussianFKShiftIter h c₀ d₀ 0 = ψ ((0 : ℕ) * h) := by
        dsimp [ψ]
        rw [Nat.cast_zero, zero_mul, neg_zero, zero_div,
          Real.exp_zero, mul_one, show (1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) = 1 by ring,
          Real.log_one, mul_zero, add_zero]
      refine recur_error_bound (by positivity) h0_eq fun k hk ↦ ?_
      have hk_m := hmem k hk.le
      have hk1_m : (k : ℝ) * h + h ∈ Set.Icc 0 (2 * t) := by
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hmem (k + 1) hk
      set ck := riccatiWIter h (1 / 8) c₀ k
      have hlog := abs_log_one_add_sub_le (x := h * (ck + h / 16))
        (mul_nonneg hh0.le (by linarith [(hcb k).1]))
      have h_step_err :
          |(gaussianFKShiftIter h c₀ d₀ (k + 1) - gaussianFKShiftIter h c₀ d₀ k) -
              (h / 2) * (ck - 1 / 4)| ≤ ((B + 1) ^ 2 / 2 + 1 / 32) * h ^ 2 := by
        have hid : (gaussianFKShiftIter h c₀ d₀ (k + 1) - gaussianFKShiftIter h c₀ d₀ k) -
              (h / 2) * (ck - 1 / 4) =
            (1 / 2) * (Real.log (1 + h * (ck + h / 16)) - h * (ck + h / 16)) + h ^ 2 / 32 := by
          rw [gaussianFKShiftIter_succ]; ring
        rw [hid]
        have hsq1 : (h * (ck + h / 16)) ^ 2 ≤ h ^ 2 * (B + 1) ^ 2 := by
          have : (h * (ck + h / 16)) ^ 2 = h ^ 2 * (ck + h / 16) ^ 2 := by ring
          rw [this]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
          exact pow_le_pow_left₀ (by linarith [(hcb k).1]) (by linarith [(hcb k).2, hh1]) 2
        calc |(1 / 2) * (Real.log (1 + h * (ck + h / 16)) - h * (ck + h / 16)) + h ^ 2 / 32|
            ≤ |(1 / 2) * (Real.log (1 + h * (ck + h / 16)) - h * (ck + h / 16))| + |h ^ 2 / 32| :=
              abs_add_le _ _
          _ = (1 / 2) * |Real.log (1 + h * (ck + h / 16)) - h * (ck + h / 16)| + h ^ 2 / 32 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                abs_of_nonneg (div_nonneg (sq_nonneg h) (by norm_num))]
          _ ≤ (1 / 2) * (h ^ 2 * (B + 1) ^ 2) + h ^ 2 / 32 := by linarith
          _ = ((B + 1) ^ 2 / 2 + 1 / 32) * h ^ 2 := by ring
      have hψ_mvt := ODE.second_deriv_mvt_bound hψ_d hψ'_d (by positivity) hψ''_b hk_m hh0.le hk1_m
      have hc_bound_k : (h / 2) * |ck - yc ((k : ℝ) * h)| ≤ t * Cc * h ^ 2 := by
        calc (h / 2) * |ck - yc ((k : ℝ) * h)|
            ≤ (h / 2) * ((k : ℝ) * Cc * h ^ 2) :=
              mul_le_mul_of_nonneg_left (hc_err k hk.le) (half_pos hh0).le
          _ = (((k : ℝ) * h) / 2) * (Cc * h ^ 2) := by ring
          _ ≤ t * (Cc * h ^ 2) := by
              gcongr
              linarith [hk_m.2]
          _ = t * Cc * h ^ 2 := by ring
      have h_eq1 : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
      rw [h_eq1]
      have h_split : gaussianFKShiftIter h c₀ d₀ (k + 1) - ψ ((k : ℝ) * h + h) =
          (gaussianFKShiftIter h c₀ d₀ k - ψ ((k : ℝ) * h)) +
            ((gaussianFKShiftIter h c₀ d₀ (k + 1) - gaussianFKShiftIter h c₀ d₀ k) -
              (h / 2) * (ck - 1 / 4)) +
            (h / 2) * (ck - yc ((k : ℝ) * h)) -
            (ψ ((k : ℝ) * h + h) - ψ ((k : ℝ) * h) - h * ψ' ((k : ℝ) * h)) := by
        dsimp [ψ']; ring
      rw [h_split]
      calc |gaussianFKShiftIter h c₀ d₀ k - ψ ((k : ℝ) * h) +
              (gaussianFKShiftIter h c₀ d₀ (k + 1) - gaussianFKShiftIter h c₀ d₀ k -
                h / 2 * (ck - 1 / 4)) +
              h / 2 * (ck - yc ((k : ℝ) * h)) -
              (ψ ((k : ℝ) * h + h) - ψ ((k : ℝ) * h) - h * ψ' ((k : ℝ) * h))|
          ≤ |gaussianFKShiftIter h c₀ d₀ k - ψ ((k : ℝ) * h)| +
              |(gaussianFKShiftIter h c₀ d₀ (k + 1) - gaussianFKShiftIter h c₀ d₀ k) -
                (h / 2) * (ck - 1 / 4)| +
              |(h / 2) * (ck - yc ((k : ℝ) * h))| +
              |ψ ((k : ℝ) * h + h) - ψ ((k : ℝ) * h) - h * ψ' ((k : ℝ) * h)| := by
            linarith [abs_sub (gaussianFKShiftIter h c₀ d₀ k - ψ ((k : ℝ) * h) +
                (gaussianFKShiftIter h c₀ d₀ (k + 1) - gaussianFKShiftIter h c₀ d₀ k -
                  h / 2 * (ck - 1 / 4)) + h / 2 * (ck - yc ((k : ℝ) * h)))
                (ψ ((k : ℝ) * h + h) - ψ ((k : ℝ) * h) - h * ψ' ((k : ℝ) * h)),
              abs_add_le (gaussianFKShiftIter h c₀ d₀ k - ψ ((k : ℝ) * h) +
                (gaussianFKShiftIter h c₀ d₀ (k + 1) - gaussianFKShiftIter h c₀ d₀ k -
                  h / 2 * (ck - 1 / 4))) (h / 2 * (ck - yc ((k : ℝ) * h))),
              abs_add_le (gaussianFKShiftIter h c₀ d₀ k - ψ ((k : ℝ) * h))
                (gaussianFKShiftIter h c₀ d₀ (k + 1) - gaussianFKShiftIter h c₀ d₀ k -
                  h / 2 * (ck - 1 / 4))]
        _ ≤ |gaussianFKShiftIter h c₀ d₀ k - ψ ((k : ℝ) * h)| +
              (((B + 1) ^ 2 / 2 + 1 / 32) * h ^ 2 + t * Cc * h ^ 2 + Mψ * h ^ 2) := by
            rw [abs_mul, abs_of_pos (half_pos hh0)]
            linarith
        _ = |gaussianFKShiftIter h c₀ d₀ k - ψ ((k : ℝ) * h)| + (t * Cc + Cd) * h ^ 2 := by
            dsimp [Cd]; ring
    have hM_err := hd_all M le_rfl
    have hMt : (M : ℝ) * h = 2 * t := by dsimp [h]; field_simp [hM_pos.ne']
    have hψ_val : ψ ((M : ℝ) * h) =
        d₀ + (1 / 2) * Real.log ((1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * Real.exp (-t)) := by
      rw [hMt]; dsimp [ψ]; ring_nf
    simpa only [← hψ_val] using hM_err
  have hd_tend : Tendsto (fun M : ℕ ↦ gaussianFKShiftIter (2 * t / (M : ℝ)) c₀ d₀ M) atTop
      (𝓝 (d₀ + (1 / 2) * Real.log ((1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * Real.exp (-t)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun M : ℕ ↦ (4 * t ^ 2 * (t * Cc + Cd)) / (M : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max M₀ 1)] with M hM
      have hM0 : M₀ ≤ M := le_trans (le_max_left _ _) hM
      have hM1 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hM)
      calc ‖gaussianFKShiftIter (2 * t / (M : ℝ)) c₀ d₀ M -
              (d₀ + (1 / 2) * Real.log ((1 / 2 + 2 * c₀) + (1 / 2 - 2 * c₀) * Real.exp (-t)))‖
          ≤ (M : ℝ) * (t * Cc + Cd) * (2 * t / (M : ℝ)) ^ 2 := hd_err M hM0
        _ = (4 * t ^ 2 * (t * Cc + Cd)) / (M : ℝ) := by field_simp [hM1.ne']; ring
    · simpa using (tendsto_const_nhds (x := 4 * t ^ 2 * (t * Cc + Cd))).div_atTop
        tendsto_natCast_atTop_atTop
  have hc_tend : Tendsto (fun M : ℕ ↦ riccatiWIter (2 * t / (M : ℝ)) (1 / 8) c₀ M) atTop
      (𝓝 (riccatiWHypSol (1 / 4) c₀ t)) := by
    have htend := tendsto_riccatiWIter_hyp (b := 1 / 4) (c₀ := c₀) (t := t)
      (by norm_num) hc₀ ht.le
    rwa [show (2 * (1 / 4 : ℝ) ^ 2 : ℝ) = 1 / 8 by norm_num] at htend
  have h_ev_eq :
      (fun M : ℕ ↦
        fkWTerminalPotential (quadraticInitialPotential 2)
          (fun z : ℝ ↦ d₀ + (c₀ / 2) * z ^ 2 + (1 / 2) * quadraticInitialPotential 2 z)
          (2 * t / (M : ℝ)) M y) =ᶠ[atTop]
      (fun M : ℕ ↦ (1 / 2) * quadraticInitialPotential 2 y +
        gaussianFKShiftIter (2 * t / (M : ℝ)) c₀ d₀ M +
        (riccatiWIter (2 * t / (M : ℝ)) (1 / 8) c₀ M / 2) * y ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    exact fkWTerminalPotential_gaussian_iter d₀ hc₀ (div_pos (by positivity) hM_pos) M y
  refine ((tendsto_const_nhds.add hd_tend).add
    ((hc_tend.div_const 2).mul_const (y ^ 2))).congr' h_ev_eq.symm

/-- Closed-form Wasserstein flow operator $S_W(\tau, U)$ on 1D quadratic potentials
$U(x) = d + \frac{c + 1/4}{2} x^2$ relative to target $V_\pi(x) = x^2 / 4$. -/
@[expose] def gaussianSW (τ : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  U 0 + (1 / 2) * Real.log ((1 / 2 + 2 * (2 * (U 1 - U 0) - 1 / 4)) +
    (1 / 2 - 2 * (2 * (U 1 - U 0) - 1 / 4)) * Real.exp (-τ)) +
    ((1 / 4 + riccatiWHypSol (1 / 4) (2 * (U 1 - U 0) - 1 / 4) τ) / 2) * x ^ 2

/-- Definitional unfolding lemma for `gaussianSW`. -/
theorem gaussianSW_def (τ : ℝ) (U : ℝ → ℝ) (x : ℝ) :
    gaussianSW τ U x =
      U 0 + (1 / 2) * Real.log ((1 / 2 + 2 * (2 * (U 1 - U 0) - 1 / 4)) +
        (1 / 2 - 2 * (2 * (U 1 - U 0) - 1 / 4)) * Real.exp (-τ)) +
        ((1 / 4 + riccatiWHypSol (1 / 4) (2 * (U 1 - U 0) - 1 / 4) τ) / 2) * x ^ 2 :=
  rfl

/-- Verification that `gaussianSW τ U` equals the exact $M \to \infty$ Feynman--Kac--Girsanov
terminal potential limit for any strictly log-concave quadratic $U(z) = d + \frac{c + 1/4}{2} z^2$
($c > 0$, $\tau > 0$). -/
theorem tendsto_fkWTerminalPotential_gaussianSW (d : ℝ) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (y : ℝ) :
    Tendsto
      (fun M : ℕ ↦
        fkWTerminalPotential (quadraticInitialPotential 2)
          (fun z : ℝ ↦ d + ((c + 1 / 4) / 2) * z ^ 2) (2 * τ / (M : ℝ)) M y)
      atTop
      (𝓝 (gaussianSW τ (fun z : ℝ ↦ d + ((c + 1 / 4) / 2) * z ^ 2) y)) := by
  have h_U : (fun z : ℝ ↦ d + ((c + 1 / 4) / 2) * z ^ 2) =
      fun z : ℝ ↦ d + (c / 2) * z ^ 2 + (1 / 2) * quadraticInitialPotential 2 z := by
    ext z; simp only [quadraticInitialPotential_apply]; ring
  have h_sw : gaussianSW τ (fun z : ℝ ↦ d + ((c + 1 / 4) / 2) * z ^ 2) y =
      (1 / 2) * quadraticInitialPotential 2 y +
        (d + (1 / 2) * Real.log ((1 / 2 + 2 * c) + (1 / 2 - 2 * c) * Real.exp (-τ))) +
        (riccatiWHypSol (1 / 4) c τ / 2) * y ^ 2 := by
    dsimp only [gaussianSW, quadraticInitialPotential_apply]
    have h0 : d + (c + 1 / 4) / 2 * (0 : ℝ) ^ 2 = d := by ring
    have hc_eq : 2 * ((d + ((c + 1 / 4) / 2) * (1 : ℝ) ^ 2) - d) - 1 / 4 = c := by ring
    rw [h0, hc_eq]
    ring
  have h_tend := tendsto_fkWTerminalPotential_gaussian d hc hτ y
  rwa [← h_U, ← h_sw] at h_tend

end GaussianFeynmanKacConvergence

end Papers.arxiv_2609_18118

end

end
