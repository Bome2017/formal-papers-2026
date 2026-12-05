module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vencislav Popov, "$m$-Bell and $m$-Stirling
   numbers: Iterated binomial transforms, hyper-Bessel functions, and moments of the
   Conway--Maxwell--Poisson distribution", arXiv:2608.12011, https://arxiv.org/abs/2608.12011.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Euler Operator, Carrier Systems, and Hyper-Bessel Functions

This module formalizes the analytic and algebraic theory of Euler-operator carrier systems and
Delerue's hyper-Bessel functions from Vencislav Popov's preprint (`arXiv:2608.12011`), in Lean with
standard axioms.

## Main definitions

* `eulerDerivOp` and `formalEulerDerivOp`: the Euler operator $x D = x \frac{d}{dx}$ on real
  functions and on formal power series `PowerSeries R`.
* `IsCarrierSystemOn` and `IsFormalCarrierSystem`: cyclic first-order carrier systems of modulus
  $m \ge 1$ on open subsets of $(0, \infty)$ and in `PowerSeries R`.
* `hyperBessel` and `hyperBesselPS`: Delerue's hyper-Bessel functions $C^{(m)}_r(x)$ and their
  formal power series `hyperBesselPS R m r`.

## Main results

* `eulerDerivOp_iterate_eq_sum_stirlingSecond` and
  `formalEulerDerivOp_iterate_eq_sum_stirlingSecond`: the Stirling change-of-basis identity
  $(xD)^n = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} x^k D^k$ on open sets and in `PowerSeries R`.
* `eulerDerivOp_iterate_comp_log` and `sum_stirlingSecond_mul_iteratedDeriv_comp_log`: pullback
  of the $m$-Bell ODE $D_x^m g(x) = e^{mx} g(x)$ along $t = e^x$ to $(tD_t)^m f = t^m f$.
* `IsCarrierSystemOn.contDiffOn_infty`, `IsCarrierSystemOn.analyticOnNhd`,
  `IsCarrierSystemOn.contDiffOn`, and `IsCarrierSystemOn.eulerDerivOp_iterate_primary`:
  analyticity bootstrapping and the $m$-th order eigenvalue ODE $(xD)^m f_0 = x^m f_0$.
* `isCarrierSystemOn_exp`, `isFormalCarrierSystem_exp`, `isCarrierSystemOn_besselI`,
  `isCarrierSystemOn_besselK`, and `bessel_wronskian`: concrete carrier systems for $m = 1, 2$
  and the modified Bessel Wronskian $I_0(x) K_1(x) + I_1(x) K_0(x) = x^{-1}$.
* `analyticOnNhd_hyperBessel`, `contDiff_hyperBessel`, `isCarrierSystemOn_hyperBessel`,
  `hyperBessel_one_zero`, `hyperBessel_two_zero`, `hyperBessel_two_one`,
  `hyperBessel_zero_eq_generalized`, and `hyperBessel_eq_mul_generalized`: entire analyticity,
  carrier-system verification, specializations, and ${}_0F_{m-1}$ hypergeometric bridge.

## Source correspondence

* Section 3.1 (`\label{eq-bessel-wronskian-general}`) and Section 4.1 (`\label{eq-xd-bessel}`,
  `\label{def-carrier-system}`, `\label{eq-carrier-ode}`).
* Section 7.2 (`\label{eq-xd-operator-identity}`, `\label{prop-general-ode}`,
  `\label{prop-hyper-bessel}`).
-/

@[expose] public section

namespace Papers.arxiv_2608_12011

open Filter Finset Nat
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Euler Operator `xD`, Stirling Identity, and Log-Pullback ODE -/

section EulerOperator

/-- The Euler differential operator `(x D) f(x) = x * deriv f x` on `ℝ → ℝ`. -/
noncomputable def eulerDerivOp (f : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv f x

/-- Definitional unfolding of `eulerDerivOp`. -/
theorem eulerDerivOp_def (f : ℝ → ℝ) : eulerDerivOp f = fun x ↦ x * deriv f x := rfl

/-- Pointwise evaluation of `eulerDerivOp`. -/
@[simp, grind =]
theorem eulerDerivOp_apply (f : ℝ → ℝ) (x : ℝ) : eulerDerivOp f x = x * deriv f x := rfl

/-- Congruence of `eulerDerivOp` under local equality in `𝓝 x`. -/
theorem eulerDerivOp_congr_of_eventuallyEq {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    eulerDerivOp f x = eulerDerivOp g x := by
  rw [eulerDerivOp_apply, eulerDerivOp_apply, h.deriv_eq]

/-- Congruence of iterated `eulerDerivOp` under local equality in `𝓝 x`. -/
theorem eulerDerivOp_iterate_congr_of_eventuallyEq (n : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) :
    eulerDerivOp^[n] f =ᶠ[𝓝 x] eulerDerivOp^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact eulerDerivOp_congr_of_eventuallyEq hy

private lemma differentiableAt_iteratedDeriv_of_contDiffOn {U : Set ℝ} (hU : IsOpen U)
    {n k : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (hkn : k ≤ n)
    {x : ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ (iteratedDeriv k f) x := by
  have hlt : (k : ℕ∞ω) < ((n + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.lt_succ_of_le hkn
  have hd_at : DifferentiableAt ℝ (iteratedDerivWithin k f U) x :=
    ((hf.differentiableOn_iteratedDerivWithin hlt hU.uniqueDiffOn) x hx).differentiableAt
      (hU.mem_nhds hx)
  have heq : iteratedDerivWithin k f U =ᶠ[𝓝 x] iteratedDeriv k f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact iteratedDerivWithin_of_isOpen hU hy
  exact hd_at.congr_of_eventuallyEq heq.symm

/-- Stirling change-of-basis identity for the Euler operator on an open set `U`:
`(xD)^n f x = ∑ k ≤ n, S(n, k) * x^k * f^(k)(x)`. -/
theorem eulerDerivOp_iterate_eq_sum_stirlingSecond {U : Set ℝ} (hU : IsOpen U) (n : ℕ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f U) {x : ℝ} (hx : x ∈ U) :
    eulerDerivOp^[n] f x =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hev : eulerDerivOp^[n] f =ᶠ[𝓝 x]
        fun y ↦ ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) * y ^ k * iteratedDeriv k f y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (hf.of_le (by exact_mod_cast Nat.le_succ n)) hy
    have hterm : ∀ k ∈ Finset.range (n + 1),
        HasDerivAt (fun y ↦ (Nat.stirlingSecond n k : ℝ) * y ^ k * iteratedDeriv k f y)
          ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x +
              x ^ k * iteratedDeriv (k + 1) f x)) x := fun k hk ↦ by
      have hdk : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
        rw [iteratedDeriv_succ]
        exact (differentiableAt_iteratedDeriv_of_contDiffOn hU hf
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hx).hasDerivAt
      exact (((hasDerivAt_pow k x).const_mul (Nat.stirlingSecond n k : ℝ)).mul hdk).congr_deriv
        (by ring)
    rw [Function.iterate_succ_apply', eulerDerivOp_apply, hev.deriv_eq,
      (HasDerivAt.fun_sum hterm).deriv, Finset.mul_sum]
    have hpow_step : ∀ k : ℕ, x * ((Nat.stirlingSecond n k : ℝ) *
        ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x + x ^ k * iteratedDeriv (k + 1) f x)) =
        (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x +
          (Nat.stirlingSecond n k : ℝ) * x ^ (k + 1) * iteratedDeriv (k + 1) f x := fun k ↦ by
      cases k with
      | zero => simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one, pow_one]; ring
      | succ j => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    simp_rw [hpow_step, Finset.sum_add_distrib]
    have hfirst :
        ∑ k ∈ Finset.range (n + 1),
          (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x =
        ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℝ) * (Nat.stirlingSecond n (j + 1) : ℝ) *
          x ^ (j + 1) * iteratedDeriv (j + 1) f x := by
      rw [Finset.sum_range_succ' _ n]; simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ _ n]; simp [Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self]
    rw [hfirst, ← Finset.sum_add_distrib, Finset.sum_range_succ'
      (fun k ↦ (Nat.stirlingSecond (n + 1) k : ℝ) * x ^ k * iteratedDeriv k f x) (n + 1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.stirlingSecond_succ_succ]; push_cast; ring

/-- The formal Euler differential operator `(x D) F = X * F'` on `PowerSeries R`. -/
noncomputable def formalEulerDerivOp {R : Type*} [CommRing R] (F : PowerSeries R) :
    PowerSeries R := PowerSeries.X * PowerSeries.derivative F

/-- Definitional unfolding of `formalEulerDerivOp`. -/
theorem formalEulerDerivOp_def {R : Type*} [CommRing R] (F : PowerSeries R) :
    formalEulerDerivOp F = PowerSeries.X * PowerSeries.derivative F := rfl

@[simp] theorem formalEulerDerivOp_zero {R : Type*} [CommRing R] :
    formalEulerDerivOp (0 : PowerSeries R) = 0 := by simp [formalEulerDerivOp_def]
@[simp] theorem formalEulerDerivOp_C {R : Type*} [CommRing R] (r : R) :
    formalEulerDerivOp (PowerSeries.C r) = 0 := by simp [formalEulerDerivOp_def]
@[simp] theorem formalEulerDerivOp_one {R : Type*} [CommRing R] :
    formalEulerDerivOp (1 : PowerSeries R) = 0 := by simp [formalEulerDerivOp_def]
@[simp] theorem formalEulerDerivOp_X {R : Type*} [CommRing R] :
    formalEulerDerivOp (PowerSeries.X : PowerSeries R) = PowerSeries.X := by
  simp [formalEulerDerivOp_def]

theorem formalEulerDerivOp_add {R : Type*} [CommRing R] (F G : PowerSeries R) :
    formalEulerDerivOp (F + G) = formalEulerDerivOp F + formalEulerDerivOp G := by
  simp [formalEulerDerivOp_def, mul_add]

theorem formalEulerDerivOp_sub {R : Type*} [CommRing R] (F G : PowerSeries R) :
    formalEulerDerivOp (F - G) = formalEulerDerivOp F - formalEulerDerivOp G := by
  simp [formalEulerDerivOp_def, mul_sub]

theorem formalEulerDerivOp_C_mul {R : Type*} [CommRing R] (r : R) (F : PowerSeries R) :
    formalEulerDerivOp (PowerSeries.C r * F) = PowerSeries.C r * formalEulerDerivOp F := by
  simp only [formalEulerDerivOp_def, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul]
  ring

theorem formalEulerDerivOp_mul {R : Type*} [CommRing R] (F G : PowerSeries R) :
    formalEulerDerivOp (F * G) = F * formalEulerDerivOp G + G * formalEulerDerivOp F := by
  simp only [formalEulerDerivOp_def, Derivation.leibniz, smul_eq_mul]; ring

theorem formalEulerDerivOp_X_pow {R : Type*} [CommRing R] (k : ℕ) :
    formalEulerDerivOp ((PowerSeries.X : PowerSeries R) ^ k) =
      (k : PowerSeries R) * PowerSeries.X ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [formalEulerDerivOp_def, PowerSeries.derivative_pow, PowerSeries.derivative_X,
      Nat.add_sub_cancel, mul_one]
    rw [pow_succ]; push_cast; ring

@[simp]
theorem coeff_formalEulerDerivOp {R : Type*} [CommRing R] (F : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (formalEulerDerivOp F) = (k : R) * PowerSeries.coeff k F := by
  cases k with
  | zero => simp [formalEulerDerivOp_def]
  | succ k =>
    rw [formalEulerDerivOp_def, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

@[simp]
theorem coeff_formalEulerDerivOp_iterate {R : Type*} [CommRing R] (n k : ℕ) (F : PowerSeries R) :
    PowerSeries.coeff k (formalEulerDerivOp^[n] F) = (k : R) ^ n * PowerSeries.coeff k F := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', coeff_formalEulerDerivOp, ih, pow_succ]; ring

/-- Formal Stirling change-of-basis identity in `PowerSeries R`:
`(xD)^n F = ∑ k ≤ n, S(n, k) X^k D^k F`. -/
theorem formalEulerDerivOp_iterate_eq_sum_stirlingSecond {R : Type*} [CommRing R]
    (n : ℕ) (F : PowerSeries R) :
    formalEulerDerivOp^[n] F =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : PowerSeries R) * PowerSeries.X ^ k *
          (PowerSeries.derivative^[k] F) := by
  ext m
  rw [coeff_formalEulerDerivOp_iterate, map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff m ((Nat.stirlingSecond n k : PowerSeries R) * PowerSeries.X ^ k *
        (PowerSeries.derivative^[k] F)) =
      (Nat.stirlingSecond n k : R) * (m.descFactorial k : R) * PowerSeries.coeff m F := by
    intro k _
    have hcast : (Nat.stirlingSecond n k : PowerSeries R) =
        PowerSeries.C (Nat.stirlingSecond n k : R) := by simp
    rw [mul_assoc, hcast, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul_iterate_derivative]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hid : (m : R) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * (m.descFactorial k : R) := by
    have h := congrArg (Nat.cast (R := R)) (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m n)
    push_cast at h; exact h
  rw [hid]

private lemma eulerDerivOp_iterate_comp_log_of_le {m k : ℕ} {g f : ℝ → ℝ}
    (hg : ContDiff ℝ m g) (hk : k ≤ m)
    (hf : ∀ y ∈ Set.Ioi (0 : ℝ), f y = g (Real.log y))
    {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    eulerDerivOp^[k] f t = iteratedDeriv k g (Real.log t) := by
  induction k generalizing t with
  | zero => simpa using hf t ht
  | succ k ih =>
    have hev : eulerDerivOp^[k] f =ᶠ[𝓝 t] fun y ↦ iteratedDeriv k g (Real.log y) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy; exact ih (Nat.le_of_succ_le hk) hy
    have hdg : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (Real.log t))
        (Real.log t) := by
      rw [iteratedDeriv_succ]
      exact (hg.differentiable_iteratedDeriv k (by exact_mod_cast hk) (Real.log t)).hasDerivAt
    have hdcomp := hdg.comp t (Real.hasDerivAt_log ht.ne')
    rw [Function.iterate_succ_apply', eulerDerivOp_apply, hev.deriv_eq,
      show deriv (fun y ↦ iteratedDeriv k g (Real.log y)) t =
        iteratedDeriv (k + 1) g (Real.log t) * t⁻¹ from hdcomp.deriv,
      mul_comm _ t⁻¹, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- Pulling back the `m`-Bell exponential ODE `D^m g(x) = exp(m * x) * g(x)` along `t = exp x`
yields `(t D_t)^m f(t) = t^m * f(t)` on `(0, ∞)`. -/
theorem eulerDerivOp_iterate_comp_log {m : ℕ} {g f : ℝ → ℝ}
    (hg : ContDiff ℝ m g)
    (hode : ∀ x : ℝ, iteratedDeriv m g x = Real.exp (m * x) * g x)
    (hf : ∀ y ∈ Set.Ioi (0 : ℝ), f y = g (Real.log y))
    {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    eulerDerivOp^[m] f t = t ^ m * f t := by
  rw [eulerDerivOp_iterate_comp_log_of_le hg le_rfl hf ht, hode, Real.exp_nat_mul,
    Real.exp_log ht, hf t ht]

/-- Stirling-expanded ODE `∑ k ≤ m, S(m, k) * t^k * f^(k)(t) = t^m * f(t)` on `(0, ∞)` for
`f(t) = g(log t)` with `D^m g(x) = exp(m * x) * g(x)`. -/
theorem sum_stirlingSecond_mul_iteratedDeriv_comp_log {m : ℕ} {g f : ℝ → ℝ}
    (hg : ContDiff ℝ m g)
    (hode : ∀ x : ℝ, iteratedDeriv m g x = Real.exp (m * x) * g x)
    (hf : ∀ y ∈ Set.Ioi (0 : ℝ), f y = g (Real.log y))
    {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    ∑ k ∈ Finset.range (m + 1), (Nat.stirlingSecond m k : ℝ) * t ^ k * iteratedDeriv k f t =
      t ^ m * f t := by
  have hlog : ContDiffOn ℝ m Real.log (Set.Ioi 0) :=
    (Real.contDiffOn_log : ContDiffOn ℝ m Real.log {0}ᶜ).mono fun _ hy ↦ hy.ne'
  have hcf : ContDiffOn ℝ m f (Set.Ioi 0) := (hg.comp_contDiffOn hlog).congr fun y hy ↦ hf y hy
  rw [← eulerDerivOp_iterate_eq_sum_stirlingSecond isOpen_Ioi m hcf ht]
  exact eulerDerivOp_iterate_comp_log hg hode hf ht

end EulerOperator

/-! ### 2. Carrier Systems (`IsCarrierSystemOn` and `IsFormalCarrierSystem`) -/

section CarrierSystem

/-- Cyclic first-order carrier system of modulus `m ≥ 1` on an open subset `U ⊆ (0, ∞)`:
each `f r` is differentiable on `U` and satisfies `(xD + r) f r = x * f ((r + 1) % m)`. -/
def IsCarrierSystemOn (m : ℕ) [NeZero m] (U : Set ℝ) (f : Fin m → ℝ → ℝ) : Prop :=
  IsOpen U ∧ U ⊆ Set.Ioi 0 ∧
    ∀ r : Fin m, DifferentiableOn ℝ (f r) U ∧
      ∀ x ∈ U, x * deriv (f r) x + (r.1 : ℝ) * f r x =
        x * f ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ x

/-- Definitional characterization of `IsCarrierSystemOn`. -/
theorem isCarrierSystemOn_def (m : ℕ) [NeZero m] (U : Set ℝ) (f : Fin m → ℝ → ℝ) :
    IsCarrierSystemOn m U f ↔
      IsOpen U ∧ U ⊆ Set.Ioi 0 ∧
        ∀ r : Fin m, DifferentiableOn ℝ (f r) U ∧
          ∀ x ∈ U, x * deriv (f r) x + (r.1 : ℝ) * f r x =
            x * f ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ x :=
  Iff.rfl

theorem IsCarrierSystemOn.isOpen {m : ℕ} [NeZero m] {U : Set ℝ} {f : Fin m → ℝ → ℝ}
    (hf : IsCarrierSystemOn m U f) : IsOpen U := hf.1

theorem IsCarrierSystemOn.subset_Ioi {m : ℕ} [NeZero m] {U : Set ℝ} {f : Fin m → ℝ → ℝ}
    (hf : IsCarrierSystemOn m U f) : U ⊆ Set.Ioi 0 := hf.2.1

theorem IsCarrierSystemOn.differentiableOn {m : ℕ} [NeZero m] {U : Set ℝ} {f : Fin m → ℝ → ℝ}
    (hf : IsCarrierSystemOn m U f) (r : Fin m) : DifferentiableOn ℝ (f r) U :=
  (hf.2.2 r).1

theorem IsCarrierSystemOn.eq_step {m : ℕ} [NeZero m] {U : Set ℝ} {f : Fin m → ℝ → ℝ}
    (hf : IsCarrierSystemOn m U f) (r : Fin m) {x : ℝ} (hx : x ∈ U) :
    x * deriv (f r) x + (r.1 : ℝ) * f r x =
      x * f ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ x :=
  (hf.2.2 r).2 x hx

theorem IsCarrierSystemOn.deriv_eq {m : ℕ} [NeZero m] {U : Set ℝ} {f : Fin m → ℝ → ℝ}
    (hf : IsCarrierSystemOn m U f) (r : Fin m) {x : ℝ} (hx : x ∈ U) :
    deriv (f r) x =
      f ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ x - (r.1 : ℝ) / x * f r x := by
  have hx0 : x ≠ 0 := (hf.subset_Ioi hx).ne'
  have h := hf.eq_step r hx
  field_simp [hx0]; linarith

private lemma isCarrierSystemOn_contDiffOn_nat {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) (k : ℕ) :
    ∀ r : Fin m, ContDiffOn ℝ k (f r) U := by
  induction k with
  | zero => intro r; exact _root_.contDiffOn_zero.mpr (hf.differentiableOn r).continuousOn
  | succ k ih =>
    intro r
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hf.isOpen]
    refine ⟨hf.differentiableOn r, by simp, ?_⟩
    have hdiv : ContDiffOn ℝ k (fun x : ℝ ↦ (r.1 : ℝ) / x) U :=
      contDiffOn_const.div contDiffOn_id fun x hx ↦ (hf.subset_Ioi hx).ne'
    exact ((ih _).sub (hdiv.mul (ih r))).congr fun x hx ↦ hf.deriv_eq r hx

/-- Smoothness (`ContDiffOn ℝ ∞`) bootstrapping for any carrier system on an open `U ⊆ (0, ∞)`. -/
theorem IsCarrierSystemOn.contDiffOn_infty {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) (r : Fin m) :
    ContDiffOn ℝ ∞ (f r) U :=
  _root_.contDiffOn_infty.mpr fun k ↦ isCarrierSystemOn_contDiffOn_nat hf k r

private lemma iteratedDeriv_id_mul_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (k : ℕ) :
    ∀ x ∈ U, iteratedDeriv (k + 1) (fun y ↦ y * g y) x =
      x * iteratedDeriv (k + 1) g x + ((k + 1 : ℕ) : ℝ) * iteratedDeriv k g x := by
  induction k with
  | zero =>
    intro x hx
    have hdg : DifferentiableAt ℝ g x :=
      ((hg.of_le (by simp)).differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    simpa [iteratedDeriv_one, add_comm] using ((hasDerivAt_id' x).fun_mul hdg.hasDerivAt).deriv
  | succ k ih =>
    intro x hx
    have hev : iteratedDeriv (k + 1) (fun y ↦ y * g y) =ᶠ[𝓝 x]
        fun y ↦ y * iteratedDeriv (k + 1) g y + ((k + 1 : ℕ) : ℝ) * iteratedDeriv k g y := by
      filter_upwards [hU.mem_nhds hx] with y hy; exact ih y hy
    have hg_n : ContDiffOn ℝ ((k + 2 : ℕ) + 1 : ℕ) g U := hg.of_le (by simp)
    have hd_k : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_of_contDiffOn hU hg_n (by omega) hx).hasDerivAt
    have hd_k1 : HasDerivAt (iteratedDeriv (k + 1) g) (iteratedDeriv (k + 2) g x) x := by
      nth_rw 2 [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_of_contDiffOn hU hg_n (k := k + 1)
        (by omega) hx).hasDerivAt
    have hcomb := ((hasDerivAt_id' x).fun_mul hd_k1).fun_add (hd_k.const_mul ((k + 1 : ℕ) : ℝ))
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomb.deriv]
    push_cast; ring

private lemma isCarrierSystemOn_iteratedDeriv_succ_succ {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) (r : Fin m) (k : ℕ)
    {x : ℝ} (hx : x ∈ U) :
    x * iteratedDeriv (k + 2) (f r) x =
      -((k + 1 + r.1 : ℕ) : ℝ) * iteratedDeriv (k + 1) (f r) x +
        x * iteratedDeriv (k + 1) (f ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩) x +
        ((k + 1 : ℕ) : ℝ) *
          iteratedDeriv k (f ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩) x := by
  let r' : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  have heq : (fun y ↦ y * deriv (f r) y + (r.1 : ℝ) * f r y) =ᶠ[𝓝 x] fun y ↦ y * f r' y := by
    filter_upwards [hf.isOpen.mem_nhds hx] with y hy; exact hf.eq_step r hy
  have hderiv_cd : ContDiffOn ℝ ∞ (deriv (f r)) U :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hf.isOpen).mp (hf.contDiffOn_infty r)).2
  have hfr_cd : ContDiffAt ℝ (k + 1 : ℕ) (f r) x :=
    ((hf.contDiffOn_infty r).contDiffAt (hf.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hdrv_cd : ContDiffAt ℝ (k + 1 : ℕ) (deriv (f r)) x :=
    (hderiv_cd.contDiffAt (hf.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hmul_cd : ContDiffAt ℝ (k + 1 : ℕ) (fun y ↦ y * deriv (f r) y) x :=
    contDiffAt_id.mul hdrv_cd
  have hconst_cd : ContDiffAt ℝ (k + 1 : ℕ) (fun y ↦ (r.1 : ℝ) * f r y) x :=
    contDiffAt_const.mul hfr_cd
  have h_id := heq.iteratedDeriv_eq (k + 1)
  have hadd := iteratedDeriv_fun_add hmul_cd hconst_cd
  have hlhs_mul := iteratedDeriv_id_mul_of_contDiffOn hf.isOpen hderiv_cd k x hx
  have hrhs_mul := iteratedDeriv_id_mul_of_contDiffOn hf.isOpen (hf.contDiffOn_infty r') k x hx
  have hdrv_k : iteratedDeriv k (deriv (f r)) x = iteratedDeriv (k + 1) (f r) x := by
    rw [← iteratedDeriv_succ']
  have hdrv_k1 : iteratedDeriv (k + 1) (deriv (f r)) x = iteratedDeriv (k + 2) (f r) x := by
    rw [← iteratedDeriv_succ' (n := k + 1)]
  have hconst : iteratedDeriv (k + 1) (fun y ↦ (r.1 : ℝ) * f r y) x =
      (r.1 : ℝ) * iteratedDeriv (k + 1) (f r) x := iteratedDeriv_const_mul_field (r.1 : ℝ) (f r)
  rw [hadd, hlhs_mul, hdrv_k, hdrv_k1, hconst, hrhs_mul] at h_id
  push_cast at h_id ⊢; linarith

private lemma isCarrierSystemOn_cauchy_bound {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsub : Set.Icc a b ⊆ U) :
    ∃ M₀ C : ℝ, 0 < M₀ ∧ 1 ≤ C ∧ ∀ n : ℕ, ∀ s : Fin m, ∀ y ∈ Set.Icc a b,
      |iteratedDeriv n (f s) y| ≤ M₀ * C ^ n * (n ! : ℝ) := by
  have hbd_each : ∀ s : Fin m, ∃ Ms : ℝ, ∀ y ∈ Set.Icc a b, |f s y| ≤ Ms := fun s ↦ by
    obtain ⟨Ms, hMs⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((hf.differentiableOn s).continuousOn).mono hsub)
    exact ⟨Ms, fun y hy ↦ by simpa [Real.norm_eq_abs] using hMs y hy⟩
  choose Mfun hMfun using hbd_each
  set M₀ : ℝ := 1 + ∑ s : Fin m, |Mfun s|
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ s : Fin m, |Mfun s| := Finset.sum_nonneg fun s _ ↦ abs_nonneg _
    linarith
  have hbase : ∀ s : Fin m, ∀ y ∈ Set.Icc a b, |f s y| ≤ M₀ := fun s y hy ↦ by
    have h1 : |f s y| ≤ |Mfun s| := (hMfun s y hy).trans (le_abs_self _)
    have h2 : |Mfun s| ≤ ∑ t : Fin m, |Mfun t| :=
      Finset.single_le_sum (fun t _ ↦ abs_nonneg (Mfun t)) (Finset.mem_univ s)
    linarith
  have hb_pos : 0 < b := by linarith
  set C : ℝ := max 1 (((m : ℝ) + b + 1) / a)
  have hC_ge : 1 ≤ C := le_max_left _ _
  have hC_div : ((m : ℝ) + b + 1) / a ≤ C := le_max_right _ _
  refine ⟨M₀, C, hM₀_pos, hC_ge, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s y hy
    have hyU : y ∈ U := hsub hy
    have hy_pos : 0 < y := hf.subset_Ioi hyU
    have hya : a ≤ y := hy.1
    have hyb : y ≤ b := hy.2
    have hsm : (s.1 : ℝ) ≤ m := by exact_mod_cast s.2.le
    rcases n with _ | _ | k
    · simpa using hbase s y hy
    · let s' : Fin m := ⟨(s.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
      have heq_y : y * deriv (f s) y = -(s.1 : ℝ) * f s y + y * f s' y := by
        linarith [hf.eq_step s hyU]
      have hmul_le : y * |iteratedDeriv 1 (f s) y| ≤ ((m : ℝ) + b + 1) * M₀ := by
        rw [iteratedDeriv_one]; nth_rw 1 [← abs_of_pos hy_pos]; rw [← abs_mul, heq_y]
        have h1 : |-(s.1 : ℝ) * f s y| ≤ (m : ℝ) * M₀ := by
          rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul hsm (hbase s y hy) (abs_nonneg _) (Nat.cast_nonneg _)
        have h2 : |y * f s' y| ≤ b * M₀ := by
          rw [abs_mul, abs_of_pos hy_pos]
          exact mul_le_mul hyb (hbase s' y hy) (abs_nonneg _) hb_pos.le
        nlinarith [abs_add_le (-(s.1 : ℝ) * f s y) (y * f s' y)]
      have h1' : |iteratedDeriv 1 (f s) y| ≤ (((m : ℝ) + b + 1) * M₀) / y :=
        (le_div_iff₀ hy_pos).mpr (by linarith)
      have hdiv_le : |iteratedDeriv 1 (f s) y| ≤ (((m : ℝ) + b + 1) / a) * M₀ :=
        (h1'.trans (div_le_div_of_nonneg_left (by positivity) ha hya)).trans_eq (by ring)
      calc |iteratedDeriv 1 (f s) y|
          ≤ C * M₀ := hdiv_le.trans (mul_le_mul_of_nonneg_right hC_div hM₀_pos.le)
        _ = M₀ * C ^ 1 * ((1 : ℕ)! : ℝ) := by simp; ring
    · let s' : Fin m := ⟨(s.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
      have hrec := isCarrierSystemOn_iteratedDeriv_succ_succ hf s k hyU
      have ih1 := ih (k + 1) (by omega) s y hy; have ih2 := ih (k + 1) (by omega) s' y hy
      have ih0 := ih k (by omega) s' y hy
      have hCk : C ^ k ≤ C ^ (k + 1) := pow_le_pow_right₀ hC_ge (Nat.le_succ k)
      have hfac : ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) = ((k + 1)! : ℝ) := by
        rw [← Nat.cast_mul, ← Nat.factorial_succ]
      have hfac2 : ((k + 2 : ℕ) : ℝ) * ((k + 1)! : ℝ) = ((k + 2)! : ℝ) := by
        rw [← Nat.cast_mul, ← Nat.factorial_succ]
      have hmul_le : y * |iteratedDeriv (k + 2) (f s) y| ≤
          ((k + 1 + m + b + 1 : ℝ) * (M₀ * C ^ (k + 1) * ((k + 1)! : ℝ))) := by
        nth_rw 1 [← abs_of_pos hy_pos]; rw [← abs_mul, hrec]
        have h1 : |-((k + 1 + s.1 : ℕ) : ℝ) * iteratedDeriv (k + 1) (f s) y| ≤
            ((k : ℝ) + 1 + m) * (M₀ * C ^ (k + 1) * ((k + 1)! : ℝ)) := by
          rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul (by push_cast; linarith) ih1 (abs_nonneg _) (by positivity)
        have h2 : |y * iteratedDeriv (k + 1) (f s') y| ≤
            b * (M₀ * C ^ (k + 1) * ((k + 1)! : ℝ)) := by
          rw [abs_mul, abs_of_pos hy_pos]; exact mul_le_mul hyb ih2 (abs_nonneg _) hb_pos.le
        have h3 : |((k + 1 : ℕ) : ℝ) * iteratedDeriv k (f s') y| ≤
            M₀ * C ^ (k + 1) * ((k + 1)! : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc ((k + 1 : ℕ) : ℝ) * |iteratedDeriv k (f s') y|
              ≤ ((k + 1 : ℕ) : ℝ) * (M₀ * C ^ k * (k ! : ℝ)) := by gcongr
            _ = M₀ * C ^ k * ((k + 1)! : ℝ) := by rw [← hfac]; ring
            _ ≤ M₀ * C ^ (k + 1) * ((k + 1)! : ℝ) := by gcongr
        linarith [abs_add_three (-((k + 1 + s.1 : ℕ) : ℝ) * iteratedDeriv (k + 1) (f s) y)
          (y * iteratedDeriv (k + 1) (f s') y) (((k + 1 : ℕ) : ℝ) * iteratedDeriv k (f s') y)]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
      have hlin : (k : ℝ) + 1 + m + b + 1 ≤ ((m : ℝ) + b + 1) * ((k : ℝ) + 2) := by
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
      have h1' : |iteratedDeriv (k + 2) (f s) y| ≤
          ((k + 1 + m + b + 1 : ℝ) * (M₀ * C ^ (k + 1) * ((k + 1)! : ℝ))) / y :=
        (le_div_iff₀ hy_pos).mpr (by linarith)
      have hdiv : |iteratedDeriv (k + 2) (f s) y| ≤
          (((m : ℝ) + b + 1) / a) * ((k : ℝ) + 2) * (M₀ * C ^ (k + 1) * ((k + 1)! : ℝ)) := by
        have hnum := mul_le_mul_of_nonneg_right hlin
          (show 0 ≤ M₀ * C ^ (k + 1) * ((k + 1)! : ℝ) by positivity)
        exact (h1'.trans (div_le_div₀ (by positivity) hnum ha hya)).trans_eq (by ring)
      have hC_step : (((m : ℝ) + b + 1) / a) * ((k : ℝ) + 2) * (M₀ * C ^ (k + 1) * ((k + 1)! : ℝ)) ≤
          C * ((k : ℝ) + 2) * (M₀ * C ^ (k + 1) * ((k + 1)! : ℝ)) := by
        have : 0 ≤ ((k : ℝ) + 2) * (M₀ * C ^ (k + 1) * ((k + 1)! : ℝ)) := by positivity
        nlinarith [hC_div]
      calc |iteratedDeriv (k + 2) (f s) y|
          ≤ C * ((k : ℝ) + 2) * (M₀ * C ^ (k + 1) * ((k + 1)! : ℝ)) := hdiv.trans hC_step
        _ = M₀ * C ^ (k + 2) * (((k + 2 : ℕ) : ℝ) * ((k + 1)! : ℝ)) := by
            rw [pow_succ]; push_cast; ring
        _ = M₀ * C ^ (k + 2) * ((k + 2)! : ℝ) := by rw [hfac2]

/-- Real-analyticity (`AnalyticOnNhd ℝ`) of every component of a carrier system on `U`. -/
theorem IsCarrierSystemOn.analyticOnNhd {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) (r : Fin m) :
    AnalyticOnNhd ℝ (f r) U := by
  intro x₀ hx₀
  have hx₀_pos : 0 < x₀ := hf.subset_Ioi hx₀
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.isOpen_iff.mp hf.isOpen x₀ hx₀
  set δ : ℝ := min (δ₀ / 2) (x₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hx₀_pos)
  set a : ℝ := x₀ - δ; set b : ℝ := x₀ + δ
  have ha_pos : 0 < a := by linarith [min_le_right (δ₀ / 2) (x₀ / 2)]
  have hIcc_sub : Set.Icc a b ⊆ U := fun y hy ↦ hδ₀ <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hy.1, hy.2, min_le_left (δ₀ / 2) (x₀ / 2)]
  obtain ⟨M₀, C, hM₀_pos, hC_ge, hbound⟩ :=
    isCarrierSystemOn_cauchy_bound hf ha_pos (by linarith) hIcc_sub
  have hC_pos : 0 < C := by linarith
  set R₀ : ℝ := min δ (2 * C)⁻¹
  have hR₀_pos : 0 < R₀ := lt_min hδ_pos (by positivity)
  have hCR₀ : C * R₀ ≤ 1 / 2 := by
    have h1 : C * R₀ ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
    have h2 : C * (2 * C)⁻¹ = 1 / 2 := by field_simp [hC_pos.ne']
    linarith
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun k ↦ iteratedDeriv k (f r) x₀ / (k ! : ℝ))
  have hx₀_Icc : x₀ ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hcoeff_bd : ∀ k : ℕ, |iteratedDeriv k (f r) x₀ / (k ! : ℝ)| ≤ M₀ * C ^ k := fun k ↦ by
    have hfac_pos : (0 : ℝ) < (k ! : ℝ) := by positivity
    rw [abs_div, abs_of_pos hfac_pos, div_le_iff₀ hfac_pos]; exact hbound k r x₀ hx₀_Icc
  have hrad : ENNReal.ofReal R₀ ≤ p.radius := by
    let rnn : ℝ≥0 := ⟨R₀, hR₀_pos.le⟩
    rw [ENNReal.ofReal_eq_coe_nnreal hR₀_pos.le]
    refine p.le_radius_of_bound M₀ fun k ↦ ?_
    dsimp [rnn]; rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    calc |iteratedDeriv k (f r) x₀ / (k ! : ℝ)| * R₀ ^ k
        ≤ (M₀ * C ^ k) * R₀ ^ k := by gcongr; exact hcoeff_bd k
      _ = M₀ * (C * R₀) ^ k := by rw [mul_pow]; ring
      _ ≤ M₀ * 1 ^ k := by gcongr; linarith
      _ = M₀ := by simp
  have hfps : HasFPowerSeriesOnBall (f r) p x₀ (ENNReal.ofReal R₀) := by
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hR₀_pos, fun {y} hy ↦ ?_⟩
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff hR₀_pos] at hy
    have hCy : C * |y| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hy.le hC_pos.le).trans hCR₀
    have hsum : Summable fun k : ℕ ↦ (p k) (fun _ ↦ y) := by
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (summable_geometric_two.mul_left M₀)).of_norm
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_pow]
      calc |iteratedDeriv k (f r) x₀ / (k ! : ℝ)| * |y| ^ k
          ≤ (M₀ * C ^ k) * |y| ^ k := by gcongr; exact hcoeff_bd k
        _ = M₀ * (C * |y|) ^ k := by rw [mul_pow]; ring
        _ ≤ M₀ * (1 / 2 : ℝ) ^ k := by gcongr
    have htend_partial : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (p k) (fun _ ↦ y)) atTop (𝓝 (f r (x₀ + y))) := by
      rcases eq_or_ne y 0 with rfl | hy0
      · simp only [add_zero]
        have hconst : (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (p k) (fun _ ↦ (0 : ℝ))) =
            fun _ ↦ f r x₀ := by
          ext N; rw [Finset.sum_eq_single 0]
          · simp [p]
          · intro k _ hk; simp [p, zero_pow hk]
          · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
        rw [hconst]; exact tendsto_const_nhds
      · have hxy_ne : x₀ ≠ x₀ + y := fun h ↦ hy0 (by linarith)
        have hy_Icc : x₀ + y ∈ Set.Icc a b := by
          have := abs_lt.mp (hy.trans_le (min_le_left _ _)); exact ⟨by linarith, by linarith⟩
        have huIcc_sub : Set.uIcc x₀ (x₀ + y) ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀_Icc hy_Icc
        have hpartial_eq : ∀ N : ℕ,
            ∑ k ∈ Finset.range (N + 1), (p k) (fun _ ↦ y) =
              taylorWithinEval (f r) N (Set.uIcc x₀ (x₀ + y)) x₀ (x₀ + y) := fun N ↦ by
          rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcd_k : ContDiffAt ℝ k (f r) x₀ :=
            ((hf.contDiffOn_infty r).contDiffAt (hf.isOpen.mem_nhds hx₀)).of_le
              (by exact_mod_cast le_top)
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, smul_eq_mul,
            iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy_ne) hcd_k
              Set.left_mem_uIcc]
          ring
        have hbound_rem : ∀ N : ℕ,
            |f r (x₀ + y) - ∑ k ∈ Finset.range (N + 1), (p k) (fun _ ↦ y)| ≤
              M₀ * (1 / 2 : ℝ) ^ (N + 1) := fun N ↦ by
          have hcd_N1 : ContDiffOn ℝ (N + 1 : ℕ) (f r) (Set.uIcc x₀ (x₀ + y)) :=
            ((hf.contDiffOn_infty r).of_le (by exact_mod_cast le_top)).mono
              (huIcc_sub.trans hIcc_sub)
          obtain ⟨x', hx'_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxy_ne hcd_N1
          have hx'_Icc : x' ∈ Set.Icc a b := huIcc_sub (Set.Ioo_subset_Icc_self hx'_mem)
          rw [hpartial_eq N, hrem, show x₀ + y - x₀ = y by ring, abs_div, abs_mul, abs_pow,
            abs_of_pos (by positivity : (0 : ℝ) < ((N + 1)! : ℝ))]
          calc |iteratedDeriv (N + 1) (f r) x'| * |y| ^ (N + 1) / ((N + 1)! : ℝ)
              ≤ (M₀ * C ^ (N + 1) * ((N + 1)! : ℝ)) * |y| ^ (N + 1) / ((N + 1)! : ℝ) := by
                gcongr; exact hbound (N + 1) r x' hx'_Icc
            _ = M₀ * (C * |y|) ^ (N + 1) := by
                have hne : ((N + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                rw [mul_pow]; field_simp [hne]
            _ ≤ M₀ * (1 / 2 : ℝ) ^ (N + 1) := by gcongr
        have htend_zero : Tendsto (fun N : ℕ ↦
            f r (x₀ + y) - ∑ k ∈ Finset.range (N + 1), (p k) (fun _ ↦ y)) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
            squeeze_zero (fun _ ↦ norm_nonneg _)
              (fun N ↦ by simpa [Real.norm_eq_abs] using hbound_rem N) ?_
          have hpow0 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
              (tendsto_add_atTop_nat 1)
          simpa using hpow0.const_mul M₀
        simpa using (tendsto_const_nhds (x := f r (x₀ + y))).sub htend_zero
    have heq_sum := tendsto_nhds_unique ((hsum.hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)) htend_partial
    have hhs := hsum.hasSum; rw [heq_sum] at hhs; simpa [zero_add] using hhs
  exact hfps.analyticAt_of_mem (Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hR₀_pos))

/-- Real-analytic (`ContDiffOn ℝ ⊤`, i.e., $C^\omega$) regularity for every component of a
carrier system on `U`. -/
theorem IsCarrierSystemOn.contDiffOn {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) (r : Fin m) :
    ContDiffOn ℝ ⊤ (f r) U :=
  (contDiffOn_omega_iff_analyticOn hf.isOpen.uniqueDiffOn).mpr
    (hf.analyticOnNhd r).analyticOn

private lemma isCarrierSystemOn_eulerDerivOp_iterate_lt {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) (k : ℕ) (hk : k ≤ m) :
    ∀ x ∈ U, eulerDerivOp^[k] (f 0) x =
      x ^ k * f ⟨k % m, Nat.mod_lt _ (NeZero.pos m)⟩ x := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hkm : k < m := Nat.lt_of_succ_le hk
    let r : Fin m := ⟨k, hkm⟩
    have hev : eulerDerivOp^[k] (f 0) =ᶠ[𝓝 x] fun y ↦ y ^ k * f r y := by
      filter_upwards [hf.isOpen.mem_nhds hx] with y hy
      simpa [r, Nat.mod_eq_of_lt hkm] using ih (Nat.le_of_lt hkm) y hy
    have hd_fr : DifferentiableAt ℝ (f r) x :=
      (hf.differentiableOn r x hx).differentiableAt (hf.isOpen.mem_nhds hx)
    have hdmul := (hasDerivAt_pow k x).fun_mul hd_fr.hasDerivAt
    rw [Function.iterate_succ_apply', eulerDerivOp_apply, hev.deriv_eq, hdmul.deriv]
    have hpow_step : x * ((k : ℝ) * x ^ (k - 1) * f r x + x ^ k * deriv (f r) x) =
        x ^ k * (x * deriv (f r) x + (k : ℝ) * f r x) := by
      cases k with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    rw [hpow_step, show (r.1 : ℝ) = (k : ℝ) from rfl] at *
    rw [hf.eq_step r hx, show (⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) =
        ⟨(k + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ from Fin.ext rfl, pow_succ]
    ring

/-- Primary-carrier eigenvalue ODE (`eq-carrier-ode`): `(xD)^m (f 0) x = x^m * f 0 x` on `U`. -/
theorem IsCarrierSystemOn.eulerDerivOp_iterate_primary {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) {x : ℝ} (hx : x ∈ U) :
    eulerDerivOp^[m] (f 0) x = x ^ m * f 0 x := by
  simpa [Nat.mod_self] using isCarrierSystemOn_eulerDerivOp_iterate_lt hf m le_rfl x hx

/-- Stirling-expanded primary-carrier ODE on `U`:
`∑ k ≤ m, S(m, k) * x^k * (f 0)^(k)(x) = x^m * f 0 x`. -/
theorem IsCarrierSystemOn.sum_stirlingSecond_mul_iteratedDeriv_primary {m : ℕ} [NeZero m]
    {U : Set ℝ} {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) {x : ℝ} (hx : x ∈ U) :
    ∑ k ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m k : ℝ) * x ^ k * iteratedDeriv k (f 0) x =
      x ^ m * f 0 x := by
  have hcd : ContDiffOn ℝ m (f 0) U := (hf.contDiffOn 0).of_le le_top
  rw [← eulerDerivOp_iterate_eq_sum_stirlingSecond hf.isOpen m hcd hx]
  exact hf.eulerDerivOp_iterate_primary hx

/-- Formal carrier system of modulus `m ≥ 1` in `PowerSeries R`:
`(xD + r) f r = X * f ((r + 1) % m)`. -/
def IsFormalCarrierSystem {R : Type*} [CommRing R] (m : ℕ) [NeZero m]
    (f : Fin m → PowerSeries R) : Prop :=
  ∀ r : Fin m,
    formalEulerDerivOp (f r) + (r.1 : PowerSeries R) * f r =
      PowerSeries.X * f ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Definitional characterization of `IsFormalCarrierSystem`. -/
theorem isFormalCarrierSystem_def {R : Type*} [CommRing R] (m : ℕ) [NeZero m]
    (f : Fin m → PowerSeries R) :
    IsFormalCarrierSystem m f ↔
      ∀ r : Fin m,
        formalEulerDerivOp (f r) + (r.1 : PowerSeries R) * f r =
          PowerSeries.X * f ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ :=
  Iff.rfl

private lemma isFormalCarrierSystem_iterate_lt {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    {f : Fin m → PowerSeries R} (hf : IsFormalCarrierSystem m f) (k : ℕ) (hk : k ≤ m) :
    formalEulerDerivOp^[k] (f 0) =
      PowerSeries.X ^ k * f ⟨k % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := Nat.lt_of_succ_le hk
    let r : Fin m := ⟨k, hkm⟩
    have ih' : formalEulerDerivOp^[k] (f 0) = PowerSeries.X ^ k * f r := by
      simpa [r, Nat.mod_eq_of_lt hkm] using ih (Nat.le_of_lt hkm)
    rw [Function.iterate_succ_apply', ih', formalEulerDerivOp_mul, formalEulerDerivOp_X_pow]
    have hmul_step :
        PowerSeries.X ^ k * formalEulerDerivOp (f r) +
          f r * ((k : PowerSeries R) * PowerSeries.X ^ k) =
        PowerSeries.X ^ k * (formalEulerDerivOp (f r) + (r.1 : PowerSeries R) * f r) := by
      change PowerSeries.X ^ k * formalEulerDerivOp (f r) +
          f r * ((k : PowerSeries R) * PowerSeries.X ^ k) =
        PowerSeries.X ^ k * (formalEulerDerivOp (f r) + (k : PowerSeries R) * f r)
      ring
    have hmod_eq : (⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) =
        ⟨(k + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := Fin.ext rfl
    rw [hmul_step, hf r, hmod_eq, pow_succ]
    ring

/-- Formal primary-carrier eigenvalue ODE: `(xD)^m (f 0) = X^m * f 0` in `PowerSeries R`. -/
theorem IsFormalCarrierSystem.formalEulerDerivOp_iterate_primary {R : Type*} [CommRing R]
    {m : ℕ} [NeZero m] {f : Fin m → PowerSeries R} (hf : IsFormalCarrierSystem m f) :
    formalEulerDerivOp^[m] (f 0) = PowerSeries.X ^ m * f 0 := by
  simpa [Nat.mod_self] using isFormalCarrierSystem_iterate_lt hf m le_rfl

end CarrierSystem

/-! ### 3. Concrete Carrier Systems (`m = 1` and `m = 2`) and Wronskian -/

section ConcreteCarrierSystems

/-- The exponential function forms a modulus-`1` carrier system on `(0, ∞)`. -/
theorem isCarrierSystemOn_exp : IsCarrierSystemOn 1 (Set.Ioi 0) (fun _ ↦ Real.exp) := by
  refine ⟨isOpen_Ioi, Set.Subset.rfl, fun r ↦ ?_⟩
  refine ⟨Real.differentiable_exp.differentiableOn, fun x _ ↦ ?_⟩
  have hr0 : r = 0 := Fin.eq_zero r; subst hr0; simp [Real.deriv_exp]

/-- The formal exponential series `PowerSeries.exp R` forms a modulus-`1` formal carrier system. -/
theorem isFormalCarrierSystem_exp {R : Type*} [CommRing R] [Algebra ℚ R] :
    IsFormalCarrierSystem 1 (fun _ ↦ PowerSeries.exp R) := by
  intro r; have hr0 : r = 0 := Fin.eq_zero r; subst hr0
  simp [formalEulerDerivOp_def, PowerSeries.derivative_exp]

/-- The modified Bessel pair `(I₀, I₁)` forms a modulus-`2` carrier system on `(0, ∞)`. -/
theorem isCarrierSystemOn_besselI :
    IsCarrierSystemOn 2 (Set.Ioi 0) ![Real.besselI 0, Real.besselI 1] := by
  refine ⟨isOpen_Ioi, Set.Subset.rfl, fun r ↦ ?_⟩
  fin_cases r <;> dsimp
  · refine ⟨by simpa using ((Real.contDiff_besselI_int 0).differentiable
      (by simp)).differentiableOn, fun x (hx : 0 < x) ↦ ?_⟩
    have h0 := Real.deriv_besselI 0 hx.ne'
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_div, zero_add] at h0 ⊢; rw [h0]
  · refine ⟨by simpa using ((Real.contDiff_besselI_int 1).differentiable
      (by simp)).differentiableOn, fun x (hx : 0 < x) ↦ ?_⟩
    have h1 := Real.deriv_besselI 1 hx.ne'
    have hrec := Real.besselI_sub_besselI 1 hx.ne'
    rw [show Real.besselI (1 - 1) x = Real.besselI 0 x by norm_num] at hrec
    have h1eq : Real.besselI (1 + 1) x = Real.besselI 0 x - 2 / x * Real.besselI 1 x := by linarith
    simp only [Nat.cast_one, one_mul]; rw [h1, h1eq]; field_simp [hx.ne']; ring

/-- The modified Bessel pair `(K₀, -K₁)` forms a modulus-`2` carrier system on `(0, ∞)`. -/
theorem isCarrierSystemOn_besselK :
    IsCarrierSystemOn 2 (Set.Ioi 0) ![Real.besselK 0, fun x ↦ -Real.besselK 1 x] := by
  refine ⟨isOpen_Ioi, Set.Subset.rfl, fun r ↦ ?_⟩
  fin_cases r <;> dsimp
  · refine ⟨(Real.contDiffOn_besselK_Ioi 0).differentiableOn (by simp), fun x (hx : 0 < x) ↦ ?_⟩
    have h0 := Real.deriv_besselK 0 hx
    rw [zero_div, zero_mul, zero_sub, zero_add] at h0
    simp only [Nat.cast_zero, zero_mul, add_zero]; rw [h0]
  · refine ⟨((Real.contDiffOn_besselK_Ioi 1).differentiableOn (by simp)).neg,
      fun x (hx : 0 < x) ↦ ?_⟩
    have h1 := Real.deriv_besselK 1 hx
    have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hx
    rw [show Real.besselK (1 - 1) x = Real.besselK 0 x by norm_num] at hrec
    have h2eq : Real.besselK (1 + 1) x = Real.besselK 0 x + 2 / x * Real.besselK 1 x := by linarith
    simp only [Nat.cast_one, one_mul]
    rw [show deriv (fun x ↦ -Real.besselK 1 x) x = -deriv (Real.besselK 1) x from deriv.neg,
      h1, h2eq]
    field_simp [hx.ne']; ring

/-- The modified Bessel Wronskian identity: `I₀(x) K₁(x) + I₁(x) K₀(x) = x⁻¹` for `0 < x`. -/
theorem bessel_wronskian {x : ℝ} (hx : 0 < x) :
    Real.besselI 0 x * Real.besselK 1 x + Real.besselI 1 x * Real.besselK 0 x = x⁻¹ := by
  simpa [one_div] using Real.besselI_mul_besselK_add_one_add 0 hx

end ConcreteCarrierSystems

/-! ### 4. Delerue's Hyper-Bessel Functions `C^{(m)}_r(x)` -/

section HyperBessel

private noncomputable def hyperBesselReducedCoeff (m r k : ℕ) : ℝ :=
  if r = 0 then ((k ! : ℝ) ^ m)⁻¹
  else ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))⁻¹

private noncomputable def hyperBesselReduced (m r : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, hyperBesselReducedCoeff m r k * z ^ k

/-- Delerue's hyper-Bessel function `C^{(m)}_r(x)` for modulus `m ≥ 1` and index `0 ≤ r < m`
(totalized to `0` when `m = 0` or `m ≤ r`). -/
noncomputable def hyperBessel (m r : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then 0
  else if r = 0 then ∑' k : ℕ, (x / m) ^ (m * k) / ((k ! : ℝ) ^ m)
  else if r < m then
    ∑' k : ℕ, (x / m) ^ (m * k + (m - r)) / ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))
  else 0

/-- Definitional unfolding of `hyperBessel`. -/
theorem hyperBessel_def (m r : ℕ) (x : ℝ) :
    hyperBessel m r x =
      if m = 0 then 0
      else if r = 0 then ∑' k : ℕ, (x / m) ^ (m * k) / ((k ! : ℝ) ^ m)
      else if r < m then
        ∑' k : ℕ, (x / m) ^ (m * k + (m - r)) / ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))
      else 0 := rfl

/-- Series formula for `hyperBessel m 0 x` when `0 < m`. -/
theorem hyperBessel_zero_right {m : ℕ} (hm : 0 < m) (x : ℝ) :
    hyperBessel m 0 x = ∑' k : ℕ, (x / m) ^ (m * k) / ((k ! : ℝ) ^ m) := by
  simp [hyperBessel_def, hm.ne']

/-- Series formula for `hyperBessel m r x` when `1 ≤ r < m`. -/
theorem hyperBessel_of_pos_of_lt {m r : ℕ} (hr : 1 ≤ r) (hrm : r < m) (x : ℝ) :
    hyperBessel m r x =
      ∑' k : ℕ, (x / m) ^ (m * k + (m - r)) / ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r)) := by
  have hm : m ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  simp [hyperBessel_def, hm, hr0, hrm]

private lemma hyperBesselReducedCoeff_nonneg (m r k : ℕ) :
    0 ≤ hyperBesselReducedCoeff m r k := by
  unfold hyperBesselReducedCoeff; split_ifs <;> positivity

private lemma hyperBesselReducedCoeff_le_inv_factorial {m r : ℕ} (hm : 0 < m) (k : ℕ) :
    |hyperBesselReducedCoeff m r k| ≤ (k ! : ℝ)⁻¹ := by
  rw [abs_of_nonneg (hyperBesselReducedCoeff_nonneg m r k)]
  unfold hyperBesselReducedCoeff
  have hk_ge : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  have hk1_ge : (1 : ℝ) ≤ ((k + 1)! : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + 1))
  split_ifs with h0
  · exact inv_anti₀ (by positivity) (le_self_pow₀ hk_ge hm.ne')
  · refine inv_anti₀ (by positivity) ?_
    have h1 : (k ! : ℝ) ≤ (k ! : ℝ) ^ r := le_self_pow₀ hk_ge h0
    have h2 : (1 : ℝ) ≤ ((k + 1)! : ℝ) ^ (m - r) := one_le_pow₀ hk1_ge
    calc (k ! : ℝ) = (k ! : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r) := by gcongr

private lemma summable_norm_hyperBesselReduced {m : ℕ} (r : ℕ) (hm : 0 < m) (z : ℝ) :
    Summable fun k : ℕ ↦ ‖hyperBesselReducedCoeff m r k * z ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (Real.summable_pow_div_factorial |z|)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (hyperBesselReducedCoeff_le_inv_factorial hm k) (by positivity)

private lemma summable_succ_mul_hyperBesselReducedCoeff {m : ℕ} (r : ℕ) (hm : 0 < m) (z : ℝ) :
    Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) * hyperBesselReducedCoeff m r (k + 1) * z ^ k := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (Real.summable_pow_div_factorial |z|)).of_norm
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  have hle := hyperBesselReducedCoeff_le_inv_factorial (r := r) hm (k + 1)
  have hk1 : ((k + 1 : ℕ) : ℝ) * ((k + 1)! : ℝ)⁻¹ = (k ! : ℝ)⁻¹ := by
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; field_simp [hne]
  calc ((k + 1 : ℕ) : ℝ) * |hyperBesselReducedCoeff m r (k + 1)| * |z| ^ k
      ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1)! : ℝ)⁻¹ * |z| ^ k := by gcongr
    _ = |z| ^ k / (k ! : ℝ) := by rw [hk1, div_eq_inv_mul, mul_comm]

private lemma hasFPowerSeriesOnBall_hyperBesselReduced {m : ℕ} (r : ℕ) (hm : 0 < m) :
    HasFPowerSeriesOnBall (hyperBesselReduced m r)
      (FormalMultilinearSeries.ofScalars ℝ (hyperBesselReducedCoeff m r)) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ (hyperBesselReducedCoeff m r)
  have hrad : p.radius = ⊤ := FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun R ↦
    (summable_norm_hyperBesselReduced r hm (R : ℝ)).congr fun k ↦ by simp [p]
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
  rw [zero_add, hyperBesselReduced]
  exact ((summable_norm_hyperBesselReduced r hm y).of_norm.hasSum).congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private lemma analyticOnNhd_hyperBesselReduced {m : ℕ} (r : ℕ) (hm : 0 < m) :
    AnalyticOnNhd ℝ (hyperBesselReduced m r) Set.univ :=
  fun _ _ ↦ (hasFPowerSeriesOnBall_hyperBesselReduced r hm).analyticAt_of_mem (by simp)

private lemma hyperBessel_zero_eq_reduced {m : ℕ} (hm : 0 < m) (x : ℝ) :
    hyperBessel m 0 x = hyperBesselReduced m 0 ((x / m) ^ m) := by
  rw [hyperBessel_zero_right hm, hyperBesselReduced]
  exact tsum_congr fun k ↦ by simp [hyperBesselReducedCoeff, ← pow_mul, div_eq_inv_mul, mul_comm]

private lemma hyperBessel_of_pos_of_lt_eq_reduced {m r : ℕ} (hr : 1 ≤ r) (hrm : r < m) (x : ℝ) :
    hyperBessel m r x = (x / m) ^ (m - r) * hyperBesselReduced m r ((x / m) ^ m) := by
  have hm : 0 < m := Nat.lt_of_lt_of_le hr hrm.le
  rw [hyperBessel_of_pos_of_lt hr hrm, hyperBesselReduced,
    ← (summable_norm_hyperBesselReduced r hm ((x / m) ^ m)).of_norm.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp only [hyperBesselReducedCoeff, show r ≠ 0 by omega, ↓reduceIte, ← pow_mul, pow_add,
    div_eq_inv_mul]; ring

/-- Absolute summability of the defining series for `hyperBessel m 0 x` when `0 < m`. -/
theorem summable_norm_hyperBessel_zero {m : ℕ} (hm : 0 < m) (x : ℝ) :
    Summable fun k : ℕ ↦ ‖(x / m) ^ (m * k) / ((k ! : ℝ) ^ m)‖ :=
  (summable_norm_hyperBesselReduced 0 hm ((x / m) ^ m)).congr fun k ↦ by
    simp [hyperBesselReducedCoeff, ← pow_mul, div_eq_inv_mul, mul_comm]

/-- Summability of the defining series for `hyperBessel m 0 x` when `0 < m`. -/
theorem summable_hyperBessel_zero {m : ℕ} (hm : 0 < m) (x : ℝ) :
    Summable fun k : ℕ ↦ (x / m) ^ (m * k) / ((k ! : ℝ) ^ m) :=
  (summable_norm_hyperBessel_zero hm x).of_norm

/-- `HasSum` expansion of `hyperBessel m 0 x` when `0 < m`. -/
theorem hasSum_hyperBessel_zero {m : ℕ} (hm : 0 < m) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (x / m) ^ (m * k) / ((k ! : ℝ) ^ m)) (hyperBessel m 0 x) := by
  rw [hyperBessel_zero_right hm]; exact (summable_hyperBessel_zero hm x).hasSum

/-- Absolute summability of the defining series for `hyperBessel m r x` when `1 ≤ r < m`. -/
theorem summable_norm_hyperBessel_of_pos_of_lt {m r : ℕ} (hr : 1 ≤ r) (hrm : r < m) (x : ℝ) :
    Summable fun k : ℕ ↦
      ‖(x / m) ^ (m * k + (m - r)) / ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))‖ := by
  have hm : 0 < m := Nat.lt_of_lt_of_le hr hrm.le
  refine ((summable_norm_hyperBesselReduced r hm ((x / m) ^ m)).mul_left
    ‖(x / m) ^ (m - r)‖).congr fun k ↦ ?_
  simp only [hyperBesselReducedCoeff, show r ≠ 0 by omega, ↓reduceIte, ← norm_mul, pow_add,
    pow_mul, div_eq_inv_mul]
  congr 1; ring

/-- Summability of the defining series for `hyperBessel m r x` when `1 ≤ r < m`. -/
theorem summable_hyperBessel_of_pos_of_lt {m r : ℕ} (hr : 1 ≤ r) (hrm : r < m) (x : ℝ) :
    Summable fun k : ℕ ↦
      (x / m) ^ (m * k + (m - r)) / ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r)) :=
  (summable_norm_hyperBessel_of_pos_of_lt hr hrm x).of_norm

/-- `HasSum` expansion of `hyperBessel m r x` when `1 ≤ r < m`. -/
theorem hasSum_hyperBessel_of_pos_of_lt {m r : ℕ} (hr : 1 ≤ r) (hrm : r < m) (x : ℝ) :
    HasSum (fun k : ℕ ↦
      (x / m) ^ (m * k + (m - r)) / ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r)))
      (hyperBessel m r x) := by
  rw [hyperBessel_of_pos_of_lt hr hrm]
  exact (summable_hyperBessel_of_pos_of_lt hr hrm x).hasSum

@[simp, grind =]
theorem hyperBessel_zero_eval_zero {m : ℕ} (hm : 0 < m) : hyperBessel m 0 0 = 1 := by
  rw [hyperBessel_zero_right hm, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_div, zero_pow (mul_ne_zero hm.ne' hk)]

@[simp, grind =]
theorem hyperBessel_of_pos_of_lt_eval_zero {m r : ℕ} (hr : 1 ≤ r) (hrm : r < m) :
    hyperBessel m r 0 = 0 := by
  rw [hyperBessel_of_pos_of_lt hr hrm]
  have h0 : ∀ k : ℕ, (0 : ℝ) ^ (m * k + (m - r)) /
      ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r)) = 0 := fun k ↦ by
    rw [zero_pow (by omega : m * k + (m - r) ≠ 0), zero_div]
  simp_rw [zero_div, h0, tsum_zero]

/-- Global real-analyticity of `hyperBessel m r` on `ℝ`. -/
theorem analyticOnNhd_hyperBessel (m r : ℕ) : AnalyticOnNhd ℝ (hyperBessel m r) Set.univ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [show hyperBessel 0 r = fun _ ↦ 0 from funext fun x ↦ by simp [hyperBessel_def]]
    exact analyticOnNhd_const
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [show hyperBessel m 0 = fun x ↦ hyperBesselReduced m 0 ((x / m) ^ m) from
      funext (hyperBessel_zero_eq_reduced hm)]
    exact (analyticOnNhd_hyperBesselReduced 0 hm).comp (by fun_prop) (fun _ _ ↦ Set.mem_univ _)
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    by_cases hrm : r < m
    · rw [show hyperBessel m r = fun x ↦ (x / m) ^ (m - r) * hyperBesselReduced m r ((x / m) ^ m)
        from funext (hyperBessel_of_pos_of_lt_eq_reduced hr1 hrm)]
      exact (by fun_prop : AnalyticOnNhd ℝ (fun x : ℝ ↦ (x / m) ^ (m - r)) Set.univ).mul
        ((analyticOnNhd_hyperBesselReduced r hm).comp (by fun_prop) (fun _ _ ↦ Set.mem_univ _))
    · rw [show hyperBessel m r = fun _ ↦ 0 from
        funext fun x ↦ by simp [hyperBessel_def, hm0, hr0, hrm]]
      exact analyticOnNhd_const

/-- Global $C^\omega$ smoothness (`ContDiff ℝ ⊤`) of `hyperBessel m r` on `ℝ`. -/
theorem contDiff_hyperBessel (m r : ℕ) : ContDiff ℝ ⊤ (hyperBessel m r) :=
  contDiff_omega_iff_analyticOnNhd.mpr (analyticOnNhd_hyperBessel m r)

/-- Global $C^\infty$ smoothness (`ContDiff ℝ ∞`) of `hyperBessel m r` on `ℝ`. -/
theorem contDiff_hyperBessel_infty (m r : ℕ) : ContDiff ℝ ∞ (hyperBessel m r) :=
  (contDiff_hyperBessel m r).of_le le_top

private lemma deriv_hyperBesselReduced {m r : ℕ} (hm : 0 < m) (z : ℝ) :
    deriv (hyperBesselReduced m r) z =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * hyperBesselReducedCoeff m r (k + 1) * z ^ k := by
  have h := (hasFPowerSeriesOnBall_hyperBesselReduced r
    hm).iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := z) (by simp) 1
  rw [iteratedDeriv_one] at h
  have hs : Summable fun k : ℕ ↦
      (k.descFactorial 1 : ℝ) * hyperBesselReducedCoeff m r k * z ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_succ_mul_hyperBesselReducedCoeff r hm z).congr fun k ↦ by simp
  rw [hs.tsum_eq_zero_add] at h
  simp only [Nat.descFactorial_of_lt Nat.zero_lt_one, Nat.cast_zero, zero_mul, zero_add] at h
  rw [h]; exact tsum_congr fun k ↦ by simp

private lemma hasDerivAt_div_pow_m {m : ℕ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y / m) ^ m) ((x / m) ^ (m - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y / (m : ℝ)) (m : ℝ)⁻¹ x := by
    simpa using (hasDerivAt_id' x).div_const (m : ℝ)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact (h1.pow m).congr_deriv (by field_simp [hm_ne])

/-- Derivative relation for `hyperBessel m 0`:
`HasDerivAt (hyperBessel m 0) (hyperBessel m (1 % m) x) x`. -/
theorem hasDerivAt_hyperBessel_zero {m : ℕ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (hyperBessel m 0) (hyperBessel m (1 % m) x) x := by
  have hdiff : DifferentiableAt ℝ (hyperBessel m 0) x :=
    ((analyticOnNhd_hyperBessel m 0 x (Set.mem_univ x)).differentiableAt)
  suffices h : deriv (hyperBessel m 0) x = hyperBessel m (1 % m) x by exact h ▸ hdiff.hasDerivAt
  have heq : hyperBessel m 0 = fun y ↦ hyperBesselReduced m 0 ((y / m) ^ m) :=
    funext (hyperBessel_zero_eq_reduced hm)
  have hd_red : DifferentiableAt ℝ (hyperBesselReduced m 0) ((x / m) ^ m) :=
    (analyticOnNhd_hyperBesselReduced 0 hm _ (Set.mem_univ _)).differentiableAt
  have hd_comp := hd_red.hasDerivAt.comp x (hasDerivAt_div_pow_m hm x)
  rw [heq, show deriv (fun y ↦ hyperBesselReduced m 0 ((y / m) ^ m)) x =
      deriv (hyperBesselReduced m 0) ((x / m) ^ m) * (x / m) ^ (m - 1) from hd_comp.deriv,
    deriv_hyperBesselReduced hm]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm2
  · have hm_eq : m = 1 := hm1.symm
    subst hm_eq
    simp only [Nat.mod_self, Nat.sub_self, pow_zero, mul_one, hyperBessel_zero_right one_pos,
      hyperBesselReducedCoeff, ↓reduceIte, pow_one, Nat.cast_one, div_one, one_mul]
    refine tsum_congr fun k ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; field_simp [hk1]
  · rw [Nat.mod_eq_of_lt hm2, hyperBessel_of_pos_of_lt le_rfl hm2,
      ← (summable_succ_mul_hyperBesselReducedCoeff 0 hm ((x / m) ^ m)).tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    simp only [hyperBesselReducedCoeff, ↓reduceIte, pow_mul, pow_add, pow_one]
    have hfac_m : ((k + 1)! : ℝ) ^ m = ((k + 1)! : ℝ) * ((k + 1)! : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one, mul_comm]
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hfac_m]; nth_rw 1 [Nat.factorial_succ]; push_cast; field_simp [hk1_ne]

/-- Termwise `HasSum` derivative formula for `hyperBessel m 0` when `0 < m`. -/
theorem hasDerivAt_hyperBessel_zero_tsum {m : ℕ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (hyperBessel m 0)
      (∑' k : ℕ, ((m * k : ℕ) : ℝ) / m * (x / m) ^ (m * k - 1) / ((k ! : ℝ) ^ m)) x ∧
    HasSum (fun k : ℕ ↦ ((m * k : ℕ) : ℝ) / m * (x / m) ^ (m * k - 1) / ((k ! : ℝ) ^ m))
      (deriv (hyperBessel m 0) x) := by
  have hd := hasDerivAt_hyperBessel_zero hm x
  have heq_sum :
      HasSum (fun k : ℕ ↦ ((m * k : ℕ) : ℝ) / m * (x / m) ^ (m * k - 1) / ((k ! : ℝ) ^ m))
        (hyperBessel m (1 % m) x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, mul_zero, Nat.cast_zero, zero_div, zero_mul, sub_zero]
    have hterm : (fun k : ℕ ↦
        ((m * (k + 1) : ℕ) : ℝ) / m * (x / m) ^ (m * (k + 1) - 1) / (((k + 1)! : ℝ) ^ m)) =
        fun k : ℕ ↦
          (x / m) ^ (m * k + (m - 1)) / ((k ! : ℝ) ^ 1 * ((k + 1)! : ℝ) ^ (m - 1)) := by
      ext k
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hexp : m * (k + 1) - 1 = m * k + (m - 1) := by
        rw [Nat.mul_add, mul_one, Nat.add_sub_assoc hm]
      have hfac_m : ((k + 1)! : ℝ) ^ m = ((k + 1)! : ℝ) * ((k + 1)! : ℝ) ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one, mul_comm]
      rw [hexp, hfac_m]; nth_rw 1 [Nat.factorial_succ]; push_cast; field_simp [hm_ne, hk1_ne]
    rw [hterm]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm2
    · simpa [← hm1, Nat.mod_self] using hasSum_hyperBessel_zero hm x
    · rw [Nat.mod_eq_of_lt hm2]; exact hasSum_hyperBessel_of_pos_of_lt le_rfl hm2 x
  exact ⟨heq_sum.tsum_eq.symm ▸ hd, hd.deriv ▸ heq_sum⟩

/-- Termwise `HasSum` derivative formula for `hyperBessel m r` when `1 ≤ r < m`. -/
theorem hasDerivAt_hyperBessel_of_pos_of_lt_tsum {m r : ℕ} (hr : 1 ≤ r) (hrm : r < m) (x : ℝ) :
    HasDerivAt (hyperBessel m r)
      (∑' k : ℕ, ((m * k + (m - r) : ℕ) : ℝ) / m * (x / m) ^ (m * k + (m - r) - 1) /
        ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))) x ∧
    HasSum (fun k : ℕ ↦ ((m * k + (m - r) : ℕ) : ℝ) / m * (x / m) ^ (m * k + (m - r) - 1) /
        ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r)))
      (deriv (hyperBessel m r) x) := by
  have hm : 0 < m := Nat.lt_of_lt_of_le hr hrm.le
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hr0 : r ≠ 0 := by omega
  have heq : hyperBessel m r =
      fun y ↦ (y / m) ^ (m - r) * hyperBesselReduced m r ((y / m) ^ m) :=
    funext (hyperBessel_of_pos_of_lt_eq_reduced hr hrm)
  have hd_pow : HasDerivAt (fun y : ℝ ↦ (y / m) ^ (m - r))
      (((m - r : ℕ) : ℝ) / m * (x / m) ^ (m - r - 1)) x :=
    (((hasDerivAt_id' x).div_const (m : ℝ)).pow (m - r)).congr_deriv (by ring)
  have hd_red : DifferentiableAt ℝ (hyperBesselReduced m r) ((x / m) ^ m) :=
    (analyticOnNhd_hyperBesselReduced r hm _ (Set.mem_univ _)).differentiableAt
  have hd_comp : HasDerivAt (fun y ↦ hyperBesselReduced m r ((y / m) ^ m))
      (deriv (hyperBesselReduced m r) ((x / m) ^ m) * (x / m) ^ (m - 1)) x :=
    (hd_red.hasDerivAt.comp x (hasDerivAt_div_pow_m hm x)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd_full : HasDerivAt (hyperBessel m r)
      (((m - r : ℕ) : ℝ) / m * (x / m) ^ (m - r - 1) * hyperBesselReduced m r ((x / m) ^ m) +
        (x / m) ^ (m - r) * (deriv (hyperBesselReduced m r) ((x / m) ^ m) * (x / m) ^ (m - 1)))
      x := heq ▸ hd_pow.fun_mul hd_comp
  have hs_A := ((summable_norm_hyperBesselReduced r hm ((x / m) ^ m)).of_norm.hasSum).mul_left
    (((m - r : ℕ) : ℝ) / m * (x / m) ^ (m - r - 1))
  have hs_B : HasSum (fun k : ℕ ↦ (x / m) ^ (m - r) * (x / m) ^ (m - 1) *
        (((k + 1 : ℕ) : ℝ) * hyperBesselReducedCoeff m r (k + 1) * ((x / m) ^ m) ^ k))
      ((x / m) ^ (m - r) * (deriv (hyperBesselReduced m r) ((x / m) ^ m) * (x / m) ^ (m - 1))) := by
    rw [deriv_hyperBesselReduced hm, mul_comm (∑' k : ℕ, _), ← mul_assoc]
    exact (summable_succ_mul_hyperBesselReducedCoeff r hm ((x / m) ^ m)).hasSum.mul_left _
  have hs_B' : HasSum (fun k : ℕ ↦ (x / m) ^ (m - r) * (x / m) ^ (m - 1) *
        ((k : ℝ) * hyperBesselReducedCoeff m r k * ((x / m) ^ m) ^ (k - 1)))
      ((x / m) ^ (m - r) * (deriv (hyperBesselReduced m r) ((x / m) ^ m) * (x / m) ^ (m - 1))) := by
    rw [← hasSum_nat_add_iff' 1]; simpa using hs_B
  have hterm_eq : ∀ k : ℕ, ((m - r : ℕ) : ℝ) / m * (x / m) ^ (m - r - 1) *
        (hyperBesselReducedCoeff m r k * ((x / m) ^ m) ^ k) + (x / m) ^ (m - r) *
          (x / m) ^ (m - 1) * ((k : ℝ) * hyperBesselReducedCoeff m r k * ((x / m) ^ m) ^ (k - 1)) =
      ((m * k + (m - r) : ℕ) : ℝ) / m * (x / m) ^ (m * k + (m - r) - 1) /
        ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r)) := fun k ↦ by
    rw [hyperBesselReducedCoeff, ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim)]
    cases k with
    | zero => rw [Nat.mul_zero, zero_add]; simp
    | succ j =>
      have hp1 : (x / m) ^ (m - r - 1) * ((x / m) ^ m) ^ (j + 1) =
          (x / m) ^ (m * (j + 1) + (m - r) - 1) := by
        rw [← pow_mul, ← pow_add, show m - r - 1 + m * (j + 1) = m * (j + 1) + (m - r) - 1 by
          rw [Nat.mul_add, mul_one]; omega]
      have hp2 : (x / m) ^ (m - r) * (x / m) ^ (m - 1) * ((x / m) ^ m) ^ j =
          (x / m) ^ (m * (j + 1) + (m - r) - 1) := by
        rw [← pow_mul, ← pow_add, ← pow_add, show (m - r) + (m - 1) + m * j =
          m * (j + 1) + (m - r) - 1 by rw [Nat.mul_add, mul_one]; omega]
      simp only [Nat.add_sub_cancel]
      have hsub : ((m - r : ℕ) : ℝ) / m + ((j + 1 : ℕ) : ℝ) =
          ((m * (j + 1) + (m - r) : ℕ) : ℝ) / m := by
        push_cast [hrm.le]; field_simp [hm_ne]; ring
      rw [← hsub, div_eq_mul_inv]
      linear_combination ((((j + 1)! : ℝ) ^ r * ((j + 1 + 1)! : ℝ) ^ (m - r))⁻¹ *
        (((m - r : ℕ) : ℝ) / m * hp1 + ((j + 1 : ℕ) : ℝ) * hp2))
  have hsum_final := (hs_A.add hs_B').congr_fun fun k ↦ (hterm_eq k).symm
  exact ⟨hsum_final.tsum_eq.symm ▸ hd_full, hd_full.deriv ▸ hsum_final⟩

/-- Global differential recurrence for `hyperBessel m r` on `ℝ`:
`x * deriv (hyperBessel m r) x + r * hyperBessel m r x = x * hyperBessel m ((r + 1) % m) x`. -/
theorem mul_deriv_hyperBessel_add_eq {m r : ℕ} (hm : 0 < m) (hr : r < m) (x : ℝ) :
    x * deriv (hyperBessel m r) x + (r : ℝ) * hyperBessel m r x =
      x * hyperBessel m ((r + 1) % m) x := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [(hasDerivAt_hyperBessel_zero hm x).deriv]; simp
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hcomb := ((hasDerivAt_hyperBessel_of_pos_of_lt_tsum hr1 hr x).2.mul_left x).add
    ((hasSum_hyperBessel_of_pos_of_lt hr1 hr x).mul_left (r : ℝ))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm : ∀ k : ℕ,
      x * ((x / m) ^ (m * k + (m - r) - 1) /
        ((k ! : ℝ) ^ (r + 1) * ((k + 1)! : ℝ) ^ (m - r - 1))) =
      x * (((m * k + (m - r) : ℕ) : ℝ) / m * (x / m) ^ (m * k + (m - r) - 1) /
          ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))) +
        (r : ℝ) * ((x / m) ^ (m * k + (m - r)) / ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))) := by
    intro k
    have hexp : m * k + (m - r) = (m * k + (m - r) - 1) + 1 := by omega
    have hpow : (x / m) ^ (m * k + (m - r)) = (x / m) ^ (m * k + (m - r) - 1) * (x / m) := by
      conv_lhs => rw [hexp, pow_succ]
    have hfac_split : ((k + 1)! : ℝ) ^ (m - r) =
        ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) * ((k + 1)! : ℝ) ^ (m - r - 1) := by
      have hm_r : 1 ≤ m - r := by omega
      conv_lhs => rw [← Nat.sub_add_cancel hm_r, pow_add, pow_one, mul_comm]
      nth_rw 1 [Nat.factorial_succ]; push_cast; ring
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hcast_mr : ((m * k + (m - r) : ℕ) : ℝ) = (m : ℝ) * k + (m : ℝ) - r := by
      push_cast [hr.le]; ring
    rw [hpow, hfac_split, pow_succ, hcast_mr]; field_simp [hm_ne, hk1_ne]
    rw [Nat.cast_add, Nat.cast_one]; ring
  have hcomb' := hcomb.congr_fun hterm
  by_cases hr1m : r + 1 < m
  · rw [Nat.mod_eq_of_lt hr1m]
    have htarget := ((hasSum_hyperBessel_of_pos_of_lt (by omega : 1 ≤ r + 1) hr1m x).mul_left
      x).congr_fun fun k ↦ by
      rw [show m * k + (m - (r + 1)) = m * k + (m - r) - 1 by omega,
        show m - (r + 1) = m - r - 1 by omega]
    exact hcomb'.unique htarget
  · have hrm_eq : r + 1 = m := by omega
    have hmr1 : m - r = 1 := by omega
    rw [hrm_eq, Nat.mod_self]
    have htarget : HasSum (fun k : ℕ ↦ x * ((x / m) ^ (m * k + (m - r) - 1) /
        ((k ! : ℝ) ^ (r + 1) * ((k + 1)! : ℝ) ^ (m - r - 1)))) (x * hyperBessel m 0 x) := by
      refine ((hasSum_hyperBessel_zero hm x).mul_left x).congr_fun fun k ↦ ?_
      rw [hmr1, Nat.sub_self, pow_zero, mul_one, show m * k + 1 - 1 = m * k by omega, hrm_eq]
    exact hcomb'.unique htarget

/-- The hyper-Bessel family `(C^{(m)}_0, ..., C^{(m)}_{m-1})` forms a carrier system of modulus `m`
on `(0, ∞)` (`prop-hyper-bessel`). -/
theorem isCarrierSystemOn_hyperBessel (m : ℕ) [NeZero m] :
    IsCarrierSystemOn m (Set.Ioi 0) (fun r ↦ hyperBessel m r.1) := by
  refine ⟨isOpen_Ioi, Set.Subset.rfl, fun r ↦ ?_⟩
  refine ⟨((contDiff_hyperBessel m r.1).differentiable (by simp)).differentiableOn, fun x _ ↦ ?_⟩
  exact mul_deriv_hyperBessel_add_eq (NeZero.pos m) r.2 x

/-- Global eigenvalue ODE `(xD)^m (hyperBessel m 0) x = x^m * hyperBessel m 0 x` on all of `ℝ`. -/
theorem eulerDerivOp_iterate_hyperBessel_zero (m : ℕ) [NeZero m] (x : ℝ) :
    eulerDerivOp^[m] (hyperBessel m 0) x = x ^ m * hyperBessel m 0 x := by
  have hm : 0 < m := NeZero.pos m
  have hstep : ∀ k : ℕ, k ≤ m → ∀ y : ℝ,
      eulerDerivOp^[k] (hyperBessel m 0) y = y ^ k * hyperBessel m (k % m) y := by
    intro k hk
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      have hkm : k < m := Nat.lt_of_succ_le hk
      have hev : eulerDerivOp^[k] (hyperBessel m 0) =ᶠ[𝓝 y]
          fun z ↦ z ^ k * hyperBessel m k z := by
        filter_upwards with z; simpa [Nat.mod_eq_of_lt hkm] using ih (Nat.le_of_lt hkm) z
      have hd_k := (analyticOnNhd_hyperBessel m k y (Set.mem_univ y)).differentiableAt
      have hdmul := (hasDerivAt_pow k y).fun_mul hd_k.hasDerivAt
      rw [Function.iterate_succ_apply', eulerDerivOp_apply, hev.deriv_eq, hdmul.deriv]
      have hpow_step : y * ((k : ℝ) * y ^ (k - 1) * hyperBessel m k y +
            y ^ k * deriv (hyperBessel m k) y) =
          y ^ k * (y * deriv (hyperBessel m k) y + (k : ℝ) * hyperBessel m k y) := by
        cases k with
        | zero => simp
        | succ j => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
      rw [hpow_step, mul_deriv_hyperBessel_add_eq hm hkm y, pow_succ]; ring
  simpa [Nat.mod_self] using hstep m le_rfl x

/-- Global Stirling-expanded ODE:
`∑ k ≤ m, S(m, k) * x^k * (C^{(m)}_0)^(k)(x) = x^m * C^{(m)}_0(x)`. -/
theorem sum_stirlingSecond_mul_iteratedDeriv_hyperBessel_zero (m : ℕ) [NeZero m] (x : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m k : ℝ) * x ^ k * iteratedDeriv k (hyperBessel m 0) x =
      x ^ m * hyperBessel m 0 x := by
  have hcd : ContDiffOn ℝ m (hyperBessel m 0) Set.univ :=
    ((contDiff_hyperBessel m 0).of_le le_top).contDiffOn
  rw [← eulerDerivOp_iterate_eq_sum_stirlingSecond isOpen_univ m hcd (Set.mem_univ x)]
  exact eulerDerivOp_iterate_hyperBessel_zero m x

/-- Formal power series counterpart of Delerue's hyper-Bessel family in `PowerSeries R`. -/
noncomputable def hyperBesselPS (R : Type*) [CommRing R] [Algebra ℚ R] (m r : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦
    if m = 0 then 0
    else if r = 0 then
      if m ∣ n then algebraMap ℚ R (((m : ℚ) ^ n * (((n / m)! : ℚ) ^ m))⁻¹) else 0
    else if r < m then
      if n % m = m - r then
        algebraMap ℚ R
          (((m : ℚ) ^ n * (((n / m)! : ℚ) ^ r * (((n / m + 1)! : ℚ) ^ (m - r))))⁻¹)
      else 0
    else 0

/-- Definitional coefficient formula for `hyperBesselPS`. -/
theorem coeff_hyperBesselPS (R : Type*) [CommRing R] [Algebra ℚ R] (m r n : ℕ) :
    PowerSeries.coeff n (hyperBesselPS R m r) =
      if m = 0 then 0
      else if r = 0 then
        if m ∣ n then algebraMap ℚ R (((m : ℚ) ^ n * (((n / m)! : ℚ) ^ m))⁻¹) else 0
      else if r < m then
        if n % m = m - r then
          algebraMap ℚ R
            (((m : ℚ) ^ n * (((n / m)! : ℚ) ^ r * (((n / m + 1)! : ℚ) ^ (m - r))))⁻¹)
        else 0
      else 0 := by
  simp [hyperBesselPS]

/-- The formal hyper-Bessel power series family forms a formal carrier system of modulus `m`. -/
theorem isFormalCarrierSystem_hyperBesselPS (R : Type*) [CommRing R] [Algebra ℚ R]
    (m : ℕ) [NeZero m] :
    IsFormalCarrierSystem m (fun r ↦ hyperBesselPS R m r.1) := by
  have hm : 0 < m := NeZero.pos m
  have hm0 : m ≠ 0 := hm.ne'
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  intro r; ext n
  rw [map_add, coeff_formalEulerDerivOp,
    show (r.1 : PowerSeries R) * hyperBesselPS R m r.1 =
      PowerSeries.C (r.1 : R) * hyperBesselPS R m r.1 by simp,
    PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_X_mul, zero_add]
    rcases eq_or_ne r.1 0 with hr0 | hr0
    · simp [hr0]
    · simp [coeff_hyperBesselPS, hm0, hr0, r.2, show (0 : ℕ) ≠ m - r.1 by omega]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_hyperBesselPS, coeff_hyperBesselPS]
    rcases eq_or_ne r.1 0 with hr0 | hr0
    · simp only [hm0, ↓reduceIte, hr0, Nat.cast_zero, zero_mul, add_zero]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm2
      · have hm_eq : m = 1 := hm1.symm; subst hm_eq
        simp only [Nat.mod_self, ↓reduceIte, Nat.one_dvd, Nat.div_one, Nat.cast_one,
          one_pow, one_mul, pow_one, ← map_natCast (algebraMap ℚ R), ← map_mul]
        congr 1; have hn1_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hn1_ne]
      · simp only [Nat.mod_eq_of_lt hm2, ↓reduceIte, hm2]
        by_cases hdiv : m ∣ n + 1
        · obtain ⟨k1, hk1⟩ := hdiv
          have hk1_pos : 0 < k1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk1
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk1_pos.ne'
          rw [Nat.mul_succ] at hk1; have hn_eq : n = m * k + (m - 1) := by omega
          have hn_mod : n % m = m - 1 := by
            rw [hn_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega)]
          have hn_div : n / m = k := by
            rw [hn_eq, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
          have hn1_div : (n + 1) / m = k + 1 := by
            rw [hk1, show m * k + m = m * (k + 1) by ring, Nat.mul_div_right _ hm]
          have hk1_dvd : m ∣ n + 1 := ⟨k + 1, by rw [hk1]; ring⟩
          simp only [ite_eq_left_iff.mpr (fun h ↦ (h hk1_dvd).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hn_mod).elim), hn1_div, hn_div, pow_one,
            ← map_natCast (algebraMap ℚ R), ← map_mul]
          congr 1
          have hk1_q : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have hfac_m : ((k + 1)! : ℚ) ^ m = ((k + 1)! : ℚ) * ((k + 1)! : ℚ) ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one, mul_comm]
          rw [hk1, show m * k + m = m * (k + 1) by ring, hfac_m]; nth_rw 1 [Nat.factorial_succ]
          push_cast; field_simp [hm_q, hk1_q]
          rw [hn_eq, show m * (k + 1) = (m * k + (m - 1)) + 1 by rw [Nat.mul_add, mul_one]; omega,
            pow_succ]
          field_simp [hm_q]
        · have hn_nmod : n % m ≠ m - 1 := fun heq ↦ hdiv <| Nat.dvd_of_mod_eq_zero <| by
            rw [Nat.add_mod, heq, Nat.mod_eq_of_lt hm2, Nat.sub_add_cancel hm, Nat.mod_self]
          simp [hdiv, hn_nmod]
    · have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero hr0
      simp only [hm0, ↓reduceIte, hr0, r.2]
      by_cases hn1_mod : (n + 1) % m = m - r.1
      · set k : ℕ := (n + 1) / m
        have hn1_eq : n + 1 = m * k + (m - r.1) := by
          have hdm := Nat.div_add_mod (n + 1) m; rw [hn1_mod] at hdm; exact hdm.symm
        have hsum_eq : ((n + 1 : ℕ) : R) * algebraMap ℚ R (((m : ℚ) ^ (n + 1) *
              (((k)! : ℚ) ^ r.1 * (((k + 1)! : ℚ) ^ (m - r.1))))⁻¹) + (r.1 : R) * algebraMap ℚ R
              (((m : ℚ) ^ (n + 1) * (((k)! : ℚ) ^ r.1 * (((k + 1)! : ℚ) ^ (m - r.1))))⁻¹) =
            algebraMap ℚ R (((m * (k + 1) : ℕ) : ℚ) * (((m : ℚ) ^ (n + 1) *
              (((k)! : ℚ) ^ r.1 * (((k + 1)! : ℚ) ^ (m - r.1))))⁻¹)) := by
          simp only [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_add]; congr 1
          have hadd_nat : n + 1 + r.1 = m * (k + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [← hadd_nat]; push_cast; ring
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hn1_mod).elim), hsum_eq]
        have hk1_q : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hfac_split : ((k + 1)! : ℚ) ^ (m - r.1) =
            ((k + 1 : ℕ) : ℚ) * (k ! : ℚ) * ((k + 1)! : ℚ) ^ (m - r.1 - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m - r.1), pow_add, pow_one, mul_comm]
          nth_rw 1 [Nat.factorial_succ]; push_cast; ring
        by_cases hr1m : r.1 + 1 < m
        · have hn_eq : n = m * k + (m - (r.1 + 1)) := by omega
          have hn_mod : n % m = m - (r.1 + 1) := by
            rw [hn_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega)]
          have hn_div : n / m = k := by
            rw [hn_eq, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
          simp only [Nat.mod_eq_of_lt hr1m, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, hr1m, ite_eq_left_iff.mpr (fun h ↦ (h hn_mod).elim), hn_div]
          congr 1; rw [hfac_split, pow_succ (k ! : ℚ) r.1, pow_succ (m : ℚ) n,
            show m - (r.1 + 1) = m - r.1 - 1 by omega]; push_cast; field_simp [hm_q, hk1_q]
        · have hrm_eq : r.1 + 1 = m := by omega
          have hn_eq : n = m * k := by omega
          have hn_div : n / m = k := by rw [hn_eq, Nat.mul_div_right _ hm]
          simp only [hrm_eq, Nat.mod_self, ↓reduceIte, hn_div]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨k, hn_eq⟩).elim)]; congr 1
          have hfac_m : (k ! : ℚ) ^ m = (k ! : ℚ) ^ r.1 * (k ! : ℚ) := by
            conv_lhs => rw [← hrm_eq, pow_succ]
          rw [hfac_split, show m - r.1 - 1 = 0 by omega, pow_zero, mul_one, hfac_m,
            pow_succ (m : ℚ) n]; push_cast; field_simp [hm_q, hk1_q]
      · simp only [ite_eq_right_iff.mpr (fun h ↦ (hn1_mod h).elim), mul_zero, add_zero]
        by_cases hr1m : r.1 + 1 < m
        · have hn_nmod : n % m ≠ m - (r.1 + 1) := fun heq ↦ hn1_mod <| by
            rw [Nat.add_mod, heq, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega)]
            omega
          simp [Nat.mod_eq_of_lt hr1m, hr1m, hn_nmod]
        · have hrm_eq : r.1 + 1 = m := by omega
          have hn_ndiv : ¬ m ∣ n := fun ⟨k, hk⟩ ↦ hn1_mod <| by
            rw [hk, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega)]; omega
          simp [hrm_eq, hn_ndiv]

/-- Specialization `hyperBessel 1 0 x = Real.exp x` for all `x : ℝ`. -/
theorem hyperBessel_one_zero (x : ℝ) : hyperBessel 1 0 x = Real.exp x := by
  rw [hyperBessel_zero_right one_pos, Real.exp_eq_exp_ℝ,
    ← (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq]
  exact tsum_congr fun k ↦ by simp

/-- Specialization `hyperBessel 2 0 x = Real.besselI 0 x` for all `x : ℝ`. -/
theorem hyperBessel_two_zero (x : ℝ) : hyperBessel 2 0 x = Real.besselI 0 x := by
  rw [hyperBessel_zero_right (by norm_num), show Real.besselI 0 x = Real.besselI ((0 : ℕ) : ℝ) x by
    simp, ← (Real.hasSum_besselI_natCast 0 x).tsum_eq]
  exact tsum_congr fun k ↦ by simp [sq]

/-- Specialization `hyperBessel 2 1 x = Real.besselI 1 x` for all `x : ℝ`. -/
theorem hyperBessel_two_one (x : ℝ) : hyperBessel 2 1 x = Real.besselI 1 x := by
  rw [hyperBessel_of_pos_of_lt le_rfl (by norm_num),
    show Real.besselI 1 x = Real.besselI ((1 : ℕ) : ℝ) x by simp,
    ← (Real.hasSum_besselI_natCast 1 x).tsum_eq]
  exact tsum_congr fun k ↦ by simp

private lemma ascPochhammer_eval_two_real (k : ℕ) :
    (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1)! : ℝ) := by
  simpa [Nat.add_comm 1 k, show (1 : ℝ) + 1 = 2 by norm_num] using
    factorial_mul_ascPochhammer ℝ 1 k

private lemma prod_ascPochhammer_if_lt_real {m r : ℕ} (hr : 1 ≤ r) (hrm : r < m) (k : ℕ) :
    (∏ j : Fin (m - 1),
      (ascPochhammer ℝ k).eval (if j.1 < r - 1 then (1 : ℝ) else 2)) =
    (k ! : ℝ) ^ (r - 1) * ((k + 1)! : ℝ) ^ (m - r) := by
  have hite : (fun j : Fin (m - 1) ↦
      (ascPochhammer ℝ k).eval (if j.1 < r - 1 then (1 : ℝ) else 2)) =
      fun j : Fin (m - 1) ↦ if j.1 < r - 1 then (k ! : ℝ) else ((k + 1)! : ℝ) := by
    ext j; split_ifs <;> simp [ascPochhammer_eval_one, ascPochhammer_eval_two_real]
  rw [hite, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard1 : (Finset.univ.filter fun j : Fin (m - 1) ↦ j.1 < r - 1).card = r - 1 := by
    have heq : (Finset.univ.filter fun j : Fin (m - 1) ↦ j.1 < r - 1) =
        Finset.image (fun j : Fin (r - 1) ↦ ⟨j.1, by omega⟩) Finset.univ := by
      ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hjr ↦ ⟨⟨j, hjr⟩, rfl⟩, fun ⟨⟨a, ha⟩, hea⟩ ↦ by cases hea; exact ha⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab)),
      Finset.card_univ, Fintype.card_fin]
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m - 1)))) (fun j : Fin (m - 1) ↦ j.1 < r - 1)
  rw [Finset.card_univ, Fintype.card_fin, hcard1] at hcomp
  rw [hcard1, show (Finset.univ.filter fun j : Fin (m - 1) ↦ ¬ j.1 < r - 1).card = m - r by omega]

/-- Hypergeometric bridge for `hyperBessel m 0` (`0 < m`):
`C^{(m)}_0(x) = ₀F_{m-1}(; 1, ..., 1; (x / m)^m)`. -/
theorem hyperBessel_zero_eq_generalized {m : ℕ} (hm : 0 < m) (x : ℝ) :
    hyperBessel m 0 x =
      Hypergeometric.generalized (0 : Fin 0 → ℝ) (fun _ : Fin (m - 1) ↦ (1 : ℝ)) ((x / m) ^ m) := by
  rw [hyperBessel_zero_right hm, Hypergeometric.generalized_def]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_zero, one_mul, ascPochhammer_eval_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [show (k ! : ℝ) * (k ! : ℝ) ^ (m - 1) = (k ! : ℝ) ^ m by
    conv_rhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one, mul_comm]]

/-- Hypergeometric bridge for `hyperBessel m r` (`1 ≤ r < m`):
`C^{(m)}_r(x) = (x / m)^(m - r) * ₀F_{m-1}(; 1,...,1, 2,...,2; (x / m)^m)`
with `r - 1` copies of `1` and `m - r` copies of `2`. -/
theorem hyperBessel_eq_mul_generalized {m r : ℕ} (hr : 1 ≤ r) (hrm : r < m) (x : ℝ) :
    hyperBessel m r x = (x / m) ^ (m - r) * Hypergeometric.generalized (0 : Fin 0 → ℝ)
      (fun i : Fin (m - 1) ↦ if i.1 < r - 1 then (1 : ℝ) else 2) ((x / m) ^ m) := by
  have hm : 0 < m := Nat.lt_of_lt_of_le hr hrm.le
  have hr0 : r ≠ 0 := by omega
  have hcoeff : ∀ k : ℕ, Hypergeometric.generalizedCoeff (0 : Fin 0 → ℝ)
        (fun i : Fin (m - 1) ↦ if i.1 < r - 1 then (1 : ℝ) else 2) ((x / m) ^ m) k =
      hyperBesselReducedCoeff m r k * ((x / m) ^ m) ^ k := fun k ↦ by
    rw [Hypergeometric.generalizedCoeff_def]
    simp only [Fin.prod_univ_zero, one_mul, prod_ascPochhammer_if_lt_real hr hrm k, ← mul_assoc]
    rw [show (k ! : ℝ) * (k ! : ℝ) ^ (r - 1) = (k ! : ℝ) ^ r by
      conv_rhs => rw [← Nat.sub_add_cancel hr, pow_add, pow_one, mul_comm]]
    rw [hyperBesselReducedCoeff, ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim),
      div_eq_inv_mul, mul_comm]
  have hs := (summable_norm_hyperBesselReduced r hm ((x / m) ^ m)).of_norm.congr fun k ↦
    (hcoeff k).symm
  rw [Hypergeometric.generalized_def, ← hs.tsum_mul_left, hyperBessel_of_pos_of_lt hr hrm]
  refine tsum_congr fun k ↦ ?_
  rw [hcoeff, hyperBesselReducedCoeff, ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim),
    ← pow_mul, div_eq_mul_inv]
  rw [show (x / m) ^ (m - r) * (((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))⁻¹ *
      (x / m) ^ (m * k)) =
    (x / m) ^ (m * k) * (x / m) ^ (m - r) * ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))⁻¹ by
      ring, ← pow_add]

/-- Non-vacuity witness for `m = 3`: the third-order hyper-Bessel carriers are strictly positive
at `x = 1`. -/
theorem hyperBessel_three_pos_at_one (r : Fin 3) : 0 < hyperBessel 3 r.1 1 := by
  fin_cases r
  · rw [hyperBessel_zero_right (by norm_num)]
    exact (by norm_num : (0 : ℝ) < ((1 : ℝ) / 3) ^ (3 * 0) / ((0 ! : ℝ) ^ 3)).trans_le
      ((summable_hyperBessel_zero (m := 3) (by norm_num) 1).le_tsum 0 (fun _ _ ↦ by positivity))
  · rw [hyperBessel_of_pos_of_lt (m := 3) (r := 1) le_rfl (by norm_num)]
    exact (by norm_num : (0 : ℝ) < ((1 : ℝ) / 3) ^ (3 * 0 + (3 - 1)) /
        ((0 ! : ℝ) ^ 1 * ((0 + 1)! : ℝ) ^ (3 - 1))).trans_le
      ((summable_hyperBessel_of_pos_of_lt (m := 3) (r := 1) le_rfl (by norm_num) 1).le_tsum
        0 (fun _ _ ↦ by positivity))
  · rw [hyperBessel_of_pos_of_lt (m := 3) (r := 2) (by norm_num) (by norm_num)]
    exact (by norm_num : (0 : ℝ) < ((1 : ℝ) / 3) ^ (3 * 0 + (3 - 2)) /
        ((0 ! : ℝ) ^ 2 * ((0 + 1)! : ℝ) ^ (3 - 2))).trans_le
      ((summable_hyperBessel_of_pos_of_lt (m := 3) (r := 2) (by norm_num) (by norm_num) 1).le_tsum
        0 (fun _ _ ↦ by positivity))

end HyperBessel

end Papers.arxiv_2608_12011
