module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Function and Partial Differential Equation for Constant-Parameter GKP Polynomials

Formalizes the bivariate generating function `G_{v, u}(x, z) = (cosh z + x sinh z)^u exp(v z)`
from Section 5 (`GKP-pol-para-arxiv.tex`, lines 986–995) of Durán, Pérez, and Varona: its
governing partial differential equation, the explicit iterated `z`-derivative formula, the
evaluation `(∂_z^n G_{v, u})(x, 0) = s_n^{v, u}(x)`, and the local Maclaurin power-series identity
`∑_{n=0}^∞ (s_n^{v, u}(x) / n!) z^n = (cosh z + x sinh z)^u exp(v z)` near `z = 0`.

## Main declarations

* `Papers.«arxiv-2607.06578».gkpGenFun`, `Papers.«arxiv-2607.06578».gkpGenFun_def`: bivariate
  generating function `G_{v, u}(x, z) = (cosh z + x sinh z)^u exp(v z)`.
* `Papers.«arxiv-2607.06578».deriv_z_gkpGenFun_eq_pde`: partial differential equation
  `∂_z G_{v, u} = (1 - x^2) ∂_x G_{v, u} + (u x + v) G_{v, u}`.
* `Papers.«arxiv-2607.06578».iteratedDeriv_z_gkpGenFun_eq_sum`,
  `Papers.«arxiv-2607.06578».iteratedDeriv_z_gkpGenFun_zero`: iterated `z`-derivative expansion
  and recovery of `s_n^{v, u}(x)` at `z = 0`.
* `Papers.«arxiv-2607.06578».hasSum_gkpGenFun`: local convergent power-series expansion of
  `G_{v, u}(x, z)` in `z` around `0`.

## Source correspondence

* `GKP-pol-para-arxiv.tex`:
  - Section 5 (`\label{sec5}`, lines 986–995): generating function, series expansion, and PDE.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology

namespace Papers.arxiv_2607_06578

section GeneratingFunctionAndPDE

/-- Bivariate generating function `G_{v, u}(x, z) = (cosh z + x sinh z)^u exp(v z)`. -/
def gkpGenFun (v u x z : ℝ) : ℝ := (Real.cosh z + x * Real.sinh z) ^ u * Real.exp (v * z)

/-- Definitional unfolding of `gkpGenFun`. -/
theorem gkpGenFun_def (v u x z : ℝ) :
    gkpGenFun v u x z = (Real.cosh z + x * Real.sinh z) ^ u * Real.exp (v * z) := rfl

private lemma hasDerivAt_z_gkpGenFun {v u x z : ℝ} (hpos : 0 < Real.cosh z + x * Real.sinh z) :
    HasDerivAt (fun t ↦ gkpGenFun v u x t)
      (u * (Real.cosh z + x * Real.sinh z) ^ (u - 1) * (Real.sinh z + x * Real.cosh z) *
        Real.exp (v * z) + (Real.cosh z + x * Real.sinh z) ^ u * (Real.exp (v * z) * v)) z :=
  ((((Real.hasDerivAt_cosh z).add ((Real.hasDerivAt_sinh z).const_mul x)).rpow_const
    (Or.inl hpos.ne')).congr_deriv (by dsimp only [Pi.add_apply]; ring)).mul
    (by simpa using ((hasDerivAt_id z).const_mul v).exp)

private lemma hasDerivAt_x_gkpGenFun {v u x z : ℝ} (hpos : 0 < Real.cosh z + x * Real.sinh z) :
    HasDerivAt (fun y ↦ gkpGenFun v u y z)
      (u * (Real.cosh z + x * Real.sinh z) ^ (u - 1) * Real.sinh z * Real.exp (v * z)) x :=
  (((by simpa using ((hasDerivAt_id x).mul_const (Real.sinh z)).const_add (Real.cosh z)
    : HasDerivAt (fun y ↦ Real.cosh z + y * Real.sinh z) (Real.sinh z) x).rpow_const
    (Or.inl hpos.ne')).mul_const (Real.exp (v * z))).congr_deriv (by ring)

/-- Governing partial differential equation for `G_{v, u}(x, z)` whenever `cosh z + x sinh z > 0`:
`\partial_z G_{v, u}(x, z) = (1 - x^2) \partial_x G_{v, u}(x, z) + (u x + v) G_{v, u}(x, z)`. -/
theorem deriv_z_gkpGenFun_eq_pde {v u x z : ℝ} (hpos : 0 < Real.cosh z + x * Real.sinh z) :
    deriv (fun t ↦ gkpGenFun v u x t) z =
      (1 - x ^ 2) * deriv (fun y ↦ gkpGenFun v u y z) x + (u * x + v) * gkpGenFun v u x z := by
  rw [(hasDerivAt_z_gkpGenFun hpos).deriv, (hasDerivAt_x_gkpGenFun hpos).deriv, gkpGenFun_def,
    show (Real.cosh z + x * Real.sinh z) ^ u =
      (Real.cosh z + x * Real.sinh z) ^ (u - 1) * (Real.cosh z + x * Real.sinh z) by
      rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]]; ring

private lemma hasDerivAt_sinh_pow_mul_gkpGenFun {v u x z : ℝ}
    (hpos : 0 < Real.cosh z + x * Real.sinh z) (k : ℕ) :
    HasDerivAt (fun t ↦ (Real.sinh t) ^ k * gkpGenFun v (u - (k : ℝ)) x t)
      ((k : ℝ) * (Real.sinh z) ^ (k - 1) * gkpGenFun v (u - ((k - 1 : ℕ) : ℝ)) x z +
        (v + (u - 2 * (k : ℝ)) * x) * (Real.sinh z) ^ k * gkpGenFun v (u - (k : ℝ)) x z +
        (u - (k : ℝ)) * (1 - x ^ 2) * (Real.sinh z) ^ (k + 1) *
          gkpGenFun v (u - ((k + 1 : ℕ) : ℝ)) x z) z := by
  refine (((Real.hasDerivAt_sinh z).pow k).mul
    (hasDerivAt_z_gkpGenFun (v := v) (u := u - (k : ℝ)) hpos)).congr_deriv ?_
  let w : ℝ := Real.cosh z + x * Real.sinh z
  rcases k with _ | k
  · simp only [gkpGenFun_def, Nat.cast_zero, sub_zero, zero_mul, pow_zero, pow_one,
      Nat.zero_add, Nat.cast_one, Pi.one_apply]; change _ = _
    have hrpow0 : (Real.cosh z + x * Real.sinh z) ^ u =
        (Real.cosh z + x * Real.sinh z) ^ (u - 1) * (Real.cosh z + x * Real.sinh z) := by
      rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    rw [hrpow0]; ring
  · simp only [Nat.add_sub_cancel, Pi.pow_apply, gkpGenFun_def]; change _ = _
    have hrpow_u : w ^ (u - ((k + 1 : ℕ) : ℝ)) = w ^ (u - ((k + 1 : ℕ) : ℝ) - 1) * w := by
      rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    have hrpow_k : w ^ (u - (k : ℝ)) = w ^ (u - ((k + 1 : ℕ) : ℝ) - 1) * w * w := by
      have h1 : w ^ (u - (k : ℝ)) = w ^ (u - ((k + 1 : ℕ) : ℝ)) * w := by
        rw [← Real.rpow_add_one hpos.ne']; congr 1; push_cast; ring
      have h2 : w ^ (u - ((k + 1 : ℕ) : ℝ)) = w ^ (u - ((k + 1 : ℕ) : ℝ) - 1) * w := by
        rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
      rw [h1, h2]
    have he1 : u - ((k + 1 : ℕ) : ℝ) - 1 = u - ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    have he2 : u - ((k + 1 + 1 : ℕ) : ℝ) = u - ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    dsimp only [w] at hrpow_u hrpow_k; rw [hrpow_k, hrpow_u, he1, he2]; push_cast; ring

private lemma iterate_derivative_add (k : ℕ) (p q : ℝ[X]) :
    derivative^[k] (p + q) = derivative^[k] p + derivative^[k] q := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply', ih, derivative_add]

private lemma iterate_derivative_mul_of_natDegree_le_two {q : ℝ[X]} (hq : q.natDegree ≤ 2)
    (p : ℝ[X]) (k : ℕ) :
    derivative^[k] (q * p) =
      q * derivative^[k] p + C (k : ℝ) * q.derivative * derivative^[k - 1] p +
      C ((k.choose 2 : ℕ) : ℝ) * q.derivative.derivative * derivative^[k - 2] p := by
  have hq3 : q.derivative.derivative.derivative = 0 :=
    derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero ((natDegree_derivative_le q.derivative).trans
      (Nat.sub_le_sub_right ((natDegree_derivative_le q).trans (Nat.sub_le_sub_right hq 1)) 1)))
  induction k with | zero => simp | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, hq3,
      ← Function.iterate_succ_apply' derivative]
    rcases k with _ | _ | k
    · simp; ring
    · simp only [Nat.reduceAdd, Nat.choose_eq_zero_of_lt (by omega : 1 < 2), Nat.choose_self,
        Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, map_ofNat, map_one, map_zero]
      have h1p : derivative^[1] p = derivative p := rfl; rw [h1p]; ring
    · simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right,
        Nat.choose_zero_right, Nat.cast_add, Nat.cast_one, map_add, map_one]
      have hit : ∀ m, derivative^[m.succ] p = derivative^[m + 1] p := fun _ ↦ rfl
      rw [hit, hit, hit, show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 + 1 - 2 = k + 1 by omega]
      ring

private def genSeriesPoly (v u : ℝ) (n k : ℕ) : ℝ[X] :=
  ((k.factorial : ℝ)⁻¹) • ((1 - X ^ 2) ^ k * derivative^[k] (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n))

private lemma genSeriesPoly_succ (v u : ℝ) (n k : ℕ) :
    genSeriesPoly v u (n + 1) k =
      (if k = 0 then 0 else
        (C u - C ((k - 1 : ℕ) : ℝ)) * (1 - X ^ 2) * genSeriesPoly v u n (k - 1)) +
      (C v + C (u - 2 * (k : ℝ)) * X) * genSeriesPoly v u n k +
      C ((k : ℝ) + 1) * genSeriesPoly v u n (k + 1) := by
  let s := gkpSeq (fun _ ↦ v) (fun _ ↦ u) n
  have hdeg1 : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by rw [natDegree_X_pow]))
  have hdeg2 : (C v + C u * X : ℝ[X]).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hd_s : derivative^[k] (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n + 1)) =
      (1 - X ^ 2) * derivative^[k + 1] s + (C v + C (u - 2 * (k : ℝ)) * X) * derivative^[k] s +
        C ((k : ℝ) * (u - ((k - 1 : ℕ) : ℝ))) * derivative^[k - 1] s := by
    rcases k with _ | k
    · dsimp only [s]; rw [gkpSeq_succ]
      simp only [Function.iterate_zero_apply, zero_add, Nat.cast_zero, zero_mul, map_zero,
        Function.iterate_one, map_sub, map_mul]; ring
    · have hiter1 : (derivative : ℝ[X] → ℝ[X])^[k + 1] (derivative s) = derivative^[k + 2] s :=
        (Function.iterate_succ_apply (derivative : ℝ[X] → ℝ[X]) (k + 1) _).symm
      have hiter0 : (derivative : ℝ[X] → ℝ[X])^[k] (derivative s) = derivative^[k + 1] s :=
        (Function.iterate_succ_apply (derivative : ℝ[X] → ℝ[X]) k _).symm
      have hiter2 : C (((k + 1) * k / 2 : ℕ) : ℝ) * -C 2 *
          derivative^[k + 1 - 2] (derivative s) =
          C (((k + 1) * k / 2 : ℕ) : ℝ) * -C 2 * derivative^[k] s := by
        rcases k with _ | k; · simp
        · rw [show k + 1 + 1 - 2 = k by omega,
            ← Function.iterate_succ_apply (derivative : ℝ[X] → ℝ[X]) k s]
      change derivative^[k + 1] (gkpSeq (fun _ ↦ v) (fun _ ↦ u) (n + 1)) = _
      rw [gkpSeq_succ]
      change derivative^[k + 1] ((1 - X ^ 2) * derivative s + (C v + C u * X) * s) = _
      rw [iterate_derivative_add, iterate_derivative_mul_of_natDegree_le_two hdeg1,
        iterate_derivative_mul_of_natDegree_le_two hdeg2]
      simp only [derivative_sub, derivative_add, derivative_neg, derivative_one, derivative_C,
        derivative_C_mul, derivative_X_pow, derivative_X, mul_one, mul_zero, zero_add, zero_sub,
        Nat.reduceSub, pow_one, Nat.add_sub_cancel, Nat.choose_two_right,
        Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      rw [hiter1, hiter0, hiter2]
      have hcast : (((k + 1) * k / 2 : ℕ) : ℝ) * 2 = ((k : ℝ) + 1) * (k : ℝ) := by
        have hcast' : ((((k + 1) * k / 2) * 2 : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 1)).two_dvd
        push_cast at hcast'; exact hcast'
      calc _ = (1 - X ^ 2) * derivative^[k + 2] s +
              (C v + C (u - 2 * ((k : ℝ) + 1)) * X) * derivative^[k + 1] s +
              (C (((k + 1) * k / 2 : ℕ) : ℝ) * -C 2 + C (((k + 1) * u))) *
                derivative^[k] s := by simp only [map_sub, map_mul, map_ofNat]; ring
        _ = _ := by
            congr 1; simp only [← map_neg, ← map_mul, ← map_add]
            refine congrArg (fun c : ℝ ↦ C c * derivative^[k] s) ?_
            calc (((k + 1) * k / 2 : ℕ) : ℝ) * -2 + ((k : ℝ) + 1) * u
                = -((((k + 1) * k / 2 : ℕ) : ℝ) * 2) + ((k : ℝ) + 1) * u := by ring
              _ = -(((k : ℝ) + 1) * (k : ℝ)) + ((k : ℝ) + 1) * u := by rw [hcast]
              _ = ((k : ℝ) + 1) * (u - (k : ℝ)) := by ring
  dsimp only [genSeriesPoly]; rw [hd_s]; let q : ℝ[X] := 1 - X ^ 2; rcases k with _ | k
  · simp [Nat.factorial_zero, Nat.factorial_one, Algebra.smul_def]; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_add,
      Algebra.smul_def, ← C_eq_algebraMap]
    have hsc1 : (((k + 1).factorial : ℝ)⁻¹) =
        (((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 + 1).factorial : ℝ)⁻¹) := by
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul]; field_simp; push_cast; ring
    have hsc3 : (((k + 1).factorial : ℝ)⁻¹) * (((k + 1 : ℕ) : ℝ) * (u - (k : ℝ))) =
        (u - (k : ℝ)) * ((k.factorial : ℝ)⁻¹) := by
      rw [Nat.factorial_succ]; push_cast; have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    have ht1 : C (((k + 1).factorial : ℝ)⁻¹) * (q ^ (k + 1) * (q * derivative^[k + 2] s)) =
        C (((k + 1 : ℕ) : ℝ) + 1) *
          (C (((k + 1 + 1).factorial : ℝ)⁻¹) * (q ^ (k + 2) * derivative^[k + 2] s)) := by
      rw [hsc1, map_mul, pow_succ q]; ring
    have ht3 : C (((k + 1).factorial : ℝ)⁻¹) *
          (q ^ (k + 1) * (C (((k + 1 : ℕ) : ℝ) * (u - (k : ℝ))) * derivative^[k] s)) =
        (C u - C (k : ℝ)) * q * (C ((k.factorial : ℝ)⁻¹) * (q ^ k * derivative^[k] s)) := by
      rw [mul_left_comm (C (((k + 1).factorial : ℝ)⁻¹)) (q ^ (k + 1)),
        ← mul_assoc (C (((k + 1).factorial : ℝ)⁻¹)),
        ← map_mul, hsc3, map_mul, map_sub, pow_succ q k]; ring
    dsimp only [s, q] at ht1 ht3 ⊢; rw [ht1, ht3]; ring

/-- Iterated `z`-derivative of `gkpGenFun v u x` at any `(x, z)` with `cosh z + x sinh z > 0`. -/
theorem iteratedDeriv_z_gkpGenFun_eq_sum {v u x z : ℝ}
    (hpos : 0 < Real.cosh z + x * Real.sinh z) (n : ℕ) :
    iteratedDeriv n (fun t ↦ gkpGenFun v u x t) z =
      ∑ k ∈ range (n + 1), (((k.factorial : ℝ)⁻¹) •
        ((1 - X ^ 2) ^ k * derivative^[k] (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n))).eval x *
        (Real.sinh z) ^ k * gkpGenFun v (u - (k : ℝ)) x z := by
  let g (m k : ℕ) (t : ℝ) : ℝ :=
    (genSeriesPoly v u m k).eval x * (Real.sinh t) ^ k * gkpGenFun v (u - (k : ℝ)) x t
  change iteratedDeriv n (fun t ↦ gkpGenFun v u x t) z = ∑ k ∈ range (n + 1), g n k z
  induction n generalizing z with
  | zero => simp [g, genSeriesPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hnhds : Filter.Eventually (fun t ↦ 0 < Real.cosh t + x * Real.sinh t) (𝓝 z) :=
      (isOpen_lt continuous_const
        (Real.continuous_cosh.add (continuous_const.mul Real.continuous_sinh))).mem_nhds hpos
    have hsum_der : HasDerivAt (fun t ↦ ∑ k ∈ range (n + 1), g n k t)
        (∑ k ∈ range (n + 1), (genSeriesPoly v u n k).eval x *
          ((k : ℝ) * (Real.sinh z) ^ (k - 1) * gkpGenFun v (u - ((k - 1 : ℕ) : ℝ)) x z +
            (v + (u - 2 * (k : ℝ)) * x) * (Real.sinh z) ^ k * gkpGenFun v (u - (k : ℝ)) x z +
            (u - (k : ℝ)) * (1 - x ^ 2) * (Real.sinh z) ^ (k + 1) *
              gkpGenFun v (u - ((k + 1 : ℕ) : ℝ)) x z)) z := by
      exact HasDerivAt.fun_sum (u := range (n + 1)) fun k _ ↦
        HasDerivAt.congr_of_eventuallyEq
          ((hasDerivAt_sinh_pow_mul_gkpGenFun (v := v) (u := u) hpos k).const_mul
            ((genSeriesPoly v u n k).eval x))
          (Filter.Eventually.of_forall fun t ↦ by dsimp only [g]; ring)
    have heq : Filter.EventuallyEq (𝓝 z) (fun t ↦ iteratedDeriv n (fun s ↦ gkpGenFun v u x s) t)
        (fun t ↦ ∑ k ∈ range (n + 1), g n k t) := hnhds.mono fun _ ht ↦ ih ht
    rw [heq.deriv_eq, hsum_der.deriv]
    let c (k : ℕ) : ℝ := (genSeriesPoly v u n k).eval x
    let S (k : ℕ) : ℝ := (Real.sinh z) ^ k * gkpGenFun v (u - (k : ℝ)) x z
    have hdeg_n : ∀ k > n, c k = 0 := fun k hk ↦ by
      dsimp only [c, genSeriesPoly]; rw [gkpSeq_eq_gkpPoly, iterate_derivative_eq_zero
        ((natDegree_gkpPoly_le (-1) 0 1 (fun _ ↦ v) (fun _ ↦ u) n).trans_lt hk),
        mul_zero, smul_zero, eval_zero]
    have hsplit : ∀ k ∈ range (n + 1), c k *
          ((k : ℝ) * (Real.sinh z) ^ (k - 1) * gkpGenFun v (u - ((k - 1 : ℕ) : ℝ)) x z +
            (v + (u - 2 * (k : ℝ)) * x) * (Real.sinh z) ^ k * gkpGenFun v (u - (k : ℝ)) x z +
            (u - (k : ℝ)) * (1 - x ^ 2) * (Real.sinh z) ^ (k + 1) *
              gkpGenFun v (u - ((k + 1 : ℕ) : ℝ)) x z) =
        ((k : ℝ) * c k * S (k - 1)) + ((v + (u - 2 * (k : ℝ)) * x) * c k * S k) +
          ((u - (k : ℝ)) * (1 - x ^ 2) * c k * S (k + 1)) := fun k _ ↦ by dsimp only [c, S]; ring
    have hsum_down : ∑ k ∈ range (n + 1), (k : ℝ) * c k * S (k - 1) =
        ∑ k ∈ range (n + 2), ((k : ℝ) + 1) * c (k + 1) * S k := by
      rw [sum_range_succ', sum_range_succ _ (n + 1), sum_range_succ _ n]
      simp only [Nat.cast_zero, zero_mul, hdeg_n (n + 2) (by omega), hdeg_n (n + 1) (by omega),
        mul_zero, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hsum_mid : ∑ k ∈ range (n + 1), (v + (u - 2 * (k : ℝ)) * x) * c k * S k =
        ∑ k ∈ range (n + 2), (v + (u - 2 * (k : ℝ)) * x) * c k * S k := by
      rw [sum_range_succ _ (n + 1), hdeg_n (n + 1) (Nat.lt_succ_self n)]; simp
    have hsum_up : ∑ k ∈ range (n + 1), (u - (k : ℝ)) * (1 - x ^ 2) * c k * S (k + 1) =
        ∑ k ∈ range (n + 2),
          (if k = 0 then 0 else (u - ((k - 1 : ℕ) : ℝ)) * (1 - x ^ 2) * c (k - 1)) * S k := by
      rw [sum_range_succ' _ (n + 1)]; simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsum_down, hsum_mid, hsum_up, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [g, c, S]; rw [genSeriesPoly_succ]
    rcases k with _ | k
    · simp; ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_add, eval_mul, eval_sub,
        eval_C, eval_one, eval_pow, eval_X]; ring

/-- At `z = 0`, the `n`-th derivative of `z ↦ G_{v, u}(x, z)` recovers `s_n^{v, u}(x)`:
`(∂_z^n G_{v, u})(x, 0) = s_n^{v, u}(x)`. -/
theorem iteratedDeriv_z_gkpGenFun_zero (v u x : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t ↦ gkpGenFun v u x t) 0 =
      (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n).eval x := by
  rw [iteratedDeriv_z_gkpGenFun_eq_sum (by simp) n, sum_range_succ']; simp [gkpGenFun_def]

/-- Local generating-function power-series expansion (Section 5, `GKP-pol-para-arxiv.tex:988`):
for any `v, u, x : ℝ`, there exists `δ > 0` such that for all `|z| < δ`,
`∑_{n=0}^∞ (s_n^{v, u}(x) / n!) z^n = (cosh z + x sinh z)^u exp(v z)`. -/
theorem hasSum_gkpGenFun (v u x : ℝ) :
    ∃ δ > 0, ∀ z : ℝ, |z| < δ →
      HasSum
        (fun n : ℕ ↦ (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n).eval x / (n.factorial : ℝ) * z ^ n)
        (gkpGenFun v u x z) := by
  let f : ℝ → ℝ := fun t ↦
    Real.exp (Real.log (Real.cosh t + x * Real.sinh t) * u) * Real.exp (v * t)
  have hnhds : Filter.Eventually (fun t ↦ 0 < Real.cosh t + x * Real.sinh t) (𝓝 (0 : ℝ)) :=
    (isOpen_lt continuous_const
      (Real.continuous_cosh.add (continuous_const.mul Real.continuous_sinh))).mem_nhds
      (by simp : (0 : ℝ) < Real.cosh 0 + x * Real.sinh 0)
  have hfev : (fun t ↦ gkpGenFun v u x t) =ᶠ[𝓝 (0 : ℝ)] f :=
    hnhds.mono fun t ht ↦ by simp only [gkpGenFun_def, f, Real.rpow_def_of_pos ht]
  have harg : AnalyticAt ℝ (fun t ↦ Real.cosh t + x * Real.sinh t) 0 :=
    Real.analyticAt_cosh.add (analyticAt_const.mul Real.analyticAt_sinh)
  have hlog : AnalyticAt ℝ (fun t ↦ Real.log (Real.cosh t + x * Real.sinh t)) 0 :=
    (analyticAt_log (by simp : (0 : ℝ) < Real.cosh 0 + x * Real.sinh 0)).comp
      (f := fun t ↦ Real.cosh t + x * Real.sinh t) harg
  have hf_an : AnalyticAt ℝ f 0 :=
    (analyticAt_rexp.comp (f := fun t ↦ Real.log (Real.cosh t + x * Real.sinh t) * u)
      (hlog.mul analyticAt_const)).mul
      (analyticAt_rexp.comp (f := fun t ↦ v * t) (analyticAt_const.mul analyticAt_id))
  have hg_an : AnalyticAt ℝ (fun t ↦ gkpGenFun v u x t) 0 := hf_an.congr hfev.symm
  obtain ⟨r, hr⟩ := hg_an.hasFPowerSeriesAt
  obtain ⟨δ, _, h0δ, hδr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr.r_pos
  have hδ : 0 < δ := ENNReal.ofReal_pos.mp h0δ
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hmem : z ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hz) hδr
  have hs := hr.hasSum_sub hmem
  refine hs.congr_fun fun n ↦ ?_
  rw [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    iteratedDeriv_z_gkpGenFun_zero]

end GeneratingFunctionAndPDE

end Papers.arxiv_2607_06578
