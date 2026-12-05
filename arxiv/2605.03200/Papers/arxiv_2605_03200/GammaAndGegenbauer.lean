module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Vitaly
   Khamitov, Alexander Stokolos, "Analytic summation of series involving higher-order
   derivatives of Chebyshev polynomials of the second kind and their applications to convolved
   linear recurrent sequences", arXiv:2605.03200, https://arxiv.org/abs/2605.03200. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2605_03200.Defs
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gegenbauer Bridge, Chebyshev Composition, and Alternating Gamma Series

This module establishes three groups of identities from `arXiv:2605.03200` under standard Lean
axioms:

1. **Gegenbauer polynomial bridge**: identifies the scaled Chebyshev derivative
   `chebyshevUDerivScaled N s z = U_{N + s - 1}^{(s)}(z) / (2^s s!)` with the canonical
   Gegenbauer polynomial `Polynomial.gegenbauerPoly ℂ (s + 1) (N - 1)`.
2. **Chebyshev composition identity**: proves the polynomial identity
   `U_{M - 1}(T_N(X)) * U_{N - 1}(X) = U_{N M - 1}(X)` over any commutative ring `R`.
3. **Alternating and non-alternating Gamma series**: proves the binomial-Gamma bridge, the
   generating function on the open unit disc `‖u‖ < 1`, the boundary value at `u = I`, the
   radial Abel limit for all `z ∈ ℂ \ ℤ_{≤ 0}`, absolute convergence (`HasSum`) of both the
   repaired alternating series and the non-alternating series for `z.re < 0`, conditional
   convergence of partial sums of the alternating series for `z.re < 1`, and uniqueness of the
   analytic continuation on `ℂ \ ℤ_{≤ 0}`.

## Main declarations

- `Papers.arxiv_2605_03200.chebyshevUDerivScaled_eq_gegenbauerPoly`
- `Papers.arxiv_2605_03200.gegenbauerPoly_one_eval`
- `Papers.arxiv_2605_03200.chebyshevU_comp_chebyshevT_mul_chebyshevU`
- `Papers.arxiv_2605_03200.chebyshevU_eval_chebyshevT_mul_chebyshevU`
- `Papers.arxiv_2605_03200.choose_add_two_mul_eq_gamma`
- `Papers.arxiv_2605_03200.ring_choose_neg_eq_gamma`
- `Papers.arxiv_2605_03200.hasSum_gamma_div_mul_pow`
- `Papers.arxiv_2605_03200.one_sub_I_cpow_sub_one_add_I_cpow_div`
- `Papers.arxiv_2605_03200.tendsto_gamma_alternating_abel`
- `Papers.arxiv_2605_03200.hasSum_gamma_alternating`
- `Papers.arxiv_2605_03200.hasSum_gamma_non_alternating`
- `Papers.arxiv_2605_03200.tendsto_sum_gamma_alternating`
- `Papers.arxiv_2605_03200.analyticOnNhd_gamma_alternating_rhs`
- `Papers.arxiv_2605_03200.eqOn_of_analytic_eq_gamma_alternating`
- `Papers.arxiv_2605_03200.tendsto_gamma_alternating_rhs_zero`

## Source correspondence

- `main.tex` (arXiv:2605.03200): Section 3.2 (repaired
  `\label{eq15}`, lines 525–529) and Section 4 (Gegenbauer bridge at line 535 and Chebyshev
  composition identity at line 574).

## Formalization Notes

Equation (15) (`\label{eq15}`, `main.tex:527`) omits the alternating factor `(-1)^σ` on the
left-hand side. This module proves the repaired alternating Gamma series (together with the
exact non-alternating sum for `Re(z) < 0`); see `README.md#formalization-notes` and
`Papers/arxiv_2605_03200/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2605_03200

open Polynomial Polynomial.Chebyshev Filter Topology

/-! ### Gegenbauer polynomial bridge -/

private lemma ascPochhammer_eval_one (s : ℕ) :
    (ascPochhammer ℂ s).eval (1 : ℂ) = (s.factorial : ℂ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih, Nat.factorial_succ]
    push_cast
    ring

/-- The scaled `s`-th derivative `U_{N + s - 1}^{(s)}(z) / (2^s s!)` coincides with the
Gegenbauer polynomial `C_{N - 1}^{(s + 1)}(z)` for all `N ≥ 1`, `s : ℕ`, and `z : ℂ`. -/
theorem chebyshevUDerivScaled_eq_gegenbauerPoly {N : ℕ} (hN : 1 ≤ N) (s : ℕ) (z : ℂ) :
    chebyshevUDerivScaled N s z = (Polynomial.gegenbauerPoly ℂ ((s : ℂ) + 1) (N - 1)).eval z := by
  rw [chebyshevUDerivScaled_def]
  have hint : (N : ℤ) + (s : ℤ) - 1 = ((N - 1 + s : ℕ) : ℤ) := by omega
  rw [hint, ← Polynomial.gegenbauerPoly_one_eq_chebyshevU (K := ℂ)]
  rw [Polynomial.iterate_derivative_gegenbauerPoly (K := ℂ) (1 : ℂ) (n := N - 1 + s) (r := s)
    (Nat.le_add_left s (N - 1))]
  have hsub : N - 1 + s - s = N - 1 := by omega
  have hlam : (1 : ℂ) + (s : ℂ) = (s : ℂ) + 1 := add_comm 1 (s : ℂ)
  rw [hsub, hlam, Polynomial.eval_mul, Polynomial.eval_C, ascPochhammer_eval_one]
  have hdenom : (2 : ℂ) ^ s * (s.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero s two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))
  exact mul_div_cancel_left₀ _ hdenom

/-- Indexed at `N + 1`, `chebyshevUDerivScaled (N + 1) s z` equals the Gegenbauer polynomial
`C_N^{(s + 1)}(z)` for all `N, s : ℕ` and `z : ℂ`. -/
theorem chebyshevUDerivScaled_succ_eq_gegenbauerPoly (N s : ℕ) (z : ℂ) :
    chebyshevUDerivScaled (N + 1) s z =
      (Polynomial.gegenbauerPoly ℂ ((s : ℂ) + 1) N).eval z :=
  chebyshevUDerivScaled_eq_gegenbauerPoly (Nat.succ_pos N) s z

/-- Evaluation of the Gegenbauer polynomial with parameter `1` reproduces the Chebyshev
polynomial of the second kind `U_N(z)`. -/
theorem gegenbauerPoly_one_eval (N : ℕ) (z : ℂ) :
    (Polynomial.gegenbauerPoly ℂ 1 N).eval z = (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval z := by
  rw [Polynomial.gegenbauerPoly_one_eq_chebyshevU]

/-! ### Chebyshev composition identity -/

/-- Product-to-sum identity `2 T_k U_m = U_{m + k} + U_{m - k}` over any commutative ring `R`. -/
theorem two_mul_chebyshevT_mul_chebyshevU (R : Type*) [CommRing R] (m k : ℤ) :
    2 * Polynomial.Chebyshev.T R k * Polynomial.Chebyshev.U R m =
      Polynomial.Chebyshev.U R (m + k) + Polynomial.Chebyshev.U R (m - k) := by
  induction k using Polynomial.Chebyshev.induct with
  | zero => simp [two_mul]
  | one =>
    rw [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_add_one]
    ring
  | add_two k ih1 ih2 =>
    have h₁ := Polynomial.Chebyshev.U_add_two R (m + k)
    have h₂ := Polynomial.Chebyshev.U_sub_two R (m - k)
    have h₃ := Polynomial.Chebyshev.T_add_two R k
    have ha : m + k + 2 = m + (k + 2) := by omega
    have hb : m + k + 1 = m + (k + 1) := by omega
    have hc : m - k - 2 = m - (k + 2) := by omega
    have hd : m - k - 1 = m - (k + 1) := by omega
    rw [ha, hb] at h₁
    rw [hc, hd] at h₂
    linear_combination (norm := ring_nf)
      2 * Polynomial.Chebyshev.U R m * h₃ - h₂ - h₁ - ih2 + 2 * (Polynomial.X : R[X]) * ih1
  | neg_add_one k ih1 ih2 =>
    have h₁ := Polynomial.Chebyshev.U_add_two R (m + (-(k : ℤ) - 1))
    have h₂ := Polynomial.Chebyshev.U_sub_two R (m - (-(k : ℤ) - 1))
    have h₃ := Polynomial.Chebyshev.T_add_two R (-(k : ℤ) - 1)
    have ha : m + (-(k : ℤ) - 1) + 2 = m + (-(k : ℤ) + 1) := by omega
    have hb : m + (-(k : ℤ) - 1) + 1 = m + -(k : ℤ) := by omega
    have hc : m - (-(k : ℤ) - 1) - 2 = m - (-(k : ℤ) + 1) := by omega
    have hd : m - (-(k : ℤ) - 1) - 1 = m - -(k : ℤ) := by omega
    have he : -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 := by omega
    have hf : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
    rw [ha, hb] at h₁
    rw [hc, hd] at h₂
    rw [he, hf] at h₃
    linear_combination (norm := ring_nf)
      2 * Polynomial.Chebyshev.U R m * h₃ - h₂ - h₁ - ih2 + 2 * (Polynomial.X : R[X]) * ih1

/-- Integer-indexed Chebyshev composition identity
`U_{m - 1}(T_n(X)) * U_{n - 1}(X) = U_{n m - 1}(X)` over any commutative ring `R`. -/
theorem chebyshevU_comp_chebyshevT_mul_chebyshevU_int (R : Type*) [CommRing R] (m n : ℤ) :
    (Polynomial.Chebyshev.U R (m - 1)).comp (Polynomial.Chebyshev.T R n) *
        Polynomial.Chebyshev.U R (n - 1) =
      Polynomial.Chebyshev.U R (n * m - 1) := by
  induction m using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two m ih1 ih2 =>
    have h₁ := two_mul_chebyshevT_mul_chebyshevU R (n * ((m : ℤ) + 1) - 1) n
    have ha : n * ((m : ℤ) + 1) - 1 + n = n * ((m : ℤ) + 2) - 1 := by ring
    have hb : n * ((m : ℤ) + 1) - 1 - n = n * (m : ℤ) - 1 := by ring
    rw [ha, hb] at h₁
    have h₂ := congr(Polynomial.comp $(Polynomial.Chebyshev.U_add_two R ((m : ℤ) - 1))
      (Polynomial.Chebyshev.T R n))
    have hc : (m : ℤ) - 1 + 2 = (m : ℤ) + 2 - 1 := by omega
    have hd : (m : ℤ) - 1 + 1 = (m : ℤ) + 1 - 1 := by omega
    rw [hc, hd] at h₂
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
      Polynomial.X_comp, Nat.cast_ofNat] at h₂
    linear_combination (norm := ring_nf)
      Polynomial.Chebyshev.U R (n - 1) * h₂ + 2 * Polynomial.Chebyshev.T R n * ih1 - ih2 + h₁
  | neg_add_one m ih1 ih2 =>
    have h₁ := two_mul_chebyshevT_mul_chebyshevU R (n * (-(m : ℤ)) - 1) n
    have ha : n * (-(m : ℤ)) - 1 + n = n * (-(m : ℤ) + 1) - 1 := by ring
    have hb : n * (-(m : ℤ)) - 1 - n = n * (-(m : ℤ) - 1) - 1 := by ring
    rw [ha, hb] at h₁
    have h₂ := congr(Polynomial.comp $(Polynomial.Chebyshev.U_add_two R (-(m : ℤ) - 2))
      (Polynomial.Chebyshev.T R n))
    have hc : -(m : ℤ) - 2 + 2 = -(m : ℤ) + 1 - 1 := by omega
    have hd : -(m : ℤ) - 2 + 1 = -(m : ℤ) - 1 := by omega
    have he : -(m : ℤ) - 2 = -(m : ℤ) - 1 - 1 := by omega
    rw [hc, hd, he] at h₂
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
      Polynomial.X_comp, Nat.cast_ofNat] at h₂
    linear_combination (norm := ring_nf)
      Polynomial.Chebyshev.U R (n - 1) * h₂ + 2 * Polynomial.Chebyshev.T R n * ih1 - ih2 + h₁

/-- Chebyshev polynomial composition identity
`U_{M - 1}(T_N(X)) * U_{N - 1}(X) = U_{N M - 1}(X)` in `R[X]` over any commutative ring `R`. -/
theorem chebyshevU_comp_chebyshevT_mul_chebyshevU (R : Type*) [CommRing R] (M N : ℕ) :
    (Polynomial.Chebyshev.U R ((M : ℤ) - 1)).comp (Polynomial.Chebyshev.T R (N : ℤ)) *
        Polynomial.Chebyshev.U R ((N : ℤ) - 1) =
      Polynomial.Chebyshev.U R (((N * M : ℕ) : ℤ) - 1) := by
  simpa [Nat.cast_mul] using chebyshevU_comp_chebyshevT_mul_chebyshevU_int R (M : ℤ) (N : ℤ)

/-- Evaluated Chebyshev composition identity
`U_{M - 1}(T_N(x)) * U_{N - 1}(x) = U_{N M - 1}(x)` at any `x : R`. -/
theorem chebyshevU_eval_chebyshevT_mul_chebyshevU (R : Type*) [CommRing R] (M N : ℕ) (x : R) :
    (Polynomial.Chebyshev.U R ((M : ℤ) - 1)).eval ((Polynomial.Chebyshev.T R (N : ℤ)).eval x) *
        (Polynomial.Chebyshev.U R ((N : ℤ) - 1)).eval x =
      (Polynomial.Chebyshev.U R (((N * M : ℕ) : ℤ) - 1)).eval x := by
  have h := congrArg (Polynomial.eval x) (chebyshevU_comp_chebyshevT_mul_chebyshevU R M N)
  simpa [Polynomial.eval_mul, Polynomial.eval_comp] using h

/-! ### Binomial-Gamma bridge -/

/-- Evaluation of `Complex.Gamma (2 + 2 * σ)` as the odd factorial `(2 * σ + 1)!`. -/
theorem gamma_two_add_two_mul (σ : ℕ) :
    Complex.Gamma (2 + 2 * (σ : ℂ)) = ((2 * σ + 1).factorial : ℂ) := by
  have h : (2 : ℂ) + 2 * (σ : ℂ) = (((2 * σ + 1 : ℕ) : ℂ) + 1) := by
    push_cast
    ring
  rw [h, Complex.Gamma_nat_eq_factorial]

/-- Binomial-Gamma identity
`C(N + 2σ, N - 1) = Γ(N + 2σ + 1) / (Γ(N) Γ(2 + 2σ))` for all `N ≥ 1` and `σ : ℕ`. -/
theorem choose_add_two_mul_eq_gamma {N : ℕ} (hN : 1 ≤ N) (σ : ℕ) :
    (((N + 2 * σ).choose (N - 1) : ℕ) : ℂ) =
      Complex.Gamma ((N : ℂ) + 2 * σ + 1) /
        (Complex.Gamma (N : ℂ) * Complex.Gamma (2 + 2 * (σ : ℂ))) := by
  have hnum : Complex.Gamma ((N : ℂ) + 2 * σ + 1) = ((N + 2 * σ).factorial : ℂ) := by
    have h : (N : ℂ) + 2 * (σ : ℂ) + 1 = (((N + 2 * σ : ℕ) : ℂ) + 1) := by
      push_cast
      ring
    rw [h, Complex.Gamma_nat_eq_factorial]
  have hN' : Complex.Gamma (N : ℂ) = ((N - 1).factorial : ℂ) := by
    have h : (N : ℂ) = (((N - 1 : ℕ) : ℂ) + 1) := by
      have : N = N - 1 + 1 := by omega
      exact_mod_cast this
    rw [h, Complex.Gamma_nat_eq_factorial]
  rw [hnum, hN', gamma_two_add_two_mul]
  have hle : N - 1 ≤ N + 2 * σ := by omega
  have hsub : N + 2 * σ - (N - 1) = 2 * σ + 1 := by omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hfac
  have hden : ((N - 1).factorial : ℂ) * ((2 * σ + 1).factorial : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hden]
  have hcast :
      (((N + 2 * σ).choose (N - 1) * (N - 1).factorial * (2 * σ + 1).factorial : ℕ) : ℂ) =
        ((N + 2 * σ).factorial : ℂ) := by
    exact_mod_cast hfac
  simpa [Nat.cast_mul, mul_assoc] using hcast

/-- Generalized binomial coefficient at `-z` expressed via the complex Gamma function:
`Ring.choose (-z) m = (-1)^m Γ(z + m) / (Γ(z) m!)` for `z ∉ ℤ_{≤ 0}`. -/
theorem ring_choose_neg_eq_gamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) (m : ℕ) :
    Ring.choose (-z) m =
      (-1 : ℂ) ^ m * Complex.Gamma (z + m) / (Complex.Gamma z * (m.factorial : ℂ)) := by
  have hpoch : ∀ k : ℕ,
      (descPochhammer ℤ k).smeval (-z) * Complex.Gamma z =
        (-1 : ℂ) ^ k * Complex.Gamma (z + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero]
      have hne : z + (k : ℂ) ≠ 0 := by
        intro h
        exact hz k (by linear_combination h)
      have hgam : Complex.Gamma (z + ((k + 1 : ℕ) : ℂ)) =
          (z + (k : ℂ)) * Complex.Gamma (z + (k : ℂ)) := by
        have h : z + ((k + 1 : ℕ) : ℂ) = (z + (k : ℂ)) + 1 := by
          push_cast
          ring
        rw [h, Complex.Gamma_add_one _ hne]
      rw [hgam, mul_right_comm, ih, pow_succ]
      ring
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Ring.choose_eq_smul, smul_eq_mul, eq_div_iff (mul_ne_zero hG hfac)]
  have hm := hpoch m
  calc
    (m.factorial : ℂ)⁻¹ * (descPochhammer ℤ m).smeval (-z) *
        (Complex.Gamma z * (m.factorial : ℂ))
        = (m.factorial : ℂ)⁻¹ * (m.factorial : ℂ) *
            ((descPochhammer ℤ m).smeval (-z) * Complex.Gamma z) := by ring
    _ = 1 * ((-1 : ℂ) ^ m * Complex.Gamma (z + m)) := by rw [inv_mul_cancel₀ hfac, hm]
    _ = (-1 : ℂ) ^ m * Complex.Gamma (z + m) := one_mul _

/-! ### Generating function on the open unit disc -/

/-- Power-series generating function for the odd-indexed Gamma quotients on the punctured open
unit disc `0 < ‖u‖ < 1`, valid for every `z ∈ ℂ \ ℤ_{≤ 0}`. -/
theorem hasSum_gamma_div_mul_pow {z u : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ))
    (hu0 : u ≠ 0) (hu : ‖u‖ < 1) :
    HasSum
      (fun σ : ℕ ↦
        Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ)) * u ^ (2 * σ))
      (Complex.Gamma z * (((1 - u) ^ (-z) - (1 + u) ^ (-z)) / (2 * u))) := by
  have hneg : ‖-u‖ < 1 := by simpa using hu
  have h1 : HasSum (fun m : ℕ ↦ Ring.choose (-z) m * (-u) ^ m) ((1 - u) ^ (-z)) := by
    simpa [sub_eq_add_neg] using Complex.hasSum_choose_mul_pow (-z) hneg
  have h2 : HasSum (fun m : ℕ ↦ Ring.choose (-z) m * u ^ m) ((1 + u) ^ (-z)) :=
    Complex.hasSum_choose_mul_pow (-z) hu
  have hsub := h1.sub h2
  have hscaled := hsub.mul_left (Complex.Gamma z / (2 * u))
  have htarget :
      Complex.Gamma z / (2 * u) * ((1 - u) ^ (-z) - (1 + u) ^ (-z)) =
        Complex.Gamma z * (((1 - u) ^ (-z) - (1 + u) ^ (-z)) / (2 * u)) := by ring
  rw [htarget] at hscaled
  have hinj : Function.Injective (fun σ : ℕ ↦ 2 * σ + 1) := by
    intro a b h
    dsimp only at h
    omega
  have hzero : ∀ m ∉ Set.range (fun σ : ℕ ↦ 2 * σ + 1),
      Complex.Gamma z / (2 * u) *
        (Ring.choose (-z) m * (-u) ^ m - Ring.choose (-z) m * u ^ m) = 0 := by
    intro m hm
    have heven : Even m := by
      rcases Nat.even_or_odd m with h | ⟨k, hk⟩
      · exact h
      · exfalso
        exact hm ⟨k, by dsimp only; omega⟩
    rw [heven.neg_pow, sub_self, mul_zero]
  have hodd := (hinj.hasSum_iff hzero).mpr hscaled
  refine hodd.congr_fun fun σ ↦ ?_
  dsimp only [Function.comp_apply]
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  have hodd_pow : (-u) ^ (2 * σ + 1) = -(u ^ (2 * σ + 1)) := (odd_two_mul_add_one σ).neg_pow u
  have hodd_one : (-1 : ℂ) ^ (2 * σ + 1) = -1 := by
    simpa using (odd_two_mul_add_one σ).neg_one_pow (α := ℂ)
  rw [hodd_pow, ring_choose_neg_eq_gamma hz (2 * σ + 1), hodd_one, gamma_two_add_two_mul]
  have harg : z + ((2 * σ + 1 : ℕ) : ℂ) = z + 2 * (σ : ℂ) + 1 := by
    push_cast
    ring
  rw [harg, pow_succ]
  have hfac : ((2 * σ + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hG, hu0, hfac]
  ring

/-! ### Boundary value at `u = I` and radial Abel limit -/

private lemma complex_log_one_add_I :
    Complex.log (1 + Complex.I) =
      (Real.log (Real.sqrt 2) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by
  have hexp :
      Complex.exp ((Real.log (Real.sqrt 2) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        1 + Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (Real.sqrt_pos.mpr zero_lt_two),
      mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
      norm_num
    push_cast
    linear_combination (norm := ring_nf) (1 / 2 + Complex.I / 2) * hsq
  have him : ((Real.log (Real.sqrt 2) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ)).im =
      Real.pi / 4 := by simp
  rw [← hexp, Complex.log_exp] <;> linarith [Real.pi_pos]

private lemma complex_log_one_sub_I :
    Complex.log (1 - Complex.I) =
      (Real.log (Real.sqrt 2) : ℂ) - Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by
  have hexp :
      Complex.exp ((Real.log (Real.sqrt 2) : ℂ) - Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        1 - Complex.I := by
    rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (Real.sqrt_pos.mpr zero_lt_two),
      show -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
      norm_num
    push_cast
    linear_combination (norm := ring_nf) (1 / 2 - Complex.I / 2) * hsq
  have him : ((Real.log (Real.sqrt 2) : ℂ) - Complex.I * ((Real.pi / 4 : ℝ) : ℂ)).im =
      -(Real.pi / 4) := by simp
  rw [← hexp, Complex.log_exp] <;> linarith [Real.pi_pos]

/-- Exact trigonometric evaluation of the boundary generating expression at `u = I`:
`((1 - I)^(-z) - (1 + I)^(-z)) / (2 I) = 2^(-z / 2) sin(z π / 4)`. -/
theorem one_sub_I_cpow_sub_one_add_I_cpow_div (z : ℂ) :
    ((1 - Complex.I) ^ (-z) - (1 + Complex.I) ^ (-z)) / (2 * Complex.I) =
      (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4) := by
  have h1 : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have h2 : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    simp
  have hsqrt : (Real.log (Real.sqrt 2) : ℂ) = Complex.log (2 : ℂ) / 2 := by
    rw [hlog2, Real.log_sqrt zero_le_two]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
    Complex.cpow_def_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0),
    complex_log_one_sub_I, complex_log_one_add_I, hsqrt]
  have he1 :
      (Complex.log 2 / 2 - Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * (-z) =
        Complex.log 2 * (-z / 2) + z * (Real.pi : ℂ) / 4 * Complex.I := by
    push_cast
    ring
  have he2 :
      (Complex.log 2 / 2 + Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * (-z) =
        Complex.log 2 * (-z / 2) + -(z * (Real.pi : ℂ) / 4 * Complex.I) := by
    push_cast
    ring
  rw [he1, he2, Complex.exp_add, Complex.exp_add, Complex.sin]
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [div_eq_iff hI]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Radial Abel limit of the alternating Gamma series as `r → 1⁻`, holding for every
`z ∈ ℂ \ ℤ_{≤ 0}`. -/
theorem tendsto_gamma_alternating_abel {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    Filter.Tendsto
      (fun r : ℝ ↦
        ∑' σ : ℕ,
          (-1 : ℂ) ^ σ *
            (Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))) *
            (r : ℂ) ^ (2 * σ))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4))) := by
  let F : ℝ → ℂ := fun r ↦
    Complex.Gamma z *
      (((1 - (r : ℂ) * Complex.I) ^ (-z) - (1 + (r : ℂ) * Complex.I) ^ (-z)) /
        (2 * ((r : ℂ) * Complex.I)))
  have hev : (fun r : ℝ ↦
      ∑' σ : ℕ,
        (-1 : ℂ) ^ σ *
          (Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))) *
          (r : ℂ) ^ (2 * σ)) =ᶠ[nhdsWithin 1 (Set.Iio 1)] F := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr0 : (r : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') Complex.I_ne_zero
    have hr1 : ‖(r : ℂ) * Complex.I‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hsum := hasSum_gamma_div_mul_pow hz hr0 hr1
    dsimp only [F]
    rw [← hsum.tsum_eq]
    refine tsum_congr fun σ ↦ ?_
    have hpow : ((r : ℂ) * Complex.I) ^ (2 * σ) = (-1 : ℂ) ^ σ * (r : ℂ) ^ (2 * σ) := by
      rw [mul_pow, pow_mul Complex.I 2 σ, Complex.I_sq, mul_comm]
    rw [hpow]
    ring
  have hcont : ContinuousAt F 1 := by
    have hsub : ContinuousAt (fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * Complex.I) 1 :=
      continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hadd : ContinuousAt (fun r : ℝ ↦ (1 : ℂ) + (r : ℂ) * Complex.I) 1 :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hden : ContinuousAt (fun r : ℝ ↦ (2 : ℂ) * ((r : ℂ) * Complex.I)) 1 :=
      continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hslit1 : (1 : ℂ) - (1 : ℝ) * Complex.I ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp
    have hslit2 : (1 : ℂ) + (1 : ℝ) * Complex.I ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp
    have hden_ne : (2 : ℂ) * ((1 : ℝ) * Complex.I) ≠ 0 := by
      simp [Complex.I_ne_zero]
    have hp1 : ContinuousAt (fun r : ℝ ↦ ((1 : ℂ) - (r : ℂ) * Complex.I) ^ (-z)) 1 :=
      ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-z))
        (f := fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * Complex.I)
        (continuousAt_cpow_const hslit1) hsub
    have hp2 : ContinuousAt (fun r : ℝ ↦ ((1 : ℂ) + (r : ℂ) * Complex.I) ^ (-z)) 1 :=
      ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-z))
        (f := fun r : ℝ ↦ (1 : ℂ) + (r : ℂ) * Complex.I)
        (continuousAt_cpow_const hslit2) hadd
    exact continuousAt_const.mul ((hp1.sub hp2).div hden hden_ne)
  have hval : F 1 = Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4) := by
    simp only [F, Complex.ofReal_one, one_mul, one_sub_I_cpow_sub_one_add_I_cpow_div, mul_assoc]
  rw [← hval]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-! ### Unified asymptotic bound and absolute convergence for `z.re < 0` -/

private lemma one_sub_div_le_rpow_div {p : ℝ} (hp : 0 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    1 - p / (m : ℝ) ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ p := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : ((m : ℝ) + 1) / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    have heq : ((m : ℝ) + 1) / (m : ℝ) = 1 / (m : ℝ) + 1 := by field_simp; ring
    rw [heq]
    exact Real.add_one_le_exp (1 / (m : ℝ))
  have h2 : (((m : ℝ) + 1) / (m : ℝ)) ^ p ≤ Real.exp (p / (m : ℝ)) := by
    calc
      (((m : ℝ) + 1) / (m : ℝ)) ^ p ≤ (Real.exp (1 / (m : ℝ))) ^ p :=
        Real.rpow_le_rpow (by positivity) h1 hp
      _ = Real.exp (1 / (m : ℝ) * p) := (Real.exp_mul _ _).symm
      _ = Real.exp (p / (m : ℝ)) := by ring_nf
  have h3 : Real.exp (-(p / (m : ℝ))) ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ p := by
    have hmul_lhs : (((m : ℝ) + 1) / (m : ℝ)) ^ p * ((m : ℝ) / ((m : ℝ) + 1)) ^ p = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have : ((m : ℝ) + 1) / (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) = 1 := by field_simp
      rw [this, Real.one_rpow]
    have hmul_rhs : Real.exp (p / (m : ℝ)) * Real.exp (-(p / (m : ℝ))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos1 : 0 < (((m : ℝ) + 1) / (m : ℝ)) ^ p := Real.rpow_pos_of_pos (by positivity) p
    have hpos2 : 0 < Real.exp (p / (m : ℝ)) := Real.exp_pos _
    have hinv := inv_anti₀ hpos1 h2
    have hi1 : ((((m : ℝ) + 1) / (m : ℝ)) ^ p)⁻¹ = ((m : ℝ) / ((m : ℝ) + 1)) ^ p :=
      inv_eq_of_mul_eq_one_right hmul_lhs
    have hi2 : (Real.exp (p / (m : ℝ)))⁻¹ = Real.exp (-(p / (m : ℝ))) :=
      inv_eq_of_mul_eq_one_right hmul_rhs
    rwa [hi1, hi2] at hinv
  have h4 : 1 - p / (m : ℝ) ≤ Real.exp (-(p / (m : ℝ))) := by
    have := Real.add_one_le_exp (-(p / (m : ℝ)))
    linarith
  exact le_trans h4 h3

private lemma gamma_div_factorial_bound {z : ℂ} {p : ℝ} (hp0 : 0 < p) (hp : p < 1 - z.re) :
    ∃ C ≥ 0, ∃ M : ℕ, 1 ≤ M ∧
      ∀ m ≥ M, ‖Complex.Gamma (z + m) / (m.factorial : ℂ)‖ ≤ C * (m : ℝ) ^ (-p) := by
  let δ : ℝ := (1 - z.re - p) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨M, hM⟩ :=
    exists_nat_gt (max 1 (max (p / δ) (max (-z.re) (z.im ^ 2 / (2 * δ) - z.re))))
  have hMs : 1 < (M : ℝ) ∧ p / δ < (M : ℝ) ∧ -z.re < (M : ℝ) ∧
      z.im ^ 2 / (2 * δ) - z.re < (M : ℝ) := by simpa [max_lt_iff] using hM
  have hM1 : 1 ≤ M := by
    by_contra h
    have h0 : M = 0 := by omega
    subst h0
    norm_num at hMs
  let a : ℕ → ℝ := fun m ↦ ‖Complex.Gamma (z + m) / (m.factorial : ℂ)‖
  have hstep : ∀ m ≥ M, a (m + 1) * ((m + 1 : ℕ) : ℝ) ^ p ≤ a m * (m : ℝ) ^ p := by
    intro m hm
    have hm_real : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hm1 : 1 ≤ m := le_trans hM1 hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [hMs.1]
    have hm_succ_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpm : p / (m : ℝ) ≤ δ := by
      rw [div_le_iff₀ hm_pos]
      have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hMs.2.1 hm_real)
      linarith
    have hre_pos : 0 < (m : ℝ) + z.re := by linarith [hMs.2.2.1]
    have him_bound : z.im ^ 2 ≤ 2 * δ * ((m : ℝ) + z.re) := by
      have h2δ : 0 < 2 * δ := by positivity
      have hlt : z.im ^ 2 / (2 * δ) < (m : ℝ) + z.re := by linarith [hMs.2.2.2]
      linarith [(div_lt_iff₀ h2δ).mp hlt]
    have hzm_ne : z + (m : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have ha_succ : a (m + 1) = ‖z + (m : ℂ)‖ / ((m : ℝ) + 1) * a m := by
      simp only [a]
      have harg : z + ((m + 1 : ℕ) : ℂ) = (z + (m : ℂ)) + 1 := by push_cast; ring
      have hnorm_add : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
        rw [show (m : ℂ) + 1 = (((m + 1 : ℕ) : ℂ)) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      rw [harg, Complex.Gamma_add_one _ hzm_ne, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, norm_div, norm_mul, norm_mul, norm_div, Complex.norm_natCast, hnorm_add]
      field_simp
    have hnorm_le : ‖z + (m : ℂ)‖ ≤ (m : ℝ) + z.re + δ := by
      have hsq : ‖z + (m : ℂ)‖ ^ 2 = ((m : ℝ) + z.re) ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hdiff : ((m : ℝ) + z.re + δ) ^ 2 - ‖z + (m : ℂ)‖ ^ 2 =
          2 * δ * ((m : ℝ) + z.re) + δ ^ 2 - z.im ^ 2 := by rw [hsq]; ring
      nlinarith [norm_nonneg (z + (m : ℂ)), sq_nonneg δ]
    have hratio : ‖z + (m : ℂ)‖ / ((m : ℝ) + 1) ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ p := by
      have hlin : (m : ℝ) + z.re + δ ≤ ((m : ℝ) + 1) * (1 - p / (m : ℝ)) := by
        have h1 : ((m : ℝ) + 1) * (1 - p / (m : ℝ)) = (m : ℝ) + 1 - p - p / (m : ℝ) := by
          field_simp; ring
        rw [h1]; dsimp only [δ] at hpm ⊢; linarith
      have hdiv : ‖z + (m : ℂ)‖ / ((m : ℝ) + 1) ≤ 1 - p / (m : ℝ) := by
        rw [div_le_iff₀ hm_succ_pos]; linarith
      exact le_trans hdiv (one_sub_div_le_rpow_div hp0.le hm1)
    rw [ha_succ, Nat.cast_add, Nat.cast_one]
    calc
      ‖z + (m : ℂ)‖ / ((m : ℝ) + 1) * a m * ((m : ℝ) + 1) ^ p
          ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ p * a m * ((m : ℝ) + 1) ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
          (by positivity)
      _ = ((m : ℝ) ^ p / ((m : ℝ) + 1) ^ p) * ((m : ℝ) + 1) ^ p * a m := by
        rw [Real.div_rpow hm_pos.le hm_succ_pos.le]; ring
      _ = a m * (m : ℝ) ^ p := by
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm_succ_pos p).ne']; ring
  have hmono : ∀ m ≥ M, a m * (m : ℝ) ^ p ≤ a M * (M : ℝ) ^ p := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : M ≤ M + k := Nat.le_add_right M k
      simpa [Nat.add_assoc] using le_trans (hstep (M + k) hle) (ih hle)
  refine ⟨a M * (M : ℝ) ^ p, by positivity, M, hM1, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_neg hm_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hm_pos p)]
  exact hmono m hm

private lemma gamma_odd_norm_bound {z : ℂ} {p : ℝ} (hp0 : 0 < p) (hp : p < 1 - z.re) :
    ∃ C ≥ 0, ∃ M : ℕ, 1 ≤ M ∧
      ∀ σ ≥ M, ‖Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))‖ ≤
        C * ((σ : ℝ) ^ p)⁻¹ := by
  obtain ⟨C, hC, M, hM1, hbound⟩ := gamma_div_factorial_bound hp0 hp
  refine ⟨C, hC, M, hM1, fun σ hσ ↦ ?_⟩
  have hterm :
      Complex.Gamma (z + 2 * (σ : ℂ) + 1) / Complex.Gamma (2 + 2 * (σ : ℂ)) =
        Complex.Gamma (z + ((2 * σ + 1 : ℕ) : ℂ)) / ((2 * σ + 1).factorial : ℂ) := by
    rw [gamma_two_add_two_mul]; congr 2; push_cast; ring
  rw [hterm]
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_cast : (σ : ℝ) ≤ ((2 * σ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : σ ≤ 2 * σ + 1)
  have hrpow : ((2 * σ + 1 : ℕ) : ℝ) ^ (-p) ≤ ((σ : ℝ) ^ p)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hσ_pos p) (Real.rpow_le_rpow hσ_pos.le hle_cast hp0.le)
  exact le_trans (hbound (2 * σ + 1) (by omega)) (mul_le_mul_of_nonneg_left hrpow hC)

private lemma tendsto_tsum_mul_pow_one {g : ℕ → ℂ} (hnorm : Summable (fun σ ↦ ‖g σ‖))
    (k : ℕ → ℕ) :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, g σ * (r : ℂ) ^ (k σ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∑' σ : ℕ, g σ)) := by
  refine tendsto_tsum_of_dominated_convergence hnorm (fun σ ↦ ?_) ?_
  · have hc : Continuous (fun r : ℝ ↦ g σ * (r : ℂ) ^ (k σ)) :=
      continuous_const.mul (Complex.continuous_ofReal.pow (k σ))
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr σ
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)

/-- Absolute summability of the Gamma-quotient terms `Γ(z + 2σ + 1) / Γ(2 + 2σ)` whenever
`z.re < 0`. -/
theorem summable_norm_gamma_div {z : ℂ} (hz_re : z.re < 0) :
    Summable (fun σ : ℕ ↦
      ‖Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))‖) := by
  let p : ℝ := 1 - z.re / 2
  have hp1 : 1 < p := by dsimp only [p]; linarith
  obtain ⟨C, _, M, _, hbound⟩ :=
    gamma_odd_norm_bound (z := z) (lt_trans zero_lt_one hp1) (by dsimp only [p]; linarith)
  have hpseries : Summable (fun σ : ℕ ↦ C * ((σ : ℝ) ^ p)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp1).mul_left C
  rw [← summable_nat_add_iff M] at hpseries ⊢
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ hbound (k + M) (Nat.le_add_left M k)) hpseries

/-- Exact evaluation (`HasSum`) of the alternating Gamma series for `z.re < 0` and
`z ∉ ℤ_{≤ 0}`:
`∑_{σ = 0}^∞ (-1)^σ Γ(z + 2σ + 1) / Γ(2 + 2σ) = Γ(z) 2^{-z / 2} sin(z π / 4)`. -/
theorem hasSum_gamma_alternating {z : ℂ} (hz_re : z.re < 0) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    HasSum
      (fun σ : ℕ ↦
        (-1 : ℂ) ^ σ * (Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))))
      (Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4)) := by
  let g : ℕ → ℂ := fun σ ↦
    (-1 : ℂ) ^ σ * (Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ)))
  have hnorm : Summable (fun σ ↦ ‖g σ‖) := by
    convert summable_norm_gamma_div hz_re using 1; ext σ; simp [g]
  have heq : ∑' σ : ℕ, g σ =
      Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4) :=
    tendsto_nhds_unique (tendsto_tsum_mul_pow_one hnorm (fun σ ↦ 2 * σ))
      (tendsto_gamma_alternating_abel hz)
  rw [← heq]
  exact hnorm.of_norm.hasSum

/-- Exact evaluation (`HasSum`) of the non-alternating Gamma series for `z.re < 0` and
`z ∉ ℤ_{≤ 0}`:
`∑_{σ = 0}^∞ Γ(z + 2σ + 1) / Γ(2 + 2σ) = -Γ(z) 2^{-z - 1}`. -/
theorem hasSum_gamma_non_alternating {z : ℂ} (hz_re : z.re < 0) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    HasSum
      (fun σ : ℕ ↦ Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ)))
      (-Complex.Gamma z * (2 : ℂ) ^ (-z - 1)) := by
  let g : ℕ → ℂ := fun σ ↦ Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))
  have hnorm : Summable (fun σ ↦ ‖g σ‖) := summable_norm_gamma_div hz_re
  let F : ℝ → ℂ := fun r ↦
    Complex.Gamma z * (((1 - (r : ℂ)) ^ (-z) - (1 + (r : ℂ)) ^ (-z)) / (2 * (r : ℂ)))
  have hev : (fun r : ℝ ↦ ∑' σ : ℕ, g σ * (r : ℂ) ^ (2 * σ)) =ᶠ[nhdsWithin 1 (Set.Iio 1)] F := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr1 : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    exact (hasSum_gamma_div_mul_pow hz (Complex.ofReal_ne_zero.mpr hr.1.ne') hr1).tsum_eq
  have hF : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1))
      (nhds (-Complex.Gamma z * (2 : ℂ) ^ (-z - 1))) := by
    have hre_neg : 0 < (-z).re := by simp [hz_re]
    have hp1 : ContinuousAt (fun r : ℝ ↦ ((1 : ℂ) - (r : ℂ)) ^ (-z)) 1 :=
      ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-z)) (f := fun r : ℝ ↦ (1 : ℂ) - (r : ℂ))
        (Complex.continuousAt_cpow_const_of_re_pos (by simp) hre_neg)
        (continuousAt_const.sub Complex.continuous_ofReal.continuousAt)
    have hslit2 : (1 : ℂ) + (1 : ℝ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left; norm_num
    have hp2 : ContinuousAt (fun r : ℝ ↦ ((1 : ℂ) + (r : ℂ)) ^ (-z)) 1 :=
      ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-z)) (f := fun r : ℝ ↦ (1 : ℂ) + (r : ℂ))
        (continuousAt_cpow_const hslit2)
        (continuousAt_const.add Complex.continuous_ofReal.continuousAt)
    have hcont : ContinuousAt F 1 :=
      continuousAt_const.mul ((hp1.sub hp2).div
        (continuousAt_const.mul Complex.continuous_ofReal.continuousAt) (by norm_num))
    have hneg_ne : -z ≠ 0 := fun h ↦ by simp [h] at hre_neg
    have hval : F 1 = -Complex.Gamma z * (2 : ℂ) ^ (-z - 1) := by
      simp only [F, Complex.ofReal_one, sub_self, Complex.zero_cpow hneg_ne, zero_sub,
        show (1 : ℂ) + 1 = 2 by norm_num, mul_one]
      rw [Complex.cpow_sub _ _ (two_ne_zero : (2 : ℂ) ≠ 0), Complex.cpow_one]; ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : ∑' σ : ℕ, g σ = -Complex.Gamma z * (2 : ℂ) ^ (-z - 1) :=
    tendsto_nhds_unique (tendsto_tsum_mul_pow_one hnorm (fun σ ↦ 2 * σ)) (hF.congr' hev.symm)
  rw [← heq]
  exact hnorm.of_norm.hasSum

/-! ### Conditional convergence for `z.re < 1` and analytic continuation -/

private lemma mul_sum_weighted_eq (c : ℕ → ℂ) (w : ℂ) (N : ℕ) :
    (1 - w) * ∑ σ ∈ Finset.range (N + 1), w ^ σ * c σ =
      c 0 + ∑ σ ∈ Finset.range N, w ^ (σ + 1) * (c (σ + 1) - c σ) - w ^ (N + 1) * c N := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), mul_add, ih, Finset.sum_range_succ]; ring

private lemma gamma_odd_sub_eq {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) (σ : ℕ) :
    Complex.Gamma (z + 2 * ((σ + 1 : ℕ) : ℂ) + 1) / Complex.Gamma (2 + 2 * ((σ + 1 : ℕ) : ℂ)) -
        Complex.Gamma (z + 2 * (σ : ℂ) + 1) / Complex.Gamma (2 + 2 * (σ : ℂ)) =
      Complex.Gamma (z + 2 * (σ : ℂ) + 1) / Complex.Gamma (2 + 2 * (σ : ℂ)) *
        ((z - 1) * (4 * (σ : ℂ) + z + 4) / ((2 * (σ : ℂ) + 2) * (2 * (σ : ℂ) + 3))) := by
  have hne1 : z + 2 * (σ : ℂ) + 1 ≠ 0 :=
    fun h ↦ hz (2 * σ + 1) (by push_cast; linear_combination h)
  have hne2 : z + 2 * (σ : ℂ) + 2 ≠ 0 :=
    fun h ↦ hz (2 * σ + 2) (by push_cast; linear_combination h)
  have hnum : Complex.Gamma (z + 2 * ((σ + 1 : ℕ) : ℂ) + 1) =
      (z + 2 * (σ : ℂ) + 2) * (z + 2 * (σ : ℂ) + 1) * Complex.Gamma (z + 2 * (σ : ℂ) + 1) := by
    rw [show z + 2 * ((σ + 1 : ℕ) : ℂ) + 1 = (z + 2 * (σ : ℂ) + 2) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne2,
      show z + 2 * (σ : ℂ) + 2 = (z + 2 * (σ : ℂ) + 1) + 1 by ring,
      Complex.Gamma_add_one _ hne1]
    ring
  have hden : Complex.Gamma (2 + 2 * ((σ + 1 : ℕ) : ℂ)) =
      (2 * (σ : ℂ) + 3) * (2 * (σ : ℂ) + 2) * Complex.Gamma (2 + 2 * (σ : ℂ)) := by
    rw [gamma_two_add_two_mul (σ + 1), gamma_two_add_two_mul σ,
      show 2 * (σ + 1) + 1 = (2 * σ + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hd1 : (2 * (σ : ℂ) + 2) ≠ 0 := by
    rw [show (2 * (σ : ℂ) + 2) = (((2 * σ + 2 : ℕ) : ℂ)) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (2 * (σ : ℂ) + 3) ≠ 0 := by
    rw [show (2 * (σ : ℂ) + 3) = (((2 * σ + 3 : ℕ) : ℂ)) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hGden : Complex.Gamma (2 + 2 * (σ : ℂ)) ≠ 0 := by
    rw [gamma_two_add_two_mul]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hnum, hden]; field_simp [hd1, hd2, hGden]; ring

/-- Conditional convergence of the partial sums of the alternating Gamma series for every
`z ∈ ℂ \ ℤ_{≤ 0}` with `z.re < 1`. -/
theorem tendsto_sum_gamma_alternating {z : ℂ} (hz_re : z.re < 1) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∑ σ ∈ Finset.range N,
          (-1 : ℂ) ^ σ * (Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))))
      Filter.atTop
      (nhds (Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4))) := by
  let c : ℕ → ℂ := fun σ ↦ Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))
  let p : ℝ := (1 - z.re) / 2
  have hp0 : 0 < p := by dsimp only [p]; linarith
  obtain ⟨C, hC, M, hM1, hc_bound⟩ :=
    gamma_odd_norm_bound (z := z) hp0 (by dsimp only [p]; linarith)
  have hc_tendsto : Filter.Tendsto c Filter.atTop (nhds 0) := by
    have hrpow : Filter.Tendsto (fun σ : ℕ ↦ C * ((σ : ℝ) ^ p)⁻¹) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun σ : ℕ ↦ ((σ : ℝ) ^ p)⁻¹) Filter.atTop (nhds 0) :=
        ((tendsto_rpow_atTop hp0).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      simpa using h1.const_mul C
    refine squeeze_zero_norm' ?_ hrpow
    filter_upwards [Filter.eventually_ge_atTop M] with σ hσ
    exact hc_bound σ hσ
  have hdiff_sum : Summable (fun σ : ℕ ↦ ‖c (σ + 1) - c σ‖) := by
    let D : ℝ := ‖z - 1‖ * (4 + ‖z + 4‖)
    have hpseries : Summable (fun σ : ℕ ↦ (C * D) * ((σ : ℝ) ^ (p + 1))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left (C * D)
    rw [← summable_nat_add_iff M] at hpseries ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpseries
    set σ := k + M
    have hσM : M ≤ σ := Nat.le_add_left M k
    have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hσ_ge1 : (1 : ℝ) ≤ (σ : ℝ) := Nat.one_le_cast.mpr (le_trans hM1 hσM)
    rw [gamma_odd_sub_eq hz σ, norm_mul, norm_div ((z - 1) * _), norm_mul (z - 1),
      norm_mul (2 * (σ : ℂ) + 2)]
    have hnum_le : ‖4 * (σ : ℂ) + z + 4‖ ≤ (4 + ‖z + 4‖) * (σ : ℝ) := by
      have h1 : ‖4 * (σ : ℂ) + z + 4‖ ≤ ‖4 * (σ : ℂ)‖ + ‖z + 4‖ := by
        simpa [add_assoc] using norm_add_le (4 * (σ : ℂ)) (z + 4)
      have h2 : ‖4 * (σ : ℂ)‖ = 4 * (σ : ℝ) := by rw [norm_mul, Complex.norm_natCast]; norm_num
      nlinarith [norm_nonneg (z + 4)]
    have hden_ge : (σ : ℝ) ^ 2 ≤ ‖2 * (σ : ℂ) + 2‖ * ‖2 * (σ : ℂ) + 3‖ := by
      have h1 : ‖2 * (σ : ℂ) + 2‖ = 2 * (σ : ℝ) + 2 := by
        rw [show 2 * (σ : ℂ) + 2 = (((2 * σ + 2 : ℕ) : ℂ)) by push_cast; ring,
          Complex.norm_natCast]; push_cast; ring
      have h2 : ‖2 * (σ : ℂ) + 3‖ = 2 * (σ : ℝ) + 3 := by
        rw [show 2 * (σ : ℂ) + 3 = (((2 * σ + 3 : ℕ) : ℂ)) by push_cast; ring,
          Complex.norm_natCast]; push_cast; ring
      rw [h1, h2]; nlinarith
    have hfrac_le :
        ‖z - 1‖ * ‖4 * (σ : ℂ) + z + 4‖ / (‖2 * (σ : ℂ) + 2‖ * ‖2 * (σ : ℂ) + 3‖) ≤
          D / (σ : ℝ) := by
      have hD : 0 ≤ D := by positivity
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden_ge) hσ_pos]
      have : ‖z - 1‖ * ‖4 * (σ : ℂ) + z + 4‖ ≤ D * (σ : ℝ) := by
        dsimp only [D]; nlinarith [norm_nonneg (z - 1)]
      nlinarith
    calc
      ‖c σ‖ * (‖z - 1‖ * ‖4 * (σ : ℂ) + z + 4‖ / (‖2 * (σ : ℂ) + 2‖ * ‖2 * (σ : ℂ) + 3‖))
          ≤ C * ((σ : ℝ) ^ p)⁻¹ * (D / (σ : ℝ)) :=
        mul_le_mul (hc_bound σ hσM) hfrac_le (by positivity) (by positivity)
      _ = (C * D) * ((σ : ℝ) ^ (p + 1))⁻¹ := by
        rw [Real.rpow_add hσ_pos, Real.rpow_one, mul_inv]; ring
  have hdiff_alt_norm : Summable (fun σ : ℕ ↦ ‖(-1 : ℂ) ^ (σ + 1) * (c (σ + 1) - c σ)‖) := by
    convert hdiff_sum using 1; ext σ; simp
  have habel_eq :
      c 0 + ∑' σ : ℕ, (-1 : ℂ) ^ (σ + 1) * (c (σ + 1) - c σ) =
        2 * (Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4)) := by
    have hlhs :
        Filter.Tendsto
          (fun r : ℝ ↦ (1 + (r : ℂ) ^ 2) * ∑' σ : ℕ, (-1 : ℂ) ^ σ * c σ * (r : ℂ) ^ (2 * σ))
          (nhdsWithin 1 (Set.Iio 1))
          (nhds (2 * (Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4)))) := by
      have h1 : Filter.Tendsto (fun r : ℝ ↦ (1 : ℂ) + (r : ℂ) ^ 2)
          (nhdsWithin 1 (Set.Iio 1)) (nhds (2 : ℂ)) := by
        have hc : Continuous (fun r : ℝ ↦ (1 : ℂ) + (r : ℂ) ^ 2) :=
          continuous_const.add (Complex.continuous_ofReal.pow 2)
        rw [show (2 : ℂ) = (1 : ℂ) + ((1 : ℝ) : ℂ) ^ 2 by norm_num]
        exact (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact h1.mul (tendsto_gamma_alternating_abel hz)
    have hrhs := (tendsto_const_nhds (x := c 0)).add
      (tendsto_tsum_mul_pow_one hdiff_alt_norm (fun σ ↦ 2 * (σ + 1)))
    have hev :
        (fun r : ℝ ↦ (1 + (r : ℂ) ^ 2) * ∑' σ : ℕ, (-1 : ℂ) ^ σ * c σ * (r : ℂ) ^ (2 * σ))
          =ᶠ[nhdsWithin 1 (Set.Iio 1)]
        (fun r : ℝ ↦
          c 0 + ∑' σ : ℕ, (-1 : ℂ) ^ (σ + 1) * (c (σ + 1) - c σ) * (r : ℂ) ^ (2 * (σ + 1))) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      let w : ℂ := -((r : ℂ) ^ 2)
      have hw_pow : ∀ k : ℕ, w ^ k = (-1 : ℂ) ^ k * (r : ℂ) ^ (2 * k) := fun k ↦ by
        dsimp only [w]
        rw [show -((r : ℂ) ^ 2) = (-1 : ℂ) * (r : ℂ) ^ 2 by ring, mul_pow, ← pow_mul]
      have hr0 : (r : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') Complex.I_ne_zero
      have hr1 : ‖(r : ℂ) * Complex.I‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hr.1.le]
        exact hr.2
      have hsum_r : Summable (fun σ : ℕ ↦ (-1 : ℂ) ^ σ * c σ * (r : ℂ) ^ (2 * σ)) := by
        refine (hasSum_gamma_div_mul_pow hz hr0 hr1).summable.congr fun σ ↦ ?_
        have hpow : ((r : ℂ) * Complex.I) ^ (2 * σ) = (-1 : ℂ) ^ σ * (r : ℂ) ^ (2 * σ) := by
          rw [mul_pow, pow_mul Complex.I 2 σ, Complex.I_sq, mul_comm]
        simp only [c, hpow]; ring
      have hdiff_r : Summable (fun σ : ℕ ↦
          (-1 : ℂ) ^ (σ + 1) * (c (σ + 1) - c σ) * (r : ℂ) ^ (2 * (σ + 1))) := by
        refine Summable.of_norm_bounded hdiff_sum fun σ ↦ ?_
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
      have ht1 :
          Filter.Tendsto (fun N : ℕ ↦ (1 - w) * ∑ σ ∈ Finset.range (N + 1), w ^ σ * c σ)
            Filter.atTop
            (nhds ((1 + (r : ℂ) ^ 2) * ∑' σ : ℕ, (-1 : ℂ) ^ σ * c σ * (r : ℂ) ^ (2 * σ))) := by
        rw [show 1 - w = 1 + (r : ℂ) ^ 2 by dsimp only [w]; ring]
        refine ((hsum_r.hasSum.tendsto_sum_nat.comp
          (Filter.tendsto_add_atTop_nat 1)).const_mul (1 + (r : ℂ) ^ 2)).congr fun N ↦ ?_
        dsimp only [Function.comp_apply]; congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [hw_pow σ]; ring
      have ht2 :
          Filter.Tendsto
            (fun N : ℕ ↦
              c 0 + ∑ σ ∈ Finset.range N, w ^ (σ + 1) * (c (σ + 1) - c σ) - w ^ (N + 1) * c N)
            Filter.atTop
            (nhds (c 0 + ∑' σ : ℕ,
              (-1 : ℂ) ^ (σ + 1) * (c (σ + 1) - c σ) * (r : ℂ) ^ (2 * (σ + 1)))) := by
        have hrem : Filter.Tendsto (fun N : ℕ ↦ w ^ (N + 1) * c N) Filter.atTop (nhds 0) := by
          refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using hc_tendsto.norm)
          rw [norm_mul, hw_pow (N + 1), norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
        have hcomb := ((tendsto_const_nhds (x := c 0)).add hdiff_r.hasSum.tendsto_sum_nat).sub hrem
        rw [sub_zero] at hcomb
        refine hcomb.congr fun N ↦ ?_; congr 2
        refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [hw_pow (σ + 1)]; ring
      rw [show (fun N : ℕ ↦ (1 - w) * ∑ σ ∈ Finset.range (N + 1), w ^ σ * c σ) =
          (fun N : ℕ ↦ c 0 + ∑ σ ∈ Finset.range N, w ^ (σ + 1) * (c (σ + 1) - c σ) -
            w ^ (N + 1) * c N) from funext fun N ↦ mul_sum_weighted_eq c w N] at ht1
      exact tendsto_nhds_unique ht1 ht2
    exact tendsto_nhds_unique hrhs (hlhs.congr' hev)
  have hshift :
      Filter.Tendsto (fun N : ℕ ↦ ∑ σ ∈ Finset.range (N + 1), (-1 : ℂ) ^ σ * c σ)
        Filter.atTop
        (nhds (Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4))) := by
    have hrem : Filter.Tendsto (fun N : ℕ ↦ (-1 : ℂ) ^ (N + 1) * c N) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using hc_tendsto.norm)
      simp
    have hsum_t := hdiff_alt_norm.of_norm.hasSum.tendsto_sum_nat
    have hcomb := (((tendsto_const_nhds (x := c 0)).add hsum_t).sub hrem).div_const (2 : ℂ)
    rw [sub_zero, habel_eq, mul_div_cancel_left₀ _ two_ne_zero] at hcomb
    refine hcomb.congr fun N ↦ ?_
    have hm := mul_sum_weighted_eq c (-1 : ℂ) N
    rw [show (1 : ℂ) - (-1 : ℂ) = 2 by norm_num] at hm
    rw [← hm]; ring
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

private lemma isOpen_compl_negNat : IsOpen {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} := by
  rw [Metric.isOpen_iff]
  intro z hz
  by_cases him : z.im ≠ 0
  · refine ⟨|z.im|, abs_pos.mpr him, fun w hw n hwn ↦ ?_⟩
    have hdist : |w.im - z.im| < |z.im| := lt_of_le_of_lt
      (by simpa [Complex.sub_im, dist_eq_norm] using Complex.abs_im_le_norm (w - z))
      (Metric.mem_ball.mp hw)
    simp [hwn] at hdist
  · push Not at him
    by_cases hre : 0 < z.re
    · refine ⟨z.re, hre, fun w hw n hwn ↦ ?_⟩
      have hdist : |w.re - z.re| < z.re := lt_of_le_of_lt
        (by simpa [Complex.sub_re, dist_eq_norm] using Complex.abs_re_le_norm (w - z))
        (Metric.mem_ball.mp hw)
      have := (abs_lt.mp (by simpa [hwn] using hdist)).1
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · push Not at hre
      have hre_neg : z.re < 0 := lt_of_le_of_ne hre fun h0 ↦
        hz 0 (Complex.ext (by simp [h0]) (by simp [him]))
      let k : ℕ := Nat.floor (-z.re)
      have hk1 : (k : ℝ) < -z.re := lt_of_le_of_ne (Nat.floor_le (by linarith)) fun heq ↦
        hz k (Complex.ext (by simp; linarith) (by simp [him]))
      have hk2 : -z.re < (k : ℝ) + 1 := Nat.lt_floor_add_one (-z.re)
      let ε : ℝ := min (-z.re - (k : ℝ)) ((k : ℝ) + 1 + z.re)
      refine ⟨ε, lt_min (by linarith) (by linarith), fun w hw n hwn ↦ ?_⟩
      have hdist : |-(n : ℝ) - z.re| < ε := lt_of_le_of_lt
        (by simpa [Complex.sub_re, dist_eq_norm, hwn] using Complex.abs_re_le_norm (w - z))
        (Metric.mem_ball.mp hw)
      have h1 := (abs_lt.mp hdist).1
      have h2 := (abs_lt.mp hdist).2
      have hnat1 : k < n := by
        exact_mod_cast (by linarith [min_le_left (-z.re - k) (k + 1 + z.re)] : (k : ℝ) < (n : ℝ))
      have hnat2 : n < k + 1 := by exact_mod_cast
        (by linarith [min_le_right (-z.re - k) (k + 1 + z.re)] : (n : ℝ) < (k : ℝ) + 1)
      omega

private lemma isPreconnected_compl_negNat : IsPreconnected {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} := by
  let U : Set ℂ := {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)}
  let base : Set ℂ := {w : ℂ | 0 < w.re} ∪ {w : ℂ | 0 < w.im} ∪ {w : ℂ | w.im < 0}
  have hbase : IsPreconnected base :=
    ((convex_halfSpace_re_gt 0).isPreconnected.union'
      ⟨1 + Complex.I, by simp, by simp⟩ (convex_halfSpace_im_gt 0).isPreconnected).union'
      ⟨1 - Complex.I, Or.inl (by simp), by simp⟩ (convex_halfSpace_im_lt 0).isPreconnected
  have hbase_sub : base ⊆ U := by
    intro w hw n hwn
    rcases hw with (h | h) | h
    · have : (0 : ℝ) < -(n : ℝ) := by simpa [hwn] using h
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · simp [hwn] at h
    · simp [hwn] at h
  have h1_mem : (1 : ℂ) ∈ base := Or.inl (Or.inl (by simp))
  let F : U → Set ℂ := fun z ↦
    if (z : ℂ) ∈ base then base else base ∪ {w : ℂ | w.re = (z : ℂ).re ∧ 0 ≤ w.im}
  have hU_eq : U = ⋃ z : U, F z := by
    ext w
    refine ⟨fun hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, ?_⟩, fun hw ↦ ?_⟩
    · dsimp only [F]; split_ifs with hb
      · exact hb
      · exact Or.inr ⟨rfl, le_of_not_gt fun h ↦ hb (Or.inr h)⟩
    · rcases Set.mem_iUnion.mp hw with ⟨⟨z, hz⟩, hwz⟩
      dsimp only [F] at hwz; split_ifs at hwz with hb
      · exact hbase_sub hwz
      · rcases hwz with h | ⟨hre, _⟩
        · exact hbase_sub h
        · intro n hwn
          have hzim : z.im = 0 := by
            have h1 : ¬ 0 < z.im := fun h ↦ hb (Or.inl (Or.inr h))
            have h2 : ¬ z.im < 0 := fun h ↦ hb (Or.inr h)
            linarith
          exact hz n (Complex.ext (by simpa [← hre] using congrArg Complex.re hwn) (by simp [hzim]))
  change IsPreconnected U
  rw [hU_eq]
  refine isPreconnected_iUnion ⟨(1 : ℂ), Set.mem_iInter.mpr fun z ↦ ?_⟩ fun z ↦ ?_
  · dsimp only [F]; split_ifs; exacts [h1_mem, Or.inl h1_mem]
  · dsimp only [F]; split_ifs
    · exact hbase
    · have hray_conv : Convex ℝ {w : ℂ | w.re = (z : ℂ).re ∧ 0 ≤ w.im} := by
        intro x hx y hy a b ha hb hab
        exact ⟨by simp [hx.1, hy.1]; linear_combination (z : ℂ).re * hab,
          by simp; nlinarith [hx.2, hy.2]⟩
      exact hbase.union'
        ⟨((z : ℂ).re : ℂ) + Complex.I, Or.inl (Or.inr (by simp)), by simp⟩
        hray_conv.isPreconnected

/-- The right-hand side `z ↦ Γ(z) 2^{-z / 2} sin(z π / 4)` is complex analytic on
`ℂ \ ℤ_{≤ 0}`. -/
theorem analyticOnNhd_gamma_alternating_rhs :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4))
      {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_compl_negNat
  intro z hz
  have h1 := Complex.differentiableAt_Gamma z hz
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 : ℂ) ^ (-w / 2)) z :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl two_ne_zero)
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sin (w * (Real.pi : ℂ) / 4)) z :=
    ((differentiableAt_id.mul_const (Real.pi : ℂ)).div_const 4).csin
  exact ((h1.mul h2).mul h3).differentiableWithinAt

/-- Uniqueness of analytic continuation for the alternating Gamma series: any function analytic
on `ℂ \ ℤ_{≤ 0}` that agrees with `∑' σ, (-1)^σ Γ(z + 2σ + 1) / Γ(2 + 2σ)` on
`{z ∈ ℂ \ ℤ_{≤ 0} | z.re < 0}` must equal `Γ(z) 2^{-z / 2} sin(z π / 4)` everywhere on
`ℂ \ ℤ_{≤ 0}`. -/
theorem eqOn_of_analytic_eq_gamma_alternating {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)})
    (hagree : ∀ z : ℂ, z.re < 0 → (∀ n : ℕ, z ≠ -(n : ℂ)) →
      f z = ∑' σ : ℕ,
        (-1 : ℂ) ^ σ * (Complex.Gamma (z + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ)))) :
    Set.EqOn f
      (fun z : ℂ ↦ Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4))
      {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} := by
  let z₀ : ℂ := (-1 / 2 : ℂ)
  have hz₀ : ∀ n : ℕ, z₀ ≠ -(n : ℂ) := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [z₀, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re, Complex.natCast_re] at hre
    have hnat : 2 * n = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
    omega
  have hopen : IsOpen ({z : ℂ | z.re < 0} ∩ {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)}) :=
    (isOpen_lt Complex.continuous_re continuous_const).inter isOpen_compl_negNat
  have hz₀_mem : z₀ ∈ {z : ℂ | z.re < 0} ∩ {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} :=
    ⟨by simp [z₀]; norm_num, hz₀⟩
  have hev : f =ᶠ[nhds z₀]
      (fun z : ℂ ↦ Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4)) := by
    filter_upwards [hopen.mem_nhds hz₀_mem] with z ⟨hre, hne⟩
    rw [hagree z hre hne, (hasSum_gamma_alternating hre hne).tsum_eq]
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_gamma_alternating_rhs
    isPreconnected_compl_negNat hz₀ hev

/-- Removable singularity at `z = 0` of `z ↦ Γ(z) 2^{-z / 2} sin(z π / 4)`:
as `z → 0` (`z ≠ 0`), `Γ(z) 2^{-z / 2} sin(z π / 4) → π / 4`, matching the Leibniz alternating
series `∑_{σ = 0}^∞ (-1)^σ / (2 σ + 1) = π / 4`. -/
theorem tendsto_gamma_alternating_rhs_zero :
    Filter.Tendsto
      (fun z : ℂ ↦ Complex.Gamma z * (2 : ℂ) ^ (-z / 2) * Complex.sin (z * Real.pi / 4))
      (nhdsWithin 0 ({0}ᶜ)) (nhds ((Real.pi : ℂ) / 4)) := by
  have h1 : Filter.Tendsto (fun z : ℂ ↦ Complex.Gamma (z + 1)) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have hc : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (z + 1)) 0 := by
      have hd : DifferentiableAt ℂ Complex.Gamma ((0 : ℂ) + 1) := by
        rw [zero_add]
        exact Complex.differentiableAt_Gamma 1 fun n h ↦ by
          have := congrArg Complex.re h
          simp at this
          linarith
      exact (hd.comp 0 (differentiableAt_id.add_const 1)).continuousAt
    have hval : Complex.Gamma (0 + 1 : ℂ) = 1 := by simp
    simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun z : ℂ ↦ (2 : ℂ) ^ (-z / 2)) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have hd : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (-z / 2)) 0 :=
      (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl two_ne_zero)
    have hval : (2 : ℂ) ^ (-(0 : ℂ) / 2) = 1 := by simp
    simpa [hval] using hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto (fun z : ℂ ↦ Complex.sin (z * Real.pi / 4) / z)
      (nhdsWithin 0 ({0}ᶜ)) (nhds ((Real.pi : ℂ) / 4)) := by
    have hderiv : HasDerivAt (fun z : ℂ ↦ Complex.sin (z * Real.pi / 4))
        ((Real.pi : ℂ) / 4) 0 := by
      have hlin : HasDerivAt (fun z : ℂ ↦ z * (Real.pi : ℂ) / 4) ((Real.pi : ℂ) / 4) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (Real.pi : ℂ)).div_const 4
      simpa using hlin.csin
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    refine hslope.congr fun z ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hprod : Filter.Tendsto
      (fun z : ℂ ↦ Complex.Gamma (z + 1) * (2 : ℂ) ^ (-z / 2) *
        (Complex.sin (z * Real.pi / 4) / z))
      (nhdsWithin 0 ({0}ᶜ)) (nhds (1 * 1 * ((Real.pi : ℂ) / 4))) :=
    (h1.mul h2).mul h3
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  have hgam : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z hz0
  rw [hgam]
  field_simp [hz0]

end Papers.arxiv_2605_03200
