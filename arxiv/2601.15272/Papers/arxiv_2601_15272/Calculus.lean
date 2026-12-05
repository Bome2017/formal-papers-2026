module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Lucas-Pantograph
   Type Exponential, Trigonometric, and Hyperbolic Functions", arXiv:2601.15272,
   https://arxiv.org/abs/2601.15272. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Algebra.LinearRecurrence.LucasBinomial
public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-!
# Section 2: Calculus on Lucas Sequences (`arXiv:2601.15272`)

This file formalizes Section 2 of Ronald Orozco López, *Lucas-Pantograph Type Exponential,
Trigonometric, and Hyperbolic Functions* (`arXiv:2601.15272`, v1, 2026-01-21) on top of
`LinearRecurrence.lucasU`, `LinearRecurrence.lucasV`, `LinearRecurrence.horadam`,
`LinearRecurrence.lucasFactorial`, `LinearRecurrence.lucasBinom`, and `QCalculus`.

We cover:
* characteristic roots `lucasRootPlus s t`, `lucasRootMinus s t` over `ℂ`, regularity predicate
  `RegularLucasParams s t`, Binet's formula in both distinct-root and
  repeated-root cases, and the Lucas-Pascal recurrences;
* the Lucas derivative `lucasDeriv` (`D_{s,t}`) over any nontrivially normed field, monomial and
  iterated monomial rules, linearity, both product rules, both
  quotient rules, scaling, and the bridge to `QCalculus.qDeriv`;
* the Lucas integral `lucasIntegral` (`\label{int1}`/`\label{int2}`), interval integral
  `lucasIntegralInterval`, differentiation of the Lucas integral, the
  Fundamental Theorem of Lucas-calculus, and Lucas integration by parts.

## Source correspondence

* `main.tex` (Section 2, lines 152–273):
  * Characteristic roots & Binet formula (`\label{eqn_binet}`, Eq. (9)): `lucasRootPlus`,
    `lucasRootMinus`, `lucasU_binet_distinct`, `lucasU_binet_parabolic`, `lucasU_binet_eq`
  * Lucasnomial Pascal recurrences (`\label{prop_pascal1}`,
    Eqs. (11)–(12)): `lucasBinom_pascal_fst`, `lucasBinom_pascal_snd`
  * Lucas derivative (`D_{s,t}`, Def. 1, Ex. 1, Eqs. (13)–(18)): `lucasDeriv`, `lucasDerivST`,
    `lucasDeriv_pow`, `lucasDeriv_iterate_pow`, `lucasDeriv_iterate_pow_eq_div`, `lucasDeriv_add`,
    `lucasDeriv_const_mul`, `lucasDeriv_mul_fst`, `lucasDeriv_mul_snd`, `lucasDeriv_div_fst`,
    `lucasDeriv_div_snd`
  * Lucas integral (Eqs. (19)–(21)),
    FTC (Eq. (22)), and IBP (Eq. (23)):
    `lucasIntegral`, `lucasIntegralInterval`, `lucasIntegralInterval_eq_tsum`,
    `lucasDeriv_lucasIntegral`, `lucasIntegral_of_continuousAt_zero`,
    `lucasIntegralInterval_of_continuousAt_zero`, `lucasIntegral_lucasDeriv_of_continuousAt_zero`,
    `lucasIntegralInterval_lucasDeriv_of_continuousAt_zero`,
    `lucasIntegral_lucasDeriv_of_differentiableAt_zero`,
    `lucasIntegralInterval_lucasDeriv_of_differentiableAt_zero`, `lucasIntegral_ibp`,
    `lucasIntegralInterval_ibp`

## Formalization Notes

* Equation (19) (`\label{int1}`, line 247) states convergence condition `|ϕ / φ| > 1`; the
  geometric series converges for `|ϕ / φ| < 1` (`‖ϕ‖ < ‖φ‖`). See `README.md#formalization-notes`
  and `Errata.lean`.
-/

public section

namespace Papers.arxiv_2601_15272

open LinearRecurrence

/-! ### 2.1 Characteristic Roots, Binet Formula, and Pascal Recurrences -/

section RootsAndBinet

/-- Primary complex characteristic root `φ = (s + √(s ^ 2 + 4 * t)) / 2` of `x ^ 2 - s * x - t`. -/
noncomputable def lucasRootPlus (s t : ℂ) : ℂ :=
  (s + Complex.sqrt (s ^ 2 + 4 * t)) / 2

/-- Conjugate complex characteristic root `ϕ = (s - √(s ^ 2 + 4 * t)) / 2` of
`x ^ 2 - s * x - t`. -/
noncomputable def lucasRootMinus (s t : ℂ) : ℂ :=
  (s - Complex.sqrt (s ^ 2 + 4 * t)) / 2

/-- Definitional formula for `lucasRootPlus`. -/
theorem lucasRootPlus_def (s t : ℂ) :
    lucasRootPlus s t = (s + Complex.sqrt (s ^ 2 + 4 * t)) / 2 := by
  unfold lucasRootPlus
  rfl

/-- Definitional formula for `lucasRootMinus`. -/
theorem lucasRootMinus_def (s t : ℂ) :
    lucasRootMinus s t = (s - Complex.sqrt (s ^ 2 + 4 * t)) / 2 := by
  unfold lucasRootMinus
  rfl

/-- Sum of the characteristic roots `lucasRootPlus s t + lucasRootMinus s t = s`. -/
@[simp]
theorem lucasRootPlus_add_lucasRootMinus (s t : ℂ) :
    lucasRootPlus s t + lucasRootMinus s t = s := by
  rw [lucasRootPlus_def, lucasRootMinus_def]
  ring

/-- Difference of the characteristic roots equals `Complex.sqrt (s ^ 2 + 4 * t)`. -/
theorem lucasRootPlus_sub_lucasRootMinus (s t : ℂ) :
    lucasRootPlus s t - lucasRootMinus s t = Complex.sqrt (s ^ 2 + 4 * t) := by
  rw [lucasRootPlus_def, lucasRootMinus_def]
  ring

/-- Product of the characteristic roots `lucasRootPlus s t * lucasRootMinus s t = -t`. -/
@[simp]
theorem lucasRootPlus_mul_lucasRootMinus (s t : ℂ) :
    lucasRootPlus s t * lucasRootMinus s t = -t := by
  rw [lucasRootPlus_def, lucasRootMinus_def]
  have hsq : Complex.sqrt (s ^ 2 + 4 * t) ^ 2 = s ^ 2 + 4 * t := Complex.sq_sqrt _
  linear_combination -hsq / 4

/-- Nonvanishing of `lucasRootPlus s t` when `t ≠ 0`. -/
theorem lucasRootPlus_ne_zero {s t : ℂ} (ht : t ≠ 0) : lucasRootPlus s t ≠ 0 := by
  intro hz
  have h := lucasRootPlus_mul_lucasRootMinus s t
  rw [hz, zero_mul] at h
  exact ht (neg_eq_zero.mp h.symm)

/-- Nonvanishing of `lucasRootMinus s t` when `t ≠ 0`. -/
theorem lucasRootMinus_ne_zero {s t : ℂ} (ht : t ≠ 0) : lucasRootMinus s t ≠ 0 := by
  intro hz
  have h := lucasRootPlus_mul_lucasRootMinus s t
  rw [hz, mul_zero] at h
  exact ht (neg_eq_zero.mp h.symm)

/-- Relation `ϕ = s - φ = -t / φ` when `t ≠ 0`. -/
theorem lucasRootMinus_eq_neg_div {s t : ℂ} (ht : t ≠ 0) :
    lucasRootMinus s t = -t / lucasRootPlus s t := by
  rw [eq_div_iff (lucasRootPlus_ne_zero ht), mul_comm]
  exact lucasRootPlus_mul_lucasRootMinus s t

/-- Characterization `lucasRootPlus s t ≠ lucasRootMinus s t ↔ s ^ 2 + 4 * t ≠ 0`. -/
theorem lucasRootPlus_ne_lucasRootMinus_iff (s t : ℂ) :
    lucasRootPlus s t ≠ lucasRootMinus s t ↔ s ^ 2 + 4 * t ≠ 0 := by
  rw [ne_eq, ← sub_eq_zero, lucasRootPlus_sub_lucasRootMinus]
  constructor
  · intro h hz
    apply h
    rw [hz, Complex.sqrt_zero]
  · intro hz hsqrt
    apply hz
    have hsq := Complex.sq_sqrt (s ^ 2 + 4 * t)
    rw [hsqrt, sq, mul_zero] at hsq
    exact hsq.symm

private theorem complex_sqrt_ofReal {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  have hsq : Complex.sqrt (x : ℂ) ^ 2 = ((Real.sqrt x : ℝ) : ℂ) ^ 2 := by
    rw [Complex.sq_sqrt]
    norm_cast
    exact (Real.sq_sqrt hx).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · have hre := Complex.sqrt_re_nonneg (x : ℂ)
    rw [hneg] at hre
    simp only [Complex.neg_re, Complex.ofReal_re, Left.nonneg_neg_iff] at hre
    have hr0 : Real.sqrt x = 0 := le_antisymm hre (Real.sqrt_nonneg x)
    rw [hneg, hr0]
    simp

/-- Real-parameter compatibility for `lucasRootPlus` and `horadamRootPlus`. -/
theorem lucasRootPlus_ofReal {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    lucasRootPlus (s : ℂ) (t : ℂ) = ((horadamRootPlus s t : ℝ) : ℂ) := by
  rw [lucasRootPlus_def, horadamRootPlus_def]
  have hc : (s : ℂ) ^ 2 + 4 * (t : ℂ) = (((s ^ 2 + 4 * t : ℝ) : ℂ)) := by push_cast; ring
  rw [hc, complex_sqrt_ofReal hΔ]
  push_cast
  ring

/-- Real-parameter compatibility for `lucasRootMinus` and `horadamRootMinus`. -/
theorem lucasRootMinus_ofReal {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    lucasRootMinus (s : ℂ) (t : ℂ) = ((horadamRootMinus s t : ℝ) : ℂ) := by
  rw [lucasRootMinus_def, horadamRootMinus_def]
  have hc : (s : ℂ) ^ 2 + 4 * (t : ℂ) = (((s ^ 2 + 4 * t : ℝ) : ℂ)) := by push_cast; ring
  rw [hc, complex_sqrt_ofReal hΔ]
  push_cast
  ring

/-- Regularity predicate stating that every positive-index Lucas term `{n}_{s,t}` is nonzero. -/
def RegularLucasParams (s t : ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → lucasU s (-t) n ≠ 0

/-- Definitional equivalence for `RegularLucasParams`. -/
theorem regularLucasParams_def (s t : ℂ) :
    RegularLucasParams s t ↔ ∀ n : ℕ, 1 ≤ n → lucasU s (-t) n ≠ 0 :=
  Iff.rfl

/-- Unfolding equivalence for `RegularLucasParams`. -/
@[simp]
theorem regularLucasParams_iff (s t : ℂ) :
    RegularLucasParams s t ↔ ∀ n : ℕ, 1 ≤ n → lucasU s (-t) n ≠ 0 :=
  Iff.rfl

/-- Equivalence between `RegularLucasParams s t` and nonvanishing of all Lucastorials
`lucasFactorial s (-t) n`. -/
theorem regularLucasParams_iff_lucasFactorial_ne_zero (s t : ℂ) :
    RegularLucasParams s t ↔ ∀ n : ℕ, lucasFactorial s (-t) n ≠ 0 := by
  constructor
  · intro hreg n
    exact lucasFactorial_ne_zero fun m hm _ ↦ hreg m hm
  · intro hfac n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    intro hz
    apply hfac (m + 1)
    rw [lucasFactorial_succ, hz, mul_zero]

/-- Real parameters `s > 0` and `t ≥ 0` yield regular Lucas parameters over `ℂ`. -/
theorem regularLucasParams_of_pos_nonneg {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    RegularLucasParams (s : ℂ) (t : ℂ) := by
  intro n hn
  have hpos : 0 < lucasU s (-t) n := lucasU_pos_of_pos_of_nonpos hs (neg_nonpos.mpr ht) hn
  have hcast : ∀ m : ℕ, lucasU (s : ℂ) (-(t : ℂ)) m = ((lucasU s (-t) m : ℝ) : ℂ) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      simp only [lucasU_add_two, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
        ih0, ih1]
  rw [hcast n]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Whenever `‖ϕ‖ < ‖φ‖` for characteristic roots `φ + ϕ = s`, `φ * ϕ = -t`, all positive-index
Lucas terms are nonzero (`RegularLucasParams s t`). -/
theorem regularLucasParams_of_norm_lt {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hlt : ‖ϕ‖ < ‖φ‖) : RegularLucasParams s t := by
  intro n hn
  have hsub := sub_mul_lucasU_eq_sub_pow φ ϕ n
  rw [hsum, hprod] at hsub
  intro hz
  rw [hz, mul_zero] at hsub
  have hpow : ‖φ ^ n‖ = ‖ϕ ^ n‖ := by rw [sub_eq_zero.mp hsub.symm]
  rw [norm_pow, norm_pow] at hpow
  have hlt_pow : ‖ϕ‖ ^ n < ‖φ‖ ^ n := pow_lt_pow_left₀ hlt (norm_nonneg ϕ) (by omega)
  exact hlt_pow.ne' hpow

/-- Distinct-root Binet formula: if `φ + ϕ = s`, `φ * ϕ = -t`, and `φ ≠ ϕ`, then
`lucasU s (-t) n = (φ ^ n - ϕ ^ n) / (φ - ϕ)`. -/
theorem lucasU_binet_distinct {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hne : φ ≠ ϕ) (n : ℕ) :
    lucasU s (-t) n = (φ ^ n - ϕ ^ n) / (φ - ϕ) := by
  have h := horadam_eq_div_of_ne (0 : ℂ) 1 hne n
  rw [horadam_zero_one_eq_lucasU, hsum, hprod, neg_neg] at h
  simpa using h

/-- Repeated-root Binet formula: when `s ^ 2 + 4 * t = 0`, for any root `ρ` with `2 * ρ = s`
(equivalently `ρ = ± Complex.I * Complex.sqrt t`),
`lucasU s (-t) (n + 1) = (n + 1 : ℂ) * ρ ^ n`. -/
theorem lucasU_binet_parabolic {s t ρ : ℂ} (hΔ : s ^ 2 + 4 * t = 0) (hs : 2 * ρ = s) (n : ℕ) :
    lucasU s (-t) (n + 1) = (n + 1 : ℂ) * ρ ^ n := by
  have ht : -(ρ ^ 2) = t := by linear_combination -(((2 * ρ + s) * hs + hΔ) / 4)
  have h := horadam_parabolic_zero_one_succ ρ n
  rw [horadam_zero_one_eq_lucasU, hs, ht] at h
  exact h

/-- Complete piecewise Binet formula for `lucasU s (-t) n` in terms of
`φ = lucasRootPlus s t` and `ϕ = lucasRootMinus s t`. -/
theorem lucasU_binet_eq (s t : ℂ) (n : ℕ) :
    lucasU s (-t) n =
      if s ^ 2 + 4 * t ≠ 0 then
        (lucasRootPlus s t ^ n - lucasRootMinus s t ^ n) /
          (lucasRootPlus s t - lucasRootMinus s t)
      else (n : ℂ) * (s / 2) ^ (n - 1) := by
  split_ifs with hΔ
  · exact lucasU_binet_distinct (lucasRootPlus_add_lucasRootMinus s t)
      (lucasRootPlus_mul_lucasRootMinus s t) ((lucasRootPlus_ne_lucasRootMinus_iff s t).mpr hΔ) n
  · push Not at hΔ
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      exact lucasU_binet_parabolic hΔ (by ring) m

/-- Primary Lucas-Pascal recurrence for `lucasBinom s (-t)`. -/
theorem lucasBinom_pascal_fst {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hreg : ∀ m, m ≤ n + 1 → lucasFactorial s (-t) m ≠ 0) :
    lucasBinom s (-t) (n + 1) k =
      φ ^ k * lucasBinom s (-t) n k + ϕ ^ (n + 1 - k) * lucasBinom s (-t) n (k - 1) := by
  subst hsum
  have hneg : -t = φ * ϕ := hprod.symm
  rw [hneg]
  exact lucasBinom_succ_succ hk1 hkn fun m hm ↦ by simpa [← hneg] using hreg m hm

/-- Dual Lucas-Pascal recurrence for `lucasBinom s (-t)`. -/
theorem lucasBinom_pascal_snd {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hreg : ∀ m, m ≤ n + 1 → lucasFactorial s (-t) m ≠ 0) :
    lucasBinom s (-t) (n + 1) k =
      ϕ ^ k * lucasBinom s (-t) n k + φ ^ (n + 1 - k) * lucasBinom s (-t) n (k - 1) := by
  subst hsum
  have hneg : -t = φ * ϕ := hprod.symm
  rw [hneg]
  exact lucasBinom_succ_succ' hk1 hkn fun m hm ↦ by simpa [← hneg] using hreg m hm

end RootsAndBinet

/-! ### 2.2 The Lucas Derivative `D_{s,t}` -/

section LucasDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The Lucas derivative `(lucasDeriv φ ϕ f)(x) = (f (φ * x) - f (ϕ * x)) / ((φ - ϕ) * x)`
for `x ≠ 0`, and `deriv f 0` at `x = 0`, over a nontrivially normed field `𝕜`. -/
noncomputable def lucasDeriv (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  by classical exact if x = 0 then deriv f 0 else (f (φ * x) - f (ϕ * x)) / ((φ - ϕ) * x)

/-- Definitional formula for `lucasDeriv`. -/
theorem lucasDeriv_def (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    lucasDeriv φ ϕ f x =
      by classical exact
        if x = 0 then deriv f 0 else (f (φ * x) - f (ϕ * x)) / ((φ - ϕ) * x) := by
  unfold lucasDeriv
  rfl

/-- Evaluation of `lucasDeriv` at `x = 0`. -/
@[simp]
theorem lucasDeriv_zero (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) : lucasDeriv φ ϕ f 0 = deriv f 0 := by
  classical simp [lucasDeriv_def]

/-- Evaluation of `lucasDeriv` away from `x = 0`. -/
theorem lucasDeriv_of_ne_zero (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lucasDeriv φ ϕ f x = (f (φ * x) - f (ϕ * x)) / ((φ - ϕ) * x) := by
  classical simp [lucasDeriv_def, hx]

/-- Symmetry under swapping characteristic roots: `lucasDeriv ϕ φ f x = lucasDeriv φ ϕ f x`. -/
theorem lucasDeriv_swap (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    lucasDeriv ϕ φ f x = lucasDeriv φ ϕ f x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [lucasDeriv_of_ne_zero _ _ _ hx, lucasDeriv_of_ne_zero _ _ _ hx]
    rw [show f (ϕ * x) - f (φ * x) = -(f (φ * x) - f (ϕ * x)) by ring,
      show (ϕ - φ) * x = -((φ - ϕ) * x) by ring, neg_div_neg_eq]

/-- Bridge between `lucasDeriv φ ϕ` and `QCalculus.qDeriv (ϕ / φ)` when `φ ≠ 0` and `f` is
differentiable at `0`. -/
theorem lucasDeriv_eq_qDeriv {φ ϕ : 𝕜} (hφ : φ ≠ 0) {f : 𝕜 → 𝕜} (hf0 : DifferentiableAt 𝕜 f 0)
    (x : 𝕜) :
    lucasDeriv φ ϕ f x = φ⁻¹ * QCalculus.qDeriv (ϕ / φ) (fun y ↦ f (φ * y)) x := by
  by_cases hx : x = 0
  · subst hx
    rw [lucasDeriv_zero, QCalculus.qDeriv_zero]
    have hf0' : HasDerivAt f (deriv f 0) (φ * 0) := by
      simpa only [mul_zero] using hf0.hasDerivAt
    have hmul : HasDerivAt (fun y : 𝕜 ↦ φ * y) φ 0 := by
      simpa using (hasDerivAt_id' (0 : 𝕜)).const_mul φ
    have hcomp : HasDerivAt (fun y ↦ f (φ * y)) (deriv f 0 * φ) 0 :=
      hf0'.comp 0 hmul
    rw [hcomp.deriv, mul_comm (deriv f 0) φ, inv_mul_cancel_left₀ hφ]
  · rw [lucasDeriv_of_ne_zero _ _ _ hx, QCalculus.qDeriv_of_ne_zero hx]
    rw [← mul_assoc φ (ϕ / φ) x, mul_div_cancel₀ ϕ hφ]
    by_cases heq : φ = ϕ
    · subst heq; simp [div_self hφ]
    · have hsub : φ - ϕ ≠ 0 := sub_ne_zero.mpr heq
      have h1q : 1 - ϕ / φ ≠ 0 := by
        intro hz
        apply hsub
        have : ϕ / φ = 1 := (sub_eq_zero.mp hz).symm
        rw [(div_eq_one_iff_eq hφ).mp this, sub_self]
      field_simp [hφ, hsub, h1q]

/-- Complex Lucas derivative `D_{s,t}` indexed directly by `(s, t : ℂ)`. -/
noncomputable def lucasDerivST (s t : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  lucasDeriv (lucasRootPlus s t) (lucasRootMinus s t) f x

/-- Definitional formula for `lucasDerivST`. -/
theorem lucasDerivST_def (s t : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    lucasDerivST s t f x = lucasDeriv (lucasRootPlus s t) (lucasRootMinus s t) f x := by
  unfold lucasDerivST
  rfl

/-- Evaluation of `lucasDerivST` at `x = 0`. -/
@[simp]
theorem lucasDerivST_zero (s t : ℂ) (f : ℂ → ℂ) : lucasDerivST s t f 0 = deriv f 0 :=
  lucasDeriv_zero _ _ f

/-- Evaluation of `lucasDerivST` away from `x = 0`. -/
theorem lucasDerivST_of_ne_zero (s t : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    lucasDerivST s t f x =
      (f (lucasRootPlus s t * x) - f (lucasRootMinus s t * x)) /
        ((lucasRootPlus s t - lucasRootMinus s t) * x) :=
  lucasDeriv_of_ne_zero _ _ f hx

/-- Congruence of `lucasDeriv` for equal functions. -/
theorem lucasDeriv_congr {φ ϕ : 𝕜} {f g : 𝕜 → 𝕜} (h : ∀ y, f y = g y) (x : 𝕜) :
    lucasDeriv φ ϕ f x = lucasDeriv φ ϕ g x := by
  simp only [show f = g from funext h]

/-- Constant functions have zero Lucas derivative. -/
@[simp]
theorem lucasDeriv_const (φ ϕ c x : 𝕜) : lucasDeriv φ ϕ (fun _ ↦ c) x = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [lucasDeriv_of_ne_zero _ _ _ hx]

/-- Additivity of `lucasDeriv` away from zero. -/
theorem lucasDeriv_add_of_ne_zero (φ ϕ : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ f t + g t) x = lucasDeriv φ ϕ f x + lucasDeriv φ ϕ g x := by
  simp only [lucasDeriv_of_ne_zero _ _ _ hx, ← add_div]
  congr 1
  ring

/-- Additivity of `lucasDeriv` everywhere when `f` and `g` are differentiable at `0`. -/
theorem lucasDeriv_add (φ ϕ : 𝕜) {f g : 𝕜 → 𝕜} (hf0 : DifferentiableAt 𝕜 f 0)
    (hg0 : DifferentiableAt 𝕜 g 0) (x : 𝕜) :
    lucasDeriv φ ϕ (fun t ↦ f t + g t) x = lucasDeriv φ ϕ f x + lucasDeriv φ ϕ g x := by
  by_cases hx : x = 0
  · subst hx
    simp only [lucasDeriv_zero]
    exact deriv_add hf0 hg0
  · exact lucasDeriv_add_of_ne_zero φ ϕ f g hx

/-- Subtractivity of `lucasDeriv` away from zero. -/
theorem lucasDeriv_sub_of_ne_zero (φ ϕ : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ f t - g t) x = lucasDeriv φ ϕ f x - lucasDeriv φ ϕ g x := by
  simp only [lucasDeriv_of_ne_zero _ _ _ hx, ← sub_div]
  congr 1
  ring

/-- Subtractivity of `lucasDeriv` everywhere when `f` and `g` are differentiable at `0`. -/
theorem lucasDeriv_sub (φ ϕ : 𝕜) {f g : 𝕜 → 𝕜} (hf0 : DifferentiableAt 𝕜 f 0)
    (hg0 : DifferentiableAt 𝕜 g 0) (x : 𝕜) :
    lucasDeriv φ ϕ (fun t ↦ f t - g t) x = lucasDeriv φ ϕ f x - lucasDeriv φ ϕ g x := by
  by_cases hx : x = 0
  · subst hx
    simp only [lucasDeriv_zero]
    exact deriv_sub hf0 hg0
  · exact lucasDeriv_sub_of_ne_zero φ ϕ f g hx

/-- Negation rule for `lucasDeriv`. -/
theorem lucasDeriv_neg (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    lucasDeriv φ ϕ (fun t ↦ -f t) x = -lucasDeriv φ ϕ f x := by
  by_cases hx : x = 0
  · subst hx
    simp only [lucasDeriv_zero]
    exact deriv.fun_neg
  · simp only [lucasDeriv_of_ne_zero _ _ _ hx, ← neg_div]
    congr 1
    ring

/-- Left scalar linearity of `lucasDeriv` everywhere (`deriv_const_mul_field` needs no extra
differentiability). -/
theorem lucasDeriv_const_mul (φ ϕ c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    lucasDeriv φ ϕ (fun t ↦ c * f t) x = c * lucasDeriv φ ϕ f x := by
  by_cases hx : x = 0
  · subst hx
    simp only [lucasDeriv_zero]
    exact deriv_const_mul_field c
  · simp only [lucasDeriv_of_ne_zero _ _ _ hx, ← mul_sub, mul_div_assoc']

/-- Right scalar linearity of `lucasDeriv` everywhere. -/
theorem lucasDeriv_mul_const (φ ϕ c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    lucasDeriv φ ϕ (fun t ↦ f t * c) x = lucasDeriv φ ϕ f x * c := by
  simp only [mul_comm _ c]
  exact lucasDeriv_const_mul φ ϕ c f x

/-- Finite-sum linearity of `lucasDeriv` away from zero. -/
theorem lucasDeriv_sum_of_ne_zero {ι : Type*} (s : Finset ι) (φ ϕ : 𝕜) (f : ι → 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, lucasDeriv φ ϕ (f i) x := by
  simp only [lucasDeriv_of_ne_zero _ _ _ hx, ← Finset.sum_sub_distrib, ← Finset.sum_div]

/-- Finite-sum linearity of `lucasDeriv` everywhere when each summand is differentiable at `0`. -/
theorem lucasDeriv_sum {ι : Type*} (s : Finset ι) (φ ϕ : 𝕜) (f : ι → 𝕜 → 𝕜)
    (hf0 : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) 0) (x : 𝕜) :
    lucasDeriv φ ϕ (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, lucasDeriv φ ϕ (f i) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [lucasDeriv_zero]
    have hfun : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
    rw [hfun]
    exact (HasDerivAt.sum fun i hi ↦ (hf0 i hi).hasDerivAt).deriv
  · exact lucasDeriv_sum_of_ne_zero s φ ϕ f hx

/-- First Lucas product rule away from zero:
`D(fg)(x) = f(φ x) Dg(x) + g(ϕ x) Df(x)`. -/
theorem lucasDeriv_mul_fst_of_ne_zero (φ ϕ : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ f t * g t) x =
      f (φ * x) * lucasDeriv φ ϕ g x + g (ϕ * x) * lucasDeriv φ ϕ f x := by
  simp only [lucasDeriv_of_ne_zero _ _ _ hx]
  by_cases heq : φ = ϕ
  · subst heq; simp
  · field_simp [sub_ne_zero.mpr heq, hx]
    ring

/-- First Lucas product rule everywhere when `f, g` are differentiable at `0`. -/
theorem lucasDeriv_mul_fst (φ ϕ : 𝕜) {f g : 𝕜 → 𝕜} (hf0 : DifferentiableAt 𝕜 f 0)
    (hg0 : DifferentiableAt 𝕜 g 0) (x : 𝕜) :
    lucasDeriv φ ϕ (fun t ↦ f t * g t) x =
      f (φ * x) * lucasDeriv φ ϕ g x + g (ϕ * x) * lucasDeriv φ ϕ f x := by
  by_cases hx : x = 0
  · subst hx
    simp only [lucasDeriv_zero, mul_zero]
    change deriv (f * g) 0 = _
    rw [(hf0.hasDerivAt.mul hg0.hasDerivAt).deriv]
    ring
  · exact lucasDeriv_mul_fst_of_ne_zero φ ϕ f g hx

/-- Second Lucas product rule away from zero:
`D(fg)(x) = f(ϕ x) Dg(x) + g(φ x) Df(x)`. -/
theorem lucasDeriv_mul_snd_of_ne_zero (φ ϕ : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ f t * g t) x =
      f (ϕ * x) * lucasDeriv φ ϕ g x + g (φ * x) * lucasDeriv φ ϕ f x := by
  rw [← lucasDeriv_swap φ ϕ (fun t ↦ f t * g t) x, lucasDeriv_mul_fst_of_ne_zero ϕ φ f g hx,
    lucasDeriv_swap ϕ φ g x, lucasDeriv_swap ϕ φ f x]

/-- Second Lucas product rule everywhere when `f, g` are differentiable at `0`. -/
theorem lucasDeriv_mul_snd (φ ϕ : 𝕜) {f g : 𝕜 → 𝕜} (hf0 : DifferentiableAt 𝕜 f 0)
    (hg0 : DifferentiableAt 𝕜 g 0) (x : 𝕜) :
    lucasDeriv φ ϕ (fun t ↦ f t * g t) x =
      f (ϕ * x) * lucasDeriv φ ϕ g x + g (φ * x) * lucasDeriv φ ϕ f x := by
  by_cases hx : x = 0
  · subst hx
    simp only [lucasDeriv_zero, mul_zero]
    change deriv (f * g) 0 = _
    rw [(hf0.hasDerivAt.mul hg0.hasDerivAt).deriv]
    ring
  · exact lucasDeriv_mul_snd_of_ne_zero φ ϕ f g hx

/-- First Lucas quotient rule away from zero. -/
theorem lucasDeriv_div_fst_of_ne_zero (φ ϕ : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hg1 : g (φ * x) ≠ 0) (hg2 : g (ϕ * x) ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ f t / g t) x =
      (g (φ * x) * lucasDeriv φ ϕ f x - f (φ * x) * lucasDeriv φ ϕ g x) /
        (g (φ * x) * g (ϕ * x)) := by
  simp only [lucasDeriv_of_ne_zero _ _ _ hx]
  by_cases heq : φ = ϕ
  · subst heq; simp
  · field_simp [sub_ne_zero.mpr heq, hx, hg1, hg2]
    have hg2' : g (x * ϕ) ≠ 0 := by rwa [mul_comm]
    rw [eq_div_iff hg2', sub_mul, div_mul_cancel₀ _ hg2']
    ring

/-- First Lucas quotient rule everywhere when `f, g` are differentiable at `0` and denominators
are nonzero. -/
theorem lucasDeriv_div_fst (φ ϕ : 𝕜) {f g : 𝕜 → 𝕜} (hf0 : DifferentiableAt 𝕜 f 0)
    (hg0 : DifferentiableAt 𝕜 g 0) {x : 𝕜} (hg1 : g (φ * x) ≠ 0) (hg2 : g (ϕ * x) ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ f t / g t) x =
      (g (φ * x) * lucasDeriv φ ϕ f x - f (φ * x) * lucasDeriv φ ϕ g x) /
        (g (φ * x) * g (ϕ * x)) := by
  by_cases hx : x = 0
  · subst hx
    simp only [lucasDeriv_zero, mul_zero] at hg1 ⊢
    change deriv (f / g) 0 = _
    rw [(hf0.hasDerivAt.div hg0.hasDerivAt hg1).deriv, sq]
    ring
  · exact lucasDeriv_div_fst_of_ne_zero φ ϕ f g hx hg1 hg2

/-- Second Lucas quotient rule away from zero. -/
theorem lucasDeriv_div_snd_of_ne_zero (φ ϕ : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hg1 : g (φ * x) ≠ 0) (hg2 : g (ϕ * x) ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ f t / g t) x =
      (g (ϕ * x) * lucasDeriv φ ϕ f x - f (ϕ * x) * lucasDeriv φ ϕ g x) /
        (g (φ * x) * g (ϕ * x)) := by
  rw [← lucasDeriv_swap φ ϕ (fun t ↦ f t / g t) x,
    lucasDeriv_div_fst_of_ne_zero ϕ φ f g hx hg2 hg1,
    lucasDeriv_swap ϕ φ f x, lucasDeriv_swap ϕ φ g x,
    mul_comm (g (ϕ * x)) (g (φ * x))]

/-- Second Lucas quotient rule everywhere when `f, g` are differentiable at `0` and denominators
are nonzero. -/
theorem lucasDeriv_div_snd (φ ϕ : 𝕜) {f g : 𝕜 → 𝕜} (hf0 : DifferentiableAt 𝕜 f 0)
    (hg0 : DifferentiableAt 𝕜 g 0) {x : 𝕜} (hg1 : g (φ * x) ≠ 0) (hg2 : g (ϕ * x) ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ f t / g t) x =
      (g (ϕ * x) * lucasDeriv φ ϕ f x - f (ϕ * x) * lucasDeriv φ ϕ g x) /
        (g (φ * x) * g (ϕ * x)) := by
  by_cases hx : x = 0
  · subst hx
    simp only [lucasDeriv_zero, mul_zero] at hg1 ⊢
    change deriv (f / g) 0 = _
    rw [(hf0.hasDerivAt.div hg0.hasDerivAt hg1).deriv, sq]
    ring
  · exact lucasDeriv_div_snd_of_ne_zero φ ϕ f g hx hg1 hg2

/-- Lucas reciprocal rule away from zero. -/
theorem lucasDeriv_inv_of_ne_zero (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hf1 : f (φ * x) ≠ 0) (hf2 : f (ϕ * x) ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ (f t)⁻¹) x = -lucasDeriv φ ϕ f x / (f (φ * x) * f (ϕ * x)) := by
  simpa only [one_div, lucasDeriv_const, mul_zero, zero_sub, one_mul] using
    lucasDeriv_div_fst_of_ne_zero φ ϕ (fun _ ↦ 1) f hx hf1 hf2

/-- Scaling rule `lucasDeriv φ ϕ (fun t ↦ f (c * t)) x = c * lucasDeriv φ ϕ f (c * x)` away from
zero. -/
theorem lucasDeriv_comp_mul_left_of_ne_zero (φ ϕ c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lucasDeriv φ ϕ (fun t ↦ f (c * t)) x = c * lucasDeriv φ ϕ f (c * x) := by
  by_cases hc : c = 0
  · subst hc; simp [lucasDeriv_of_ne_zero _ _ _ hx]
  · rw [lucasDeriv_of_ne_zero _ _ _ hx, lucasDeriv_of_ne_zero _ _ _ (mul_ne_zero hc hx)]
    rw [mul_left_comm φ c x, mul_left_comm ϕ c x]
    by_cases heq : φ = ϕ
    · subst heq; simp
    · field_simp [sub_ne_zero.mpr heq, hc, hx]

/-- Scaling rule everywhere when `f` is differentiable at `0`. -/
theorem lucasDeriv_comp_mul_left (φ ϕ c : 𝕜) {f : 𝕜 → 𝕜} (hf0 : DifferentiableAt 𝕜 f 0) (x : 𝕜) :
    lucasDeriv φ ϕ (fun t ↦ f (c * t)) x = c * lucasDeriv φ ϕ f (c * x) := by
  by_cases hx : x = 0
  · subst hx
    simp only [lucasDeriv_zero, mul_zero]
    have hf0' : HasDerivAt f (deriv f 0) (c * 0) := by
      simpa only [mul_zero] using hf0.hasDerivAt
    have hmul : HasDerivAt (fun t : 𝕜 ↦ c * t) c 0 := by
      simpa using (hasDerivAt_id' (0 : 𝕜)).const_mul c
    have hcomp : HasDerivAt (fun t ↦ f (c * t)) (deriv f 0 * c) 0 :=
      hf0'.comp 0 hmul
    rw [hcomp.deriv, mul_comm]
  · exact lucasDeriv_comp_mul_left_of_ne_zero φ ϕ c f hx

/-- Monomial Lucas derivative rule: for `φ ≠ ϕ`,
`lucasDeriv φ ϕ (fun t ↦ t ^ n) x = lucasU (φ + ϕ) (φ * ϕ) n * x ^ (n - 1)`. -/
theorem lucasDeriv_pow {φ ϕ : 𝕜} (hne : φ ≠ ϕ) (n : ℕ) (x : 𝕜) :
    lucasDeriv φ ϕ (fun t ↦ t ^ n) x = lucasU (φ + ϕ) (φ * ϕ) n * x ^ (n - 1) := by
  by_cases hx : x = 0
  · subst hx
    rw [lucasDeriv_zero]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp
  · rw [lucasDeriv_of_ne_zero _ _ _ hx]
    rcases n with _ | n
    · simp
    · have hsub := sub_mul_lucasU_eq_sub_pow φ ϕ (n + 1)
      have hpow : (φ * x) ^ (n + 1) - (ϕ * x) ^ (n + 1) =
          (φ ^ (n + 1) - ϕ ^ (n + 1)) * x ^ (n + 1) := by
        rw [mul_pow, mul_pow]
        ring
      rw [hpow, ← hsub, Nat.add_sub_cancel, pow_succ]
      field_simp [sub_ne_zero.mpr hne, hx]

/-- Falling Lucastorial product `∏_{j=0}^{k-1} lucasU p q (n - j)` in a commutative ring `R`. -/
def lucasFalling {R : Type*} [CommRing R] (p q : R) (n : ℕ) : ℕ → R
  | 0 => 1
  | k + 1 => lucasFalling p q n k * lucasU p q (n - k)

/-- Base case `lucasFalling p q n 0 = 1`. -/
@[simp]
theorem lucasFalling_zero {R : Type*} [CommRing R] (p q : R) (n : ℕ) :
    lucasFalling p q n 0 = 1 := by
  unfold lucasFalling
  rfl

/-- Step recurrence for `lucasFalling`. -/
theorem lucasFalling_succ {R : Type*} [CommRing R] (p q : R) (n k : ℕ) :
    lucasFalling p q n (k + 1) = lucasFalling p q n k * lucasU p q (n - k) := by
  conv_lhs => unfold lucasFalling

/-- Vanishing of `lucasFalling p q n k` for `n < k`. -/
@[simp]
theorem lucasFalling_eq_zero_of_lt {R : Type*} [CommRing R] (p q : R) {n k : ℕ} (h : n < k) :
    lucasFalling p q n k = 0 := by
  induction k with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ k ih =>
    rw [lucasFalling_succ]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with rfl | hlt
    · simp
    · rw [ih hlt, zero_mul]

/-- Factorial identity `lucasFalling p q n k * lucasFactorial p q (n - k) = lucasFactorial p q n`
for `k ≤ n`. -/
theorem lucasFalling_mul_lucasFactorial {R : Type*} [CommRing R] (p q : R) {n k : ℕ}
    (h : k ≤ n) :
    lucasFalling p q n k * lucasFactorial p q (n - k) = lucasFactorial p q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le h
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [lucasFalling_succ, mul_assoc, hsub, mul_comm (lucasU p q _), ← lucasFactorial_succ,
      ← hsub, ih hkn]

/-- Quotient representation of `lucasFalling` over a field `K` when `k ≤ n` and
`lucasFactorial p q (n - k) ≠ 0`. -/
theorem lucasFalling_eq_div {K : Type*} [Field K] {p q : K} {n k : ℕ} (h : k ≤ n)
    (hfac : lucasFactorial p q (n - k) ≠ 0) :
    lucasFalling p q n k = lucasFactorial p q n / lucasFactorial p q (n - k) := by
  rw [eq_div_iff hfac]
  exact lucasFalling_mul_lucasFactorial p q h

/-- Iterated Lucas derivative of a monomial: for `φ ≠ ϕ` and all `k, n : ℕ`,
`(lucasDeriv φ ϕ)^[k] (fun t ↦ t ^ n) x = lucasFalling (φ + ϕ) (φ * ϕ) n k * x ^ (n - k)`. -/
theorem lucasDeriv_iterate_pow {φ ϕ : 𝕜} (hne : φ ≠ ϕ) (n k : ℕ) (x : 𝕜) :
    (lucasDeriv φ ϕ)^[k] (fun t ↦ t ^ n) x = lucasFalling (φ + ϕ) (φ * ϕ) n k * x ^ (n - k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (lucasDeriv φ ϕ)^[k] (fun t : 𝕜 ↦ t ^ n) =
        fun t ↦ lucasFalling (φ + ϕ) (φ * ϕ) n k * t ^ (n - k) :=
      funext ih
    rw [hfun, lucasDeriv_const_mul, lucasDeriv_pow hne (n - k) x, lucasFalling_succ]
    rw [show n - k - 1 = n - (k + 1) by omega]
    ring

/-- Factorial quotient form of the iterated monomial Lucas derivative: for `φ ≠ ϕ`, `k ≤ n`, and
`lucasFactorial (φ + ϕ) (φ * ϕ) (n - k) ≠ 0`,
`(lucasDeriv φ ϕ)^[k] (fun t ↦ t ^ n) x` equals
`(lucasFactorial (φ + ϕ) (φ * ϕ) n / lucasFactorial (φ + ϕ) (φ * ϕ) (n - k)) * x ^ (n - k)`. -/
theorem lucasDeriv_iterate_pow_eq_div {φ ϕ : 𝕜} (hne : φ ≠ ϕ) {n k : ℕ} (h : k ≤ n)
    (hfac : lucasFactorial (φ + ϕ) (φ * ϕ) (n - k) ≠ 0) (x : 𝕜) :
    (lucasDeriv φ ϕ)^[k] (fun t ↦ t ^ n) x =
      (lucasFactorial (φ + ϕ) (φ * ϕ) n / lucasFactorial (φ + ϕ) (φ * ϕ) (n - k)) *
        x ^ (n - k) := by
  rw [lucasDeriv_iterate_pow hne n k x, lucasFalling_eq_div h hfac]

end LucasDeriv

/-! ### 2.3 The Lucas Integral, Fundamental Theorem, and Integration by Parts -/

section LucasIntegral

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The definite Lucas integral from `0` to `a`:
`lucasIntegral φ ϕ f a` is
`(φ - ϕ) * a * ∑' k : ℕ, (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a)`,
converging geometrically when `‖ϕ‖ < ‖φ‖`. -/
noncomputable def lucasIntegral (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) : 𝕜 :=
  (φ - ϕ) * a * ∑' k : ℕ, (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a)

/-- Definitional formula for `lucasIntegral`. -/
theorem lucasIntegral_def (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    lucasIntegral φ ϕ f a =
      (φ - ϕ) * a * ∑' k : ℕ, (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a) := by
  unfold lucasIntegral
  rfl

/-- Evaluation of `lucasIntegral` at `a = 0`. -/
@[simp]
theorem lucasIntegral_zero_right (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) : lucasIntegral φ ϕ f 0 = 0 := by
  simp [lucasIntegral_def]

/-- Definite Lucas integral over `[a, b]`:
`lucasIntegralInterval φ ϕ f a b = lucasIntegral φ ϕ f b - lucasIntegral φ ϕ f a`. -/
noncomputable def lucasIntegralInterval (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) : 𝕜 :=
  lucasIntegral φ ϕ f b - lucasIntegral φ ϕ f a

/-- Definitional formula for `lucasIntegralInterval`. -/
theorem lucasIntegralInterval_def (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) :
    lucasIntegralInterval φ ϕ f a b = lucasIntegral φ ϕ f b - lucasIntegral φ ϕ f a := by
  unfold lucasIntegralInterval
  rfl

/-- Combined single-series formula for `lucasIntegralInterval` when both endpoint series
converge. -/
theorem lucasIntegralInterval_eq_tsum (φ ϕ : 𝕜) (f : 𝕜 → 𝕜) {a b : 𝕜}
    (ha : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a))
    (hb : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * b)) :
    lucasIntegralInterval φ ϕ f a b =
      (φ - ϕ) *
        ∑' k : ℕ,
          (b * f (b * (ϕ ^ k / φ ^ (k + 1))) - a * f (a * (ϕ ^ k / φ ^ (k + 1)))) *
            (ϕ ^ k / φ ^ (k + 1)) := by
  rw [lucasIntegralInterval_def, lucasIntegral_def, lucasIntegral_def,
    mul_assoc (φ - ϕ) b, mul_assoc (φ - ϕ) a, ← mul_sub,
    ← tsum_mul_left, ← tsum_mul_left, ← (hb.mul_left b).tsum_sub (ha.mul_left a)]
  refine congrArg ((φ - ϕ) * ·) (tsum_congr fun k ↦ ?_)
  simp only [mul_comm (ϕ ^ k / φ ^ (k + 1))]
  ring

/-- Bridge between `lucasIntegral φ ϕ` and `QCalculus.jacksonIntegral (ϕ / φ)` when `φ ≠ 0`. -/
theorem lucasIntegral_eq_mul_jacksonIntegral {φ ϕ : 𝕜} (hφ : φ ≠ 0) (f : 𝕜 → 𝕜) (a : 𝕜) :
    lucasIntegral φ ϕ f a = φ * QCalculus.jacksonIntegral (ϕ / φ) f (a / φ) := by
  rw [lucasIntegral_def, QCalculus.jacksonIntegral_def,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have harg : (ϕ ^ k / φ ^ (k + 1)) * a = (a / φ) * (ϕ / φ) ^ k := by
    rw [div_pow, pow_succ]
    field_simp [hφ]
  rw [harg, div_pow, pow_succ]
  field_simp [hφ]

/-- Additivity of `lucasIntegral` for summable series. -/
theorem lucasIntegral_add (φ ϕ : 𝕜) {f g : 𝕜 → 𝕜} {a : 𝕜}
    (hf : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a))
    (hg : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * g ((ϕ ^ k / φ ^ (k + 1)) * a)) :
    lucasIntegral φ ϕ (fun x ↦ f x + g x) a = lucasIntegral φ ϕ f a + lucasIntegral φ ϕ g a := by
  simp only [lucasIntegral_def, mul_add]
  rw [hf.tsum_add hg, mul_add]

/-- Additivity of `lucasIntegralInterval` for summable series. -/
theorem lucasIntegralInterval_add (φ ϕ : 𝕜) {f g : 𝕜 → 𝕜} {a b : 𝕜}
    (hfa : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a))
    (hfb : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * b))
    (hga : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * g ((ϕ ^ k / φ ^ (k + 1)) * a))
    (hgb : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * g ((ϕ ^ k / φ ^ (k + 1)) * b)) :
    lucasIntegralInterval φ ϕ (fun x ↦ f x + g x) a b =
      lucasIntegralInterval φ ϕ f a b + lucasIntegralInterval φ ϕ g a b := by
  simp only [lucasIntegralInterval_def]
  rw [lucasIntegral_add φ ϕ hfb hgb, lucasIntegral_add φ ϕ hfa hga]
  ring

/-- Scalar multiplication of `lucasIntegral`. -/
theorem lucasIntegral_const_mul (φ ϕ c : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    lucasIntegral φ ϕ (fun x ↦ c * f x) a = c * lucasIntegral φ ϕ f a := by
  simp only [lucasIntegral_def]
  rw [show (fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * (c * f ((ϕ ^ k / φ ^ (k + 1)) * a))) =
      fun k : ℕ ↦ c * ((ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a)) by
    funext k; ring]
  rw [tsum_mul_left]
  ring

/-- Differentiation of the Lucas integral: for `φ ≠ 0`, `φ ≠ ϕ`, `a ≠ 0`, and summable
series `∑ (ϕ / φ) ^ k * f (a * (ϕ / φ) ^ k)`, `lucasDeriv φ ϕ (lucasIntegral φ ϕ f) a = f a`. -/
theorem lucasDeriv_lucasIntegral {φ ϕ : 𝕜} (hφ : φ ≠ 0) (hne : φ ≠ ϕ) (f : 𝕜 → 𝕜) {a : 𝕜}
    (ha : a ≠ 0) (hs : Summable fun k : ℕ ↦ (ϕ / φ) ^ k * f (a * (ϕ / φ) ^ k)) :
    lucasDeriv φ ϕ (lucasIntegral φ ϕ f) a = f a := by
  have hq1 : ϕ / φ ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hφ).mp h).symm
  have hsub : φ - ϕ ≠ 0 := sub_ne_zero.mpr hne
  have hder := QCalculus.qDeriv_jacksonIntegral hq1 f ha hs
  rw [QCalculus.qDeriv_of_ne_zero ha] at hder
  rw [lucasDeriv_of_ne_zero _ _ _ ha, lucasIntegral_eq_mul_jacksonIntegral hφ f (φ * a),
    lucasIntegral_eq_mul_jacksonIntegral hφ f (ϕ * a), mul_div_cancel_left₀ a hφ,
    show ϕ * a / φ = (ϕ / φ) * a by ring, ← mul_sub]
  have h1q : 1 - ϕ / φ ≠ 0 := sub_ne_zero.mpr hq1.symm
  calc
    φ * (QCalculus.jacksonIntegral (ϕ / φ) f a -
        QCalculus.jacksonIntegral (ϕ / φ) f ((ϕ / φ) * a)) / ((φ - ϕ) * a)
      = (QCalculus.jacksonIntegral (ϕ / φ) f a -
          QCalculus.jacksonIntegral (ϕ / φ) f ((ϕ / φ) * a)) / ((1 - ϕ / φ) * a) := by
        field_simp [hφ, hsub, h1q, ha]
    _ = f a := hder

/-- Finite-sum telescoping identity for the Fundamental Theorem of Lucas-calculus when `φ ≠ 0`. -/
theorem sum_range_lucasDeriv_eq {φ ϕ : 𝕜} (hφ : φ ≠ 0) (F : 𝕜 → 𝕜) (a : 𝕜) (N : ℕ) :
    (φ - ϕ) * a *
        ∑ k ∈ Finset.range N, (ϕ ^ k / φ ^ (k + 1)) * lucasDeriv φ ϕ F ((ϕ ^ k / φ ^ (k + 1)) * a) =
      F a - F ((ϕ / φ) ^ N * a) := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Finset.mul_sum]
    have hterm : ∀ k : ℕ,
        (φ - ϕ) * a * ((ϕ ^ k / φ ^ (k + 1)) * lucasDeriv φ ϕ F ((ϕ ^ k / φ ^ (k + 1)) * a)) =
          F ((ϕ / φ) ^ k * a) - F ((ϕ / φ) ^ (k + 1) * a) := by
      intro k
      by_cases hk : ϕ ^ k / φ ^ (k + 1) = 0
      · have hϕ0 : ϕ = 0 := by
          rcases div_eq_zero_iff.mp hk with h1 | h2
          · exact pow_eq_zero_iff'.mp h1 |>.1
          · exact absurd (pow_eq_zero_iff'.mp h2 |>.1) hφ
        subst hϕ0
        rcases k with _ | k
        · simp only [pow_zero, zero_add, pow_one, one_div] at hk
          exact absurd hk (inv_ne_zero hφ)
        · simp [zero_pow (Nat.succ_ne_zero k)]
      · have hx : (ϕ ^ k / φ ^ (k + 1)) * a ≠ 0 := mul_ne_zero hk ha
        rw [lucasDeriv_of_ne_zero _ _ _ hx]
        have harg1 : φ * ((ϕ ^ k / φ ^ (k + 1)) * a) = (ϕ / φ) ^ k * a := by
          rw [div_pow, pow_succ]
          field_simp [hφ]
        have harg2 : ϕ * ((ϕ ^ k / φ ^ (k + 1)) * a) = (ϕ / φ) ^ (k + 1) * a := by
          rw [div_pow, pow_succ ϕ k, pow_succ φ k]
          field_simp [hφ]
        rw [harg1, harg2]
        by_cases heq : φ = ϕ
        · subst heq; simp [div_self hφ]
        · rcases k with _ | k
          · simp only [pow_zero, zero_add, pow_one, one_div]
            field_simp [sub_ne_zero.mpr heq, hφ, ha]
          · have hϕ0 : ϕ ≠ 0 := fun h0 ↦ hk (by simp [h0])
            field_simp [sub_ne_zero.mpr heq, hφ, ha, hk]
    calc
      ∑ k ∈ Finset.range N,
          (φ - ϕ) * a *
            ((ϕ ^ k / φ ^ (k + 1)) * lucasDeriv φ ϕ F ((ϕ ^ k / φ ^ (k + 1)) * a))
        = ∑ k ∈ Finset.range N, (F ((ϕ / φ) ^ k * a) - F ((ϕ / φ) ^ (k + 1) * a)) :=
          Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = F ((ϕ / φ) ^ 0 * a) - F ((ϕ / φ) ^ N * a) :=
          Finset.sum_range_sub' (fun k ↦ F ((ϕ / φ) ^ k * a)) N
      _ = F a - F ((ϕ / φ) ^ N * a) := by simp

/-- Convergence to `deriv F 0` for `lucasDeriv φ ϕ F x` as `x → 0` when `φ ≠ ϕ` and `F` is
differentiable at `0`. -/
theorem tendsto_lucasDeriv_zero {φ ϕ : 𝕜} (hne : φ ≠ ϕ) {F : 𝕜 → 𝕜}
    (hF : DifferentiableAt 𝕜 F 0) :
    Filter.Tendsto (lucasDeriv φ ϕ F) (nhds 0) (nhds (deriv F 0)) := by
  have hsub : φ - ϕ ≠ 0 := sub_ne_zero.mpr hne
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  have hdiff := (hasDerivAt_iff_isLittleO_nhds_zero.mp hF.hasDerivAt).bound
    (show 0 < ε * ‖φ - ϕ‖ / (2 * (‖φ‖ + ‖ϕ‖ + 1)) by positivity)
  simp only [zero_add, smul_eq_mul] at hdiff
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.eventually_nhds_iff.mp hdiff
  have hscale : 0 < δ / (‖φ‖ + ‖ϕ‖ + 1) := by positivity
  refine ⟨δ / (‖φ‖ + ‖ϕ‖ + 1), hscale, fun {x} hx ↦ ?_⟩
  rw [dist_zero_right] at hx
  rw [dist_eq_norm]
  by_cases hx0 : x = 0
  · subst hx0; simpa using hε
  · have hlt : ∀ c : 𝕜, ‖c‖ ≤ ‖φ‖ + ‖ϕ‖ + 1 → dist (c * x) 0 < δ := by
      intro c hc
      rw [dist_zero_right, norm_mul]
      calc ‖c‖ * ‖x‖ ≤ (‖φ‖ + ‖ϕ‖ + 1) * ‖x‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg x)
        _ < (‖φ‖ + ‖ϕ‖ + 1) * (δ / (‖φ‖ + ‖ϕ‖ + 1)) :=
          mul_lt_mul_of_pos_left hx (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
    have hφx := hlt φ (by linarith [norm_nonneg ϕ])
    have hϕx := hlt ϕ (by linarith [norm_nonneg φ])
    have h1 := hδ_bound hφx
    have h2 := hδ_bound hϕx
    have heq : lucasDeriv φ ϕ F x - deriv F 0 =
        ((F (φ * x) - F 0 - (φ * x) * deriv F 0) -
          (F (ϕ * x) - F 0 - (ϕ * x) * deriv F 0)) / ((φ - ϕ) * x) := by
      rw [lucasDeriv_of_ne_zero _ _ _ hx0]
      field_simp [hsub, hx0]
      ring
    rw [heq, norm_div, norm_mul]
    have hnum :
        ‖(F (φ * x) - F 0 - (φ * x) * deriv F 0) -
            (F (ϕ * x) - F 0 - (ϕ * x) * deriv F 0)‖ ≤
          ε * ‖φ - ϕ‖ / (2 * (‖φ‖ + ‖ϕ‖ + 1)) * (‖φ * x‖ + ‖ϕ * x‖) :=
      (norm_sub_le _ _).trans (by linarith)
    have hden : 0 < ‖φ - ϕ‖ * ‖x‖ := mul_pos (norm_pos_iff.mpr hsub) (norm_pos_iff.mpr hx0)
    calc
      ‖(F (φ * x) - F 0 - (φ * x) * deriv F 0) -
          (F (ϕ * x) - F 0 - (ϕ * x) * deriv F 0)‖ / (‖φ - ϕ‖ * ‖x‖)
        ≤ (ε * ‖φ - ϕ‖ / (2 * (‖φ‖ + ‖ϕ‖ + 1)) * (‖φ * x‖ + ‖ϕ * x‖)) /
            (‖φ - ϕ‖ * ‖x‖) := div_le_div_of_nonneg_right hnum hden.le
      _ ≤ ε / 2 := by
          rw [norm_mul, norm_mul]
          have hden_pos : 0 < ‖φ‖ + ‖ϕ‖ + 1 := by positivity
          have hφϕ_ne : ‖φ - ϕ‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
          have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
          have hle : (‖φ‖ + ‖ϕ‖) ≤ (‖φ‖ + ‖ϕ‖ + 1) := by linarith
          calc
            ε * ‖φ - ϕ‖ / (2 * (‖φ‖ + ‖ϕ‖ + 1)) * (‖φ‖ * ‖x‖ + ‖ϕ‖ * ‖x‖) /
                (‖φ - ϕ‖ * ‖x‖)
              = (ε / 2) * ((‖φ‖ + ‖ϕ‖) / (‖φ‖ + ‖ϕ‖ + 1)) := by
                field_simp [hφϕ_ne, hx_ne, hden_pos.ne']
            _ ≤ (ε / 2) * 1 := by
                gcongr
                exact (div_le_one hden_pos).mpr hle
            _ = ε / 2 := mul_one _
      _ < ε := half_lt_self hε

/-- **Fundamental Theorem of Lucas-calculus**: general `Tendsto` form for `φ ≠ 0` when the
series converges and `F ((ϕ / φ) ^ N * a) → L`. -/
theorem lucasIntegral_lucasDeriv_of_tendsto {φ ϕ : 𝕜} (hφ : φ ≠ 0) {F : 𝕜 → 𝕜} {a L : 𝕜}
    (hs : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * lucasDeriv φ ϕ F ((ϕ ^ k / φ ^ (k + 1)) * a))
    (hL : Filter.Tendsto (fun N : ℕ ↦ F ((ϕ / φ) ^ N * a)) Filter.atTop (nhds L)) :
    lucasIntegral φ ϕ (lucasDeriv φ ϕ F) a = F a - L := by
  have hs' := hs.mul_left ((φ - ϕ) * a)
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (φ - ϕ) * a * ((ϕ ^ k / φ ^ (k + 1)) * lucasDeriv φ ϕ F ((ϕ ^ k / φ ^ (k + 1)) * a)))
      Filter.atTop (nhds (F a - L)) := by
    refine (tendsto_const_nhds.sub hL).congr fun N ↦ ?_
    rw [← Finset.mul_sum, sum_range_lucasDeriv_eq hφ F a N]
  have htsum := tendsto_nhds_unique hs'.hasSum.tendsto_sum_nat hlim
  rw [lucasIntegral_def, ← tsum_mul_left]
  exact htsum

/-- **Fundamental Theorem of Lucas-calculus** under `ContinuousAt F 0` for any Lucas-integrable
function `f` agreeing with `lucasDeriv φ ϕ F` away from `0`:
`lucasIntegral φ ϕ f a = F a - F 0` whenever `‖ϕ‖ < ‖φ‖`. -/
theorem lucasIntegral_of_continuousAt_zero {φ ϕ : 𝕜} (hlt : ‖ϕ‖ < ‖φ‖) {F f : 𝕜 → 𝕜}
    (hF : ContinuousAt F 0) (hanti : ∀ x ≠ 0, lucasDeriv φ ϕ F x = f x) {a : 𝕜}
    (hs : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a)) :
    lucasIntegral φ ϕ f a = F a - F 0 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hφ : φ ≠ 0 := fun hz ↦ by
      rw [hz, norm_zero] at hlt
      exact (norm_nonneg ϕ).not_gt hlt
    by_cases hϕ : ϕ = 0
    · subst hϕ
      have hterm0 : (0 : 𝕜) ^ 0 / φ ^ 1 * f ((0 ^ 0 / φ ^ 1) * a) =
          (0 : 𝕜) ^ 0 / φ ^ 1 * lucasDeriv φ 0 F ((0 ^ 0 / φ ^ 1) * a) := by
        have hx0 : (0 : 𝕜) ^ 0 / φ ^ 1 * a ≠ 0 := by
          simp only [pow_zero, pow_one]
          exact mul_ne_zero (one_div_ne_zero hφ) ha
        rw [hanti _ hx0]
      have hlhs : lucasIntegral φ 0 f a = φ * a * ((1 / φ) * f (a / φ)) := by
        rw [lucasIntegral_def, sub_zero, tsum_eq_single 0]
        · simp [div_eq_mul_inv, mul_comm]
        · intro k hk
          rcases k with _ | m
          · exact absurd rfl hk
          · simp [zero_pow (Nat.succ_ne_zero m)]
      have hx0 : a / φ ≠ 0 := div_ne_zero ha hφ
      rw [hlhs, ← hanti (a / φ) hx0, lucasDeriv_of_ne_zero φ 0 F hx0, zero_mul, sub_zero]
      field_simp [hφ, ha]
    · have hpt_eq : ∀ k : ℕ,
          (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a) =
            (ϕ ^ k / φ ^ (k + 1)) * lucasDeriv φ ϕ F ((ϕ ^ k / φ ^ (k + 1)) * a) := by
        intro k
        have hx0 : (ϕ ^ k / φ ^ (k + 1)) * a ≠ 0 :=
          mul_ne_zero (div_ne_zero (pow_ne_zero k hϕ) (pow_ne_zero (k + 1) hφ)) ha
        rw [hanti _ hx0]
      have hsF :
          Summable fun k : ℕ ↦
            (ϕ ^ k / φ ^ (k + 1)) * lucasDeriv φ ϕ F ((ϕ ^ k / φ ^ (k + 1)) * a) :=
        hs.congr hpt_eq
      have hq : ‖ϕ / φ‖ < 1 := by
        rw [norm_div]
        exact (div_lt_one (norm_pos_iff.mpr hφ)).mpr hlt
      have harg : Filter.Tendsto (fun N : ℕ ↦ (ϕ / φ) ^ N * a) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const a
      have hftc := lucasIntegral_lucasDeriv_of_tendsto hφ hsF (hF.tendsto.comp harg)
      have hint_eq : lucasIntegral φ ϕ f a = lucasIntegral φ ϕ (lucasDeriv φ ϕ F) a := by
        rw [lucasIntegral_def, lucasIntegral_def]
        exact congrArg ((φ - ϕ) * a * ·) (tsum_congr hpt_eq)
      rwa [hint_eq]

/-- Interval form of the **Fundamental Theorem of Lucas-calculus** under `ContinuousAt F 0` for
any `f` agreeing with `lucasDeriv φ ϕ F` away from `0` and Lucas-integrable at `a` and `b`. -/
theorem lucasIntegralInterval_of_continuousAt_zero {φ ϕ : 𝕜} (hlt : ‖ϕ‖ < ‖φ‖) {F f : 𝕜 → 𝕜}
    (hF : ContinuousAt F 0) (hanti : ∀ x ≠ 0, lucasDeriv φ ϕ F x = f x) {a b : 𝕜}
    (ha : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a))
    (hb : Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * b)) :
    lucasIntegralInterval φ ϕ f a b = F b - F a := by
  rw [lucasIntegralInterval_def, lucasIntegral_of_continuousAt_zero hlt hF hanti hb,
    lucasIntegral_of_continuousAt_zero hlt hF hanti ha]
  ring

/-- **Fundamental Theorem of Lucas-calculus** under `ContinuousAt F 0` with `f = lucasDeriv φ ϕ F`
and summable endpoint series. -/
theorem lucasIntegral_lucasDeriv_of_continuousAt_zero {φ ϕ : 𝕜} (hlt : ‖ϕ‖ < ‖φ‖) {F : 𝕜 → 𝕜}
    (hF : ContinuousAt F 0) {a : 𝕜}
    (hs :
      Summable fun k : ℕ ↦
        (ϕ ^ k / φ ^ (k + 1)) * lucasDeriv φ ϕ F ((ϕ ^ k / φ ^ (k + 1)) * a)) :
    lucasIntegral φ ϕ (lucasDeriv φ ϕ F) a = F a - F 0 :=
  lucasIntegral_of_continuousAt_zero hlt hF (fun _ _ ↦ rfl) hs

/-- Interval form of the **Fundamental Theorem of Lucas-calculus** under `ContinuousAt F 0` with
`f = lucasDeriv φ ϕ F` and summable endpoint series. -/
theorem lucasIntegralInterval_lucasDeriv_of_continuousAt_zero {φ ϕ : 𝕜} (hlt : ‖ϕ‖ < ‖φ‖)
    {F : 𝕜 → 𝕜} (hF : ContinuousAt F 0) {a b : 𝕜}
    (ha :
      Summable fun k : ℕ ↦
        (ϕ ^ k / φ ^ (k + 1)) * lucasDeriv φ ϕ F ((ϕ ^ k / φ ^ (k + 1)) * a))
    (hb :
      Summable fun k : ℕ ↦
        (ϕ ^ k / φ ^ (k + 1)) * lucasDeriv φ ϕ F ((ϕ ^ k / φ ^ (k + 1)) * b)) :
    lucasIntegralInterval φ ϕ (lucasDeriv φ ϕ F) a b = F b - F a :=
  lucasIntegralInterval_of_continuousAt_zero hlt hF (fun _ _ ↦ rfl) ha hb

section CompleteSpace

variable [CompleteSpace 𝕜]

/-- Geometric summability of `lucasIntegral` terms whenever `‖ϕ‖ < ‖φ‖` and `h` has a finite
limit at `0`. -/
theorem summable_lucasIntegral_of_tendsto_zero {φ ϕ : 𝕜} (hlt : ‖ϕ‖ < ‖φ‖) {h : 𝕜 → 𝕜}
    {L : 𝕜} (hh : Filter.Tendsto h (nhds 0) (nhds L)) (a : 𝕜) :
    Summable fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * h ((ϕ ^ k / φ ^ (k + 1)) * a) := by
  have hφ : φ ≠ 0 := fun hz ↦ by
    rw [hz, norm_zero] at hlt
    exact (norm_nonneg ϕ).not_gt hlt
  have hq : ‖ϕ / φ‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hφ)).mpr hlt
  have harg : Filter.Tendsto (fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * a) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun k : ℕ ↦ (ϕ / φ) ^ k * (a / φ)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const (a / φ)
    refine ht.congr fun k ↦ ?_
    rw [div_pow, pow_succ]
    field_simp [hφ]
  have hbdd : ∀ᶠ k : ℕ in Filter.atTop,
      ‖h ((ϕ ^ k / φ ^ (k + 1)) * a)‖ ≤ ‖L‖ + 1 := by
    filter_upwards [(hh.comp harg).eventually (Metric.ball_mem_nhds L one_pos)] with k hk
    change dist (h ((ϕ ^ k / φ ^ (k + 1)) * a)) L < 1 at hk
    rw [dist_eq_norm] at hk
    linarith [norm_le_norm_sub_add (h ((ϕ ^ k / φ ^ (k + 1)) * a)) L]
  refine Summable.of_norm_bounded_eventually
    (g := fun k ↦ ((‖L‖ + 1) * ‖φ‖⁻¹) * ‖ϕ / φ‖ ^ k)
    ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hbdd] with k hk
  rw [norm_mul, norm_div, norm_pow, norm_pow, pow_succ ‖φ‖ k, ← div_div, ← div_pow, ← norm_div]
  calc
    ‖ϕ / φ‖ ^ k / ‖φ‖ * ‖h ((ϕ ^ k / φ ^ (k + 1)) * a)‖
      ≤ ‖ϕ / φ‖ ^ k / ‖φ‖ * (‖L‖ + 1) := by gcongr
    _ = (‖L‖ + 1) * ‖φ‖⁻¹ * ‖ϕ / φ‖ ^ k := by ring

/-- **Fundamental Theorem of Lucas-calculus** for `‖ϕ‖ < ‖φ‖` and `F` differentiable at `0`:
`lucasIntegral φ ϕ (lucasDeriv φ ϕ F) a = F a - F 0`. -/
theorem lucasIntegral_lucasDeriv_of_differentiableAt_zero {φ ϕ : 𝕜} (hlt : ‖ϕ‖ < ‖φ‖)
    {F : 𝕜 → 𝕜} (hF : DifferentiableAt 𝕜 F 0) (a : 𝕜) :
    lucasIntegral φ ϕ (lucasDeriv φ ϕ F) a = F a - F 0 := by
  have hφ : φ ≠ 0 := fun hz ↦ by
    rw [hz, norm_zero] at hlt
    exact (norm_nonneg ϕ).not_gt hlt
  have hne : φ ≠ ϕ := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
  have hq : ‖ϕ / φ‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hφ)).mpr hlt
  have hs := summable_lucasIntegral_of_tendsto_zero hlt (tendsto_lucasDeriv_zero hne hF) a
  have harg : Filter.Tendsto (fun N : ℕ ↦ (ϕ / φ) ^ N * a) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const a
  exact lucasIntegral_lucasDeriv_of_tendsto hφ hs (hF.continuousAt.tendsto.comp harg)

/-- Interval form of the **Fundamental Theorem of Lucas-calculus** for `‖ϕ‖ < ‖φ‖` and `F`
differentiable at `0`: `lucasIntegralInterval φ ϕ (lucasDeriv φ ϕ F) a b = F b - F a`. -/
theorem lucasIntegralInterval_lucasDeriv_of_differentiableAt_zero {φ ϕ : 𝕜} (hlt : ‖ϕ‖ < ‖φ‖)
    {F : 𝕜 → 𝕜} (hF : DifferentiableAt 𝕜 F 0) (a b : 𝕜) :
    lucasIntegralInterval φ ϕ (lucasDeriv φ ϕ F) a b = F b - F a := by
  rw [lucasIntegralInterval_def, lucasIntegral_lucasDeriv_of_differentiableAt_zero hlt hF b,
    lucasIntegral_lucasDeriv_of_differentiableAt_zero hlt hF a]
  ring

/-- **Lucas integration by parts** from `0` to `b`: for `‖ϕ‖ < ‖φ‖` and `f, g` differentiable at
`0`, `∫_0^b (D f)(x) g(ϕ x) d x = (f b g b - f 0 g 0) - ∫_0^b f(φ x) (D g)(x) d x`. -/
theorem lucasIntegral_ibp {φ ϕ : 𝕜} (hlt : ‖ϕ‖ < ‖φ‖) {f g : 𝕜 → 𝕜}
    (hf : DifferentiableAt 𝕜 f 0) (hg : DifferentiableAt 𝕜 g 0) (b : 𝕜) :
    lucasIntegral φ ϕ (fun x ↦ lucasDeriv φ ϕ f x * g (ϕ * x)) b =
      (f b * g b - f 0 * g 0) - lucasIntegral φ ϕ (fun x ↦ f (φ * x) * lucasDeriv φ ϕ g x) b := by
  have hne : φ ≠ ϕ := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
  have h1 : Summable fun k : ℕ ↦
      (ϕ ^ k / φ ^ (k + 1)) *
        (lucasDeriv φ ϕ f (ϕ ^ k / φ ^ (k + 1) * b) * g (ϕ * (ϕ ^ k / φ ^ (k + 1) * b))) := by
    have hmul : Filter.Tendsto (fun x : 𝕜 ↦ ϕ * x) (nhds 0) (nhds 0) := by
      simpa using (Filter.tendsto_id (α := 𝕜) (x := nhds 0)).const_mul ϕ
    have hcomp : Filter.Tendsto (fun x : 𝕜 ↦ g (ϕ * x)) (nhds 0) (nhds (g 0)) :=
      hg.continuousAt.tendsto.comp hmul
    exact summable_lucasIntegral_of_tendsto_zero
      (h := fun x ↦ lucasDeriv φ ϕ f x * g (ϕ * x)) hlt
      ((tendsto_lucasDeriv_zero hne hf).mul hcomp) b
  have h2 : Summable fun k : ℕ ↦
      (ϕ ^ k / φ ^ (k + 1)) *
        (f (φ * (ϕ ^ k / φ ^ (k + 1) * b)) * lucasDeriv φ ϕ g (ϕ ^ k / φ ^ (k + 1) * b)) := by
    have hmul : Filter.Tendsto (fun x : 𝕜 ↦ φ * x) (nhds 0) (nhds 0) := by
      simpa using (Filter.tendsto_id (α := 𝕜) (x := nhds 0)).const_mul φ
    have hcomp : Filter.Tendsto (fun x : 𝕜 ↦ f (φ * x)) (nhds 0) (nhds (f 0)) :=
      hf.continuousAt.tendsto.comp hmul
    exact summable_lucasIntegral_of_tendsto_zero
      (h := fun x ↦ f (φ * x) * lucasDeriv φ ϕ g x) hlt
      (hcomp.mul (tendsto_lucasDeriv_zero hne hg)) b
  have hprod : DifferentiableAt 𝕜 (f * g) 0 := hf.mul hg
  have hftc := lucasIntegral_lucasDeriv_of_differentiableAt_zero hlt hprod b
  have hcongr :
      lucasIntegral φ ϕ (lucasDeriv φ ϕ (f * g)) b =
        lucasIntegral φ ϕ
          (fun x ↦ f (φ * x) * lucasDeriv φ ϕ g x + lucasDeriv φ ϕ f x * g (ϕ * x)) b := by
    rw [lucasIntegral_def, lucasIntegral_def]
    congr 1
    refine tsum_congr fun k ↦ ?_
    change ϕ ^ k / φ ^ (k + 1) * lucasDeriv φ ϕ (fun x ↦ f x * g x) (ϕ ^ k / φ ^ (k + 1) * b) = _
    rw [lucasDeriv_mul_fst φ ϕ hf hg]
    ring
  have hadd := lucasIntegral_add φ ϕ
    (f := fun x ↦ f (φ * x) * lucasDeriv φ ϕ g x)
    (g := fun x ↦ lucasDeriv φ ϕ f x * g (ϕ * x)) h2 h1
  rw [hcongr, hadd] at hftc
  simp only [Pi.mul_apply] at hftc
  generalize lucasIntegral φ ϕ (fun x ↦ lucasDeriv φ ϕ f x * g (ϕ * x)) b = I1 at hftc ⊢
  generalize lucasIntegral φ ϕ (fun x ↦ f (φ * x) * lucasDeriv φ ϕ g x) b = I2 at hftc ⊢
  linear_combination hftc

/-- **Lucas integration by parts** on an interval `[a, b]`: for `‖ϕ‖ < ‖φ‖` and `f, g`
differentiable at `0`,
`∫_a^b (D f)(x) g(ϕ x) d x = (f b g b - f a g a) - ∫_a^b f(φ x) (D g)(x) d x`. -/
theorem lucasIntegralInterval_ibp {φ ϕ : 𝕜} (hlt : ‖ϕ‖ < ‖φ‖) {f g : 𝕜 → 𝕜}
    (hf : DifferentiableAt 𝕜 f 0) (hg : DifferentiableAt 𝕜 g 0) (a b : 𝕜) :
    lucasIntegralInterval φ ϕ (fun x ↦ lucasDeriv φ ϕ f x * g (ϕ * x)) a b =
      (f b * g b - f a * g a) -
        lucasIntegralInterval φ ϕ (fun x ↦ f (φ * x) * lucasDeriv φ ϕ g x) a b := by
  simp only [lucasIntegralInterval_def]
  rw [lucasIntegral_ibp hlt hf hg b, lucasIntegral_ibp hlt hf hg a]
  ring

end CompleteSpace

end LucasIntegral

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

/-- Non-vacuous witness: Fibonacci parameters `(s, t) = (1, 1)` are regular over `ℂ`, have
distinct real roots `horadamRootMinus 1 1 < horadamRootPlus 1 1` with `|ϕ| < |φ|`, and satisfy
the monomial derivative rule for `f(x) = x ^ 3`. -/
example :
    RegularLucasParams 1 1 ∧
      lucasDerivST 1 1 (fun x : ℂ ↦ x ^ 3) 2 = 2 * (2 ^ 2 : ℂ) := by
  refine ⟨regularLucasParams_of_pos_nonneg (s := 1) (t := 1) one_pos zero_le_one, ?_⟩
  have hne : lucasRootPlus 1 1 ≠ lucasRootMinus 1 1 :=
    (lucasRootPlus_ne_lucasRootMinus_iff 1 1).mpr (by norm_num)
  rw [lucasDerivST_def, lucasDeriv_pow hne]
  simp only [lucasRootPlus_add_lucasRootMinus, lucasRootPlus_mul_lucasRootMinus]
  norm_num [lucasU_add_two, lucasU_zero, lucasU_one]

/-- Non-vacuous witness of `lucasIntegralInterval_of_continuousAt_zero` at `F = abs`, which is
continuous at `0` (`ContinuousAt abs 0`) yet not differentiable at `0`: on `[1, 3]` with
`(φ, ϕ) = (2, 1)`, `lucasDeriv 2 1 abs` agrees with `1` on `(0, ∞)` and integrates to
`|3| - |1|`. -/
example :
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧
      lucasIntegralInterval (2 : ℝ) 1 (fun x ↦ lucasDeriv (2 : ℝ) 1 abs x) 1 3 =
        |(3 : ℝ)| - |(1 : ℝ)| := by
  refine ⟨not_differentiableAt_abs_zero, ?_⟩
  have hlt : ‖(1 : ℝ)‖ < ‖(2 : ℝ)‖ := by norm_num
  have hcont : ContinuousAt (abs : ℝ → ℝ) 0 := continuous_abs.continuousAt
  have hsumm : ∀ a : ℝ, Summable fun k : ℕ ↦
      ((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) *
        lucasDeriv (2 : ℝ) 1 abs (((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * a) := by
    intro a
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun k ↦ ?_
    have hpow_pos : (0 : ℝ) < (1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1) := by positivity
    by_cases hx : ((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * a = 0
    · rw [hx, lucasDeriv_zero]
      have hd0 : deriv (abs : ℝ → ℝ) 0 = 0 := by
        rw [deriv_zero_of_not_differentiableAt not_differentiableAt_abs_zero]
      rw [hd0, mul_zero, norm_zero]
      positivity
    · rw [lucasDeriv_of_ne_zero (2 : ℝ) 1 abs hx]
      have hnum :
          |(2 : ℝ) * (((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * a)| -
              |(1 : ℝ) * (((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * a)| =
            ((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * |a| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_of_pos hpow_pos]
        ring
      have hden :
          ((2 : ℝ) - 1) * (((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * a) =
            ((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * a := by
        ring
      have hratio :
          ‖((|2 * (((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * a)| -
                |1 * (((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * a)|) /
              (((2 : ℝ) - 1) * (((1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * a)))‖ ≤ 1 := by
        rw [hnum, hden, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hpow_pos]
        have ha0 : a ≠ 0 := right_ne_zero_of_mul hx
        rw [mul_div_mul_left _ _ hpow_pos.ne', abs_abs, div_self (abs_ne_zero.mpr ha0)]
      rw [norm_mul]
      calc
        ‖(1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)‖ * _
          ≤ ‖(1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)‖ * 1 := by gcongr
        _ = (1 / 2 : ℝ) ^ (k + 1) := by
            rw [mul_one, Real.norm_eq_abs, abs_of_pos hpow_pos, one_pow, one_div_pow]
        _ ≤ (1 / 2 : ℝ) ^ k := by
            rw [pow_succ]
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  exact lucasIntegralInterval_lucasDeriv_of_continuousAt_zero hlt hcont (hsumm 1) (hsumm 3)

/-- Non-tautology negative witness: singular parameters `(s, t) = (1, -1)` are not regular
because `{3}_{1,-1} = 0`. -/
example : ¬ RegularLucasParams 1 (-1) := by
  intro h
  have h3 := h 3 (by norm_num)
  norm_num [lucasU_add_two, lucasU_zero, lucasU_one] at h3

end Papers.arxiv_2601_15272

