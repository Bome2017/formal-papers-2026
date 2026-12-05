module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Scheuerle, "Direct Generation of a
   Somos-4 Sequence from an Algebraic Generating Function", arXiv:2609.15754,
   https://arxiv.org/abs/2609.15754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.StieltjesFraction
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Quadratic Closure of the Recurrent Stieltjes Tail

This module formalizes Subsection 3.2 of Thomas Scheuerle's
preprint *"Direct Generation of a Somos-4 Sequence from an Algebraic Generating Function"*
(`arXiv:2609.15754`), proved under standard Lean axioms.

We define the alternating recurrent tail sequence `tailCoeff`, its nonvanishing recurrence
predicate `IsTailRecurrence`, the formal tail continued fractions `tailFraction`, and the
quadratic coefficient polynomials `tailPolyA`, `tailPolyB`, and `tailPolyC`. After proving
two-step shift invariance, quadratic transport, and the exact Möbius covariance identity, we
establish Proposition `\label{prop:tail-quadratic}` (`tailFraction_quadratic`) together with
branch uniqueness (`eq_tailFraction_of_quadratic`), unconditional nonvanishing over the generic
rational function field `ℚ(b, d, t)` (`isTailRecurrence_generic`), and a concrete rational
witness at `(b, d, t) = (1, 1, 1)`.

## Main declarations

* `Papers.arxiv_2609_15754.tailCoeff`, `Papers.arxiv_2609_15754.IsTailRecurrence`: recursive
  and relational forms of the alternating tail coefficient recurrence.
* `Papers.arxiv_2609_15754.tailFraction`: formal Stieltjes tail fractions `T_n`.
* `Papers.arxiv_2609_15754.tailPolyA`, `Papers.arxiv_2609_15754.tailPolyB`,
  `Papers.arxiv_2609_15754.tailPolyC`, `Papers.arxiv_2609_15754.tailPolyEval`: quadratic tail
  polynomials `\mathcal{A}`, `\mathcal{B}`, `\mathcal{C}` and their evaluation `Q_{b, d}`.
* `Papers.arxiv_2609_15754.two_tail_covariance`: exact two-step Möbius covariance identity.
* `Papers.arxiv_2609_15754.tailFraction_quadratic`,
  `Papers.arxiv_2609_15754.eq_tailFraction_of_quadratic`: quadratic closure of the recurrent tail
  and uniqueness of the formal branch satisfying `T(0) = 1`.
* `Papers.arxiv_2609_15754.isTailRecurrence_generic`,
  `Papers.arxiv_2609_15754.tailFraction_quadratic_generic`,
  `Papers.arxiv_2609_15754.tailFraction_quadratic_rat_one`: generic `ℚ(b, d, t)`
  nondegeneracy and concrete rational witness.

## Source correspondence

* `direct_somos4_algebraic_gf.tex`, Subsection 3.2:
  * `\eqref{eq:tail-fraction}`: `tailFraction`, `tailFraction_shift_eq`.
  * `\eqref{eq:tail-reindexing}`, `\eqref{eq:isolated-tail-recurrence}`: `tailCoeff`,
    `IsTailRecurrence`.
  * `\label{prop:tail-quadratic}` (`\eqref{eq:tail-quadratic}`--`\eqref{eq:tail-C}`):
    `tailPolyA`, `tailPolyB`, `tailPolyC`, `tailFraction_quadratic`,
    `eq_tailFraction_of_quadratic`.
  * `\eqref{eq:tail-extraction}`--`\eqref{eq:two-tail-covariance}`:
    `tailFraction_extraction_mul`, `quadratic_transport`, `two_tail_covariance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_15754

open scoped Polynomial PowerSeries

section TailDefinitions

variable {F : Type*} [Field F]

/-- Zero-indexed sequence `(d_{n + 1})_{n ≥ 0}` of alternating tail Stieltjes coefficients starting
from `b = d_1` and `d = d_2`:
* `tailCoeff b d t 0 = b`, `tailCoeff b d t 1 = d`,
* `tailCoeff b d t (2 * k + 2) = 1 / (d_{2k+1} * d_{2k+2})`,
* `tailCoeff b d t (2 * k + 3) = t / d_{2k+2} + d_{2k+1}`. -/
def tailCoeff (b d t : F) : ℕ → F
  | 0 => b
  | 1 => d
  | n + 2 =>
    if n % 2 = 0 then
      1 / (tailCoeff b d t n * tailCoeff b d t (n + 1))
    else
      t / tailCoeff b d t n + tailCoeff b d t (n - 1)
termination_by n => n

/-- Base case `tailCoeff b d t 0 = b`. -/
@[simp, grind =]
theorem tailCoeff_zero (b d t : F) : tailCoeff b d t 0 = b := by
  rw [tailCoeff]

/-- Base case `tailCoeff b d t 1 = d`. -/
@[simp, grind =]
theorem tailCoeff_one (b d t : F) : tailCoeff b d t 1 = d := by
  rw [tailCoeff]

/-- Odd 1-based step (`2 * k + 2` in 0-indexing):
`tailCoeff b d t (2 * k + 2) = 1 / (tailCoeff b d t (2 * k) * tailCoeff b d t (2 * k + 1))`. -/
theorem tailCoeff_two_mul_add_two (b d t : F) (k : ℕ) :
    tailCoeff b d t (2 * k + 2) =
      1 / (tailCoeff b d t (2 * k) * tailCoeff b d t (2 * k + 1)) := by
  rw [tailCoeff]
  simp

/-- Even 1-based step (`2 * k + 3` in 0-indexing):
`tailCoeff b d t (2 * k + 3) = t / tailCoeff b d t (2 * k + 1) + tailCoeff b d t (2 * k)`. -/
theorem tailCoeff_two_mul_add_three (b d t : F) (k : ℕ) :
    tailCoeff b d t (2 * k + 3) =
      t / tailCoeff b d t (2 * k + 1) + tailCoeff b d t (2 * k) := by
  rw [tailCoeff, ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel]

/-- Nondegenerate alternating tail recurrence on a sequence `seq : ℕ → F`:
`seq 0 = b`, `seq 1 = d`, `seq (2 * k + 2) * seq (2 * k + 1) * seq (2 * k) = 1`, and
`seq (2 * k + 3) = t / seq (2 * k + 1) + seq (2 * k)`.
Note that `seq (2 * k + 2) * seq (2 * k + 1) * seq (2 * k) = 1` automatically forces every
term `seq m` and every two-step denominator `b * d + t` to be nonzero in `F`. -/
def IsTailRecurrence (b d t : F) (seq : ℕ → F) : Prop :=
  seq 0 = b ∧ seq 1 = d ∧
    (∀ k : ℕ, seq (2 * k + 2) * seq (2 * k + 1) * seq (2 * k) = 1) ∧
    (∀ k : ℕ, seq (2 * k + 3) = t / seq (2 * k + 1) + seq (2 * k))

/-- Characterization of `IsTailRecurrence`. -/
@[simp, grind =]
theorem isTailRecurrence_iff {b d t : F} {seq : ℕ → F} :
    IsTailRecurrence b d t seq ↔
      seq 0 = b ∧ seq 1 = d ∧
        (∀ k : ℕ, seq (2 * k + 2) * seq (2 * k + 1) * seq (2 * k) = 1) ∧
        (∀ k : ℕ, seq (2 * k + 3) = t / seq (2 * k + 1) + seq (2 * k)) := by
  rfl

/-- Every term of a sequence satisfying `IsTailRecurrence` is nonzero. -/
theorem IsTailRecurrence.ne_zero {b d t : F} {seq : ℕ → F}
    (hseq : IsTailRecurrence b d t seq) (m : ℕ) : seq m ≠ 0 := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmul := hseq.2.2.1 k
    have hk' : m = 2 * k := by omega
    rw [hk']
    intro hm0
    rw [hm0, mul_zero] at hmul
    exact zero_ne_one hmul
  · have hmul := hseq.2.2.1 k
    rw [hk]
    intro hm0
    rw [hm0, mul_zero, zero_mul] at hmul
    exact zero_ne_one hmul

/-- Nonvanishing of `b` for any `IsTailRecurrence b d t seq`. -/
theorem IsTailRecurrence.head_ne_zero {b d t : F} {seq : ℕ → F}
    (hseq : IsTailRecurrence b d t seq) : b ≠ 0 :=
  hseq.1 ▸ hseq.ne_zero 0

/-- Nonvanishing of `d` for any `IsTailRecurrence b d t seq`. -/
theorem IsTailRecurrence.second_ne_zero {b d t : F} {seq : ℕ → F}
    (hseq : IsTailRecurrence b d t seq) : d ≠ 0 :=
  hseq.2.1 ▸ hseq.ne_zero 1

/-- Nonvanishing of `b * d + t` for any `IsTailRecurrence b d t seq`:
`b * d + t = seq 1 * seq 3 ≠ 0`. -/
theorem IsTailRecurrence.mul_add_ne_zero {b d t : F} {seq : ℕ → F}
    (hseq : IsTailRecurrence b d t seq) : b * d + t ≠ 0 := by
  have hd : d ≠ 0 := hseq.second_ne_zero
  have h1 : seq 1 ≠ 0 := hseq.ne_zero 1
  have h3 : seq 3 ≠ 0 := hseq.ne_zero 3
  have hid : b * d + t = seq 1 * seq 3 := by
    have heq := hseq.2.2.2 0
    simp only [mul_zero, zero_add, hseq.1] at heq
    rw [heq, hseq.2.1]
    field_simp
    ring
  rw [hid]
  exact mul_ne_zero h1 h3

/-- Two-step shift invariance: if `seq` satisfies `IsTailRecurrence b d t`, then
`fun k ↦ seq (k + 2)` satisfies `IsTailRecurrence (1 / (b * d)) (b + t / d) t`. -/
theorem IsTailRecurrence.shift_two {b d t : F} {seq : ℕ → F}
    (hseq : IsTailRecurrence b d t seq) :
    IsTailRecurrence (1 / (b * d)) (b + t / d) t (fun k ↦ seq (k + 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : b ≠ 0 := hseq.head_ne_zero
    have hd : d ≠ 0 := hseq.second_ne_zero
    have hmul := hseq.2.2.1 0
    simp only [mul_zero, zero_add, hseq.1, hseq.2.1] at hmul
    exact eq_div_of_mul_eq (mul_ne_zero hb hd) (by rw [← hmul]; ring)
  · have h3 := hseq.2.2.2 0
    simpa [hseq.1, hseq.2.1, add_comm] using h3
  · intro k
    simpa [show 2 * k + 2 + 2 = 2 * (k + 1) + 2 by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      show 2 * k + 2 = 2 * (k + 1) by omega] using hseq.2.2.1 (k + 1)
  · intro k
    simpa [show 2 * k + 3 + 2 = 2 * (k + 1) + 3 by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      show 2 * k + 2 = 2 * (k + 1) by omega] using hseq.2.2.2 (k + 1)

/-- `tailCoeff b d t` satisfies `IsTailRecurrence b d t` whenever all its terms are nonzero. -/
theorem isTailRecurrence_tailCoeff_of_ne_zero {b d t : F}
    (hne : ∀ m : ℕ, tailCoeff b d t m ≠ 0) :
    IsTailRecurrence b d t (tailCoeff b d t) := by
  refine ⟨tailCoeff_zero b d t, tailCoeff_one b d t, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [tailCoeff_two_mul_add_two]
    have h0 : tailCoeff b d t (2 * k) ≠ 0 := hne (2 * k)
    have h1 : tailCoeff b d t (2 * k + 1) ≠ 0 := hne (2 * k + 1)
    field_simp
  · exact tailCoeff_two_mul_add_three b d t k

/-- A sequence satisfying `IsTailRecurrence b d t` coincides with `tailCoeff b d t`. -/
theorem IsTailRecurrence.eq_tailCoeff {b d t : F} {seq : ℕ → F}
    (hseq : IsTailRecurrence b d t seq) (m : ℕ) : seq m = tailCoeff b d t m := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  rcases m with _ | _ | m
  · exact hseq.1.trans (tailCoeff_zero b d t).symm
  · exact hseq.2.1.trans (tailCoeff_one b d t).symm
  · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm : m + 2 = 2 * k + 2 := by omega
      rw [hm, tailCoeff_two_mul_add_two, ← ih (2 * k) (by omega), ← ih (2 * k + 1) (by omega)]
      have hmul := hseq.2.2.1 k
      have h0 : seq (2 * k) ≠ 0 := hseq.ne_zero (2 * k)
      have h1 : seq (2 * k + 1) ≠ 0 := hseq.ne_zero (2 * k + 1)
      exact eq_div_of_mul_eq (mul_ne_zero h0 h1) (by rw [← hmul]; ring)
    · have hm : m + 2 = 2 * k + 3 := by omega
      rw [hm, tailCoeff_two_mul_add_three, ← ih (2 * k) (by omega),
        ← ih (2 * k + 1) (by omega)]
      exact hseq.2.2.2 k

/-- 1-indexed formal tail continued fraction `T_n(x)` for a sequence `dseq : ℕ → R` (where
`dseq 0 = d_1, dseq 1 = d_2, ...`, using `n = 1` for `T_1`):
`tailFraction dseq n := PowerSeries.stieltjesUnit (fun k ↦ dseq (n - 1 + k))`. -/
noncomputable def tailFraction {R : Type*} [CommRing R] (dseq : ℕ → R) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.stieltjesUnit (fun k ↦ dseq (n - 1 + k))

/-- Definitional expansion of `tailFraction`. -/
theorem tailFraction_def {R : Type*} [CommRing R] (dseq : ℕ → R) (n : ℕ) :
    tailFraction dseq n = PowerSeries.stieltjesUnit (fun k ↦ dseq (n - 1 + k)) := by rfl

/-- Constant term of `tailFraction` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_tailFraction {R : Type*} [CommRing R] (dseq : ℕ → R) (n : ℕ) :
    PowerSeries.constantCoeff (tailFraction dseq n) = 1 := by
  rw [tailFraction_def, PowerSeries.constantCoeff_stieltjesUnit]

/-- Shift relation `T_n * (1 - d_n X T_{n+1}) = 1` (`1 ≤ n`) in `R⟦X⟧`. -/
theorem tailFraction_shift_eq {R : Type*} [CommRing R] (dseq : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    tailFraction dseq n * (1 - PowerSeries.C (dseq (n - 1)) * PowerSeries.X *
        tailFraction dseq (n + 1)) = 1 := by
  have hsh : (fun k ↦ dseq (n + 1 - 1 + k)) = (fun k ↦ dseq (n - 1 + (k + 1))) := by
    ext k
    congr 1
    omega
  rw [tailFraction_def, tailFraction_def, hsh]
  exact PowerSeries.stieltjesUnit_mul_one_sub (fun k ↦ dseq (n - 1 + k))

/-- Multiplicative form of the one-level tail-extraction relation:
`d_n X T_n T_{n+1} = T_n - 1` (`1 ≤ n`). -/
theorem tailFraction_extraction_mul {R : Type*} [CommRing R] (dseq : ℕ → R) {n : ℕ}
    (hn : 1 ≤ n) :
    PowerSeries.C (dseq (n - 1)) * PowerSeries.X * tailFraction dseq n *
        tailFraction dseq (n + 1) =
      tailFraction dseq n - 1 := by
  have h := tailFraction_shift_eq dseq hn
  linear_combination -h

/-- Two-step shift relation for `tailFraction`:
`T_1 * (1 - d_1 X - d_2 X T_3) = 1 - d_2 X T_3`. -/
theorem tailFraction_two_step_mul {R : Type*} [CommRing R] (dseq : ℕ → R) :
    tailFraction dseq 1 *
        (1 - PowerSeries.C (dseq 0) * PowerSeries.X -
          PowerSeries.C (dseq 1) * PowerSeries.X * tailFraction dseq 3) =
      1 - PowerSeries.C (dseq 1) * PowerSeries.X * tailFraction dseq 3 := by
  have h1 := tailFraction_shift_eq dseq (n := 1) (by omega)
  have h2 := tailFraction_shift_eq dseq (n := 2) (by omega)
  simp only [Nat.sub_self] at h1
  simp only [show 2 - 1 = 1 by rfl] at h2
  have hlin :
      tailFraction dseq 1 * (1 - PowerSeries.C (dseq 0) * PowerSeries.X -
        PowerSeries.C (dseq 1) * PowerSeries.X * tailFraction dseq 3) =
      (1 - PowerSeries.C (dseq 1) * PowerSeries.X * tailFraction dseq 3) *
          (tailFraction dseq 1 *
            (1 - PowerSeries.C (dseq 0) * PowerSeries.X * tailFraction dseq 2)) +
        PowerSeries.C (dseq 0) * PowerSeries.X * tailFraction dseq 1 *
          (tailFraction dseq 2 *
            (1 - PowerSeries.C (dseq 1) * PowerSeries.X * tailFraction dseq 3) - 1) := by
    ring
  rw [h1, h2, sub_self, mul_zero, add_zero, mul_one] at hlin
  exact hlin

/-- Two-step shift compatibility: `tailFraction (fun k ↦ dseq (k + 2)) 1 = tailFraction dseq 3`. -/
theorem tailFraction_shift_two {R : Type*} [CommRing R] (dseq : ℕ → R) :
    tailFraction (fun k ↦ dseq (k + 2)) 1 = tailFraction dseq 3 := by
  rw [tailFraction_def, tailFraction_def]
  congr 1
  ext k
  congr 1
  omega

end TailDefinitions

section QuadraticTailPolynomials

variable {R : Type*} [CommRing R]

/-- Leading quadratic coefficient polynomial `(b t + 1) X - b ((b + d) t + 1) X^2` for the
recurrent Stieltjes tail. -/
noncomputable def tailPolyA (b d t : R) : R[X] :=
  Polynomial.C (b * t + 1) * Polynomial.X -
    Polynomial.C (b * ((b + d) * t + 1)) * Polynomial.X ^ 2

/-- Definitional expansion of `tailPolyA`. -/
theorem tailPolyA_def (b d t : R) :
    tailPolyA b d t =
      Polynomial.C (b * t + 1) * Polynomial.X -
        Polynomial.C (b * ((b + d) * t + 1)) * Polynomial.X ^ 2 := by rfl

/-- Middle quadratic coefficient polynomial `b d t X^2 + (-b t + b^2 d + d^2 b - 1) X - b d` for
the recurrent Stieltjes tail. -/
noncomputable def tailPolyB (b d t : R) : R[X] :=
  Polynomial.C (b * d * t) * Polynomial.X ^ 2 +
    Polynomial.C (-b * t + b ^ 2 * d + d ^ 2 * b - 1) * Polynomial.X - Polynomial.C (b * d)

/-- Definitional expansion of `tailPolyB`. -/
theorem tailPolyB_def (b d t : R) :
    tailPolyB b d t =
      Polynomial.C (b * d * t) * Polynomial.X ^ 2 +
        Polynomial.C (-b * t + b ^ 2 * d + d ^ 2 * b - 1) * Polynomial.X -
          Polynomial.C (b * d) := by rfl

/-- Constant quadratic coefficient polynomial `b d - b d^2 X` for the recurrent Stieltjes tail. -/
noncomputable def tailPolyC (b d : R) : R[X] :=
  Polynomial.C (b * d) - Polynomial.C (b * d ^ 2) * Polynomial.X

/-- Definitional expansion of `tailPolyC`. -/
theorem tailPolyC_def (b d : R) :
    tailPolyC b d = Polynomial.C (b * d) - Polynomial.C (b * d ^ 2) * Polynomial.X := by rfl

/-- Quadratic tail evaluation `Q_{b, d}(X, Y) = tailPolyA Y^2 + tailPolyB Y + tailPolyC` in
`R⟦X⟧`. -/
noncomputable def tailPolyEval (b d t : R) (Y : R⟦X⟧) : R⟦X⟧ :=
  (tailPolyA b d t : R⟦X⟧) * Y ^ 2 + (tailPolyB b d t : R⟦X⟧) * Y + (tailPolyC b d : R⟦X⟧)

/-- Definitional expansion of `tailPolyEval`. -/
theorem tailPolyEval_def (b d t : R) (Y : R⟦X⟧) :
    tailPolyEval b d t Y =
      (tailPolyA b d t : R⟦X⟧) * Y ^ 2 + (tailPolyB b d t : R⟦X⟧) * Y +
        (tailPolyC b d : R⟦X⟧) := by rfl

/-- Degree-`0` coefficient of `tailPolyA`. -/
@[simp]
theorem coeff_zero_tailPolyA (b d t : R) : (tailPolyA b d t).coeff 0 = 0 := by
  simp [tailPolyA_def]

/-- Degree-`0` coefficient of `tailPolyB`. -/
@[simp]
theorem coeff_zero_tailPolyB (b d t : R) : (tailPolyB b d t).coeff 0 = -(b * d) := by
  simp [tailPolyB_def]

/-- Degree-`0` coefficient of `tailPolyC`. -/
@[simp]
theorem coeff_zero_tailPolyC (b d : R) : (tailPolyC b d).coeff 0 = b * d := by
  simp [tailPolyC_def]

/-- Specialization at `X = 0`: `Q_{b, d}(0, Y) = b d (1 - Y)`. -/
@[simp]
theorem constantCoeff_tailPolyEval (b d t : R) (Y : R⟦X⟧) :
    PowerSeries.constantCoeff (tailPolyEval b d t Y) =
      b * d * (1 - PowerSeries.constantCoeff Y) := by
  rw [tailPolyEval_def]
  simp only [map_add, map_mul, map_pow, Polynomial.constantCoeff_coe,
    coeff_zero_tailPolyA, coeff_zero_tailPolyB, coeff_zero_tailPolyC]
  ring

private lemma coe_tailPolyA (b d t : R) :
    (tailPolyA b d t : R⟦X⟧) =
      PowerSeries.C (b * t + 1) * PowerSeries.X -
        PowerSeries.C (b * ((b + d) * t + 1)) * PowerSeries.X ^ 2 := by
  simp [tailPolyA_def]

private lemma coe_tailPolyB (b d t : R) :
    (tailPolyB b d t : R⟦X⟧) =
      PowerSeries.C (b * d * t) * PowerSeries.X ^ 2 +
        PowerSeries.C (-b * t + b ^ 2 * d + d ^ 2 * b - 1) * PowerSeries.X -
          PowerSeries.C (b * d) := by
  simp [tailPolyB_def]

private lemma coe_tailPolyC (b d : R) :
    (tailPolyC b d : R⟦X⟧) =
      PowerSeries.C (b * d) - PowerSeries.C (b * d ^ 2) * PowerSeries.X := by
  simp [tailPolyC_def]

/-- Polynomial transport of a quadratic equation under one Stieltjes extraction step:
if `u * W = 1` and `a * u ^ 2 + b * u + c = 0`, then `a + b * W + c * W ^ 2 = 0`. -/
theorem quadratic_transport {a b c u W : R⟦X⟧} (huW : u * W = 1)
    (hquad : a * u ^ 2 + b * u + c = 0) :
    a + b * W + c * W ^ 2 = 0 := by
  calc
    a + b * W + c * W ^ 2 = a * (u * W) ^ 2 + b * (u * W) * W + c * W ^ 2 := by rw [huW]; ring
    _ = (a * u ^ 2 + b * u + c) * W ^ 2 := by ring
    _ = 0 := by rw [hquad, zero_mul]

/-- **Two-tail covariance identity**: for `Y = (1 - d X Z) / (1 - b X - d X Z)`, clearing
denominators turns `(b d + t) * (1 - b X - d X Z)^2 * Q_{b, d}(X, Y)` into
`b^3 d^4 X^2 * Q_{1/(bd), b + t/d}(X, Z)`. -/
theorem two_tail_covariance {F : Type*} [Field F] {b d t : F} (hb : b ≠ 0) (hd : d ≠ 0)
    (Z : F⟦X⟧) :
    PowerSeries.C (b * d + t) *
        ((tailPolyA b d t : F⟦X⟧) * (1 - PowerSeries.C d * PowerSeries.X * Z) ^ 2 +
          (tailPolyB b d t : F⟦X⟧) * (1 - PowerSeries.C d * PowerSeries.X * Z) *
            (1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C d * PowerSeries.X * Z) +
          (tailPolyC b d : F⟦X⟧) *
            (1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C d * PowerSeries.X * Z) ^ 2) =
      PowerSeries.C (b ^ 3 * d ^ 4) * PowerSeries.X ^ 2 *
        tailPolyEval (1 / (b * d)) (b + t / d) t Z := by
  have hbd23_ne : b ^ 2 * d ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 3 hd)
  have hC_ne : PowerSeries.C (b ^ 2 * d ^ 3) ≠ (0 : F⟦X⟧) := fun h ↦
    hbd23_ne (PowerSeries.C_injective (by simpa using h))
  apply mul_left_cancel₀ hC_ne
  rw [tailPolyEval_def, coe_tailPolyA, coe_tailPolyB, coe_tailPolyC,
    coe_tailPolyA, coe_tailPolyB, coe_tailPolyC]
  have e1 : b ^ 2 * d ^ 3 * ((1 / (b * d)) * t + 1) = b * d ^ 2 * (t + b * d) := by
    field_simp
  have e2 : b ^ 2 * d ^ 3 * ((1 / (b * d)) * ((1 / (b * d) + (b + t / d)) * t + 1)) =
      d * t + b * d * t ^ 2 + b ^ 2 * d ^ 2 * t + b * d ^ 2 := by
    field_simp
    ring
  have e3 : b ^ 2 * d ^ 3 * ((1 / (b * d)) * (b + t / d) * t) = b * d * (b * d * t + t ^ 2) := by
    field_simp
  have e4 : b ^ 2 * d ^ 3 * (-(1 / (b * d)) * t + (1 / (b * d)) ^ 2 * (b + t / d) +
      (b + t / d) ^ 2 * (1 / (b * d)) - 1) =
      -(b * d ^ 2 * t) + b * d + t + b * (b * d + t) ^ 2 - b ^ 2 * d ^ 3 := by
    field_simp
    ring
  have e5 : b ^ 2 * d ^ 3 * ((1 / (b * d)) * (b + t / d)) = b * d * (b * d + t) := by
    field_simp
  have e6 : b ^ 2 * d ^ 3 * ((1 / (b * d)) * (b + t / d) ^ 2) = b * (b * d + t) ^ 2 := by
    field_simp
  have hC_rhs :
      PowerSeries.C (b ^ 2 * d ^ 3) * (PowerSeries.C (b ^ 3 * d ^ 4) * PowerSeries.X ^ 2 *
        ((PowerSeries.C ((1 / (b * d)) * t + 1) * PowerSeries.X -
            PowerSeries.C ((1 / (b * d)) * ((1 / (b * d) + (b + t / d)) * t + 1)) *
              PowerSeries.X ^ 2) * Z ^ 2 +
          (PowerSeries.C ((1 / (b * d)) * (b + t / d) * t) * PowerSeries.X ^ 2 +
            PowerSeries.C (-(1 / (b * d)) * t + (1 / (b * d)) ^ 2 * (b + t / d) +
              (b + t / d) ^ 2 * (1 / (b * d)) - 1) * PowerSeries.X -
            PowerSeries.C ((1 / (b * d)) * (b + t / d))) * Z +
          (PowerSeries.C ((1 / (b * d)) * (b + t / d)) -
            PowerSeries.C ((1 / (b * d)) * (b + t / d) ^ 2) * PowerSeries.X))) =
      PowerSeries.C (b ^ 3 * d ^ 4) * PowerSeries.X ^ 2 *
        ((PowerSeries.C (b * d ^ 2 * (t + b * d)) * PowerSeries.X -
            PowerSeries.C (d * t + b * d * t ^ 2 + b ^ 2 * d ^ 2 * t + b * d ^ 2) *
              PowerSeries.X ^ 2) * Z ^ 2 +
          (PowerSeries.C (b * d * (b * d * t + t ^ 2)) * PowerSeries.X ^ 2 +
            PowerSeries.C (-(b * d ^ 2 * t) + b * d + t + b * (b * d + t) ^ 2 -
              b ^ 2 * d ^ 3) * PowerSeries.X -
            PowerSeries.C (b * d * (b * d + t))) * Z +
          (PowerSeries.C (b * d * (b * d + t)) -
            PowerSeries.C (b * (b * d + t) ^ 2) * PowerSeries.X)) := by
    have hmul : ∀ u : F, PowerSeries.C (b ^ 2 * d ^ 3) * PowerSeries.C u =
        PowerSeries.C (b ^ 2 * d ^ 3 * u) := fun u ↦ (map_mul PowerSeries.C _ _).symm
    calc
      PowerSeries.C (b ^ 2 * d ^ 3) * (PowerSeries.C (b ^ 3 * d ^ 4) * PowerSeries.X ^ 2 * _) =
          PowerSeries.C (b ^ 3 * d ^ 4) * PowerSeries.X ^ 2 *
            ((PowerSeries.C (b ^ 2 * d ^ 3) * PowerSeries.C ((1 / (b * d)) * t + 1) *
                  PowerSeries.X -
                PowerSeries.C (b ^ 2 * d ^ 3) *
                  PowerSeries.C ((1 / (b * d)) * ((1 / (b * d) + (b + t / d)) * t + 1)) *
                  PowerSeries.X ^ 2) * Z ^ 2 +
              (PowerSeries.C (b ^ 2 * d ^ 3) *
                  PowerSeries.C ((1 / (b * d)) * (b + t / d) * t) * PowerSeries.X ^ 2 +
                PowerSeries.C (b ^ 2 * d ^ 3) *
                  PowerSeries.C (-(1 / (b * d)) * t + (1 / (b * d)) ^ 2 * (b + t / d) +
                    (b + t / d) ^ 2 * (1 / (b * d)) - 1) * PowerSeries.X -
                PowerSeries.C (b ^ 2 * d ^ 3) * PowerSeries.C ((1 / (b * d)) * (b + t / d))) *
                Z +
              (PowerSeries.C (b ^ 2 * d ^ 3) * PowerSeries.C ((1 / (b * d)) * (b + t / d)) -
                PowerSeries.C (b ^ 2 * d ^ 3) *
                  PowerSeries.C ((1 / (b * d)) * (b + t / d) ^ 2) * PowerSeries.X)) := by
          ring
      _ = _ := by rw [hmul, e1, hmul, e2, hmul, e3, hmul, e4, hmul, e5, hmul, e6]
  rw [hC_rhs]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one]
  ring

private lemma tailPolyEval_order_ge_two_mul {F : Type*} [Field F] :
    ∀ (N : ℕ) {b d t : F} {seq : ℕ → F}, IsTailRecurrence b d t seq →
      ((2 * N : ℕ) : ℕ∞) ≤ (tailPolyEval b d t (tailFraction seq 1)).order := by
  intro N
  induction N with
  | zero =>
    intro b d t seq _
    simp
  | succ N ih =>
    intro b d t seq hseq
    have hb : b ≠ 0 := hseq.head_ne_zero
    have hd : d ≠ 0 := hseq.second_ne_zero
    have hbd_ne : b * d + t ≠ 0 := hseq.mul_add_ne_zero
    let T₁ : F⟦X⟧ := tailFraction seq 1
    let T₃ : F⟦X⟧ := tailFraction seq 3
    let W : F⟦X⟧ := 1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C d * PowerSeries.X * T₃
    let V : F⟦X⟧ := 1 - PowerSeries.C d * PowerSeries.X * T₃
    have hT₁W : T₁ * W = V := by
      simpa [T₁, T₃, W, V, hseq.1, hseq.2.1] using tailFraction_two_step_mul seq
    have hcov := two_tail_covariance (t := t) hb hd T₃
    have hmul_lhs :
        PowerSeries.C (b * d + t) * W ^ 2 * tailPolyEval b d t T₁ =
          PowerSeries.C (b ^ 3 * d ^ 4) * PowerSeries.X ^ 2 *
            tailPolyEval (1 / (b * d)) (b + t / d) t T₃ := by
      have hsq :
          (tailPolyA b d t : F⟦X⟧) * V ^ 2 + (tailPolyB b d t : F⟦X⟧) * V * W +
              (tailPolyC b d : F⟦X⟧) * W ^ 2 =
            W ^ 2 * tailPolyEval b d t T₁ := by
        rw [tailPolyEval_def]
        calc
          (tailPolyA b d t : F⟦X⟧) * V ^ 2 + (tailPolyB b d t : F⟦X⟧) * V * W +
              (tailPolyC b d : F⟦X⟧) * W ^ 2
            = (tailPolyA b d t : F⟦X⟧) * (T₁ * W) ^ 2 +
                (tailPolyB b d t : F⟦X⟧) * (T₁ * W) * W + (tailPolyC b d : F⟦X⟧) * W ^ 2 := by
                rw [hT₁W]
          _ = W ^ 2 * ((tailPolyA b d t : F⟦X⟧) * T₁ ^ 2 + (tailPolyB b d t : F⟦X⟧) * T₁ +
                (tailPolyC b d : F⟦X⟧)) := by ring
      rw [mul_assoc, ← hsq]
      exact hcov
    have hsh : tailFraction (fun k ↦ seq (k + 2)) 1 = T₃ := tailFraction_shift_two seq
    have hIH : ((2 * N : ℕ) : ℕ∞) ≤
        (tailPolyEval (1 / (b * d)) (b + t / d) t T₃).order := by
      rw [← hsh]
      exact ih hseq.shift_two
    have hX2 : ((2 : ℕ) : ℕ∞) ≤ (PowerSeries.C (b ^ 3 * d ^ 4) * PowerSeries.X ^ 2).order := by
      have hpow : ((2 : ℕ) : ℕ∞) ≤ (PowerSeries.X ^ 2 : F⟦X⟧).order := by
        rw [PowerSeries.order_X_pow]
      exact hpow.trans (le_add_self.trans (PowerSeries.le_order_mul _ _))
    have hrhs : ((2 * (N + 1) : ℕ) : ℕ∞) ≤
        (PowerSeries.C (b ^ 3 * d ^ 4) * PowerSeries.X ^ 2 *
          tailPolyEval (1 / (b * d)) (b + t / d) t T₃).order := by
      have hsum : ((2 * (N + 1) : ℕ) : ℕ∞) = ((2 : ℕ) : ℕ∞) + ((2 * N : ℕ) : ℕ∞) := by
        norm_cast
        omega
      rw [hsum]
      exact (add_le_add hX2 hIH).trans (PowerSeries.le_order_mul _ _)
    rw [← hmul_lhs] at hrhs
    have hunit : IsUnit (PowerSeries.C (b * d + t) * W ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hcW : PowerSeries.constantCoeff W = 1 := by simp [W]
      simp [hcW, hbd_ne]
    rcases hunit with ⟨u, hu⟩
    have hinv : tailPolyEval b d t T₁ = ((u⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) *
        (PowerSeries.C (b * d + t) * W ^ 2 * tailPolyEval b d t T₁) := by
      have hu' : ((u⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) * (u : F⟦X⟧) = 1 := u.inv_mul
      rw [← hu, ← mul_assoc, hu', one_mul]
    rw [hinv]
    exact hrhs.trans (le_add_self.trans (PowerSeries.le_order_mul _ _))

/-- **Quadratic equation for the recurrent Stieltjes tail**: for any sequence `seq : ℕ → F`
satisfying `IsTailRecurrence b d t seq`, the tail continued fraction `T = tailFraction seq 1`
satisfies `constantCoeff T = 1` and `tailPolyEval b d t T = 0` in `F⟦X⟧`. -/
theorem tailFraction_quadratic {F : Type*} [Field F] {b d t : F} {seq : ℕ → F}
    (hseq : IsTailRecurrence b d t seq) :
    PowerSeries.constantCoeff (tailFraction seq 1) = 1 ∧
      tailPolyEval b d t (tailFraction seq 1) = 0 := by
  refine ⟨constantCoeff_tailFraction seq 1, ?_⟩
  ext m
  rw [map_zero]
  have hord := tailPolyEval_order_ge_two_mul (m + 1) hseq
  exact PowerSeries.nat_le_order_iff.mp hord m (by omega)

/-- Version of `tailFraction_quadratic` for `tailCoeff b d t` under explicit nonvanishing of all
terms of `tailCoeff b d t`. -/
theorem tailFraction_quadratic_tailCoeff {F : Type*} [Field F] {b d t : F}
    (hne : ∀ m : ℕ, tailCoeff b d t m ≠ 0) :
    PowerSeries.constantCoeff (tailFraction (tailCoeff b d t) 1) = 1 ∧
      tailPolyEval b d t (tailFraction (tailCoeff b d t) 1) = 0 :=
  tailFraction_quadratic (isTailRecurrence_tailCoeff_of_ne_zero hne)

/-- Any formal power series solution `Y` to `tailPolyEval b d t Y = 0` with `b ≠ 0` and `d ≠ 0`
automatically satisfies `constantCoeff Y = 1`. -/
theorem constantCoeff_eq_one_of_tailPolyEval_eq_zero {F : Type*} [Field F] {b d t : F}
    (hb : b ≠ 0) (hd : d ≠ 0) {Y : F⟦X⟧} (hY : tailPolyEval b d t Y = 0) :
    PowerSeries.constantCoeff Y = 1 := by
  have hc := congrArg PowerSeries.constantCoeff hY
  rw [constantCoeff_tailPolyEval, map_zero] at hc
  rcases mul_eq_zero.mp hc with hbd | h1Y
  · exact absurd hbd (mul_ne_zero hb hd)
  · exact (sub_eq_zero.mp h1Y).symm

/-- **Uniqueness of the quadratic tail branch**: when `IsTailRecurrence b d t seq` holds,
`tailFraction seq 1` is the unique formal power series `Y ∈ F⟦X⟧` satisfying
`tailPolyEval b d t Y = 0` (which automatically forces `constantCoeff Y = 1`). -/
theorem eq_tailFraction_of_quadratic {F : Type*} [Field F] {b d t : F} {seq : ℕ → F}
    (hseq : IsTailRecurrence b d t seq) {Y : F⟦X⟧} (hY : tailPolyEval b d t Y = 0) :
    Y = tailFraction seq 1 := by
  let T₁ : F⟦X⟧ := tailFraction seq 1
  have hT₁ := tailFraction_quadratic hseq
  have hdiff : (Y - T₁) * ((tailPolyA b d t : F⟦X⟧) * (Y + T₁) + (tailPolyB b d t : F⟦X⟧)) = 0 := by
    calc
      (Y - T₁) * ((tailPolyA b d t : F⟦X⟧) * (Y + T₁) + (tailPolyB b d t : F⟦X⟧))
        = tailPolyEval b d t Y - tailPolyEval b d t T₁ := by
            rw [tailPolyEval_def, tailPolyEval_def]
            ring
      _ = 0 := by rw [hY, hT₁.2, sub_zero]
  have hunit : IsUnit ((tailPolyA b d t : F⟦X⟧) * (Y + T₁) + (tailPolyB b d t : F⟦X⟧)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp only [map_add, map_mul, Polynomial.constantCoeff_coe,
      coeff_zero_tailPolyA, zero_mul, zero_add, coeff_zero_tailPolyB]
    exact (neg_ne_zero.mpr (mul_ne_zero hseq.head_ne_zero hseq.second_ne_zero)).isUnit
  rcases hunit with ⟨u, hu⟩
  have hmul : (u : F⟦X⟧) * ((u⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) = 1 := u.mul_inv
  have hsub : Y - T₁ = 0 := by
    calc
      Y - T₁ = (Y - T₁) * ((u : F⟦X⟧) * ((u⁻¹ : F⟦X⟧ˣ) : F⟦X⟧)) := by rw [hmul, mul_one]
      _ = (Y - T₁) * ((tailPolyA b d t : F⟦X⟧) * (Y + T₁) + (tailPolyB b d t : F⟦X⟧)) *
            ((u⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) := by rw [← hu]; ring
      _ = 0 := by rw [hdiff, zero_mul]
  exact sub_eq_zero.mp hsub

end QuadraticTailPolynomials

section GenericAndWitnesses

/-- Generic three-parameter rational function field `ℚ(b, d, t)`. -/
abbrev GenericTailField : Type := FractionRing (MvPolynomial (Fin 3) ℚ)

/-- Generic first tail parameter `b` in `GenericTailField`. -/
noncomputable def genericB : GenericTailField :=
  algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField (MvPolynomial.X 0)

/-- Definitional expansion of `genericB`. -/
theorem genericB_def :
    genericB = algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField (MvPolynomial.X 0) := by rfl

/-- Generic second tail parameter `d` in `GenericTailField`. -/
noncomputable def genericD : GenericTailField :=
  algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField (MvPolynomial.X 1)

/-- Definitional expansion of `genericD`. -/
theorem genericD_def :
    genericD = algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField (MvPolynomial.X 1) := by rfl

/-- Generic Somos-4 parameter `t` in `GenericTailField`. -/
noncomputable def genericT : GenericTailField :=
  algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField (MvPolynomial.X 2)

/-- Definitional expansion of `genericT`. -/
theorem genericT_def :
    genericT = algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField (MvPolynomial.X 2) := by rfl

private def evalOne3 : MvPolynomial (Fin 3) ℚ →+* ℚ :=
  MvPolynomial.eval fun _ ↦ 1

private def PosAtOne3 (x : GenericTailField) : Prop :=
  ∃ p q : MvPolynomial (Fin 3) ℚ,
    x = algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField p /
        algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField q ∧
      0 < evalOne3 p ∧ 0 < evalOne3 q

private lemma algebraMap_ne_zero_of_posAtOne {p : MvPolynomial (Fin 3) ℚ} (hp : 0 < evalOne3 p) :
    algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField p ≠ 0 := by
  have hp0 : p ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hp
    exact lt_irrefl _ hp
  exact (map_ne_zero_iff (algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField)
    (IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) GenericTailField)).mpr hp0

private lemma PosAtOne3.ne_zero {x : GenericTailField} (hx : PosAtOne3 x) : x ≠ 0 := by
  rcases hx with ⟨p, q, rfl, hp, hq⟩
  exact div_ne_zero (algebraMap_ne_zero_of_posAtOne hp) (algebraMap_ne_zero_of_posAtOne hq)

private lemma PosAtOne3.add {x y : GenericTailField} (hx : PosAtOne3 x) (hy : PosAtOne3 y) :
    PosAtOne3 (x + y) := by
  rcases hx with ⟨p₁, q₁, rfl, hp₁, hq₁⟩
  rcases hy with ⟨p₂, q₂, rfl, hp₂, hq₂⟩
  have hq₁_ne := algebraMap_ne_zero_of_posAtOne hq₁
  have hq₂_ne := algebraMap_ne_zero_of_posAtOne hq₂
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_, ?_, ?_⟩
  · simp only [map_add, map_mul]
    field_simp
  · simp only [map_add, map_mul]
    positivity
  · simp only [map_mul]
    positivity

private lemma PosAtOne3.mul {x y : GenericTailField} (hx : PosAtOne3 x) (hy : PosAtOne3 y) :
    PosAtOne3 (x * y) := by
  rcases hx with ⟨p₁, q₁, rfl, hp₁, hq₁⟩
  rcases hy with ⟨p₂, q₂, rfl, hp₂, hq₂⟩
  refine ⟨p₁ * p₂, q₁ * q₂, ?_, ?_, ?_⟩
  · simp only [map_mul]
    ring
  · simp only [map_mul]
    positivity
  · simp only [map_mul]
    positivity

private lemma PosAtOne3.div {x y : GenericTailField} (hx : PosAtOne3 x) (hy : PosAtOne3 y) :
    PosAtOne3 (x / y) := by
  rcases hx with ⟨p₁, q₁, rfl, hp₁, hq₁⟩
  rcases hy with ⟨p₂, q₂, rfl, hp₂, hq₂⟩
  have hp₂_ne := algebraMap_ne_zero_of_posAtOne hp₂
  have hq₁_ne := algebraMap_ne_zero_of_posAtOne hq₁
  have hq₂_ne := algebraMap_ne_zero_of_posAtOne hq₂
  refine ⟨p₁ * q₂, q₁ * p₂, ?_, ?_, ?_⟩
  · simp only [map_mul]
    field_simp
  · simp only [map_mul]
    positivity
  · simp only [map_mul]
    positivity

private lemma posAtOne3_one : PosAtOne3 (1 : GenericTailField) :=
  ⟨1, 1, by simp, by simp, by simp⟩

private lemma posAtOne3_X (i : Fin 3) :
    PosAtOne3 (algebraMap (MvPolynomial (Fin 3) ℚ) GenericTailField (MvPolynomial.X i)) :=
  ⟨MvPolynomial.X i, 1, by simp, by simp [evalOne3], by simp⟩

private lemma posAtOne3_tailCoeff (m : ℕ) :
    PosAtOne3 (tailCoeff genericB genericD genericT m) := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  rcases m with _ | _ | m
  · simpa [tailCoeff_zero, genericB_def] using posAtOne3_X 0
  · simpa [tailCoeff_one, genericD_def] using posAtOne3_X 1
  · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm : m + 2 = 2 * k + 2 := by omega
      rw [hm, tailCoeff_two_mul_add_two]
      exact posAtOne3_one.div ((ih (2 * k) (by omega)).mul (ih (2 * k + 1) (by omega)))
    · have hm : m + 2 = 2 * k + 3 := by omega
      rw [hm, tailCoeff_two_mul_add_three, genericT_def]
      exact ((posAtOne3_X 2).div (ih (2 * k + 1) (by omega))).add (ih (2 * k) (by omega))

/-- Unconditional nonvanishing and recurrence satisfaction over the generic rational function
field `ℚ(b, d, t)`. -/
theorem isTailRecurrence_generic :
    IsTailRecurrence genericB genericD genericT (tailCoeff genericB genericD genericT) :=
  isTailRecurrence_tailCoeff_of_ne_zero fun m ↦ (posAtOne3_tailCoeff m).ne_zero

/-- Unconditional quadratic equation for the generic recurrent tail over `ℚ(b, d, t)`. -/
theorem tailFraction_quadratic_generic :
    PowerSeries.constantCoeff (tailFraction (tailCoeff genericB genericD genericT) 1) = 1 ∧
      tailPolyEval genericB genericD genericT
        (tailFraction (tailCoeff genericB genericD genericT) 1) = 0 :=
  tailFraction_quadratic isTailRecurrence_generic

private lemma tailCoeff_rat_one_pos (m : ℕ) : 0 < tailCoeff (1 : ℚ) 1 1 m := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  rcases m with _ | _ | m
  · simp [tailCoeff_zero]
  · simp [tailCoeff_one]
  · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm : m + 2 = 2 * k + 2 := by omega
      rw [hm, tailCoeff_two_mul_add_two]
      have h0 := ih (2 * k) (by omega)
      have h1 := ih (2 * k + 1) (by omega)
      positivity
    · have hm : m + 2 = 2 * k + 3 := by omega
      rw [hm, tailCoeff_two_mul_add_three]
      have h0 := ih (2 * k) (by omega)
      have h1 := ih (2 * k + 1) (by omega)
      positivity

/-- Concrete rational witness at `(b, d, t) = (1, 1, 1)`: all tail coefficients are strictly
positive, `IsTailRecurrence 1 1 1 (tailCoeff 1 1 1)` holds, and the quadratic tail equation
vanishes in `ℚ⟦X⟧`. -/
theorem tailFraction_quadratic_rat_one :
    IsTailRecurrence (1 : ℚ) 1 1 (tailCoeff (1 : ℚ) 1 1) ∧
      PowerSeries.constantCoeff (tailFraction (tailCoeff (1 : ℚ) 1 1) 1) = 1 ∧
      tailPolyEval (1 : ℚ) 1 1 (tailFraction (tailCoeff (1 : ℚ) 1 1) 1) = 0 := by
  have hrec : IsTailRecurrence (1 : ℚ) 1 1 (tailCoeff (1 : ℚ) 1 1) :=
    isTailRecurrence_tailCoeff_of_ne_zero fun m ↦ (tailCoeff_rat_one_pos m).ne'
  exact ⟨hrec, tailFraction_quadratic hrec⟩

end GenericAndWitnesses

end Papers.arxiv_2609_15754
