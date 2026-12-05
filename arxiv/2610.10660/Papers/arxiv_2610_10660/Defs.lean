module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuda Ye, "Classification of the Orbits of
   Three Quadratic Collatz-type Maps", arXiv:2610.10660, https://arxiv.org/abs/2610.10660.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three Quadratic Collatz-Type Maps, Decompositions, Odd Steps, and Cycles

This module formalizes under standard Lean axioms the foundational definitions, canonical binary
decompositions, odd-step transitions, and terminal cycle structures for the three quadratic
Collatz-type maps $Q_-$, $Q_+$, and $S$ on $\mathbb{N}$ from `arXiv:2610.10660`.

## Main declarations

* `Papers.arxiv_2610_10660.qMinus`, `Papers.arxiv_2610_10660.qPlus`,
  `Papers.arxiv_2610_10660.symMap`: the three quadratic Collatz-type maps on `ℕ`, together with
  iterated halving (`iterate_two_pow_mul`, `iterate_two_pow_mul_self`).
* `Papers.arxiv_2610_10660.orbit`, `Papers.arxiv_2610_10660.IsBoundedOrbit`,
  `Papers.arxiv_2610_10660.oddPart`: forward orbits, bounded-orbit predicate, and odd part of a
  natural number.
* `Papers.arxiv_2610_10660.existsUnique_decomp_qMinus`,
  `Papers.arxiv_2610_10660.existsUnique_decomp_qPlus`,
  `Papers.arxiv_2610_10660.existsUnique_decomp_symMap`: existence and uniqueness of the binary
  decompositions $y = 2^j k + 1$, $y = 2^j k - 1$, and $y = 2^{j+1} k + \varepsilon$ for odd
  $y \ge 3$.
* `Papers.arxiv_2610_10660.qMinus_odd_step`, `Papers.arxiv_2610_10660.qPlus_odd_step`,
  `Papers.arxiv_2610_10660.symMap_odd_step`: transitions between consecutive odd terms in an
  orbit, intermediate halving iterates, and strict growth when $k \ge 3$.
* `Papers.arxiv_2610_10660.IsTerminalMinus`, `Papers.arxiv_2610_10660.IsTerminalPlus`,
  `Papers.arxiv_2610_10660.IsTerminalSym`, `Papers.arxiv_2610_10660.IsExceptionalOddPart`,
  `Papers.arxiv_2610_10660.key_eq_iff_square_eq`: terminal numbers, minimal-period cycles of
  length $m$, convergence of terminal numbers under $S$ to $0$, exceptional odd parts, and the
  completing-the-square identity.

## Source correspondence

* `main.tex`, Section 1 (`sec: intro`, lines 44–166): Equations `(1)`
  (`eq: maps`), `(2)` (`eq: map S`), `(3)` (`eq: decomposition`), `(4)` (`eq: key`), `(5)`
  (`eq: square`), and Table 1 (`tab: maps`).
* `main.tex`, Section 2 (`sec: odd terms`, lines 167–208): Lemma 1
  (`lem: odd step`) and Equation `(7)` (`eq: cycle`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10660

/-! ### Three quadratic Collatz-type maps and iterated halving -/

/-- The quadratic Collatz-type map sending even `n` to `n / 2` and odd `n` to `n * (n - 1) / 2`. -/
def qMinus (n : ℕ) : ℕ := if Even n then n / 2 else n * (n - 1) / 2
/-- The quadratic Collatz-type map sending even `n` to `n / 2` and odd `n` to `n * (n + 1) / 2`. -/
def qPlus (n : ℕ) : ℕ := if Even n then n / 2 else n * (n + 1) / 2
/-- The symmetric Collatz-type map sending even `n` to `n / 2` and odd `n` to `(n ^ 2 - 1) / 4`. -/
def symMap (n : ℕ) : ℕ := if Even n then n / 2 else (n ^ 2 - 1) / 4

/-- Unfolding equation for `qMinus`. -/
theorem qMinus_def (n : ℕ) : qMinus n = if Even n then n / 2 else n * (n - 1) / 2 := by rfl
/-- Unfolding equation for `qPlus`. -/
theorem qPlus_def (n : ℕ) : qPlus n = if Even n then n / 2 else n * (n + 1) / 2 := by rfl
/-- Unfolding equation for `symMap`. -/
theorem symMap_def (n : ℕ) : symMap n = if Even n then n / 2 else (n ^ 2 - 1) / 4 := by rfl

/-- Evaluation of `qMinus` at `0`. -/
@[simp, grind =] theorem qMinus_zero : qMinus 0 = 0 := by decide
/-- Evaluation of `qMinus` at `1`. -/
@[simp, grind =] theorem qMinus_one : qMinus 1 = 0 := by decide
/-- Evaluation of `qMinus` at `2`. -/
@[simp, grind =] theorem qMinus_two : qMinus 2 = 1 := by decide
/-- Evaluation of `qMinus` at `3`. -/
@[simp, grind =] theorem qMinus_three : qMinus 3 = 3 := by decide
/-- Evaluation of `qPlus` at `0`. -/
@[simp, grind =] theorem qPlus_zero : qPlus 0 = 0 := by decide
/-- Evaluation of `qPlus` at `1`. -/
@[simp, grind =] theorem qPlus_one : qPlus 1 = 1 := by decide
/-- Evaluation of `qPlus` at `2`. -/
@[simp, grind =] theorem qPlus_two : qPlus 2 = 1 := by decide
/-- Evaluation of `qPlus` at `3`. -/
@[simp, grind =] theorem qPlus_three : qPlus 3 = 6 := by decide
/-- Evaluation of `symMap` at `0`. -/
@[simp, grind =] theorem symMap_zero : symMap 0 = 0 := by decide
/-- Evaluation of `symMap` at `1`. -/
@[simp, grind =] theorem symMap_one : symMap 1 = 0 := by decide
/-- Evaluation of `symMap` at `2`. -/
@[simp, grind =] theorem symMap_two : symMap 2 = 1 := by decide
/-- Evaluation of `symMap` at `3`. -/
@[simp, grind =] theorem symMap_three : symMap 3 = 2 := by decide

/-- On even inputs, `qMinus` halves its argument. -/
theorem qMinus_of_even {n : ℕ} (h : Even n) : qMinus n = n / 2 := by simp [qMinus, h]
/-- On odd inputs, `qMinus` evaluates to `n * (n - 1) / 2`. -/
theorem qMinus_of_odd {n : ℕ} (h : Odd n) : qMinus n = n * (n - 1) / 2 := by
  simp [qMinus, Nat.not_even_iff_odd.mpr h]
/-- On even inputs, `qPlus` halves its argument. -/
theorem qPlus_of_even {n : ℕ} (h : Even n) : qPlus n = n / 2 := by simp [qPlus, h]
/-- On odd inputs, `qPlus` evaluates to `n * (n + 1) / 2`. -/
theorem qPlus_of_odd {n : ℕ} (h : Odd n) : qPlus n = n * (n + 1) / 2 := by
  simp [qPlus, Nat.not_even_iff_odd.mpr h]
/-- On even inputs, `symMap` halves its argument. -/
theorem symMap_of_even {n : ℕ} (h : Even n) : symMap n = n / 2 := by simp [symMap, h]
/-- On odd inputs, `symMap` evaluates to `(n ^ 2 - 1) / 4`. -/
theorem symMap_of_odd {n : ℕ} (h : Odd n) : symMap n = (n ^ 2 - 1) / 4 := by
  simp [symMap, Nat.not_even_iff_odd.mpr h]

/-- `qMinus` sends `2 * n` to `n`. -/
@[simp, grind =] theorem qMinus_two_mul (n : ℕ) : qMinus (2 * n) = n := by
  rw [qMinus_of_even (even_two_mul n), Nat.mul_div_right _ (by positivity)]
/-- `qPlus` sends `2 * n` to `n`. -/
@[simp, grind =] theorem qPlus_two_mul (n : ℕ) : qPlus (2 * n) = n := by
  rw [qPlus_of_even (even_two_mul n), Nat.mul_div_right _ (by positivity)]
/-- `symMap` sends `2 * n` to `n`. -/
@[simp, grind =] theorem symMap_two_mul (n : ℕ) : symMap (2 * n) = n := by
  rw [symMap_of_even (even_two_mul n), Nat.mul_div_right _ (by positivity)]

/-- The odd branch of `qMinus` equals the binomial coefficient `Nat.choose n 2`. -/
theorem qMinus_of_odd_eq_choose {n : ℕ} (h : Odd n) : qMinus n = Nat.choose n 2 := by
  rw [qMinus_of_odd h, Nat.choose_two_right]

/-- The odd branch of `qPlus` equals the binomial coefficient `Nat.choose (n + 1) 2`. -/
theorem qPlus_of_odd_eq_choose {n : ℕ} (h : Odd n) : qPlus n = Nat.choose (n + 1) 2 := by
  rw [qPlus_of_odd h, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- The odd branch of `symMap` equals the product `((n - 1) / 2) * ((n + 1) / 2)`. -/
theorem symMap_of_odd_eq_mul {n : ℕ} (h : Odd n) :
    symMap n = ((n - 1) / 2) * ((n + 1) / 2) := by
  rcases h with ⟨m, rfl⟩
  have h1 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
  rw [symMap_of_odd ⟨m, rfl⟩, show (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) by omega,
    show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    Nat.mul_div_right _ (by positivity)]

/-- Iterated halving of `2 ^ l * q` under any map `f` that halves even numbers. -/
theorem iterate_two_pow_mul {f : ℕ → ℕ} (hf : ∀ n, Even n → f n = n / 2) (l q i : ℕ)
    (hi : i ≤ l) : f^[i] (2 ^ l * q) = 2 ^ (l - i) * q := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), show l - i = (l - (i + 1)) + 1 by omega,
      Nat.pow_succ', Nat.mul_assoc, hf _ (even_two_mul _), Nat.mul_div_right _ (by positivity)]

/-- Applying `l` halving steps to `2 ^ l * q` yields `q`. -/
theorem iterate_two_pow_mul_self {f : ℕ → ℕ} (hf : ∀ n, Even n → f n = n / 2) (l q : ℕ) :
    f^[l] (2 ^ l * q) = q := by
  simpa using iterate_two_pow_mul hf l q l le_rfl

/-- Under `qMinus`, `2 ^ l` reaches `0` in `l + 1` steps. -/
theorem qMinus_pow_two_reaches_zero (l : ℕ) : qMinus^[l + 1] (2 ^ l) = 0 := by
  have h := iterate_two_pow_mul_self (fun _ ↦ qMinus_of_even) l 1
  rw [Function.iterate_succ_apply', show 2 ^ l = 2 ^ l * 1 by simp, h, qMinus_one]

/-- Under `qPlus`, `2 ^ l` reaches the fixed point `1` in `l` steps. -/
theorem qPlus_pow_two_reaches_one (l : ℕ) : qPlus^[l] (2 ^ l) = 1 := by
  simpa using iterate_two_pow_mul_self (fun _ ↦ qPlus_of_even) l 1

/-- Under `symMap`, `2 ^ l` reaches `0` in `l + 1` steps. -/
theorem symMap_pow_two_reaches_zero (l : ℕ) : symMap^[l + 1] (2 ^ l) = 0 := by
  have h := iterate_two_pow_mul_self (fun _ ↦ symMap_of_even) l 1
  rw [Function.iterate_succ_apply', show 2 ^ l = 2 ^ l * 1 by simp, h, symMap_one]

/-! ### Orbits, boundedness, divergence, and odd part -/

/-- The `i`-th iterate of `x₀` along the forward orbit of `f`. -/
abbrev orbit (f : ℕ → ℕ) (x₀ i : ℕ) : ℕ := f^[i] x₀
/-- Unfolding equation for `orbit`. -/
theorem orbit_def (f : ℕ → ℕ) (x₀ i : ℕ) : orbit f x₀ i = f^[i] x₀ := by rfl

/-- Predicate asserting that the forward orbit `(f^[i] x₀)_{i ≥ 0}` is bounded above in `ℕ`. -/
def IsBoundedOrbit (f : ℕ → ℕ) (x₀ : ℕ) : Prop := BddAbove (Set.range fun i : ℕ ↦ f^[i] x₀)

/-- Unfolding equation for `IsBoundedOrbit`. -/
theorem isBoundedOrbit_def (f : ℕ → ℕ) (x₀ : ℕ) :
    IsBoundedOrbit f x₀ = BddAbove (Set.range fun i : ℕ ↦ f^[i] x₀) := by rfl

/-- Explicit upper-bound characterization of `IsBoundedOrbit`. -/
@[simp, grind =] theorem isBoundedOrbit_iff (f : ℕ → ℕ) (x₀ : ℕ) :
    IsBoundedOrbit f x₀ ↔ ∃ B : ℕ, ∀ i : ℕ, f^[i] x₀ ≤ B := by
  simp [IsBoundedOrbit, BddAbove, Set.Nonempty, upperBounds]

/-- An orbit tending to infinity is unbounded. -/
theorem not_isBoundedOrbit_of_tendsto_atTop {f : ℕ → ℕ} {x₀ : ℕ}
    (h : Filter.Tendsto (fun i : ℕ ↦ f^[i] x₀) Filter.atTop Filter.atTop) :
    ¬ IsBoundedOrbit f x₀ := by
  rw [isBoundedOrbit_iff]; rintro ⟨B, hB⟩
  rcases ((Filter.tendsto_atTop.mp h) (B + 1)).exists with ⟨i, hi⟩
  exact absurd (hi.trans (hB i)) (by omega)

/-- Shifting along an orbit preserves `IsBoundedOrbit`. -/
theorem isBoundedOrbit_iterate_iff (f : ℕ → ℕ) (x₀ k : ℕ) :
    IsBoundedOrbit f (f^[k] x₀) ↔ IsBoundedOrbit f x₀ := by
  simp only [isBoundedOrbit_iff]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨max ((Finset.range k).sup fun i ↦ f^[i] x₀) B, fun i ↦ ?_⟩,
    fun ⟨B, hB⟩ ↦ ⟨B, fun i ↦ by simpa [Function.iterate_add_apply] using hB (i + k)⟩⟩
  by_cases hi : i < k
  · exact le_trans (Finset.le_sup (f := fun j ↦ f^[j] x₀) (Finset.mem_range.mpr hi))
      (le_max_left _ _)
  · rw [show i = (i - k) + k by omega, Function.iterate_add_apply]
    exact le_trans (hB (i - k)) (le_max_right _ _)

/-- Shifting along an orbit preserves divergence to infinity. -/
theorem tendsto_iterate_atTop_iff (f : ℕ → ℕ) (x₀ k : ℕ) :
    Filter.Tendsto (fun i : ℕ ↦ f^[i] (f^[k] x₀)) Filter.atTop Filter.atTop ↔
      Filter.Tendsto (fun i : ℕ ↦ f^[i] x₀) Filter.atTop Filter.atTop := by
  simp only [Filter.tendsto_atTop, Filter.eventually_atTop]
  refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
  · rcases h b with ⟨N, hN⟩
    refine ⟨N + k, fun n hn ↦ ?_⟩
    rw [show n = (n - k) + k by omega, Function.iterate_add_apply]; exact hN (n - k) (by omega)
  · rcases h b with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by simpa [Function.iterate_add_apply] using hN (n + k) (by omega)⟩

/-- Any orbit that enters a positive-period cycle is bounded. -/
theorem isBoundedOrbit_of_isPeriodicPt_iterate {f : ℕ → ℕ} {x₀ k m : ℕ} (hm : 0 < m)
    (hper : Function.IsPeriodicPt f m (f^[k] x₀)) : IsBoundedOrbit f x₀ := by
  rw [← isBoundedOrbit_iterate_iff f x₀ k, isBoundedOrbit_iff]
  refine ⟨(Finset.range m).sup (fun r ↦ f^[r] (f^[k] x₀)), fun i ↦ ?_⟩
  rw [← hper.iterate_mod_apply i]
  exact Finset.le_sup (f := fun r ↦ f^[r] (f^[k] x₀)) (Finset.mem_range.mpr (Nat.mod_lt i hm))

/-- Any orbit that reaches a fixed point is bounded. -/
theorem isBoundedOrbit_of_iterate_eq_fixedPt {f : ℕ → ℕ} {x₀ k z : ℕ}
    (hz : Function.IsFixedPt f z) (hk : f^[k] x₀ = z) : IsBoundedOrbit f x₀ :=
  isBoundedOrbit_of_isPeriodicPt_iterate (k := k) (m := 1) Nat.one_pos
    (by simpa [hk] using hz.isPeriodicPt 1)

/-- The odd part of a natural number `n`, obtained by dividing `n` by `2 ^ padicValNat 2 n`. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ padicValNat 2 n
/-- Unfolding equation for `oddPart`. -/
theorem oddPart_def (n : ℕ) : oddPart n = n / 2 ^ padicValNat 2 n := by rfl

private theorem oddPart_eq_divMaxPow (n : ℕ) : oddPart n = n.divMaxPow 2 := by
  rw [oddPart]
  conv_lhs => enter [1]; rw [← Nat.divMaxPow_mul_pow_padicValNat 2 n]
  exact Nat.mul_div_cancel _ (by positivity)

/-- The odd part of `0` is `0`. -/
@[simp, grind =] theorem oddPart_zero : oddPart 0 = 0 := by simp [oddPart_eq_divMaxPow]
/-- The odd part of `1` is `1`. -/
@[grind =] theorem oddPart_one : oddPart 1 = 1 := by simp [oddPart_eq_divMaxPow]
/-- Reconstructing `n` from its `2`-adic valuation and odd part. -/
theorem two_pow_padicValNat_mul_oddPart {n : ℕ} : 2 ^ padicValNat 2 n * oddPart n = n := by
  rw [oddPart_eq_divMaxPow, Nat.mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
/-- The odd part of `n` divides `n`. -/
theorem oddPart_dvd (n : ℕ) : oddPart n ∣ n :=
  ⟨2 ^ padicValNat 2 n, by rw [Nat.mul_comm, two_pow_padicValNat_mul_oddPart]⟩
/-- For every `n ≥ 1`, `oddPart n` is odd. -/
theorem odd_oddPart {n : ℕ} (hn : 1 ≤ n) : Odd (oddPart n) := by
  rw [oddPart_eq_divMaxPow, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_divMaxPow (by decide) (by omega)
/-- For odd `q`, `padicValNat 2 q = 0`. -/
theorem padicValNat_two_of_odd {q : ℕ} (hq : Odd q) : padicValNat 2 q = 0 := by
  have hndvd : ¬ 2 ∣ q := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  simp [padicValNat, Nat.maxPowDvdDiv_of_not_dvd hndvd]
/-- For odd `q`, `oddPart q = q`. -/
@[simp] theorem oddPart_of_odd {q : ℕ} (hq : Odd q) : oddPart q = q := by
  simp [oddPart, padicValNat_two_of_odd hq]
/-- Multiplying by `2 ^ l` leaves `oddPart` unchanged. -/
@[simp] theorem oddPart_two_pow_mul (l n : ℕ) : oddPart (2 ^ l * n) = oddPart n := by
  rw [oddPart_eq_divMaxPow, oddPart_eq_divMaxPow, Nat.divMaxPow_base_pow_mul (by decide)]
/-- The odd part of `2 ^ l * q` with `q` odd is `q`. -/
theorem oddPart_two_pow_mul_of_odd {l q : ℕ} (hq : Odd q) : oddPart (2 ^ l * q) = q := by
  rw [oddPart_two_pow_mul, oddPart_of_odd hq]

/-- The `2`-adic valuation of `2 ^ l * q` with `q` odd is `l`. -/
theorem padicValNat_two_pow_mul_of_odd {l q : ℕ} (hq : Odd q) :
    padicValNat 2 (2 ^ l * q) = l := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨m, rfl⟩; omega
  rw [Nat.padicValNat_def, multiplicity_base_pow_mul (by decide) hq0, ← Nat.padicValNat_def,
    padicValNat_two_of_odd hq, Nat.zero_add]

/-- For `n ≥ 1`, `oddPart n = 1` if and only if `n` is a power of `2`. -/
theorem oddPart_eq_one_iff {n : ℕ} (hn : 1 ≤ n) : oddPart n = 1 ↔ ∃ l : ℕ, n = 2 ^ l := by
  refine ⟨fun h ↦ ⟨padicValNat 2 n, ?_⟩, ?_⟩
  · have hmul := two_pow_padicValNat_mul_oddPart (n := n); rw [h, Nat.mul_one] at hmul
    exact hmul.symm
  · rintro ⟨l, rfl⟩; simpa using oddPart_two_pow_mul_of_odd (l := l) odd_one

/-- For `n ≥ 1`, `1 < oddPart n` is equivalent to `3 ≤ oddPart n`. -/
theorem one_lt_oddPart_iff_three_le {n : ℕ} (hn : 1 ≤ n) : 1 < oddPart n ↔ 3 ≤ oddPart n := by
  rcases odd_oddPart hn with ⟨m, hm⟩; omega

private theorem iterate_padicValNat_eq_oddPart {f : ℕ → ℕ} (hf : ∀ n, Even n → f n = n / 2)
    (x₀ : ℕ) : f^[padicValNat 2 x₀] x₀ = oddPart x₀ := by
  have h := iterate_two_pow_mul_self hf (padicValNat 2 x₀) (oddPart x₀)
  rwa [two_pow_padicValNat_mul_oddPart] at h

/-! ### Canonical binary decompositions of odd numbers `y ≥ 3` -/

/-- Exponent `j` in the decomposition `y = 2 ^ j * k + 1` associated with `qMinus`. -/
def decompJMinus (y : ℕ) : ℕ := padicValNat 2 (y - 1)
/-- Odd factor `k` in the decomposition `y = 2 ^ j * k + 1` associated with `qMinus`. -/
def decompKMinus (y : ℕ) : ℕ := oddPart (y - 1)
/-- Exponent `j` in the decomposition `y = 2 ^ j * k - 1` associated with `qPlus`. -/
def decompJPlus (y : ℕ) : ℕ := padicValNat 2 (y + 1)
/-- Odd factor `k` in the decomposition `y = 2 ^ j * k - 1` associated with `qPlus`. -/
def decompKPlus (y : ℕ) : ℕ := oddPart (y + 1)
/-- Sign `ε ∈ {-1, 1}` chosen so that `4` divides `(y : ℤ) - ε` in the `symMap` decomposition. -/
def decompEpsSym (y : ℕ) : ℤ := if y % 4 = 1 then 1 else -1
/-- Exponent `j` in the decomposition `y = 2 ^ (j + 1) * k + ε` associated with `symMap`. -/
def decompJSym (y : ℕ) : ℕ := padicValNat 2 (Int.natAbs ((y : ℤ) - decompEpsSym y)) - 1
/-- Odd factor `k` in the decomposition `y = 2 ^ (j + 1) * k + ε` associated with `symMap`. -/
def decompKSym (y : ℕ) : ℕ := oddPart (Int.natAbs ((y : ℤ) - decompEpsSym y))

/-- Unfolding equation for `decompJMinus`. -/
theorem decompJMinus_def (y : ℕ) : decompJMinus y = padicValNat 2 (y - 1) := by rfl
/-- Unfolding equation for `decompKMinus`. -/
theorem decompKMinus_def (y : ℕ) : decompKMinus y = oddPart (y - 1) := by rfl
/-- Unfolding equation for `decompJPlus`. -/
theorem decompJPlus_def (y : ℕ) : decompJPlus y = padicValNat 2 (y + 1) := by rfl
/-- Unfolding equation for `decompKPlus`. -/
theorem decompKPlus_def (y : ℕ) : decompKPlus y = oddPart (y + 1) := by rfl
/-- Unfolding equation for `decompEpsSym`. -/
theorem decompEpsSym_def (y : ℕ) : decompEpsSym y = if y % 4 = 1 then 1 else -1 := by rfl
/-- Unfolding equation for `decompJSym`. -/
theorem decompJSym_def (y : ℕ) :
    decompJSym y = padicValNat 2 (Int.natAbs ((y : ℤ) - decompEpsSym y)) - 1 := by rfl
/-- Unfolding equation for `decompKSym`. -/
theorem decompKSym_def (y : ℕ) :
    decompKSym y = oddPart (Int.natAbs ((y : ℤ) - decompEpsSym y)) := by rfl

private theorem one_le_padicValNat_two_of_even {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    1 ≤ padicValNat 2 n := by
  rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hn, pow_one]
  exact even_iff_two_dvd.mp he

private theorem two_le_padicValNat_two_of_four_dvd {n : ℕ} (hn : n ≠ 0) (hd : 4 ∣ n) :
    2 ≤ padicValNat 2 n := by
  rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hn]; exact hd

/-- Specification of `decompJMinus` and `decompKMinus` for odd `y ≥ 3`. -/
theorem decompMinus_spec {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y) :
    1 ≤ decompJMinus y ∧ Odd (decompKMinus y) ∧
      y = 2 ^ decompJMinus y * decompKMinus y + 1 := by
  have hev : Even (y - 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  have hmul : 2 ^ decompJMinus y * decompKMinus y = y - 1 := by
    rw [decompJMinus_def, decompKMinus_def]; exact two_pow_padicValNat_mul_oddPart
  exact ⟨one_le_padicValNat_two_of_even (by omega) hev, odd_oddPart (by omega), by omega⟩

/-- Characterizing `decompJMinus y` and `decompKMinus y` from `y = 2 ^ j * k + 1`. -/
theorem decompMinus_eq_of_eq {y j k : ℕ} (hk : Odd k) (hy : y = 2 ^ j * k + 1) :
    decompJMinus y = j ∧ decompKMinus y = k := by
  have hsub : y - 1 = 2 ^ j * k := by omega
  exact ⟨by rw [decompJMinus_def, hsub, padicValNat_two_pow_mul_of_odd hk],
    by rw [decompKMinus_def, hsub, oddPart_two_pow_mul_of_odd hk]⟩

/-- Existence and uniqueness of the decomposition `y = 2 ^ j * k + 1` for odd `y ≥ 3`. -/
theorem existsUnique_decomp_qMinus {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y) :
    ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ Odd p.2 ∧ y = 2 ^ p.1 * p.2 + 1 := by
  refine ⟨(decompJMinus y, decompKMinus y), decompMinus_spec hy hodd, ?_⟩
  rintro ⟨j, k⟩ ⟨_, hk, heq⟩; rcases decompMinus_eq_of_eq hk heq with ⟨rfl, rfl⟩; rfl

/-- Specification of `decompJPlus` and `decompKPlus` for any odd `y`. -/
theorem decompPlus_spec {y : ℕ} (hodd : Odd y) :
    1 ≤ decompJPlus y ∧ Odd (decompKPlus y) ∧ y = 2 ^ decompJPlus y * decompKPlus y - 1 ∧
      y + 1 = 2 ^ decompJPlus y * decompKPlus y := by
  have hev : Even (y + 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
  have hmul : y + 1 = 2 ^ decompJPlus y * decompKPlus y := by
    rw [decompJPlus_def, decompKPlus_def]; exact two_pow_padicValNat_mul_oddPart.symm
  exact ⟨one_le_padicValNat_two_of_even (by omega) hev, odd_oddPart (by omega), by omega, hmul⟩

/-- Characterizing `decompJPlus y` and `decompKPlus y` from `y = 2 ^ j * k - 1`. -/
theorem decompPlus_eq_of_eq {y j k : ℕ} (hk : Odd k) (hy : y = 2 ^ j * k - 1) :
    decompJPlus y = j ∧ decompKPlus y = k := by
  have hk1 : 1 ≤ k := by rcases hk with ⟨m, rfl⟩; omega
  have hpos : 1 ≤ 2 ^ j * k := Nat.mul_le_mul (Nat.one_le_pow j 2 (by decide)) hk1
  have hadd : y + 1 = 2 ^ j * k := by omega
  exact ⟨by rw [decompJPlus_def, hadd, padicValNat_two_pow_mul_of_odd hk],
    by rw [decompKPlus_def, hadd, oddPart_two_pow_mul_of_odd hk]⟩

/-- Existence and uniqueness of the decomposition `y = 2 ^ j * k - 1` for odd `y`. -/
theorem existsUnique_decomp_qPlus {y : ℕ} (hodd : Odd y) :
    ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ Odd p.2 ∧ y = 2 ^ p.1 * p.2 - 1 := by
  rcases decompPlus_spec hodd with ⟨hj, hk, heq, _⟩
  refine ⟨(decompJPlus y, decompKPlus y), ⟨hj, hk, heq⟩, ?_⟩
  rintro ⟨j, k⟩ ⟨_, hk', heq'⟩; rcases decompPlus_eq_of_eq hk' heq' with ⟨rfl, rfl⟩; rfl

/-- Specification of `decompJSym`, `decompKSym`, and `decompEpsSym` for odd `y ≥ 3`. -/
theorem decompSym_spec {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y) :
    1 ≤ decompJSym y ∧ Odd (decompKSym y) ∧ (decompEpsSym y = 1 ∨ decompEpsSym y = -1) ∧
      (4 : ℤ) ∣ ((y : ℤ) - decompEpsSym y) ∧
      (y : ℤ) = (2 : ℤ) ^ (decompJSym y + 1) * (decompKSym y : ℤ) + decompEpsSym y := by
  have hmod2 : y % 2 = 1 := Nat.odd_iff.mp hodd
  have heps : decompEpsSym y = 1 ∨ decompEpsSym y = -1 := by
    rw [decompEpsSym_def]; split_ifs <;> simp
  have hpos : (4 : ℤ) ≤ (y : ℤ) - decompEpsSym y ∧ (4 : ℤ) ∣ ((y : ℤ) - decompEpsSym y) := by
    rw [decompEpsSym_def]; split_ifs with h1 <;>
      [exact ⟨by omega, ⟨(y - 1) / 4, by omega⟩⟩; exact ⟨by omega, ⟨(y + 1) / 4, by omega⟩⟩]
  have hm_cast : ((Int.natAbs ((y : ℤ) - decompEpsSym y) : ℕ) : ℤ) = (y : ℤ) - decompEpsSym y :=
    Int.natAbs_of_nonneg (by omega)
  have hm4 : 4 ≤ Int.natAbs ((y : ℤ) - decompEpsSym y) := by omega
  have hdvd4 : 4 ∣ Int.natAbs ((y : ℤ) - decompEpsSym y) := by
    rw [← Int.ofNat_dvd, hm_cast]; exact hpos.2
  have hv2 := two_le_padicValNat_two_of_four_dvd (by omega) hdvd4
  have hmul : 2 ^ (decompJSym y + 1) * decompKSym y = Int.natAbs ((y : ℤ) - decompEpsSym y) := by
    rw [decompJSym_def, show padicValNat 2 (Int.natAbs ((y : ℤ) - decompEpsSym y)) - 1 + 1 =
      padicValNat 2 (Int.natAbs ((y : ℤ) - decompEpsSym y)) by omega, decompKSym_def]
    exact two_pow_padicValNat_mul_oddPart
  have hcast : (2 : ℤ) ^ (decompJSym y + 1) * (decompKSym y : ℤ) = (y : ℤ) - decompEpsSym y := by
    rw [← hm_cast]; exact_mod_cast hmul
  exact ⟨by rw [decompJSym_def]; omega, by rw [decompKSym_def]; exact odd_oddPart (by omega),
    heps, hpos.2, by omega⟩

/-- Characterizing `decompJSym y`, `decompKSym y`, and `decompEpsSym y` from
`(y : ℤ) = 2 ^ (j + 1) * k + ε`. -/
theorem decompSym_eq_of_eq {y j k : ℕ} {ε : ℤ} (hj : 1 ≤ j) (hk : Odd k)
    (hε : ε = 1 ∨ ε = -1) (hy : (y : ℤ) = (2 : ℤ) ^ (j + 1) * (k : ℤ) + ε) :
    decompJSym y = j ∧ decompKSym y = k ∧ decompEpsSym y = ε := by
  have hdvd4 : (4 : ℤ) ∣ (2 : ℤ) ^ (j + 1) * (k : ℤ) := by
    rw [show j + 1 = 2 + (j - 1) by omega, pow_add]; exact ⟨(2 : ℤ) ^ (j - 1) * (k : ℤ), by ring⟩
  have heps_eq : decompEpsSym y = ε := by
    rcases hdvd4 with ⟨c, hc⟩; rw [decompEpsSym_def]
    rcases hε with rfl | rfl
    · simp [show y % 4 = 1 by omega]
    · simp [show y % 4 = 3 by omega]
  have hnabs : Int.natAbs ((y : ℤ) - decompEpsSym y) = 2 ^ (j + 1) * k := by
    rw [heps_eq, show (y : ℤ) - ε = ((2 ^ (j + 1) * k : ℕ) : ℤ) by push_cast; linarith,
      Int.natAbs_natCast]
  exact ⟨by rw [decompJSym_def, hnabs, padicValNat_two_pow_mul_of_odd hk]; omega,
    by rw [decompKSym_def, hnabs, oddPart_two_pow_mul_of_odd hk], heps_eq⟩

/-- Existence and uniqueness of `y = 2 ^ (j + 1) * k + ε` for odd `y ≥ 3` under `symMap`. -/
theorem existsUnique_decomp_symMap {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y) :
    ∃! p : ℕ × ℕ × ℤ, 1 ≤ p.1 ∧ Odd p.2.1 ∧ (p.2.2 = 1 ∨ p.2.2 = -1) ∧
      (y : ℤ) = (2 : ℤ) ^ (p.1 + 1) * (p.2.1 : ℤ) + p.2.2 := by
  rcases decompSym_spec hy hodd with ⟨hj, hk, heps, _, heq⟩
  refine ⟨(decompJSym y, decompKSym y, decompEpsSym y), ⟨hj, hk, heps, heq⟩, ?_⟩
  rintro ⟨j, k, ε⟩ ⟨hj', hk', heps', heq'⟩
  rcases decompSym_eq_of_eq hj' hk' heps' heq' with ⟨rfl, rfl, rfl⟩; rfl

/-! ### Transitions between consecutive odd terms -/

/-- Explicit transition from `y = 2 ^ j * k + 1` to the next odd iterate under `qMinus`. -/
theorem qMinus_step_of_decomp {y j k : ℕ} (hj : 1 ≤ j) (hk : Odd k) (hy : y = 2 ^ j * k + 1) :
    qMinus y = 2 ^ (j - 1) * k * y ∧
      qMinus^[j] y = k * (2 ^ j * k + 1) ∧
      (∀ i : ℕ, 0 < i → i < j →
        qMinus^[i] y = 2 ^ (j - i) * (k * (2 ^ j * k + 1)) ∧ Even (qMinus^[i] y)) ∧
      Odd (qMinus^[j] y) ∧ 3 ≤ qMinus^[j] y ∧
      (3 ≤ k → y < qMinus^[j] y) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hy_odd : Odd y := by rw [hy, Nat.pow_succ', Nat.mul_assoc]; exact (even_two_mul _).add_one
  have h1 : qMinus y = 2 ^ j' * k * y := by
    rw [qMinus_of_odd hy_odd,
      show y - 1 = 2 * (2 ^ j' * k) by rw [hy, Nat.add_sub_cancel, Nat.pow_succ']; ring,
      show y * (2 * (2 ^ j' * k)) = 2 * (2 ^ j' * k * y) by ring,
      Nat.mul_div_right _ (by positivity)]
  have hiter : ∀ i : ℕ, 1 ≤ i → i ≤ j' + 1 →
      qMinus^[i] y = 2 ^ (j' + 1 - i) * (k * (2 ^ (j' + 1) * k + 1)) := fun i hi1 hij ↦ by
    rw [show i = (i - 1) + 1 by omega, Function.iterate_succ_apply, h1, Nat.mul_assoc (2 ^ j'),
      iterate_two_pow_mul (fun _ ↦ qMinus_of_even) j' (k * y) (i - 1) (by omega),
      show j' - (i - 1) = j' + 1 - ((i - 1) + 1) by omega, ← hy]
  have hj_eq : qMinus^[j' + 1] y = k * (2 ^ (j' + 1) * k + 1) := by
    simpa using hiter (j' + 1) (by omega) le_rfl
  have hk1 : 1 ≤ k := by rcases hk with ⟨m, rfl⟩; omega
  have hy3 : 3 ≤ y := by
    have hp : 1 ≤ 2 ^ j' * k := Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) hk1
    rw [hy, Nat.pow_succ', Nat.mul_assoc]; omega
  refine ⟨h1, hj_eq, fun i hi0 hij ↦ ⟨hiter i hi0 hij.le, ?_⟩,
    by rw [hj_eq, ← hy]; exact hk.mul hy_odd,
    by rw [hj_eq, ← hy]; exact Nat.le_trans hy3 (Nat.le_mul_of_pos_left y hk1),
    fun hk3 ↦ by rw [hj_eq, ← hy]; nlinarith⟩
  rw [hiter i hi0 hij.le, show j' + 1 - i = (j' - i) + 1 by omega, Nat.pow_succ', Nat.mul_assoc]
  exact even_two_mul _

/-- Odd-step transition under `qMinus` in terms of `decompJMinus` and `decompKMinus`. -/
theorem qMinus_odd_step {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y) :
    let j := decompJMinus y; let k := decompKMinus y
    qMinus y = 2 ^ (j - 1) * k * y ∧
      qMinus^[j] y = k * (2 ^ j * k + 1) ∧
      (∀ i : ℕ, 0 < i → i < j →
        qMinus^[i] y = 2 ^ (j - i) * (k * (2 ^ j * k + 1)) ∧ Even (qMinus^[i] y)) ∧
      Odd (qMinus^[j] y) ∧ 3 ≤ qMinus^[j] y ∧ (3 ≤ k → y < qMinus^[j] y) := by
  rcases decompMinus_spec hy hodd with ⟨hj, hk, heq⟩; exact qMinus_step_of_decomp hj hk heq

/-- Explicit transition from `y = 2 ^ j * k - 1` to the next odd iterate under `qPlus`. -/
theorem qPlus_step_of_decomp {y j k : ℕ} (hj : 1 ≤ j) (hk : Odd k) (hy : y = 2 ^ j * k - 1) :
    qPlus y = 2 ^ (j - 1) * k * y ∧
      qPlus^[j] y = k * (2 ^ j * k - 1) ∧
      (∀ i : ℕ, 0 < i → i < j →
        qPlus^[i] y = 2 ^ (j - i) * (k * (2 ^ j * k - 1)) ∧ Even (qPlus^[i] y)) ∧
      Odd (qPlus^[j] y) ∧ (3 ≤ k → y < qPlus^[j] y) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hk1 : 1 ≤ k := by rcases hk with ⟨m, rfl⟩; omega
  have hp : 1 ≤ 2 ^ j' * k := Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) hk1
  have hy_add : y + 1 = 2 * (2 ^ j' * k) := by
    have hmul : 2 ^ (j' + 1) * k = 2 * (2 ^ j' * k) := by rw [Nat.pow_succ']; ring
    omega
  have hy_odd : Odd y := ⟨2 ^ j' * k - 1, by omega⟩
  have h1 : qPlus y = 2 ^ j' * k * y := by
    rw [qPlus_of_odd hy_odd, hy_add, show y * (2 * (2 ^ j' * k)) = 2 * (2 ^ j' * k * y) by ring,
      Nat.mul_div_right _ (by positivity)]
  have hiter : ∀ i : ℕ, 1 ≤ i → i ≤ j' + 1 →
      qPlus^[i] y = 2 ^ (j' + 1 - i) * (k * (2 ^ (j' + 1) * k - 1)) := fun i hi1 hij ↦ by
    rw [show i = (i - 1) + 1 by omega, Function.iterate_succ_apply, h1, Nat.mul_assoc (2 ^ j'),
      iterate_two_pow_mul (fun _ ↦ qPlus_of_even) j' (k * y) (i - 1) (by omega),
      show j' - (i - 1) = j' + 1 - ((i - 1) + 1) by omega, ← hy]
  have hj_eq : qPlus^[j' + 1] y = k * (2 ^ (j' + 1) * k - 1) := by
    simpa using hiter (j' + 1) (by omega) le_rfl
  refine ⟨h1, hj_eq, fun i hi0 hij ↦ ⟨hiter i hi0 hij.le, ?_⟩,
    by rw [hj_eq, ← hy]; exact hk.mul hy_odd, ?_⟩
  · rw [hiter i hi0 hij.le, show j' + 1 - i = (j' - i) + 1 by omega, Nat.pow_succ', Nat.mul_assoc]
    exact even_two_mul _
  · intro hk3
    have hy1 : 1 ≤ y := by omega
    rw [hj_eq, ← hy]; nlinarith

/-- Odd-step transition under `qPlus` in terms of `decompJPlus` and `decompKPlus`. -/
theorem qPlus_odd_step {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y) :
    let j := decompJPlus y; let k := decompKPlus y
    qPlus y = 2 ^ (j - 1) * k * y ∧
      qPlus^[j] y = k * (2 ^ j * k - 1) ∧
      (∀ i : ℕ, 0 < i → i < j →
        qPlus^[i] y = 2 ^ (j - i) * (k * (2 ^ j * k - 1)) ∧ Even (qPlus^[i] y)) ∧
      Odd (qPlus^[j] y) ∧ 3 ≤ qPlus^[j] y ∧ (3 ≤ k → y < qPlus^[j] y) := by
  rcases decompPlus_spec hodd with ⟨hj, hk, heq, _⟩
  rcases qPlus_step_of_decomp hj hk heq with ⟨h1, hj_eq, hinter, hodd', hlt⟩
  have hk1 : 1 ≤ decompKPlus y := by rcases hk with ⟨m, hm⟩; omega
  exact ⟨h1, hj_eq, hinter, hodd',
    by rw [hj_eq, ← heq]; exact Nat.le_trans hy (Nat.le_mul_of_pos_left y hk1), hlt⟩

/-- Explicit transition from `(y : ℤ) = 2 ^ (j + 1) * k + ε` to the next odd iterate under
`symMap`. -/
theorem symMap_step_of_decomp {y j k : ℕ} {ε : ℤ} (hj : 1 ≤ j) (hk : Odd k)
    (hε : ε = 1 ∨ ε = -1) (hy : (y : ℤ) = (2 : ℤ) ^ (j + 1) * (k : ℤ) + ε) :
    let q' := Int.natAbs ((2 : ℤ) ^ j * (k : ℤ) + ε)
    symMap y = 2 ^ j * k * q' ∧
      (symMap y : ℤ) = (2 : ℤ) ^ j * (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + ε) ∧
      symMap^[j + 1] y = k * q' ∧
      (symMap^[j + 1] y : ℤ) = (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + ε) ∧
      (∀ i : ℕ, 0 < i → i ≤ j →
        symMap^[i] y = 2 ^ (j + 1 - i) * (k * q') ∧ Even (symMap^[i] y)) ∧
      Odd (symMap^[j + 1] y) ∧
      (3 ≤ k → y < symMap^[j + 1] y ∧ (y : ℤ) < (symMap^[j + 1] y : ℤ)) := by
  intro q'
  have hk1 : 1 ≤ k := by rcases hk with ⟨m, rfl⟩; omega
  have hj2 : (2 : ℤ) ≤ (2 : ℤ) ^ j := by
    rw [show j = 1 + (j - 1) by omega, pow_add]
    have hp : (1 : ℤ) ≤ (2 : ℤ) ^ (j - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hq'_pos : (1 : ℤ) ≤ (2 : ℤ) ^ j * (k : ℤ) + ε := by
    have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
    rcases hε with rfl | rfl <;> nlinarith
  have hq'_cast : (q' : ℤ) = (2 : ℤ) ^ j * (k : ℤ) + ε := Int.natAbs_of_nonneg (by linarith)
  have hy_odd : Odd y := by
    rw [← Int.odd_natCast, hy]
    have hev : Even ((2 : ℤ) ^ (j + 1) * (k : ℤ)) := by
      rw [pow_succ', mul_assoc]; exact even_two_mul _
    rcases hev with ⟨m, hm⟩
    rcases hε with rfl | rfl <;> [exact ⟨m, by linarith⟩; exact ⟨m - 1, by linarith⟩]
  have hq'_odd : Odd q' := by
    rw [← Int.odd_natCast, hq'_cast]
    have hev : Even ((2 : ℤ) ^ j * (k : ℤ)) := by
      rw [show j = (j - 1) + 1 by omega, pow_succ', mul_assoc]; exact even_two_mul _
    rcases hev with ⟨m, hm⟩
    rcases hε with rfl | rfl <;> [exact ⟨m, by linarith⟩; exact ⟨m - 1, by linarith⟩]
  have hy1 : 1 ≤ y ^ 2 := by rcases hy_odd with ⟨m, rfl⟩; exact Nat.one_le_pow 2 _ (by omega)
  have hsq_int : ((y ^ 2 - 1 : ℕ) : ℤ) = ((4 * (2 ^ j * k * q') : ℕ) : ℤ) := by
    rw [Nat.cast_sub hy1]; push_cast; rw [hy, hq'_cast, pow_succ']
    rcases hε with rfl | rfl <;> ring
  have h1 : symMap y = 2 ^ j * k * q' := by
    rw [symMap_of_odd hy_odd, Int.ofNat.inj hsq_int, Nat.mul_div_right _ (by positivity)]
  have hiter : ∀ i : ℕ, 1 ≤ i → i ≤ j + 1 → symMap^[i] y = 2 ^ (j + 1 - i) * (k * q') := by
    intro i hi1 hij
    rw [show i = (i - 1) + 1 by omega, Function.iterate_succ_apply, h1, Nat.mul_assoc (2 ^ j),
      iterate_two_pow_mul (fun _ ↦ symMap_of_even) j (k * q') (i - 1) (by omega),
      show j - (i - 1) = j + 1 - ((i - 1) + 1) by omega]
  have hj1_eq : symMap^[j + 1] y = k * q' := by simpa using hiter (j + 1) (by omega) le_rfl
  have hj1_int : (symMap^[j + 1] y : ℤ) = (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + ε) := by
    rw [hj1_eq]; push_cast; rw [hq'_cast]
  refine ⟨h1, by rw [h1]; push_cast; rw [hq'_cast], hj1_eq, hj1_int,
    fun i hi0 hij ↦ ⟨hiter i hi0 (by omega), ?_⟩, by rw [hj1_eq]; exact hk.mul hq'_odd,
    fun hk3 ↦ ?_⟩
  · rw [hiter i hi0 (by omega), show j + 1 - i = (j - i) + 1 by omega, Nat.pow_succ', Nat.mul_assoc]
    exact even_two_mul _
  · have hk3_int : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk3
    have hlt_int : (y : ℤ) < (symMap^[j + 1] y : ℤ) := by
      rw [hy, hj1_int, pow_succ']; rcases hε with rfl | rfl <;> nlinarith
    exact ⟨by exact_mod_cast hlt_int, hlt_int⟩

/-- Odd-step transition under `symMap` in terms of `decompJSym`, `decompKSym`, and
`decompEpsSym`. -/
theorem symMap_odd_step {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y) :
    let j := decompJSym y; let k := decompKSym y; let ε := decompEpsSym y
    let q' := Int.natAbs ((2 : ℤ) ^ j * (k : ℤ) + ε)
    symMap y = 2 ^ j * k * q' ∧
      (symMap y : ℤ) = (2 : ℤ) ^ j * (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + ε) ∧
      symMap^[j + 1] y = k * q' ∧
      (symMap^[j + 1] y : ℤ) = (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + ε) ∧
      (∀ i : ℕ, 0 < i → i ≤ j →
        symMap^[i] y = 2 ^ (j + 1 - i) * (k * q') ∧ Even (symMap^[i] y)) ∧
      Odd (symMap^[j + 1] y) ∧
      (3 ≤ k → y < symMap^[j + 1] y ∧ (y : ℤ) < (symMap^[j + 1] y : ℤ)) := by
  rcases decompSym_spec hy hodd with ⟨hj, hk, heps, _, heq⟩
  exact symMap_step_of_decomp hj hk heps heq

/-! ### Terminal numbers, cycle structures, and exceptional odd parts -/

/-- Terminal numbers of `qMinus`: numbers of the form `2 ^ m + 1` with `m ≥ 1`. -/
def IsTerminalMinus (y : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ y = 2 ^ m + 1
/-- Terminal numbers of `qPlus`: numbers of the form `2 ^ m - 1` with `m ≥ 1`. -/
def IsTerminalPlus (y : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ y = 2 ^ m - 1
/-- Terminal numbers of `symMap`: numbers of the form `2 ^ m + 1` or `2 ^ m - 1` with `m ≥ 1`. -/
def IsTerminalSym (y : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ (y = 2 ^ m + 1 ∨ y = 2 ^ m - 1)

/-- Unfolding equation for `IsTerminalMinus`. -/
theorem isTerminalMinus_def (y : ℕ) : IsTerminalMinus y = (∃ m : ℕ, 1 ≤ m ∧ y = 2 ^ m + 1) := by rfl
/-- Unfolding equation for `IsTerminalPlus`. -/
theorem isTerminalPlus_def (y : ℕ) : IsTerminalPlus y = (∃ m : ℕ, 1 ≤ m ∧ y = 2 ^ m - 1) := by rfl
/-- Unfolding equation for `IsTerminalSym`. -/
theorem isTerminalSym_def (y : ℕ) :
    IsTerminalSym y = (∃ m : ℕ, 1 ≤ m ∧ (y = 2 ^ m + 1 ∨ y = 2 ^ m - 1)) := by rfl

/-- `IsTerminalSym y` holds iff `y` is terminal for `qMinus` or `qPlus`. -/
theorem isTerminalSym_iff (y : ℕ) : IsTerminalSym y ↔ IsTerminalMinus y ∨ IsTerminalPlus y := by
  simp only [isTerminalSym_def, isTerminalMinus_def, isTerminalPlus_def]
  exact ⟨fun ⟨m, hm, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨m, hm, h1⟩) (fun h2 ↦ Or.inr ⟨m, hm, h2⟩),
    fun h ↦ h.elim (fun ⟨m, hm, h1⟩ ↦ ⟨m, hm, Or.inl h1⟩) (fun ⟨m, hm, h2⟩ ↦ ⟨m, hm, Or.inr h2⟩)⟩

/-- Every terminal number of `qMinus` is odd and at least `3`. -/
theorem IsTerminalMinus.odd_and_three_le {y : ℕ} (h : IsTerminalMinus y) : Odd y ∧ 3 ≤ y := by
  rcases h with ⟨m, hm, rfl⟩; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hp : 1 ≤ 2 ^ m' := Nat.one_le_pow _ _ (by decide)
  rw [Nat.pow_succ']; exact ⟨(even_two_mul _).add_one, by omega⟩
/-- Every terminal number of `qPlus` is odd and at least `1`. -/
theorem IsTerminalPlus.odd_and_one_le {y : ℕ} (h : IsTerminalPlus y) : Odd y ∧ 1 ≤ y := by
  rcases h with ⟨m, hm, rfl⟩; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hp : 1 ≤ 2 ^ m' := Nat.one_le_pow _ _ (by decide)
  rw [Nat.pow_succ']; exact ⟨⟨2 ^ m' - 1, by omega⟩, by omega⟩
/-- Every terminal number of `symMap` is odd and at least `1`. -/
theorem IsTerminalSym.odd_and_one_le {y : ℕ} (h : IsTerminalSym y) : Odd y ∧ 1 ≤ y := by
  rcases (isTerminalSym_iff y).mp h with hm | hp
  · exact ⟨hm.odd_and_three_le.1, by have := hm.odd_and_three_le.2; omega⟩
  · exact hp.odd_and_one_le

/-- `1` is a terminal number of `qPlus`. -/
theorem isTerminalPlus_one : IsTerminalPlus 1 := ⟨1, le_rfl, rfl⟩
/-- `1` is a terminal number of `symMap`. -/
theorem isTerminalSym_one : IsTerminalSym 1 := ⟨1, le_rfl, Or.inr rfl⟩
/-- `3` is a terminal number of `symMap`. -/
theorem isTerminalSym_three : IsTerminalSym 3 := ⟨1, le_rfl, Or.inl rfl⟩

/-- For odd `y ≥ 3`, `IsTerminalMinus y` holds if and only if `decompKMinus y = 1`. -/
theorem isTerminalMinus_iff_decompKMinus_eq_one {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y) :
    IsTerminalMinus y ↔ decompKMinus y = 1 := by
  refine ⟨?_, fun hk1 ↦ ?_⟩
  · rintro ⟨m, _, rfl⟩; exact (decompMinus_eq_of_eq (j := m) (k := 1) odd_one (by ring)).2
  · rcases decompMinus_spec hy hodd with ⟨hj, _, heq⟩
    rw [hk1, Nat.mul_one] at heq; exact ⟨decompJMinus y, hj, heq⟩
/-- For odd `y`, `IsTerminalPlus y` holds if and only if `decompKPlus y = 1`. -/
theorem isTerminalPlus_iff_decompKPlus_eq_one {y : ℕ} (hodd : Odd y) :
    IsTerminalPlus y ↔ decompKPlus y = 1 := by
  refine ⟨?_, fun hk1 ↦ ?_⟩
  · rintro ⟨m, _, rfl⟩; exact (decompPlus_eq_of_eq (j := m) (k := 1) odd_one (by simp)).2
  · rcases decompPlus_spec hodd with ⟨hj, _, heq, _⟩
    rw [hk1, Nat.mul_one] at heq; exact ⟨decompJPlus y, hj, heq⟩

/-- For odd `y ≥ 3`, `IsTerminalSym y` holds if and only if `decompKSym y = 1`. -/
theorem isTerminalSym_iff_decompKSym_eq_one {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y) :
    IsTerminalSym y ↔ decompKSym y = 1 := by
  constructor
  · rintro ⟨m, hm, rfl | rfl⟩
    · rcases eq_or_ne m 1 with rfl | hm1
      · exact (decompSym_eq_of_eq (j := 1) (k := 1) (ε := -1) le_rfl odd_one
          (Or.inr rfl) (by norm_num)).2.1
      · have heq : ((2 ^ m + 1 : ℕ) : ℤ) = (2 : ℤ) ^ ((m - 1) + 1) * (1 : ℤ) + 1 := by
          rw [show (m - 1) + 1 = m by omega]; push_cast; ring
        exact (decompSym_eq_of_eq (by omega) odd_one (Or.inl rfl) heq).2.1
    · have hm2 : 2 ≤ m := by rcases eq_or_ne m 1 with rfl | hne <;> omega
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      have heq : ((2 ^ m - 1 : ℕ) : ℤ) = (2 : ℤ) ^ ((m - 1) + 1) * (1 : ℤ) + (-1) := by
        rw [show (m - 1) + 1 = m by omega, Nat.cast_sub hpos]; push_cast; ring
      exact (decompSym_eq_of_eq (by omega) odd_one (Or.inr rfl) heq).2.1
  · intro hk1; rcases decompSym_spec hy hodd with ⟨hj, _, heps, _, heq⟩
    rw [hk1, Nat.cast_one, mul_one] at heq
    rcases heps with h1 | hm1
    · have hc : (y : ℤ) = ((2 ^ (decompJSym y + 1) + 1 : ℕ) : ℤ) := by push_cast; linarith
      exact ⟨decompJSym y + 1, by omega, Or.inl (Int.ofNat.inj hc)⟩
    · have hc : (y : ℤ) = ((2 ^ (decompJSym y + 1) - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]; push_cast; linarith
      exact ⟨decompJSym y + 1, by omega, Or.inr (Int.ofNat.inj hc)⟩

/-- Non-terminal odd `y ≥ 3` have `3 ≤ decompKMinus y`. -/
theorem three_le_decompKMinus_of_not_isTerminalMinus {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y)
    (ht : ¬ IsTerminalMinus y) : 3 ≤ decompKMinus y := by
  have hne1 := mt (isTerminalMinus_iff_decompKMinus_eq_one hy hodd).mpr ht
  rcases (decompMinus_spec hy hodd).2.1 with ⟨m, hm⟩; omega
/-- Non-terminal odd `y` have `3 ≤ decompKPlus y`. -/
theorem three_le_decompKPlus_of_not_isTerminalPlus {y : ℕ} (hodd : Odd y)
    (ht : ¬ IsTerminalPlus y) : 3 ≤ decompKPlus y := by
  have hne1 := mt (isTerminalPlus_iff_decompKPlus_eq_one hodd).mpr ht
  rcases (decompPlus_spec hodd).2.1 with ⟨m, hm⟩; omega
/-- Non-terminal odd `y ≥ 3` have `3 ≤ decompKSym y`. -/
theorem three_le_decompKSym_of_not_isTerminalSym {y : ℕ} (hy : 3 ≤ y) (hodd : Odd y)
    (ht : ¬ IsTerminalSym y) : 3 ≤ decompKSym y := by
  have hne1 := mt (isTerminalSym_iff_decompKSym_eq_one hy hodd).mpr ht
  rcases (decompSym_spec hy hodd).2.1 with ⟨m, hm⟩; omega

private theorem cycle_props_of_halving {f : ℕ → ℕ} {m y : ℕ} (hm : 1 ≤ m) (hodd : Odd y)
    (hper : Function.IsPeriodicPt f m y)
    (hmid : ∀ i : ℕ, 0 < i → i < m → f^[i] y = 2 ^ (m - i) * y ∧ Even (f^[i] y)) :
    Function.minimalPeriod f y = m ∧
      (Finset.range m).image (fun i ↦ f^[i] y) = (Finset.range m).image (fun i ↦ 2 ^ i * y) ∧
      ((Finset.range m).image (fun i ↦ f^[i] y)).card = m := by
  have hmin : Function.minimalPeriod f y = m := by
    have hle := hper.minimalPeriod_le (by omega)
    have hpos := hper.minimalPeriod_pos (by omega)
    by_contra hne
    have hev := (hmid _ hpos (by omega)).2
    rw [Function.iterate_minimalPeriod] at hev
    exact Nat.not_even_iff_odd.mpr hodd hev
  refine ⟨hmin, ?_, ?_⟩
  · ext x; simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨i, hi, hx⟩ ↦ ?_, fun ⟨j, hj, hx⟩ ↦ ?_⟩
    · rcases i.eq_zero_or_pos with rfl | hi0
      · exact ⟨0, hm, by simpa using hx⟩
      · exact ⟨m - i, by omega, by rw [← hx, (hmid i hi0 hi).1]⟩
    · rcases j.eq_zero_or_pos with rfl | hj0
      · exact ⟨0, hm, by simpa using hx⟩
      · exact ⟨m - j, by omega, by
          rw [(hmid (m - j) (by omega) (by omega)).1, show m - (m - j) = j by omega, hx]⟩
  · have hinj : Set.InjOn (fun i ↦ f^[i] y) ↑(Finset.range m) := fun a ha b hb hab ↦ by
      simp only [Finset.coe_range, Set.mem_Iio, ← hmin] at ha hb
      exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Under `qMinus`, `2 ^ m + 1` (`m ≥ 1`) is a periodic point of period `m`. -/
theorem qMinus_isPeriodicPt_terminal {m : ℕ} (hm : 1 ≤ m) :
    Function.IsPeriodicPt qMinus m (2 ^ m + 1) := by
  change qMinus^[m] (2 ^ m + 1) = 2 ^ m + 1
  simpa using (qMinus_step_of_decomp (y := 2 ^ m + 1) (j := m) (k := 1) hm odd_one (by ring)).2.1

private theorem qMinus_cycle_all {m : ℕ} (hm : 1 ≤ m) :
    Function.minimalPeriod qMinus (2 ^ m + 1) = m ∧
      (Finset.range m).image (fun i ↦ qMinus^[i] (2 ^ m + 1)) =
        (Finset.range m).image (fun i ↦ 2 ^ i * (2 ^ m + 1)) ∧
      ((Finset.range m).image (fun i ↦ qMinus^[i] (2 ^ m + 1))).card = m :=
  cycle_props_of_halving hm (IsTerminalMinus.odd_and_three_le ⟨m, hm, rfl⟩).1
    (qMinus_isPeriodicPt_terminal hm) fun i hi0 hi ↦ by
      simpa using (qMinus_step_of_decomp (y := 2 ^ m + 1) (j := m) (k := 1) hm odd_one
        (by ring)).2.2.1 i hi0 hi

/-- Under `qMinus`, `2 ^ m + 1` (`m ≥ 1`) has minimal period `m`. -/
theorem qMinus_minimalPeriod_terminal {m : ℕ} (hm : 1 ≤ m) :
    Function.minimalPeriod qMinus (2 ^ m + 1) = m := (qMinus_cycle_all hm).1
/-- The `m`-cycle of `2 ^ m + 1` under `qMinus` consists of `2 ^ i * (2 ^ m + 1)` for `i < m`. -/
theorem qMinus_cycle_image {m : ℕ} (hm : 1 ≤ m) :
    (Finset.range m).image (fun i ↦ qMinus^[i] (2 ^ m + 1)) =
      (Finset.range m).image (fun i ↦ 2 ^ i * (2 ^ m + 1)) := (qMinus_cycle_all hm).2.1
/-- The cycle of `2 ^ m + 1` under `qMinus` has exact cardinality `m`. -/
theorem qMinus_cycle_card {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.range m).image (fun i ↦ qMinus^[i] (2 ^ m + 1))).card = m := (qMinus_cycle_all hm).2.2

/-- Under `qPlus`, `2 ^ m - 1` (`m ≥ 1`) is a periodic point of period `m`. -/
theorem qPlus_isPeriodicPt_terminal {m : ℕ} (hm : 1 ≤ m) :
    Function.IsPeriodicPt qPlus m (2 ^ m - 1) := by
  change qPlus^[m] (2 ^ m - 1) = 2 ^ m - 1
  simpa using (qPlus_step_of_decomp (y := 2 ^ m - 1) (j := m) (k := 1) hm odd_one (by simp)).2.1

private theorem qPlus_cycle_all {m : ℕ} (hm : 1 ≤ m) :
    Function.minimalPeriod qPlus (2 ^ m - 1) = m ∧
      (Finset.range m).image (fun i ↦ qPlus^[i] (2 ^ m - 1)) =
        (Finset.range m).image (fun i ↦ 2 ^ i * (2 ^ m - 1)) ∧
      ((Finset.range m).image (fun i ↦ qPlus^[i] (2 ^ m - 1))).card = m :=
  cycle_props_of_halving hm (IsTerminalPlus.odd_and_one_le ⟨m, hm, rfl⟩).1
    (qPlus_isPeriodicPt_terminal hm) fun i hi0 hi ↦ by
      simpa using (qPlus_step_of_decomp (y := 2 ^ m - 1) (j := m) (k := 1) hm odd_one
        (by simp)).2.2.1 i hi0 hi

/-- Under `qPlus`, `2 ^ m - 1` (`m ≥ 1`) has minimal period `m`. -/
theorem qPlus_minimalPeriod_terminal {m : ℕ} (hm : 1 ≤ m) :
    Function.minimalPeriod qPlus (2 ^ m - 1) = m := (qPlus_cycle_all hm).1
/-- The `m`-cycle of `2 ^ m - 1` under `qPlus` consists of `2 ^ i * (2 ^ m - 1)` for `i < m`. -/
theorem qPlus_cycle_image {m : ℕ} (hm : 1 ≤ m) :
    (Finset.range m).image (fun i ↦ qPlus^[i] (2 ^ m - 1)) =
      (Finset.range m).image (fun i ↦ 2 ^ i * (2 ^ m - 1)) := (qPlus_cycle_all hm).2.1
/-- The cycle of `2 ^ m - 1` under `qPlus` has exact cardinality `m`. -/
theorem qPlus_cycle_card {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.range m).image (fun i ↦ qPlus^[i] (2 ^ m - 1))).card = m := (qPlus_cycle_all hm).2.2

private theorem symMap_terminal_reaches_zero_aux {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, symMap^[i] (Int.natAbs ((2 : ℤ) ^ m + ε)) = 0
  | 0, hm => absurd hm (by omega)
  | 1, _ => by rcases hε with rfl | rfl <;> [exact ⟨3, by decide⟩; exact ⟨1, by decide⟩]
  | j + 2, _ => by
    have hj : 1 ≤ j + 1 := by omega
    have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (j + 2) + ε := by
      have hp : (1 : ℤ) ≤ (2 : ℤ) ^ (j + 2) := one_le_pow₀ (by norm_num)
      rcases hε with rfl | rfl <;> linarith
    have heq : ((Int.natAbs ((2 : ℤ) ^ (j + 2) + ε) : ℕ) : ℤ) =
        (2 : ℤ) ^ ((j + 1) + 1) * (1 : ℤ) + ε := by
      rw [Int.natAbs_of_nonneg hpos]; ring
    have hstep := (symMap_step_of_decomp hj odd_one hε heq).2.2.1
    rw [Nat.cast_one, mul_one, Nat.one_mul] at hstep
    rcases symMap_terminal_reaches_zero_aux hε (j + 1) hj with ⟨i, hi⟩
    exact ⟨i + (j + 2), by rw [Function.iterate_add_apply, hstep, hi]⟩

/-- Under `symMap`, the orbit of every terminal number reaches the fixed point `0`. -/
theorem symMap_reaches_zero_of_isTerminalSym {y : ℕ} (hy : IsTerminalSym y) :
    ∃ i : ℕ, symMap^[i] y = 0 := by
  rcases hy with ⟨m, hm, rfl | rfl⟩
  · have h : Int.natAbs ((2 : ℤ) ^ m + 1) = 2 ^ m + 1 := by
      rw [show (2 : ℤ) ^ m + 1 = ((2 ^ m + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    simpa [h] using symMap_terminal_reaches_zero_aux (Or.inl rfl) m hm
  · have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    have h : Int.natAbs ((2 : ℤ) ^ m + (-1)) = 2 ^ m - 1 := by
      rw [show (2 : ℤ) ^ m + (-1) = ((2 ^ m - 1 : ℕ) : ℤ) by
        rw [Nat.cast_sub hpos]; push_cast; ring, Int.natAbs_natCast]
    simpa [h] using symMap_terminal_reaches_zero_aux (Or.inr rfl) m hm

/-- Predicate for exceptional odd parts `q > 1`: odd numbers greater than `1` that are not
terminal for the map `f` yet have a bounded orbit under `f`. -/
def IsExceptionalOddPart (f : ℕ → ℕ) (IsTerm : ℕ → Prop) (q : ℕ) : Prop :=
  Odd q ∧ 1 < q ∧ ¬ IsTerm q ∧ IsBoundedOrbit f q

/-- Unfolding equation for `IsExceptionalOddPart`. -/
theorem isExceptionalOddPart_def (f : ℕ → ℕ) (IsTerm : ℕ → Prop) (q : ℕ) :
    IsExceptionalOddPart f IsTerm q = (Odd q ∧ 1 < q ∧ ¬ IsTerm q ∧ IsBoundedOrbit f q) := by rfl

/-- Completing the square on `k * (2 ^ j * k + ε) = 2 ^ m + δ` yields
`(2 ^ (j + 1) * k + ε) ^ 2 = 2 ^ (m + j + 2) + δ * 2 ^ (j + 2) + 1`. -/
theorem key_eq_iff_square_eq {j k m : ℕ} {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + ε) = (2 : ℤ) ^ m + δ ↔
      ((2 : ℤ) ^ (j + 1) * (k : ℤ) + ε) ^ 2 =
        (2 : ℤ) ^ (m + j + 2) + δ * (2 : ℤ) ^ (j + 2) + 1 := by
  have hpow_ne : (2 : ℤ) ^ (j + 2) ≠ 0 := by positivity
  have hident :
      ((2 : ℤ) ^ (j + 1) * (k : ℤ) + ε) ^ 2 -
          ((2 : ℤ) ^ (m + j + 2) + δ * (2 : ℤ) ^ (j + 2) + 1) =
        (2 : ℤ) ^ (j + 2) *
          ((k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + ε) - ((2 : ℤ) ^ m + δ)) := by
    rw [show m + j + 2 = m + (j + 2) by omega, pow_add, show j + 2 = (j + 1) + 1 by omega,
      pow_succ', pow_succ']
    rcases hε with rfl | rfl <;> ring
  refine ⟨fun h ↦ by rw [h, sub_self, mul_zero] at hident; linarith, fun h ↦ ?_⟩
  have hmul : (2 : ℤ) ^ (j + 2) *
      ((k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + ε) - ((2 : ℤ) ^ m + δ)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpow_ne)

end Papers.arxiv_2610_10660
