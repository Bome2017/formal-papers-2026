module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Mathlib.Data.List.TFAE

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.TFAE

/-!
# Kummer's Theorem and Bernard–Letac Fundamental Equivalence

Formalization of the combinatorial, number-theoretic, and path-space foundations of the
Bernard–Letac fair-sampling construction from `arXiv:2608.20234v2` (*Algorithms, Complexity, and
Entropy of the Bernard--Letac Fair-Sampling Construction* by Claude Gravel).

## Main declarations

- `thm_kummer`, `thm_kummer_sum`, `padicValNat_multinomialCoeff_eq_sub_digitSum_div`,
  `not_prime_dvd_multinomialCoeff_iff`: Kummer's carry theorem for multinomial coefficients and
  the multinomial Lucas corollary.
- `finite_wordCounts_eq`, `card_wordCounts_eq_multinomialCoeff`, `wordCylinder`,
  `sourceMeasure_wordCylinder`, `sourceMeasure_walkState_eq`, `isStoppingTime_hittingTime`:
  path counts, law of `walkState`, and stopping-time measurability of `hittingTime`.
- `multinomialCoeff_eq_avoidingCount_add_sum`, `avoidingCount_eq_sum_sub`, `thm_BL_fundamental`:
  avoiding-path decomposition and the Bernard–Letac fundamental divisibility equivalence.

## Source correspondence

Read against `manuscript_arxiv_v2.tex` (`arXiv:2608.20234v2`):

- Section 1 (`\label{sec:intro}`, L218–228): `sourceMeasure_walkState_eq`,
  `isStoppingTime_hittingTime`.
- Section 1 (`\label{thm:BL-fundamental}`, L234–242): `thm_BL_fundamental`.
- Section 1 (`\label{thm:kummer}`, L253–258): `thm_kummer` and multinomial Lucas corollary.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2608_20234

/-! ### Kummer's carry theorem and multinomial Lucas corollary -/

section Kummer

variable {I : Type*}

private lemma nat_mod_pow_succ {p : ℕ} (hp : 0 < p) (α n : ℕ) :
    n % p ^ (α + 1) = n % p ^ α + p ^ α * baseDigit p α n := by
  rw [baseDigit_def]
  have hdiv : n = p ^ (α + 1) * (n / p ^ α / p) + (n % p ^ α + p ^ α * (n / p ^ α % p)) := by
    have h1 := (Nat.div_add_mod n (p ^ α)).symm
    have h2 := (Nat.div_add_mod (n / p ^ α) p).symm
    rw [h2] at h1
    rw [pow_succ]; linarith
  have hlt : n % p ^ α + p ^ α * (n / p ^ α % p) < p ^ (α + 1) := by
    have h1 := Nat.mod_lt n (pow_pos hp α)
    have h2 : n / p ^ α % p + 1 ≤ p := Nat.mod_lt _ hp
    rw [pow_succ]; nlinarith [pow_pos hp α]
  conv_lhs => rw [hdiv]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Base-`p` column-sum remainder and carry identity at prefix length `α + 1`. -/
lemma sum_mod_pow_succ_eq (p : ℕ) (hp : 2 ≤ p) (x : I →₀ ℕ) (α : ℕ) :
    ∑ i ∈ x.support, x i % p ^ (α + 1) =
      monWeight x % p ^ (α + 1) + p ^ (α + 1) * kummerCarry p x α := by
  have hp_pos : 0 < p := by omega
  induction α with
  | zero =>
    have h1 : ∀ i, x i % p ^ 1 = baseDigit p 0 (x i) := fun i ↦ by simp [baseDigit_def]
    simp_rw [zero_add, h1, pow_one, kummerCarry_zero]
    have hmod : monWeight x % p = (∑ i ∈ x.support, baseDigit p 0 (x i)) % p := by
      rw [monWeight_def, Finsupp.sum, Finset.sum_nat_mod]; simp [baseDigit_def]
    rw [hmod, Nat.mod_add_div]
  | succ α ih =>
    have hsplit : ∀ i, x i % p ^ (α + 2) =
        x i % p ^ (α + 1) + p ^ (α + 1) * baseDigit p (α + 1) (x i) :=
      fun i ↦ nat_mod_pow_succ hp_pos (α + 1) (x i)
    set C := kummerCarry p x α + ∑ i ∈ x.support, baseDigit p (α + 1) (x i)
    have hC : C = C % p + p * kummerCarry p x (α + 1) := by
      rw [kummerCarry_succ]; exact (Nat.mod_add_div C p).symm
    have hLHS : ∑ i ∈ x.support, x i % p ^ (α + 2) =
        (monWeight x % p ^ (α + 1) + p ^ (α + 1) * (C % p)) +
          p ^ (α + 2) * kummerCarry p x (α + 1) := by
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
      calc monWeight x % p ^ (α + 1) + p ^ (α + 1) * kummerCarry p x α +
            p ^ (α + 1) * ∑ i ∈ x.support, baseDigit p (α + 1) (x i)
          = monWeight x % p ^ (α + 1) + p ^ (α + 1) * C := by ring
        _ = monWeight x % p ^ (α + 1) +
              p ^ (α + 1) * (C % p + p * kummerCarry p x (α + 1)) := by rw [← hC]
        _ = (monWeight x % p ^ (α + 1) + p ^ (α + 1) * (C % p)) +
              p ^ (α + 2) * kummerCarry p x (α + 1) := by rw [pow_succ p (α + 1)]; ring
    have hbound : monWeight x % p ^ (α + 1) + p ^ (α + 1) * (C % p) < p ^ (α + 2) := by
      have h1 := Nat.mod_lt (monWeight x) (pow_pos hp_pos (α + 1))
      have h2 : C % p + 1 ≤ p := Nat.mod_lt C hp_pos
      rw [pow_succ p (α + 1)]; nlinarith [pow_pos hp_pos (α + 1)]
    have hsum_mod : monWeight x % p ^ (α + 2) =
        (∑ i ∈ x.support, x i % p ^ (α + 2)) % p ^ (α + 2) := by
      rw [monWeight_def, Finsupp.sum, Finset.sum_nat_mod]
    rw [hsum_mod, hLHS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]

/-- Product upper bound `kummerCarry p x α * p ^ (α + 1) ≤ monWeight x`. -/
lemma kummerCarry_mul_pow_le {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ) (α : ℕ) :
    kummerCarry p x α * p ^ (α + 1) ≤ monWeight x := by
  have hcol := sum_mod_pow_succ_eq p hp x α
  have hle : ∑ i ∈ x.support, x i % p ^ (α + 1) ≤ monWeight x := by
    rw [monWeight_def, Finsupp.sum]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mod_le _ _
  have hle2 : p ^ (α + 1) * kummerCarry p x α ≤ ∑ i ∈ x.support, x i % p ^ (α + 1) := by
    rw [hcol]; exact Nat.le_add_left _ _
  simpa [Nat.mul_comm] using hle2.trans hle

/-- If `monWeight x < p ^ (α + 1)`, then `kummerCarry p x α = 0`. -/
lemma kummerCarry_eq_zero_of_lt {p : ℕ} (hp : 2 ≤ p) {x : I →₀ ℕ} {α : ℕ}
    (hlt : monWeight x < p ^ (α + 1)) : kummerCarry p x α = 0 := by
  by_contra hne
  have hge : p ^ (α + 1) ≤ kummerCarry p x α * p ^ (α + 1) := by
    simpa using Nat.mul_le_mul_right (p ^ (α + 1)) (Nat.pos_of_ne_zero hne)
  exact hlt.not_ge ((kummerCarry_mul_pow_le hp x α).trans' hge)

/-- Carries vanish at all positions `α ≥ monWeight x`. -/
lemma kummerCarry_eq_zero_of_le {p : ℕ} (hp : 2 ≤ p) {x : I →₀ ℕ} {α : ℕ}
    (hle : monWeight x ≤ α) : kummerCarry p x α = 0 := by
  refine kummerCarry_eq_zero_of_lt hp ?_
  calc monWeight x ≤ α := hle
    _ < α + 1 := Nat.lt_succ_self α
    _ < 2 ^ (α + 1) := Nat.lt_two_pow_self
    _ ≤ p ^ (α + 1) := Nat.pow_le_pow_left hp _

/-- Single-column addition identity: incoming carry plus coordinate digits equals weight digit
plus `p` times outgoing carry. -/
lemma kummerCarryIn_add_sum_baseDigit {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ) (α : ℕ) :
    kummerCarryIn p x α + ∑ i ∈ x.support, baseDigit p α (x i) =
      baseDigit p α (monWeight x) + p * kummerCarry p x α := by
  have hp_pos : 0 < p := by omega
  cases α with
  | zero =>
    have h0 := sum_mod_pow_succ_eq p hp x 0
    simp only [zero_add, pow_one] at h0
    simp only [kummerCarryIn_zero, zero_add, baseDigit_def, pow_zero, Nat.div_one, h0]
  | succ β =>
    have h1 := sum_mod_pow_succ_eq p hp x β
    have h2 := sum_mod_pow_succ_eq p hp x (β + 1)
    have hsplit : ∑ i ∈ x.support, x i % p ^ (β + 2) =
        ∑ i ∈ x.support, x i % p ^ (β + 1) +
          p ^ (β + 1) * ∑ i ∈ x.support, baseDigit p (β + 1) (x i) := by
      simp_rw [nat_mod_pow_succ hp_pos (β + 1), Finset.sum_add_distrib, ← Finset.mul_sum]
    have hwt := nat_mod_pow_succ hp_pos (β + 1) (monWeight x)
    have h1eq : ∑ i ∈ x.support, x i % p ^ (β + 2) =
        monWeight x % p ^ (β + 1) + p ^ (β + 1) *
          (kummerCarry p x β + ∑ i ∈ x.support, baseDigit p (β + 1) (x i)) := by
      rw [hsplit, h1]; ring
    have h2eq : ∑ i ∈ x.support, x i % p ^ (β + 2) =
        monWeight x % p ^ (β + 1) + p ^ (β + 1) *
          (baseDigit p (β + 1) (monWeight x) + p * kummerCarry p x (β + 1)) := by
      rw [show β + 2 = β + 1 + 1 from rfl, h2, hwt, pow_succ p (β + 1)]; ring
    rw [← kummerCarry_def p x β]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos _)
      (Nat.add_left_cancel (h1eq.symm.trans h2eq))

private lemma kummerCarry_telescope_add {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ) (k : ℕ) :
    (p - 1) * ∑ α ∈ Finset.range k, kummerCarry p x α +
        (if k = 0 then 0 else kummerCarry p x (k - 1)) +
        ∑ α ∈ Finset.range k, baseDigit p α (monWeight x) =
      ∑ α ∈ Finset.range k, ∑ i ∈ x.support, baseDigit p α (x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcol := kummerCarryIn_add_sum_baseDigit hp x k
    have hcarry_in : kummerCarryIn p x k = if k = 0 then 0 else kummerCarry p x (k - 1) := by
      cases k with
      | zero => simp
      | succ m => rw [kummerCarry_def, Nat.add_sub_cancel]; rfl
    rw [hcarry_in] at hcol
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
    nlinarith [ih, hcol, hp1]

/-- Telescoping identity relating carry sum and digit sums over the first `k` base-`p` columns. -/
lemma kummerCarry_telescope {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ) (k : ℕ) :
    (p - 1) * ∑ α ∈ Finset.range k, kummerCarry p x α +
        (if k = 0 then 0 else kummerCarry p x (k - 1)) =
      (∑ α ∈ Finset.range k, ∑ i ∈ x.support, baseDigit p α (x i)) -
        ∑ α ∈ Finset.range k, baseDigit p α (monWeight x) :=
  Nat.eq_sub_of_add_eq (kummerCarry_telescope_add hp x k)

private lemma sum_range_baseDigit_eq_natDigitSum {p : ℕ} (hp : 2 ≤ p) :
    ∀ k n : ℕ, n < p ^ k → ∑ α ∈ Finset.range k, baseDigit p α n = natDigitSum p n
  | 0, n, hn => by
    obtain rfl : n = 0 := Nat.lt_one_iff.mp (by simpa using hn)
    simp
  | k + 1, 0, _ => by simp
  | k + 1, n + 1, hn => by
    have ih := sum_range_baseDigit_eq_natDigitSum hp k ((n + 1) / p)
      (Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn))
    rw [Finset.sum_range_succ']
    have hshift : ∀ α, baseDigit p (α + 1) (n + 1) = baseDigit p α ((n + 1) / p) := fun α ↦ by
      simp [baseDigit_def, pow_succ', Nat.div_div_eq_div_mul]
    simp_rw [hshift, ih]
    rw [show baseDigit p 0 (n + 1) = (n + 1) % p by simp [baseDigit_def],
      natDigitSum_def, natDigitSum_def,
      Nat.digits_eq_cons_digits_div (by omega) (Nat.succ_ne_zero n), List.sum_cons, Nat.add_comm]

private lemma natDigitSum_le_self {p : ℕ} (hp : 2 ≤ p) : ∀ n : ℕ, natDigitSum p n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have ih_div := ih (n / p) (Nat.div_lt_self hn (by omega))
      rw [natDigitSum_def, Nat.digits_eq_cons_digits_div (by omega) hn.ne', List.sum_cons,
        ← natDigitSum_def]
      nlinarith [Nat.div_add_mod n p, show 1 ≤ p by omega]

private lemma padicValNat_eq_factorization' {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp.out]

private lemma mul_padicValNat_factorial_add_natDigitSum {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p (Nat.factorial n) + natDigitSum p n = n := by
  have hp : p.Prime := Fact.out
  have hfac := Nat.sub_one_mul_factorization_factorial (n := n) hp
  rw [← padicValNat_eq_factorization', ← natDigitSum_def] at hfac
  rw [hfac, Nat.sub_add_cancel (natDigitSum_le_self hp.two_le n)]

/-- Legendrian digit-sum formula for `(p - 1) * v_p(c(x))`. -/
theorem padicValNat_multinomialCoeff_eq_sub_digitSum_div {p : ℕ} [Fact p.Prime] (x : I →₀ ℕ) :
    (p - 1) * padicValNat p (multinomialCoeff x) =
      (∑ i ∈ x.support, natDigitSum p (x i)) - natDigitSum p (monWeight x) := by
  have hval := congrArg (fun k : ℕ ↦ k.factorization p) (multinomialCoeff_spec x)
  rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero _)
      (multinomialCoeff_pos x).ne', Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_prod_apply (fun i _ ↦ Nat.factorial_ne_zero _)] at hval
  simp_rw [← padicValNat_eq_factorization'] at hval
  have hL : ∑ i ∈ x.support,
        ((p - 1) * padicValNat p (Nat.factorial (x i)) + natDigitSum p (x i)) = monWeight x := by
    simp_rw [mul_padicValNat_factorial_add_natDigitSum]; rw [monWeight_def, Finsupp.sum]
  have hR := mul_padicValNat_factorial_add_natDigitSum (p := p) (monWeight x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hL
  rw [← hval, mul_add] at hR
  exact Nat.eq_sub_of_add_eq (by linarith)

/-- Finite-range version of Kummer's theorem for multinomial coefficients. -/
theorem thm_kummer_sum {p : ℕ} [Fact p.Prime] (x : I →₀ ℕ) :
    padicValNat p (multinomialCoeff x) =
      ∑ α ∈ Finset.range (monWeight x + 1), kummerCarry p x α := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have htel := kummerCarry_telescope hp2 x (monWeight x + 1)
  have hzero : kummerCarry p x (monWeight x) = 0 := kummerCarry_eq_zero_of_le hp2 le_rfl
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hzero,
    add_zero] at htel
  have hlt_w : monWeight x < p ^ (monWeight x + 1) := by
    calc monWeight x < monWeight x + 1 := Nat.lt_succ_self _
      _ < 2 ^ (monWeight x + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ (monWeight x + 1) := Nat.pow_le_pow_left hp2 _
  have hdig_w : ∑ α ∈ Finset.range (monWeight x + 1), baseDigit p α (monWeight x) =
      natDigitSum p (monWeight x) :=
    sum_range_baseDigit_eq_natDigitSum hp2 (monWeight x + 1) (monWeight x) hlt_w
  have hdig_x : ∑ α ∈ Finset.range (monWeight x + 1), ∑ i ∈ x.support, baseDigit p α (x i) =
      ∑ i ∈ x.support, natDigitSum p (x i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi_le : x i ≤ monWeight x := by
      rw [monWeight_def, Finsupp.sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    exact sum_range_baseDigit_eq_natDigitSum hp2 (monWeight x + 1) (x i) (hxi_le.trans_lt hlt_w)
  rw [hdig_w, hdig_x, ← padicValNat_multinomialCoeff_eq_sub_digitSum_div] at htel
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.eq_of_mul_eq_mul_left hp_sub_pos htel.symm

/-- Kummer's theorem for multinomial coefficients: `v_p(c(x)) = ∑' α, q_α(x)`. -/
theorem thm_kummer {p : ℕ} [Fact p.Prime] (x : I →₀ ℕ) :
    padicValNat p (multinomialCoeff x) = ∑' α : ℕ, kummerCarry p x α := by
  have hp : p.Prime := Fact.out
  rw [thm_kummer_sum, tsum_eq_sum]
  intro α hα
  rw [Finset.mem_range, not_lt] at hα
  exact kummerCarry_eq_zero_of_le hp.two_le (Nat.le_of_succ_le hα)

/-- Characterization of non-divisibility `¬ p ∣ c(x)` by vanishing of all Kummer carries. -/
theorem not_prime_dvd_multinomialCoeff_iff_kummerCarry_eq_zero {p : ℕ} [Fact p.Prime]
    (x : I →₀ ℕ) :
    ¬ p ∣ multinomialCoeff x ↔ ∀ α : ℕ, kummerCarry p x α = 0 := by
  have hp : p.Prime := Fact.out
  have hc_ne : multinomialCoeff x ≠ 0 := (multinomialCoeff_pos x).ne'
  have hnot : ¬ p ∣ multinomialCoeff x ↔ padicValNat p (multinomialCoeff x) = 0 := by
    rw [padicValNat_eq_factorization', ← not_iff_not]
    simp only [not_not, Nat.ne_zero_iff_zero_lt]
    exact hp.dvd_iff_one_le_factorization hc_ne
  rw [hnot, thm_kummer_sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h α
    by_cases hlt : α < monWeight x + 1
    · exact h α (Finset.mem_range.mpr hlt)
    · rw [not_lt] at hlt
      exact kummerCarry_eq_zero_of_le hp.two_le (Nat.le_of_succ_le hlt)
  · intro h α _
    exact h α

/-- Multinomial Lucas corollary: `¬ p ∣ c(x)` iff every base-`p` digit column sums to `< p`. -/
theorem not_prime_dvd_multinomialCoeff_iff {p : ℕ} [Fact p.Prime] (x : I →₀ ℕ) :
    ¬ p ∣ multinomialCoeff x ↔ ∀ α : ℕ, ∑ i ∈ x.support, baseDigit p α (x i) < p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  rw [not_prime_dvd_multinomialCoeff_iff_kummerCarry_eq_zero]
  constructor
  · intro h α
    have hin : kummerCarryIn p x α = 0 := by
      cases α with
      | zero => exact kummerCarryIn_zero p x
      | succ β => rw [← kummerCarry_def]; exact h β
    have hzero : (kummerCarryIn p x α + ∑ i ∈ x.support, baseDigit p α (x i)) / p = 0 := by
      have hk := h α
      rw [kummerCarry_def, kummerCarryIn_succ] at hk
      exact hk
    rw [hin, zero_add, Nat.div_eq_zero_iff] at hzero
    exact hzero.resolve_left hp_pos.ne'
  · intro h α
    have hin : ∀ β, kummerCarryIn p x β = 0 := by
      intro β
      induction β with
      | zero => exact kummerCarryIn_zero p x
      | succ γ ih =>
        rw [kummerCarryIn_succ, ih, zero_add]
        exact Nat.div_eq_of_lt (h γ)
    rw [kummerCarry_def]
    exact hin (α + 1)

end Kummer

/-! ### Path counts, law of `walkState`, and stopping-time measurability -/

section WalkAndPaths

variable {I : Type*}

private lemma mem_support_of_mem_wordCounts {w : List I} {x : I →₀ ℕ}
    (hw : wordCounts w = x) {a : I} (ha : a ∈ w) : a ∈ x.support := by
  classical
  subst hw
  rw [Finsupp.mem_support_iff]
  induction w with
  | nil => simp at ha
  | cons b u ih =>
    rw [wordCounts_cons, Finsupp.coe_add, Pi.add_apply]
    rcases List.mem_cons.mp ha with rfl | hau
    · simp [unitVec_apply]
    · have hu := ih hau
      omega

/-- The set of words with a given cumulative symbol count `x : I →₀ ℕ` is finite. -/
theorem finite_wordCounts_eq (x : I →₀ ℕ) : Finite {w : List I // wordCounts w = x} := by
  classical
  let f : {w : List I // wordCounts w = x} → (Fin (monWeight x) → x.support) :=
    fun ⟨w, hw⟩ k ↦
      ⟨w[k.1]'(by rw [← monWeight_wordCounts w, hw]; exact k.2),
        mem_support_of_mem_wordCounts hw (List.getElem_mem _)⟩
  refine Finite.of_injective f ?_
  intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hfeq
  have hlen₁ : w₁.length = monWeight x := by rw [← monWeight_wordCounts w₁, hw₁]
  have hlen₂ : w₂.length = monWeight x := by rw [← monWeight_wordCounts w₂, hw₂]
  ext1
  refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ ↦ ?_
  have hi_w : i < monWeight x := hlen₁ ▸ hi₁
  have hget := congrArg (fun g : Fin (monWeight x) → x.support ↦ (g ⟨i, hi_w⟩).1) hfeq
  exact hget

/-- The set of paths to `x` avoiding `E \ {x}` is finite. -/
theorem finite_isAvoidingPath (E : Set (I →₀ ℕ)) (x : I →₀ ℕ) :
    Finite {w : List I // IsAvoidingPath E x w} := by
  have : Finite {w : List I // wordCounts w = x} := finite_wordCounts_eq x
  refine Finite.of_injective
    (fun (w : {w : List I // IsAvoidingPath E x w}) ↦
      (⟨w.1, ((isAvoidingPath_def E x w.1).mp w.2).1⟩ : {w : List I // wordCounts w = x})) ?_
  intro ⟨w₁, _⟩ ⟨w₂, _⟩ h
  exact Subtype.ext (congrArg (fun z : {w : List I // wordCounts w = x} ↦ z.1) h)

private lemma unitVec_le_of_mem_support {x : I →₀ ℕ} {i : I} (hi : i ∈ x.support) :
    unitVec i ≤ x := by
  classical
  intro j
  rw [unitVec_apply]
  split_ifs with hij
  · subst hij
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  · exact Nat.zero_le _

/-- One-step Pascal recurrence for multinomial coefficients: for `x ≠ 0`,
`c(x) = ∑ i ∈ x.support, c(x - ε^i)`. -/
theorem multinomialCoeff_eq_sum_sub {x : I →₀ ℕ} (hx : x ≠ 0) :
    multinomialCoeff x = ∑ i ∈ x.support, multinomialCoeff (x - unitVec i) := by
  classical
  have hw_pos : 0 < monWeight x := Nat.pos_of_ne_zero ((monWeight_eq_zero_iff x).not.mpr hx)
  set n := monWeight x - 1
  have hw_eq : monWeight x = n + 1 := (Nat.sub_add_cancel hw_pos).symm
  have hP_pos : 0 < ∏ j ∈ x.support, Nat.factorial (x j) :=
    Finset.prod_pos fun j _ ↦ Nat.factorial_pos _
  have hterm : ∀ i ∈ x.support,
      (∏ j ∈ x.support, Nat.factorial (x j)) * multinomialCoeff (x - unitVec i) =
        x i * Nat.factorial n := by
    intro i hi
    have hadd : (x - unitVec i) + unitVec i = x :=
      tsub_add_cancel_of_le (unitVec_le_of_mem_support hi)
    have hw_sub : monWeight (x - unitVec i) = n := by
      have hw1 := congrArg monWeight hadd
      rw [monWeight_add, monWeight_unitVec, hw_eq] at hw1
      exact Nat.add_right_cancel hw1
    have hsub_supp : (x - unitVec i).support ⊆ x.support := fun j hj ↦ by
      rw [Finsupp.mem_support_iff] at hj ⊢
      intro hxj; apply hj; simp [Finsupp.tsub_apply, hxj]
    have hprod_eq : ∏ j ∈ x.support, Nat.factorial ((x - unitVec i) j) =
        ∏ j ∈ (x - unitVec i).support, Nat.factorial ((x - unitVec i) j) := by
      symm; refine Finset.prod_subset hsub_supp fun j _ hj ↦ ?_
      simp [Finsupp.notMem_support_iff.mp hj]
    have hprod_mul : x i * ∏ j ∈ x.support, Nat.factorial ((x - unitVec i) j) =
        ∏ j ∈ x.support, Nat.factorial (x j) := by
      rw [← Finset.mul_prod_erase x.support _ hi, ← Finset.mul_prod_erase x.support _ hi]
      have hfac_i : x i * Nat.factorial ((x - unitVec i) i) = Nat.factorial (x i) := by
        simp [Finsupp.tsub_apply, unitVec_apply, Nat.mul_factorial_pred
          (Finsupp.mem_support_iff.mp hi)]
      have hprod_erase : ∏ j ∈ x.support.erase i, Nat.factorial ((x - unitVec i) j) =
          ∏ j ∈ x.support.erase i, Nat.factorial (x j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [Finsupp.tsub_apply, unitVec_apply, (Finset.mem_erase.mp hj).1.symm]
      rw [← mul_assoc, hfac_i, hprod_erase]
    calc (∏ j ∈ x.support, Nat.factorial (x j)) * multinomialCoeff (x - unitVec i)
        = x i * ((∏ j ∈ (x - unitVec i).support, Nat.factorial ((x - unitVec i) j)) *
            multinomialCoeff (x - unitVec i)) := by rw [← hprod_mul, hprod_eq]; ring
      _ = x i * Nat.factorial n := by rw [multinomialCoeff_spec, hw_sub]
  have hsum : (∏ j ∈ x.support, Nat.factorial (x j)) *
        ∑ i ∈ x.support, multinomialCoeff (x - unitVec i) =
      (∏ j ∈ x.support, Nat.factorial (x j)) * multinomialCoeff x := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      show ∑ i ∈ x.support, x i = monWeight x by rw [monWeight_def, Finsupp.sum],
      hw_eq, ← Nat.factorial_succ, ← hw_eq, multinomialCoeff_spec x]
  exact (Nat.mul_left_cancel hP_pos hsum).symm

/-- The number of words `w : List I` with `wordCounts w = x` equals `multinomialCoeff x`. -/
theorem card_wordCounts_eq_multinomialCoeff (x : I →₀ ℕ) :
    Nat.card {w : List I // wordCounts w = x} = multinomialCoeff x := by
  classical
  suffices h : ∀ n : ℕ, ∀ x : I →₀ ℕ, monWeight x = n →
      Nat.card {w : List I // wordCounts w = x} = multinomialCoeff x from h (monWeight x) x rfl
  intro n
  induction n with
  | zero =>
    rintro x hx; obtain rfl : x = 0 := (monWeight_eq_zero_iff x).mp hx
    let _ : Unique {w : List I // wordCounts w = 0} :=
      { default := ⟨[], wordCounts_nil⟩
        uniq := fun ⟨w, hw⟩ ↦ Subtype.ext (List.eq_nil_of_length_eq_zero
          (by rw [← monWeight_wordCounts w, hw, monWeight_zero])) }
    rw [Nat.card_unique, multinomialCoeff_zero]
  | succ n ih =>
    intro x hx
    have hx_ne : x ≠ 0 := by rintro rfl; simp at hx
    have : Finite {w : List I // wordCounts w = x} := finite_wordCounts_eq x
    have : ∀ i : I, Finite {u : List I // wordCounts u = x - unitVec i} :=
      fun i ↦ finite_wordCounts_eq _
    let _ : Fintype {w : List I // wordCounts w = x} := Fintype.ofFinite _
    let _ : ∀ i : x.support, Fintype {u : List I // wordCounts u = x - unitVec i.1} :=
      fun _ ↦ Fintype.ofFinite _
    have heqv : {w : List I // wordCounts w = x} ≃
        Σ i : x.support, {u : List I // wordCounts u = x - unitVec i.1} :=
      { toFun := fun ⟨w, hw⟩ ↦
          have hwne : w ≠ [] := by rintro rfl; simp at hw; exact hx_ne hw.symm
          have hadd : wordCounts w.dropLast + unitVec (w.getLast hwne) = x := by
            rw [show unitVec (w.getLast hwne) = wordCounts [w.getLast hwne] by
              simp [wordCounts_cons], ← wordCounts_append, List.dropLast_append_getLast hwne, hw]
          have hmem : w.getLast hwne ∈ x.support := by
            rw [Finsupp.mem_support_iff, ← hadd, Finsupp.coe_add, Pi.add_apply, unitVec_apply]
            simp
          ⟨⟨w.getLast hwne, hmem⟩, ⟨w.dropLast, by
            dsimp only; rw [← hadd, add_tsub_cancel_right]⟩⟩
        invFun := fun ⟨⟨i, hi⟩, ⟨u, hu⟩⟩ ↦
          ⟨u ++ [i], by
            rw [wordCounts_append, hu, wordCounts_cons, wordCounts_nil, add_zero]
            exact tsub_add_cancel_of_le (unitVec_le_of_mem_support hi)⟩
        left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (List.dropLast_append_getLast
          (by rintro rfl; simp at hw; exact hx_ne hw.symm))
        right_inv := fun ⟨⟨i, hi⟩, ⟨u, hu⟩⟩ ↦ by
          dsimp only
          have hne : u ++ [i] ≠ [] := List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil i [])
          have hlast : (u ++ [i]).getLast hne = i := List.getLast_concat
          refine Sigma.ext (Subtype.ext hlast)
            ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp only [hlast])).mpr List.dropLast_concat) }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sigma,
      multinomialCoeff_eq_sum_sub hx_ne]
    simp_rw [← Nat.card_eq_fintype_card]
    rw [Finset.sum_coe_sort x.support
      (fun i ↦ Nat.card {u : List I // wordCounts u = x - unitVec i})]
    refine Finset.sum_congr rfl fun i hi ↦ ih (x - unitVec i) ?_
    have hw1 := congrArg monWeight (tsub_add_cancel_of_le (unitVec_le_of_mem_support hi))
    rw [monWeight_add, monWeight_unitVec, hx] at hw1
    exact Nat.add_right_cancel hw1

/-- Cylinder event of sequences `ω : ℕ → I` starting with word `w : List I`. -/
def wordCylinder (w : List I) : Set (ℕ → I) :=
  {ω | ∀ k : Fin w.length, ω k.1 = w[k.1]'k.2}

/-- Definitional unfolding of `wordCylinder`. -/
lemma wordCylinder_def (w : List I) :
    wordCylinder w = {ω | ∀ k : Fin w.length, ω k.1 = w[k.1]'k.2} := by rfl

/-- Membership characterization for `wordCylinder`. -/
@[simp, grind =] lemma mem_wordCylinder (w : List I) (ω : ℕ → I) :
    ω ∈ wordCylinder w ↔ ∀ k : Fin w.length, ω k.1 = w[k.1]'k.2 := by
  rw [wordCylinder_def, Set.mem_ofPred_eq]

/-- Prefix word `(ω 0, ..., ω (t - 1))` of length `t`. -/
def prefixWord (t : ℕ) (ω : ℕ → I) : List I :=
  List.ofFn (fun k : Fin t ↦ ω k.1)

/-- Definitional unfolding of `prefixWord`. -/
lemma prefixWord_def (t : ℕ) (ω : ℕ → I) :
    prefixWord t ω = List.ofFn (fun k : Fin t ↦ ω k.1) := by rfl

/-- Length of `prefixWord t ω` is `t`. -/
@[simp, grind =] lemma length_prefixWord (t : ℕ) (ω : ℕ → I) :
    (prefixWord t ω).length = t := by
  rw [prefixWord_def, List.length_ofFn]

/-- `wordCounts (prefixWord t ω) = walkState t ω`. -/
@[simp, grind =] lemma wordCounts_prefixWord (t : ℕ) (ω : ℕ → I) :
    wordCounts (prefixWord t ω) = walkState t ω := by
  induction t with
  | zero => simp [prefixWord_def]
  | succ t ih =>
    rw [prefixWord_def, List.ofFn_succ', List.concat_eq_append, wordCounts_append]
    have hcast : (List.ofFn fun i : Fin t ↦ ω i.castSucc.1) = prefixWord t ω := by
      rw [prefixWord_def]
      rfl
    rw [hcast, ih, walkState_succ, wordCounts_cons, wordCounts_nil, add_zero]
    rfl

/-- For a word `w` of length `t`, `ω ∈ wordCylinder w` iff `prefixWord t ω = w`. -/
lemma mem_wordCylinder_iff_prefixWord_eq {w : List I} {t : ℕ} (ht : w.length = t) (ω : ℕ → I) :
    ω ∈ wordCylinder w ↔ prefixWord t ω = w := by
  rw [mem_wordCylinder, prefixWord_def]
  constructor
  · intro h
    refine List.ext_getElem (by simp [ht]) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn]
    exact h ⟨i, hi₂⟩
  · intro h k
    have hk : k.1 < t := ht ▸ k.2
    have hget := congrArg (fun l : List I ↦ l[k.1]?) h
    simpa [List.getElem?_ofFn, hk, k.2] using hget

/-- Every cylinder `wordCylinder w` with `w.length ≤ n` is measurable wrt `drawFiltration I n`. -/
lemma measurableSet_wordCylinder_drawFiltration [MeasurableSpace I] [MeasurableSingletonClass I]
    {n : ℕ} {w : List I} (hw : w.length ≤ n) :
    MeasurableSet[drawFiltration I n] (wordCylinder w) := by
  have heq : wordCylinder w = ⋂ k : Fin w.length, (fun ω : ℕ → I ↦ ω k.1) ⁻¹' {w[k.1]'k.2} := by
    ext ω
    simp [mem_wordCylinder]
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ ?_
  have hk_lt : k.1 < n := lt_of_lt_of_le k.2 hw
  have hmeas : Measurable[drawFiltration I n] (fun ω : ℕ → I ↦ ω k.1) := by
    rw [drawFiltration_def]
    exact measurable_prefixFiltration_of_lt _ (fun m ↦ measurable_pi_apply m) hk_lt
  exact hmeas (measurableSet_singleton _)

/-- Every cylinder `wordCylinder w` is measurable in the product σ-algebra. -/
lemma measurableSet_wordCylinder [MeasurableSpace I] [MeasurableSingletonClass I] (w : List I) :
    MeasurableSet (wordCylinder w) :=
  ((drawFiltration I).le w.length) _ (measurableSet_wordCylinder_drawFiltration le_rfl)

private lemma prod_fin_pmf_eq_pmfMonomial (π : PMF I) (w : List I) :
    (∏ k : Fin w.length, π (w[k.1]'k.2)) = pmfMonomial π (wordCounts w) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    have hhead :
        (∏ k : Fin (a :: u).length, π ((a :: u)[k.1]'k.2)) =
          ∏ k : Fin (u.length + 1), π ((a :: u)[k.1]'k.2) := rfl
    rw [hhead, Fin.prod_univ_succ, wordCounts_cons, pmfMonomial_add, pmfMonomial_unitVec]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    exact congrArg (π a * ·) ih

/-- Measure of a finite-word cylinder event under `sourceMeasure π`. -/
theorem sourceMeasure_wordCylinder [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (π : PMF I) (w : List I) :
    sourceMeasure π (wordCylinder w) = pmfMonomial π (wordCounts w) := by
  set t : Finset ℕ := Finset.range w.length
  let s : t → Set I := fun i ↦ {w[i.1]'(Finset.mem_range.mp i.2)}
  have heq : wordCylinder w = t.restrict ⁻¹' Set.pi Set.univ s := by
    ext ω
    simp only [mem_wordCylinder, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.restrict_def, Subtype.forall, Set.mem_singleton_iff, s]
    exact ⟨fun h k hk ↦ h ⟨k, Finset.mem_range.mp hk⟩,
      fun h ⟨k, hk⟩ ↦ h k (Finset.mem_range.mpr hk)⟩
  have hmeas_s : MeasurableSet (Set.pi Set.univ s) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  rw [heq, sourceMeasure_def, ← Measure.map_apply (Finset.measurable_restrict t) hmeas_s,
    Measure.infinitePiNat_map_restrict (μ := fun _ ↦ π.toMeasure) t, Measure.pi_pi]
  have hsing : ∀ i : t, π.toMeasure (s i) = π (w[i.1]'(Finset.mem_range.mp i.2)) := fun i ↦
    PMF.toMeasure_apply_singleton π _ (measurableSet_singleton _)
  simp_rw [hsing]
  let e : t ≃ Fin w.length :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_range.mpr k.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.prod_equiv e (fun i : t ↦ π (w[i.1]'(Finset.mem_range.mp i.2)))
    (fun k ↦ π (w[k.1]'k.2)) (fun _ ↦ rfl)]
  exact prod_fin_pmf_eq_pmfMonomial π w

/-- Exact multinomial law of `walkState t` when `monWeight x = t`. -/
theorem sourceMeasure_walkState_eq [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (π : PMF I) {t : ℕ} {x : I →₀ ℕ} (hx : monWeight x = t) :
    sourceMeasure π {ω | walkState t ω = x} = (multinomialCoeff x : ℝ≥0∞) * pmfMonomial π x := by
  have : Finite {w : List I // wordCounts w = x} := finite_wordCounts_eq x
  let _ : Fintype {w : List I // wordCounts w = x} := Fintype.ofFinite _
  have hunion : {ω | walkState t ω = x} =
      ⋃ w : {w : List I // wordCounts w = x}, wordCylinder w.1 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hω
      refine ⟨prefixWord t ω, ?_, ?_⟩
      · rw [wordCounts_prefixWord, hω]
      · exact (mem_wordCylinder_iff_prefixWord_eq (length_prefixWord t ω) ω).mpr rfl
    · rintro ⟨w, hw, hcyl⟩
      have hlen : w.length = t := by rw [← monWeight_wordCounts w, hw, hx]
      rw [mem_wordCylinder_iff_prefixWord_eq hlen] at hcyl
      rw [← wordCounts_prefixWord, hcyl, hw]
  have hdisj : Pairwise (Function.onFun Disjoint fun w : {w : List I // wordCounts w = x} ↦
      wordCylinder w.1) := by
    intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    have hlen₁ : w₁.length = t := by rw [← monWeight_wordCounts w₁, hw₁, hx]
    have hlen₂ : w₂.length = t := by rw [← monWeight_wordCounts w₂, hw₂, hx]
    rw [mem_wordCylinder_iff_prefixWord_eq hlen₁] at h₁
    rw [mem_wordCylinder_iff_prefixWord_eq hlen₂] at h₂
    exact hne (Subtype.ext (h₁.symm.trans h₂))
  have hmeas : ∀ w : {w : List I // wordCounts w = x}, MeasurableSet (wordCylinder w.1) :=
    fun w ↦ measurableSet_wordCylinder w.1
  rw [hunion, measure_iUnion hdisj hmeas]
  have hterm : ∀ w : {w : List I // wordCounts w = x},
      sourceMeasure π (wordCylinder w.1) = pmfMonomial π x := fun ⟨w, hw⟩ ↦ by
    rw [sourceMeasure_wordCylinder, hw]
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, card_wordCounts_eq_multinomialCoeff x]

/-- When `monWeight x ≠ t`, `{ω | walkState t ω = x}` is empty and has measure `0`. -/
theorem sourceMeasure_walkState_eq_zero_of_ne [MeasurableSpace I]
    (π : PMF I) {t : ℕ} {x : I →₀ ℕ} (hx : monWeight x ≠ t) :
    sourceMeasure π {ω | walkState t ω = x} = 0 := by
  have hempty : {ω : ℕ → I | walkState t ω = x} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ hx ?_
    rw [Set.mem_ofPred_eq] at hω
    rw [← hω, monWeight_walkState]
  rw [hempty, measure_empty]

/-- Characterization of `hittingTime E ω ≤ n` as a bounded existence check. -/
lemma hittingTime_le_coe_iff (E : Set (I →₀ ℕ)) (ω : ℕ → I) (n : ℕ) :
    hittingTime E ω ≤ (n : WithTop ℕ) ↔ ∃ k ∈ Finset.Icc 1 n, walkState k ω ∈ E := by
  constructor
  · intro hle
    have hnonempty : {t : WithTop ℕ |
        ∃ k : ℕ, 1 ≤ k ∧ (k : WithTop ℕ) = t ∧ walkState k ω ∈ E}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : hittingTime E ω = ⊤ := by rw [hittingTime_def, hempty]; simp
      rw [htop] at hle
      exact not_le_of_gt (WithTop.coe_lt_top n) hle
    have hmem : hittingTime E ω ∈
        {t : WithTop ℕ | ∃ k : ℕ, 1 ≤ k ∧ (k : WithTop ℕ) = t ∧ walkState k ω ∈ E} := by
      rw [hittingTime_def]
      exact csInf_mem hnonempty
    rcases hmem with ⟨k, hk1, hkeq, hkE⟩
    rw [← hkeq] at hle
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, WithTop.coe_le_coe.mp hle⟩, hkE⟩
  · rintro ⟨k, hk, hkE⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hle_k : hittingTime E ω ≤ (k : WithTop ℕ) := by
      rw [hittingTime_def]
      exact sInf_le ⟨k, hk1, rfl, hkE⟩
    exact hle_k.trans (WithTop.coe_le_coe.mpr hkn)

/-- The first hitting time `hittingTime E` is a stopping time wrt `drawFiltration I`. -/
theorem isStoppingTime_hittingTime [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (E : Set (I →₀ ℕ)) :
    IsStoppingTime (drawFiltration I) (hittingTime E) := by
  intro n
  change MeasurableSet[drawFiltration I n] {ω : ℕ → I | hittingTime E ω ≤ (n : WithTop ℕ)}
  have heq : {ω : ℕ → I | hittingTime E ω ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ Finset.Icc 1 n,
        ⋃ w : {w : List I // w.length = k ∧ wordCounts w ∈ E}, wordCylinder w.1 := by
    ext ω
    simp only [Set.mem_ofPred_eq, hittingTime_le_coe_iff, Finset.mem_Icc, Set.mem_iUnion,
      exists_prop, Subtype.exists]
    constructor
    · rintro ⟨k, ⟨hk1, hkn⟩, hkE⟩
      refine ⟨k, ⟨hk1, hkn⟩, prefixWord k ω, ⟨length_prefixWord k ω, ?_⟩, ?_⟩
      · rwa [wordCounts_prefixWord]
      · exact (mem_wordCylinder_iff_prefixWord_eq (length_prefixWord k ω) ω).mpr rfl
    · rintro ⟨k, ⟨hk1, hkn⟩, w, ⟨hwlen, hwE⟩, hcyl⟩
      refine ⟨k, ⟨hk1, hkn⟩, ?_⟩
      rw [mem_wordCylinder_iff_prefixWord_eq hwlen] at hcyl
      rwa [← wordCounts_prefixWord, hcyl]
  rw [heq]
  refine MeasurableSet.biUnion (Finset.Icc 1 n).countable_toSet fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  refine MeasurableSet.iUnion fun w ↦ ?_
  exact measurableSet_wordCylinder_drawFiltration (w.2.1.le.trans hkn)

end WalkAndPaths

/-! ### Avoiding-path decomposition and the Bernard–Letac fundamental theorem -/

section Fundamental

variable {I : Type*}

/-- Downset `{y : I →₀ ℕ | y ≤ x}` is finite for every `x : I →₀ ℕ`. -/
theorem finite_setOf_le (x : I →₀ ℕ) : Set.Finite {y : I →₀ ℕ | y ≤ x} := by
  classical
  let f : {y : I →₀ ℕ // y ≤ x} → ∀ i : x.support, Fin (x i.1 + 1) :=
    fun ⟨y, hy⟩ i ↦ ⟨y i.1, Nat.lt_succ_of_le (hy i.1)⟩
  have hinj : Function.Injective f := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hfeq ↦ by
    ext i
    by_cases hi : i ∈ x.support
    · exact congrArg (fun g : ∀ j : x.support, Fin (x j.1 + 1) ↦ (g ⟨i, hi⟩).1) hfeq
    · have hxi : x i = 0 := Finsupp.notMem_support_iff.mp hi
      exact (Nat.eq_zero_of_le_zero (hxi ▸ hy₁ i)).trans
        (Nat.eq_zero_of_le_zero (hxi ▸ hy₂ i)).symm
  have : Finite {y : I →₀ ℕ // y ≤ x} := Finite.of_injective f hinj
  exact Set.toFinite {y : I →₀ ℕ | y ≤ x}

/-- Set `{y : I →₀ ℕ | y ∈ E ∧ y < x}` of strictly smaller elements in `E` is finite. -/
theorem finite_setOf_mem_lt (E : Set (I →₀ ℕ)) (x : I →₀ ℕ) :
    Set.Finite {y : I →₀ ℕ | y ∈ E ∧ y < x} :=
  (finite_setOf_le x).subset fun _ hy ↦ hy.2.le

private lemma sigma_subtype_prod_eq {α : Type*} (P Q : α → List I → Prop)
    {y₁ y₂ : α} (hy : y₁ = y₂) {u₁ u₂ v₁ v₂ : List I}
    {hu₁ : P y₁ u₁} {hu₂ : P y₂ u₂} {hv₁ : Q y₁ v₁} {hv₂ : Q y₂ v₂}
    (hu : u₁ = u₂) (hv : v₁ = v₂) :
    (⟨y₁, (⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩)⟩ : Σ y, {u // P y u} × {v // Q y v}) =
      ⟨y₂, (⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩)⟩ := by
  subst hy hu hv; rfl

/-- First-passage decomposition of multinomial path counts:
`c(x) = m_E(x) + ∑_{y ∈ E, y < x} m_E(y) * c(x - y)`. -/
theorem multinomialCoeff_eq_avoidingCount_add_sum (E : Set (I →₀ ℕ)) (x : I →₀ ℕ) :
    multinomialCoeff x = avoidingCount E x +
      ∑ y ∈ (finite_setOf_mem_lt E x).toFinset,
        avoidingCount E y * multinomialCoeff (x - y) := by
  classical
  set S := (finite_setOf_mem_lt E x).toFinset
  have : Finite {w : List I // wordCounts w = x} := finite_wordCounts_eq x
  have : Finite {w : List I // IsAvoidingPath E x w} := finite_isAvoidingPath E x
  have : ∀ y : S, Finite {u : List I // IsAvoidingPath E y.1 u} :=
    fun y ↦ finite_isAvoidingPath E y.1
  have : ∀ y : S, Finite {v : List I // wordCounts v = x - y.1} :=
    fun y ↦ finite_wordCounts_eq (x - y.1)
  let _ : Fintype {w : List I // wordCounts w = x} := Fintype.ofFinite _
  let _ : Fintype {w : List I // IsAvoidingPath E x w} := Fintype.ofFinite _
  let _ : ∀ y : S, Fintype {u : List I // IsAvoidingPath E y.1 u} := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ y : S, Fintype {v : List I // wordCounts v = x - y.1} := fun _ ↦ Fintype.ofFinite _
  have hmem_S : ∀ y : I →₀ ℕ, y ∈ S ↔ y ∈ E ∧ y < x := fun y ↦ by simp [S]
  let invFun : {w : List I // IsAvoidingPath E x w} ⊕
        (Σ y : S, {u : List I // IsAvoidingPath E y.1 u} ×
          {v : List I // wordCounts v = x - y.1}) →
      {w : List I // wordCounts w = x} := fun z ↦
    match z with
    | Sum.inl ⟨w, hw⟩ => ⟨w, ((isAvoidingPath_def E x w).mp hw).1⟩
    | Sum.inr ⟨⟨y, hy⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ =>
      ⟨u ++ v, by
        rw [wordCounts_append, ((isAvoidingPath_def E y u).mp hu).1, hv,
          add_tsub_cancel_of_le ((hmem_S y).mp hy).2.le]⟩
  have hprefix_bad : ∀ (y : I →₀ ℕ), y ∈ E → y < x →
      ∀ (u v : List I), IsAvoidingPath E y u → wordCounts v = x - y →
      u.length < (u ++ v).length ∧ wordCounts ((u ++ v).take u.length) ∈ E \ {x} := by
    intro y hyE hy_lt u v hu hv
    have hv_pos : 0 < v.length := by
      rw [← monWeight_wordCounts v, hv]
      exact Nat.pos_of_ne_zero ((monWeight_eq_zero_iff _).not.mpr
        (fun hz ↦ hy_lt.not_ge (tsub_eq_zero_iff_le.mp hz)))
    refine ⟨by rw [List.length_append]; omega, ?_⟩
    rw [List.take_left, ((isAvoidingPath_def E y u).mp hu).1]; exact ⟨hyE, hy_lt.ne⟩
  have hlen_le : ∀ {y₁ y₂ : I →₀ ℕ} (_ : y₂ ∈ E) {u₁ u₂ v₁ v₂ : List I},
      IsAvoidingPath E y₁ u₁ → IsAvoidingPath E y₂ u₂ →
      u₁ ++ v₁ = u₂ ++ v₂ → u₁.length ≤ u₂.length := by
    intro y₁ y₂ hy₂E u₁ u₂ v₁ v₂ hu₁ hu₂ happ
    by_contra! hgt
    have htake : u₁.take u₂.length = u₂ := by
      rw [← List.take_append_of_le_length hgt.le, happ, List.take_left]
    have hu₁_wc : wordCounts u₁ = y₁ := ((isAvoidingPath_def E y₁ u₁).mp hu₁).1
    have hu₂_wc : wordCounts u₂ = y₂ := ((isAvoidingPath_def E y₂ u₂).mp hu₂).1
    have hne : wordCounts (u₁.take u₂.length) ≠ y₁ := fun heq ↦ by
      have hwt := congrArg monWeight heq
      rw [htake, ← hu₁_wc, monWeight_wordCounts, monWeight_wordCounts] at hwt; omega
    exact ((isAvoidingPath_def E y₁ u₁).mp hu₁).2 u₂.length hgt
      ⟨by rw [htake, hu₂_wc]; exact hy₂E, hne⟩
  have hinj : Function.Injective invFun := by
    rintro (⟨w₁, hw₁⟩ | ⟨⟨y₁, hy₁⟩, ⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩)
      (⟨w₂, hw₂⟩ | ⟨⟨y₂, hy₂⟩, ⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩) heq
    · exact congrArg Sum.inl (Subtype.ext
        (congrArg (Subtype.val : {w // wordCounts w = x} → _) heq))
    · have hbad := hprefix_bad y₂ ((hmem_S y₂).mp hy₂).1 ((hmem_S y₂).mp hy₂).2 u₂ v₂ hu₂ hv₂
      rw [← show w₁ = u₂ ++ v₂ from congrArg Subtype.val heq] at hbad
      exact absurd hbad.2 (((isAvoidingPath_def E x w₁).mp hw₁).2 u₂.length hbad.1)
    · have hbad := hprefix_bad y₁ ((hmem_S y₁).mp hy₁).1 ((hmem_S y₁).mp hy₁).2 u₁ v₁ hu₁ hv₁
      rw [show u₁ ++ v₁ = w₂ from congrArg Subtype.val heq] at hbad
      exact absurd hbad.2 (((isAvoidingPath_def E x w₂).mp hw₂).2 u₁.length hbad.1)
    · have hval : u₁ ++ v₁ = u₂ ++ v₂ := congrArg Subtype.val heq
      have hlen : u₁.length = u₂.length := le_antisymm
        (hlen_le ((hmem_S y₂).mp hy₂).1 hu₁ hu₂ hval)
        (hlen_le ((hmem_S y₁).mp hy₁).1 hu₂ hu₁ hval.symm)
      have hu_eq : u₁ = u₂ := by
        have h1 := congrArg (List.take u₁.length) hval
        rwa [List.take_left, hlen, List.take_left] at h1
      have hv_eq : v₁ = v₂ := by
        have h1 := congrArg (List.drop u₁.length) hval
        rwa [List.drop_left, hlen, List.drop_left] at h1
      have hy_eq : y₁ = y₂ := by
        rw [← ((isAvoidingPath_def E y₁ u₁).mp hu₁).1,
          ← ((isAvoidingPath_def E y₂ u₂).mp hu₂).1, hu_eq]
      exact congrArg Sum.inr (sigma_subtype_prod_eq
        (fun y u ↦ IsAvoidingPath E y.1 u) (fun y v ↦ wordCounts v = x - y.1)
        (Subtype.ext hy_eq) hu_eq hv_eq)
  have hsurj : Function.Surjective invFun := by
    rintro ⟨w, hw⟩
    by_cases h : IsAvoidingPath E x w
    · exact ⟨Sum.inl ⟨w, h⟩, rfl⟩
    · let P := fun k : ℕ ↦ k < w.length ∧ wordCounts (w.take k) ∈ E \ {x}
      have hex : ∃ k, P k := by rw [isAvoidingPath_def] at h; push Not at h; exact h hw
      let k₀ := Nat.find hex
      have hk₀ : P k₀ := Nat.find_spec hex
      let u := w.take k₀
      let v := w.drop k₀
      let y := wordCounts u
      have huv : u ++ v = w := List.take_append_drop k₀ w
      have hadd : y + wordCounts v = x := by rw [← wordCounts_append, huv, hw]
      have hy_lt : y < x := lt_of_le_of_ne (fun i ↦ by
        have := congrArg (fun f : I →₀ ℕ ↦ f i) hadd
        simp only [Finsupp.coe_add, Pi.add_apply] at this; omega) hk₀.2.2
      have hu_av : IsAvoidingPath E y u := by
        rw [isAvoidingPath_def]
        refine ⟨rfl, fun j hj ⟨hjE, _⟩ ↦ ?_⟩
        have hjk : j < k₀ := (List.length_take_of_le hk₀.1.le) ▸ hj
        have hj_len : j < w.length := hjk.trans hk₀.1
        rw [List.take_take, min_eq_left hjk.le] at hjE
        have hxj : wordCounts (w.take j) = x := by
          by_contra hne_x; exact Nat.find_min hex hjk ⟨hj_len, hjE, hne_x⟩
        have hwt := congrArg monWeight hxj
        rw [monWeight_wordCounts, List.length_take_of_le hj_len.le, ← hw, monWeight_wordCounts]
          at hwt
        omega
      exact ⟨Sum.inr ⟨⟨y, (hmem_S y).mpr ⟨hk₀.2.1, hy_lt⟩⟩, ⟨u, hu_av⟩,
        ⟨v, by dsimp only; rw [← hadd, add_tsub_cancel_left]⟩⟩, Subtype.ext huv⟩
  have heqv := (Equiv.ofBijective invFun ⟨hinj, hsurj⟩).symm
  rw [← card_wordCounts_eq_multinomialCoeff x, Nat.card_congr heqv, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_sigma,
    show Fintype.card {w : List I // IsAvoidingPath E x w} = avoidingCount E x by
      rw [avoidingCount_def, Nat.card_eq_fintype_card]]
  congr 1
  simp_rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← avoidingCount_def,
    card_wordCounts_eq_multinomialCoeff]
  exact Finset.sum_coe_sort S (fun y ↦ avoidingCount E y * multinomialCoeff (x - y))

/-- One-step avoiding-path recurrence for `x ≠ 0`:
`m_E(x) = ∑_{i ∈ supp(x), x - ε^i ∉ E} m_E(x - ε^i)`. -/
theorem avoidingCount_eq_sum_sub (E : Set (I →₀ ℕ)) [DecidablePred (· ∈ E)] {x : I →₀ ℕ}
    (hx : x ≠ 0) :
    avoidingCount E x =
      ∑ i ∈ x.support with x - unitVec i ∉ E, avoidingCount E (x - unitVec i) := by
  classical
  set S := x.support.filter (fun i ↦ x - unitVec i ∉ E)
  have : Finite {w : List I // IsAvoidingPath E x w} := finite_isAvoidingPath E x
  have : ∀ i : S, Finite {u : List I // IsAvoidingPath E (x - unitVec i.1) u} :=
    fun i ↦ finite_isAvoidingPath E (x - unitVec i.1)
  let _ : Fintype {w : List I // IsAvoidingPath E x w} := Fintype.ofFinite _
  let _ : ∀ i : S, Fintype {u : List I // IsAvoidingPath E (x - unitVec i.1) u} :=
    fun _ ↦ Fintype.ofFinite _
  have heqv : {w : List I // IsAvoidingPath E x w} ≃
      Σ i : S, {u : List I // IsAvoidingPath E (x - unitVec i.1) u} :=
    { toFun := fun ⟨w, hw⟩ ↦
        have hwc : wordCounts w = x := ((isAvoidingPath_def E x w).mp hw).1
        have hwne : w ≠ [] := by rintro rfl; simp at hwc; exact hx hwc.symm
        have hdecomp : w.dropLast ++ [w.getLast hwne] = w := List.dropLast_append_getLast hwne
        let a := w.getLast hwne; let u := w.dropLast
        have hadd : wordCounts u + unitVec a = x := by
          rw [show unitVec a = wordCounts [a] by simp [wordCounts_cons], ← wordCounts_append,
            hdecomp, hwc]
        have hmem : a ∈ x.support := by
          rw [Finsupp.mem_support_iff, ← hadd, Finsupp.coe_add, Pi.add_apply, unitVec_apply]; simp
        have hu_wc : wordCounts u = x - unitVec a := by rw [← hadd, add_tsub_cancel_right]
        have hlen_u : u.length + 1 = w.length := by
          rw [← List.length_singleton (a := a), ← List.length_append, hdecomp]
        have hu_notin : x - unitVec a ∉ E := fun hmemE ↦ by
          have htake : w.take u.length = u := by conv_lhs => rw [← hdecomp]; exact List.take_left
          have hne_x : x - unitVec a ≠ x := fun heq ↦ by
            have hwt := congrArg monWeight heq
            rw [← hu_wc, monWeight_wordCounts, ← hwc, monWeight_wordCounts] at hwt; omega
          have hbad := ((isAvoidingPath_def E x w).mp hw).2 u.length (by omega)
          rw [htake, hu_wc] at hbad; exact hbad ⟨hmemE, hne_x⟩
        have hu_av : IsAvoidingPath E (x - unitVec a) u := by
          rw [isAvoidingPath_def]
          refine ⟨hu_wc, fun k hk ⟨hkE, _⟩ ↦ ?_⟩
          have htake : u.take k = w.take k := by
            conv_rhs => rw [← hdecomp]
            exact (List.take_append_of_le_length (l₁ := u) hk.le).symm
          have hne_x : wordCounts (w.take k) ≠ x := fun heq ↦ by
            have hwt := congrArg monWeight heq
            rw [monWeight_wordCounts, List.length_take_of_le (by omega),
              ← hwc, monWeight_wordCounts] at hwt; omega
          rw [htake] at hkE
          exact ((isAvoidingPath_def E x w).mp hw).2 k (by omega) ⟨hkE, hne_x⟩
        ⟨⟨a, Finset.mem_filter.mpr ⟨hmem, hu_notin⟩⟩, ⟨u, hu_av⟩⟩
      invFun := fun ⟨⟨i, hi⟩, ⟨u, hu⟩⟩ ↦
        ⟨u ++ [i], by
          have hu_wc : wordCounts u = x - unitVec i :=
            ((isAvoidingPath_def E (x - unitVec i) u).mp hu).1
          have hwc : wordCounts (u ++ [i]) = x := by
            rw [wordCounts_append, hu_wc, wordCounts_cons, wordCounts_nil, add_zero]
            exact tsub_add_cancel_of_le (unitVec_le_of_mem_support (Finset.mem_filter.mp hi).1)
          rw [isAvoidingPath_def]
          refine ⟨hwc, fun k hk ⟨hkE, _⟩ ↦ ?_⟩
          rw [List.length_append, List.length_singleton] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · rw [List.take_append_of_le_length hlt.le] at hkE
            have hne_sub : wordCounts (u.take k) ≠ x - unitVec i := fun heq ↦ by
              have hwt := congrArg monWeight heq
              rw [monWeight_wordCounts, List.length_take_of_le hlt.le, ← hu_wc,
                monWeight_wordCounts] at hwt; omega
            exact ((isAvoidingPath_def E (x - unitVec i) u).mp hu).2 k hlt ⟨hkE, hne_sub⟩
          · rw [List.take_left, hu_wc] at hkE
            exact (Finset.mem_filter.mp hi).2 hkE⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (List.dropLast_append_getLast (by
        have hwc := ((isAvoidingPath_def E x w).mp hw).1
        rintro rfl; simp at hwc; exact hx hwc.symm))
      right_inv := fun ⟨⟨i, hi⟩, ⟨u, hu⟩⟩ ↦ by
        dsimp only
        have hne : u ++ [i] ≠ [] := List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil i [])
        have hlast : (u ++ [i]).getLast hne = i := List.getLast_concat
        refine Sigma.ext (Subtype.ext hlast)
          ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp only [hlast])).mpr List.dropLast_concat) }
  rw [avoidingCount_def, Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, ← avoidingCount_def]
  exact Finset.sum_coe_sort S (fun i ↦ avoidingCount E (x - unitVec i))

/-- Under `(∀ x ∈ E, m ∣ c(x))`, `m_E(x) ≡ c(x) [MOD m]` holds for every `x : I →₀ ℕ`
(without needing `[Nonempty I]`). -/
lemma avoidingCount_modEq_multinomialCoeff_of_dvd (E : Set (I →₀ ℕ)) (m : ℕ)
    (hE : ∀ x ∈ E, m ∣ multinomialCoeff x) (x : I →₀ ℕ) :
    avoidingCount E x ≡ multinomialCoeff x [MOD m] := by
  classical
  suffices h : ∀ n : ℕ, ∀ x : I →₀ ℕ, monWeight x = n →
      avoidingCount E x ≡ multinomialCoeff x [MOD m] from h (monWeight x) x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    rw [multinomialCoeff_eq_avoidingCount_add_sum E x]
    have hdvd_sum : m ∣ ∑ y ∈ (finite_setOf_mem_lt E x).toFinset,
        avoidingCount E y * multinomialCoeff (x - y) := by
      refine Finset.dvd_sum fun y hy ↦ ?_
      rw [Set.Finite.mem_toFinset] at hy
      have hmod_y := ih (monWeight y) (hx ▸ monWeight_lt_of_lt hy.2) y rfl
      exact dvd_mul_of_dvd_left ((hmod_y.dvd_iff dvd_rfl).mpr (hE y hy.1)) _
    obtain ⟨k, hk⟩ := hdvd_sum
    rw [Nat.ModEq, hk, Nat.add_mul_mod_self_left]

private lemma nat_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Bernard–Letac fundamental divisibility equivalence for a stopping set `E ⊆ 𝔐`. -/
theorem thm_BL_fundamental [Nonempty I] (E : Set (I →₀ ℕ)) (m : ℕ) :
    List.TFAE
      [∀ x ∈ E, m ∣ avoidingCount E x,
       ∀ x ∈ E, m ∣ multinomialCoeff x,
       ∀ x : I →₀ ℕ, avoidingCount E x ≡ multinomialCoeff x [MOD m]] := by
  classical
  tfae_have 1 → 3 := fun h1 x ↦ by
    rw [multinomialCoeff_eq_avoidingCount_add_sum E x]
    obtain ⟨k, hk⟩ : m ∣ ∑ y ∈ (finite_setOf_mem_lt E x).toFinset,
        avoidingCount E y * multinomialCoeff (x - y) :=
      Finset.dvd_sum fun y hy ↦
        dvd_mul_of_dvd_left (h1 y ((Set.Finite.mem_toFinset _).mp hy).1) _
    rw [Nat.ModEq, hk, Nat.add_mul_mod_self_left]
  tfae_have 2 → 1 := fun h2 x hx ↦
    ((avoidingCount_modEq_multinomialCoeff_of_dvd E m h2 x).dvd_iff dvd_rfl).mpr (h2 x hx)
  tfae_have 3 → 2 := by
    intro h3; by_contra hnot; push Not at hnot
    have hex_wt : ∃ n : ℕ, ∃ y ∈ E, ¬ m ∣ multinomialCoeff y ∧ monWeight y = n := by
      rcases hnot with ⟨y, hyE, hy_ndvd⟩; exact ⟨monWeight y, y, hyE, hy_ndvd, rfl⟩
    let n₀ := Nat.find hex_wt
    let i₀ : I := Classical.arbitrary I
    have coord_le : ∀ z : I →₀ ℕ, z i₀ ≤ monWeight z := fun z ↦ by
      by_cases hm : i₀ ∈ z.support
      · rw [monWeight_def, Finsupp.sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
      · rw [Finsupp.notMem_support_iff.mp hm]; exact Nat.zero_le _
    let coordSet : Finset ℕ := (Finset.range (n₀ + 1)).filter
      fun k ↦ ∃ y ∈ E, ¬ m ∣ multinomialCoeff y ∧ monWeight y = n₀ ∧ y i₀ = k
    have hcoord_ne : coordSet.Nonempty := by
      rcases Nat.find_spec hex_wt with ⟨y₁, hy₁E, hy₁_ndvd, hy₁_wt⟩
      exact ⟨y₁ i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := coord_le y₁; omega), y₁, hy₁E, hy₁_ndvd, hy₁_wt, rfl⟩⟩
    let k₀ := coordSet.max' hcoord_ne
    rcases (Finset.mem_filter.mp (Finset.max'_mem coordSet hcoord_ne)).2 with
      ⟨y₀, hy₀E, hy₀_ndvd, hy₀_wt, hy₀_coord⟩
    let x := y₀ + unitVec i₀
    have hx_ne : x ≠ 0 := fun hz ↦ by
      have hwt := congrArg monWeight hz
      rw [monWeight_add, monWeight_unitVec, monWeight_zero] at hwt; omega
    have hi₀_supp : i₀ ∈ x.support := by
      rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, unitVec_apply]; simp
    have hsub_i₀ : x - unitVec i₀ = y₀ := by simp [x]
    have hmult_eq : multinomialCoeff x = multinomialCoeff y₀ +
        ∑ i ∈ x.support.erase i₀, multinomialCoeff (x - unitVec i) := by
      rw [multinomialCoeff_eq_sum_sub hx_ne, ← Finset.add_sum_erase _ _ hi₀_supp, hsub_i₀]
    have hav_eq : avoidingCount E x =
        ∑ i ∈ (x.support.erase i₀).filter (fun i ↦ x - unitVec i ∉ E),
          avoidingCount E (x - unitVec i) := by
      rw [avoidingCount_eq_sum_sub E hx_ne]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hs, hn⟩ ↦ ⟨⟨fun he ↦ by subst he; exact hn (hsub_i₀ ▸ hy₀E), hs⟩, hn⟩,
        fun ⟨⟨_, hs⟩, hn⟩ ↦ ⟨hs, hn⟩⟩
    have hterm_mod : ∀ i ∈ x.support.erase i₀,
        multinomialCoeff (x - unitVec i) ≡
          (if x - unitVec i ∉ E then avoidingCount E (x - unitVec i) else 0) [MOD m] := by
      intro i hi
      have hne_i₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hadd_sub := tsub_add_cancel_of_le (unitVec_le_of_mem_support (Finset.mem_erase.mp hi).2)
      have hwt_sub : monWeight (x - unitVec i) = n₀ := by
        have h1 := congrArg monWeight hadd_sub
        rw [monWeight_add, monWeight_unitVec, monWeight_add, monWeight_unitVec, hy₀_wt] at h1
        exact Nat.add_right_cancel h1
      have hcoord_sub : (x - unitVec i) i₀ = k₀ + 1 := by
        simp [Finsupp.tsub_apply, Finsupp.coe_add, Pi.add_apply, unitVec_apply,
          hne_i₀, hy₀_coord, x]; rfl
      by_cases hmemE : x - unitVec i ∈ E
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd hmemE h]
        refine Nat.modEq_zero_iff_dvd.mpr ?_
        by_contra hndvd_sub
        have hle_max : k₀ + 1 ≤ k₀ := by
          rw [← hcoord_sub]
          exact Finset.le_max' coordSet _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (by have := coord_le (x - unitVec i); omega),
            x - unitVec i, hmemE, hndvd_sub, hwt_sub, rfl⟩)
        omega
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmemE h]
        exact (h3 (x - unitVec i)).symm
    have hsum_mod : ∑ i ∈ x.support.erase i₀, multinomialCoeff (x - unitVec i) ≡
        avoidingCount E x [MOD m] := by
      rw [hav_eq, Finset.sum_filter]; exact nat_modEq_sum (x.support.erase i₀) hterm_mod
    have hcomb : avoidingCount E x ≡ multinomialCoeff y₀ + avoidingCount E x [MOD m] :=
      (h3 x).trans (by rw [hmult_eq]; exact hsum_mod.add_left _)
    have hdvd_z : (m : ℤ) ∣
        ((multinomialCoeff y₀ : ℤ) + (avoidingCount E x : ℤ)) - (avoidingCount E x : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hcomb)
    rw [add_sub_cancel_right] at hdvd_z
    exact hy₀_ndvd (Int.natCast_dvd_natCast.mp hdvd_z)
  tfae_finish

end Fundamental

end Papers.arxiv_2608_20234
