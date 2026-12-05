module

/- Source paper attribution (adapted work): Samuel Korsky, "Affine Copies of Three-Point Patterns
in Sets of Integers", arXiv:2609.02308 (v1, 2026), https://arxiv.org/abs/2609.02308.
Copyright © 2026 Samuel Korsky. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode); distributed without warranties
(Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization; modified from
the original LaTeX source. No endorsement by the original author is implied. -/

public import PaperLib.Combinatorics.Additive.ResidueMatching
public import PaperLib.Combinatorics.Additive.ThreeSetLinear
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2609_02308.Basic

import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Both Dilation Signs Bound `13 / 28` for Coprime Three-Point Patterns

Formalization of Section 4 (`\label{sec:both-signs}`) and Theorem 1.3
(`\label{thm:both-signs-general}`, `\label{eq:general-new-window}`) of Samuel Korsky,
*Affine Copies of Three-Point Patterns in Sets of Integers* (`arXiv:2609.02308v1`):

1. **Odd prime divisor (`exists_odd_prime_dvd_diff_of_ne_one_two`)**: every coprime three-point
   pattern `{0, a, b}` (`0 < a < b`) other than `{0, 1, 2}` has an odd prime `p` dividing one of
   `a`, `b`, or `b - a`.
2. **Opposite-difference residue estimate**: defines the three-set residue sum `residueThreeSetJ`
   (`J_h(x; w)`), proves the numerical estimate `numeric_thirteen_twentyEight_le`, and combines
   opposite shifts `h` and `-h` via `ZMod.residueOrderedPairSum_le_one_third_of_odd` and
   `Real.sum_mul_oneSubPosSq_le` (`residueThreeSetJ_add_neg_le`).
3. **Repeated residue-class splitting and Theorem 1.3**: relabels `{0, a, b}` to `(α, β, γ)`
   so that `γ - α = q * ℓ` (`q = p ^ padicValNat p Δ`) and `p ∤ ℓ * (β - α)`, runs induction on
   the congruence depth `T` for the invariant `M_P(A) + (1 / 28) D(A)`, deduces
   `copyCount_le_thirteen_twentyEighths_of_odd_prime`, defines the minimum penalty
   `minOddPrimePowPenalty`, and proves `copyCount_le_thirteen_twentyEighths_min`,
   `copyDensity_le_thirteen_twentyEighths`, and `one_div_le_copyDensity_le_thirteen_twentyEighths`.

## Main declarations

* Odd prime divisor: `exists_odd_prime_dvd_diff_of_ne_one_two`, `exists_odd_prime_dvd_diff`.
* Residue sums and opposite-difference bound: `residueThreeSetJ`, `residueThreeSetJ_def`,
  `residueThreeSetJ_zero`, `residueThreeSetJ_neg`, `residueThreeSetJ_nonneg`,
  `residueThreeSetJ_le_orderedPairSum`, `residueThreeSetJ_eq_orderedPairSum_of_le`,
  `numeric_thirteen_twentyEight_le`, `residueThreeSetJ_add_neg_le`.
* Theorem 1.3 and density window: `copyCount_le_thirteen_twentyEighths_of_odd_prime`,
  `minOddPrimePowPenalty`, `minOddPrimePowPenalty_def`, `exists_odd_prime_pow_penalty_eq`,
  `minOddPrimePowPenalty_le`, `eighteen_le_minOddPrimePowPenalty`,
  `minOddPrimePowPenalty_one_three`, `copyCount_le_thirteen_twentyEighths_min`,
  `copyDensity_le_thirteen_twentyEighths`, `one_div_le_copyDensity_le_thirteen_twentyEighths`.

## Source correspondence

Anchored to `_0,1,3__Shifts.tex` (lines 212–242 and 797–1089):
* `\label{lem:odd-prime}`: `exists_odd_prime_dvd_diff_of_ne_one_two`, `exists_odd_prime_dvd_diff`.
* `\label{eq:def-Ph-Jh}`: `ZMod.residueOrderedPairSum`, `residueThreeSetJ`.
* `\label{lem:adjacent-pair-bound}`, `\label{eq:adjacent-pair-bound}`:
  `ZMod.residueOrderedPairSum_le_one_third_of_odd`.
* `\label{lem:numeric-13-28}`, `\label{eq:numeric-13-28}`: `numeric_thirteen_twentyEight_le`.
* `\label{prop:opposite-differences}`, `\label{eq:opposite-differences}`:
  `residueThreeSetJ_add_neg_le`.
* `\label{thm:both-signs-general}`, `\label{eq:general-bound}`:
  `copyCount_le_thirteen_twentyEighths_of_odd_prime`, `minOddPrimePowPenalty`,
  `exists_odd_prime_pow_penalty_eq`, `copyCount_le_thirteen_twentyEighths_min`,
  `copyDensity_le_thirteen_twentyEighths`.
* `\label{eq:general-new-window}`: `one_div_le_copyDensity_le_thirteen_twentyEighths`.
-/

@[expose] public section

namespace Papers.arxiv_2609_02308

open Finset

/-! ### 1. Choosing an odd prime divisor (Lemma 4.1) -/

section OddPrime

private lemma eq_two_pow_of_no_odd_prime :
    ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → Odd p → ¬ p ∣ n) → ∃ k : ℕ, n = 2 ^ k
  | n, hn, hno => by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
      · exact ⟨0, by simp⟩
      · have hp : n.minFac.Prime := Nat.minFac_prime hn1.ne'
        have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hp2 : n.minFac = 2 := by
          rcases hp.eq_two_or_odd' with h2 | hodd
          · exact h2
          · exact False.elim (hno n.minFac hp hodd hdvd)
        have h2dvd : 2 ∣ n := hp2 ▸ hdvd
        have hhalf_pos : 0 < n / 2 := Nat.div_pos (Nat.le_of_dvd hn h2dvd) (by decide)
        have hhalf_lt : n / 2 < n := Nat.div_lt_self hn (by decide)
        have hno_half : ∀ p : ℕ, p.Prime → Odd p → ¬ p ∣ n / 2 := fun p hp' hodd hp_dvd ↦
          hno p hp' hodd (hp_dvd.trans (Nat.div_dvd_of_dvd h2dvd))
        obtain ⟨k, hk⟩ := ih (n / 2) hhalf_lt hhalf_pos hno_half
        refine ⟨k + 1, ?_⟩
        rw [pow_succ', ← hk, Nat.mul_div_cancel' h2dvd]

/-- If `0 < a < b`, `Nat.Coprime a b`, and `(a, b) ≠ (1, 2)`, then at least one of `a`, `b`, or
`b - a` is divisible by an odd prime. -/
theorem exists_odd_prime_dvd_diff_of_ne_one_two {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : ¬ (a = 1 ∧ b = 2)) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p ∣ a ∨ p ∣ b ∨ p ∣ (b - a)) := by
  by_contra hnone
  push Not at hnone
  have ha_no : ∀ p, p.Prime → Odd p → ¬ p ∣ a := fun p hp ho hd ↦ (hnone p hp ho).1 hd
  have hb_no : ∀ p, p.Prime → Odd p → ¬ p ∣ b := fun p hp ho hd ↦ (hnone p hp ho).2.1 hd
  have hba_no : ∀ p, p.Prime → Odd p → ¬ p ∣ b - a := fun p hp ho hd ↦ (hnone p hp ho).2.2 hd
  obtain ⟨x, hx⟩ := eq_two_pow_of_no_odd_prime a ha ha_no
  obtain ⟨y, hy⟩ := eq_two_pow_of_no_odd_prime b (ha.trans hab) hb_no
  obtain ⟨z, hz⟩ := eq_two_pow_of_no_odd_prime (b - a) (Nat.sub_pos_of_lt hab) hba_no
  have hy_pos : 1 ≤ y := by
    by_contra hy0
    have hyz : y = 0 := by omega
    rw [hyz, pow_zero] at hy
    omega
  have h2b : 2 ∣ b := by
    rw [hy]
    exact dvd_pow_self 2 (by omega)
  have h2na : ¬ 2 ∣ a := fun h2a ↦ by
    have h2gcd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
    rw [hcop.gcd_eq_one] at h2gcd
    omega
  have hx0 : x = 0 := by
    by_contra hxne
    have h2a : 2 ∣ a := by
      rw [hx]
      exact dvd_pow_self 2 hxne
    exact h2na h2a
  have ha1 : a = 1 := by rw [hx, hx0, pow_zero]
  have hz0 : z = 0 := by
    by_contra hzne
    have h2ba : 2 ∣ b - a := by
      rw [hz]
      exact dvd_pow_self 2 hzne
    have h2a : 2 ∣ a := by
      have : a = b - (b - a) := by omega
      rw [this]
      exact Nat.dvd_sub h2b h2ba
    exact h2na h2a
  have hba1 : b - a = 1 := by rw [hz, hz0, pow_zero]
  exact hne ⟨ha1, by omega⟩

/-- Set version of `exists_odd_prime_dvd_diff_of_ne_one_two` for `{0, (a : ℤ), (b : ℤ)} ≠
{0, 1, 2}`. -/
theorem exists_odd_prime_dvd_diff {a b : ℕ} (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b)
    (hne : ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) ≠ {0, 1, 2}) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p ∣ a ∨ p ∣ b ∨ p ∣ (b - a)) :=
  exists_odd_prime_dvd_diff_of_ne_one_two ha hab hcop
    ((patternSet_eq_zero_one_two_iff ha hab).not.mp hne)

end OddPrime

/-! ### 2. Residue three-set sum and opposite differences (Lemmas 4.2–4.3, Prop. 4.4) -/

section OppositeDifferences

/-- The three-set residue sum `J_h(x; w) = ∑ r : ZMod q, Real.threeSetPhi (x r) (x (r + h)) w`. -/
noncomputable def residueThreeSetJ {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ)
    (w : ℝ) : ℝ :=
  ∑ r : ZMod q, Real.threeSetPhi (x r) (x (r + h)) w

/-- Definitional unfolding of `residueThreeSetJ`. -/
theorem residueThreeSetJ_def {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) (w : ℝ) :
    residueThreeSetJ h x w = ∑ r : ZMod q, Real.threeSetPhi (x r) (x (r + h)) w := rfl

/-- The three-set residue sum vanishes on the identically zero weighting when `0 ≤ w`. -/
@[simp, grind =]
theorem residueThreeSetJ_zero {q : ℕ} [NeZero q] (h : ZMod q) {w : ℝ} (hw : 0 ≤ w) :
    residueThreeSetJ h (0 : ZMod q → ℝ) w = 0 := by
  rw [residueThreeSetJ_def]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp only [Pi.zero_apply]
  rw [Real.threeSetPhi_eq_mul_of_add_le le_rfl le_rfl (by linarith), zero_mul]

/-- Negating the shift preserves `residueThreeSetJ`. -/
@[simp, grind =]
theorem residueThreeSetJ_neg {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) (w : ℝ) :
    residueThreeSetJ (-h) x w = residueThreeSetJ h x w := by
  rw [residueThreeSetJ_def, residueThreeSetJ_def]
  refine (Fintype.sum_equiv (Equiv.addRight h)
    (fun r ↦ Real.threeSetPhi (x r) (x (r + h)) w)
    (fun r ↦ Real.threeSetPhi (x r) (x (r + -h)) w) fun r ↦ ?_).symm
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  exact Real.threeSetPhi_comm₁₂ (x r) (x (r + h)) w

/-- Nonnegativity of `residueThreeSetJ` for nonnegative weights and `0 ≤ w`. -/
theorem residueThreeSetJ_nonneg {q : ℕ} [NeZero q] (h : ZMod q) {x : ZMod q → ℝ}
    (hx : ∀ r, 0 ≤ x r) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ residueThreeSetJ h x w := by
  rw [residueThreeSetJ_def]
  exact Finset.sum_nonneg fun r _ ↦ Real.threeSetPhi_nonneg (hx r) (hx (r + h)) hw

/-- Upper bound `residueThreeSetJ h x w ≤ ZMod.residueOrderedPairSum h x` for nonnegative `x`. -/
theorem residueThreeSetJ_le_orderedPairSum {q : ℕ} [NeZero q] (h : ZMod q) {x : ZMod q → ℝ}
    (hx : ∀ r, 0 ≤ x r) (w : ℝ) :
    residueThreeSetJ h x w ≤ ZMod.residueOrderedPairSum h x := by
  rw [residueThreeSetJ_def, ZMod.residueOrderedPairSum_def]
  exact Finset.sum_le_sum fun r _ ↦ Real.threeSetPhi_le_mul_left (hx r) (hx (r + h))

/-- When `x ≥ 0` and `x r + x (r + h) ≤ w` for every `r`,
`residueThreeSetJ h x w = ZMod.residueOrderedPairSum h x`. -/
theorem residueThreeSetJ_eq_orderedPairSum_of_le {q : ℕ} [NeZero q] {h : ZMod q}
    {x : ZMod q → ℝ} {w : ℝ} (hx : ∀ r, 0 ≤ x r) (hw : ∀ r, x r + x (r + h) ≤ w) :
    residueThreeSetJ h x w = ZMod.residueOrderedPairSum h x := by
  rw [residueThreeSetJ_def, ZMod.residueOrderedPairSum_def]
  exact Finset.sum_congr rfl fun r _ ↦
    Real.threeSetPhi_eq_mul_of_add_le (hx r) (hx (r + h)) (hw r)

/-- Numerical estimate producing the `13 / 28` bound: for `0 ≤ t ≤ 1`, `0 ≤ s ≤ 1 / 3`, and
`u ≤ 1 / 3` (generalizing `0 ≤ u ≤ 1 / 3`),
`s * Real.oneSubPosSq (t / (2 * s)) + t ^ 2 * u ≤ (6 / 7) * t + (1 / 28) * (s + t ^ 2 * u)`. -/
theorem numeric_thirteen_twentyEight_le {t s u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3) (hu1 : u ≤ 1 / 3) :
    s * Real.oneSubPosSq (t / (2 * s)) + t ^ 2 * u ≤
      (6 / 7 : ℝ) * t + (1 / 28 : ℝ) * (s + t ^ 2 * u) := by
  have hu_le : (27 / 28 : ℝ) * t ^ 2 * u ≤ (9 / 28 : ℝ) * t ^ 2 := by
    have h0 : 0 ≤ (27 / 28 : ℝ) * t ^ 2 := by positivity
    nlinarith
  have hmain : s * (Real.oneSubPosSq (t / (2 * s)) - 1 / 28) + (9 / 28 : ℝ) * t ^ 2 ≤
      (6 / 7 : ℝ) * t := by
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · have hts : t ^ 2 ≤ t := by nlinarith
      linarith
    · rcases le_or_gt s (t / 2) with hst | hts
      · have h1 : 1 ≤ t / (2 * s) := (one_le_div (by positivity)).mpr (by linarith)
        rw [Real.oneSubPosSq_of_one_le h1]
        have hts2 : t ^ 2 ≤ t := by nlinarith
        linarith
      · have h1 : t / (2 * s) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        rw [Real.oneSubPosSq_of_le_one h1]
        have hs_ne : s ≠ 0 := hs_pos.ne'
        have hid : (6 / 7 : ℝ) * t -
            (s * ((1 - (1 - t / (2 * s)) ^ 2) - 1 / 28) + (9 / 28 : ℝ) * t ^ 2) =
            ((s - 2 * t) ^ 2 + 3 * t ^ 2 * (1 - 3 * s)) / (28 * s) := by
          field_simp [hs_ne]
          ring
        have hnonneg : 0 ≤ ((s - 2 * t) ^ 2 + 3 * t ^ 2 * (1 - 3 * s)) / (28 * s) := by
          refine div_nonneg ?_ (by positivity)
          exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith))
        linarith
  linarith [hu_le, hmain]

private lemma residueThreeSetJ_le_mul_oneSubPosSq {q : ℕ} [NeZero q] {h : ZMod q}
    {x : ZMod q → ℝ} (hx : ∀ r, 0 ≤ x r) {b : ℝ} (hb : 0 ≤ b)
    (hP : 0 < ZMod.residueOrderedPairSum h x) :
    residueThreeSetJ h x b ≤
      ZMod.residueOrderedPairSum h x *
        Real.oneSubPosSq ((∑ r : ZMod q, x r) * b / (2 * ZMod.residueOrderedPairSum h x)) := by
  let w : ZMod q → ℝ := fun r ↦ x r * x (r + h)
  let t : ZMod q → ℝ := fun r ↦ if x r + x (r + h) = 0 then 0 else b / (x r + x (r + h))
  have hw : ∀ r : ZMod q, 0 ≤ w r := fun r ↦ mul_nonneg (hx r) (hx (r + h))
  have ht : ∀ r : ZMod q, 0 ≤ t r := fun r ↦ by
    dsimp only [t]
    split_ifs
    · exact le_rfl
    · exact div_nonneg hb (add_nonneg (hx r) (hx (r + h)))
  have hterm : ∀ r : ZMod q,
      Real.threeSetPhi (x r) (x (r + h)) b ≤ w r * Real.oneSubPosSq (t r) := by
    intro r
    dsimp only [w, t]
    by_cases hsum0 : x r + x (r + h) = 0
    · have hxr : x r = 0 := by linarith [hx r, hx (r + h)]
      have hxh : x (r + h) = 0 := by linarith [hx r, hx (r + h)]
      split_ifs
      rw [hxr, hxh, Real.threeSetPhi_eq_mul_of_add_le le_rfl le_rfl (by linarith),
        Real.oneSubPosSq_zero, mul_zero, mul_zero]
    · have hsum_pos : 0 < x r + x (r + h) :=
        lt_of_le_of_ne (add_nonneg (hx r) (hx (r + h))) (Ne.symm hsum0)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsum0)]
      exact Real.threeSetPhi_le_mul_oneSubPosSq (hx r) (hx (r + h)) hb hsum_pos
  have hsum_phi : residueThreeSetJ h x b ≤ ∑ r : ZMod q, w r * Real.oneSubPosSq (t r) := by
    rw [residueThreeSetJ_def]
    exact Finset.sum_le_sum fun r _ ↦ hterm r
  have hw_sum : ∑ r : ZMod q, w r = ZMod.residueOrderedPairSum h x := by
    rw [ZMod.residueOrderedPairSum_def]
  have hjensen := Real.sum_mul_oneSubPosSq_le (s := Finset.univ)
    (fun r _ ↦ hw r) (fun r _ ↦ ht r) (hw_sum ▸ hP)
  rw [hw_sum] at hjensen
  have hwt_term : ∀ r : ZMod q, w r * t r ≤ b / 4 * (x r + x (r + h)) := by
    intro r
    dsimp only [w, t]
    by_cases hsum0 : x r + x (r + h) = 0
    · have hxr : x r = 0 := by linarith [hx r, hx (r + h)]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum0 h), hsum0, hxr]
      norm_num
    · have hsum_pos : 0 < x r + x (r + h) :=
        lt_of_le_of_ne (add_nonneg (hx r) (hx (r + h))) (Ne.symm hsum0)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsum0), mul_div_assoc', div_le_iff₀ hsum_pos]
      have ham : 4 * (x r * x (r + h)) ≤ (x r + x (r + h)) ^ 2 := by
        nlinarith [sq_nonneg (x r - x (r + h))]
      nlinarith
  have hshift : (∑ r : ZMod q, x (r + h)) = ∑ r : ZMod q, x r :=
    Fintype.sum_equiv (Equiv.addRight h) (fun r ↦ x (r + h)) x fun _ ↦ rfl
  have hwt_sum : (∑ r : ZMod q, w r * t r) ≤ (∑ r : ZMod q, x r) * b / 2 := by
    calc
      ∑ r : ZMod q, w r * t r ≤ ∑ r : ZMod q, b / 4 * (x r + x (r + h)) :=
        Finset.sum_le_sum fun r _ ↦ hwt_term r
      _ = b / 4 * ((∑ r : ZMod q, x r) + ∑ r : ZMod q, x (r + h)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (∑ r : ZMod q, x r) * b / 2 := by rw [hshift]; ring
  have harg_nn : 0 ≤ (∑ r : ZMod q, w r * t r) / ZMod.residueOrderedPairSum h x :=
    div_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (ht r)) hP.le
  have harg_le : (∑ r : ZMod q, w r * t r) / ZMod.residueOrderedPairSum h x ≤
      (∑ r : ZMod q, x r) * b / (2 * ZMod.residueOrderedPairSum h x) := by
    rw [div_le_div_iff₀ hP (by positivity)]
    nlinarith
  have hmono := Real.oneSubPosSq_mono_on harg_nn (harg_nn.trans harg_le) harg_le
  exact hsum_phi.trans (hjensen.trans (mul_le_mul_of_nonneg_left hmono hP.le))

/-- Combining opposite residue differences `h` and `-h` for odd modulus `q`:
`J_h(x; |y|) + J_{-h}(y; |x|) ≤ (6 / 7) * |x| * |y| + (1 / 28) * (P_h(x) + P_{-h}(y))`. -/
theorem residueThreeSetJ_add_neg_le {q : ℕ} (hq : Odd q) [NeZero q] {h : ZMod q} (hh : h ≠ 0)
    {x y : ZMod q → ℝ} (hx : ∀ r, 0 ≤ x r) (hy : ∀ r, 0 ≤ y r) :
    residueThreeSetJ h x (∑ r : ZMod q, y r) + residueThreeSetJ (-h) y (∑ r : ZMod q, x r) ≤
      (6 / 7 : ℝ) * (∑ r : ZMod q, x r) * (∑ r : ZMod q, y r) +
        (1 / 28 : ℝ) * (ZMod.residueOrderedPairSum h x + ZMod.residueOrderedPairSum (-h) y) := by
  wlog hba : (∑ r : ZMod q, y r) ≤ ∑ r : ZMod q, x r
  · have hstep := this hq (neg_ne_zero.mpr hh) hy hx (le_of_not_ge hba)
    rw [neg_neg] at hstep
    linarith
  set a : ℝ := ∑ r : ZMod q, x r
  set b : ℝ := ∑ r : ZMod q, y r
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun r _ ↦ hx r
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun r _ ↦ hy r
  rcases eq_or_lt_of_le hb0 with hb_eq0 | hb_pos
  · have hy_zero : ∀ r : ZMod q, y r = 0 := fun r ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hy s).mp hb_eq0.symm r (Finset.mem_univ r)
    have hJ1 : residueThreeSetJ h x b = 0 := by
      rw [← hb_eq0, residueThreeSetJ_def]
      refine Finset.sum_eq_zero fun r _ ↦ le_antisymm ?_ ?_
      · exact (Real.threeSetPhi_le_mul_right (hx (r + h)) le_rfl).trans (by rw [mul_zero])
      · exact Real.threeSetPhi_nonneg (hx r) (hx (r + h)) le_rfl
    have hJ2 : residueThreeSetJ (-h) y a = 0 := by
      have hy_fun : y = 0 := funext hy_zero
      rw [hy_fun, residueThreeSetJ_zero (-h) ha0]
    have hP1 : 0 ≤ ZMod.residueOrderedPairSum h x := ZMod.residueOrderedPairSum_nonneg h hx
    have hP2 : 0 ≤ ZMod.residueOrderedPairSum (-h) y :=
      ZMod.residueOrderedPairSum_nonneg (-h) hy
    rw [hJ1, hJ2, ← hb_eq0]
    linarith
  · have ha_pos : 0 < a := hb_pos.trans_le hba
    have hJ2_eq : residueThreeSetJ (-h) y a = ZMod.residueOrderedPairSum (-h) y := by
      refine residueThreeSetJ_eq_orderedPairSum_of_le hy fun r ↦ ?_
      have hne : r ≠ r + -h := fun heq ↦ hh (neg_eq_zero.mp (add_eq_left.mp heq.symm))
      have hsub : ({r, r + -h} : Finset (ZMod q)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ hy s
      rw [Finset.sum_pair hne] at hsum2
      exact hsum2.trans hba
    have hPx_nn : 0 ≤ ZMod.residueOrderedPairSum h x := ZMod.residueOrderedPairSum_nonneg h hx
    have hPy_nn : 0 ≤ ZMod.residueOrderedPairSum (-h) y :=
      ZMod.residueOrderedPairSum_nonneg (-h) hy
    have hPx_ub := ZMod.residueOrderedPairSum_le_one_third_of_odd hq hh hx
    have hPy_ub := ZMod.residueOrderedPairSum_le_one_third_of_odd hq (neg_ne_zero.mpr hh) hy
    rcases eq_or_lt_of_le hPx_nn with hPx0 | hPx_pos
    · have hJ1_zero : residueThreeSetJ h x b = 0 := le_antisymm
        ((residueThreeSetJ_le_orderedPairSum h hx b).trans hPx0.symm.le)
        (residueThreeSetJ_nonneg h hx hb_pos.le)
      have hbb_le_ab : b ^ 2 ≤ a * b := by nlinarith
      have hPy_ab : ZMod.residueOrderedPairSum (-h) y ≤ (1 / 3 : ℝ) * a * b := by linarith
      rw [hJ1_zero, hJ2_eq, ← hPx0]
      linarith
    · have hJ1_le := residueThreeSetJ_le_mul_oneSubPosSq hx hb_pos.le hPx_pos
      set t : ℝ := b / a
      set s : ℝ := ZMod.residueOrderedPairSum h x / a ^ 2
      set u : ℝ := ZMod.residueOrderedPairSum (-h) y / b ^ 2
      have ht0 : 0 ≤ t := div_nonneg hb_pos.le ha_pos.le
      have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr hba
      have hs0 : 0 ≤ s := div_nonneg hPx_nn (sq_nonneg a)
      have hs1 : s ≤ 1 / 3 := (div_le_iff₀ (sq_pos_of_pos ha_pos)).mpr (by linarith)
      have hu1 : u ≤ 1 / 3 := (div_le_iff₀ (sq_pos_of_pos hb_pos)).mpr (by linarith)
      have hnum := numeric_thirteen_twentyEight_le ht0 ht1 hs0 hs1 hu1
      have hmul := mul_le_mul_of_nonneg_left hnum (sq_nonneg a)
      have harg_eq : t / (2 * s) = a * b / (2 * ZMod.residueOrderedPairSum h x) := by
        dsimp only [t, s]
        field_simp [ha_pos.ne', hPx_pos.ne']
      have hLHS_eq : a ^ 2 * (s * Real.oneSubPosSq (t / (2 * s)) + t ^ 2 * u) =
          ZMod.residueOrderedPairSum h x *
            Real.oneSubPosSq (a * b / (2 * ZMod.residueOrderedPairSum h x)) +
            ZMod.residueOrderedPairSum (-h) y := by
        rw [harg_eq]
        dsimp only [t, s, u]
        field_simp [ha_pos.ne', hb_pos.ne']
      have hRHS_eq :
          a ^ 2 * ((6 / 7 : ℝ) * t + (1 / 28 : ℝ) * (s + t ^ 2 * u)) =
            (6 / 7 : ℝ) * a * b +
              (1 / 28 : ℝ) *
                (ZMod.residueOrderedPairSum h x + ZMod.residueOrderedPairSum (-h) y) := by
        dsimp only [t, s, u]
        field_simp [ha_pos.ne', hb_pos.ne']
      rw [hLHS_eq, hRHS_eq] at hmul
      linarith

end OppositeDifferences

/-! ### 3. Repeated splitting into residue classes and Theorem 1.3 -/

section RepeatedSplitting

private def modPart (A : Finset ℤ) (q : ℕ) (i : ZMod q) : Finset ℤ :=
  A.filter fun x ↦ (x : ZMod q) = i

private def modQuot (A : Finset ℤ) (q : ℕ) (i : ZMod q) : Finset ℤ :=
  (modPart A q i).image fun x ↦ (x - (i.val : ℤ)) / (q : ℤ)

private def linearSol (α β γ : ℤ) (A : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (A ×ˢ A ×ˢ A).filter fun p ↦
    (γ - β) * p.1 + (α - γ) * p.2.1 + (β - α) * p.2.2 = 0 ∧ ¬ (p.1 = p.2.1 ∧ p.2.1 = p.2.2)

private lemma mem_modPart {A : Finset ℤ} {q : ℕ} {i : ZMod q} {x : ℤ} :
    x ∈ modPart A q i ↔ x ∈ A ∧ (x : ZMod q) = i := by
  simp only [modPart, Finset.mem_filter]

private lemma zmod_intCast_val {q : ℕ} [NeZero q] (i : ZMod q) : ((i.val : ℤ) : ZMod q) = i := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma int_cast_zmod_eq_iff {q : ℕ} [NeZero q] (x : ℤ) (i : ZMod q) :
    (x : ZMod q) = i ↔ (q : ℤ) ∣ x - (i.val : ℤ) := by
  conv_lhs => rw [← zmod_intCast_val i]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]

private lemma eq_of_sub_div_eq {q : ℕ} [NeZero q] {x y : ℤ} {i : ZMod q}
    (hx : (x : ZMod q) = i) (hy : (y : ZMod q) = i)
    (h : (x - (i.val : ℤ)) / (q : ℤ) = (y - (i.val : ℤ)) / (q : ℤ)) : x = y := by
  have hx' : (q : ℤ) * ((x - (i.val : ℤ)) / (q : ℤ)) = x - (i.val : ℤ) :=
    Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff x i).mp hx)
  have hy' : (q : ℤ) * ((y - (i.val : ℤ)) / (q : ℤ)) = y - (i.val : ℤ) :=
    Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff y i).mp hy)
  rw [h] at hx'
  linarith

private lemma mem_modQuot {A : Finset ℤ} {q : ℕ} [NeZero q] {i : ZMod q} {u : ℤ} :
    u ∈ modQuot A q i ↔ (q : ℤ) * u + (i.val : ℤ) ∈ A := by
  have hqZ : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [modQuot, Finset.mem_image, mem_modPart]
  constructor
  · rintro ⟨x, ⟨hxA, hxm⟩, rfl⟩
    have hmul : (q : ℤ) * ((x - (i.val : ℤ)) / (q : ℤ)) = x - (i.val : ℤ) :=
      Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff x i).mp hxm)
    rwa [show (q : ℤ) * ((x - (i.val : ℤ)) / (q : ℤ)) + (i.val : ℤ) = x by linarith]
  · intro hmem
    refine ⟨(q : ℤ) * u + (i.val : ℤ), ⟨hmem, ?_⟩, ?_⟩
    · rw [int_cast_zmod_eq_iff]
      exact ⟨u, by ring⟩
    · rw [add_sub_cancel_right, Int.mul_ediv_cancel_left u hqZ]

private lemma card_modQuot (A : Finset ℤ) (q : ℕ) [NeZero q] (i : ZMod q) :
    (modQuot A q i).card = (modPart A q i).card := by
  rw [modQuot, Finset.card_image_of_injOn]
  intro x hx y hy heq
  rw [Finset.mem_coe, mem_modPart] at hx hy
  exact eq_of_sub_div_eq hx.2 hy.2 heq

private lemma sum_card_modQuot (A : Finset ℤ) (q : ℕ) [NeZero q] :
    ∑ i : ZMod q, (modQuot A q i).card = A.card := by
  have h1 : ∀ i : ZMod q, (modQuot A q i).card = (A.filter fun x : ℤ ↦ (x : ZMod q) = i).card :=
    fun i ↦ by rw [card_modQuot, modPart]
  simp_rw [h1]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : ℤ ↦ (x : ZMod q))
    (s := A) (t := Finset.univ)]
  intro x _
  exact Finset.mem_univ _

private lemma dvd_transfer_modQuot {A : Finset ℤ} {q T : ℕ} [NeZero q]
    (hT : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ((q : ℤ) ^ (T + 1)) ∣ (x - y)) (i : ZMod q) :
    ∀ u ∈ modQuot A q i, ∀ v ∈ modQuot A q i, u ≠ v → ¬ ((q : ℤ) ^ T) ∣ (u - v) := by
  rintro u hu v hv huv ⟨k, hk⟩
  rw [mem_modQuot] at hu hv
  have hqZ : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  refine hT ((q : ℤ) * u + (i.val : ℤ)) hu ((q : ℤ) * v + (i.val : ℤ)) hv ?_ ⟨k, ?_⟩
  · intro heq
    exact huv (mul_left_cancel₀ hqZ (by linarith))
  · calc
      (q : ℤ) * u + (i.val : ℤ) - ((q : ℤ) * v + (i.val : ℤ)) = (q : ℤ) * (u - v) := by ring
      _ = (q : ℤ) * ((q : ℤ) ^ T * k) := by rw [hk]
      _ = (q : ℤ) ^ (T + 1) * k := by rw [pow_succ']; ring

private lemma modQuot_empty (q : ℕ) (i : ZMod q) : modQuot ∅ q i = ∅ := by
  simp [modQuot, modPart]

private lemma linearSol_empty (α β γ : ℤ) : linearSol α β γ ∅ = ∅ := by
  simp [linearSol]

private lemma linearSol_singleton (α β γ x₀ : ℤ) : linearSol α β γ {x₀} = ∅ := by
  ext ⟨x, y, z⟩
  simp only [linearSol, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
    Finset.notMem_empty, iff_false]
  rintro ⟨⟨rfl, rfl, rfl⟩, _, hne⟩
  exact hne ⟨rfl, rfl⟩

private lemma copyCount_eq_card_linearSol_cases {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) {Δ : ℕ} (hΔ : Δ = a ∨ Δ = b ∨ Δ = b - a) (A : Finset ℤ) :
    ∃ α β γ : ℤ,
      copyCount a b A = (linearSol α β γ A).card ∧
      γ - α = (Δ : ℤ) ∧
      ((Δ = a ∧ β - α = (b : ℤ)) ∨
        (Δ = b ∧ β - α = (a : ℤ)) ∨
        (Δ = b - a ∧ β - α = -(a : ℤ))) := by
  have hcc := copyCount_eq_card_linearSol ha hab hcop A
  rcases hΔ with hΔa | hΔb | hΔba
  · refine ⟨0, (b : ℤ), (a : ℤ), ?_, by rw [hΔa, sub_zero], Or.inl ⟨hΔa, by ring⟩⟩
    rw [hcc]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2.2, p.2.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ hp
      simp only [linearSol, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.2, hp.1.2.1⟩, by linarith [hp.2.1],
        fun ⟨h1, h2⟩ ↦ hp.2.2 ⟨by linarith, by linarith⟩⟩
    · rintro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      rfl
    · rintro ⟨x, y, z⟩ hq
      refine ⟨(x, z, y), ?_, rfl⟩
      simp only [linearSol, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.1, hq.1.2.2, hq.1.2.1⟩, by linarith [hq.2.1],
        fun ⟨h1, h2⟩ ↦ hq.2.2 ⟨by linarith, by linarith⟩⟩
  · refine ⟨0, (a : ℤ), (b : ℤ), ?_, by rw [hΔb, sub_zero], Or.inr (Or.inl ⟨hΔb, by ring⟩)⟩
    rw [hcc]
    congr 2
    ext ⟨x, y, z⟩
    simp only [sub_zero, zero_sub]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  · refine ⟨(a : ℤ), 0, (b : ℤ), ?_, by rw [hΔba, Int.ofNat_sub hab.le],
      Or.inr (Or.inr ⟨hΔba, by ring⟩)⟩
    rw [hcc]
    refine Finset.card_bij (fun p _ ↦ (p.2.1, p.1, p.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ hp
      simp only [linearSol, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2⟩, by linarith [hp.2.1],
        fun ⟨h1, h2⟩ ↦ hp.2.2 ⟨by linarith, by linarith⟩⟩
    · rintro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      rfl
    · rintro ⟨x, y, z⟩ hq
      refine ⟨(y, x, z), ?_, rfl⟩
      simp only [linearSol, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2⟩, by linarith [hq.2.1],
        fun ⟨h1, h2⟩ ↦ hq.2.2 ⟨by linarith, by linarith⟩⟩

private lemma linearSol_z_mod_eq_x {α β γ : ℤ} {q ℓ : ℕ} {m : ℤ}
    (hγα : γ - α = (q : ℤ) * (ℓ : ℤ)) (hβα : β - α = m) (hmu : IsUnit (m : ZMod q))
    {X Y Z : ℤ} (heq : (γ - β) * X + (α - γ) * Y + (β - α) * Z = 0) :
    (Z : ZMod q) = (X : ZMod q) := by
  have h1 : γ - β = (q : ℤ) * (ℓ : ℤ) - m := by linarith
  have h2 : α - γ = -((q : ℤ) * (ℓ : ℤ)) := by linarith
  have heq' : ((q : ℤ) * (ℓ : ℤ) - m) * X + (-((q : ℤ) * (ℓ : ℤ))) * Y + m * Z = 0 := by
    rw [← h1, ← h2, ← hβα]; exact heq
  have hmod := congrArg (Int.cast : ℤ → ZMod q) heq'
  push_cast at hmod
  rw [ZMod.natCast_self, zero_mul, zero_sub, neg_zero, zero_mul, add_zero, neg_mul] at hmod
  have hm_mul : (m : ZMod q) * ((Z : ZMod q) - (X : ZMod q)) = 0 := by
    calc
      (m : ZMod q) * ((Z : ZMod q) - (X : ZMod q))
          = -((m : ZMod q) * (X : ZMod q)) + (m : ZMod q) * (Z : ZMod q) := by ring
      _ = 0 := hmod
  exact sub_eq_zero.mp (hmu.mul_right_eq_zero.mp hm_mul)

private lemma card_same_mod_eq {α β γ : ℤ} {q ℓ : ℕ} [NeZero q] {m : ℤ}
    (hγα : γ - α = (q : ℤ) * (ℓ : ℤ)) (hβα : β - α = m) (hmu : IsUnit (m : ZMod q))
    (A : Finset ℤ) (i : ZMod q) :
    ((linearSol α β γ A).filter fun t ↦ (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = i).card =
      (linearSol α β γ (modQuot A q i)).card := by
  have hqZ : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  refine Finset.card_bij
    (fun t _ ↦ ((t.1 - (i.val : ℤ)) / (q : ℤ), (t.2.1 - (i.val : ℤ)) / (q : ℤ),
      (t.2.2 - (i.val : ℤ)) / (q : ℤ))) ?_ ?_ ?_
  · rintro ⟨X, Y, Z⟩ ht
    simp only [linearSol, Finset.mem_filter, Finset.mem_product] at ht ⊢
    rcases ht with ⟨⟨⟨hX, hY, hZ⟩, heq, hne⟩, hXi, hYi⟩
    have hZi : (Z : ZMod q) = i := hXi ▸ linearSol_z_mod_eq_x hγα hβα hmu heq
    have hXd : (q : ℤ) * ((X - (i.val : ℤ)) / (q : ℤ)) = X - (i.val : ℤ) :=
      Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff X i).mp hXi)
    have hYd : (q : ℤ) * ((Y - (i.val : ℤ)) / (q : ℤ)) = Y - (i.val : ℤ) :=
      Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff Y i).mp hYi)
    have hZd : (q : ℤ) * ((Z - (i.val : ℤ)) / (q : ℤ)) = Z - (i.val : ℤ) :=
      Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff Z i).mp hZi)
    set X' := (X - (i.val : ℤ)) / (q : ℤ)
    set Y' := (Y - (i.val : ℤ)) / (q : ℤ)
    set Z' := (Z - (i.val : ℤ)) / (q : ℤ)
    have hX' : X' ∈ modQuot A q i :=
      mem_modQuot.mpr (by rwa [show (q : ℤ) * X' + i.val = X by linarith])
    have hY' : Y' ∈ modQuot A q i :=
      mem_modQuot.mpr (by rwa [show (q : ℤ) * Y' + i.val = Y by linarith])
    have hZ' : Z' ∈ modQuot A q i :=
      mem_modQuot.mpr (by rwa [show (q : ℤ) * Z' + i.val = Z by linarith])
    have hmul_eq : (q : ℤ) * ((γ - β) * X' + (α - γ) * Y' + (β - α) * Z') = 0 := by
      have hid : (q : ℤ) * ((γ - β) * X' + (α - γ) * Y' + (β - α) * Z') =
          (γ - β) * ((q : ℤ) * X' + i.val) + (α - γ) * ((q : ℤ) * Y' + i.val) +
            (β - α) * ((q : ℤ) * Z' + i.val) := by ring
      rw [hid, show (q : ℤ) * X' + i.val = X by linarith,
        show (q : ℤ) * Y' + i.val = Y by linarith,
        show (q : ℤ) * Z' + i.val = Z by linarith, heq]
    have heq' : (γ - β) * X' + (α - γ) * Y' + (β - α) * Z' = 0 :=
      mul_left_cancel₀ hqZ (by rw [hmul_eq, mul_zero])
    refine ⟨⟨hX', hY', hZ'⟩, heq', fun ⟨h1, h2⟩ ↦ hne ?_⟩
    exact ⟨eq_of_sub_div_eq hXi hYi h1, eq_of_sub_div_eq hYi hZi h2⟩
  · rintro ⟨X₁, Y₁, Z₁⟩ ht₁ ⟨X₂, Y₂, Z₂⟩ ht₂ heq
    simp only [linearSol, Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
    rcases ht₁ with ⟨⟨_, heq1, _⟩, hXi1, hYi1⟩
    rcases ht₂ with ⟨⟨_, heq2, _⟩, hXi2, hYi2⟩
    have hZi1 : (Z₁ : ZMod q) = i := hXi1 ▸ linearSol_z_mod_eq_x hγα hβα hmu heq1
    have hZi2 : (Z₂ : ZMod q) = i := hXi2 ▸ linearSol_z_mod_eq_x hγα hβα hmu heq2
    rcases Prod.mk.inj heq with ⟨hxq, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hyq, hzq⟩
    exact Prod.ext (eq_of_sub_div_eq hXi1 hXi2 hxq)
      (Prod.ext (eq_of_sub_div_eq hYi1 hYi2 hyq) (eq_of_sub_div_eq hZi1 hZi2 hzq))
  · rintro ⟨u, v, w⟩ hu
    simp only [linearSol, Finset.mem_filter, Finset.mem_product, mem_modQuot] at hu ⊢
    rcases hu with ⟨⟨huA, hvA, hwA⟩, heq, hne⟩
    refine ⟨((q : ℤ) * u + (i.val : ℤ), (q : ℤ) * v + (i.val : ℤ), (q : ℤ) * w + (i.val : ℤ)),
      ?_, ?_⟩
    · refine ⟨⟨⟨huA, hvA, hwA⟩, ?_, ?_⟩, ?_, ?_⟩
      · calc (γ - β) * ((q : ℤ) * u + i.val) + (α - γ) * ((q : ℤ) * v + i.val) +
            (β - α) * ((q : ℤ) * w + i.val)
            = (q : ℤ) * ((γ - β) * u + (α - γ) * v + (β - α) * w) := by ring
          _ = 0 := by rw [heq, mul_zero]
      · rintro ⟨h1, h2⟩
        exact hne ⟨mul_left_cancel₀ hqZ (by linarith), mul_left_cancel₀ hqZ (by linarith)⟩
      · rw [int_cast_zmod_eq_iff]; exact ⟨u, by ring⟩
      · rw [int_cast_zmod_eq_iff]; exact ⟨v, by ring⟩
    · simp only [add_sub_cancel_right, Int.mul_ediv_cancel_left _ hqZ]

private lemma card_diff_mod_le {α β γ : ℤ} {q ℓ : ℕ} [NeZero q] {m : ℤ}
    (hγα : γ - α = (q : ℤ) * (ℓ : ℤ)) (hβα : β - α = m)
    (hγβ_ne : γ - β ≠ 0) (hαγ_ne : α - γ ≠ 0) (hβα_ne : β - α ≠ 0)
    (hmu : IsUnit (m : ZMod q)) (hℓu : IsUnit (ℓ : ZMod q))
    (u : (ZMod q)ˣ) (hu_eq : (u : ZMod q) * (ℓ : ZMod q) = (m : ZMod q))
    (A : Finset ℤ) (i j r : ZMod q) :
    (((linearSol α β γ A).filter fun t ↦
        (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j ∧
          (((t.1 - (i.val : ℤ)) / (q : ℤ) : ℤ) : ZMod q) = r).card : ℝ) ≤
      Real.threeSetPhi ((modPart (modQuot A q i) q r).card : ℝ)
        ((modPart (modQuot A q i) q (r + (u⁻¹ : ZMod q) * (j - i))).card : ℝ)
        ((modQuot A q j).card : ℝ) + 1 / 4 := by
  have hqZ : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  set s : ZMod q := r + (u⁻¹ : ZMod q) * (j - i)
  set δ : ℤ := (ℓ : ℤ) * ((j.val : ℤ) - (i.val : ℤ))
  have hcard_le :
      ((linearSol α β γ A).filter fun t ↦
          (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j ∧
            (((t.1 - (i.val : ℤ)) / (q : ℤ) : ℤ) : ZMod q) = r).card ≤
        ((modPart (modQuot A q i) q r ×ˢ modQuot A q j ×ˢ
            modPart (modQuot A q i) q s).filter fun p ↦
          (γ - β) * p.1 + (α - γ) * p.2.1 + (β - α) * p.2.2 = δ).card := by
    refine Finset.card_le_card_of_injOn
      (fun t ↦ ((t.1 - (i.val : ℤ)) / (q : ℤ), (t.2.1 - (j.val : ℤ)) / (q : ℤ),
        (t.2.2 - (i.val : ℤ)) / (q : ℤ))) ?_ ?_
    · rintro ⟨X, Y, Z⟩ ht
      simp only [linearSol, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
      rcases ht with ⟨⟨⟨_, _, _⟩, heq, _⟩, hXi, hYj, hXr⟩
      have hZi : (Z : ZMod q) = i := hXi ▸ linearSol_z_mod_eq_x hγα hβα hmu heq
      have hXd : (q : ℤ) * ((X - (i.val : ℤ)) / (q : ℤ)) = X - (i.val : ℤ) :=
        Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff X i).mp hXi)
      have hYd : (q : ℤ) * ((Y - (j.val : ℤ)) / (q : ℤ)) = Y - (j.val : ℤ) :=
        Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff Y j).mp hYj)
      have hZd : (q : ℤ) * ((Z - (i.val : ℤ)) / (q : ℤ)) = Z - (i.val : ℤ) :=
        Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff Z i).mp hZi)
      set X' := (X - (i.val : ℤ)) / (q : ℤ)
      set Y' := (Y - (j.val : ℤ)) / (q : ℤ)
      set Z' := (Z - (i.val : ℤ)) / (q : ℤ)
      have heq_sub : (q : ℤ) * ((γ - β) * X' + (α - γ) * Y' + (β - α) * Z') =
          (q : ℤ) * δ := by
        have h1 : (q : ℤ) * ((γ - β) * X' + (α - γ) * Y' + (β - α) * Z') =
            (γ - β) * ((q : ℤ) * X' + i.val) + (α - γ) * ((q : ℤ) * Y' + j.val) +
              (β - α) * ((q : ℤ) * Z' + i.val) -
              ((γ - α) * i.val + (α - γ) * j.val) := by ring
        have h2 : (γ - α) * (i.val : ℤ) + (α - γ) * (j.val : ℤ) = -((q : ℤ) * δ) := by
          have hαγ : α - γ = -((q : ℤ) * (ℓ : ℤ)) := by linarith
          dsimp only [δ]; rw [hγα, hαγ]; ring
        rw [h1, h2, show (q : ℤ) * X' + i.val = X by linarith,
          show (q : ℤ) * Y' + j.val = Y by linarith,
          show (q : ℤ) * Z' + i.val = Z by linarith, heq]
        ring
      have heq' : (γ - β) * X' + (α - γ) * Y' + (β - α) * Z' = δ :=
        mul_left_cancel₀ hqZ heq_sub
      have hZs : (Z' : ZMod q) = s := by
        have h1 : γ - β = (q : ℤ) * (ℓ : ℤ) - m := by linarith
        have h2 : α - γ = -((q : ℤ) * (ℓ : ℤ)) := by linarith
        have heq'' : ((q : ℤ) * (ℓ : ℤ) - m) * X' + (-((q : ℤ) * (ℓ : ℤ))) * Y' + m * Z' =
            (ℓ : ℤ) * ((j.val : ℤ) - (i.val : ℤ)) := by
          rw [← h1, ← h2, ← hβα]; exact heq'
        have hmod := congrArg (Int.cast : ℤ → ZMod q) heq''
        push_cast at hmod
        rw [ZMod.natCast_self, zero_mul, zero_sub, neg_zero, zero_mul, add_zero, neg_mul,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hXr, ← hu_eq] at hmod
        have hℓ_mul : (ℓ : ZMod q) * ((u : ZMod q) * ((Z' : ZMod q) - r)) =
            (ℓ : ZMod q) * (j - i) := by
          calc
            (ℓ : ZMod q) * ((u : ZMod q) * ((Z' : ZMod q) - r))
                = -((u : ZMod q) * (ℓ : ZMod q) * r) +
                    (u : ZMod q) * (ℓ : ZMod q) * (Z' : ZMod q) := by ring
            _ = (ℓ : ZMod q) * (j - i) := hmod
        have hu_mul : (u : ZMod q) * ((Z' : ZMod q) - r) = j - i :=
          hℓu.mul_left_cancel hℓ_mul
        have hsub : (Z' : ZMod q) - r = (u⁻¹ : ZMod q) * (j - i) := by
          calc
            (Z' : ZMod q) - r = (u⁻¹ : ZMod q) * ((u : ZMod q) * ((Z' : ZMod q) - r)) := by
              rw [← mul_assoc, ZMod.inv_coe_unit, ← Units.val_mul, inv_mul_cancel,
                Units.val_one, one_mul]
            _ = (u⁻¹ : ZMod q) * (j - i) := by rw [hu_mul]
        calc
          (Z' : ZMod q) = r + ((Z' : ZMod q) - r) := (add_sub_cancel r _).symm
          _ = s := by dsimp only [s]; rw [hsub]
      refine ⟨⟨mem_modPart.mpr ⟨mem_modQuot.mpr (by
          rwa [show (q : ℤ) * X' + i.val = X by linarith]), hXr⟩,
        mem_modQuot.mpr (by rwa [show (q : ℤ) * Y' + j.val = Y by linarith]),
        mem_modPart.mpr ⟨mem_modQuot.mpr (by
          rwa [show (q : ℤ) * Z' + i.val = Z by linarith]), hZs⟩⟩, heq'⟩
    · rintro ⟨X₁, Y₁, Z₁⟩ ht₁ ⟨X₂, Y₂, Z₂⟩ ht₂ heq
      simp only [linearSol, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
      rcases ht₁ with ⟨⟨_, heq1, _⟩, hXi1, hYj1, _⟩
      rcases ht₂ with ⟨⟨_, heq2, _⟩, hXi2, hYj2, _⟩
      have hZi1 : (Z₁ : ZMod q) = i := hXi1 ▸ linearSol_z_mod_eq_x hγα hβα hmu heq1
      have hZi2 : (Z₂ : ZMod q) = i := hXi2 ▸ linearSol_z_mod_eq_x hγα hβα hmu heq2
      rcases Prod.mk.inj heq with ⟨hxq, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hyq, hzq⟩
      exact Prod.ext (eq_of_sub_div_eq hXi1 hXi2 hxq)
        (Prod.ext (eq_of_sub_div_eq hYj1 hYj2 hyq) (eq_of_sub_div_eq hZi1 hZi2 hzq))
  have hlin_le := Finset.card_threeSetLinear_le (modPart (modQuot A q i) q r)
    (modQuot A q j) (modPart (modQuot A q i) q s) hγβ_ne hαγ_ne hβα_ne δ
  rw [Real.threeSetPhi_comm₂₃] at hlin_le
  exact (Nat.cast_le.mpr hcard_le).trans hlin_le

private lemma linearSol_split_le {α β γ : ℤ} {q ℓ : ℕ} [NeZero q] {m : ℤ}
    (hγα : γ - α = (q : ℤ) * (ℓ : ℤ)) (hβα : β - α = m)
    (hγβ_ne : γ - β ≠ 0) (hαγ_ne : α - γ ≠ 0) (hβα_ne : β - α ≠ 0)
    (hmu : IsUnit (m : ZMod q)) (hℓu : IsUnit (ℓ : ZMod q))
    (u : (ZMod q)ˣ) (hu_eq : (u : ZMod q) * (ℓ : ZMod q) = (m : ZMod q))
    (A : Finset ℤ) :
    ((linearSol α β γ A).card : ℝ) ≤
      ∑ i : ZMod q, ((linearSol α β γ (modQuot A q i)).card : ℝ) +
        ∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i,
          residueThreeSetJ ((u⁻¹ : ZMod q) * (j - i))
            (fun r ↦ ((modPart (modQuot A q i) q r).card : ℝ)) ((modQuot A q j).card : ℝ) +
        (q : ℝ) ^ 2 * ((q : ℝ) - 1) / 4 := by
  set S := linearSol α β γ A
  let S_diff : ZMod q → ZMod q → ZMod q → Finset (ℤ × ℤ × ℤ) := fun i j r ↦
    S.filter fun t ↦ (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j ∧
      (((t.1 - (i.val : ℤ)) / (q : ℤ) : ℤ) : ZMod q) = r
  have hS_part :
      S.card =
        ∑ i : ZMod q, (S.filter fun t ↦ (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = i).card +
          ∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i, ∑ r : ZMod q, (S_diff i j r).card := by
    simp only [S_diff, Finset.card_filter]
    have hpoint : ∀ t ∈ S,
        (1 : ℕ) =
          (∑ i : ZMod q, if (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = i then 1 else 0) +
            ∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i, ∑ r : ZMod q,
              if (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j ∧
                  (((t.1 - (i.val : ℤ)) / (q : ℤ) : ℤ) : ZMod q) = r then 1 else 0 := fun t _ ↦ by
      have h1 : ∀ i : ZMod q,
          (∑ j ∈ Finset.univ.erase i, ∑ r : ZMod q,
            if (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j ∧
                (((t.1 - (i.val : ℤ)) / (q : ℤ) : ℤ) : ZMod q) = r then (1 : ℕ) else 0) =
            ∑ j ∈ Finset.univ.erase i,
              if (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j then 1 else 0 := fun i ↦ by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j
        · have hcongr : ∀ r : ZMod q,
              (if (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j ∧
                  (((t.1 - (i.val : ℤ)) / (q : ℤ) : ℤ) : ZMod q) = r then (1 : ℕ) else 0) =
                (if (((t.1 - (i.val : ℤ)) / (q : ℤ) : ℤ) : ZMod q) = r then 1 else 0) :=
            fun r ↦ by simp only [hij, true_and]
          rw [Finset.sum_congr rfl fun r _ ↦ hcongr r, Finset.sum_ite_eq,
            ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
          exact Finset.sum_eq_zero fun r _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hij
      simp_rw [h1, ← Finset.sum_add_distrib]
      have h2 : ∀ i : ZMod q,
          ((if (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = i then 1 else 0) +
            ∑ j ∈ Finset.univ.erase i,
              if (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j then 1 else 0) =
            ∑ j : ZMod q, if (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j then 1 else 0 := fun i ↦
        Finset.add_sum_erase Finset.univ
          (fun j ↦ if (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j then 1 else 0) (Finset.mem_univ i)
      simp_rw [h2]
      have h3 : ∀ i : ZMod q,
          (∑ j : ZMod q, if (t.1 : ZMod q) = i ∧ (t.2.1 : ZMod q) = j then (1 : ℕ) else 0) =
            if (t.1 : ZMod q) = i then 1 else 0 := fun i ↦ by
        by_cases hi : (t.1 : ZMod q) = i
        · simp [hi]
        · simp [hi]
      simp_rw [h3]
      simp
    calc
      S.card = ∑ _t ∈ S, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ t ∈ S, _ := Finset.sum_congr rfl hpoint
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hS_part, Nat.cast_add, Nat.cast_sum]
  dsimp only [S]
  simp_rw [card_same_mod_eq hγα hβα hmu A]
  have hconst :
      (∑ _i : ZMod q, ∑ _j ∈ Finset.univ.erase _i, ∑ _r : ZMod q, (1 / 4 : ℝ)) =
        (q : ℝ) ^ 2 * ((q : ℝ) - 1) / 4 := by
    have hq_pos : 0 < q := NeZero.pos q
    have hcard_erase : ∀ i : ZMod q, (Finset.univ.erase i).card = q - 1 := fun i ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, ZMod.card]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, hcard_erase, nsmul_eq_mul]
    rw [Nat.cast_sub hq_pos, Nat.cast_one]
    ring
  have hsum_diff :
      ((∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i, ∑ r : ZMod q, (S_diff i j r).card : ℕ) : ℝ) ≤
        ∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i,
          residueThreeSetJ ((u⁻¹ : ZMod q) * (j - i))
            (fun r ↦ ((modPart (modQuot A q i) q r).card : ℝ)) ((modQuot A q j).card : ℝ) +
          (q : ℝ) ^ 2 * ((q : ℝ) - 1) / 4 := by
    rw [← hconst, ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [residueThreeSetJ_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ ↦
      card_diff_mod_le hγα hβα hγβ_ne hαγ_ne hβα_ne hmu hℓu u hu_eq A i j r
  linarith

private noncomputable def pairSpreadD (A : Finset ℤ) (q : ℕ) [NeZero q] : ℝ :=
  (A.card : ℝ) ^ 2 - ∑ i : ZMod q, ((modQuot A q i).card : ℝ) ^ 2

private lemma pairSpreadD_nonneg (A : Finset ℤ) (q : ℕ) [NeZero q] : 0 ≤ pairSpreadD A q := by
  have hsum : (∑ i : ZMod q, (modQuot A q i).card) = A.card := sum_card_modQuot A q
  have hsq : ∑ i : ZMod q, (modQuot A q i).card ^ 2 ≤ (∑ i : ZMod q, (modQuot A q i).card) ^ 2 := by
    clear hsum
    classical
    induction (Finset.univ : Finset (ZMod q)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      omega
  rw [pairSpreadD]
  have hsqR : (∑ i : ZMod q, ((modQuot A q i).card : ℝ) ^ 2) ≤ (A.card : ℝ) ^ 2 := by
    rw [← hsum]
    exact_mod_cast hsq
  linarith

private lemma pairSpreadD_singleton (x₀ : ℤ) (q : ℕ) [NeZero q] :
    pairSpreadD {x₀} q = 0 := by
  have hcard : ∀ i : ZMod q, (modQuot {x₀} q i).card = if i = (x₀ : ZMod q) then 1 else 0 :=
    fun i ↦ by
      rw [card_modQuot, modPart]
      split_ifs with heq
      · subst heq
        rw [Finset.filter_true_of_mem (by simp), Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy
        rw [Finset.mem_singleton] at hy
        subst hy
        exact Ne.symm heq
  rw [pairSpreadD, Finset.card_singleton, Nat.cast_one, one_pow]
  have hsum1 : ∑ i : ZMod q, ((modQuot {x₀} q i).card : ℝ) ^ 2 = 1 := by
    simp only [hcard]
    simp
  rw [hsum1, sub_self]

private lemma sum_erase_eq_sum_ite {q : ℕ} [NeZero q] (f : ZMod q → ZMod q → ℝ) :
    (∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i : ZMod q, ∑ j : ZMod q, if j = i then 0 else f i j := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then 0 else f i j)
    (Finset.mem_univ i)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add] at hadd
  rw [← hadd]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hj))]

private lemma node_residueJ_sum_le {q : ℕ} (hq : Odd q) [NeZero q] (u : (ZMod q)ˣ) (A : Finset ℤ) :
    (∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i,
      residueThreeSetJ ((u⁻¹ : ZMod q) * (j - i))
        (fun r ↦ ((modPart (modQuot A q i) q r).card : ℝ)) ((modQuot A q j).card : ℝ)) ≤
      (3 / 7 : ℝ) * pairSpreadD A q +
        (1 / 28 : ℝ) * ∑ i : ZMod q, pairSpreadD (modQuot A q i) q := by
  let a : ZMod q → ℝ := fun i ↦ ((modQuot A q i).card : ℝ)
  let b : ZMod q → ZMod q → ℝ := fun i r ↦ ((modPart (modQuot A q i) q r).card : ℝ)
  let J : ZMod q → ZMod q → ℝ := fun i j ↦ residueThreeSetJ ((u⁻¹ : ZMod q) * (j - i)) (b i) (a j)
  have hu_inv : IsUnit ((u : ZMod q)⁻¹) := by
    rw [ZMod.inv_coe_unit]
    exact Units.isUnit u⁻¹
  have hvu : (u : ZMod q)⁻¹ * (u : ZMod q) = 1 := by
    rw [ZMod.inv_coe_unit, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hb_nn : ∀ i r, 0 ≤ b i r := fun i r ↦ Nat.cast_nonneg _
  have hb_sum : ∀ i : ZMod q, ∑ r : ZMod q, b i r = a i := fun i ↦ by
    dsimp only [b, a]
    exact_mod_cast (Finset.sum_congr rfl fun r _ ↦ (card_modQuot (modQuot A q i) q r).symm).trans
      (sum_card_modQuot (modQuot A q i) q)
  have ha_sum : ∑ i : ZMod q, a i = (A.card : ℝ) := by
    dsimp only [a]; exact_mod_cast sum_card_modQuot A q
  have hswap : (∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i, J i j) =
      ∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i, J j i := by
    rw [sum_erase_eq_sum_ite J, sum_erase_eq_sum_ite (fun i j ↦ J j i), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [eq_comm]
  have hdouble :
      2 * (∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i, J i j) =
        ∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i, (J i j + J j i) := by
    conv_lhs => rw [two_mul, hswap]
    nth_rw 1 [← hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
  have hpair_le : ∀ i : ZMod q, ∀ j ∈ Finset.univ.erase i,
      J i j + J j i ≤
        (6 / 7 : ℝ) * (a i * a j) +
          (1 / 28 : ℝ) * (ZMod.residueOrderedPairSum ((u⁻¹ : ZMod q) * (j - i)) (b i) +
            ZMod.residueOrderedPairSum (-((u⁻¹ : ZMod q) * (j - i))) (b j)) := by
    intro i j hj
    have hji_ne : j - i ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hj)
    have hh_ne : (u⁻¹ : ZMod q) * (j - i) ≠ 0 := by
      intro h0
      exact hji_ne (hu_inv.mul_right_eq_zero.mp h0)
    have hprop := residueThreeSetJ_add_neg_le hq hh_ne (hb_nn i) (hb_nn j)
    rw [hb_sum i, hb_sum j, mul_assoc (6 / 7 : ℝ)] at hprop
    dsimp only [J]
    rw [show (u⁻¹ : ZMod q) * (i - j) = -((u⁻¹ : ZMod q) * (j - i)) by ring]
    exact hprop
  have hsum_aa : (∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i, a i * a j) = pairSpreadD A q := by
    have h1 : ∀ i : ZMod q, (∑ j ∈ Finset.univ.erase i, a i * a j) = a i * (A.card : ℝ) - a i ^ 2 :=
      fun i ↦ by
        rw [← Finset.mul_sum]
        have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
        rw [ha_sum] at hadd
        linarith [show a i * ∑ j ∈ Finset.univ.erase i, a j = a i * ((A.card : ℝ) - a i) by
          congr 1; linarith, show a i * ((A.card : ℝ) - a i) = a i * (A.card : ℝ) - a i ^ 2 by ring]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ha_sum, ← sq, pairSpreadD]
    rfl
  have hsum_P1 :
      (∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i,
        ZMod.residueOrderedPairSum ((u⁻¹ : ZMod q) * (j - i)) (b i)) =
        ∑ i : ZMod q, pairSpreadD (modQuot A q i) q := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbij : (∑ j ∈ Finset.univ.erase i,
        ZMod.residueOrderedPairSum ((u⁻¹ : ZMod q) * (j - i)) (b i)) =
        ∑ h ∈ Finset.univ.filter (· ≠ (0 : ZMod q)), ZMod.residueOrderedPairSum h (b i) := by
      refine Finset.sum_bij (fun j _ ↦ (u⁻¹ : ZMod q) * (j - i)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun h0 ↦
          Finset.ne_of_mem_erase hj (sub_eq_zero.mp (hu_inv.mul_right_eq_zero.mp h0))⟩
      · intro j₁ _ j₂ _ heq
        have hsub : j₁ - i = j₂ - i := hu_inv.mul_left_cancel heq
        exact sub_left_inj.mp hsub
      · intro h hh
        rw [Finset.mem_filter] at hh
        refine ⟨i + (u : ZMod q) * h, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro heq
          exact hh.2 (u.isUnit.mul_right_eq_zero.mp (add_eq_left.mp heq))
        · calc
            (u⁻¹ : ZMod q) * (i + (u : ZMod q) * h - i)
                = ((u⁻¹ : ZMod q) * (u : ZMod q)) * h := by ring
            _ = h := by rw [hvu, one_mul]
    rw [hbij, ZMod.sum_ne_zero_residueOrderedPairSum (b i), hb_sum i, pairSpreadD]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [b]
    rw [card_modQuot]
  have hsum_P2 :
      (∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i,
        ZMod.residueOrderedPairSum (-((u⁻¹ : ZMod q) * (j - i))) (b j)) =
        ∑ i : ZMod q, pairSpreadD (modQuot A q i) q := by
    have h1 :
        (∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i,
          ZMod.residueOrderedPairSum (-((u⁻¹ : ZMod q) * (j - i))) (b j)) =
          ∑ j : ZMod q, ∑ i ∈ Finset.univ.erase j,
            ZMod.residueOrderedPairSum ((u⁻¹ : ZMod q) * (i - j)) (b j) := by
      rw [sum_erase_eq_sum_ite, sum_erase_eq_sum_ite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, Ne.symm hij, ↓reduceIte]
        congr 1
        ring
    rw [h1]
    exact hsum_P1
  have hsum_rhs :
      (∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i,
          ((6 / 7 : ℝ) * (a i * a j) +
            (1 / 28 : ℝ) * (ZMod.residueOrderedPairSum ((u⁻¹ : ZMod q) * (j - i)) (b i) +
              ZMod.residueOrderedPairSum (-((u⁻¹ : ZMod q) * (j - i))) (b j)))) =
        (6 / 7 : ℝ) * pairSpreadD A q +
          (2 / 28 : ℝ) * ∑ i : ZMod q, pairSpreadD (modQuot A q i) q := by
    rw [show (2 / 28 : ℝ) * ∑ i : ZMod q, pairSpreadD (modQuot A q i) q =
        (1 / 28 : ℝ) * ((∑ i : ZMod q, pairSpreadD (modQuot A q i) q) +
          ∑ i : ZMod q, pairSpreadD (modQuot A q i) q) by ring]
    nth_rw 1 [← hsum_P1]
    rw [← hsum_P2, ← hsum_aa]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum_le :
      2 * (∑ i : ZMod q, ∑ j ∈ Finset.univ.erase i, J i j) ≤
        (6 / 7 : ℝ) * pairSpreadD A q +
          (2 / 28 : ℝ) * ∑ i : ZMod q, pairSpreadD (modQuot A q i) q := by
    rw [hdouble, ← hsum_rhs]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hpair_le i j hj
  linarith

private lemma linearSol_invariant_le {α β γ : ℤ} {q ℓ : ℕ} (hq : Odd q) [NeZero q]
    (hq1 : 1 < q) {m : ℤ} (hγα : γ - α = (q : ℤ) * (ℓ : ℤ)) (hβα : β - α = m)
    (hγβ_ne : γ - β ≠ 0) (hαγ_ne : α - γ ≠ 0) (hβα_ne : β - α ≠ 0)
    (hmu : IsUnit (m : ZMod q)) (hℓu : IsUnit (ℓ : ZMod q))
    (u : (ZMod q)ˣ) (hu_eq : (u : ZMod q) * (ℓ : ZMod q) = (m : ZMod q)) :
    ∀ (T : ℕ) (A : Finset ℤ), A.Nonempty →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ((q : ℤ) ^ T) ∣ (x - y)) →
      ((linearSol α β γ A).card : ℝ) + (1 / 28 : ℝ) * pairSpreadD A q ≤
        (13 / 28 : ℝ) * ((A.card : ℝ) ^ 2 - (A.card : ℝ)) +
          ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / 4) * ((A.card : ℝ) - 1)
  | 0, A, hA, hT => by
    obtain ⟨x₀, hx₀⟩ := hA
    have hA_eq : A = {x₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ by
      by_contra hne
      exact hT x hx x₀ hx₀ hne (by simp)⟩
    subst hA_eq
    rw [linearSol_singleton, pairSpreadD_singleton, Finset.card_empty, Finset.card_singleton]
    norm_num
  | T + 1, A, hA, hT => by
    let active : Finset (ZMod q) := Finset.univ.filter fun i : ZMod q ↦ (modQuot A q i).Nonempty
    have hactive_pos : 0 < active.card := by
      obtain ⟨x, hx⟩ := hA
      have hx_mem : (x - ((x : ZMod q).val : ℤ)) / (q : ℤ) ∈ modQuot A q (x : ZMod q) := by
        rw [mem_modQuot]
        have hmul : (q : ℤ) * ((x - ((x : ZMod q).val : ℤ)) / (q : ℤ)) =
            x - ((x : ZMod q).val : ℤ) :=
          Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff x (x : ZMod q)).mp rfl)
        rwa [show (q : ℤ) * ((x - ((x : ZMod q).val : ℤ)) / (q : ℤ)) +
            ((x : ZMod q).val : ℤ) = x by linarith]
      exact Finset.card_pos.mpr
        ⟨(x : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hx_mem⟩⟩⟩
    by_cases hactive_one : active.card = 1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hactive_one
      have hother : ∀ j : ZMod q, j ≠ i₀ → modQuot A q j = ∅ := fun j hj ↦ by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hne
        exact hj (Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      have hcard_eq : (modQuot A q i₀).card = A.card := by
        rw [← sum_card_modQuot A q, Finset.sum_eq_single i₀]
        · intro j _ hj
          rw [hother j hj, Finset.card_empty]
        · intro h
          exact absurd (Finset.mem_univ i₀) h
      have hne_i₀ : (modQuot A q i₀).Nonempty := Finset.card_pos.mp (hcard_eq ▸ hA.card_pos)
      have hD0 : pairSpreadD A q = 0 := by
        rw [pairSpreadD, Finset.sum_eq_single i₀]
        · rw [hcard_eq, sub_self]
        · intro j _ hj
          rw [hother j hj, Finset.card_empty, Nat.cast_zero, zero_pow (by decide)]
        · intro h
          exact absurd (Finset.mem_univ i₀) h
      have hsol_eq : (linearSol α β γ A).card = (linearSol α β γ (modQuot A q i₀)).card := by
        have hsub : linearSol α β γ A =
            (linearSol α β γ A).filter fun t ↦ (t.1 : ZMod q) = i₀ ∧ (t.2.1 : ZMod q) = i₀ := by
          ext ⟨X, Y, Z⟩
          simp only [Finset.mem_filter]
          refine ⟨fun ht ↦ ?_, fun h ↦ h.1⟩
          have ht' := ht
          simp only [linearSol, Finset.mem_filter, Finset.mem_product] at ht'
          have hmem : ∀ w ∈ A, (w : ZMod q) = i₀ := fun w hw ↦ by
            by_contra hne
            have hwq : (w - ((w : ZMod q).val : ℤ)) / (q : ℤ) ∈ modQuot A q (w : ZMod q) := by
              rw [mem_modQuot]
              have hmul : (q : ℤ) * ((w - ((w : ZMod q).val : ℤ)) / (q : ℤ)) =
                  w - ((w : ZMod q).val : ℤ) :=
                Int.mul_ediv_cancel' ((int_cast_zmod_eq_iff w (w : ZMod q)).mp rfl)
              rwa [show (q : ℤ) * ((w - ((w : ZMod q).val : ℤ)) / (q : ℤ)) +
                  ((w : ZMod q).val : ℤ) = w by linarith]
            exact Finset.notMem_empty _ (hother (w : ZMod q) hne ▸ hwq)
          exact ⟨ht, hmem X ht'.1.1, hmem Y ht'.1.2.1⟩
        rw [hsub, card_same_mod_eq hγα hβα hmu A i₀]
      have hih := linearSol_invariant_le hq hq1 hγα hβα hγβ_ne hαγ_ne hβα_ne
        hmu hℓu u hu_eq T (modQuot A q i₀) hne_i₀ (dvd_transfer_modQuot hT i₀)
      have hD_nn : 0 ≤ pairSpreadD (modQuot A q i₀) q := pairSpreadD_nonneg _ q
      rw [hsol_eq, hD0, mul_zero, add_zero, ← hcard_eq]
      linarith
    · have hactive_two : 2 ≤ active.card := by omega
      have hsplit := linearSol_split_le hγα hβα hγβ_ne hαγ_ne hβα_ne hmu hℓu u hu_eq A
      have hJ_le := node_residueJ_sum_le hq u A
      have hchild_each : ∀ i : ZMod q,
          ((linearSol α β γ (modQuot A q i)).card : ℝ) +
              (1 / 28 : ℝ) * pairSpreadD (modQuot A q i) q ≤
            (13 / 28 : ℝ) * (((modQuot A q i).card : ℝ) ^ 2 - ((modQuot A q i).card : ℝ)) +
              if i ∈ active then
                ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / 4) * (((modQuot A q i).card : ℝ) - 1)
              else 0 := fun i ↦ by
        split_ifs with hi
        · exact linearSol_invariant_le hq hq1 hγα hβα hγβ_ne hαγ_ne hβα_ne
            hmu hℓu u hu_eq T (modQuot A q i) (Finset.mem_filter.mp hi).2
            (dvd_transfer_modQuot hT i)
        · have hi_empty : modQuot A q i = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
              hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [hi_empty, linearSol_empty, Finset.card_empty, Nat.cast_zero]
          have hD0 : pairSpreadD ∅ q = 0 := by
            simp only [pairSpreadD, modQuot_empty, Finset.card_empty, Nat.cast_zero,
              zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, sub_zero]
          rw [hD0]
          norm_num
      have hsum_card : (∑ i : ZMod q, ((modQuot A q i).card : ℝ)) = (A.card : ℝ) := by
        exact_mod_cast sum_card_modQuot A q
      have hsum_active : (∑ i ∈ active, ((modQuot A q i).card : ℝ)) = (A.card : ℝ) := by
        rw [← hsum_card]
        refine Finset.sum_subset (Finset.subset_univ active) fun i _ hi ↦ ?_
        have hi_empty : modQuot A q i = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hi_empty, Finset.card_empty, Nat.cast_zero]
      have hchild_sum :
          ∑ i : ZMod q, ((linearSol α β γ (modQuot A q i)).card : ℝ) +
              (1 / 28 : ℝ) * ∑ i : ZMod q, pairSpreadD (modQuot A q i) q ≤
            (13 / 28 : ℝ) * ((∑ i : ZMod q, ((modQuot A q i).card : ℝ) ^ 2) - (A.card : ℝ)) +
              ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / 4) * ((A.card : ℝ) - (active.card : ℝ)) := by
        have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hchild_each i
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib, hsum_card,
          ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_active, Finset.sum_const, nsmul_eq_mul,
          mul_one] at hle
        exact hle
      have hK_nn : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 1) / 4 := by
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1.le
        have : 0 ≤ (q : ℝ) - 1 := by linarith
        positivity
      have hactive_real : (2 : ℝ) ≤ (active.card : ℝ) := by exact_mod_cast hactive_two
      have hK_lin :
          ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / 4) * ((A.card : ℝ) - (active.card : ℝ)) +
              (q : ℝ) ^ 2 * ((q : ℝ) - 1) / 4 ≤
            ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / 4) * ((A.card : ℝ) - 1) := by
        nlinarith
      have hD_comb :
          (13 / 28 : ℝ) * ((∑ i : ZMod q, ((modQuot A q i).card : ℝ) ^ 2) - (A.card : ℝ)) +
            (13 / 28 : ℝ) * pairSpreadD A q =
            (13 / 28 : ℝ) * ((A.card : ℝ) ^ 2 - (A.card : ℝ)) := by
        rw [pairSpreadD]
        ring
      linarith

/-- **Both-signs bound for a fixed odd prime divisor**: if `0 < a < b`, `Nat.Coprime a b`, and an
odd prime `p` divides `Δ ∈ {a, b, b - a}`, then with `q = p ^ padicValNat p Δ`, every nonempty
`A : Finset ℤ` satisfies
`copyCount a b A ≤ 13 / 28 * (|A|^2 - |A|) + (q^2 * (q - 1) / 4) * (|A| - 1)`. -/
theorem copyCount_le_thirteen_twentyEighths_of_odd_prime {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) {p Δ : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hΔ_mem : Δ = a ∨ Δ = b ∨ Δ = b - a) (hpΔ : p ∣ Δ) (A : Finset ℤ) (hA : A.Nonempty) :
    (copyCount a b A : ℝ) ≤
      (13 / 28 : ℝ) * ((A.card : ℝ) ^ 2 - (A.card : ℝ)) +
        (((p ^ padicValNat p Δ : ℕ) : ℝ) ^ 2 *
          (((p ^ padicValNat p Δ : ℕ) : ℝ) - 1) / 4) * ((A.card : ℝ) - 1) := by
  have hΔ_pos : 0 < Δ := by
    rcases hΔ_mem with rfl | rfl | rfl
    · exact ha
    · exact ha.trans hab
    · exact Nat.sub_pos_of_lt hab
  set k : ℕ := padicValNat p Δ
  set q : ℕ := p ^ k
  set ℓ : ℕ := Nat.divMaxPow Δ p
  have hqℓ : q * ℓ = Δ := by
    rw [mul_comm]
    exact Nat.divMaxPow_mul_pow_padicValNat p Δ
  have hℓ_ndvd : ¬ p ∣ ℓ := Nat.not_dvd_divMaxPow hp.one_lt hΔ_pos.ne'
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    have hq1 : q = 1 := by simp [q, hkz]
    have hℓ_eq : ℓ = Δ := by rw [← hqℓ, hq1, one_mul]
    exact hℓ_ndvd (hℓ_eq ▸ hpΔ)
  have hq_odd : Odd q := hp_odd.pow
  have hq1 : 1 < q := by
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
  have : NeZero q := ⟨by omega⟩
  have hℓ_pos : 0 < ℓ := by
    by_contra hℓ0
    have hℓz : ℓ = 0 := by omega
    rw [hℓz, mul_zero] at hqℓ
    omega
  obtain ⟨α, β, γ, hcc_eq, hγα_nat, hcase⟩ :=
    copyCount_eq_card_linearSol_cases ha hab hcop hΔ_mem A
  have hγα : γ - α = (q : ℤ) * (ℓ : ℤ) := by
    rw [hγα_nat, ← hqℓ, Nat.cast_mul]
  set m : ℤ := β - α
  have hm_ndvd : ¬ (p : ℤ) ∣ m := by
    intro hpm
    rcases hcase with ⟨hΔa, hm⟩ | ⟨hΔb, hm⟩ | ⟨hΔba, hm⟩
    · have hpa : p ∣ a := hΔa ▸ hpΔ
      have hpb : p ∣ b := Int.ofNat_dvd.mp (hm ▸ hpm)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    · have hpb : p ∣ b := hΔb ▸ hpΔ
      have hpa : p ∣ a := Int.ofNat_dvd.mp (hm ▸ hpm)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    · have hpba : p ∣ b - a := hΔba ▸ hpΔ
      have hpa : p ∣ a := Int.ofNat_dvd.mp (dvd_neg.mp (by rw [← hm]; exact hpm))
      have hpb : p ∣ b := by
        rw [← Nat.add_sub_cancel' hab.le]
        exact Nat.dvd_add hpa hpba
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0] at hm_ndvd
    exact hm_ndvd (dvd_zero _)
  have hγβ_ne : γ - β ≠ 0 := by
    rcases hcase with ⟨hΔa, hm⟩ | ⟨hΔb, hm⟩ | ⟨hΔba, hm⟩
    · have hγα' : γ - α = (a : ℤ) := by rw [hγα_nat, hΔa]
      have : γ - β = (a : ℤ) - (b : ℤ) := by linarith
      have : (a : ℤ) < (b : ℤ) := Nat.cast_lt.mpr hab
      omega
    · have hγα' : γ - α = (b : ℤ) := by rw [hγα_nat, hΔb]
      have : γ - β = (b : ℤ) - (a : ℤ) := by linarith
      have : (a : ℤ) < (b : ℤ) := Nat.cast_lt.mpr hab
      omega
    · have hγα' : γ - α = (b : ℤ) - (a : ℤ) := by rw [hγα_nat, hΔba, Int.ofNat_sub hab.le]
      have : γ - β = (b : ℤ) := by linarith
      have : (0 : ℤ) < (b : ℤ) := Nat.cast_pos.mpr (ha.trans hab)
      omega
  have hαγ_ne : α - γ ≠ 0 := by
    rw [show α - γ = -(γ - α) by ring, hγα]
    have hq_pos : (0 : ℤ) < (q : ℤ) := by positivity
    have hℓ_posZ : (0 : ℤ) < (ℓ : ℤ) := by positivity
    nlinarith
  have hℓu : IsUnit (ℓ : ZMod q) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk_pos).mpr hℓ_ndvd
  have hmu : IsUnit (m : ZMod q) := by
    have hm_abs_ndvd : ¬ p ∣ m.natAbs := fun hd ↦ hm_ndvd (Int.ofNat_dvd_left.mpr hd)
    have hunit_abs : IsUnit ((m.natAbs : ℕ) : ZMod q) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk_pos).mpr hm_abs_ndvd
    rcases le_total 0 m with hm_nn | hm_np
    · have heq : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_nn
      rwa [← heq, Int.cast_natCast]
    · have heq : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm_np
      rw [← neg_neg m, Int.cast_neg, IsUnit.neg_iff, ← heq, Int.cast_natCast]
      exact hunit_abs
  let u : (ZMod q)ˣ := hmu.unit * hℓu.unit⁻¹
  have hu_eq : (u : ZMod q) * (ℓ : ZMod q) = (m : ZMod q) := by
    dsimp only [u]
    rw [Units.val_mul, mul_assoc]
    nth_rw 2 [← hℓu.unit_spec]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, hmu.unit_spec]
  set T : ℕ := (span A).toNat + 1
  have hT : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ((q : ℤ) ^ T) ∣ (x - y) := by
    rintro x hx y hy hne ⟨c, hc⟩
    have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hc_ne : c ≠ 0 := fun h0 ↦ hdiff_ne (by rw [hc, h0, mul_zero])
    have hpow_le : q ^ T ≤ (x - y).natAbs := by
      have h1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc_ne
      have hmul : (x - y).natAbs = q ^ T * c.natAbs := by
        have h := congrArg Int.natAbs hc
        simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h
      calc
        q ^ T = q ^ T * 1 := (mul_one _).symm
        _ ≤ q ^ T * c.natAbs := Nat.mul_le_mul_left _ h1
        _ = (x - y).natAbs := hmul.symm
    have hspan_le : (x - y).natAbs ≤ (span A).toNat := by
      have h1 := sub_le_span hy hx
      have h2 := sub_le_span hx hy
      have h0 := span_nonneg A
      omega
    have hlt : (span A).toNat < q ^ T :=
      lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hq1)
    omega
  have hinv := linearSol_invariant_le hq_odd hq1 hγα rfl hγβ_ne hαγ_ne hm_ne
    hmu hℓu u hu_eq T A hA hT
  have hD_nn : 0 ≤ pairSpreadD A q := pairSpreadD_nonneg A q
  rw [hcc_eq]
  linarith

/-- Minimum penalty `q ^ 2 * (q - 1)` over all odd primes `p` dividing `a`, `b`, or `b - a`
(where `q = p ^ padicValNat p Δ`), returning `0` if no such odd prime exists. -/
noncomputable def minOddPrimePowPenalty (a b : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ p Δ : ℕ, p.Prime ∧ Odd p ∧ (Δ = a ∨ Δ = b ∨ Δ = b - a) ∧ p ∣ Δ ∧
    k = (p ^ padicValNat p Δ) ^ 2 * (p ^ padicValNat p Δ - 1) }

/-- Definitional unfolding of `minOddPrimePowPenalty`. -/
theorem minOddPrimePowPenalty_def (a b : ℕ) :
    minOddPrimePowPenalty a b =
      sInf { k : ℕ | ∃ p Δ : ℕ, p.Prime ∧ Odd p ∧ (Δ = a ∨ Δ = b ∨ Δ = b - a) ∧ p ∣ Δ ∧
        k = (p ^ padicValNat p Δ) ^ 2 * (p ^ padicValNat p Δ - 1) } := rfl

/-- Realization of `minOddPrimePowPenalty a b` by an odd prime `p` dividing `Δ ∈ {a, b, b - a}`
when `0 < a < b`, `Nat.Coprime a b`, and `{0, a, b} ≠ {0, 1, 2}`. -/
theorem exists_odd_prime_pow_penalty_eq {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) ≠ {0, 1, 2}) :
    ∃ p Δ : ℕ, p.Prime ∧ Odd p ∧ (Δ = a ∨ Δ = b ∨ Δ = b - a) ∧ p ∣ Δ ∧
      (p ^ padicValNat p Δ) ^ 2 * (p ^ padicValNat p Δ - 1) = minOddPrimePowPenalty a b := by
  obtain ⟨p, hp, hp_odd, hp_dvd⟩ := exists_odd_prime_dvd_diff ha hab hcop hne
  have hmem_ex : ∃ Δ : ℕ, (Δ = a ∨ Δ = b ∨ Δ = b - a) ∧ p ∣ Δ := by
    rcases hp_dvd with hd | hd | hd
    · exact ⟨a, Or.inl rfl, hd⟩
    · exact ⟨b, Or.inr (Or.inl rfl), hd⟩
    · exact ⟨b - a, Or.inr (Or.inr rfl), hd⟩
  obtain ⟨Δ₀, hΔ₀_mem, hpΔ₀⟩ := hmem_ex
  have hne_set :
      { k : ℕ | ∃ p Δ : ℕ, p.Prime ∧ Odd p ∧ (Δ = a ∨ Δ = b ∨ Δ = b - a) ∧ p ∣ Δ ∧
        k = (p ^ padicValNat p Δ) ^ 2 * (p ^ padicValNat p Δ - 1) }.Nonempty :=
    ⟨_, p, Δ₀, hp, hp_odd, hΔ₀_mem, hpΔ₀, rfl⟩
  obtain ⟨p', Δ', hp', hp'_odd, hΔ'_mem, hp'Δ', hmin⟩ := Nat.sInf_mem hne_set
  exact ⟨p', Δ', hp', hp'_odd, hΔ'_mem, hp'Δ', hmin.symm⟩

/-- Every valid odd prime power penalty for `(a, b)` is at least `minOddPrimePowPenalty a b`. -/
theorem minOddPrimePowPenalty_le {a b p Δ : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hΔ_mem : Δ = a ∨ Δ = b ∨ Δ = b - a) (hpΔ : p ∣ Δ) :
    minOddPrimePowPenalty a b ≤ (p ^ padicValNat p Δ) ^ 2 * (p ^ padicValNat p Δ - 1) := by
  rw [minOddPrimePowPenalty_def]
  exact Nat.sInf_le ⟨p, Δ, hp, hp_odd, hΔ_mem, hpΔ, rfl⟩

/-- **Both-signs bound with minimized odd prime-power penalty**: for `0 < a < b`,
`Nat.Coprime a b`, `{0, a, b} ≠ {0, 1, 2}`, and nonempty `A : Finset ℤ`,
`copyCount a b A ≤ 13 / 28 * (|A|^2 - |A|) + (minOddPrimePowPenalty a b / 4) * (|A| - 1)`. -/
theorem copyCount_le_thirteen_twentyEighths_min {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) ≠ {0, 1, 2})
    (A : Finset ℤ) (hA : A.Nonempty) :
    (copyCount a b A : ℝ) ≤
      (13 / 28 : ℝ) * ((A.card : ℝ) ^ 2 - (A.card : ℝ)) +
        ((minOddPrimePowPenalty a b : ℝ) / 4) * ((A.card : ℝ) - 1) := by
  obtain ⟨p, Δ, hp, hp_odd, hΔ_mem, hpΔ, hq_eq⟩ :=
    exists_odd_prime_pow_penalty_eq ha hab hcop hne
  have hbound := copyCount_le_thirteen_twentyEighths_of_odd_prime ha hab hcop
    hp hp_odd hΔ_mem hpΔ A hA
  have hq1 : 1 ≤ p ^ padicValNat p Δ := Nat.one_le_pow _ _ hp.pos
  have hcast : ((p ^ padicValNat p Δ : ℕ) : ℝ) ^ 2 * (((p ^ padicValNat p Δ : ℕ) : ℝ) - 1) =
      (minOddPrimePowPenalty a b : ℝ) := by
    rw [← hq_eq]
    push_cast [Nat.cast_sub hq1]
    rfl
  rwa [hcast] at hbound

/-- **Asymptotic both-signs density bound**: `copyDensity a b ≤ 13 / 28` for every coprime
three-point pattern `{0, a, b}` (`0 < a < b`) other than `{0, 1, 2}`. -/
theorem copyDensity_le_thirteen_twentyEighths {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) ≠ {0, 1, 2}) :
    copyDensity a b ≤ 13 / 28 := by
  refine copyDensity_le_of_quad_bound ha hab
    (c := 13 / 28) (L := (minOddPrimePowPenalty a b : ℝ) / 4) fun A hA ↦ ?_
  have h := copyCount_le_thirteen_twentyEighths_min ha hab hcop hne A hA
  have hcard : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hpen : (0 : ℝ) ≤ (minOddPrimePowPenalty a b : ℝ) / 4 := by positivity
  linarith

/-- For `0 < a < b`, `Nat.Coprime a b`, and `{0, a, b} ≠ {0, 1, 2}`,
`18 ≤ minOddPrimePowPenalty a b`. -/
theorem eighteen_le_minOddPrimePowPenalty {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) ≠ {0, 1, 2}) :
    18 ≤ minOddPrimePowPenalty a b := by
  obtain ⟨p, Δ, hp, hp_odd, hΔ_mem, hpΔ, hq_eq⟩ :=
    exists_odd_prime_pow_penalty_eq ha hab hcop hne
  have hΔ_pos : 0 < Δ := by
    rcases hΔ_mem with rfl | rfl | rfl
    · exact ha
    · exact ha.trans hab
    · exact Nat.sub_pos_of_lt hab
  have hk_pos : 0 < padicValNat p Δ := by
    by_contra hk0
    have hkz : padicValNat p Δ = 0 := by omega
    have hmul := Nat.divMaxPow_mul_pow_padicValNat p Δ
    rw [hkz, pow_zero, mul_one] at hmul
    rw [← hmul] at hpΔ
    exact Nat.not_dvd_divMaxPow hp.one_lt hΔ_pos.ne' hpΔ
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hp_odd with ⟨t, ht⟩
    omega
  have hq3 : 3 ≤ p ^ padicValNat p Δ :=
    hp3.trans (Nat.le_self_pow hk_pos.ne' p)
  rw [← hq_eq]
  have hsq : 9 ≤ (p ^ padicValNat p Δ) ^ 2 := by nlinarith
  have hsub : 2 ≤ p ^ padicValNat p Δ - 1 := by omega
  exact Nat.le_trans (by decide : 18 ≤ 9 * 2) (Nat.mul_le_mul hsq hsub)

/-- Concrete penalty evaluation for `{0, 1, 3}`: `minOddPrimePowPenalty 1 3 = 18`. -/
theorem minOddPrimePowPenalty_one_three : minOddPrimePowPenalty 1 3 = 18 := by
  refine le_antisymm ?_ ?_
  · have hle := minOddPrimePowPenalty_le (a := 1) (b := 3) (p := 3) (Δ := 3)
      Nat.prime_three (by decide) (Or.inr (Or.inl rfl)) dvd_rfl
    have hval : padicValNat 3 3 = 1 := by
      rw [Nat.padicValNat_def, Nat.multiplicity_self (by decide : 1 < 3)]
    rw [hval] at hle
    norm_num at hle
    exact hle
  · exact eighteen_le_minOddPrimePowPenalty (by decide) (by decide) (by decide) (by decide)

/-- General asymptotic density window `1 / b ≤ copyDensity a b ≤ 13 / 28` for every coprime
three-point pattern `{0, a, b}` (`0 < a < b`) other than `{0, 1, 2}`. -/
theorem one_div_le_copyDensity_le_thirteen_twentyEighths {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) ≠ {0, 1, 2}) :
    1 / (b : ℝ) ≤ copyDensity a b ∧ copyDensity a b ≤ 13 / 28 :=
  ⟨one_div_le_copyDensity ha hab, copyDensity_le_thirteen_twentyEighths ha hab hcop hne⟩

end RepeatedSplitting

end Papers.arxiv_2609_02308
