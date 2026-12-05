module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Csaba Sándor and Quan-Hui Yang,
"On the Monotonicity of Higher-Fold Representation Functions", arXiv:2606.28849,
https://arxiv.org/abs/2606.28849 (2026-06-27).
Original paper copyright © 2026 Csaba Sándor, Quan-Hui Yang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_2606_28849.Recurrences

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Fold and Three-Fold Representation Difference Bounds

This module establishes the sharp two-sided bounds for the two-fold and three-fold representation
difference sequences `betaSeq` and `alphaSeq` associated with `baseFourSet` in Sándor and Yang
(`arXiv:2606.28849`, Section 3):

1. **Two-fold difference bounds (`betaSeq`)**:
   exact evaluations at the extremal drop and rise indices `3 * 4 ^ t - 1` and `4 ^ t - 1`
   (`betaSeq_three_mul_four_pow_sub_one`, `betaSeq_four_pow_sub_one`) together with the global
   bounds `-1 ≤ betaSeq n ≤ 2` (`betaSeq_le_two`, `betaSeq_ge_neg_one`, `betaSeq_bounds`,
   `betaSeq_bounds_of_neg_one_le`).
2. **Exact finite verification on `[0, 319]`**:
   computable evaluators `cNatComp`, `betaNatComp`, and `alphaNatComp` matching `cSeq`, `betaSeq`,
   and `alphaSeq` on `ℕ`, establishing `1 ≤ alphaSeq n` for `n < 78` (`alphaSeq_pos_lt_78`,
   attaining `1` at `n = 2`) and `(n : ℤ) + 23 ≤ 5 * alphaSeq n` on `[78, 319]`
   (`alphaSeq_lower_initial`, attaining `5 * alphaSeq 82 - 82 - 20 = 3` at `n = 82`).
3. **Three-fold lower bound and strict positivity (`alphaSeq`)**:
   the inductive propagation theorem `alphaSeq_lower_propagate`, yielding
   `(n : ℤ) + 20 ≤ 5 * alphaSeq n` (`alphaSeq_ge_div_five_add_four_int`) and
   `(n : ℝ) / 5 + 4 ≤ (alphaSeq n : ℝ)` (`alphaSeq_ge_div_five_add_four`) for all `n ≥ 78`,
   as well as `0 < alphaSeq n` (`alphaSeq_pos`) and `1 ≤ alphaSeq n` (`one_le_alphaSeq`) for
   all `n : ℕ`.
4. **Three-fold linear upper bound (`alphaSeq`)**:
   `alphaSeq n ≤ 3 * (n : ℤ) + 2` for all `n : ℕ` (`alphaSeq_le_three_mul_add_two`).

## Main declarations

- `Papers.arxiv_2606_28849.betaSeq_three_mul_four_pow_sub_one`,
  `Papers.arxiv_2606_28849.betaSeq_four_pow_sub_one`,
  `Papers.arxiv_2606_28849.betaSeq_le_two`,
  `Papers.arxiv_2606_28849.betaSeq_ge_neg_one`,
  `Papers.arxiv_2606_28849.betaSeq_bounds`,
  `Papers.arxiv_2606_28849.betaSeq_bounds_of_neg_one_le`:
  special-index evaluations and two-sided bounds for `betaSeq`.
- `Papers.arxiv_2606_28849.alphaSeq_pos_lt_78`,
  `Papers.arxiv_2606_28849.alphaSeq_lower_initial`,
  `Papers.arxiv_2606_28849.alphaSeq_82`,
  `Papers.arxiv_2606_28849.alphaSeq_lower_initial_witness`:
  exact finite interval checks and minimum witnesses on `[0, 77]` and `[78, 319]`.
- `Papers.arxiv_2606_28849.alphaSeq_lower_propagate`,
  `Papers.arxiv_2606_28849.alphaSeq_ge_div_five_add_four_int`,
  `Papers.arxiv_2606_28849.alphaSeq_ge_div_five_add_four`,
  `Papers.arxiv_2606_28849.alphaSeq_pos`,
  `Papers.arxiv_2606_28849.one_le_alphaSeq`:
  linear lower bound and global strict positivity of `alphaSeq`.
- `Papers.arxiv_2606_28849.alphaSeq_le_three_mul_add_two`:
  linear upper bound `alphaSeq n ≤ 3 * (n : ℤ) + 2` for all `n : ℕ`.

## Source correspondence

Corresponds to Section 3 (lines 317–421) of
`CsabaYang-FinalVersion.tex` (`arXiv:2606.28849`):

- `\label{eq:beta-special}`: `betaSeq_three_mul_four_pow_sub_one`, `betaSeq_four_pow_sub_one`
- `\label{lem:beta-bound}`: `betaSeq_le_two`, `betaSeq_ge_neg_one`, `betaSeq_bounds`,
  `betaSeq_bounds_of_neg_one_le`
- `\label{lem:alpha-lower}`: `alphaSeq_pos_lt_78`, `alphaSeq_lower_initial`, `alphaSeq_82`,
  `alphaSeq_lower_initial_witness`, `alphaSeq_lower_propagate`,
  `alphaSeq_ge_div_five_add_four_int`, `alphaSeq_ge_div_five_add_four`,
  `alphaSeq_pos`, `one_le_alphaSeq`
- `\label{lem:alpha-upper}`: `alphaSeq_le_three_mul_add_two`
-/

@[expose] public section

namespace Papers.arxiv_2606_28849

/-! ### 1. Two-fold difference bounds (`betaSeq`) -/

/-- Exact evaluation `betaSeq (3 * 4 ^ t - 1) = -1` for every `t : ℕ`. -/
theorem betaSeq_three_mul_four_pow_sub_one : ∀ t : ℕ, betaSeq (3 * 4 ^ t - 1) = -1 := by
  intro t
  induction t with
  | zero =>
    norm_num
  | succ k ih =>
    set m : ℕ := 3 * 4 ^ k - 1
    have hp : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    have hm_cast : (m : ℤ) = 3 * (4 : ℤ) ^ k - 1 := by
      dsimp only [m]
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have hstep : 3 * (4 : ℤ) ^ (k + 1) - 1 = 4 * (m : ℤ) + 3 := by
      rw [hm_cast, pow_succ']
      ring
    rw [hstep, betaSeq_four_mul_add_three m, hm_cast, ih]

/-- Exact evaluation `betaSeq (4 ^ t - 1) = 1` for every `t ≥ 1`. -/
theorem betaSeq_four_pow_sub_one : ∀ t : ℕ, 1 ≤ t → betaSeq (4 ^ t - 1) = 1 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    norm_num
  | succ k hk ih =>
    set m : ℕ := 4 ^ k - 1
    have hp : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    have hm_cast : (m : ℤ) = (4 : ℤ) ^ k - 1 := by
      dsimp only [m]
      rw [Nat.cast_sub hp]
      push_cast
      rfl
    have hstep : (4 : ℤ) ^ (k + 1) - 1 = 4 * (m : ℤ) + 3 := by
      rw [hm_cast, pow_succ']
      ring
    rw [hstep, betaSeq_four_mul_add_three m, hm_cast, ih]

/-- Upper bound `betaSeq n ≤ 2` for every `n : ℕ`. -/
theorem betaSeq_le_two : ∀ n : ℕ, betaSeq n ≤ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    set N := n / 4
    set s := n % 4
    have hs : s < 4 := Nat.mod_lt n (by decide)
    have hn_eq : (n : ℤ) = 4 * (N : ℤ) + (s : ℤ) := by omega
    have hprev : betaSeq ((N : ℤ) - 1) ≤ 2 := by
      by_cases hN : N = 0
      · simp [hN]
      · have hlt : N - 1 < n := by omega
        have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
        simpa [hcast] using ih (N - 1) hlt
    rw [hn_eq]
    interval_cases s
    · rw [Nat.cast_zero, add_zero, betaSeq_four_mul N]
      exact hprev
    · rw [Nat.cast_one, betaSeq_four_mul_add_one N]
      by_cases hN1 : N = 1
      · rw [hN1]
        simp
      · simp [hN1, hprev]
    · rw [Nat.cast_ofNat, betaSeq_four_mul_add_two N]
      by_cases hN0 : N = 0
      · rw [hN0]
        simp [cSeq_of_neg]
      · have hd : (0 : ℤ) ≤ if N = 1 then 1 else 0 := by split_ifs <;> omega
        by_cases hle : cSeq N - cSeq (N - 1) ≥ 0
        · linarith
        · have hcN := cSeq_eq_one_or_zero N
          have hcP := cSeq_eq_one_or_zero ((N : ℤ) - 1)
          have hdrop_prev : cSeq (N - 1) = 1 := by omega
          have hdrop_cur : cSeq N = 0 := by omega
          obtain ⟨t, ht⟩ := cSeq_drop_eq_three_mul_pow (by omega) hdrop_prev hdrop_cur
          have hbeta : betaSeq ((N : ℤ) - 1) = -1 := by
            rw [ht]
            push_cast
            exact betaSeq_three_mul_four_pow_sub_one t
          linarith
    · rw [Nat.cast_ofNat, betaSeq_four_mul_add_three N]
      exact ih N (by omega)

/-- Lower bound `-1 ≤ betaSeq n` for every `n : ℕ`. -/
theorem betaSeq_ge_neg_one : ∀ n : ℕ, -1 ≤ betaSeq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    set N := n / 4
    set s := n % 4
    have hs : s < 4 := Nat.mod_lt n (by decide)
    have hn_eq : (n : ℤ) = 4 * (N : ℤ) + (s : ℤ) := by omega
    have hprev : -1 ≤ betaSeq ((N : ℤ) - 1) := by
      by_cases hN : N = 0
      · simp [hN]
      · have hlt : N - 1 < n := by omega
        have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
        simpa [hcast] using ih (N - 1) hlt
    rw [hn_eq]
    interval_cases s
    · rw [Nat.cast_zero, add_zero, betaSeq_four_mul N]
      exact hprev
    · rw [Nat.cast_one, betaSeq_four_mul_add_one N]
      have hd : (0 : ℤ) ≤ if N = 1 then 1 else 0 := by split_ifs <;> omega
      linarith
    · rw [Nat.cast_ofNat, betaSeq_four_mul_add_two N]
      by_cases hN0 : N = 0
      · rw [hN0]
        simp [cSeq_of_neg]
      · by_cases hN1 : N = 1
        · rw [hN1]
          simp
        · have hd0 : (if N = 1 then (1 : ℤ) else 0) = 0 := ite_eq_right hN1
          rw [hd0, sub_zero]
          by_cases hle : cSeq (N - 1) - cSeq N ≥ 0
          · linarith
          · have hcN := cSeq_eq_one_or_zero N
            have hcP := cSeq_eq_one_or_zero ((N : ℤ) - 1)
            have hrise_prev : cSeq (N - 1) = 0 := by omega
            have hrise_cur : cSeq N = 1 := by omega
            obtain ⟨t, ht1, ht⟩ := cSeq_rise_eq_pow (by omega) hrise_prev hrise_cur
            have hbeta : betaSeq ((N : ℤ) - 1) = 1 := by
              rw [ht]
              push_cast
              exact betaSeq_four_pow_sub_one t ht1
            linarith
    · rw [Nat.cast_ofNat, betaSeq_four_mul_add_three N]
      exact ih N (by omega)

/-- Two-sided bound `-1 ≤ betaSeq n ∧ betaSeq n ≤ 2` for every `n : ℕ`. -/
theorem betaSeq_bounds : ∀ n : ℕ, -1 ≤ betaSeq n ∧ betaSeq n ≤ 2 := fun n ↦
  ⟨betaSeq_ge_neg_one n, betaSeq_le_two n⟩

/-- Two-sided bound `-1 ≤ betaSeq j ∧ betaSeq j ≤ 2` for every `j : ℤ` with `-1 ≤ j`. -/
theorem betaSeq_bounds_of_neg_one_le : ∀ j : ℤ, -1 ≤ j → -1 ≤ betaSeq j ∧ betaSeq j ≤ 2 := by
  intro j hj
  cases j with
  | ofNat n =>
    exact betaSeq_bounds n
  | negSucc k =>
    have hk : k = 0 := by omega
    subst hk
    change -1 ≤ betaSeq (-1) ∧ betaSeq (-1) ≤ 2
    simp

/-! ### 2. Computable evaluators and finite verification on `[0, 319]` -/

@[inline]
private def cNatAux : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, n + 1 =>
    let q := (n + 1) / 4
    let r := (n + 1) % 4
    cNatAux k q - if r = 3 ∧ q = 0 then 1 else 0

private def cNatComp (n : ℕ) : ℤ := cNatAux n n

private lemma cNatAux_eq {k n : ℕ} (hkn : n ≤ k) : cNatAux k n = cSeq n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    simp [cNatAux]
  | succ k ih =>
    cases n with
    | zero =>
      simp [cNatAux]
    | succ m =>
      set q := (m + 1) / 4
      set r := (m + 1) % 4
      have hr : r < 4 := Nat.mod_lt (m + 1) (by decide)
      have hdiv : m + 1 = 4 * q + r := (Nat.div_add_mod (m + 1) 4).symm
      have hq_le : q ≤ k := by omega
      have hq_eq : cNatAux k q = cSeq q := ih hq_le
      rw [cNatAux]
      change cNatAux k q - (if r = 3 ∧ q = 0 then 1 else 0) = cSeq ((m + 1 : ℕ) : ℤ)
      rw [hq_eq]
      interval_cases r
      · simp only [show (0 = 3) = False by decide, false_and, ↓reduceIte, sub_zero]
        rw [show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) by omega, cSeq_four_mul q]
      · simp only [show (1 = 3) = False by decide, false_and, ↓reduceIte, sub_zero]
        rw [show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) + 1 by omega, cSeq_four_mul_add_one q]
      · simp only [show (2 = 3) = False by decide, false_and, ↓reduceIte, sub_zero]
        rw [show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) + 2 by omega, cSeq_four_mul_add_two q]
      · simp only [true_and]
        rw [show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) + 3 by omega, cSeq_four_mul_add_three q]

private lemma cNatComp_eq : ∀ n : ℕ, cNatComp n = cSeq n := fun n ↦
  cNatAux_eq (k := n) (n := n) le_rfl

private def cIntComp : ℤ → ℤ
  | Int.ofNat n => cNatComp n
  | Int.negSucc _ => 0

private lemma cIntComp_eq (j : ℤ) : cIntComp j = cSeq j := by
  cases j with
  | ofNat n => exact cNatComp_eq n
  | negSucc k =>
    rw [cIntComp, cSeq_of_neg (Int.negSucc_lt_zero k)]

private def betaNatAux : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, n + 1 =>
    let q := (n + 1) / 4
    let r := (n + 1) % 4
    let bPrev := if q = 0 then 1 else betaNatAux k (q - 1)
    if r = 0 then bPrev
    else if r = 1 then bPrev + if q = 1 then 1 else 0
    else if r = 2 then
      bPrev - 2 * cNatComp q + 2 * cIntComp ((q : ℤ) - 1) - if q = 1 then 1 else 0
    else betaNatAux k q

private def betaNatComp (n : ℕ) : ℤ := betaNatAux n n

private lemma betaNatAux_eq {k n : ℕ} (hkn : n ≤ k) : betaNatAux k n = betaSeq n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    simp [betaNatAux]
  | succ k ih =>
    cases n with
    | zero =>
      simp [betaNatAux]
    | succ m =>
      set q := (m + 1) / 4
      set r := (m + 1) % 4
      have hr : r < 4 := Nat.mod_lt (m + 1) (by decide)
      have hdiv : m + 1 = 4 * q + r := (Nat.div_add_mod (m + 1) 4).symm
      have hbPrev :
          (if q = 0 then (1 : ℤ) else betaNatAux k (q - 1)) = betaSeq ((q : ℤ) - 1) := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · rw [ite_eq_right hq0, ih (by omega), show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega]
      rw [betaNatAux]
      change (if r = 0 then _ else if r = 1 then _ else if r = 2 then _ else betaNatAux k q) =
        betaSeq ((m + 1 : ℕ) : ℤ)
      interval_cases r
      · simp only [↓reduceIte]
        rw [hbPrev, show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) by omega, betaSeq_four_mul q]
      · simp only [show (1 = 0) = False by decide, ↓reduceIte]
        rw [hbPrev, show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) + 1 by omega, betaSeq_four_mul_add_one q]
      · simp only [show (2 = 0) = False by decide, show (2 = 1) = False by decide, ↓reduceIte]
        rw [hbPrev, cNatComp_eq q, cIntComp_eq,
          show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) + 2 by omega, betaSeq_four_mul_add_two q]
      · simp only [show (3 = 0) = False by decide, show (3 = 1) = False by decide,
          show (3 = 2) = False by decide, ↓reduceIte]
        rw [ih (by omega), show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) + 3 by omega,
          betaSeq_four_mul_add_three q]

private lemma betaNatComp_eq : ∀ n : ℕ, betaNatComp n = betaSeq n := fun n ↦
  betaNatAux_eq (k := n) (n := n) le_rfl

private def betaIntComp : ℤ → ℤ
  | Int.ofNat n => betaNatComp n
  | Int.negSucc 0 => 1
  | Int.negSucc (_ + 1) => 0

private lemma betaIntComp_eq (j : ℤ) : betaIntComp j = betaSeq j := by
  cases j with
  | ofNat n => exact betaNatComp_eq n
  | negSucc k =>
    cases k with
    | zero => exact betaSeq_neg_one.symm
    | succ m =>
      cases m with
      | zero => exact betaSeq_neg_two.symm
      | succ l =>
        have hl : Int.negSucc (l + 2) < -2 := by omega
        rw [betaIntComp, betaSeq_of_lt_neg_two hl]

private def alphaNatAux : ℕ → ℕ → ℤ
  | _, 0 => 2
  | 0, _ + 1 => 0
  | k + 1, n + 1 =>
    let q := (n + 1) / 4
    let r := (n + 1) % 4
    let aPrev1 := if q = 0 then 1 else alphaNatAux k (q - 1)
    let aPrev2 := if q = 0 then 0 else if q = 1 then 1 else alphaNatAux k (q - 2)
    if r = 0 then
      2 * aPrev2 + 2 * aPrev1 - 3 * betaIntComp ((q : ℤ) - 2) - if q = 2 then 1 else 0
    else if r = 1 then
      3 * aPrev1 + aPrev2 - 3 * betaIntComp ((q : ℤ) - 2) +
        3 * (cIntComp ((q : ℤ) - 1) - cIntComp ((q : ℤ) - 2)) + if q = 2 then 1 else 0
    else if r = 2 then
      4 * aPrev1 - 3 * betaIntComp ((q : ℤ) - 1)
    else
      alphaNatAux k q + 3 * aPrev1 - 3 * betaIntComp ((q : ℤ) - 1)

private def alphaNatComp (n : ℕ) : ℤ := alphaNatAux n n

private lemma alphaNatAux_eq {k n : ℕ} (hkn : n ≤ k) : alphaNatAux k n = alphaSeq n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    simp [alphaNatAux]
  | succ k ih =>
    cases n with
    | zero =>
      simp [alphaNatAux]
    | succ m =>
      set q := (m + 1) / 4
      set r := (m + 1) % 4
      have hr : r < 4 := Nat.mod_lt (m + 1) (by decide)
      have hdiv : m + 1 = 4 * q + r := (Nat.div_add_mod (m + 1) 4).symm
      have haPrev1 :
          (if q = 0 then (1 : ℤ) else alphaNatAux k (q - 1)) = alphaSeq ((q : ℤ) - 1) := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · rw [ite_eq_right hq0, ih (by omega), show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega]
      have haPrev2 :
          (if q = 0 then (0 : ℤ) else if q = 1 then 1 else alphaNatAux k (q - 2)) =
            alphaSeq ((q : ℤ) - 2) := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · by_cases hq1 : q = 1
          · simp [hq1]
          · rw [ite_eq_right hq0, ite_eq_right hq1, ih (by omega),
              show ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 by omega]
      rw [alphaNatAux]
      change (if r = 0 then _ else if r = 1 then _ else if r = 2 then _ else _) =
        alphaSeq ((m + 1 : ℕ) : ℤ)
      interval_cases r
      · simp only [↓reduceIte]
        rw [haPrev1, haPrev2, betaIntComp_eq,
          show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) by omega, alphaSeq_four_mul q]
      · simp only [show (1 = 0) = False by decide, ↓reduceIte]
        rw [haPrev1, haPrev2, betaIntComp_eq, cIntComp_eq, cIntComp_eq,
          show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) + 1 by omega, alphaSeq_four_mul_add_one q]
      · simp only [show (2 = 0) = False by decide, show (2 = 1) = False by decide, ↓reduceIte]
        rw [haPrev1, betaIntComp_eq,
          show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) + 2 by omega, alphaSeq_four_mul_add_two q]
      · simp only [show (3 = 0) = False by decide, show (3 = 1) = False by decide,
          show (3 = 2) = False by decide, ↓reduceIte]
        rw [ih (by omega), haPrev1, betaIntComp_eq,
          show ((m + 1 : ℕ) : ℤ) = 4 * (q : ℤ) + 3 by omega, alphaSeq_four_mul_add_three q]

private lemma alphaNatComp_eq : ∀ n : ℕ, alphaNatComp n = alphaSeq n := fun n ↦
  alphaNatAux_eq (k := n) (n := n) le_rfl

private lemma alphaNatComp_pos_lt_78 :
    ∀ n ∈ Finset.Ico (0 : ℕ) 78, 1 ≤ alphaNatComp n := by
  decide

private lemma alphaNatComp_lower_chunk1 :
    ∀ n ∈ Finset.Icc (78 : ℕ) 159, (n : ℤ) + 23 ≤ 5 * alphaNatComp n := by
  decide

private lemma alphaNatComp_lower_chunk2 :
    ∀ n ∈ Finset.Icc (160 : ℕ) 239, (n : ℤ) + 23 ≤ 5 * alphaNatComp n := by
  decide

private lemma alphaNatComp_lower_chunk3 :
    ∀ n ∈ Finset.Icc (240 : ℕ) 319, (n : ℤ) + 23 ≤ 5 * alphaNatComp n := by
  decide

/-- Lower bound `1 ≤ alphaSeq n` for every `n : ℕ` with `n < 78`. -/
theorem alphaSeq_pos_lt_78 : ∀ n : ℕ, n < 78 → 1 ≤ alphaSeq n := by
  intro n hn
  rw [← alphaNatComp_eq n]
  exact alphaNatComp_pos_lt_78 n (Finset.mem_Ico.mpr ⟨Nat.zero_le n, hn⟩)

/-- Exact initial lower bound `(n : ℤ) + 23 ≤ 5 * alphaSeq n` for `78 ≤ n ≤ 319`. -/
theorem alphaSeq_lower_initial :
    ∀ n : ℕ, 78 ≤ n → n ≤ 319 → (n : ℤ) + 23 ≤ 5 * alphaSeq n := by
  intro n h1 h2
  rw [← alphaNatComp_eq n]
  rcases le_or_gt n 159 with h159 | h160
  · exact alphaNatComp_lower_chunk1 n (Finset.mem_Icc.mpr ⟨h1, h159⟩)
  · rcases le_or_gt n 239 with h239 | h240
    · exact alphaNatComp_lower_chunk2 n (Finset.mem_Icc.mpr ⟨h160, h239⟩)
    · exact alphaNatComp_lower_chunk3 n (Finset.mem_Icc.mpr ⟨h240, h2⟩)

/-- Exact value `alphaSeq 82 = 21`. -/
theorem alphaSeq_82 : alphaSeq 82 = 21 := by
  change alphaSeq ((82 : ℕ) : ℤ) = 21
  rw [← alphaNatComp_eq 82]
  decide

/-- Exact evaluation `5 * alphaSeq 82 - 82 - 20 = 3`. -/
theorem alphaSeq_lower_initial_witness : 5 * alphaSeq 82 - 82 - 20 = 3 := by
  rw [alphaSeq_82]
  decide

/-! ### 3. Three-fold linear lower bound and strict positivity (`alphaSeq`) -/

/-- Inductive propagation of `(n : ℤ) + 20 ≤ 5 * alphaSeq n` from `[N₀ - 2, 4 * N₀)` to all
`n ≥ N₀ - 2` whenever `6 ≤ N₀`. -/
theorem alphaSeq_lower_propagate :
    ∀ {N₀ : ℕ}, 6 ≤ N₀ →
      (∀ n : ℕ, N₀ - 2 ≤ n → n < 4 * N₀ → (n : ℤ) + 20 ≤ 5 * alphaSeq n) →
      ∀ n : ℕ, N₀ - 2 ≤ n → (n : ℤ) + 20 ≤ 5 * alphaSeq n := by
  intro N₀ hN₀ hinit n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < 4 * N₀
    · exact hinit n hn hlt
    · set N := n / 4
      set s := n % 4
      have hs : s < 4 := Nat.mod_lt n (by decide)
      have hN_ge : 6 ≤ N := by omega
      have hN2_ge : N₀ - 2 ≤ N - 2 := by omega
      have hN1_ge : N₀ - 2 ≤ N - 1 := by omega
      have hN0_ge : N₀ - 2 ≤ N := by omega
      have ih2 : (N : ℤ) - 2 + 20 ≤ 5 * alphaSeq ((N : ℤ) - 2) := by
        have hcast : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by omega
        simpa [hcast] using ih (N - 2) (by omega) hN2_ge
      have ih1 : (N : ℤ) - 1 + 20 ≤ 5 * alphaSeq ((N : ℤ) - 1) := by
        have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
        simpa [hcast] using ih (N - 1) (by omega) hN1_ge
      have ih0 : (N : ℤ) + 20 ≤ 5 * alphaSeq N := ih N (by omega) hN0_ge
      have hb2 : betaSeq ((N : ℤ) - 2) ≤ 2 :=
        (betaSeq_bounds_of_neg_one_le ((N : ℤ) - 2) (by omega)).2
      have hb1 : betaSeq ((N : ℤ) - 1) ≤ 2 :=
        (betaSeq_bounds_of_neg_one_le ((N : ℤ) - 1) (by omega)).2
      have hc : -1 ≤ cSeq ((N : ℤ) - 1) - cSeq ((N : ℤ) - 2) :=
        (cSeq_sub_cSeq_bounds _ _).1
      have hN2_ne : N ≠ 2 := by omega
      have hn_eq : (n : ℤ) = 4 * (N : ℤ) + (s : ℤ) := by omega
      rw [hn_eq]
      interval_cases s
      · rw [Nat.cast_zero, add_zero, alphaSeq_four_mul N, ite_eq_right hN2_ne]
        linarith
      · rw [Nat.cast_one, alphaSeq_four_mul_add_one N, ite_eq_right hN2_ne]
        linarith
      · rw [Nat.cast_ofNat, alphaSeq_four_mul_add_two N]
        linarith
      · rw [Nat.cast_ofNat, alphaSeq_four_mul_add_three N]
        linarith

/-- Integer linear lower bound `(n : ℤ) + 20 ≤ 5 * alphaSeq n` for all `n ≥ 78`. -/
theorem alphaSeq_ge_div_five_add_four_int :
    ∀ n : ℕ, 78 ≤ n → (n : ℤ) + 20 ≤ 5 * alphaSeq n := by
  refine alphaSeq_lower_propagate (N₀ := 80) (by decide) fun n hn1 hn2 ↦ ?_
  have h := alphaSeq_lower_initial n hn1 (by omega)
  linarith

/-- Real linear lower bound `(n : ℝ) / 5 + 4 ≤ (alphaSeq n : ℝ)` for all `n ≥ 78`. -/
theorem alphaSeq_ge_div_five_add_four :
    ∀ n : ℕ, 78 ≤ n → (n : ℝ) / 5 + 4 ≤ (alphaSeq n : ℝ) := by
  intro n hn
  have h : (n : ℝ) + 20 ≤ 5 * (alphaSeq n : ℝ) := by
    exact_mod_cast alphaSeq_ge_div_five_add_four_int n hn
  linarith

/-- Global lower bound `1 ≤ alphaSeq n` for every `n : ℕ`. -/
theorem one_le_alphaSeq : ∀ n : ℕ, 1 ≤ alphaSeq n := by
  intro n
  rcases lt_or_ge n 78 with hlt | hge
  · exact alphaSeq_pos_lt_78 n hlt
  · have h := alphaSeq_ge_div_five_add_four_int n hge
    omega

/-- Global strict positivity `0 < alphaSeq n` for every `n : ℕ`. -/
theorem alphaSeq_pos : ∀ n : ℕ, 0 < alphaSeq n := fun n ↦
  lt_of_lt_of_le (by decide) (one_le_alphaSeq n)

/-! ### 4. Three-fold linear upper bound (`alphaSeq`) -/

/-- Linear upper bound `alphaSeq n ≤ 3 * (n : ℤ) + 2` for every `n : ℕ`. -/
theorem alphaSeq_le_three_mul_add_two : ∀ n : ℕ, alphaSeq n ≤ 3 * (n : ℤ) + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 8
    · interval_cases n <;> simp
    · set N := n / 4
      set s := n % 4
      have hs : s < 4 := Nat.mod_lt n (by decide)
      have hN2 : 2 ≤ N := by omega
      have ih2 : alphaSeq ((N : ℤ) - 2) ≤ 3 * ((N : ℤ) - 2) + 2 := by
        have hcast : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by omega
        simpa [hcast] using ih (N - 2) (by omega)
      have ih1 : alphaSeq ((N : ℤ) - 1) ≤ 3 * ((N : ℤ) - 1) + 2 := by
        have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
        simpa [hcast] using ih (N - 1) (by omega)
      have ih0 : alphaSeq N ≤ 3 * (N : ℤ) + 2 := ih N (by omega)
      have hb2 : -1 ≤ betaSeq ((N : ℤ) - 2) :=
        (betaSeq_bounds_of_neg_one_le ((N : ℤ) - 2) (by omega)).1
      have hb1 : -1 ≤ betaSeq ((N : ℤ) - 1) :=
        (betaSeq_bounds_of_neg_one_le ((N : ℤ) - 1) (by omega)).1
      have hc : cSeq ((N : ℤ) - 1) - cSeq ((N : ℤ) - 2) ≤ 1 :=
        (cSeq_sub_cSeq_bounds _ _).2
      have hd0 : (0 : ℤ) ≤ if N = 2 then 1 else 0 := by split_ifs <;> omega
      have hd1 : (if N = 2 then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> omega
      have hn_eq : (n : ℤ) = 4 * (N : ℤ) + (s : ℤ) := by omega
      rw [hn_eq]
      interval_cases s
      · rw [Nat.cast_zero, add_zero, alphaSeq_four_mul N]
        linarith
      · rw [Nat.cast_one, alphaSeq_four_mul_add_one N]
        linarith
      · rw [Nat.cast_ofNat, alphaSeq_four_mul_add_two N]
        linarith
      · rw [Nat.cast_ofNat, alphaSeq_four_mul_add_three N]
        linarith

end Papers.arxiv_2606_28849
