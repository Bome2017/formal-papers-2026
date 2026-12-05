module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Multiple
   harmonic star sums involving central binomial coefficients as weights", arXiv:2610.35021
   (v1), https://arxiv.org/abs/2610.35021. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2610_35021.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Combinatorial Identities for Central Binomial Weights (`arXiv:2610.35021v1`)

Formalizes the finite combinatorial identities and infinite series identities from Section 2 of
Karl Dilcher and Christophe Vignat, *Multiple harmonic star sums involving central binomial
coefficients as weights* (`arXiv:2610.35021v1`, `harmonic4.tex`),
completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_35021.centralBinom_pred_nat`,
  `Papers.arxiv_2610_35021.centralBinom_pred_div`: central binomial predecessor recurrence.
- `Papers.arxiv_2610_35021.eq_2_11_literal_false`,
  `Papers.arxiv_2610_35021.choose_two_mul_pred_eq`: refutation of the literal printed binomial
  recurrence and its sharp repair.
- `Papers.arxiv_2610_35021.lemma_2_4_step`, `Papers.arxiv_2610_35021.lemma_2_4`,
  `Papers.arxiv_2610_35021.eq_2_12`: weighted odd-binomial telescoping identity and its
  induction-step split.
- `Papers.arxiv_2610_35021.lemma_2_3`, `Papers.arxiv_2610_35021.eq_2_8`,
  `Papers.arxiv_2610_35021.eq_2_6`, `Papers.arxiv_2610_35021.eq_2_7`: finite and infinite
  central binomial identities deduced via Gosper telescoping and double summation.
- `Papers.arxiv_2610_35021.lemma_2_2`, `Papers.arxiv_2610_35021.lemma_2_1`: reciprocal
  central binomial identities.

## Source correspondence

- Lemma 2.1, `\eqref{2.1}` (`harmonic4.tex:170-176`): `lemma_2_1`.
- Lemma 2.2, `\eqref{2.4}` (`harmonic4.tex:201-207`): `lemma_2_2`.
- Lemma 2.3, `\eqref{2.5}` (`harmonic4.tex:215-221`): `lemma_2_3`.
- Equations `\eqref{2.6}`, `\eqref{2.7}`, `\eqref{2.8}` (`harmonic4.tex:225-242`):
  `eq_2_6`, `eq_2_7`, `eq_2_8`.
- Equation `\eqref{2.9}` (`harmonic4.tex:244-246`): `centralBinom_pred_nat`,
  `centralBinom_pred_div`.
- Lemma 2.4, `\eqref{2.10}`, `\eqref{2.12}` (`harmonic4.tex:251-287`): `lemma_2_4`,
  `lemma_2_4_step`, `eq_2_12`.

## Formalization notes

- Equation `\eqref{2.11}` (`harmonic4.tex:264-265`) literally prints `(n - \ell)` in the
  numerator instead of `(n + \ell)`. This is false at `n = 1, l = 1` (`eq_2_11_literal_false`)
  and is repaired in `choose_two_mul_pred_eq` with `(n + l)`, matching line 282 of
  `harmonic4.tex`, where the authors themselves use `4(n - \ell + 1)(n + \ell)`.
-/

public section

namespace Papers.arxiv_2610_35021

open Filter Finset
open scoped Topology

section CentralBinomRecurrence

/-- Central binomial predecessor recurrence in `ℕ`:
`2 * (2 * k - 1) * Nat.centralBinom (k - 1) = k * Nat.centralBinom k` for `1 ≤ k`. -/
theorem centralBinom_pred_nat {k : ℕ} (hk : 1 ≤ k) :
    2 * (2 * k - 1) * Nat.centralBinom (k - 1) = k * Nat.centralBinom k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using
    (Nat.succ_mul_centralBinom_succ m).symm

/-- Central binomial predecessor recurrence in `ℝ`:
`Nat.centralBinom (k - 1) = Nat.centralBinom k * k / (2 * (2 * k - 1))` for `1 ≤ k`. -/
theorem centralBinom_pred_div {k : ℕ} (hk : 1 ≤ k) :
    (Nat.centralBinom (k - 1) : ℝ) =
      (Nat.centralBinom k : ℝ) * (k : ℝ) / (2 * (2 * (k : ℝ) - 1)) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hden : 2 * (2 * (k : ℝ) - 1) ≠ 0 := by linarith
  have hnat : ((2 * (2 * k - 1) * Nat.centralBinom (k - 1) : ℕ) : ℝ) =
      ((k * Nat.centralBinom k : ℕ) : ℝ) :=
    congrArg Nat.cast (centralBinom_pred_nat hk)
  have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast at hnat
  rw [hsub] at hnat
  exact (eq_div_iff hden).mpr (by linarith)

end CentralBinomRecurrence

section BinomialRowRecurrence

/-- Counterexample showing that the literal binomial recurrence with `(n - l)` in the numerator
fails even for `1 ≤ l ≤ n` (witnessed at `n = 1, l = 1`, where `1 ≠ 0`). -/
theorem eq_2_11_literal_false :
    ¬ ∀ n l : ℕ, 1 ≤ l → l ≤ n →
      ((2 * n - 1).choose (n - l) : ℝ) =
        ((2 * n + 1).choose (n + 1 - l) : ℝ) *
          (((n : ℝ) - (l : ℝ) + 1) * ((n : ℝ) - (l : ℝ))) /
          (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) := by
  intro h
  have h11 := h 1 1 le_rfl le_rfl
  norm_num at h11

private lemma choose_two_mul_pred_nat {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    2 * n * (2 * n + 1) * (2 * n - 1).choose (n - l) =
      (2 * n + 1).choose (n + 1 - l) * (n - l + 1) * (n + l) := by
  have hn : 1 ≤ n := hl.trans hln
  have h1 : (2 * n + 1) * (2 * n).choose (n - l) =
      (2 * n + 1).choose (n + 1 - l) * (n - l + 1) := by
    rw [show n + 1 - l = (n - l) + 1 by omega]
    exact Nat.add_one_mul_choose_eq (2 * n) (n - l)
  have h2 : (2 * n - 1).choose (n - l) * (2 * n) = (2 * n).choose (n - l) * (n + l) := by
    have hmul := Nat.choose_mul_succ_eq (2 * n - 1) (n - l)
    rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - (n - l) = n + l by omega] at hmul
    exact hmul
  calc
    2 * n * (2 * n + 1) * (2 * n - 1).choose (n - l)
        = (2 * n + 1) * ((2 * n - 1).choose (n - l) * (2 * n)) := by ring
    _ = (2 * n + 1) * ((2 * n).choose (n - l) * (n + l)) := by rw [h2]
    _ = ((2 * n + 1) * (2 * n).choose (n - l)) * (n + l) := by ring
    _ = (2 * n + 1).choose (n + 1 - l) * (n - l + 1) * (n + l) := by rw [h1]

/-- Repaired binomial predecessor recurrence in `ℝ` with `(n + l)` in place of `(n - l)`,
valid for `1 ≤ l ≤ n`. -/
theorem choose_two_mul_pred_eq {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ((2 * n - 1).choose (n - l) : ℝ) =
      ((2 * n + 1).choose (n + 1 - l) : ℝ) *
        (((n - l + 1 : ℕ) : ℝ) * ((n + l : ℕ) : ℝ)) /
        (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) := by
  have hn : 1 ≤ n := hl.trans hln
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden : 2 * (n : ℝ) * (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hnat : ((2 * n * (2 * n + 1) * (2 * n - 1).choose (n - l) : ℕ) : ℝ) =
      (((2 * n + 1).choose (n + 1 - l) * (n - l + 1) * (n + l) : ℕ) : ℝ) :=
    congrArg Nat.cast (choose_two_mul_pred_nat hl hln)
  push_cast at hnat
  refine (eq_div_iff hden).mpr ?_
  calc
    ((2 * n - 1).choose (n - l) : ℝ) * (2 * (n : ℝ) * (2 * (n : ℝ) + 1))
        = 2 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((2 * n - 1).choose (n - l) : ℝ) := by ring
    _ = ((2 * n + 1).choose (n + 1 - l) : ℝ) * ((n - l + 1 : ℕ) : ℝ) * ((n + l : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hnat
    _ = ((2 * n + 1).choose (n + 1 - l) : ℝ) *
          (((n - l + 1 : ℕ) : ℝ) * ((n + l : ℕ) : ℝ)) := by ring

end BinomialRowRecurrence

section OddBinomialWeightedSum

/-- Algebraic single-step identity combining the central binomial and odd-row recurrences for
`1 ≤ l ≤ n`. -/
theorem lemma_2_4_step {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    (Nat.centralBinom n : ℝ) * ((2 * n - 1).choose (n - l) : ℝ) * (n : ℝ) /
        ((4 : ℝ) ^ (2 * n) * (2 * (l : ℝ) - 1) ^ 2) +
      (Nat.centralBinom (n + 1) : ℝ) * ((2 * (n + 1) - 1).choose (n + 1 - l) : ℝ) *
        ((n + 1 : ℕ) : ℝ) / ((4 : ℝ) ^ (2 * (n + 1)) * (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ 2) =
      (Nat.centralBinom (n + 1) : ℝ) * ((2 * (n + 1) - 1).choose (n + 1 - l) : ℝ) *
        ((n + 1 : ℕ) : ℝ) / ((4 : ℝ) ^ (2 * (n + 1)) * (2 * (l : ℝ) - 1) ^ 2) := by
  have hn : 1 ≤ n := hl.trans hln
  have hl_real : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hcb := centralBinom_pred_div (k := n + 1) (by omega)
  rw [Nat.add_sub_cancel] at hcb
  have hch := choose_two_mul_pred_eq hl hln
  have h2n1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  have hsub_nl : ((n - l + 1 : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hln, Nat.cast_one]
  have hadd_nl : ((n + l : ℕ) : ℝ) = (n : ℝ) + (l : ℝ) := by push_cast; ring
  have h2n1_cast : (2 * ((n + 1 : ℕ) : ℝ) - 1) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [h2n1, hcb, hch, hsub_nl, hadd_nl, h2n1_cast]
  have h1 : (2 * (l : ℝ) - 1) ≠ 0 := by linarith
  have h2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (n : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have hpow : (4 : ℝ) ^ (2 * (n + 1)) = 16 * (4 : ℝ) ^ (2 * n) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
  push_cast
  rw [hpow]
  field_simp
  ring

private lemma sum_Icc_succ_top {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc a (b + 1), show Order.succ (b + 1) = b + 1 + 1 from rfl,
    Finset.sum_Ico_succ_top hab, show b + 1 = Order.succ b from rfl,
    Finset.Ico_succ_right_eq_Icc]

/-- Weighted sum of odd-row binomial and central binomial coefficients over `l ≤ k ≤ n`. -/
theorem lemma_2_4 {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc l n,
        (Nat.centralBinom k : ℝ) * ((2 * k - 1).choose (k - l) : ℝ) * (k : ℝ) /
          ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2) =
      (Nat.centralBinom n : ℝ) * ((2 * n - 1).choose (n - l) : ℝ) * (n : ℝ) /
        ((4 : ℝ) ^ (2 * n) * (2 * (l : ℝ) - 1) ^ 2) := by
  induction n, hln using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    exact lemma_2_4_step hl hm

/-- Displayed induction-step sum identity `\eqref{2.12}` for `1 ≤ l ≤ n`. -/
theorem eq_2_12 {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc l (n + 1),
        (Nat.centralBinom k : ℝ) * ((2 * k - 1).choose (k - l) : ℝ) * (k : ℝ) /
          ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2) =
      (Nat.centralBinom n : ℝ) * ((2 * n - 1).choose (n - l) : ℝ) * (n : ℝ) /
          ((4 : ℝ) ^ (2 * n) * (2 * (l : ℝ) - 1) ^ 2) +
        (Nat.centralBinom (n + 1) : ℝ) * ((2 * (n + 1) - 1).choose (n + 1 - l) : ℝ) *
          ((n + 1 : ℕ) : ℝ) /
          ((4 : ℝ) ^ (2 * (n + 1)) * (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ 2) := by
  rw [sum_Icc_succ_top (by omega), lemma_2_4 hl hln]

end OddBinomialWeightedSum

section CentralBinomSeriesAndSums

private lemma sum_choose_odd_half_row (k : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.range k, (2 * k - 1).choose m = 4 ^ (k - 1) := by
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have h2k_eq : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  simpa [hk_eq, h2k_eq] using Nat.sum_range_choose_halfway (k - 1)

/-- Finite weighted central binomial identity for all `n : ℕ`. -/
theorem lemma_2_3 (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (Nat.centralBinom k : ℝ) * (k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) - 1) ^ 2) =
      (Nat.centralBinom n : ℝ) * (n : ℝ) / (4 : ℝ) ^ (2 * n - 1) *
        ∑ k ∈ Finset.Icc 1 n, ((2 * n - 1).choose (n - k) : ℝ) / (2 * (k : ℝ) - 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  symm
  calc
    (Nat.centralBinom n : ℝ) * (n : ℝ) / (4 : ℝ) ^ (2 * n - 1) *
        ∑ l ∈ Finset.Icc 1 n, ((2 * n - 1).choose (n - l) : ℝ) / (2 * (l : ℝ) - 1) ^ 2
        = ∑ l ∈ Finset.Icc 1 n, 4 *
            ((Nat.centralBinom n : ℝ) * ((2 * n - 1).choose (n - l) : ℝ) * (n : ℝ) /
              ((4 : ℝ) ^ (2 * n) * (2 * (l : ℝ) - 1) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hpow : (4 : ℝ) ^ (2 * n) = 4 * (4 : ℝ) ^ (2 * n - 1) := by
            rw [← pow_succ', show (2 * n - 1) + 1 = 2 * n by omega]
          rw [hpow]
          field_simp
    _ = ∑ l ∈ Finset.Icc 1 n, 4 *
          ∑ k ∈ Finset.Icc l n,
            (Nat.centralBinom k : ℝ) * ((2 * k - 1).choose (k - l) : ℝ) * (k : ℝ) /
              ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_Icc] at hl
          rw [lemma_2_4 hl.1 hl.2]
    _ = ∑ l ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc l n,
          4 * ((Nat.centralBinom k : ℝ) * ((2 * k - 1).choose (k - l) : ℝ) * (k : ℝ) /
            ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 k,
          4 * ((Nat.centralBinom k : ℝ) * ((2 * k - 1).choose (k - l) : ℝ) * (k : ℝ) /
            ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2)) := by
          simp_rw [← Finset.Ico_succ_right_eq_Icc]
          exact Finset.sum_Ico_Ico_comm 1 (n + 1) fun l k ↦
            4 * ((Nat.centralBinom k : ℝ) * ((2 * k - 1).choose (k - l) : ℝ) * (k : ℝ) /
              ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2))
    _ = ∑ k ∈ Finset.Icc 1 n,
          (Nat.centralBinom k : ℝ) * (k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) - 1) ^ 2) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hk1 : 1 ≤ k := hk.1
          have hinner : ∑ l ∈ Finset.Icc 1 k, ((2 * k - 1).choose (k - l) : ℝ) =
              (4 : ℝ) ^ (k - 1) := by
            have hnat : ∑ l ∈ Finset.Icc 1 k, (2 * k - 1).choose (k - l) =
                ∑ m ∈ Finset.range k, (2 * k - 1).choose m := by
              refine Finset.sum_nbij' (fun l ↦ k - l) (fun m ↦ k - m)
                (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega)
                (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
                (fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega)
                (fun m hm ↦ by rw [Finset.mem_range] at hm; omega)
                (fun _ _ ↦ rfl)
            have hcast : (∑ l ∈ Finset.Icc 1 k, ((2 * k - 1).choose (k - l) : ℝ)) =
                ((∑ l ∈ Finset.Icc 1 k, (2 * k - 1).choose (k - l) : ℕ) : ℝ) := by
              push_cast; rfl
            rw [hcast, hnat, sum_choose_odd_half_row k hk1]
            push_cast; rfl
          have hfactor : ∑ l ∈ Finset.Icc 1 k,
              4 * ((Nat.centralBinom k : ℝ) * ((2 * k - 1).choose (k - l) : ℝ) * (k : ℝ) /
                ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2)) =
              (4 * (Nat.centralBinom k : ℝ) * (k : ℝ) /
                ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) - 1) ^ 2)) *
                ∑ l ∈ Finset.Icc 1 k, ((2 * k - 1).choose (k - l) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
          rw [hfactor, hinner]
          have hpow1 : (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hk1]
          have hpow2 : (4 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
            rw [← pow_add, show k + k = 2 * k by omega]
          have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
          have hden : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
          rw [hpow2, hpow1]
          field_simp

/-- Shifted finite central binomial identity matching the finite form of the series evaluation. -/
theorem eq_2_8 (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1),
        (Nat.centralBinom (k - 1) : ℝ) / ((4 : ℝ) ^ (k - 1) * (2 * (k : ℝ) - 1)) =
      (Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1) / (4 : ℝ) ^ (2 * n) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((2 * n + 1).choose (n + 1 - k) : ℝ) / (2 * (k : ℝ) - 1) ^ 2 := by
  have h23 := congrArg (fun x : ℝ ↦ 2 * x) (lemma_2_3 (n + 1))
  have hlhs : 2 * ∑ k ∈ Finset.Icc 1 (n + 1),
      (Nat.centralBinom k : ℝ) * (k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) - 1) ^ 2) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (Nat.centralBinom (k - 1) : ℝ) / ((4 : ℝ) ^ (k - 1) * (2 * (k : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [centralBinom_pred_div hk.1]
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
    have hden : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
    have hpow : (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk.1]
    rw [hpow]
    field_simp
    ring
  have hrhs : 2 * ((Nat.centralBinom (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) /
      (4 : ℝ) ^ (2 * (n + 1) - 1) *
      ∑ k ∈ Finset.Icc 1 (n + 1),
        ((2 * (n + 1) - 1).choose (n + 1 - k) : ℝ) / (2 * (k : ℝ) - 1) ^ 2) =
      (Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1) / (4 : ℝ) ^ (2 * n) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((2 * n + 1).choose (n + 1 - k) : ℝ) / (2 * (k : ℝ) - 1) ^ 2 := by
    have hcb := centralBinom_pred_div (k := n + 1) (by omega)
    rw [Nat.add_sub_cancel] at hcb
    have h2n1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have hpow : (4 : ℝ) ^ (2 * n + 1) = 4 * (4 : ℝ) ^ (2 * n) := by rw [pow_succ']
    have h2n1_cast : 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
    rw [h2n1, hpow]
    rw [h2n1_cast] at hcb
    have hmul : (Nat.centralBinom (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      have hnat := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ n)
      push_cast at hnat ⊢
      linarith
    rw [hmul]
    ring
  rw [← hlhs, ← hrhs]
  exact h23

private noncomputable def gosperTail (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) *
    ((1 / Real.centralBinomHalf k) *
      ∑ j ∈ Finset.range (n + 1), Real.centralBinomHalf j / (2 * (k : ℝ) + 2 * (j : ℝ) + 1))

private lemma gosperTail_zero (n : ℕ) :
    gosperTail n 0 =
      (2 : ℝ) ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.centralBinom k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) + 1)) := by
  simp only [gosperTail, Real.centralBinomHalf_zero, div_one, one_mul, Nat.cast_zero, mul_zero,
    zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.centralBinomHalf_def, div_div]

private lemma gosperTail_sub_succ (n m : ℕ) :
    gosperTail n m - gosperTail n (m + 1) =
      (4 : ℝ) ^ (m + 1) /
        ((Nat.centralBinom (m + 1) : ℝ) * ((m : ℝ) + 1) *
          (2 * ((m : ℝ) + 1) + 2 * (n : ℝ) + 1)) := by
  let F : ℕ → ℝ := fun j ↦
    2 * (j : ℝ) * Real.centralBinomHalf j / (2 * (m : ℝ) + 2 * (j : ℝ) + 1)
  let D : ℝ := 1 / (2 * ((m : ℝ) + 1) * Real.centralBinomHalf (m + 1))
  have hcb_m : 1 / Real.centralBinomHalf m = D * (2 * (m : ℝ) + 1) := by
    have h1 := Real.two_mul_succ_mul_centralBinomHalf_succ m
    have hpos1 : Real.centralBinomHalf m ≠ 0 := (Real.centralBinomHalf_pos m).ne'
    have hpos2 : Real.centralBinomHalf (m + 1) ≠ 0 := (Real.centralBinomHalf_pos (m + 1)).ne'
    have hpos3 : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
    dsimp [D]
    field_simp
    linarith
  have hcb_m1 : 1 / Real.centralBinomHalf (m + 1) = D * (2 * ((m : ℝ) + 1)) := by
    have hpos2 : Real.centralBinomHalf (m + 1) ≠ 0 := (Real.centralBinomHalf_pos (m + 1)).ne'
    have hpos3 : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
    dsimp [D]
    field_simp
  have hinner :
      (1 / Real.centralBinomHalf m) *
          ∑ j ∈ Finset.range (n + 1), Real.centralBinomHalf j / (2 * (m : ℝ) + 2 * (j : ℝ) + 1) -
        (1 / Real.centralBinomHalf (m + 1)) *
          ∑ j ∈ Finset.range (n + 1),
            Real.centralBinomHalf j / (2 * ((m + 1 : ℕ) : ℝ) + 2 * (j : ℝ) + 1) =
        D * ∑ j ∈ Finset.range (n + 1), (F (j + 1) - F j) := by
    rw [hcb_m, hcb_m1, mul_assoc, mul_assoc, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [F]
    have hcb_j := Real.two_mul_succ_mul_centralBinomHalf_succ j
    have hcb_j' : 2 * ((j + 1 : ℕ) : ℝ) * Real.centralBinomHalf (j + 1) =
        (2 * (j : ℝ) + 1) * Real.centralBinomHalf j := by
      push_cast at hcb_j ⊢; exact hcb_j
    have hd1 : 2 * (m : ℝ) + 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : 2 * ((m + 1 : ℕ) : ℝ) + 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    have hd3 : 2 * (m : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [hcb_j']
    push_cast at hd2 hd3 ⊢
    rw [show 2 * ((m : ℝ) + 1) + 2 * (j : ℝ) + 1 = 2 * (m : ℝ) + 2 * ((j : ℝ) + 1) + 1 by ring]
    field_simp
    ring
  have htel : ∑ j ∈ Finset.range (n + 1), (F (j + 1) - F j) = F (n + 1) := by
    rw [Finset.sum_range_sub F (n + 1)]
    simp [F]
  have hF_n1 : F (n + 1) =
      (2 * (n : ℝ) + 1) * Real.centralBinomHalf n / (2 * ((m : ℝ) + 1) + 2 * (n : ℝ) + 1) := by
    simp only [F]
    have hcb_n := Real.two_mul_succ_mul_centralBinomHalf_succ n
    push_cast at hcb_n ⊢
    rw [hcb_n]
    ring_nf
  calc
    gosperTail n m - gosperTail n (m + 1)
        = (2 : ℝ) ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) *
            ((1 / Real.centralBinomHalf m) *
              ∑ j ∈ Finset.range (n + 1),
                Real.centralBinomHalf j / (2 * (m : ℝ) + 2 * (j : ℝ) + 1) -
              (1 / Real.centralBinomHalf (m + 1)) *
                ∑ j ∈ Finset.range (n + 1),
                  Real.centralBinomHalf j / (2 * ((m + 1 : ℕ) : ℝ) + 2 * (j : ℝ) + 1)) := by
          dsimp [gosperTail]; ring
    _ = (2 : ℝ) ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) *
          (D * F (n + 1)) := by rw [hinner, htel]
    _ = (4 : ℝ) ^ (m + 1) /
          ((Nat.centralBinom (m + 1) : ℝ) * ((m : ℝ) + 1) *
            (2 * ((m : ℝ) + 1) + 2 * (n : ℝ) + 1)) := by
          rw [hF_n1]
          dsimp [D]
          rw [Real.centralBinomHalf_def n, Real.centralBinomHalf_def (m + 1)]
          have hpow_n : (2 : ℝ) ^ (2 * n + 1) = 2 * (4 : ℝ) ^ n := by
            rw [pow_succ', pow_mul]; norm_num
          have hcb_pos_n : (Nat.centralBinom n : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
          have hcb_pos_m1 : (Nat.centralBinom (m + 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (m + 1)).ne'
          have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
          have h4m1 : (4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hn21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
          have hmn : 2 * ((m : ℝ) + 1) + 2 * (n : ℝ) + 1 ≠ 0 := by positivity
          rw [hpow_n]
          field_simp

private lemma tendsto_gosperTail_atTop (n : ℕ) :
    Tendsto (fun N : ℕ ↦ gosperTail n N) atTop (𝓝 0) := by
  let C : ℝ := (2 : ℝ) ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1))
  have hC : 0 ≤ C := by positivity
  have hlim : Tendsto (fun N : ℕ ↦ C * (((n : ℝ) + 1) / Real.sqrt N)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun N : ℕ ↦ ((n : ℝ) + 1) / Real.sqrt N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    simpa using tendsto_const_nhds.mul hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ ?_) ?_
  · dsimp [gosperTail]
    have hpos : 0 ≤ Real.centralBinomHalf N := (Real.centralBinomHalf_pos N).le
    refine mul_nonneg hC (mul_nonneg (one_div_nonneg.mpr hpos) ?_)
    exact Finset.sum_nonneg fun j _ ↦ div_nonneg (Real.centralBinomHalf_pos j).le (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hwallis := Real.inv_two_mul_sqrt_le_centralBinomHalf hN
    have hinv_cb : 1 / Real.centralBinomHalf N ≤ 2 * Real.sqrt N := by
      rw [one_div_le (Real.centralBinomHalf_pos N) (by positivity)]
      exact hwallis
    have hsum_le : ∑ j ∈ Finset.range (n + 1),
        Real.centralBinomHalf j / (2 * (N : ℝ) + 2 * (j : ℝ) + 1) ≤
        ((n : ℝ) + 1) / (2 * (N : ℝ)) := by
      calc
        ∑ j ∈ Finset.range (n + 1),
            Real.centralBinomHalf j / (2 * (N : ℝ) + 2 * (j : ℝ) + 1)
            ≤ ∑ _j ∈ Finset.range (n + 1), 1 / (2 * (N : ℝ)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have h1 : Real.centralBinomHalf j ≤ 1 := Real.centralBinomHalf_le_one j
              have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := by positivity
              have h2 : 2 * (N : ℝ) ≤ 2 * (N : ℝ) + 2 * (j : ℝ) + 1 := by linarith
              exact div_le_div₀ zero_le_one h1 (by positivity) h2
        _ = ((n : ℝ) + 1) / (2 * (N : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast; ring
    have hprod_le : (1 / Real.centralBinomHalf N) *
        ∑ j ∈ Finset.range (n + 1),
          Real.centralBinomHalf j / (2 * (N : ℝ) + 2 * (j : ℝ) + 1) ≤
        ((n : ℝ) + 1) / Real.sqrt N := by
      have h1 : (1 / Real.centralBinomHalf N) *
          ∑ j ∈ Finset.range (n + 1),
            Real.centralBinomHalf j / (2 * (N : ℝ) + 2 * (j : ℝ) + 1) ≤
          (2 * Real.sqrt N) * (((n : ℝ) + 1) / (2 * (N : ℝ))) :=
        mul_le_mul hinv_cb hsum_le
          (Finset.sum_nonneg fun j _ ↦
            div_nonneg (Real.centralBinomHalf_pos j).le (by positivity))
          (by positivity)
      refine h1.trans_eq ?_
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      field_simp
      linarith [hsq]
    exact mul_le_mul_of_nonneg_left hprod_le hC

/-- Infinite series evaluation for reciprocals of central binomial coefficients against
`2 * k + 2 * n + 1`. -/
theorem eq_2_6 (n : ℕ) :
    HasSum
      (fun k : ℕ ↦ (4 : ℝ) ^ (k + 1) /
        ((Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) *
          (2 * ((k : ℝ) + 1) + 2 * (n : ℝ) + 1)))
      ((2 : ℝ) ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.centralBinom k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) + 1))) := by
  rw [← gosperTail_zero n]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hpart : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (4 : ℝ) ^ (k + 1) /
      ((Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) *
        (2 * ((k : ℝ) + 1) + 2 * (n : ℝ) + 1))) =
      fun N : ℕ ↦ gosperTail n 0 - gosperTail n N := by
    ext N
    have hcongr : ∑ k ∈ Finset.range N, (4 : ℝ) ^ (k + 1) /
        ((Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) *
          (2 * ((k : ℝ) + 1) + 2 * (n : ℝ) + 1)) =
        ∑ k ∈ Finset.range N, (gosperTail n k - gosperTail n (k + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ (gosperTail_sub_succ n k).symm
    rw [hcongr, Finset.sum_range_sub']
  rw [hpart]
  simpa using tendsto_const_nhds.sub (tendsto_gosperTail_atTop n)

/-- Second infinite series evaluation equating the same series to a weighted odd-row binomial
sum. -/
theorem eq_2_7 (n : ℕ) :
    HasSum
      (fun k : ℕ ↦ (4 : ℝ) ^ (k + 1) /
        ((Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) *
          (2 * ((k : ℝ) + 1) + 2 * (n : ℝ) + 1)))
      ((2 : ℝ) / (4 : ℝ) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          ((2 * n + 1).choose (n - k) : ℝ) / (2 * (k : ℝ) + 1) ^ 2) := by
  have h26 := eq_2_6 n
  have hsum1 : ∑ k ∈ Finset.range (n + 1),
      (Nat.centralBinom k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) + 1)) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (Nat.centralBinom (k - 1) : ℝ) / ((4 : ℝ) ^ (k - 1) * (2 * (k : ℝ) - 1)) := by
    refine Finset.sum_nbij' (fun k ↦ k + 1) (fun j ↦ j - 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun k _ ↦ by omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
      (fun k _ ↦ by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        congr 2; ring)
  have hsum2 : ∑ k ∈ Finset.Icc 1 (n + 1),
      ((2 * n + 1).choose (n + 1 - k) : ℝ) / (2 * (k : ℝ) - 1) ^ 2 =
      ∑ k ∈ Finset.range (n + 1), ((2 * n + 1).choose (n - k) : ℝ) / (2 * (k : ℝ) + 1) ^ 2 := by
    symm
    refine Finset.sum_nbij' (fun k ↦ k + 1) (fun j ↦ j - 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun k _ ↦ by omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
      (fun k _ ↦ by
        rw [show n + 1 - (k + 1) = n - k by omega]
        push_cast
        congr 2; ring)
  have heq : (2 : ℝ) ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) *
      ∑ k ∈ Finset.range (n + 1),
        (Nat.centralBinom k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) + 1)) =
      (2 : ℝ) / (4 : ℝ) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          ((2 * n + 1).choose (n - k) : ℝ) / (2 * (k : ℝ) + 1) ^ 2 := by
    rw [hsum1, eq_2_8 n, hsum2]
    have hpow1 : (2 : ℝ) ^ (2 * n + 1) = 2 * (4 : ℝ) ^ n := by
      rw [pow_succ', pow_mul]; norm_num
    have hpow2 : (4 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n * (4 : ℝ) ^ n := by
      rw [← pow_add, show n + n = 2 * n by omega]
    have hcb : (Nat.centralBinom n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [hpow1, hpow2]
    field_simp
  rwa [← heq]

end CentralBinomSeriesAndSums

section ReciprocalCentralBinomSums

private lemma choose_two_mul_succ_nat {n l : ℕ} (hln : l ≤ n) :
    (2 * (n + 1)).choose (n + 1 - l) * (n + 1 - l) * (n + 1 + l) =
      (2 * n + 2) * (2 * n + 1) * (2 * n).choose (n - l) := by
  have h1 : (2 * n + 2) * (2 * n + 1).choose (n - l) =
      (2 * n + 2).choose (n + 1 - l) * (n + 1 - l) := by
    rw [show n + 1 - l = (n - l) + 1 by omega]
    exact Nat.add_one_mul_choose_eq (2 * n + 1) (n - l)
  have h2 : (2 * n).choose (n - l) * (2 * n + 1) =
      (2 * n + 1).choose (n - l) * (n + 1 + l) := by
    have hmul := Nat.choose_mul_succ_eq (2 * n) (n - l)
    rw [show 2 * n + 1 - (n - l) = n + 1 + l by omega] at hmul
    exact hmul
  rw [show 2 * (n + 1) = 2 * n + 2 by omega]
  calc
    (2 * n + 2).choose (n + 1 - l) * (n + 1 - l) * (n + 1 + l)
        = (2 * n + 2) * (2 * n + 1).choose (n - l) * (n + 1 + l) := by rw [h1]
    _ = (2 * n + 2) * ((2 * n + 1).choose (n - l) * (n + 1 + l)) := by ring
    _ = (2 * n + 2) * ((2 * n).choose (n - l) * (2 * n + 1)) := by rw [h2]
    _ = (2 * n + 2) * (2 * n + 1) * (2 * n).choose (n - l) := by ring

/-- Weighted reciprocal central binomial sum over `l ≤ k ≤ n`. -/
theorem lemma_2_2 {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc l n,
        ((2 * k).choose (k - l) : ℝ) / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2) =
      ((2 * n).choose (n - l) : ℝ) / ((Nat.centralBinom n : ℝ) * (l : ℝ) ^ 2) := by
  induction n, hln using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have hcb : (Nat.centralBinom m : ℝ) =
        (Nat.centralBinom (m + 1) : ℝ) * ((m : ℝ) + 1) / (2 * (2 * (m : ℝ) + 1)) := by
      have h := centralBinom_pred_div (k := m + 1) (by omega)
      rw [Nat.add_sub_cancel] at h
      push_cast at h ⊢
      simpa [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring] using h
    have hch : ((2 * m).choose (m - l) : ℝ) =
        ((2 * (m + 1)).choose (m + 1 - l) : ℝ) *
          (((m + 1 - l : ℕ) : ℝ) * ((m + 1 + l : ℕ) : ℝ)) /
          ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)) := by
      have hnat := congrArg (Nat.cast : ℕ → ℝ) (choose_two_mul_succ_nat hm)
      push_cast at hnat ⊢
      have hden : (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      exact (eq_div_iff hden).mpr (by linear_combination -hnat)
    have hsub : ((m + 1 - l : ℕ) : ℝ) = (m : ℝ) + 1 - (l : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hadd : ((m + 1 + l : ℕ) : ℝ) = (m : ℝ) + 1 + (l : ℝ) := by push_cast; ring
    have hl_pos : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_pos : (m : ℝ) + 1 ≠ 0 := by positivity
    have hcb_pos : (Nat.centralBinom (m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (m + 1)).ne'
    have h2m1_pos : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have h2m2_pos : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
    rw [hcb, hch, hsub, hadd]
    push_cast
    field_simp
    ring

private lemma four_mul_sum_choose_sub_odd (j : ℕ) (hj : 1 ≤ j) :
    4 * ∑ k ∈ Finset.range ((j - 1) / 2 + 1), (2 * j).choose (j - 2 * k - 1) = 4 ^ j := by
  let A : Finset ℕ := Finset.range ((j - 1) / 2 + 1)
  let f₁ : ℕ → ℕ := fun k ↦ j - 2 * k - 1
  let f₂ : ℕ → ℕ := fun k ↦ j + 2 * k + 1
  let S : Finset ℕ := (Finset.range (2 * j + 1)).filter (fun m ↦ (j + m) % 2 = 1)
  have hS_eq : S = A.image f₁ ∪ A.image f₂ := by
    ext m
    simp only [S, A, f₁, f₂, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨hm, hpar⟩
      by_cases hmj : m < j
      · left; exact ⟨(j - m - 1) / 2, by omega, by omega⟩
      · right; exact ⟨(m - j - 1) / 2, by omega, by omega⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> refine ⟨by omega, by omega⟩
  have hdisj : Disjoint (A.image f₁) (A.image f₂) := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_image] at hm₁ hm₂
    rcases hm₁ with ⟨k₁, hk₁, rfl⟩
    rcases hm₂ with ⟨k₂, hk₂, heq⟩
    simp only [A, Finset.mem_range] at hk₁ hk₂
    simp only [f₁, f₂] at heq
    omega
  have hsum1 : ∑ m ∈ A.image f₁, (2 * j).choose m = ∑ k ∈ A, (2 * j).choose (f₁ k) :=
    Finset.sum_image fun a ha b hb hab ↦ by
      simp only [A, Finset.mem_coe, Finset.mem_range] at ha hb
      simp only [f₁] at hab
      omega
  have hsum2 : ∑ m ∈ A.image f₂, (2 * j).choose m = ∑ k ∈ A, (2 * j).choose (f₁ k) := by
    rw [Finset.sum_image fun a _ b _ hab ↦ by simp only [f₂] at hab; omega]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [A, Finset.mem_range] at hk
    have hle : f₁ k ≤ 2 * j := by dsimp [f₁]; omega
    rw [show f₂ k = 2 * j - f₁ k by dsimp [f₁, f₂]; omega, Nat.choose_symm hle]
  have hsum_odd : ∑ m ∈ S, (2 * j).choose m = 2 * ∑ k ∈ A, (2 * j).choose (f₁ k) := by
    rw [hS_eq, Finset.sum_union hdisj, hsum1, hsum2, ← two_mul]
  have halt : ∑ m ∈ Finset.range (2 * j + 1),
      ((1 - (-1 : ℤ) ^ (j + m)) * ((2 * j).choose m : ℤ)) = (4 : ℤ) ^ j := by
    have hpos : 2 * j ≠ 0 := by omega
    have h0 := Int.alternating_sum_range_choose_of_ne hpos
    have htot := congrArg (Nat.cast : ℕ → ℤ) (Nat.sum_range_choose (2 * j))
    push_cast at htot
    calc
      ∑ m ∈ Finset.range (2 * j + 1),
          ((1 - (-1 : ℤ) ^ (j + m)) * ((2 * j).choose m : ℤ))
          = ∑ m ∈ Finset.range (2 * j + 1), ((2 * j).choose m : ℤ) -
              (-1 : ℤ) ^ j * ∑ m ∈ Finset.range (2 * j + 1),
                ((-1 : ℤ) ^ m * ((2 * j).choose m : ℤ)) := by
            simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [pow_add]; ring
      _ = (2 : ℤ) ^ (2 * j) - (-1 : ℤ) ^ j * 0 := by rw [htot, h0]
      _ = (4 : ℤ) ^ j := by rw [mul_zero, sub_zero, pow_mul]; norm_num
  have hfilt : ∑ m ∈ Finset.range (2 * j + 1),
      ((1 - (-1 : ℤ) ^ (j + m)) * ((2 * j).choose m : ℤ)) =
      2 * ∑ m ∈ S, ((2 * j).choose m : ℤ) := by
    have hite : ∑ m ∈ Finset.range (2 * j + 1),
        ((1 - (-1 : ℤ) ^ (j + m)) * ((2 * j).choose m : ℤ)) =
        ∑ m ∈ Finset.range (2 * j + 1),
          if (j + m) % 2 = 1 then 2 * ((2 * j).choose m : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hpar
      · obtain ⟨t, ht⟩ : ∃ t, j + m = 2 * t + 1 := ⟨(j + m) / 2, by omega⟩
        rw [ht, pow_add, pow_mul]; norm_num
      · obtain ⟨t, ht⟩ : ∃ t, j + m = 2 * t := ⟨(j + m) / 2, by omega⟩
        rw [ht, pow_mul]; norm_num
    rw [hite, ← Finset.sum_filter, show (Finset.range (2 * j + 1)).filter
        (fun m ↦ (j + m) % 2 = 1) = S from rfl, ← Finset.mul_sum]
  have hz : (4 * ∑ k ∈ A, ((2 * j).choose (f₁ k) : ℤ)) = (4 : ℤ) ^ j := by
    have hodd_z := congrArg (Nat.cast : ℕ → ℤ) hsum_odd
    push_cast at hodd_z
    linarith [halt, hfilt, hodd_z]
  exact_mod_cast hz

/-- Reciprocal central binomial sum identity for `1 ≤ n`. -/
theorem lemma_2_1 {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (4 : ℝ) ^ k / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2) =
      (4 : ℝ) / (Nat.centralBinom n : ℝ) *
        ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          ((2 * n).choose (n - 2 * k - 1) : ℝ) / (2 * (k : ℝ) + 1) ^ 2 := by
  let A : Finset ℕ := Finset.range ((n - 1) / 2 + 1)
  symm
  calc
    (4 : ℝ) / (Nat.centralBinom n : ℝ) *
        ∑ k ∈ A, ((2 * n).choose (n - 2 * k - 1) : ℝ) / (2 * (k : ℝ) + 1) ^ 2
        = 4 * ∑ k ∈ A,
            ((2 * n).choose (n - (2 * k + 1)) : ℝ) /
              ((Nat.centralBinom n : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show n - 2 * k - 1 = n - (2 * k + 1) by omega]
          have hcb_pos : (Nat.centralBinom n : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
          have hk_pos : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          push_cast
          field_simp
    _ = 4 * ∑ k ∈ A, ∑ j ∈ Finset.Icc (2 * k + 1) n,
          ((2 * j).choose (j - (2 * k + 1)) : ℝ) / ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp only [A, Finset.mem_range] at hk
          exact (lemma_2_2 (by omega) (by omega)).symm
    _ = 4 * ∑ k ∈ A, ∑ j ∈ Finset.Icc 1 n,
          if 2 * k + 1 ≤ j then
            ((2 * j).choose (j - (2 * k + 1)) : ℝ) / ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2)
          else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_Icc, Finset.mem_filter]
          omega
    _ = 4 * ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ A,
          if 2 * k + 1 ≤ j then
            ((2 * j).choose (j - (2 * k + 1)) : ℝ) / ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2)
          else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.Icc 1 n,
          4 * ∑ k ∈ Finset.range ((j - 1) / 2 + 1),
            ((2 * j).choose (j - 2 * k - 1) : ℝ) / ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          congr 1
          rw [← Finset.sum_filter]
          have hfilt : A.filter (fun k ↦ 2 * k + 1 ≤ j) = Finset.range ((j - 1) / 2 + 1) := by
            ext k
            simp only [A, Finset.mem_filter, Finset.mem_range]
            omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show j - (2 * k + 1) = j - 2 * k - 1 by omega]
    _ = ∑ j ∈ Finset.Icc 1 n, (4 : ℝ) ^ j / ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hsum_j : 4 * ∑ k ∈ Finset.range ((j - 1) / 2 + 1),
              ((2 * j).choose (j - 2 * k - 1) : ℝ) = (4 : ℝ) ^ j := by
            exact_mod_cast four_mul_sum_choose_sub_odd j hj.1
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          rw [← mul_assoc, hsum_j]

end ReciprocalCentralBinomSums

end Papers.arxiv_2610_35021
