module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita Malik, Rishabh Sarma, "Overpartitions
   with repeated smallest non-overlined part", arXiv:2601.15601 (v2),
   https://arxiv.org/abs/2601.15601. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15601.Defs
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Rational Closed Forms for Recursive Coefficient Functions

This module proves the rational closed-form expressions for the recursively defined polynomial
and rational coefficient sequences in Malik and Sarma's *"Overpartitions with repeated smallest
non-overlined part"* (`arXiv:2601.15601v2`), all under standard Lean axioms:

- Andrews--Bachraoui polynomial closed formulas (`abPoly_odd_eq_closed`, `abPoly_even_eq_closed`,
  `theorem_1_2`) over any commutative ring.
- Closed form for `\overline{P}_k(q)` (`pBar_eq_pBarClosed`, `pBar_eq_pBarClosed_of_norm_lt_one`)
  over any field and any normed field on the open unit disk.
- Closed forms for `\overline{V}_k(q)` and `\overline{W}_k(q)` (`vBar_eq_vBarClosed`,
  `wBar_eq_wBarClosed`, `vBar_eq_vBarClosed_of_norm_lt_one`, `wBar_eq_wBarClosed_of_norm_lt_one`).
- Closed form for `\overline{T}_k(q)` (`tBar_eq_tBarClosed`, `tBar_eq_tBarClosed_of_norm_lt_one`).
- Concrete rational non-vacuity checks at `q = 1 / 2` for `k = 1, 2, 3`.
-/

public section

namespace Papers.arxiv_2601_15601

/-! ### Andrews--Bachraoui Polynomial Closed Formulas -/

section AndrewsBachraoui

variable {R : Type*} [CommRing R]

private def abTermA (k : ℕ) (q : R) (j : ℕ) : R :=
  (-1 : R) ^ j * q ^ (j ^ 2) * TauCeti.qPochhammer (q ^ (2 * k - 2 * j)) (q ^ 2) j

private def abTermB (k : ℕ) (q : R) (j : ℕ) : R :=
  (-1 : R) ^ j * q ^ (j ^ 2) * TauCeti.qPochhammer (q ^ (2 * k - 2 * j + 2)) (q ^ 2) (j - 1)

private theorem abTermA_zero (k : ℕ) (q : R) : abTermA k q 0 = 1 := by
  simp [abTermA]

private theorem abTermA_self {k : ℕ} (hk : 1 ≤ k) (q : R) : abTermA k q k = 0 := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  simp [abTermA]

private theorem abTermB_sub_abTermA {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (q : R) :
    abTermB k q j - abTermA k q j = -(q ^ (2 * k - 1) * abTermA k q (j - 1)) := by
  rcases Nat.exists_eq_add_of_le' hj1 with ⟨m, rfl⟩
  have hpow1 : q ^ (2 * k - 2 * (m + 1)) * q ^ 2 = q ^ (2 * k - 2 * (m + 1) + 2) := by
    rw [← pow_add]
  have hpoch :
      TauCeti.qPochhammer (q ^ (2 * k - 2 * (m + 1))) (q ^ 2) (m + 1) =
        (1 - q ^ (2 * k - 2 * (m + 1))) *
          TauCeti.qPochhammer (q ^ (2 * k - 2 * (m + 1) + 2)) (q ^ 2) m := by
    rw [TauCeti.qPochhammer_succ_left, hpow1]
  have hexp_eq : 2 * k - 2 * (m + 1) + 2 = 2 * k - 2 * m := by omega
  have hsq : (m + 1) ^ 2 + (2 * k - 2 * (m + 1)) = 2 * k - 1 + m ^ 2 := by
    have h1 : 2 * (m + 1) ≤ 2 * k := by omega
    have h2 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega
  simp only [abTermA, abTermB, Nat.add_sub_cancel]
  rw [hpoch, hexp_eq, pow_succ]
  have hq : q ^ (m + 1) ^ 2 * q ^ (2 * k - 2 * (m + 1)) = q ^ (2 * k - 1) * q ^ (m ^ 2) := by
    rw [← pow_add, ← pow_add, hsq]
  calc
    (-1 : R) ^ m * -1 * q ^ (m + 1) ^ 2 *
        TauCeti.qPochhammer (q ^ (2 * k - 2 * m)) (q ^ 2) m -
      (-1 : R) ^ m * -1 * q ^ (m + 1) ^ 2 *
        ((1 - q ^ (2 * k - 2 * (m + 1))) *
          TauCeti.qPochhammer (q ^ (2 * k - 2 * m)) (q ^ 2) m)
      = (-1 : R) ^ m * -1 * (q ^ (m + 1) ^ 2 * q ^ (2 * k - 2 * (m + 1))) *
          TauCeti.qPochhammer (q ^ (2 * k - 2 * m)) (q ^ 2) m := by ring
    _ = (-1 : R) ^ m * -1 * (q ^ (2 * k - 1) * q ^ (m ^ 2)) *
          TauCeti.qPochhammer (q ^ (2 * k - 2 * m)) (q ^ 2) m := by rw [hq]
    _ = -(q ^ (2 * k - 1) *
          ((-1 : R) ^ m * q ^ (m ^ 2) *
            TauCeti.qPochhammer (q ^ (2 * k - 2 * m)) (q ^ 2) m)) := by ring

private theorem abPolyEvenClosed_eq_step {k : ℕ} (hk : 1 ≤ k) (q : R) :
    abPolyEvenClosed k q = (q ^ (2 * k - 1) - 1) * abPolyOddClosed k q + q ^ (2 * k - 1) := by
  have hsum_diff :
      ∑ j ∈ Finset.Icc 1 k, abTermB k q j - ∑ j ∈ Finset.Icc 1 k, abTermA k q j =
        -(q ^ (2 * k - 1) * ∑ j ∈ Finset.Icc 1 k, abTermA k q (j - 1)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact abTermB_sub_abTermA hj.1 hj.2 q
  have hsumA_top :
      ∑ j ∈ Finset.Icc 1 k, abTermA k q j = ∑ j ∈ Finset.Icc 1 (k - 1), abTermA k q j := by
    rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
    rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      abTermA_self (by omega), add_zero]
  have hsumA_shift :
      ∑ j ∈ Finset.Icc 1 k, abTermA k q (j - 1) =
        1 + ∑ j ∈ Finset.Icc 1 (k - 1), abTermA k q j := by
    rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
    rw [Nat.add_sub_cancel]
    have hbij :
        ∑ j ∈ Finset.Icc 1 (m + 1), abTermA (m + 1) q (j - 1) =
          ∑ j ∈ Finset.Icc 0 m, abTermA (m + 1) q j := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro b hb; rw [Finset.mem_Icc] at hb
        exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel b 1⟩
      · intro _ _; rfl
    rw [hbij, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le m),
      Finset.sum_insert (by simp), abTermA_zero, zero_add]
  rw [hsumA_top, hsumA_shift] at hsum_diff
  rw [abPolyEvenClosed_def, abPolyOddClosed_def]
  change -1 - 2 * ∑ j ∈ Finset.Icc 1 k, abTermB k q j =
    (q ^ (2 * k - 1) - 1) * (1 + 2 * ∑ j ∈ Finset.Icc 1 (k - 1), abTermA k q j) +
      q ^ (2 * k - 1)
  have hB :
      ∑ j ∈ Finset.Icc 1 k, abTermB k q j =
        (1 - q ^ (2 * k - 1)) * ∑ j ∈ Finset.Icc 1 (k - 1), abTermA k q j -
          q ^ (2 * k - 1) := by
    linear_combination hsum_diff
  rw [hB]
  ring

private theorem abTermA_succ_eq {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (q : R) :
    abTermA (k + 1) q j = (1 - q ^ (2 * k)) * abTermB k q j := by
  rcases Nat.exists_eq_add_of_le' hj1 with ⟨m, rfl⟩
  have hexp1 : 2 * (k + 1) - 2 * (m + 1) = 2 * k - 2 * (m + 1) + 2 := by omega
  have hexp2 : 2 * k - 2 * (m + 1) + 2 + 2 * m = 2 * k := by omega
  have hpow : q ^ (2 * k - 2 * (m + 1) + 2) * (q ^ 2) ^ m = q ^ (2 * k) := by
    rw [← pow_mul, ← pow_add, hexp2]
  simp only [abTermA, abTermB, Nat.add_sub_cancel]
  rw [hexp1, TauCeti.qPochhammer_succ, hpow]
  ring

private theorem abPolyOddClosed_succ_eq_step (k : ℕ) (q : R) :
    abPolyOddClosed (k + 1) q = (q ^ (2 * k) - 1) * abPolyEvenClosed k q + q ^ (2 * k) := by
  rw [abPolyOddClosed_def, abPolyEvenClosed_def, Nat.add_sub_cancel]
  change 1 + 2 * ∑ j ∈ Finset.Icc 1 k, abTermA (k + 1) q j =
    (q ^ (2 * k) - 1) * (-1 - 2 * ∑ j ∈ Finset.Icc 1 k, abTermB k q j) + q ^ (2 * k)
  have hsum :
      ∑ j ∈ Finset.Icc 1 k, abTermA (k + 1) q j =
        (1 - q ^ (2 * k)) * ∑ j ∈ Finset.Icc 1 k, abTermB k q j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact abTermA_succ_eq hj.1 hj.2 q
  rw [hsum]
  ring

private theorem abPoly_pair_eq_closed (n : ℕ) (q : R) :
    abPoly (2 * (n + 1) - 1) q = abPolyOddClosed (n + 1) q ∧
      abPoly (2 * (n + 1)) q = abPolyEvenClosed (n + 1) q := by
  induction n with
  | zero =>
    have hodd : abPoly 1 q = abPolyOddClosed 1 q := by
      simp [abPolyOddClosed_def]
    refine ⟨hodd, ?_⟩
    rw [show 2 * (0 + 1) = 0 + 2 by rfl, abPoly_succ_succ, hodd,
      abPolyEvenClosed_eq_step le_rfl q]
  | succ n ih =>
    have hodd_idx : 2 * (n + 1 + 1) - 1 = 2 * (n + 1) + 1 := by omega
    have hodd : abPoly (2 * (n + 1 + 1) - 1) q = abPolyOddClosed (n + 1 + 1) q := by
      rw [hodd_idx]
      have hrec : abPoly (2 * (n + 1) + 1) q =
          (q ^ (2 * (n + 1)) - 1) * abPoly (2 * (n + 1)) q + q ^ (2 * (n + 1)) := by
        simpa [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega,
          show 2 * n + 1 + 1 = 2 * (n + 1) by omega] using abPoly_succ_succ (2 * n + 1) q
      rw [hrec, ih.2, abPolyOddClosed_succ_eq_step]
    refine ⟨hodd, ?_⟩
    have hrec : abPoly (2 * (n + 1 + 1)) q =
        (q ^ (2 * (n + 1 + 1) - 1) - 1) * abPoly (2 * (n + 1 + 1) - 1) q +
          q ^ (2 * (n + 1 + 1) - 1) := by
      simpa [show 2 * n + 2 + 2 = 2 * (n + 1 + 1) by omega,
        show 2 * n + 2 + 1 = 2 * (n + 1 + 1) - 1 by omega] using abPoly_succ_succ (2 * n + 2) q
    rw [hrec, hodd, abPolyEvenClosed_eq_step (by omega)]

/-- Closed polynomial formula for the odd-indexed Andrews--Bachraoui polynomial `P_{2k-1}(q)`
over any commutative ring. -/
theorem abPoly_odd_eq_closed (k : ℕ) (hk : 1 ≤ k) (q : R) :
    abPoly (2 * k - 1) q = abPolyOddClosed k q := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨n, rfl⟩
  exact (abPoly_pair_eq_closed n q).1

/-- Closed polynomial formula for the even-indexed Andrews--Bachraoui polynomial `P_{2k}(q)`
over any commutative ring. -/
theorem abPoly_even_eq_closed (k : ℕ) (hk : 1 ≤ k) (q : R) :
    abPoly (2 * k) q = abPolyEvenClosed k q := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨n, rfl⟩
  exact (abPoly_pair_eq_closed n q).2

/-- Combined closed polynomial formulas for `P_{2k-1}(q)` and `P_{2k}(q)` over any commutative
ring. -/
theorem theorem_1_2 (k : ℕ) (hk : 1 ≤ k) (q : R) :
    abPoly (2 * k - 1) q = abPolyOddClosed k q ∧
      abPoly (2 * k) q = abPolyEvenClosed k q :=
  ⟨abPoly_odd_eq_closed k hk q, abPoly_even_eq_closed k hk q⟩

end AndrewsBachraoui

/-! ### Nonvanishing Helpers for Finite q-Pochhammer Symbols -/

section NonvanishingHelpers

private theorem qPochhammer_self_ne_zero {K : Type*} [Field K] {q : K} {n : ℕ}
    (hneg : ∀ m, 1 ≤ m → m ≤ n → 1 - q ^ m ≠ 0) :
    TauCeti.qPochhammer q q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro i hi heq
  have h1 : 1 - q ^ (i + 1) = 0 := by
    rw [pow_succ', heq, sub_self]
  exact hneg (i + 1) (by omega) (by omega) h1

private theorem qPochhammer_neg_sq_ne_zero {K : Type*} [Field K] {q : K} {n : ℕ}
    (hpos : ∀ m, 2 ≤ m → m ≤ n + 1 → 1 + q ^ m ≠ 0) :
    TauCeti.qPochhammer (-(q ^ 2)) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro i hi heq
  have h1 : 1 + q ^ (i + 2) = 0 := by
    have hpow : q ^ (i + 2) = q ^ 2 * q ^ i := by rw [add_comm, pow_add]
    rw [hpow]
    linear_combination -heq
  exact hpos (i + 2) (by omega) (by omega) h1

private theorem qPochhammer_sq_self_ne_zero {K : Type*} [Field K] {q : K} {n : ℕ}
    (hneg : ∀ m, 1 ≤ m → m ≤ n → 1 - q ^ (2 * m) ≠ 0) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro i hi heq
  have h1 : 1 - q ^ (2 * (i + 1)) = 0 := by
    have hpow : q ^ (2 * (i + 1)) = q ^ 2 * (q ^ 2) ^ i := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    rw [hpow, heq, sub_self]
  exact hneg (i + 1) (by omega) (by omega) h1

private theorem qPochhammer_neg_sq_sq_ne_zero {K : Type*} [Field K] {q : K} {n : ℕ}
    (hpos : ∀ m, 1 ≤ m → m ≤ n → 1 + q ^ (2 * m) ≠ 0) :
    TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro i hi heq
  have h1 : 1 + q ^ (2 * (i + 1)) = 0 := by
    have hpow : q ^ (2 * (i + 1)) = q ^ 2 * (q ^ 2) ^ i := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    rw [hpow]
    linear_combination -heq
  exact hpos (i + 1) (by omega) (by omega) h1

private theorem one_add_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) : 1 + q ^ m ≠ 0 := by
  intro h
  have hqpow : q ^ m = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖q ^ m‖ = 1 := by rw [hqpow, norm_neg, norm_one]
  have hlt : ‖q ^ m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  exact lt_irrefl 1 (hnorm ▸ hlt)

private theorem one_sub_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) : 1 - q ^ m ≠ 0 := by
  intro h
  have hqpow : q ^ m = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖q ^ m‖ = 1 := by rw [hqpow, norm_one]
  have hlt : ‖q ^ m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  exact lt_irrefl 1 (hnorm ▸ hlt)

private theorem qPochhammer_sq_self_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * (n + 1))) := by
  rw [TauCeti.qPochhammer_succ]
  congr 1
  have hpow : q ^ 2 * (q ^ 2) ^ n = q ^ (2 * (n + 1)) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow]

private theorem qPochhammer_neg_sq_sq_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 1) =
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n * (1 + q ^ (2 * (n + 1))) := by
  rw [TauCeti.qPochhammer_succ]
  congr 1
  have hpow : q ^ 2 * (q ^ 2) ^ n = q ^ (2 * (n + 1)) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [← hpow]
  ring

private theorem qPochhammer_sq_step_facts {K : Type*} [Field K] {q : K} {n : ℕ}
    (hpos : ∀ m, 1 ≤ m → m ≤ n + 2 → 1 + q ^ (2 * m) ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < n + 2 → 1 - q ^ (2 * m) ≠ 0) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 ∧
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n ≠ 0 ∧
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 1) ≠ 0 ∧
      1 + q ^ (2 * (n + 1)) ≠ 0 ∧
      1 + q ^ (2 * (n + 2)) ≠ 0 ∧
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * (n + 1))) ∧
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 1) =
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n * (1 + q ^ (2 * (n + 1))) ∧
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 2) =
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 1) * (1 + q ^ (2 * (n + 2))) :=
  ⟨qPochhammer_sq_self_ne_zero fun m hm1 hmn ↦ hneg m hm1 (by omega),
   qPochhammer_neg_sq_sq_ne_zero fun m hm1 hmn ↦ hpos m hm1 (by omega),
   qPochhammer_neg_sq_sq_ne_zero fun m hm1 hmn ↦ hpos m hm1 (by omega),
   hpos (n + 1) (by omega) (by omega),
   hpos (n + 2) (by omega) le_rfl,
   qPochhammer_sq_self_succ q n,
   qPochhammer_neg_sq_sq_succ q n,
   qPochhammer_neg_sq_sq_succ q (n + 1)⟩

private theorem qPochSq_sum_succ {K : Type*} [Field K] (q : K) (n : ℕ) (w : ℕ → K) :
    ∑ j ∈ Finset.range (n + 1),
      w j * (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 2 - j - 2) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 2 - j - 2)) =
      ∑ m ∈ Finset.range n,
        w (m + 1) * (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n - 1 - m) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n - 1 - m)) +
      w 0 * (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hexp : n + 2 - (m + 1) - 2 = n - 1 - m := by omega
  rw [hexp]

end NonvanishingHelpers

/-! ### Closed Form for `\overline{P}_k(q)` -/

section PBarClosedForm

variable {K : Type*} [Field K]

private theorem qPochhammer_neg_mul_succ_eq (q : K) (n : ℕ) :
    TauCeti.qPochhammer (-q) q n * (1 + q ^ (n + 1)) =
      (1 + q) * TauCeti.qPochhammer (-(q ^ 2)) q n := by
  have h1 : TauCeti.qPochhammer (-q) q (n + 1) =
      TauCeti.qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
    rw [TauCeti.qPochhammer_succ]
    congr 1
    rw [pow_succ']
    ring
  have h2 : TauCeti.qPochhammer (-q) q (n + 1) =
      (1 + q) * TauCeti.qPochhammer (-(q ^ 2)) q n := by
    rw [TauCeti.qPochhammer_succ_left]
    have hsq : -q * q = -(q ^ 2) := by ring
    rw [hsq, sub_neg_eq_add]
  exact h1.symm.trans h2

private theorem pBarClosed_one {q : K} (h1 : 1 + q ≠ 0) : pBarClosed 1 q = 1 := by
  rw [pBarClosed_def]
  simp [div_self h1]

private theorem pBarClosed_succ_succ (n : ℕ) {q : K}
    (hpos : ∀ m, 1 ≤ m → m ≤ n + 2 → 1 + q ^ m ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < n + 2 → 1 - q ^ m ≠ 0) :
    pBarClosed (n + 2) q =
      ((q ^ (n + 1) - 1) * pBarClosed (n + 1) q + q ^ (n + 1) * (1 + q)) /
        (1 + q ^ (n + 2)) := by
  set P := TauCeti.qPochhammer q q n
  set Q := TauCeti.qPochhammer (-(q ^ 2)) q n
  set R := TauCeti.qPochhammer (-q) q n
  set S : K := ∑ m ∈ Finset.range n,
    (-1 : K) ^ m * q ^ (n - 1 - m) *
      (TauCeti.qPochhammer (-q) q (n - 1 - m) / TauCeti.qPochhammer q q (n - 1 - m))
  have hP_ne : P ≠ 0 := qPochhammer_self_ne_zero fun m hm1 hmn ↦ hneg m hm1 (by omega)
  have hQ_ne : Q ≠ 0 := qPochhammer_neg_sq_ne_zero fun m hm2 hmn ↦ hpos m (by omega) (by omega)
  have h1n : 1 + q ^ (n + 1) ≠ 0 := hpos (n + 1) (by omega) (by omega)
  have h2n : 1 + q ^ (n + 2) ≠ 0 := hpos (n + 2) (by omega) le_rfl
  have hP_succ : TauCeti.qPochhammer q q (n + 1) = P * (1 - q ^ (n + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  have hQ_succ : TauCeti.qPochhammer (-(q ^ 2)) q (n + 1) = Q * (1 + q ^ (n + 2)) := by
    rw [TauCeti.qPochhammer_succ]
    congr 1
    have hpow : q ^ (n + 2) = q ^ 2 * q ^ n := by rw [add_comm, pow_add]
    rw [hpow]
    ring
  have hR_rel : R * (1 + q ^ (n + 1)) = (1 + q) * Q := qPochhammer_neg_mul_succ_eq q n
  have hsum_split :
      ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ j * q ^ (n + 2 - j - 2) *
          (TauCeti.qPochhammer (-q) q (n + 2 - j - 2) /
            TauCeti.qPochhammer q q (n + 2 - j - 2)) =
        -S + q ^ n * (R / P) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : n + 2 - (m + 1) - 2 = n - 1 - m := by omega
    rw [hexp, pow_succ]
    ring
  have hp_prev :
      pBarClosed (n + 1) q = q ^ n * (1 + q) / (1 + q ^ (n + 1)) - P / Q * S := by
    rw [pBarClosed_def]
    simp only [Nat.add_sub_cancel]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : n + 1 - m - 2 = n - 1 - m := by omega
    rw [hexp]
  have hS_eq : P / Q * S = q ^ n * (1 + q) / (1 + q ^ (n + 1)) - pBarClosed (n + 1) q := by
    linear_combination hp_prev
  rw [pBarClosed_def]
  simp only [show n + 2 - 1 = n + 1 by omega]
  rw [hsum_split, hP_succ, hQ_succ]
  have hPQ_S :
      P * (1 - q ^ (n + 1)) / (Q * (1 + q ^ (n + 2))) * (-S) =
        -((1 - q ^ (n + 1)) / (1 + q ^ (n + 2))) * (P / Q * S) := by
    field_simp
  have hPQ_0 :
      P * (1 - q ^ (n + 1)) / (Q * (1 + q ^ (n + 2))) * (q ^ n * (R / P)) =
        q ^ n * (1 - q ^ (n + 1)) * (1 + q) / ((1 + q ^ (n + 1)) * (1 + q ^ (n + 2))) := by
    field_simp
    linear_combination q ^ n * (1 - q ^ (n + 1)) * hR_rel
  rw [mul_add (P * (1 - q ^ (n + 1)) / (Q * (1 + q ^ (n + 2)))), hPQ_S, hPQ_0, hS_eq]
  field_simp
  ring

/-- Closed rational formula for `\overline{P}_k(q)` over any field, under the nonvanishing
hypotheses `1 + q^m ≠ 0` (`1 ≤ m ≤ k`) and `1 - q^m ≠ 0` (`1 ≤ m < k`). -/
theorem pBar_eq_pBarClosed {k : ℕ} (hk : 1 ≤ k) {q : K}
    (hpos : ∀ m, 1 ≤ m → m ≤ k → 1 + q ^ m ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < k → 1 - q ^ m ≠ 0) :
    pBar k q = pBarClosed k q := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨n, rfl⟩
  induction n with
  | zero =>
    rw [pBar_one, pBarClosed_one (by simpa using hpos 1 le_rfl le_rfl)]
  | succ n ih =>
    rw [pBar_succ_succ, pBarClosed_succ_succ n hpos hneg,
      ih (by omega) (fun m hm1 hmn ↦ hpos m hm1 (by omega))
        (fun m hm1 hmn ↦ hneg m hm1 (by omega))]

/-- Closed rational formula for `\overline{P}_k(q)` on the open unit disk `‖q‖ < 1` of any
normed field. -/
theorem pBar_eq_pBarClosed_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    pBar k q = pBarClosed k q :=
  pBar_eq_pBarClosed hk
    (fun _ hm _ ↦ one_add_pow_ne_zero_of_norm_lt_one hq hm)
    (fun _ hm _ ↦ one_sub_pow_ne_zero_of_norm_lt_one hq hm)

end PBarClosedForm

/-! ### Closed Forms for `\overline{V}_k(q)` and `\overline{W}_k(q)` -/

section VWBarClosedForm

variable {K : Type*} [Field K]

private theorem vBarClosed_one {q : K} (h2 : 1 + q ^ 2 ≠ 0) : vBarClosed 1 q = 2 * q := by
  rw [vBarClosed_def]
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_one,
    mul_one]
  field_simp

private theorem vBarClosed_succ_succ (n : ℕ) {q : K}
    (hpos : ∀ m, 1 ≤ m → m ≤ n + 2 → 1 + q ^ (2 * m) ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < n + 2 → 1 - q ^ (2 * m) ≠ 0) :
    vBarClosed (n + 2) q =
      ((q ^ (2 * n + 3) - q) * vBarClosed (n + 1) q + 2 * q ^ (n + 2) * (1 + q ^ 2)) /
        (1 + q ^ (2 * (n + 2))) := by
  set P := TauCeti.qPochhammer (q ^ 2) (q ^ 2) n
  set Q := TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n
  set Q1 := TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 1)
  obtain ⟨hP, hQ, hQ1, h1n, h2n, hP_succ, hQ1_eq, hQ2_eq⟩ := qPochhammer_sq_step_facts hpos hneg
  set S : K := ∑ m ∈ Finset.range n,
    (-1 : K) ^ (m + 1) *
      (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n - 1 - m) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n - 1 - m))
  have hsum_split :
      ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ (j + 1) *
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 2 - j - 2) /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 2 - j - 2)) =
        -S - Q / P := by
    rw [qPochSq_sum_succ q n (fun j ↦ (-1 : K) ^ (j + 1))]
    simp only [zero_add, pow_one, neg_one_mul]
    rw [← sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pow_succ]; ring
  have hv_prev :
      vBarClosed (n + 1) q =
        (1 + q ^ 2) *
          (2 * q ^ (n + 1) / (1 + q ^ (2 * (n + 1))) +
            2 * q ^ (n + 1) * (P / Q1) * S) := by
    rw [vBarClosed_def]
    simp only [Nat.add_sub_cancel]
    congr 3
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : n + 1 - m - 2 = n - 1 - m := by omega
    rw [hexp]
  have hS_eq :
      (1 + q ^ 2) * (2 * q ^ (n + 1) * (P / Q1) * S) =
        vBarClosed (n + 1) q - (1 + q ^ 2) * (2 * q ^ (n + 1) / (1 + q ^ (2 * (n + 1)))) := by
    linear_combination -hv_prev
  have hpow_step : q ^ (n + 2) = q * q ^ (n + 1) := by rw [pow_succ']
  have hpow_rec : q ^ (2 * n + 3) = q * q ^ (2 * (n + 1)) := by ring
  rw [vBarClosed_def]
  simp only [show n + 2 - 1 = n + 1 by omega]
  rw [hsum_split, hP_succ, hQ2_eq]
  have hsplit_all :
      (1 + q ^ 2) *
        (2 * q ^ (n + 2) / (1 + q ^ (2 * (n + 2))) +
          2 * q ^ (n + 2) * (P * (1 - q ^ (2 * (n + 1))) / (Q1 * (1 + q ^ (2 * (n + 2))))) *
            (-S - Q / P)) =
      (1 + q ^ 2) * (2 * q ^ (n + 2) / (1 + q ^ (2 * (n + 2)))) -
        q * ((1 - q ^ (2 * (n + 1))) / (1 + q ^ (2 * (n + 2)))) *
          ((1 + q ^ 2) * (2 * q ^ (n + 1) * (P / Q1) * S)) -
        (1 + q ^ 2) *
          (2 * q ^ (n + 2) * (1 - q ^ (2 * (n + 1))) /
            ((1 + q ^ (2 * (n + 1))) * (1 + q ^ (2 * (n + 2))))) := by
    rw [hpow_step, show Q1 = Q * (1 + q ^ (2 * (n + 1))) from hQ1_eq]
    field_simp [show P ≠ 0 from hP, show Q ≠ 0 from hQ]
    ring
  rw [hsplit_all, hS_eq, hpow_step, hpow_rec]
  field_simp
  ring

/-- Closed rational formula for `\overline{V}_k(q)` over any field, under the nonvanishing
hypotheses `1 + q^{2m} ≠ 0` (`1 ≤ m ≤ k`) and `1 - q^{2m} ≠ 0` (`1 ≤ m < k`). -/
theorem vBar_eq_vBarClosed {k : ℕ} (hk : 1 ≤ k) {q : K}
    (hpos : ∀ m, 1 ≤ m → m ≤ k → 1 + q ^ (2 * m) ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < k → 1 - q ^ (2 * m) ≠ 0) :
    vBar k q = vBarClosed k q := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨n, rfl⟩
  induction n with
  | zero =>
    rw [vBar_one, vBarClosed_one (by simpa using hpos 1 le_rfl le_rfl)]
  | succ n ih =>
    rw [vBar_succ_succ, vBarClosed_succ_succ n hpos hneg,
      ih (by omega) (fun m hm1 hmn ↦ hpos m hm1 (by omega))
        (fun m hm1 hmn ↦ hneg m hm1 (by omega))]

/-- Closed rational formula for `\overline{V}_k(q)` on the open unit disk `‖q‖ < 1` of any
normed field. -/
theorem vBar_eq_vBarClosed_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    vBar k q = vBarClosed k q :=
  vBar_eq_vBarClosed hk
    (fun _ hm _ ↦ one_add_pow_ne_zero_of_norm_lt_one hq (by omega))
    (fun _ hm _ ↦ one_sub_pow_ne_zero_of_norm_lt_one hq (by omega))

private theorem wBarClosed_one (q : K) : wBarClosed 1 q = q / (1 + q ^ 2) := by
  rw [wBarClosed_def]
  simp

private theorem wBarClosed_succ_succ (n : ℕ) {q : K} (hq0 : q ≠ 0)
    (hpos : ∀ m, 1 ≤ m → m ≤ n + 2 → 1 + q ^ (2 * m) ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < n + 2 → 1 - q ^ (2 * m) ≠ 0) :
    wBarClosed (n + 2) q =
      ((q ^ (2 * n + 3) - q) * wBarClosed (n + 1) q + q ^ (2 * n + 3)) /
        (1 + q ^ (2 * (n + 2))) := by
  set S : K := ∑ m ∈ Finset.range n,
    ((-1 : K) ^ (m + 1) / q ^ m) *
      (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n - 1 - m) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n - 1 - m))
  obtain ⟨hP, hQ, hQ1, h1n, h2n, hP_succ, hQ1_eq, hQ2_eq⟩ := qPochhammer_sq_step_facts hpos hneg
  set P := TauCeti.qPochhammer (q ^ 2) (q ^ 2) n
  set Q := TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n
  set Q1 := TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 1)
  have hsum_split :
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : K) ^ (j + 1) / q ^ j) *
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 2 - j - 2) /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 2 - j - 2)) =
        -(1 / q) * S - Q / P := by
    rw [qPochSq_sum_succ q n (fun j ↦ (-1 : K) ^ (j + 1) / q ^ j)]
    simp only [zero_add, pow_one, pow_zero, div_one, neg_one_mul]
    rw [← sub_eq_add_neg]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pow_succ (-1 : K), pow_succ' q m]
    field_simp
  have hw_prev :
      wBarClosed (n + 1) q =
        q ^ (2 * n + 1) / (1 + q ^ (2 * (n + 1))) + q ^ (2 * n) * (P / Q1) * S := by
    rw [wBarClosed_def]
    simp only [Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show 2 * (n + 1) - 2 = 2 * n by omega]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : n + 1 - m - 2 = n - 1 - m := by omega
    rw [hexp]
  have hS_eq :
      q ^ (2 * n) * (P / Q1) * S =
        wBarClosed (n + 1) q - q ^ (2 * n + 1) / (1 + q ^ (2 * (n + 1))) := by
    linear_combination -hw_prev
  have hpow2 : q ^ (2 * n + 2) = q ^ 2 * q ^ (2 * n) := by
    rw [add_comm, pow_add]
  have hpow1 : q ^ (2 * n + 1) = q * q ^ (2 * n) := by
    rw [pow_succ']
  have hpow3 : q ^ (2 * n + 3) = q * q ^ (2 * (n + 1)) := by ring
  rw [wBarClosed_def]
  simp only [show n + 2 - 1 = n + 1 by omega, show 2 * (n + 2) - 1 = 2 * n + 3 by omega,
    show 2 * (n + 2) - 2 = 2 * n + 2 by omega]
  rw [hsum_split, hP_succ, hQ2_eq]
  have hsplit_all :
      q ^ (2 * n + 3) / (1 + q ^ (2 * (n + 2))) +
        q ^ (2 * n + 2) * (P * (1 - q ^ (2 * (n + 1))) / (Q1 * (1 + q ^ (2 * (n + 2))))) *
          (-(1 / q) * S - Q / P) =
      q ^ (2 * n + 3) / (1 + q ^ (2 * (n + 2))) -
        q * ((1 - q ^ (2 * (n + 1))) / (1 + q ^ (2 * (n + 2)))) *
          (q ^ (2 * n) * (P / Q1) * S) -
        q ^ (2 * n + 2) * (1 - q ^ (2 * (n + 1))) /
          ((1 + q ^ (2 * (n + 1))) * (1 + q ^ (2 * (n + 2)))) := by
    rw [hpow2, hQ1_eq]
    field_simp
    ring
  rw [hsplit_all, hS_eq, hpow2, hpow1, hpow3]
  field_simp
  ring

/-- Closed rational formula for `\overline{W}_k(q)` over any field, under `q ≠ 0` and the
nonvanishing hypotheses `1 + q^{2m} ≠ 0` (`1 ≤ m ≤ k`) and `1 - q^{2m} ≠ 0` (`1 ≤ m < k`). -/
theorem wBar_eq_wBarClosed {k : ℕ} (hk : 1 ≤ k) {q : K} (hq0 : q ≠ 0)
    (hpos : ∀ m, 1 ≤ m → m ≤ k → 1 + q ^ (2 * m) ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < k → 1 - q ^ (2 * m) ≠ 0) :
    wBar k q = wBarClosed k q := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨n, rfl⟩
  induction n with
  | zero =>
    rw [wBar_one, wBarClosed_one]
  | succ n ih =>
    rw [wBar_succ_succ, wBarClosed_succ_succ n hq0 hpos hneg,
      ih (by omega) (fun m hm1 hmn ↦ hpos m hm1 (by omega))
        (fun m hm1 hmn ↦ hneg m hm1 (by omega))]

/-- Closed rational formula for `\overline{W}_k(q)` on the punctured open unit disk
`0 < ‖q‖ < 1` of any normed field. -/
theorem wBar_eq_wBarClosed_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    wBar k q = wBarClosed k q :=
  wBar_eq_wBarClosed hk hq0
    (fun _ hm _ ↦ one_add_pow_ne_zero_of_norm_lt_one hq (by omega))
    (fun _ hm _ ↦ one_sub_pow_ne_zero_of_norm_lt_one hq (by omega))

end VWBarClosedForm

/-! ### Closed Form for `\overline{T}_k(q)` -/

section TBarClosedForm

variable {K : Type*} [Field K]

private theorem tBarClosed_one (q : K) : tBarClosed 1 q = -(q * (1 + q)) / (1 + q ^ 2) := by
  rw [tBarClosed_def]
  simp [neg_div]

private theorem tBarClosed_succ_succ (n : ℕ) {q : K}
    (hpos : ∀ m, 1 ≤ m → m ≤ n + 2 → 1 + q ^ (2 * m) ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < n + 2 → 1 - q ^ (2 * m) ≠ 0) :
    tBarClosed (n + 2) q =
      ((q - q ^ (2 * n + 3)) * tBarClosed (n + 1) q - q ^ (2 * n + 3) * (1 + q)) /
        (1 + q ^ (2 * (n + 2))) := by
  set Q := TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n
  set P := TauCeti.qPochhammer (q ^ 2) (q ^ 2) n
  set Q1 := TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 1)
  obtain ⟨hP, hQ, hQ1, h1n, h2n, hP_succ, hQ1_eq, hQ2_eq⟩ := qPochhammer_sq_step_facts hpos hneg
  set S : K := ∑ m ∈ Finset.range n,
    q ^ (2 * n - m) *
      (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n - 1 - m) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n - 1 - m))
  have hsum_split :
      ∑ j ∈ Finset.range (n + 1),
        q ^ (2 * (n + 2) - j - 2) *
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 2 - j - 2) /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 2 - j - 2)) =
        q * S + q ^ (2 * n + 2) * (Q / P) := by
    rw [qPochSq_sum_succ q n (fun j ↦ q ^ (2 * (n + 2) - j - 2))]
    simp only [Nat.sub_zero, show 2 * (n + 2) - 2 = 2 * n + 2 by omega]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hexp1 : 2 * (n + 2) - (m + 1) - 2 = 2 * n - m + 1 := by omega
    rw [hexp1, pow_succ', mul_assoc]
  have ht_prev :
      tBarClosed (n + 1) q =
        -(q ^ (2 * n + 1) * (1 + q) / (1 + q ^ (2 * (n + 1)))) -
          (1 + q) * (P / Q1) * S := by
    rw [tBarClosed_def]
    simp only [Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp1 : 2 * (n + 1) - m - 2 = 2 * n - m := by omega
    have hexp2 : n + 1 - m - 2 = n - 1 - m := by omega
    rw [hexp1, hexp2]
  have hS_eq :
      -((1 + q) * (P / Q1) * S) =
        tBarClosed (n + 1) q + q ^ (2 * n + 1) * (1 + q) / (1 + q ^ (2 * (n + 1))) := by
    linear_combination -ht_prev
  have hpow2 : q ^ (2 * n + 2) = q * q ^ (2 * n + 1) := by rw [pow_succ']
  have hpow3 : q ^ (2 * n + 3) = q * q ^ (2 * (n + 1)) := by ring
  rw [tBarClosed_def]
  simp only [show n + 2 - 1 = n + 1 by omega, show 2 * (n + 2) - 1 = 2 * n + 3 by omega]
  rw [hsum_split, hP_succ, hQ2_eq]
  have hsplit_all :
      -(q ^ (2 * n + 3) * (1 + q) / (1 + q ^ (2 * (n + 2)))) -
        (1 + q) * (P * (1 - q ^ (2 * (n + 1))) / (Q1 * (1 + q ^ (2 * (n + 2))))) *
          (q * S + q ^ (2 * n + 2) * (Q / P)) =
      -(q ^ (2 * n + 3) * (1 + q) / (1 + q ^ (2 * (n + 2)))) +
        q * ((1 - q ^ (2 * (n + 1))) / (1 + q ^ (2 * (n + 2)))) *
          (-((1 + q) * (P / Q1) * S)) -
        q ^ (2 * n + 2) * (1 + q) * (1 - q ^ (2 * (n + 1))) /
          ((1 + q ^ (2 * (n + 1))) * (1 + q ^ (2 * (n + 2)))) := by
    rw [show Q1 = Q * (1 + q ^ (2 * (n + 1))) from hQ1_eq]
    field_simp [show P ≠ 0 from hP, show Q ≠ 0 from hQ]
    ring
  rw [hsplit_all, hS_eq, hpow2, hpow3]
  field_simp
  ring

/-- Closed rational formula for `\overline{T}_k(q)` over any field, under the nonvanishing
hypotheses `1 + q^{2m} ≠ 0` (`1 ≤ m ≤ k`) and `1 - q^{2m} ≠ 0` (`1 ≤ m < k`). -/
theorem tBar_eq_tBarClosed {k : ℕ} (hk : 1 ≤ k) {q : K}
    (hpos : ∀ m, 1 ≤ m → m ≤ k → 1 + q ^ (2 * m) ≠ 0)
    (hneg : ∀ m, 1 ≤ m → m < k → 1 - q ^ (2 * m) ≠ 0) :
    tBar k q = tBarClosed k q := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨n, rfl⟩
  induction n with
  | zero =>
    rw [tBar_one, tBarClosed_one]
  | succ n ih =>
    rw [tBar_succ_succ, tBarClosed_succ_succ n hpos hneg,
      ih (by omega) (fun m hm1 hmn ↦ hpos m hm1 (by omega))
        (fun m hm1 hmn ↦ hneg m hm1 (by omega))]

/-- Closed rational formula for `\overline{T}_k(q)` on the open unit disk `‖q‖ < 1` of any
normed field. -/
theorem tBar_eq_tBarClosed_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    tBar k q = tBarClosed k q :=
  tBar_eq_tBarClosed hk
    (fun _ hm _ ↦ one_add_pow_ne_zero_of_norm_lt_one hq (by omega))
    (fun _ hm _ ↦ one_sub_pow_ne_zero_of_norm_lt_one hq (by omega))

end TBarClosedForm

/-! ### Concrete Rational Non-Vacuity Checks at `q = 1 / 2` -/

section NonVacuity

private theorem norm_one_half_lt_one : ‖(1 / 2 : ℚ)‖ < 1 := by
  rw [← Rat.norm_cast_real]
  norm_num

/-- Non-vacuity check for the Andrews--Bachraoui closed formulas at `q = 1 / 2` for
`k = 1, 2, 3`. -/
theorem abPoly_closed_checks_one_half :
    (abPoly 1 (1 / 2 : ℚ) = abPolyOddClosed 1 (1 / 2 : ℚ) ∧ abPoly 1 (1 / 2 : ℚ) = 1) ∧
      (abPoly 2 (1 / 2 : ℚ) = abPolyEvenClosed 1 (1 / 2 : ℚ) ∧ abPoly 2 (1 / 2 : ℚ) = 0) ∧
      (abPoly 3 (1 / 2 : ℚ) = abPolyOddClosed 2 (1 / 2 : ℚ) ∧ abPoly 3 (1 / 2 : ℚ) = 1 / 4) ∧
      (abPoly 4 (1 / 2 : ℚ) = abPolyEvenClosed 2 (1 / 2 : ℚ) ∧
        abPoly 4 (1 / 2 : ℚ) = -(3 / 32)) ∧
      (abPoly 5 (1 / 2 : ℚ) = abPolyOddClosed 3 (1 / 2 : ℚ) ∧
        abPoly 5 (1 / 2 : ℚ) = 77 / 512) ∧
      (abPoly 6 (1 / 2 : ℚ) = abPolyEvenClosed 3 (1 / 2 : ℚ) ∧
        abPoly 6 (1 / 2 : ℚ) = -(1875 / 16384)) := by
  have h1 := theorem_1_2 1 (by omega) (1 / 2 : ℚ)
  have h2 := theorem_1_2 2 (by omega) (1 / 2 : ℚ)
  have h3 := theorem_1_2 3 (by omega) (1 / 2 : ℚ)
  have hv1 : abPoly 1 (1 / 2 : ℚ) = 1 := abPoly_one _
  have hv2 : abPoly 2 (1 / 2 : ℚ) = 0 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, abPoly_succ_succ, hv1]; norm_num
  have hv3 : abPoly 3 (1 / 2 : ℚ) = 1 / 4 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, abPoly_succ_succ, show (1 + 1 : ℕ) = 2 from rfl, hv2]
    norm_num
  have hv4 : abPoly 4 (1 / 2 : ℚ) = -(3 / 32) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, abPoly_succ_succ, show (2 + 1 : ℕ) = 3 from rfl, hv3]
    norm_num
  have hv5 : abPoly 5 (1 / 2 : ℚ) = 77 / 512 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, abPoly_succ_succ, show (3 + 1 : ℕ) = 4 from rfl, hv4]
    norm_num
  have hv6 : abPoly 6 (1 / 2 : ℚ) = -(1875 / 16384) := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, abPoly_succ_succ, show (4 + 1 : ℕ) = 5 from rfl, hv5]
    norm_num
  exact ⟨⟨h1.1, hv1⟩, ⟨h1.2, hv2⟩, ⟨h2.1, hv3⟩, ⟨h2.2, hv4⟩, ⟨h3.1, hv5⟩, ⟨h3.2, hv6⟩⟩

/-- Non-vacuity check for the `\overline{P}_k(q)` closed formula at `q = 1 / 2` for
`k = 1, 2, 3`. -/
theorem pBar_closed_checks_one_half :
    (pBar 1 (1 / 2 : ℚ) = pBarClosed 1 (1 / 2 : ℚ) ∧ pBar 1 (1 / 2 : ℚ) = 1) ∧
      (pBar 2 (1 / 2 : ℚ) = pBarClosed 2 (1 / 2 : ℚ) ∧ pBar 2 (1 / 2 : ℚ) = 1 / 5) ∧
      (pBar 3 (1 / 2 : ℚ) = pBarClosed 3 (1 / 2 : ℚ) ∧ pBar 3 (1 / 2 : ℚ) = 1 / 5) := by
  have hv1 : pBar 1 (1 / 2 : ℚ) = 1 := pBar_one _
  have hv2 : pBar 2 (1 / 2 : ℚ) = 1 / 5 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, pBar_succ_succ, hv1]; norm_num
  have hv3 : pBar 3 (1 / 2 : ℚ) = 1 / 5 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pBar_succ_succ, show (1 + 1 : ℕ) = 2 from rfl, hv2]
    norm_num
  exact ⟨⟨pBar_eq_pBarClosed_of_norm_lt_one (by omega) norm_one_half_lt_one, hv1⟩,
    ⟨pBar_eq_pBarClosed_of_norm_lt_one (by omega) norm_one_half_lt_one, hv2⟩,
    ⟨pBar_eq_pBarClosed_of_norm_lt_one (by omega) norm_one_half_lt_one, hv3⟩⟩

/-- Non-vacuity check for the `\overline{V}_k(q)` closed formula at `q = 1 / 2` for
`k = 1, 2, 3`. -/
theorem vBar_closed_checks_one_half :
    (vBar 1 (1 / 2 : ℚ) = vBarClosed 1 (1 / 2 : ℚ) ∧ vBar 1 (1 / 2 : ℚ) = 1) ∧
      (vBar 2 (1 / 2 : ℚ) = vBarClosed 2 (1 / 2 : ℚ) ∧ vBar 2 (1 / 2 : ℚ) = 4 / 17) ∧
      (vBar 3 (1 / 2 : ℚ) = vBarClosed 3 (1 / 2 : ℚ) ∧ vBar 3 (1 / 2 : ℚ) = 44 / 221) := by
  have hv1 : vBar 1 (1 / 2 : ℚ) = 1 := by rw [vBar_one]; norm_num
  have hv2 : vBar 2 (1 / 2 : ℚ) = 4 / 17 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, vBar_succ_succ, hv1]; norm_num
  have hv3 : vBar 3 (1 / 2 : ℚ) = 44 / 221 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, vBar_succ_succ, show (1 + 1 : ℕ) = 2 from rfl, hv2]
    norm_num
  exact ⟨⟨vBar_eq_vBarClosed_of_norm_lt_one (by omega) norm_one_half_lt_one, hv1⟩,
    ⟨vBar_eq_vBarClosed_of_norm_lt_one (by omega) norm_one_half_lt_one, hv2⟩,
    ⟨vBar_eq_vBarClosed_of_norm_lt_one (by omega) norm_one_half_lt_one, hv3⟩⟩

/-- Non-vacuity check for the `\overline{W}_k(q)` closed formula at `q = 1 / 2` for
`k = 1, 2, 3`. -/
theorem wBar_closed_checks_one_half :
    (wBar 1 (1 / 2 : ℚ) = wBarClosed 1 (1 / 2 : ℚ) ∧ wBar 1 (1 / 2 : ℚ) = 2 / 5) ∧
      (wBar 2 (1 / 2 : ℚ) = wBarClosed 2 (1 / 2 : ℚ) ∧ wBar 2 (1 / 2 : ℚ) = -(2 / 85)) ∧
      (wBar 3 (1 / 2 : ℚ) = wBarClosed 3 (1 / 2 : ℚ) ∧ wBar 3 (1 / 2 : ℚ) = 46 / 1105) := by
  have hq0 : (1 / 2 : ℚ) ≠ 0 := by norm_num
  have hv1 : wBar 1 (1 / 2 : ℚ) = 2 / 5 := by rw [wBar_one]; norm_num
  have hv2 : wBar 2 (1 / 2 : ℚ) = -(2 / 85) := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, wBar_succ_succ, hv1]; norm_num
  have hv3 : wBar 3 (1 / 2 : ℚ) = 46 / 1105 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, wBar_succ_succ, show (1 + 1 : ℕ) = 2 from rfl, hv2]
    norm_num
  exact ⟨⟨wBar_eq_wBarClosed_of_norm_lt_one (by omega) hq0 norm_one_half_lt_one, hv1⟩,
    ⟨wBar_eq_wBarClosed_of_norm_lt_one (by omega) hq0 norm_one_half_lt_one, hv2⟩,
    ⟨wBar_eq_wBarClosed_of_norm_lt_one (by omega) hq0 norm_one_half_lt_one, hv3⟩⟩

/-- Non-vacuity check for the `\overline{T}_k(q)` closed formula at `q = 1 / 2` for
`k = 1, 2, 3`. -/
theorem tBar_closed_checks_one_half :
    (tBar 1 (1 / 2 : ℚ) = tBarClosed 1 (1 / 2 : ℚ) ∧ tBar 1 (1 / 2 : ℚ) = -(3 / 5)) ∧
      (tBar 2 (1 / 2 : ℚ) = tBarClosed 2 (1 / 2 : ℚ) ∧ tBar 2 (1 / 2 : ℚ) = -(33 / 85)) ∧
      (tBar 3 (1 / 2 : ℚ) = tBarClosed 3 (1 / 2 : ℚ) ∧ tBar 3 (1 / 2 : ℚ) = -(249 / 1105)) := by
  have hv1 : tBar 1 (1 / 2 : ℚ) = -(3 / 5) := by rw [tBar_one]; norm_num
  have hv2 : tBar 2 (1 / 2 : ℚ) = -(33 / 85) := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, tBar_succ_succ, hv1]; norm_num
  have hv3 : tBar 3 (1 / 2 : ℚ) = -(249 / 1105) := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, tBar_succ_succ, show (1 + 1 : ℕ) = 2 from rfl, hv2]
    norm_num
  exact ⟨⟨tBar_eq_tBarClosed_of_norm_lt_one (by omega) norm_one_half_lt_one, hv1⟩,
    ⟨tBar_eq_tBarClosed_of_norm_lt_one (by omega) norm_one_half_lt_one, hv2⟩,
    ⟨tBar_eq_tBarClosed_of_norm_lt_one (by omega) norm_one_half_lt_one, hv3⟩⟩

end NonVacuity

end Papers.arxiv_2601_15601
