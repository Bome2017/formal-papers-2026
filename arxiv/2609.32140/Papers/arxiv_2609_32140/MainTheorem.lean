module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "Unit fractions with semiprime
   denominators: an elementary proof of Erdős Problem #306", arXiv:2609.32140,
   https://arxiv.org/abs/2609.32140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2609_32140.MajorArcs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems for Erdős Problem #306

This module formalizes Theorem `\ref{thm:small}` and Theorem `\ref{thm:main}` of Shisheng Li,
*Unit fractions with semiprime denominators: an elementary proof of Erdős Problem #306*
(`arXiv:2609.32140`).

## Main declarations

- `erdos_306_small_target`: Theorem `\ref{thm:small}` — for every `0 < a` and squarefree `b`
  with `(a : ℝ) / b ≤ eta` (`1 / 400`), there exists `y₀ ≥ 12` such that for every integer
  `y ≥ y₀`, `a / b` is a finite sum of distinct unit fractions `1 / (v * u)` with primes
  `v ≤ 2 * y^2 < y^8 < u ≤ y^9`.
- `erdos_306`: Theorem `\ref{thm:main}` — for every `0 < a` and squarefree `b`, there exists a
  finite set `S` of integers `n > 1`, each a product of two distinct primes, with
  `∑ n ∈ S, 1 / n = a / b`.
- `erdos_306_rat`: rational formulation of Theorem `\ref{thm:main}` for any `x : ℚ` with
  `0 < x` and `Squarefree x.den`.

## Source correspondence

- Section 3 (`thm:small`): `erdos_306_small_target` combines `exists_subset_modEq_int`
  (Proposition `\ref{prop:core}`) with `sum_inv_eq_of_modEq_int` (Section 4's congruence-to-equality
  argument).
- Section 1 (`thm:main`) & Section 3
  (`Proof of Theorem~\ref{thm:main} from Theorem~\ref{thm:small}`): `erdos_306` and
  `erdos_306_rat` split `a / b` into `q` equal parts `a / (b * q)` for a large prime `q ∤ b` and
  apply `erdos_306_small_target` at a rapidly increasing sequence of scales `y_i` so that the
  resulting semiprime sets are pairwise disjoint. Because `PrimeBounds.chebyshev_bounds` proves the
  dyadic prime-counting bound unconditionally under standard Lean axioms, `erdos_306` and
  `erdos_306_rat` hold unconditionally under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32140

open Finset

/-! ### Small-target representation theorem (Theorem 3.1) -/

/-- Small-target theorem (Theorem `\ref{thm:small}`): for `0 < a`, squarefree `b`, and
`(a : ℝ) / b ≤ eta` (`1 / 400`), there exists `y₀ ≥ 12` such that for every `y ≥ y₀`, `a / b` is
a finite sum of distinct unit fractions `1 / (v * u)` where `v` and `u` are primes satisfying
`v ≤ 2 * y ^ 2 < y ^ 8 < u ≤ y ^ 9`. -/
theorem erdos_306_small_target {a b : ℕ} (ha : 0 < a) (hb : Squarefree b)
    (htau : (a : ℝ) / b ≤ eta) :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      ∃ S : Finset ℕ,
        (∀ n ∈ S, ∃ v u : ℕ, v.Prime ∧ u.Prime ∧
          v ≤ 2 * y ^ 2 ∧ y ^ 8 < u ∧ u ≤ y ^ 9 ∧ n = v * u) ∧
        (∑ n ∈ S, (1 : ℚ) / n) = (a : ℚ) / b := by
  obtain ⟨y₀, hy₀, hcore⟩ := exists_subset_modEq_int ha hb htau
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  refine ⟨max y₀ (b + 1), le_trans hy₀ (le_max_left _ _), fun y hy ↦ ?_⟩
  have hy_y0 : y₀ ≤ y := le_trans (le_max_left _ _) hy
  have hy_b1 : b + 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy2 : 2 ≤ y := by omega
  have hy1 : 1 ≤ y := by omega
  have hbf : ∀ r ∈ b.primeFactors, r < y := fun r hr ↦
    lt_of_le_of_lt (Nat.le_of_dvd hb_pos (Nat.dvd_of_mem_primeFactors hr)) (by omega)
  obtain ⟨Y, _, _, hY_le, hmass, S, hS, k, hk⟩ := hcore y hy_y0
  have ha_q : (0 : ℚ) < (a : ℚ) / b := by positivity
  have hsum : (∑ n ∈ S, (1 : ℚ) / n) = (a : ℚ) / b :=
    sum_inv_eq_of_modEq_int hy2 hbf hmass ha_q htau hS ⟨k, hk⟩
  refine ⟨S, fun n hn ↦ ?_, hsum⟩
  rcases mem_edgeSet_iff.mp (hS hn) with ⟨v, hv, u, hu, rfl⟩
  have hv_p : v.Prime := prime_of_mem_smallSide hv
  have hu_p : u.Prime := prime_of_mem_largeSide hu
  have hv_le : v ≤ 2 * y ^ 2 := le_two_mul_sq_of_mem_smallSide hy1 hbf hv
  have hu_bounds := mem_largeSide_iff.mp hu
  exact ⟨v, u, hv_p, hu_p, hv_le, hu_bounds.1, le_trans hu_bounds.2.1 hY_le, rfl⟩

/-! ### Main theorem for Erdős Problem #306 (Theorem 1.1) -/

private def scaleSeq (y₀ : ℕ) : ℕ → ℕ
  | 0 => y₀
  | i + 1 => (scaleSeq y₀ i) ^ 2 + 1

private lemma scaleSeq_ge_base {y₀ : ℕ} (hy₀ : 2 ≤ y₀) : ∀ i : ℕ, y₀ ≤ scaleSeq y₀ i
  | 0 => le_rfl
  | i + 1 => by
      have ih := scaleSeq_ge_base hy₀ i
      have hi2 : 2 ≤ scaleSeq y₀ i := le_trans hy₀ ih
      have hsq : scaleSeq y₀ i ≤ (scaleSeq y₀ i) ^ 2 := Nat.le_self_pow (by norm_num) _
      rw [scaleSeq]
      omega

private lemma scaleSeq_pow_nine_lt_succ_pow_eight {y₀ : ℕ} (hy₀ : 2 ≤ y₀) (i : ℕ) :
    (scaleSeq y₀ i) ^ 9 < (scaleSeq y₀ (i + 1)) ^ 8 := by
  have hm2 : 2 ≤ scaleSeq y₀ i := le_trans hy₀ (scaleSeq_ge_base hy₀ i)
  have hm9_16 : (scaleSeq y₀ i) ^ 9 < (scaleSeq y₀ i) ^ 16 :=
    Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hm16_eq : (scaleSeq y₀ i) ^ 16 = ((scaleSeq y₀ i) ^ 2) ^ 8 := by ring
  have hlt_succ : (scaleSeq y₀ i) ^ 2 < (scaleSeq y₀ i) ^ 2 + 1 := Nat.lt_succ_self _
  have hpow8 : ((scaleSeq y₀ i) ^ 2) ^ 8 < ((scaleSeq y₀ i) ^ 2 + 1) ^ 8 :=
    Nat.pow_lt_pow_left hlt_succ (by norm_num)
  rw [scaleSeq]
  exact lt_trans (hm9_16.trans_eq hm16_eq) hpow8

private lemma scaleSeq_pow_eight_mono {y₀ : ℕ} (hy₀ : 2 ≤ y₀) :
    ∀ {a b : ℕ}, a ≤ b → (scaleSeq y₀ a) ^ 8 ≤ (scaleSeq y₀ b) ^ 8 := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
      have hm2 : 2 ≤ scaleSeq y₀ m := le_trans hy₀ (scaleSeq_ge_base hy₀ m)
      have hle : scaleSeq y₀ m ≤ scaleSeq y₀ (m + 1) := by
        have hsq : scaleSeq y₀ m ≤ (scaleSeq y₀ m) ^ 2 := Nat.le_self_pow (by norm_num) _
        rw [scaleSeq]
        omega
      exact le_trans ih (Nat.pow_le_pow_left hle 8)

private lemma scaleSeq_pow_nine_lt_of_lt {y₀ : ℕ} (hy₀ : 2 ≤ y₀) {i j : ℕ} (hij : i < j) :
    (scaleSeq y₀ i) ^ 9 < (scaleSeq y₀ j) ^ 8 :=
  lt_of_lt_of_le (scaleSeq_pow_nine_lt_succ_pow_eight hy₀ i)
    (scaleSeq_pow_eight_mono hy₀ hij)

/-- Main theorem (Theorem `\ref{thm:main}`, Erdős Problem #306): for every positive rational
`a / b` (`0 < a`) with `b` squarefree, there exists a finite set `S` of integers `> 1`, each a
product of two distinct primes, such that `∑ n ∈ S, 1 / n = a / b`. -/
theorem erdos_306 {a b : ℕ} (ha : 0 < a) (hb : Squarefree b) :
    ∃ S : Finset ℕ,
      (∀ n ∈ S, 1 < n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) ∧
      (∑ n ∈ S, (1 : ℚ) / n) = (a : ℚ) / b := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (a * b) (400 * a) + 1)
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  have hq_gt_b : b < q := by
    have h1 : b ≤ a * b := Nat.le_mul_of_pos_left b ha
    have h2 : a * b ≤ max (a * b) (400 * a) := le_max_left _ _
    omega
  have hq_ndvd_b : ¬ (q ∣ b) := Nat.not_dvd_of_pos_of_lt hb_pos hq_gt_b
  have hcop_qb : Nat.Coprime q b := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_b
  have hsq_bq : Squarefree (b * q) := by
    refine squarefree_mul_iff.mpr ⟨?_, hb, hq_prime.squarefree⟩
    intro d hdb hdq
    exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp (hcop_qb.symm ▸ Nat.dvd_gcd hdb hdq))
  have htau_bq : (a : ℝ) / ((b * q : ℕ) : ℝ) ≤ eta := by
    rw [eta_eq]
    have h400_max : 400 * a ≤ max (a * b) (400 * a) := le_max_right _ _
    have h400a : 400 * a ≤ q := by omega
    have h400_bq : 400 * a ≤ b * q := by
      calc
        400 * a ≤ q := h400a
        _ ≤ b * q := Nat.le_mul_of_pos_left q hb_pos
    have h400_r : (400 : ℝ) * a ≤ ((b * q : ℕ) : ℝ) := by exact_mod_cast h400_bq
    have hb_r : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
    have hq_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_prime.pos
    have hbq_r : (0 : ℝ) < ((b * q : ℕ) : ℝ) := by
      push_cast
      exact mul_pos hb_r hq_r
    rw [div_le_div_iff₀ hbq_r (by norm_num)]
    linarith
  obtain ⟨y₀, hy₀, hsmall⟩ := erdos_306_small_target ha hsq_bq htau_bq
  have hy₀_2 : 2 ≤ y₀ := by omega
  have hex_S : ∀ i : ℕ, ∃ S : Finset ℕ,
      (∀ n ∈ S, ∃ v u : ℕ, v.Prime ∧ u.Prime ∧
        v ≤ 2 * (scaleSeq y₀ i) ^ 2 ∧ (scaleSeq y₀ i) ^ 8 < u ∧
        u ≤ (scaleSeq y₀ i) ^ 9 ∧ n = v * u) ∧
      (∑ n ∈ S, (1 : ℚ) / n) = (a : ℚ) / ((b * q : ℕ) : ℚ) :=
    fun i ↦ hsmall (scaleSeq y₀ i) (scaleSeq_ge_base hy₀_2 i)
  choose S_fn hS_prop hS_sum using hex_S
  have hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S_fn i) (S_fn j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Finset.disjoint_left]
    intro n hni hnj
    rcases hS_prop i n hni with ⟨v₁, u₁, hv₁, hu₁, hv₁_le, hu₁_gt, hu₁_le, rfl⟩
    rcases hS_prop j (v₁ * u₁) hnj with ⟨v₂, u₂, _, hu₂, _, hu₂_gt, _, heq⟩
    have hdvd : u₂ ∣ v₁ * u₁ := ⟨v₂, by rw [heq, mul_comm]⟩
    have hsep_lt : (scaleSeq y₀ i) ^ 9 < (scaleSeq y₀ j) ^ 8 :=
      scaleSeq_pow_nine_lt_of_lt hy₀_2 hlt
    have h2yi : 2 * (scaleSeq y₀ i) ^ 2 < (scaleSeq y₀ i) ^ 8 := by
      have hyi : 2 ≤ scaleSeq y₀ i := le_trans hy₀_2 (scaleSeq_ge_base hy₀_2 i)
      have hpow6 : 2 < (scaleSeq y₀ i) ^ 6 := by
        calc
          2 < 2 ^ 6 := by norm_num
          _ ≤ (scaleSeq y₀ i) ^ 6 := Nat.pow_le_pow_left hyi 6
      calc
        2 * (scaleSeq y₀ i) ^ 2 < (scaleSeq y₀ i) ^ 6 * (scaleSeq y₀ i) ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hpow6 (by positivity)
        _ = (scaleSeq y₀ i) ^ 8 := by ring
    rcases hu₂.dvd_mul.mp hdvd with hdv | hdu
    · have hle := Nat.le_of_dvd hv₁.pos hdv
      omega
    · have hle := Nat.le_of_dvd hu₁.pos hdu
      omega
  refine ⟨(Finset.range q).biUnion S_fn, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_biUnion] at hn
    rcases hn with ⟨i, _, hni⟩
    rcases hS_prop i n hni with ⟨v, u, hv, hu, hv_le, hu_gt, _, rfl⟩
    have hyi : 2 ≤ scaleSeq y₀ i := le_trans hy₀_2 (scaleSeq_ge_base hy₀_2 i)
    have h2yi : 2 * (scaleSeq y₀ i) ^ 2 < (scaleSeq y₀ i) ^ 8 := by
      have hpow6 : 2 < (scaleSeq y₀ i) ^ 6 := by
        calc
          2 < 2 ^ 6 := by norm_num
          _ ≤ (scaleSeq y₀ i) ^ 6 := Nat.pow_le_pow_left hyi 6
      calc
        2 * (scaleSeq y₀ i) ^ 2 < (scaleSeq y₀ i) ^ 6 * (scaleSeq y₀ i) ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hpow6 (by positivity)
        _ = (scaleSeq y₀ i) ^ 8 := by ring
    have hvu_ne : v ≠ u := by omega
    have hv2 : 2 ≤ v := hv.two_le
    have hu2 : 2 ≤ u := hu.two_le
    have h1_lt : 1 < v * u := by nlinarith
    exact ⟨h1_lt, v, u, hv, hu, hvu_ne, rfl⟩
  · have hpair_set : ((Finset.range q : Finset ℕ) : Set ℕ).PairwiseDisjoint S_fn :=
      fun i _ j _ hij ↦ hdisj i j hij
    rw [Finset.sum_biUnion hpair_set]
    simp_rw [hS_sum]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
    push_cast
    field_simp

/-- Rational-number form of Theorem `\ref{thm:main}`: every positive rational `x : ℚ` with
squarefree denominator `x.den` is a finite sum of distinct unit fractions `1 / n` where each
`n > 1` is a product of two distinct primes. -/
theorem erdos_306_rat {x : ℚ} (hx : 0 < x) (hden : Squarefree x.den) :
    ∃ S : Finset ℕ,
      (∀ n ∈ S, 1 < n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) ∧
      (∑ n ∈ S, (1 : ℚ) / n) = x := by
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx
  have hnat_pos : 0 < x.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
  obtain ⟨S, hS_semiprime, hS_sum⟩ := erdos_306 hnat_pos hden
  refine ⟨S, hS_semiprime, ?_⟩
  rw [hS_sum]
  have hnum_eq : ((x.num.natAbs : ℕ) : ℚ) = (x.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  rw [hnum_eq, Rat.num_div_den]

end Papers.arxiv_2609_32140
