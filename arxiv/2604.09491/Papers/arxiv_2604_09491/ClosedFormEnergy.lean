module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "Graph Energy Maximisation
   for Integral Circulant Graphs of Order $n = p^2q^3$", arXiv:2604.09491,
   https://arxiv.org/abs/2604.09491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntegralCirculantSpectrum
public import Papers.arxiv_2604_09491.Defs
public import Papers.arxiv_2604_09491.KroneckerFactorisation

/-!
# Closed-Form Energy Formula for `ICG(p^2 q^3, D*)`

This module formalizes Section 3 (`sec:derivation`), Theorem 1.2 (`thm:formula`, equation
`eq:Emax`), and Table 3 (`tab:sample`) of `arXiv:2604.09491`:

1. **Multiplicative divisor-grid energy reduction**: rewrites `SimpleGraph.icgIntEnergy (p^2 q^3) D`
   as the totient-weighted sum over `{0, 1, 2} × {0, 1, 2, 3}`, and over `ℤ` via `pRamFactor` and
   `qRamFactor` for arbitrary proper-divisor subsets `S ⊆ properExpPairs`.
2. **Contribution `b ≤ 2`**: computes `|S_b(q)|` and `|α_a|` for primes `p, q` and proves the
   Kronecker-separated product sum `(5p^2 - 8p + 4)(q - 1)(3q^2 - 2q + 1)`.
3. **Contribution `b = 3`**: proves `q^3 - 2q^2 + 2q - 2 > 0` for primes `q ≥ 2`, evaluates the
   three `b = 3` absolute eigenvalues, and sums the `b = 3` totient-weighted terms.
4. **Theorem 1.2 (`thm:formula`) and Table 3 (`tab:sample`)**: proves
   `(SimpleGraph.icgGraph (p^2 q^3) (dStar p q)).energy = closedFormEnergy p q` for all distinct
   primes `(p, q)` (generalizing the odd-prime statement) and verifies all seven sample rows of
   Table 3.

## Main declarations

* `Papers.arxiv_2604_09491.icgIntEnergy_p2q3_eq_grid_sum`,
  `Papers.arxiv_2604_09491.icgIntEnergy_p2q3_int_eq_sum`: general `p^2 q^3` grid energy
  identities.
* `Papers.arxiv_2604_09491.energy_dStar_b_le_two_contribution`,
  `Papers.arxiv_2604_09491.energy_dStar_b_eq_three_contribution`: Section 3 separated
  contributions.
* `Papers.arxiv_2604_09491.icgIntEnergy_dStar_eq_closedForm`,
  `Papers.arxiv_2604_09491.energy_icgGraph_dStar`: Theorem 1.2 (`thm:formula`).
* `Papers.arxiv_2604_09491.table3_sample_energies`: Table 3 (`tab:sample`) exact values.

## Source correspondence

`icg_p2q3_arxiv__1_.tex` (`arXiv:2604.09491`):
* `\label{sec:derivation}`: `energy_dStar_b_le_two_contribution`,
  `energy_dStar_b_eq_three_contribution`.
* `\label{thm:formula}`: `icgIntEnergy_dStar_eq_closedForm`,
  `energy_icgGraph_dStar`.
* `\label{tab:sample}`: `table3_sample_energies`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_09491

/-! ### 1. Divisor-Grid Energy Reduction for `n = p^2 * q^3` -/

private lemma p2q3_div_expPair_totient {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : a ≤ 2) (hb : b ≤ 3) :
    (p ^ 2 * q ^ 3 / (p ^ a * q ^ b)).totient =
      (p ^ (2 - a)).totient * (q ^ (3 - b)).totient := by
  have hpos : 0 < p ^ a * q ^ b := mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  have hdiv : p ^ 2 * q ^ 3 / (p ^ a * q ^ b) = p ^ (2 - a) * q ^ (3 - b) := by
    refine Nat.div_eq_of_eq_mul_left hpos ?_
    calc p ^ 2 * q ^ 3
        = p ^ ((2 - a) + a) * q ^ ((3 - b) + b) := by
          rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
      _ = (p ^ (2 - a) * p ^ a) * (q ^ (3 - b) * q ^ b) := by rw [pow_add, pow_add]
      _ = p ^ (2 - a) * q ^ (3 - b) * (p ^ a * q ^ b) := by ring
  have hcop : (p ^ (2 - a)).Coprime (q ^ (3 - b)) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  rw [hdiv, Nat.totient_mul hcop]

/-- Divisor-grid decomposition of `SimpleGraph.icgIntEnergy (p^2 * q^3) D` over
`{0, 1, 2} × {0, 1, 2, 3}`. -/
theorem icgIntEnergy_p2q3_eq_grid_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (D : Set ℕ) [DecidablePred (· ∈ D)] :
    SimpleGraph.icgIntEnergy (p ^ 2 * q ^ 3) D =
      ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 4,
        (p ^ (2 - a)).totient * (q ^ (3 - b)).totient *
          (SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) D (p ^ a * q ^ b)).natAbs := by
  have hinj := expPairToDiv_injective hp hq hpq
  rw [SimpleGraph.icgIntEnergy_def, ← image_fullExpPairs_eq_divisors hp hq,
    Finset.sum_image (fun x _ y _ h ↦ hinj h), fullExpPairs_def, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have ha' : a ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have hb' : b ≤ 3 := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  rw [expPairToDiv_apply, p2q3_div_expPair_totient hp hq hpq ha' hb']

/-- Integer-valued grid energy identity for any exponent subset `S ⊆ properExpPairs` in terms of
`pRamFactor` and `qRamFactor`. -/
theorem icgIntEnergy_p2q3_int_eq_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ properExpPairs) :
    (SimpleGraph.icgIntEnergy (p ^ 2 * q ^ 3)
        ((S.image (expPairToDiv p q) : Finset ℕ) : Set ℕ) : ℤ) =
      ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 4,
        ((p ^ (2 - a)).totient : ℤ) * ((q ^ (3 - b)).totient : ℤ) *
          |∑ x ∈ S, pRamFactor p a x.1 * qRamFactor q b x.2| := by
  rw [icgIntEnergy_p2q3_eq_grid_sum hp hq hpq]
  simp only [Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [icgGraphEigenvalue_p2q3_eq_sum hp hq hpq hS a b]

/-- Integer-valued grid energy identity specialized to `dStar p q`. -/
theorem icgIntEnergy_dStar_eq_grid_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (SimpleGraph.icgIntEnergy (p ^ 2 * q ^ 3) (dStar p q) : ℤ) =
      ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 4,
        ((p ^ (2 - a)).totient : ℤ) * ((q ^ (3 - b)).totient : ℤ) *
          |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b)| := by
  rw [icgIntEnergy_p2q3_eq_grid_sum hp hq hpq]
  push_cast
  rfl

/-! ### 2. Totient Evaluations and Section 3 Separated Contributions -/

private lemma p_totient_table {p : ℕ} (hp : p.Prime) :
    ((p ^ (2 - 0)).totient : ℤ) = (p : ℤ) * ((p : ℤ) - 1) ∧
    ((p ^ (2 - 1)).totient : ℤ) = (p : ℤ) - 1 ∧
    ((p ^ (2 - 2)).totient : ℤ) = 1 := by
  have h2 : (p ^ 2).totient = p ^ 1 * (p - 1) := Nat.totient_prime_pow_succ hp 1
  have h1 : (p ^ 1).totient = p ^ 0 * (p - 1) := Nat.totient_prime_pow_succ hp 0
  refine ⟨?_, ?_, by simp⟩
  · change ((p ^ 2).totient : ℤ) = _; rw [h2]; push_cast [Nat.cast_sub hp.pos]; ring
  · change ((p ^ 1).totient : ℤ) = _; rw [h1]; push_cast [Nat.cast_sub hp.pos]; ring

private lemma q_totient_table {q : ℕ} (hq : q.Prime) :
    ((q ^ (3 - 0)).totient : ℤ) = (q : ℤ) ^ 2 * ((q : ℤ) - 1) ∧
    ((q ^ (3 - 1)).totient : ℤ) = (q : ℤ) * ((q : ℤ) - 1) ∧
    ((q ^ (3 - 2)).totient : ℤ) = (q : ℤ) - 1 ∧
    ((q ^ (3 - 3)).totient : ℤ) = 1 := by
  have h3 : (q ^ 3).totient = q ^ 2 * (q - 1) := Nat.totient_prime_pow_succ hq 2
  have h2 : (q ^ 2).totient = q ^ 1 * (q - 1) := Nat.totient_prime_pow_succ hq 1
  have h1 : (q ^ 1).totient = q ^ 0 * (q - 1) := Nat.totient_prime_pow_succ hq 0
  refine ⟨?_, ?_, ?_, by simp⟩
  · change ((q ^ 3).totient : ℤ) = _; rw [h3]; push_cast [Nat.cast_sub hq.pos]; ring
  · change ((q ^ 2).totient : ℤ) = _; rw [h2]; push_cast [Nat.cast_sub hq.pos]; ring
  · change ((q ^ 1).totient : ℤ) = _; rw [h1]; push_cast [Nat.cast_sub hq.pos]; ring

private lemma abs_altGeomSum_eval {q : ℕ} (hq : q.Prime) :
    |altGeomSum q 0| = 1 ∧ |altGeomSum q 1| = (q : ℤ) - 1 ∧
      |altGeomSum q 2| = (q : ℤ) ^ 2 - q + 1 := by
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
  refine ⟨by simp, ?_, ?_⟩
  · rw [altGeomSum_one, abs_of_nonpos (by linarith)]
    ring
  · rw [altGeomSum_two, abs_of_nonneg (by nlinarith)]
    ring

private lemma abs_alphaFactor_eval {p : ℕ} (hp : p.Prime) :
    |alphaFactor p 0| = 2 ∧ |alphaFactor p 1| = 2 * ((p : ℤ) - 1) ∧
      |alphaFactor p 2| = (p : ℤ) ^ 2 - 2 * p + 2 := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  refine ⟨by simp, ?_, ?_⟩
  · rw [alphaFactor_one, abs_of_nonneg (by linarith)]
  · rw [alphaFactor_two, abs_of_nonpos (by nlinarith)]
    ring

private lemma q_weighted_altGeomSum {q : ℕ} (hq : q.Prime) :
    ∑ b ∈ Finset.range 3, ((q ^ (3 - b)).totient : ℤ) * |altGeomSum q b| =
      ((q : ℤ) - 1) * (3 * (q : ℤ) ^ 2 - 2 * q + 1) := by
  rcases q_totient_table hq with ⟨ht0, ht1, ht2, _⟩
  rcases abs_altGeomSum_eval hq with ⟨hs0, hs1, hs2⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [ht0, ht1, ht2, hs0, hs1, hs2]
  ring

private lemma p_weighted_alphaFactor {p : ℕ} (hp : p.Prime) :
    ∑ a ∈ Finset.range 3, ((p ^ (2 - a)).totient : ℤ) * |alphaFactor p a| =
      5 * (p : ℤ) ^ 2 - 8 * p + 4 := by
  rcases p_totient_table hp with ⟨ht0, ht1, ht2⟩
  rcases abs_alphaFactor_eval hp with ⟨ha0, ha1, ha2⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [ht0, ht1, ht2, ha0, ha1, ha2]
  ring

/-- The `b ≤ 2` energy contribution for `dStar p q` equals
`(5p^2 - 8p + 4)(q - 1)(3q^2 - 2q + 1)`. -/
theorem energy_dStar_b_le_two_contribution {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
        ((p ^ (2 - a)).totient : ℤ) * ((q ^ (3 - b)).totient : ℤ) *
          |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b)| =
      (5 * (p : ℤ) ^ 2 - 8 * p + 4) * ((q : ℤ) - 1) * (3 * (q : ℤ) ^ 2 - 2 * q + 1) := by
  have hterm : ∀ a ∈ Finset.range 3, ∀ b ∈ Finset.range 3,
      ((p ^ (2 - a)).totient : ℤ) * ((q ^ (3 - b)).totient : ℤ) *
        |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b)| =
      (((p ^ (2 - a)).totient : ℤ) * |alphaFactor p a|) *
        (((q ^ (3 - b)).totient : ℤ) * |altGeomSum q b|) := by
    intro a ha b hb
    have ha' : a ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have hb' : b ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    rw [kronecker_factorisation_b_le_two hp hq hpq ha' hb', abs_mul]
    ring
  calc ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
          ((p ^ (2 - a)).totient : ℤ) * ((q ^ (3 - b)).totient : ℤ) *
            |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b)|
      = ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
          (((p ^ (2 - a)).totient : ℤ) * |alphaFactor p a|) *
            (((q ^ (3 - b)).totient : ℤ) * |altGeomSum q b|) :=
        Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hterm a ha b hb
    _ = (∑ a ∈ Finset.range 3, ((p ^ (2 - a)).totient : ℤ) * |alphaFactor p a|) *
          (∑ b ∈ Finset.range 3, ((q ^ (3 - b)).totient : ℤ) * |altGeomSum q b|) :=
        (Finset.sum_mul_sum _ _ _ _).symm
    _ = (5 * (p : ℤ) ^ 2 - 8 * p + 4) * (((q : ℤ) - 1) * (3 * (q : ℤ) ^ 2 - 2 * q + 1)) := by
        rw [p_weighted_alphaFactor hp, q_weighted_altGeomSum hq]
    _ = (5 * (p : ℤ) ^ 2 - 8 * p + 4) * ((q : ℤ) - 1) * (3 * (q : ℤ) ^ 2 - 2 * q + 1) := by
        ring

private lemma q_cubic_pos {q : ℕ} (hq : q.Prime) :
    0 < (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 2 * q - 2 := by
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
  nlinarith

/-- The `b = 3` energy contribution for `dStar p q` equals
`(p - 1)(2p - 1)(q^3 - 2q^2 + 2q - 2) + (p^2 - 2p + 2)(q - 1)(q^2 + 1) + (p - 1) q^3`. -/
theorem energy_dStar_b_eq_three_contribution {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∑ a ∈ Finset.range 3,
        ((p ^ (2 - a)).totient : ℤ) * ((q ^ (3 - 3)).totient : ℤ) *
          |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ 3)| =
      ((p : ℤ) - 1) * (2 * p - 1) * ((q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 2 * q - 2) +
        ((p : ℤ) ^ 2 - 2 * p + 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) +
        ((p : ℤ) - 1) * (q : ℤ) ^ 3 := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
  have hcub := q_cubic_pos hq
  rcases p_totient_table hp with ⟨ht0, ht1, _⟩
  have hlam0 := kronecker_factorisation_03 hp hq hpq
  have hlam1 := kronecker_factorisation_13 hp hq hpq
  have hlam2 := kronecker_factorisation_23 hp hq hpq
  have habs0 :
      |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (1 * q ^ 3)| =
        (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 2 * q - 2 := by
    rw [← pow_zero p, hlam0, abs_of_pos hcub]
  have habs1 :
      |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 1 * q ^ 3)| =
        ((p : ℤ) - 1) * ((q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 2 * q - 2) := by
    rw [hlam1, show ((p : ℤ) - 1) * (2 - 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2 - (q : ℤ) ^ 3) =
        -(((p : ℤ) - 1) * ((q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 2 * q - 2)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hcub.le)]
  have habs2 :
      |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 2 * q ^ 3)| =
        ((p : ℤ) ^ 2 - 2 * p + 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) +
          ((p : ℤ) - 1) * (q : ℤ) ^ 3 := by
    rw [hlam2, abs_of_pos]
    have h1 : 0 ≤ ((p : ℤ) ^ 2 - 2 * p + 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) :=
      mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by positivity)
    have h2 : 0 < ((p : ℤ) - 1) * (q : ℤ) ^ 3 := mul_pos (by linarith) (by positivity)
    linarith
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_self, pow_zero, Nat.totient_one, Nat.cast_one, mul_one]
  rw [ht0, ht1, habs0, habs1, habs2]
  ring

/-! ### 3. Theorem 1.2 (`thm:formula`) and Table 3 Sample Values (`tab:sample`) -/

/-- **Closed-form energy formula (`thm:formula`, integer energy form)**: for every pair of
distinct primes `(p, q)`, `SimpleGraph.icgIntEnergy (p^2 * q^3) (dStar p q)` equals
`closedFormEnergy p q`. -/
theorem icgIntEnergy_dStar_eq_closedForm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (SimpleGraph.icgIntEnergy (p ^ 2 * q ^ 3) (dStar p q) : ℤ) = closedFormEnergy p q := by
  rw [icgIntEnergy_dStar_eq_grid_sum hp hq hpq]
  have hsplit : ∀ a : ℕ,
      (∑ b ∈ Finset.range 4, ((p ^ (2 - a)).totient : ℤ) * ((q ^ (3 - b)).totient : ℤ) *
        |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b)|) =
      (∑ b ∈ Finset.range 3, ((p ^ (2 - a)).totient : ℤ) * ((q ^ (3 - b)).totient : ℤ) *
        |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b)|) +
      ((p ^ (2 - a)).totient : ℤ) * ((q ^ (3 - 3)).totient : ℤ) *
        |SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ 3)| :=
    fun a ↦ Finset.sum_range_succ _ 3
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [energy_dStar_b_le_two_contribution hp hq hpq,
    energy_dStar_b_eq_three_contribution hp hq hpq, closedFormEnergy_def]
  ring

/-- **Closed-form energy formula (`thm:formula`, graph energy form)**: for every pair of distinct
primes `(p, q)`, `(SimpleGraph.icgGraph (p^2 * q^3) (dStar p q)).energy` equals
`(closedFormEnergy p q : ℝ)`. -/
theorem energy_icgGraph_dStar {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let _ : NeZero (p ^ 2 * q ^ 3) := ⟨p2q3_ne_zero hp hq⟩
    (SimpleGraph.icgGraph (p ^ 2 * q ^ 3) (dStar p q)).energy = (closedFormEnergy p q : ℝ) := by
  dsimp only
  let _ : NeZero (p ^ 2 * q ^ 3) := ⟨p2q3_ne_zero hp hq⟩
  rw [SimpleGraph.energy_icgGraph_eq_icgIntEnergy, ← Int.cast_natCast,
    icgIntEnergy_dStar_eq_closedForm hp hq hpq]

/-- Verification of all seven sample energy values `E(p^2 q^3, D*)` (`tab:sample`). -/
theorem table3_sample_energies :
    (SimpleGraph.icgGraph (3 ^ 2 * 5 ^ 3) (dStar 3 5)).energy = 8200 ∧
    (SimpleGraph.icgGraph (3 ^ 2 * 7 ^ 3) (dStar 3 7)).energy = 24856 ∧
    (SimpleGraph.icgGraph (5 ^ 2 * 7 ^ 3) (dStar 5 7)).energy = 87280 ∧
    (SimpleGraph.icgGraph (5 ^ 2 * 11 ^ 3) (dStar 5 11)).energy = 370368 ∧
    (SimpleGraph.icgGraph (7 ^ 2 * 11 ^ 3) (dStar 7 11)).energy = 799688 ∧
    (SimpleGraph.icgGraph (11 ^ 2 * 13 ^ 3) (dStar 11 13)).energy = 3636904 ∧
    (SimpleGraph.icgGraph (13 ^ 2 * 17 ^ 3) (dStar 13 17)).energy = 11983136 := by
  have h1 := energy_icgGraph_dStar (by decide : Nat.Prime 3) (by decide : Nat.Prime 5) (by decide)
  have h2 := energy_icgGraph_dStar (by decide : Nat.Prime 3) (by decide : Nat.Prime 7) (by decide)
  have h3 := energy_icgGraph_dStar (by decide : Nat.Prime 5) (by decide : Nat.Prime 7) (by decide)
  have h4 := energy_icgGraph_dStar (by decide : Nat.Prime 5) (by decide : Nat.Prime 11) (by decide)
  have h5 := energy_icgGraph_dStar (by decide : Nat.Prime 7) (by decide : Nat.Prime 11) (by decide)
  have h6 := energy_icgGraph_dStar (by decide : Nat.Prime 11) (by decide : Nat.Prime 13) (by decide)
  have h7 := energy_icgGraph_dStar (by decide : Nat.Prime 13) (by decide : Nat.Prime 17) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert h1 using 1; norm_num [closedFormEnergy_def]
  · convert h2 using 1; norm_num [closedFormEnergy_def]
  · convert h3 using 1; norm_num [closedFormEnergy_def]
  · convert h4 using 1; norm_num [closedFormEnergy_def]
  · convert h5 using 1; norm_num [closedFormEnergy_def]
  · convert h6 using 1; norm_num [closedFormEnergy_def]
  · convert h7 using 1; norm_num [closedFormEnergy_def]

end Papers.arxiv_2604_09491
