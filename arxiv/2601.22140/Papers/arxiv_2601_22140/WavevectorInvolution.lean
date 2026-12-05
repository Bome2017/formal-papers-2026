module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.WavevectorPolynomials

import Mathlib.Algebra.Polynomial.Coeff

/-!
# Chu–Vandermonde Involution and $\mathcal{P}_{d,n+1}$ All-Order Theorems

Formalizes the Chu–Vandermonde binomial involution on $\mathcal{J}_{d,m}$, the all-order
vanishing $\mathcal{P}_{d,2k+1} = 0$, normalization $\mathcal{P}_{d,2k+2}(0) = 1$, and Table 2
verification (`tab:cB-functions`, `main.tex:1840–2070`) of `arXiv:2601.22140v1`.

## Main declarations

* `polyJ_eq_binom_sum`, `polyJ_binomial_involution`: Chu–Vandermonde expansion and binomial
  involution $\sum_{m=0}^n \binom{n}{m}(2(x-1))^{n-m}\mathcal{J}_{d,m}(x) =
  (-1)^n\mathcal{J}_{d,n}(x)$.
* `polyP_eq_binom_poly`, `polyP_eq_binom_form`: binomial forms (`eq (1964–1969)`) for
  $\mathcal{P}_{d,n+1}$.
* `polyP_even_eq_zero`, `polyP_odd_eval_zero`: all-order vanishing $\mathcal{P}_{d,2k+1} = 0$
  and normalization $\mathcal{P}_{d,2k+2}(0) = 1$ for $d \notin -2\mathbb{N}$.
* `table2_entries`: verification of all 20 entries of Table 2 (`tab:cB-functions`).

## Source correspondence

* `main.tex`:
  - `\label{sec:one-loop}` (`tab:cB-functions`, `eq (1961–1972)`, lines 1840–2070): all
    definitions and theorems in this module.

## Formalization notes

* `main.tex:1858` in `tab:cB-functions` prints `$d=3$` for the fourth row, which is `$d=4$`
  (`table2_entries`).
-/

namespace Papers.arxiv_2601_22140

open Complex Polynomial
open scoped BigOperators Nat

public section

private lemma ascPochhammer_eval_add_eq_desc_sum {R : Type*} [CommRing R] (a c : R) (j : ℕ) :
    (ascPochhammer R j).eval (a + c) =
      ∑ k ∈ Finset.range (j + 1),
        (j.choose k : R) * (descPochhammer R k).eval c *
          (ascPochhammer R (j - k)).eval (a + k) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    have hl : (ascPochhammer R (j + 1)).eval (a + c) =
        (a + c) * (ascPochhammer R j).eval ((a + 1) + c) := by
      rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
      congr 2; ring
    rw [hl, ih (a + 1), Finset.mul_sum]
    have hsplit :
        ∑ k ∈ Finset.range (j + 1),
            (a + c) * ((j.choose k : R) * (descPochhammer R k).eval c *
              (ascPochhammer R (j - k)).eval (a + 1 + k)) =
          ∑ k ∈ Finset.range (j + 1),
            ((j.choose k : R) * (descPochhammer R k).eval c *
              (ascPochhammer R (j + 1 - k)).eval (a + k)) +
          ∑ k ∈ Finset.range (j + 1),
            ((j.choose k : R) * (descPochhammer R (k + 1)).eval c *
              (ascPochhammer R (j - k)).eval (a + (k + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hasc : (a + k) * (ascPochhammer R (j - k)).eval (a + 1 + k) =
          (ascPochhammer R (j + 1 - k)).eval (a + k) := by
        rw [show j + 1 - k = (j - k) + 1 by omega, ascPochhammer_succ_left, eval_mul, eval_X,
          eval_comp, eval_add, eval_X, eval_one, show a + k + 1 = a + 1 + k by ring]
      have hdesc : (c - k) * (descPochhammer R k).eval c =
          (descPochhammer R (k + 1)).eval c := by rw [descPochhammer_succ_eval]; ring
      calc
        (a + c) * ((j.choose k : R) * (descPochhammer R k).eval c *
            (ascPochhammer R (j - k)).eval (a + 1 + k))
          = (j.choose k : R) * (descPochhammer R k).eval c *
              ((a + k) * (ascPochhammer R (j - k)).eval (a + 1 + k)) +
            (j.choose k : R) * ((c - k) * (descPochhammer R k).eval c) *
              (ascPochhammer R (j - k)).eval (a + 1 + k) := by ring
        _ = _ := by rw [hasc, hdesc, show a + 1 + (k : R) = a + (k + 1 : R) by ring]
    rw [hsplit, Finset.sum_range_succ' _ j, Finset.sum_range_succ _ j,
      Finset.sum_range_succ' _ (j + 1), Finset.sum_range_succ _ j]
    simp only [Nat.choose_zero_right, Nat.cast_one, descPochhammer_zero, eval_one, one_mul,
      Nat.sub_zero, Nat.choose_self, Nat.sub_self, ascPochhammer_zero, mul_one,
      Nat.succ_sub_succ_eq_sub]
    have hmid :
        (∑ k ∈ Finset.range j,
            ((j.choose (k + 1) : R) * (descPochhammer R (k + 1)).eval c *
              (ascPochhammer R (j - k)).eval (a + ((k : R) + 1)))) +
          ∑ k ∈ Finset.range j,
            ((j.choose k : R) * (descPochhammer R (k + 1)).eval c *
              (ascPochhammer R (j - k)).eval (a + ((k : R) + 1))) =
          ∑ k ∈ Finset.range j,
            (((j + 1).choose (k + 1) : R) * (descPochhammer R (k + 1)).eval c *
              (ascPochhammer R (j - k)).eval (a + ((k : R) + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, add_comm (j.choose k)]; push_cast; ring
    rw [show a + (0 : ℕ) = a by simp]
    push_cast
    rw [← hmid]
    ring

private lemma ascPochhammer_eval_ne_zero {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(2 * k : ℂ)) (j : ℕ) :
    (ascPochhammer ℂ j).eval (d / 2) ≠ 0 := by
  intro h; rw [ascPochhammer_eval_eq_zero_iff] at h
  obtain ⟨k, _, hk⟩ := h
  exact hd k (by rw [show d = -2 * (-(d / 2)) by ring, ← hk]; ring)

private lemma choose_mul_choose_mul_choose (m j k : ℕ) (hkj : k ≤ j) (hjk : j + k ≤ m) :
    m.choose j * j.choose k * (m - j).choose k =
      m.choose (2 * k) * (2 * k).choose k * (m - 2 * k).choose (j - k) := by
  have h1 := Nat.choose_mul (n := m) (k := j) (s := k) hkj
  have h2 := Nat.choose_mul (n := m - k) (k := m - j) (s := k) (by omega)
  have h3 := Nat.choose_mul (n := m) (k := 2 * k) (s := k) (by omega)
  rw [← Nat.choose_symm (show m - j ≤ m - k by omega),
    show m - k - (m - j) = j - k by omega,
    show m - k - k = m - 2 * k by omega,
    ← Nat.choose_symm (show m - j - k ≤ m - 2 * k by omega),
    show m - 2 * k - (m - j - k) = j - k by omega] at h2
  rw [show 2 * k - k = k by omega] at h3
  rw [h1, mul_assoc, h2, ← mul_assoc, ← h3]

/-- Explicit Chu–Vandermonde expansion of $\mathcal{J}_{d,m}(x)$ in powers of $-x$ and $1 - x$. -/
theorem polyJ_eq_binom_sum {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(2 * k : ℂ)) (m : ℕ) :
    polyJ d m =
      ∑ k ∈ Finset.range (m + 1),
        if 2 * k ≤ m then
          Polynomial.C (((m.choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
            (ascPochhammer ℂ k).eval (d / 2)) *
            ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (m - 2 * k))
        else 0 := by
  rw [polyJ_def]
  have hterm (j : ℕ) (hj : j ≤ m) :
      Polynomial.C ((m.choose j : ℂ) * (ascPochhammer ℂ j).eval (d / 2 + ((m - j : ℕ) : ℂ)) /
          (ascPochhammer ℂ j).eval (d / 2)) * (-Polynomial.X : Polynomial ℂ) ^ j =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (((m.choose j * j.choose k * (m - j).choose k * k ! : ℕ) : ℂ) /
            (ascPochhammer ℂ k).eval (d / 2)) * (-Polynomial.X : Polynomial ℂ) ^ j := by
    have had := ascPochhammer_eval_add_eq_desc_sum (d / 2) (((m - j : ℕ) : ℂ)) j
    have haj : (ascPochhammer ℂ j).eval (d / 2) ≠ 0 := ascPochhammer_eval_ne_zero hd j
    have hsplit : (ascPochhammer ℂ j).eval (d / 2 + ((m - j : ℕ) : ℂ)) /
        (ascPochhammer ℂ j).eval (d / 2) =
        ∑ k ∈ Finset.range (j + 1),
          ((j.choose k * (m - j).choose k * k ! : ℕ) : ℂ) /
            (ascPochhammer ℂ k).eval (d / 2) := by
      rw [had, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmul : (ascPochhammer ℂ k).eval (d / 2) *
          (ascPochhammer ℂ (j - k)).eval (d / 2 + k) =
          (ascPochhammer ℂ j).eval (d / 2) := by
        have hm := congrArg (Polynomial.eval (d / 2)) (ascPochhammer_mul ℂ k (j - k))
        simpa [Nat.add_sub_of_le hkj] using hm
      have hsub : (ascPochhammer ℂ (j - k)).eval (d / 2 + k) ≠ 0 := fun h0 ↦
        haj (by rw [← hmul, h0, mul_zero])
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, ← hmul]
      push_cast
      rw [show (j.choose k : ℂ) * ((k ! : ℂ) * ((m - j).choose k : ℂ)) *
          (ascPochhammer ℂ (j - k)).eval (d / 2 + k) /
          ((ascPochhammer ℂ k).eval (d / 2) * (ascPochhammer ℂ (j - k)).eval (d / 2 + k)) =
          ((j.choose k : ℂ) * ((m - j).choose k : ℂ) * (k ! : ℂ) *
            (ascPochhammer ℂ (j - k)).eval (d / 2 + k)) /
          ((ascPochhammer ℂ k).eval (d / 2) * (ascPochhammer ℂ (j - k)).eval (d / 2 + k)) by
        ring, mul_div_mul_right _ _ hsub]
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    rw [mul_div_assoc, hsplit, Finset.mul_sum,
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj))]
    · refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    · intro k _ hkn
      have hjk : j < k := Nat.lt_of_not_ge fun h ↦ hkn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [Nat.choose_eq_zero_of_lt hjk]
  calc
    ∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((m.choose j : ℂ) * (ascPochhammer ℂ j).eval (d / 2 + ((m - j : ℕ) : ℂ)) /
            (ascPochhammer ℂ j).eval (d / 2)) * (-Polynomial.X) ^ j
      = ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (((m.choose j * j.choose k * (m - j).choose k * k ! : ℕ) : ℂ) /
            (ascPochhammer ℂ k).eval (d / 2)) * (-Polynomial.X) ^ j :=
        Finset.sum_congr rfl fun j hj ↦ hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          Polynomial.C (((m.choose j * j.choose k * (m - j).choose k * k ! : ℕ) : ℂ) /
            (ascPochhammer ℂ k).eval (d / 2)) * (-Polynomial.X) ^ j := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h2k : 2 * k ≤ m
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2k).elim)]
          have hbin : (-Polynomial.X : ℂ[X]) ^ k * (1 - Polynomial.X) ^ (m - 2 * k) =
              ∑ r ∈ Finset.range (m - 2 * k + 1),
                Polynomial.C ((m - 2 * k).choose r : ℂ) * (-Polynomial.X) ^ (k + r) := by
            rw [sub_eq_add_neg, add_comm 1 (-Polynomial.X), add_pow, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [one_pow, mul_one, pow_add, map_natCast]; ring
          rw [hbin, Finset.mul_sum]
          have hIcc :
              ∑ j ∈ Finset.range (m + 1),
                  Polynomial.C (((m.choose j * j.choose k * (m - j).choose k * k ! : ℕ) : ℂ) /
                    (ascPochhammer ℂ k).eval (d / 2)) * (-Polynomial.X) ^ j =
                ∑ j ∈ Finset.Icc k (m - k),
                  Polynomial.C (((m.choose j * j.choose k * (m - j).choose k * k ! : ℕ) : ℂ) /
                    (ascPochhammer ℂ k).eval (d / 2)) * (-Polynomial.X) ^ j := by
            refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hjnot ↦ ?_)).symm
            · rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
            · rw [Finset.mem_range] at hj
              rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hjnot
              rcases hjnot with hlt | hgt
              · simp [Nat.choose_eq_zero_of_lt hlt]
              · simp [Nat.choose_eq_zero_of_lt (show m - j < k by omega)]
          rw [hIcc]
          refine (Finset.sum_bij (fun j _ ↦ j - k)
            (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
            (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
            (fun r hr ↦ by rw [Finset.mem_range] at hr; exact ⟨k + r,
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            fun j hj ↦ ?_)
          rw [Finset.mem_Icc] at hj
          rw [choose_mul_choose_mul_choose m j k hj.1 (by omega), show k + (j - k) = j by omega]
          push_cast; rw [← mul_assoc, ← Polynomial.C_mul]; congr 2; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h2k h).elim)]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hkj : k ≤ j
          · simp [Nat.choose_eq_zero_of_lt (show m - j < k by omega)]
          · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hkj)]

private lemma polyJ_eq_binom_sum_of_le {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(2 * k : ℂ))
    {m N : ℕ} (hmN : m ≤ N) :
    polyJ d m =
      ∑ k ∈ Finset.range (N + 1),
        if 2 * k ≤ m then
          Polynomial.C (((m.choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
            (ascPochhammer ℂ k).eval (d / 2)) *
            ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (m - 2 * k))
        else 0 := by
  rw [polyJ_eq_binom_sum hd m]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmN)) fun k _ hkm ↦ ?_
  have hgt : m < k := Nat.lt_of_not_ge fun h ↦ hkm (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  exact ite_eq_right_iff.mpr (by omega)

/-- Chu–Vandermonde binomial involution identity for $\mathcal{J}_{d,m}$:
$\sum_{m=0}^n \binom{n}{m} (2(x-1))^{n-m} \mathcal{J}_{d,m}(x) = (-1)^n \mathcal{J}_{d,n}(x)$. -/
theorem polyJ_binomial_involution {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(2 * k : ℂ)) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (Nat.choose n m : ℂ) *
          ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n - m) * polyJ d m =
      Polynomial.C ((-1 : ℂ) ^ n) * polyJ d n := by
  have h2x (r : ℕ) : ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ r =
      Polynomial.C ((-2 : ℂ) ^ r) * (1 - Polynomial.X) ^ r := by
    rw [show (2 : Polynomial ℂ) * (Polynomial.X - 1) = Polynomial.C (-2) * (1 - Polynomial.X) by
      simp [map_neg, map_ofNat]; ring, mul_pow, Polynomial.C_pow]
  have hexp (m : ℕ) (hm : m ≤ n) :
      Polynomial.C (n.choose m : ℂ) * ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n - m) *
          polyJ d m =
        ∑ k ∈ Finset.range (n + 1),
          if 2 * k ≤ m then
            Polynomial.C (((n.choose m * m.choose (2 * k) : ℕ) : ℂ) * (-2 : ℂ) ^ (n - m) *
              (((2 * k).choose k * k ! : ℕ) : ℂ) / (ascPochhammer ℂ k).eval (d / 2)) *
              ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (n - 2 * k))
          else 0 := by
    rw [polyJ_eq_binom_sum_of_le hd hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h2k
    · have hpow : (1 - Polynomial.X : ℂ[X]) ^ (n - m) * (1 - Polynomial.X) ^ (m - 2 * k) =
          (1 - Polynomial.X) ^ (n - 2 * k) := by
        rw [← pow_add, show n - m + (m - 2 * k) = n - 2 * k by omega]
      rw [h2x, show Polynomial.C (n.choose m : ℂ) *
          (Polynomial.C ((-2 : ℂ) ^ (n - m)) * (1 - Polynomial.X) ^ (n - m)) *
          (Polynomial.C (((m.choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
              (ascPochhammer ℂ k).eval (d / 2)) *
            ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (m - 2 * k))) =
          (Polynomial.C (n.choose m : ℂ) * Polynomial.C ((-2 : ℂ) ^ (n - m)) *
            Polynomial.C (((m.choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
              (ascPochhammer ℂ k).eval (d / 2))) *
            ((-Polynomial.X) ^ k *
              ((1 - Polynomial.X) ^ (n - m) * (1 - Polynomial.X) ^ (m - 2 * k))) by ring,
        hpow, ← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 2; push_cast; ring
    · simp
  calc
    ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (n.choose m : ℂ) * ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n - m) *
          polyJ d m
      = ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          if 2 * k ≤ m then
            Polynomial.C (((n.choose m * m.choose (2 * k) : ℕ) : ℂ) * (-2 : ℂ) ^ (n - m) *
              (((2 * k).choose k * k ! : ℕ) : ℂ) / (ascPochhammer ℂ k).eval (d / 2)) *
              ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (n - 2 * k))
          else 0 := by
        rw [Finset.sum_congr rfl fun m hm ↦ hexp m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)),
          Finset.sum_comm]
    _ = Polynomial.C ((-1 : ℂ) ^ n) * polyJ d n := by
        rw [polyJ_eq_binom_sum hd n, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h2k : 2 * k ≤ n
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2k).elim)]
          have hsub :
              ∑ m ∈ Finset.range (n + 1),
                  (if 2 * k ≤ m then
                    Polynomial.C (((n.choose m * m.choose (2 * k) : ℕ) : ℂ) *
                      (-2 : ℂ) ^ (n - m) * (((2 * k).choose k * k ! : ℕ) : ℂ) /
                      (ascPochhammer ℂ k).eval (d / 2)) *
                      ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (n - 2 * k))
                  else 0) =
                ∑ s ∈ Finset.range (n - 2 * k + 1),
                  Polynomial.C (((n.choose (2 * k) * (n - 2 * k).choose s : ℕ) : ℂ) *
                    (-2 : ℂ) ^ (n - 2 * k - s) * (((2 * k).choose k * k ! : ℕ) : ℂ) /
                    (ascPochhammer ℂ k).eval (d / 2)) *
                    ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (n - 2 * k)) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun m _ ↦ m - 2 * k)
              (fun m hm ↦ by
                rw [Finset.mem_filter, Finset.mem_range] at hm; rw [Finset.mem_range]; omega)
              (fun m₁ hm₁ m₂ hm₂ _ ↦ by rw [Finset.mem_filter] at hm₁ hm₂; omega)
              (fun s hs ↦ by rw [Finset.mem_range] at hs; exact ⟨2 * k + s,
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩)
              fun m hm ↦ ?_
            rw [Finset.mem_filter, Finset.mem_range] at hm
            rw [Nat.choose_mul hm.2, show n - m = n - 2 * k - (m - 2 * k) by omega]
          rw [hsub, ← Finset.sum_mul, ← map_sum, ← mul_assoc (Polynomial.C ((-1 : ℂ) ^ n)),
            ← Polynomial.C_mul]
          congr 2
          have hbin : ∑ s ∈ Finset.range (n - 2 * k + 1),
              ((n - 2 * k).choose s : ℂ) * (-2 : ℂ) ^ (n - 2 * k - s) =
                (-1 : ℂ) ^ (n - 2 * k) := by
            have := add_pow (1 : ℂ) (-2 : ℂ) (n - 2 * k)
            rw [show (1 : ℂ) + (-2) = -1 by ring] at this
            rw [this]; exact Finset.sum_congr rfl fun s _ ↦ by simp; ring
          have hpow1 : (-1 : ℂ) ^ (n - 2 * k) = (-1 : ℂ) ^ n := by
            calc (-1 : ℂ) ^ (n - 2 * k)
                = (-1 : ℂ) ^ (2 * k) * (-1 : ℂ) ^ (n - 2 * k) := by
                    rw [pow_mul, neg_one_sq, one_pow, one_mul]
              _ = (-1 : ℂ) ^ (2 * k + (n - 2 * k)) := (pow_add _ _ _).symm
              _ = (-1 : ℂ) ^ n := by rw [Nat.add_sub_of_le h2k]
          calc
            ∑ s ∈ Finset.range (n - 2 * k + 1),
                ((n.choose (2 * k) * (n - 2 * k).choose s : ℕ) : ℂ) *
                  (-2 : ℂ) ^ (n - 2 * k - s) * (((2 * k).choose k * k ! : ℕ) : ℂ) /
                  (ascPochhammer ℂ k).eval (d / 2)
              = ((n.choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
                  (ascPochhammer ℂ k).eval (d / 2) *
                  ∑ s ∈ Finset.range (n - 2 * k + 1),
                    ((n - 2 * k).choose s : ℂ) * (-2 : ℂ) ^ (n - 2 * k - s) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by push_cast; ring
            _ = _ := by rw [hbin, hpow1]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h2k h).elim), mul_zero]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [ite_eq_right_iff.mpr (by omega)]

/-- Polynomial identity for $\mathcal{P}_{d,n+1}$ ($n \ge 1$) underlying `eq (1964–1969)`. -/
theorem polyP_eq_binom_poly (d : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    polyP d n =
      -∑ m ∈ Finset.Icc 1 n,
        Polynomial.C (Nat.choose n (m - 1) : ℂ) *
          (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n + 1 - m) * polyJ d m +
            ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n - m) * polyJ d (m + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [polyP_succ_def]
  congr 1
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hA :
      ∑ m ∈ Finset.Icc 1 (k + 1),
          Polynomial.C ((k + 1).choose (m - 1) : ℂ) *
            (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k + 1 + 1 - m) * polyJ d m) =
        ∑ m ∈ Finset.range (k + 1),
          Polynomial.C ((k + 1).choose m : ℂ) *
            (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k + 1 - m) * polyJ d (m + 1)) :=
    Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
      (fun m₁ hm₁ m₂ hm₂ _ ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun r hr ↦ by rw [Finset.mem_range] at hr; exact ⟨r + 1,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [show k + 1 + 1 - m = k + 1 - (m - 1) by omega,
        show m - 1 + 1 = m by omega]
  have hB :
      ∑ m ∈ Finset.Icc 1 (k + 1),
          Polynomial.C ((k + 1).choose (m - 1) : ℂ) *
            (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k + 1 - m) * polyJ d (m + 1)) =
        Polynomial.C ((k + 1).choose k : ℂ) * polyJ d (k + 2) +
          ∑ m ∈ Finset.range k,
            Polynomial.C ((k + 1).choose m : ℂ) *
              (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k - m) * polyJ d (m + 2)) := by
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    rw [one_mul]
    congr 1
    refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ _; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [Finset.mem_Icc] at hm
      rw [show k + 1 - m = k - (m - 1) by omega, show m - 1 + 2 = m + 1 by omega]
  rw [hA, hB, Finset.sum_range_succ' _ k]
  have hmid :
      (∑ m ∈ Finset.range k,
          Polynomial.C ((k + 1).choose (m + 1) : ℂ) *
            (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k - m) * polyJ d (m + 2))) +
        ∑ m ∈ Finset.range k,
          Polynomial.C ((k + 1).choose m : ℂ) *
            (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k - m) * polyJ d (m + 2)) =
        ∑ m ∈ Finset.range k,
          Polynomial.C (coeffC (k + 1) (m + 1) : ℂ) *
            ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k + 1 - (m + 1)) * polyJ d (m + 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m < k := Finset.mem_range.mp hm
    rw [← add_mul, ← map_add, Nat.succ_sub_succ_eq_sub, coeffC_lt (Nat.succ_pos m) (by omega)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, mul_assoc]
  rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ' _ k]
  rw [show (k + 1).choose 0 = coeffC (k + 1) 0 by simp,
    show (k + 1).choose k = coeffC (k + 1) (k + 1) by
      rw [Nat.choose_succ_self_right, coeffC_self (by omega)]]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, Nat.succ_sub_succ_eq_sub]
  symm
  calc
    (∑ m ∈ Finset.range k,
        Polynomial.C ((k + 1).choose (m + 1) : ℂ) *
          (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k - m) * polyJ d (m + 1 + 1))) +
      Polynomial.C (coeffC (k + 1) 0 : ℂ) *
        (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k + 1) * polyJ d (0 + 1)) +
      (Polynomial.C (coeffC (k + 1) (k + 1) : ℂ) * polyJ d (k + 2) +
        ∑ m ∈ Finset.range k,
          Polynomial.C ((k + 1).choose m : ℂ) *
            (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k - m) * polyJ d (m + 2)))
      = ((∑ m ∈ Finset.range k,
            Polynomial.C ((k + 1).choose (m + 1) : ℂ) *
              (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k - m) * polyJ d (m + 2))) +
          ∑ m ∈ Finset.range k,
            Polynomial.C ((k + 1).choose m : ℂ) *
              (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k - m) * polyJ d (m + 2))) +
          Polynomial.C (coeffC (k + 1) 0 : ℂ) *
            ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (k + 1) * polyJ d (0 + 1) +
          Polynomial.C (coeffC (k + 1) (k + 1) : ℂ) * polyJ d (k + 1 + 1) := by
        simp only [mul_assoc]; ring
    _ = _ := by
        rw [hmid]
        simp_rw [Nat.succ_sub_succ_eq_sub]

/-- Pointwise binomial form `eq (1964–1969)` for $\mathcal{P}_{d,n+1}(z)$ ($n \ge 1, z \ne 1$). -/
theorem polyP_eq_binom_form (d : ℂ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 1) :
    (polyP d n).eval z =
      -2 ^ n * (z - 1) ^ (n + 1) *
        ∑ m ∈ Finset.Icc 1 n,
          (Nat.choose n (m - 1) : ℂ) *
            ((polyJ d m).eval z / (2 ^ (m - 1) * (z - 1) ^ m) +
              (polyJ d (m + 1)).eval z / (2 ^ m * (z - 1) ^ (m + 1))) := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [polyP_eq_binom_poly d hn, Polynomial.eval_neg, Polynomial.eval_finsetSum, neg_mul, neg_mul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have h1 : (2 : ℂ) ^ (n + 1 - m) * (z - 1) ^ (n + 1 - m) =
      ((2 : ℂ) ^ n * (z - 1) ^ (n + 1)) / ((2 : ℂ) ^ (m - 1) * (z - 1) ^ m) := by
    rw [show (2 : ℂ) ^ n = (2 : ℂ) ^ (m - 1) * (2 : ℂ) ^ (n + 1 - m) by
        rw [← pow_add]; congr 1; omega,
      show (z - 1) ^ (n + 1) = (z - 1) ^ m * (z - 1) ^ (n + 1 - m) by
        rw [← pow_add]; congr 1; omega]
    field_simp [hz1]
  have h2 : (2 : ℂ) ^ (n - m) * (z - 1) ^ (n - m) =
      ((2 : ℂ) ^ n * (z - 1) ^ (n + 1)) / ((2 : ℂ) ^ m * (z - 1) ^ (m + 1)) := by
    rw [show (2 : ℂ) ^ n = (2 : ℂ) ^ m * (2 : ℂ) ^ (n - m) by
        rw [← pow_add, Nat.add_sub_of_le hm.2],
      show (z - 1) ^ (n + 1) = (z - 1) ^ (m + 1) * (z - 1) ^ (n - m) by
        rw [← pow_add]; congr 1; omega]
    field_simp [hz1]
  rw [mul_pow, mul_pow, h1, h2]; ring

private noncomputable def qPoly (n : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range n,
    Polynomial.C ((Nat.choose n r : ℂ) * (-2 : ℂ) ^ (n - 1 - r)) *
      ((Polynomial.X - 1) * (1 + Polynomial.X) ^ (r + 1))

private lemma coeff_comp_neg_X (p : Polynomial ℂ) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1 : ℂ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial m a =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, neg_pow,
      show (-1 : ℂ[X]) ^ m = Polynomial.C ((-1 : ℂ) ^ m) by simp,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma qPoly_mul_neg_two (n : ℕ) :
    (-2 : Polynomial ℂ) * qPoly n =
      (Polynomial.X ^ 2 - 1) * ((Polynomial.X - 1) ^ n - (1 + Polynomial.X) ^ n) := by
  rw [qPoly, Finset.mul_sum]
  have hterm (r : ℕ) (hr : r < n) :
      (-2 : Polynomial ℂ) * (Polynomial.C ((n.choose r : ℂ) * (-2 : ℂ) ^ (n - 1 - r)) *
          ((Polynomial.X - 1) * (1 + Polynomial.X) ^ (r + 1))) =
        (Polynomial.X ^ 2 - 1) * (Polynomial.C ((n.choose r : ℂ) * (-2 : ℂ) ^ (n - r)) *
          (1 + Polynomial.X) ^ r) := by
    have hpow : (-2 : ℂ) * (-2 : ℂ) ^ (n - 1 - r) = (-2 : ℂ) ^ (n - r) := by
      rw [show n - r = (n - 1 - r) + 1 by omega, pow_succ']
    rw [show (-2 : ℂ[X]) = Polynomial.C (-2) by simp [map_neg, map_ofNat], ← mul_assoc,
      ← Polynomial.C_mul, show -2 * ((n.choose r : ℂ) * (-2 : ℂ) ^ (n - 1 - r)) =
        (n.choose r : ℂ) * (-2 : ℂ) ^ (n - r) by rw [← hpow]; ring, pow_succ]
    ring
  rw [Finset.sum_congr rfl (fun r hr ↦ hterm r (Finset.mem_range.mp hr)), ← Finset.mul_sum]
  congr 1
  have hbin : ∑ r ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose r : ℂ) * (-2 : ℂ) ^ (n - r)) * (1 + Polynomial.X) ^ r =
      (Polynomial.X - 1) ^ n := by
    rw [show (Polynomial.X - 1 : ℂ[X]) = (1 + Polynomial.X) + Polynomial.C (-2) by
      simp [map_neg, map_ofNat]; ring, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_pow, map_natCast]; ring
  rw [← hbin, Finset.sum_range_succ]; simp

private lemma qPoly_even_coeff_even (m k : ℕ) : (qPoly (2 * m)).coeff (2 * k) = 0 := by
  have hmul := qPoly_mul_neg_two (2 * m)
  have hcomp : ((-2 : Polynomial ℂ) * qPoly (2 * m)).comp (-Polynomial.X) =
      -((-2 : Polynomial ℂ) * qPoly (2 * m)) := by
    rw [hmul]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.X_comp]
    have h1 : ((-Polynomial.X - 1 : ℂ[X])) ^ (2 * m) = (1 + Polynomial.X) ^ (2 * m) := by
      rw [show (-Polynomial.X - 1 : ℂ[X]) = -(1 + Polynomial.X) by ring, pow_mul, neg_sq,
        ← pow_mul]
    have h2 : ((1 + -Polynomial.X : ℂ[X])) ^ (2 * m) = (Polynomial.X - 1) ^ (2 * m) := by
      rw [show (1 + -Polynomial.X : ℂ[X]) = -(Polynomial.X - 1) by ring, pow_mul, neg_sq,
        ← pow_mul]
    rw [show (-Polynomial.X : ℂ[X]) ^ 2 - 1 = Polynomial.X ^ 2 - 1 by ring, h1, h2]; ring
  have hq : (qPoly (2 * m)).comp (-Polynomial.X) = -qPoly (2 * m) := by
    rw [Polynomial.mul_comp, show (-2 : ℂ[X]) = Polynomial.C (-2) by simp [map_neg, map_ofNat],
      Polynomial.C_comp] at hcomp
    exact mul_left_cancel₀ (by norm_num : Polynomial.C (-2 : ℂ) ≠ 0)
      (by simpa [mul_neg] using hcomp)
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (2 * k)) hq
  rw [coeff_comp_neg_X, pow_mul, neg_one_sq, one_pow, one_mul, Polynomial.coeff_neg] at hcoeff
  linear_combination (1 / 2 : ℂ) * hcoeff

private lemma qPoly_odd_coeff_zero (m : ℕ) : (qPoly (2 * m + 1)).coeff 0 = -1 := by
  have hmul := congrArg (Polynomial.eval 0) (qPoly_mul_neg_two (2 * m + 1))
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_add,
    zero_sub] at hmul
  rw [show (0 : ℂ) ^ 2 - 1 = -1 by ring, show (1 + (0 : ℂ)) ^ (2 * m + 1) = 1 by simp,
    Odd.neg_one_pow (by simp : Odd (2 * m + 1)), ← Polynomial.coeff_zero_eq_eval_zero] at hmul
  linear_combination -(1 / 2 : ℂ) * hmul

private lemma qPoly_coeff_eq (n j : ℕ) :
    (qPoly n).coeff j =
      ∑ r ∈ Finset.range n,
        (n.choose r : ℂ) * (-2 : ℂ) ^ (n - 1 - r) *
          (-2 * ((r + 1).choose j : ℂ) + ((r + 2).choose j : ℂ)) := by
  rw [qPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show (Polynomial.X - 1) * (1 + Polynomial.X) ^ (r + 1) =
      Polynomial.C (-2 : ℂ) * (1 + Polynomial.X) ^ (r + 1) + (1 + Polynomial.X) ^ (r + 2) by
      simp [map_neg, map_ofNat, pow_succ]; ring,
    mul_add, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one_add_X_pow]
  ring

private lemma polyP_eq_qPoly_sum {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(2 * k : ℂ)) {n : ℕ} (hn : 1 ≤ n) :
    polyP d n =
      -∑ k ∈ Finset.range (n + 2),
        if 2 * k ≤ n + 1 then
          Polynomial.C ((qPoly n).coeff (2 * k) *
              (((2 * k).choose k * k ! : ℕ) : ℂ) / (ascPochhammer ℂ k).eval (d / 2)) *
            ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (n + 1 - 2 * k))
        else 0 := by
  rw [polyP_eq_binom_poly d hn]
  congr 1
  have h2x (s : ℕ) : ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ s =
      Polynomial.C ((-2 : ℂ) ^ s) * (1 - Polynomial.X) ^ s := by
    rw [show (2 : ℂ[X]) * (Polynomial.X - 1) = Polynomial.C (-2) * (1 - Polynomial.X) by
      simp [map_neg, map_ofNat]; ring, mul_pow, Polynomial.C_pow]
  have hrew :
      ∑ m ∈ Finset.Icc 1 n,
          Polynomial.C (n.choose (m - 1) : ℂ) *
            (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n + 1 - m) * polyJ d m +
              ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n - m) * polyJ d (m + 1)) =
        ∑ r ∈ Finset.range n,
          Polynomial.C (n.choose r : ℂ) *
            (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n - r) * polyJ d (r + 1) +
              ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n - 1 - r) * polyJ d (r + 2)) :=
    Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
      (fun m₁ hm₁ m₂ hm₂ _ ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun r hr ↦ by rw [Finset.mem_range] at hr; exact ⟨r + 1,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [show n + 1 - m = n - (m - 1) by omega,
        show m - 1 + 1 = m by omega, show n - m = n - 1 - (m - 1) by omega,
        show m - 1 + 2 = m + 1 by omega]
  rw [hrew]
  have hterm (r : ℕ) (hr : r < n) :
      Polynomial.C (n.choose r : ℂ) *
          (((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n - r) * polyJ d (r + 1) +
            ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n - 1 - r) * polyJ d (r + 2)) =
        ∑ k ∈ Finset.range (n + 2),
          if 2 * k ≤ n + 1 then
            Polynomial.C ((n.choose r : ℂ) * (-2 : ℂ) ^ (n - 1 - r) *
                (-2 * ((r + 1).choose (2 * k) : ℂ) + ((r + 2).choose (2 * k) : ℂ)) *
                (((2 * k).choose k * k ! : ℕ) : ℂ) / (ascPochhammer ℂ k).eval (d / 2)) *
              ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (n + 1 - 2 * k))
          else 0 := by
    rw [polyJ_eq_binom_sum_of_le hd (show r + 1 ≤ n + 1 by omega),
      polyJ_eq_binom_sum_of_le hd (show r + 2 ≤ n + 1 by omega),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow2 : (-2 : ℂ) ^ (n - r) = (-2 : ℂ) ^ (n - 1 - r) * (-2 : ℂ) := by
      rw [show n - r = (n - 1 - r) + 1 by omega, pow_succ]
    by_cases h2k : 2 * k ≤ n + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2k).elim)]
      by_cases h1 : 2 * k ≤ r + 1
      · have h2 : 2 * k ≤ r + 2 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
          h2x, h2x]
        have he1 : (1 - Polynomial.X : ℂ[X]) ^ (n - r) * (1 - Polynomial.X) ^ (r + 1 - 2 * k) =
            (1 - Polynomial.X) ^ (n + 1 - 2 * k) := by
          rw [← pow_add, show n - r + (r + 1 - 2 * k) = n + 1 - 2 * k by omega]
        have he2 : (1 - Polynomial.X : ℂ[X]) ^ (n - 1 - r) *
            (1 - Polynomial.X) ^ (r + 2 - 2 * k) =
            (1 - Polynomial.X) ^ (n + 1 - 2 * k) := by
          rw [← pow_add, show n - 1 - r + (r + 2 - 2 * k) = n + 1 - 2 * k by omega]
        rw [show Polynomial.C (n.choose r : ℂ) *
            (Polynomial.C ((-2 : ℂ) ^ (n - r)) * (1 - Polynomial.X) ^ (n - r) *
              (Polynomial.C ((((r + 1).choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
                  (ascPochhammer ℂ k).eval (d / 2)) *
                ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (r + 1 - 2 * k))) +
            Polynomial.C ((-2 : ℂ) ^ (n - 1 - r)) * (1 - Polynomial.X) ^ (n - 1 - r) *
              (Polynomial.C ((((r + 2).choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
                  (ascPochhammer ℂ k).eval (d / 2)) *
                ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (r + 2 - 2 * k)))) =
            (Polynomial.C (n.choose r : ℂ) * Polynomial.C ((-2 : ℂ) ^ (n - r)) *
              Polynomial.C ((((r + 1).choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
                (ascPochhammer ℂ k).eval (d / 2))) *
              ((-Polynomial.X) ^ k *
                ((1 - Polynomial.X) ^ (n - r) * (1 - Polynomial.X) ^ (r + 1 - 2 * k))) +
            (Polynomial.C (n.choose r : ℂ) * Polynomial.C ((-2 : ℂ) ^ (n - 1 - r)) *
              Polynomial.C ((((r + 2).choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
                (ascPochhammer ℂ k).eval (d / 2))) *
              ((-Polynomial.X) ^ k *
                ((1 - Polynomial.X) ^ (n - 1 - r) * (1 - Polynomial.X) ^ (r + 2 - 2 * k))) by
          ring, he1, he2]
        simp only [← Polynomial.C_mul, ← add_mul, ← map_add]
        congr 2; rw [hpow2]; push_cast; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), mul_zero, zero_add]
        have hc1 : (r + 1).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        by_cases h2 : 2 * k ≤ r + 2
        · have he2 : (1 - Polynomial.X : ℂ[X]) ^ (n - 1 - r) *
              (1 - Polynomial.X) ^ (r + 2 - 2 * k) =
              (1 - Polynomial.X) ^ (n + 1 - 2 * k) := by
            rw [← pow_add, show n - 1 - r + (r + 2 - 2 * k) = n + 1 - 2 * k by omega]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), h2x,
            show Polynomial.C (n.choose r : ℂ) *
              (Polynomial.C ((-2 : ℂ) ^ (n - 1 - r)) * (1 - Polynomial.X) ^ (n - 1 - r) *
                (Polynomial.C ((((r + 2).choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
                    (ascPochhammer ℂ k).eval (d / 2)) *
                  ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (r + 2 - 2 * k)))) =
              (Polynomial.C (n.choose r : ℂ) * Polynomial.C ((-2 : ℂ) ^ (n - 1 - r)) *
                Polynomial.C ((((r + 2).choose (2 * k) * (2 * k).choose k * k ! : ℕ) : ℂ) /
                  (ascPochhammer ℂ k).eval (d / 2))) *
                ((-Polynomial.X) ^ k *
                  ((1 - Polynomial.X) ^ (n - 1 - r) * (1 - Polynomial.X) ^ (r + 2 - 2 * k))) by
              ring, he2, hc1]
          simp only [← Polynomial.C_mul]; congr 2; push_cast; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), mul_zero, mul_zero]
          have hc2 : (r + 2).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hc1, hc2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h2k h).elim),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero,
        add_zero, mul_zero]
  rw [Finset.sum_congr rfl (fun r hr ↦ hterm r (Finset.mem_range.mp hr)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h2k : 2 * k ≤ n + 1
  · simp_rw [ite_eq_left_iff.mpr (fun h ↦ (h h2k).elim)]
    rw [← Finset.sum_mul, ← map_sum]
    congr 2; rw [qPoly_coeff_eq, Finset.sum_mul, Finset.sum_div]
  · simp_rw [ite_eq_right_iff.mpr (fun h ↦ (h2k h).elim)]
    simp

/-- All-order vanishing for odd subscript (`main.tex:1862, 1972`): $\mathcal{P}_{d, 2k+1} = 0$
for all $d \notin -2\mathbb{N}$ and all $k \in \mathbb{N}$. -/
theorem polyP_even_eq_zero {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(2 * k : ℂ)) (k : ℕ) :
    polyP d (2 * k) = 0 := by
  rcases k with _ | k
  · exact polyP_odd_zero d
  · rw [polyP_eq_qPoly_sum hd (by omega), neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs
    · rw [qPoly_even_coeff_even]; simp
    · rfl

/-- All-order normalization at $z = 0$ (`main.tex:299`): $\mathcal{P}_{d, 2k+2}(0) = 1$ for all
$d \notin -2\mathbb{N}$ and all $k \in \mathbb{N}$. -/
theorem polyP_odd_eval_zero {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(2 * k : ℂ)) (k : ℕ) :
    (polyP d (2 * k + 1)).eval 0 = 1 := by
  rw [polyP_eq_qPoly_sum hd (by omega), Polynomial.eval_neg, Polynomial.eval_finsetSum,
    Finset.sum_eq_single 0]
  · simp [qPoly_odd_coeff_zero]
  · intro j _ hj; split_ifs <;> simp [hj]
  · intro h0; simp at h0

private lemma polyP_one_eq (d : ℂ) :
    polyP d 1 = -(2 * (X - 1) * polyJ d 1 + polyJ d 2) := by
  rw [polyP_succ_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    coeffC_zero_right, coeffC_self (by omega)]
  norm_num

private lemma polyP_three_eq (d : ℂ) :
    polyP d 3 =
      -((2 * (X - 1)) ^ 3 * polyJ d 1 +
        4 * (2 * (X - 1)) ^ 2 * polyJ d 2 +
        6 * (2 * (X - 1)) * polyJ d 3 +
        3 * polyJ d 4) := by
  rw [polyP_succ_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, coeffC_zero_right, coeffC_self (by omega),
    coeffC_lt (by omega) (by omega), coeffC_lt (by omega) (by omega)]
  norm_num
  simp only [Polynomial.C_ofNat]

/-- Verification of all 20 entries of Table 2 (`tab:cB-functions`, `main.tex:1840–1864`) for
$d \in \{1, 2, 3, 4\}$ and $m \in \{1, 2, 3, 4, 5\}$ (`polyP d (m - 1)`). Note that row 4
(`main.tex:1858`) is $d = 4$, misprinted as `$d=3$` in the source. -/
theorem table2_entries :
    (polyP 1 0 = 0 ∧ polyP 1 1 = 1 + 2 * X + X ^ 2 ∧ polyP 1 2 = 0 ∧
      polyP 1 3 = 1 - 12 * X - 26 * X ^ 2 - 12 * X ^ 3 + X ^ 4 ∧ polyP 1 4 = 0) ∧
    (polyP 2 0 = 0 ∧ polyP 2 1 = 1 + X ^ 2 ∧ polyP 2 2 = 0 ∧
      polyP 2 3 = 1 - 8 * X - 4 * X ^ 2 - 8 * X ^ 3 + X ^ 4 ∧ polyP 2 4 = 0) ∧
    (polyP 3 0 = 0 ∧ polyP 3 1 = 1 - C (2 / 3 : ℂ) * X + X ^ 2 ∧ polyP 3 2 = 0 ∧
      polyP 3 3 = 1 - C (20 / 3 : ℂ) * X + C (26 / 15 : ℂ) * X ^ 2 -
        C (20 / 3 : ℂ) * X ^ 3 + X ^ 4 ∧ polyP 3 4 = 0) ∧
    (polyP 4 0 = 0 ∧ polyP 4 1 = 1 - X + X ^ 2 ∧ polyP 4 2 = 0 ∧
      polyP 4 3 = 1 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + X ^ 4 ∧ polyP 4 4 = 0) := by
  have hd (d : ℂ) (hd_pos : 0 < d.re) : ∀ k : ℕ, d ≠ -(2 * k : ℂ) := fun k h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hd1 := hd 1 (by norm_num); have hd2 := hd 2 (by norm_num)
  have hd3 := hd 3 (by norm_num); have hd4 := hd 4 (by norm_num)
  have ⟨h1, h2, h3, h4⟩ := table1_entries
  refine ⟨⟨polyP_even_eq_zero hd1 0, ?_, polyP_even_eq_zero hd1 1, ?_, polyP_even_eq_zero hd1 2⟩,
    ⟨polyP_even_eq_zero hd2 0, ?_, polyP_even_eq_zero hd2 1, ?_, polyP_even_eq_zero hd2 2⟩,
    ⟨polyP_even_eq_zero hd3 0, ?_, polyP_even_eq_zero hd3 1, ?_, polyP_even_eq_zero hd3 2⟩,
    ⟨polyP_even_eq_zero hd4 0, ?_, polyP_even_eq_zero hd4 1, ?_, polyP_even_eq_zero hd4 2⟩⟩
  · rw [polyP_one_eq, h1.2.1, h1.2.2.1]; ring
  · rw [polyP_three_eq, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2]; ring
  · rw [polyP_one_eq, h2.2.1, h2.2.2.1]; ring
  · rw [polyP_three_eq, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2]; ring
  · rw [polyP_one_eq, h3.2.1, h3.2.2.1]
    rw [show (2 / 3 : ℂ) = 4 - 10 / 3 by norm_num, map_sub,
      show Polynomial.C (4 : ℂ) = 4 from Polynomial.C_ofNat 4]
    ring
  · rw [polyP_three_eq, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2]
    rw [show (20 / 3 : ℂ) = 60 - 16 * (10 / 3) by norm_num,
      show (26 / 15 : ℂ) = 184 - 32 * (10 / 3) - 3 * (126 / 5) by norm_num]
    simp only [map_sub, map_mul, Polynomial.C_ofNat]
    ring
  · rw [polyP_one_eq, h4.2.1, h4.2.2.1]; ring
  · rw [polyP_three_eq, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2]; ring

end

end Papers.arxiv_2601_22140
