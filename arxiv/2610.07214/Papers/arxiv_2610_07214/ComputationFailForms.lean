module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.ComputationSieve

import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Form Failure Sieve and Segment Soundness up to $10^8$

This module formalizes the prime-square failure masks for the four linear forms
$x$, $6x - 1$, $2x - 1$, and $6x - 7$ (`arXiv:2610.07214`), together with the fast batched
segment evaluator `checkSeg` and its soundness theorem `checkSeg_sound`.

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms, zero `native_decide`).

## Main declarations

- Modular inverses and initial residues: `inv6`, `k0Form0`, `k0Form1`, `k0Form2`, `k0Form3`.
- Linear-form bitmask evaluators: `markPrimeSq`, `markM`, `failForm`, `or4`, `treeOr4`,
  `markLarge`, `k0Tuple`, `marksForQSmall`, `marksForQLarge`, `marksForMSmall`,
  `marksForMLarge`, `failFour`, `checkSeg`, `checkSeg_def`.
- Soundness theorem: `checkSeg_sound`.

## Source correspondence

- `Harman-Paquin-arXiv.tex`, Section 5:
  four-form prime-square sieve and soundness for `\label{thm:computational}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07214.ComputationSieve

open Papers.arxiv_2610_07214

/-- Multiplicative inverse of `6` modulo `q2 = q * q` when `q = 6 * m ± 1`, computed via
Hensel lifting from the inverse modulo `q`. -/
def inv6 (q q2 : ℕ) : ℕ :=
  let u := if q % 6 == 5 then (q + 1) / 6 else q - (q - 1) / 6
  (u * (2 * q2 + 2 - 6 * u)) % q2

private lemma mod_eq_one_of_linear_decomp {a b c q2 : ℕ} (hq2 : 1 < q2)
    (h1 : a + q2 * b = q2 * c + 1) : a % q2 = 1 := by
  have hmod := congr_arg (· % q2) h1
  rwa [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hq2] at hmod

private lemma mod_eq_one_of_six_mul_val {q2 val c inv : ℕ} (hq2 : 1 < q2)
    (hinv : inv = val % q2) (hval : 6 * val = q2 * c + 1) : (6 * inv) % q2 = 1 := by
  refine mod_eq_one_of_linear_decomp (b := 6 * (val / q2)) (c := c) hq2 ?_
  calc
    6 * inv + q2 * (6 * (val / q2)) = 6 * (q2 * (val / q2) + inv) := by ring
    _ = 6 * val := by rw [hinv, Nat.div_add_mod]
    _ = q2 * c + 1 := hval

private lemma six_mul_inv6_mod {m q : ℕ} (hm : 1 ≤ m)
    (hq : q = 6 * m - 1 ∨ q = 6 * m + 1) : (6 * inv6 q (q * q)) % (q * q) = 1 := by
  rcases hq with rfl | rfl
  · set q := 6 * m - 1; set q2 := q * q
    have hq5 : 5 ≤ q := by omega
    have hq2_25 : 25 ≤ q2 := Nat.mul_le_mul hq5 hq5
    have hq_le_q2 : q ≤ q2 := Nat.le_mul_self q
    have hle_sub : 6 * m ≤ 2 * q2 + 2 := by omega
    have hinv_eq : inv6 q q2 = (m * (2 * q2 + 2 - 6 * m)) % q2 := by
      simp [inv6, show q % 6 = 5 by omega, show (q + 1) / 6 = m by omega]
    set val := m * (2 * q2 + 2 - 6 * m)
    have hval_add : val + m * (6 * m) = m * (2 * q2 + 2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle_sub]
    have h6m_eq : 6 * m = q + 1 := by omega
    have h1 : 6 * val + (q + 1) * (q + 1) = (q + 1) * (2 * q2 + 2) := by
      calc 6 * val + (q + 1) * (q + 1) = 6 * (val + m * (6 * m)) := by rw [← h6m_eq]; ring
        _ = (q + 1) * (2 * q2 + 2) := by rw [hval_add, ← h6m_eq]; ring
    have h2 : (q + 1) * (2 * q2 + 2) = (q2 * (2 * q + 1) + 1) + (q + 1) * (q + 1) := by
      dsimp [q2]; ring
    exact mod_eq_one_of_six_mul_val (c := 2 * q + 1) (by omega) hinv_eq (by omega)
  · set q := 6 * m + 1; set q2 := q * q
    have hq5 : 5 ≤ q := by omega
    have hq2_25 : 25 ≤ q2 := Nat.mul_le_mul hq5 hq5
    have h5q_le_q2 : 5 * q ≤ q2 := Nat.mul_le_mul_right q hq5
    have hle_sub : 6 * (5 * m + 1) ≤ 2 * q2 + 2 := by omega
    have hinv_eq : inv6 q q2 = ((5 * m + 1) * (2 * q2 + 2 - 6 * (5 * m + 1))) % q2 := by
      simp [inv6, show q % 6 = 1 by omega, show (q - 1) / 6 = m by omega,
        show q - m = 5 * m + 1 by omega]
    set u := 5 * m + 1; set val := u * (2 * q2 + 2 - 6 * u)
    have hval_add : val + u * (6 * u) = u * (2 * q2 + 2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle_sub]
    have h6u_eq : 6 * u = 5 * q + 1 := by omega
    set c := 10 * q - 23
    have hc_eq : c + 23 = 10 * q := by omega
    have h1 : 6 * val + (5 * q + 1) * (5 * q + 1) = (5 * q + 1) * (2 * q2 + 2) := by
      calc 6 * val + (5 * q + 1) * (5 * q + 1)
          = 6 * (val + u * (6 * u)) := by rw [← h6u_eq]; ring
        _ = (5 * q + 1) * (2 * q2 + 2) := by rw [hval_add, ← h6u_eq]; ring
    have h2 : (5 * q + 1) * (2 * q2 + 2) = (q2 * c + 1) + (5 * q + 1) * (5 * q + 1) := by
      calc (5 * q + 1) * (2 * q2 + 2)
          = q * q * (c + 23) + 2 * (q * q) + 10 * q + 2 := by dsimp [q2]; rw [hc_eq]; ring
        _ = (q2 * c + 1) + (5 * q + 1) * (5 * q + 1) := by dsimp [q2]; ring
    exact mod_eq_one_of_six_mul_val (c := c) (by omega) hinv_eq (by omega)

/-- Least index `k₀ < q2` with `q2 ∣ 6 * k₀ + 1`. -/
def k0Form0 (q q2 : ℕ) : ℕ :=
  (q2 - inv6 q q2) % q2

/-- Least index `k₀ < q2` with `q2 ∣ 36 * k₀ + 5`. -/
def k0Form1 (q q2 : ℕ) : ℕ :=
  let i6 := inv6 q q2
  let i36 := (i6 * i6) % q2
  (q2 - (5 * i36) % q2) % q2

/-- Least index `k₀ < q2` with `q2 ∣ 12 * k₀ + 1`. -/
def k0Form2 (q q2 : ℕ) : ℕ :=
  let i6 := inv6 q q2
  let i2 := (q2 + 1) / 2
  let i12 := (i2 * i6) % q2
  (q2 - i12) % q2

/-- Least index `k₀ < q2` with `q2 ∣ 36 * k₀ - 1`. -/
def k0Form3 (q q2 : ℕ) : ℕ :=
  let i6 := inv6 q q2
  (i6 * i6) % q2

/-- Bitmask marking segment indices where `q ^ 2` divides the linear form given by `k0Fn`. -/
def markPrimeSq (sLen base q : ℕ) (k0Fn : ℕ → ℕ → ℕ) : ℕ :=
  let q2 := q * q
  markAPRaw sLen (firstInSeg base (k0Fn q q2) q2) q2

/-- Combined bitmask for the candidate pair `6 * m - 1` and `6 * m + 1`. -/
def markM (sLen base m : ℕ) (k0Fn : ℕ → ℕ → ℕ) : ℕ :=
  markPrimeSq sLen base (6 * m - 1) k0Fn ||| markPrimeSq sLen base (6 * m + 1) k0Fn

/-- Bitmask of all segment indices where one of `(6 * m ± 1) ^ 2` (`m < maxM base`) divides
the linear form encoded by `k0Fn`. -/
def failForm (sLen base : ℕ) (k0Fn : ℕ → ℕ → ℕ) : ℕ :=
  let lim := maxM base
  treeOr (fun d ↦ if d + 1 < min 57 lim then markM sLen base (d + 1) k0Fn else 0) 6 0 |||
    treeOr (fun d ↦ if d + 57 < lim then markM sLen base (d + 57) k0Fn else 0) 11 0

private lemma testBit_failForm {sLen base m q j : ℕ} (k0Fn : ℕ → ℕ → ℕ)
    (hm1 : 1 ≤ m) (hm_max : m < maxM base) (hq : q = 6 * m - 1 ∨ q = 6 * m + 1)
    (hj : j < sLen) (hmult : ∃ t : ℕ, base + j = k0Fn q (q * q) + t * (q * q)) :
    (failForm sLen base k0Fn).testBit j = true := by
  have hq_pos : 0 < q := by omega
  have hq2_pos : 0 < q * q := Nat.mul_pos hq_pos hq_pos
  have hmark : (markPrimeSq sLen base q k0Fn).testBit j = true := by
    rw [markPrimeSq, testBit_markAPRaw hq2_pos hj, ← firstInSeg_iff hq2_pos]; exact hmult
  have hmarkM : (markM sLen base m k0Fn).testBit j = true := by
    rw [markM, Nat.testBit_lor, Bool.or_eq_true]
    rcases hq with rfl | rfl
    · exact Or.inl hmark
    · exact Or.inr hmark
  rw [failForm, Nat.testBit_lor, Bool.or_eq_true]
  rcases lt_or_ge m 57 with hm57 | hm57
  · left; rw [testBit_treeOr]
    refine ⟨m - 1, by omega, ?_⟩
    rw [zero_add, ite_eq_left (by omega), show m - 1 + 1 = m by omega]; exact hmarkM
  · right; rw [testBit_treeOr]
    have hmax_le : maxM base ≤ 1667 := by rw [maxM_def]; exact Nat.min_le_left _ _
    refine ⟨m - 57, by omega, ?_⟩
    rw [zero_add, ite_eq_left (by omega), show m - 57 + 57 = m by omega]; exact hmarkM

private lemma exists_eq_add_mul_of_dvd_linear {a b k0 k q2 : ℕ}
    (hcop : Nat.Coprime a q2) (hk0 : k0 < q2)
    (hd0 : q2 ∣ a * k0 + b) (hd : q2 ∣ a * k + b) : ∃ t : ℕ, k = k0 + t * q2 := by
  rcases lt_or_ge k k0 with hlt | hge
  · have hdvd_mul : q2 ∣ a * (k0 - k) := by
      have hsum : a * (k0 - k) + (a * k + b) = a * k0 + b := by
        rw [Nat.mul_sub_left_distrib]; have : a * k ≤ a * k0 := Nat.mul_le_mul_left a hlt.le; omega
      exact (Nat.dvd_add_left hd).mp (hsum ▸ hd0)
    have hle : q2 ≤ k0 - k := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hdvd_mul)
    omega
  · have hdvd_mul : q2 ∣ a * (k - k0) := by
      have hsum : a * (k - k0) + (a * k0 + b) = a * k + b := by
        rw [Nat.mul_sub_left_distrib]; have : a * k0 ≤ a * k := Nat.mul_le_mul_left a hge; omega
      exact (Nat.dvd_add_left hd0).mp (hsum ▸ hd)
    obtain ⟨t, ht⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd_mul
    rw [Nat.mul_comm] at ht; exact ⟨t, by omega⟩

private lemma exists_prime_six_mul_of_sq_dvd {v : ℕ} (hv_pos : 0 < v) (hv_lt : v < 10 ^ 8)
    (hnsq : ¬ Squarefree v) (h2 : ¬ 2 ∣ v) (h3 : ¬ 3 ∣ v) :
    ∃ m q : ℕ, 1 ≤ m ∧ m ≤ 1666 ∧ (q = 6 * m - 1 ∨ q = 6 * m + 1) ∧ q * q ∣ v ∧
      q * q ≤ v := by
  obtain ⟨q, hq_prime, hq_sq⟩ := not_squarefree_iff_exists_prime_sq_dvd.mp hnsq
  have hqq : q * q ∣ v := by simpa [sq] using hq_sq
  have hqq_le : q * q ≤ v := Nat.le_of_dvd hv_pos hqq
  obtain ⟨d, hd_lt, hd_eq⟩ := six_mul_idx_of_prime_sq_le hq_prime
    hqq_le hv_lt h2 h3 (dvd_trans ⟨q, rfl⟩ hqq)
  rcases hd_eq with rfl | rfl
  · exact ⟨d + 1, 6 * d + 5, by omega, by omega, Or.inl (by omega), hqq, hqq_le⟩
  · exact ⟨d + 1, 6 * d + 7, by omega, by omega, Or.inr (by omega), hqq, hqq_le⟩

private lemma m_lt_maxM_of_sq_dvd {base j m q v : ℕ} (hm : 1 ≤ m)
    (hq : q = 6 * m - 1 ∨ q = 6 * m + 1) (hj : j < segLen) (hlim : base + j < limitK)
    (hqq_le : q * q ≤ v) (hv_lt : v < 36 * (base + j) + 7) : m < maxM base := by
  have h6m_le_q : 6 * m - 1 ≤ q := by omega
  have hsq_le : (6 * m - 1) * (6 * m - 1) ≤ q * q := Nat.mul_le_mul h6m_le_q h6m_le_q
  have hlt_1667 : m < 1667 := by
    by_contra hge
    have h1 : 10001 ≤ 6 * m - 1 := by omega
    have h2 : 10001 * 10001 ≤ (6 * m - 1) * (6 * m - 1) := by nlinarith
    rw [limitK_def] at hlim; omega
  set s := 36 * min limitK (base + segLen) + 7
  have hmin : base + j < min limitK (base + segLen) :=
    lt_min hlim (Nat.add_lt_add_left hj base)
  have hv_s : v < s := lt_trans hv_lt
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hmin (by omega)) 7)
  set x0 := 1 <<< (Nat.log2 s / 2 + 1)
  have hx0_pos : 0 < x0 := by simp [x0, Nat.one_shiftLeft]
  set y := 6 * m - 1
  have hdiv : x0 * (s / x0) + s % x0 = s := Nat.div_add_mod s x0
  have hmod : s % x0 < x0 := Nat.mod_lt s hx0_pos
  have hs_le : s ≤ x0 * (s / x0 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hy_sq : y * y < x0 * (s / x0 + 1) :=
    lt_of_le_of_lt (le_trans hsq_le hqq_le) (lt_of_lt_of_le hv_s hs_le)
  have h2xy : x0 * (2 * y) < x0 * (x0 + s / x0 + 1) := by
    rw [show x0 * (2 * y) = 2 * x0 * y by ring]
    zify at hy_sq ⊢; nlinarith [sq_nonneg ((y : ℤ) - (x0 : ℤ))]
  have h2y : 2 * y < x0 + s / x0 + 1 := Nat.lt_of_mul_lt_mul_left h2xy
  have hy_le : y ≤ (x0 + s / x0) / 2 := by omega
  have hlt_ub : m < (x0 + s / x0) / 2 / 6 + 2 := by omega
  rw [maxM_def]; exact lt_min hlt_1667 hlt_ub

private lemma coprime_six_of_six_mul {m q : ℕ} (hm : 1 ≤ m)
    (hq : q = 6 * m - 1 ∨ q = 6 * m + 1) : Nat.Coprime 6 (q * q) := by
  have hcop1 : Nat.Coprime 6 q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    rcases hq with rfl | rfl
    · have h1 : Nat.gcd 6 (6 * m - 1) ∣ 6 * m - (6 * m - 1) :=
        Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left 6 (6 * m - 1)) m)
          (Nat.gcd_dvd_right 6 (6 * m - 1))
      rw [show 6 * m - (6 * m - 1) = 1 by omega] at h1; exact Nat.eq_one_of_dvd_one h1
    · have h1 : Nat.gcd 6 (6 * m + 1) ∣ (6 * m + 1) - 6 * m :=
        Nat.dvd_sub (Nat.gcd_dvd_right 6 (6 * m + 1))
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_left 6 (6 * m + 1)) m)
      rw [show (6 * m + 1) - 6 * m = 1 by omega] at h1; exact Nat.eq_one_of_dvd_one h1
  exact hcop1.mul_right hcop1

private lemma coprime_twelve_of_six_mul {m q : ℕ} (hm : 1 ≤ m)
    (hq : q = 6 * m - 1 ∨ q = 6 * m + 1) : Nat.Coprime 12 (q * q) :=
  ((coprime_six_of_six_mul hm hq).coprime_dvd_left (by decide : 2 ∣ 6)).mul_left
    (coprime_six_of_six_mul hm hq)

private lemma coprime_thirtySix_of_six_mul {m q : ℕ} (hm : 1 ≤ m)
    (hq : q = 6 * m - 1 ∨ q = 6 * m + 1) : Nat.Coprime 36 (q * q) :=
  (coprime_six_of_six_mul hm hq).mul_left (coprime_six_of_six_mul hm hq)

private lemma dvd_linear_sub_of_mod_one {a b i q2 : ℕ} (hq2 : 0 < q2)
    (hmod : (a * i) % q2 = 1) : q2 ∣ a * ((q2 - (b * i) % q2) % q2) + b := by
  have hdvd_i : q2 ∣ a * i - 1 := ⟨a * i / q2, by have := Nat.div_add_mod (a * i) q2; omega⟩
  have h1 : 1 ≤ a * i := by
    by_contra hlt; have h0 : a * i = 0 := by omega
    rw [h0, Nat.zero_mod] at hmod; omega
  set r := (b * i) % q2
  have hr_lt : r < q2 := Nat.mod_lt _ hq2
  have hdvd_kr : q2 ∣ (q2 - r) % q2 + b * i := by
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · simp [hr0, Nat.dvd_of_mod_eq_zero hr0]
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hdiv := Nat.div_add_mod (b * i) q2
      refine ⟨b * i / q2 + 1, ?_⟩; rw [Nat.mul_add, Nat.mul_one]; omega
  have hsum : (a * ((q2 - r) % q2) + b) + b * (a * i - 1) =
      a * ((q2 - r) % q2 + b * i) := by zify [h1]; ring
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hdvd_i b)).mp
    (hsum ▸ dvd_mul_of_dvd_right hdvd_kr a)

private lemma thirtySix_mul_sq_inv6_mod {q2 i6 : ℕ} (hq2_gt : 1 < q2)
    (hi6_mod : (6 * i6) % q2 = 1) : (36 * ((i6 * i6) % q2)) % q2 = 1 := by
  have hdiv6 := Nat.div_add_mod (6 * i6) q2
  set c := (6 * i6) / q2
  have h6_sq : 36 * (i6 * i6) = q2 * (q2 * c * c + 2 * c) + 1 := by
    have : 36 * (i6 * i6) = (6 * i6) * (6 * i6) := by ring
    rw [this, show 6 * i6 = q2 * c + 1 by omega]; ring
  have h1 : 36 * ((i6 * i6) % q2) + q2 * (36 * ((i6 * i6) / q2)) =
      q2 * (q2 * c * c + 2 * c) + 1 := by
    calc 36 * ((i6 * i6) % q2) + q2 * (36 * ((i6 * i6) / q2))
        = 36 * (q2 * ((i6 * i6) / q2) + (i6 * i6) % q2) := by ring
      _ = 36 * (i6 * i6) := by rw [Nat.div_add_mod]
      _ = q2 * (q2 * c * c + 2 * c) + 1 := h6_sq
  exact mod_eq_one_of_linear_decomp hq2_gt h1

private lemma failForm_sound_of_dvd {base j a v : ℕ} (b : ℕ → ℕ) (k0Fn : ℕ → ℕ → ℕ)
    (hj : j < segLen) (hlim : base + j < limitK)
    (hbit : (failForm segLen base k0Fn).testBit j = false)
    (hv_pos : 0 < v) (hv_bound : v < 36 * (base + j) + 7) (h2 : ¬ 2 ∣ v) (h3 : ¬ 3 ∣ v)
    (hcop : ∀ m q : ℕ, 1 ≤ m → (q = 6 * m - 1 ∨ q = 6 * m + 1) → Nat.Coprime a (q * q))
    (hk0_lt : ∀ q : ℕ, 5 ≤ q → k0Fn q (q * q) < q * q)
    (hdvd_k0 : ∀ m q : ℕ, 1 ≤ m → (q = 6 * m - 1 ∨ q = 6 * m + 1) →
      q * q ∣ a * k0Fn q (q * q) + b (q * q))
    (hdvd_v : ∀ q2 : ℕ, 25 ≤ q2 → q2 ∣ v → q2 ∣ a * (base + j) + b q2) : Squarefree v := by
  by_contra hnsq
  have hv_lt : v < 10 ^ 8 := by rw [limitK_def] at hlim; omega
  obtain ⟨m, q, hm1, _, hq, hqq, hqq_le⟩ :=
    exists_prime_six_mul_of_sq_dvd hv_pos hv_lt hnsq h2 h3
  have hm_max := m_lt_maxM_of_sq_dvd hm1 hq hj hlim hqq_le hv_bound
  have hq5 : 5 ≤ q := by omega
  obtain ⟨t, ht⟩ := exists_eq_add_mul_of_dvd_linear
    (hcop m q hm1 hq) (hk0_lt q hq5) (hdvd_k0 m q hm1 hq)
    (hdvd_v (q * q) (Nat.mul_le_mul hq5 hq5) hqq)
  have htrue := testBit_failForm k0Fn hm1 hm_max hq hj ⟨t, ht⟩
  rw [hbit] at htrue; contradiction

private lemma fail0_sound {base j : ℕ} (hj : j < segLen) (hlim : base + j < limitK)
    (hbit : (failForm segLen base k0Form0).testBit j = false) :
    Squarefree (6 * (base + j) + 1) := by
  refine failForm_sound_of_dvd (fun _ ↦ 1) k0Form0 hj hlim hbit (by omega)
    (by omega) (by omega) (by omega) (fun _ _ ↦ coprime_six_of_six_mul)
    (fun q hq ↦ Nat.mod_lt _ (by nlinarith)) (fun m q hm hq ↦ ?_) (fun _ _ h ↦ h)
  have hq5 : 5 ≤ q := by omega
  have hq2_pos : 0 < q * q := by nlinarith
  have hi6_lt : inv6 q (q * q) < q * q := by dsimp only [inv6]; exact Nat.mod_lt _ hq2_pos
  simpa [k0Form0, Nat.mod_eq_of_lt hi6_lt] using
    dvd_linear_sub_of_mod_one (a := 6) (b := 1) hq2_pos (six_mul_inv6_mod hm hq)

private lemma fail1_sound {base j : ℕ} (hj : j < segLen) (hlim : base + j < limitK)
    (hbit : (failForm segLen base k0Form1).testBit j = false) :
    Squarefree (6 * (6 * (base + j) + 1) - 1) := by
  rw [show 6 * (6 * (base + j) + 1) - 1 = 36 * (base + j) + 5 by omega]
  refine failForm_sound_of_dvd (fun _ ↦ 5) k0Form1 hj hlim hbit (by omega)
    (by omega) (by omega) (by omega) (fun _ _ ↦ coprime_thirtySix_of_six_mul)
    (fun q hq ↦ Nat.mod_lt _ (by nlinarith)) (fun m q hm hq ↦ ?_) (fun _ _ h ↦ h)
  have hq5 : 5 ≤ q := by omega
  exact dvd_linear_sub_of_mod_one (a := 36) (b := 5) (by nlinarith)
    (thirtySix_mul_sq_inv6_mod (by nlinarith) (six_mul_inv6_mod hm hq))

private lemma fail2_sound {base j : ℕ} (hj : j < segLen) (hlim : base + j < limitK)
    (hbit : (failForm segLen base k0Form2).testBit j = false) :
    Squarefree (2 * (6 * (base + j) + 1) - 1) := by
  rw [show 2 * (6 * (base + j) + 1) - 1 = 12 * (base + j) + 1 by omega]
  refine failForm_sound_of_dvd (fun _ ↦ 1) k0Form2 hj hlim hbit (by omega)
    (by omega) (by omega) (by omega) (fun _ _ ↦ coprime_twelve_of_six_mul)
    (fun q hq ↦ Nat.mod_lt _ (by nlinarith)) (fun m q hm hq ↦ ?_) (fun _ _ h ↦ h)
  set q2 := q * q
  have hq5 : 5 ≤ q := by omega
  have hq2_25 : 25 ≤ q2 := Nat.mul_le_mul hq5 hq5
  have hq2_pos : 0 < q2 := by omega
  have hi6_mod : (6 * inv6 q q2) % q2 = 1 := six_mul_inv6_mod hm hq
  set i6 := inv6 q q2; set i2 := (q2 + 1) / 2; set i12 := (i2 * i6) % q2
  have hq_odd : q % 2 = 1 := by omega
  have hq2_odd : q2 % 2 = 1 := by dsimp [q2]; rw [Nat.mul_mod, hq_odd]
  have h2i2 : 2 * i2 = q2 + 1 := by have := Nat.div_add_mod (q2 + 1) 2; omega
  have h12i12_mod : (12 * i12) % q2 = 1 := by
    have := Nat.div_add_mod (6 * i6) q2; set c := (6 * i6) / q2
    have h12_prod : 12 * (i2 * i6) = q2 * (q2 * c + c + 1) + 1 := by
      rw [show 12 * (i2 * i6) = (2 * i2) * (6 * i6) by ring, h2i2,
        show 6 * i6 = q2 * c + 1 by omega]; ring
    refine mod_eq_one_of_linear_decomp (b := 12 * ((i2 * i6) / q2)) (c := q2 * c + c + 1)
      (by omega) ?_
    calc 12 * i12 + q2 * (12 * ((i2 * i6) / q2))
        = 12 * (q2 * ((i2 * i6) / q2) + i12) := by ring
      _ = 12 * (i2 * i6) := by rw [Nat.div_add_mod]
      _ = q2 * (q2 * c + c + 1) + 1 := h12_prod
  simpa [k0Form2, i12, i2, i6, Nat.mod_eq_of_lt (Nat.mod_lt (i2 * i6) hq2_pos)] using
    dvd_linear_sub_of_mod_one (a := 12) (b := 1) hq2_pos h12i12_mod

private lemma fail3_sound {base j : ℕ} (hpos : 1 ≤ base + j) (hj : j < segLen)
    (hlim : base + j < limitK)
    (hbit : (failForm segLen base k0Form3).testBit j = false) :
    Squarefree (6 * (6 * (base + j) + 1) - 7) := by
  rw [show 6 * (6 * (base + j) + 1) - 7 = 36 * (base + j) - 1 by omega]
  refine failForm_sound_of_dvd (fun q2 ↦ q2 - 1) k0Form3 hj hlim hbit (by omega)
    (by omega) (by omega) (by omega) (fun _ _ ↦ coprime_thirtySix_of_six_mul)
    (fun q hq ↦ Nat.mod_lt _ (by nlinarith)) (fun m q hm hq ↦ ?_) (fun q2 hq2 ⟨c, hc⟩ ↦ ?_)
  · set q2 := q * q; have hq5 : 5 ≤ q := by omega
    have hq2_25 : 25 ≤ q2 := Nat.mul_le_mul hq5 hq5
    have h36_mod : (36 * k0Form3 q q2) % q2 = 1 :=
      thirtySix_mul_sq_inv6_mod (by omega) (six_mul_inv6_mod hm hq)
    have h1 : 1 ≤ 36 * k0Form3 q q2 := by
      by_contra hlt; have h0 : 36 * k0Form3 q q2 = 0 := by omega
      rw [h0, Nat.zero_mod] at h36_mod; omega
    have := Nat.div_add_mod (36 * k0Form3 q q2) q2
    refine ⟨36 * k0Form3 q q2 / q2 + 1, ?_⟩; rw [Nat.mul_add, Nat.mul_one]; omega
  · refine ⟨c + 1, ?_⟩
    have hpos36 : 1 ≤ 36 * (base + j) := by omega
    calc 36 * (base + j) + (q2 - 1) = (36 * (base + j) - 1) + q2 := by omega
      _ = q2 * (c + 1) := by rw [hc]; ring

/-- Componentwise bitwise OR of two 4-tuples of bitmasks. -/
def or4 (a b : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (a.1 ||| b.1, a.2.1 ||| b.2.1, a.2.2.1 ||| b.2.2.1, a.2.2.2 ||| b.2.2.2)

/-- Balanced binary tree bitwise OR over 4-tuples of bitmasks. -/
def treeOr4 (f : ℕ → ℕ × ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, idx => f idx
  | d + 1, idx => or4 (treeOr4 f d idx) (treeOr4 f d (idx + (1 <<< d)))

private lemma treeOr4_eq_tuple (f : ℕ → ℕ × ℕ × ℕ × ℕ) (d idx : ℕ) :
    treeOr4 f d idx =
      (treeOr (fun i ↦ (f i).1) d idx,
       treeOr (fun i ↦ (f i).2.1) d idx,
       treeOr (fun i ↦ (f i).2.2.1) d idx,
       treeOr (fun i ↦ (f i).2.2.2) d idx) := by
  induction d generalizing idx with
  | zero => rfl
  | succ d ih => simp [treeOr4, treeOr_succ, or4, ih]

/-- Fast bitmask for strides `q2 ≥ segLen`, setting at most a single bit in the segment. -/
def markLarge (base k0 q2 : ℕ) : ℕ :=
  let first := if base ≤ k0 then k0 - base
    else
      let rem := (base - k0) % q2
      if rem == 0 then 0 else q2 - rem
  if first < segLen then 1 <<< first else 0

private lemma markLarge_eq_markAPRaw {base k0 q2 : ℕ} (hle : segLen ≤ q2) (hk0 : k0 < q2) :
    markLarge base k0 q2 = markAPRaw segLen (firstInSeg base k0 q2) q2 := by
  have hseg_pos : 0 < segLen := by rw [segLen_def]; decide
  have hfirst_eq : (if base ≤ k0 then k0 - base
      else if (base - k0) % q2 == 0 then 0 else q2 - (base - k0) % q2) =
      firstInSeg base k0 q2 := by
    rw [firstInSeg_def]
    split_ifs with h1 h2
    · rfl
    · simp [beq_iff_eq.mp h2]
    · rw [beq_iff_eq] at h2
      have := Nat.mod_lt (base - k0) (by omega : 0 < q2)
      exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [markLarge, markAPRaw_def, hfirst_eq, ite_eq_left hle]

/-- Combined initial residue offsets `(k0Form0, k0Form1, k0Form2, k0Form3)` for prime `q`. -/
def k0Tuple (q u : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let q2 := q * q
  let i6 := (u * (2 * q2 + 2 - 6 * u)) % q2
  let i36 := (i6 * i6) % q2
  let i2 := (q2 + 1) / 2
  let i12 := (i2 * i6) % q2
  ((q2 - i6) % q2, (q2 - (5 * i36) % q2) % q2, (q2 - i12) % q2, i36)

/-- Four-form bitmask tuple for small prime `q` (`q ^ 2` may be smaller than `segLen`). -/
def marksForQSmall (base q u : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let q2 := q * q
  let ks := k0Tuple q u
  (markAPRaw segLen (firstInSeg base ks.1 q2) q2,
   markAPRaw segLen (firstInSeg base ks.2.1 q2) q2,
   markAPRaw segLen (firstInSeg base ks.2.2.1 q2) q2,
   markAPRaw segLen (firstInSeg base ks.2.2.2 q2) q2)

/-- Four-form bitmask tuple for large prime `q` (`segLen ≤ q ^ 2`). -/
def marksForQLarge (base q u : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let q2 := q * q
  let ks := k0Tuple q u
  (markLarge base ks.1 q2, markLarge base ks.2.1 q2,
   markLarge base ks.2.2.1 q2, markLarge base ks.2.2.2 q2)

private lemma marksForQLarge_eq_small {base q u : ℕ} (hle : segLen ≤ q * q) :
    marksForQLarge base q u = marksForQSmall base q u := by
  have hseg : 0 < segLen := by rw [segLen_def]; decide
  have hpos : 0 < q * q := by omega
  rw [marksForQLarge, marksForQSmall, k0Tuple]; dsimp only
  rw [markLarge_eq_markAPRaw hle (Nat.mod_lt _ hpos),
      markLarge_eq_markAPRaw hle (Nat.mod_lt _ hpos),
      markLarge_eq_markAPRaw hle (Nat.mod_lt _ hpos),
      markLarge_eq_markAPRaw hle (Nat.mod_lt _ hpos)]

/-- Combined four-form bitmask tuple for the pair `6 * m ± 1` (`m < 57`). -/
def marksForMSmall (base m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  or4 (marksForQSmall base (6 * m - 1) m) (marksForQSmall base (6 * m + 1) (5 * m + 1))

/-- Combined four-form bitmask tuple for the pair `6 * m ± 1` (`57 ≤ m`). -/
def marksForMLarge (base m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  or4 (marksForQLarge base (6 * m - 1) m) (marksForQLarge base (6 * m + 1) (5 * m + 1))

private lemma marksForMLarge_eq_small {base m : ℕ} (hm : 57 ≤ m) :
    marksForMLarge base m = marksForMSmall base m := by
  have h1 : 341 ≤ 6 * m - 1 := by omega
  have h2 : 341 ≤ 6 * m + 1 := by omega
  have hseg : segLen ≤ 341 * 341 := by rw [segLen_def]; decide
  have hsq1 : segLen ≤ (6 * m - 1) * (6 * m - 1) := le_trans hseg (Nat.mul_le_mul h1 h1)
  have hsq2 : segLen ≤ (6 * m + 1) * (6 * m + 1) := le_trans hseg (Nat.mul_le_mul h2 h2)
  rw [marksForMLarge, marksForMSmall, marksForQLarge_eq_small hsq1, marksForQLarge_eq_small hsq2]

/-- Simultaneous four-form failure bitmask tuple for the segment starting at `base`. -/
def failFour (base : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let lim := maxM base
  or4
    (treeOr4 (fun d ↦
      if d + 1 < min 57 lim then marksForMSmall base (d + 1) else (0, 0, 0, 0)) 6 0)
    (treeOr4 (fun d ↦
      if d + 57 < lim then marksForMLarge base (d + 57) else (0, 0, 0, 0)) 11 0)

private lemma marksForMSmall_eq {base m : ℕ} (hm : 1 ≤ m) :
    marksForMSmall base m =
      (markM segLen base m k0Form0, markM segLen base m k0Form1,
       markM segLen base m k0Form2, markM segLen base m k0Form3) := by
  have hinv1 : inv6 (6 * m - 1) ((6 * m - 1) * (6 * m - 1)) =
      (m * (2 * ((6 * m - 1) * (6 * m - 1)) + 2 - 6 * m)) %
        ((6 * m - 1) * (6 * m - 1)) := by
    simp [inv6, show (6 * m - 1) % 6 = 5 by omega, show (6 * m - 1 + 1) / 6 = m by omega]
  have hinv2 : inv6 (6 * m + 1) ((6 * m + 1) * (6 * m + 1)) =
      ((5 * m + 1) * (2 * ((6 * m + 1) * (6 * m + 1)) + 2 - 6 * (5 * m + 1))) %
        ((6 * m + 1) * (6 * m + 1)) := by
    simp [inv6, show (6 * m + 1) % 6 = 1 by omega, show 6 * m + 1 - m = 5 * m + 1 by omega]
  simp only [marksForMSmall, marksForQSmall, k0Tuple, markM, markPrimeSq, or4,
    k0Form0, k0Form1, k0Form2, k0Form3, hinv1, hinv2]

private lemma failFour_eq (base : ℕ) :
    failFour base =
      (failForm segLen base k0Form0, failForm segLen base k0Form1,
       failForm segLen base k0Form2, failForm segLen base k0Form3) := by
  have hsmall_fn :
      (fun d ↦ if d + 1 < min 57 (maxM base) then marksForMSmall base (d + 1) else (0, 0, 0, 0)) =
      (fun d ↦
        (if d + 1 < min 57 (maxM base) then markM segLen base (d + 1) k0Form0 else 0,
         if d + 1 < min 57 (maxM base) then markM segLen base (d + 1) k0Form1 else 0,
         if d + 1 < min 57 (maxM base) then markM segLen base (d + 1) k0Form2 else 0,
         if d + 1 < min 57 (maxM base) then markM segLen base (d + 1) k0Form3 else 0)) := by
    funext d; split_ifs; · exact marksForMSmall_eq (by omega)
    · rfl
  have hlarge_fn :
      (fun d ↦ if d + 57 < maxM base then marksForMLarge base (d + 57) else (0, 0, 0, 0)) =
      (fun d ↦
        (if d + 57 < maxM base then markM segLen base (d + 57) k0Form0 else 0,
         if d + 57 < maxM base then markM segLen base (d + 57) k0Form1 else 0,
         if d + 57 < maxM base then markM segLen base (d + 57) k0Form2 else 0,
         if d + 57 < maxM base then markM segLen base (d + 57) k0Form3 else 0)) := by
    funext d; split_ifs; · rw [marksForMLarge_eq_small (by omega), marksForMSmall_eq (by omega)]
    · rfl
  rw [failFour, hsmall_fn, hlarge_fn, treeOr4_eq_tuple, treeOr4_eq_tuple]
  rfl

/-- Boolean verifier checking segment `segIdx`: every active index where all four linear forms
are marked as potentially non-squarefree is either composite or a listed complete failure. -/
def checkSeg (segIdx : ℕ) : Bool :=
  let base := segIdx * segLen
  let fs := failFour base
  let failAll := fs.1 &&& fs.2.1 &&& fs.2.2.1 &&& fs.2.2.2 &&& activeMask base
  let allowed := compSeg base ||| excMask base
  (failAll ||| allowed) == allowed

/-- Definitional equality for `checkSeg`. -/
theorem checkSeg_def (segIdx : ℕ) :
    checkSeg segIdx =
      let base := segIdx * segLen
      let fs := failFour base
      let failAll := fs.1 &&& fs.2.1 &&& fs.2.2.1 &&& fs.2.2.2 &&& activeMask base
      let allowed := compSeg base ||| excMask base
      (failAll ||| allowed) == allowed :=
  rfl

/-- Soundness of `checkSeg`: if `checkSeg segIdx = true`, then every prime `36 * k + 7` in the
segment (`k = segIdx * segLen + j`, `1 ≤ k < limitK`) outside `completeFailuresBelow10Pow8`
satisfies `Squarefree (p - 2 ^ a)` for some `a ≤ 3` with `2 ^ a < p`. -/
theorem checkSeg_sound {segIdx j : ℕ} (hcheck : checkSeg segIdx = true)
    (hj : j < segLen) (hlim : segIdx * segLen + j < limitK)
    (hpos : 1 ≤ segIdx * segLen + j)
    (hprime : (36 * (segIdx * segLen + j) + 7).Prime)
    (hnot_exc : 36 * (segIdx * segLen + j) + 7 ∉ completeFailuresBelow10Pow8) :
    ∃ a ≤ 3, 2 ^ a < 36 * (segIdx * segLen + j) + 7 ∧
      Squarefree ((36 * (segIdx * segLen + j) + 7) - 2 ^ a) := by
  set base := segIdx * segLen
  set p := 36 * (base + j) + 7
  have hp36 : p ≡ 7 [MOD 36] := nat_modEq_36_iff_exists.mpr ⟨base + j, rfl⟩
  rw [exists_le_three_squarefree_sub_iff hp36, xCoord_36_mul_add_7]
  set f0 := failForm segLen base k0Form0
  set f1 := failForm segLen base k0Form1
  set f2 := failForm segLen base k0Form2
  set f3 := failForm segLen base k0Form3
  set failAll := f0 &&& f1 &&& f2 &&& f3 &&& activeMask base
  set allowed := compSeg base ||| excMask base
  rw [checkSeg, failFour_eq, beq_iff_eq] at hcheck
  rcases Bool.dichotomy ((compSeg base).testBit j) with hcomp_f | htrue
  · rcases Bool.dichotomy ((excMask base).testBit j) with hexc_f | htrue
    · have hallow_f : allowed.testBit j = false := by simp [allowed, hcomp_f, hexc_f]
      have hfailAll_f : failAll.testBit j = false := by
        have hbit_eq := congr_arg (fun n : ℕ ↦ n.testBit j) hcheck
        rw [Nat.testBit_lor, hallow_f, Bool.or_false] at hbit_eq; exact hbit_eq
      have hact_t : (activeMask base).testBit j = true :=
        (testBit_activeMask base j).mpr ⟨hj, hlim⟩
      simp only [failAll, Nat.testBit_land, hact_t, Bool.and_true] at hfailAll_f
      rcases Bool.dichotomy (f0.testBit j) with hb0 | hb0_t
      · exact Or.inl (fail0_sound hj hlim hb0)
      · rw [hb0_t, Bool.true_and] at hfailAll_f
        rcases Bool.dichotomy (f1.testBit j) with hb1 | hb1_t
        · exact Or.inr (Or.inl (fail1_sound hj hlim hb1))
        · rw [hb1_t, Bool.true_and] at hfailAll_f
          rcases Bool.dichotomy (f2.testBit j) with hb2 | hb2_t
          · exact Or.inr (Or.inr (Or.inl (fail2_sound hj hlim hb2)))
          · rw [hb2_t, Bool.true_and] at hfailAll_f
            exact Or.inr (Or.inr (Or.inr (fail3_sound hpos hj hlim hfailAll_f)))
    · exact absurd ((testBit_excMask base j).mp htrue).2 hnot_exc
  · exact absurd hprime (compSeg_sound hj htrue)

end Papers.arxiv_2610_07214.ComputationSieve
