module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "Restricted Binomial
   GCDs at Primes Congruent to -1", arXiv:2609.37754, https://arxiv.org/abs/2609.37754. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37754.Preliminaries
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plus-One Valuation Formula and Scaling Reduction for Restricted Binomial GCDs

This module establishes the plus-one valuation theorem (McTague's theorem in the $m \mid N$
divisibility regime) and the prime-power scaling reduction for the restricted binomial greatest
common divisor $G(N; m)$, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_37754.plusOneFormula`: the piecewise valuation formula evaluating to $1$
  when the base-$p$ digit sum $s_p(N)$ equals $m$ and $0$ otherwise.
* `Papers.arxiv_2609_37754.plus_one_valuation`,
  `Papers.arxiv_2609_37754.plus_one_valuation_mod`: the $p$-adic valuation formula
  $v_p(G(N; m)) = \mathrm{plusOneFormula}(m, p, N)$ for primes $p \equiv 1 \pmod m$ when
  $0 < m < N$ and $m \mid N$.
* `Papers.arxiv_2609_37754.borrowCount_pow_mul`,
  `Papers.arxiv_2609_37754.padicValNat_choose_pow_mul`: invariance of base-$p$ borrow counts
  and $p$-adic binomial valuations under simultaneous scaling by $p^c$.
* `Papers.arxiv_2609_37754.scaling_valuation`: the scaling identity
  $v_p(G(p^c N'; p^c q)) = v_p(G(N'; q))$ for every prime $p$ and all $c, q, N' \in \mathbb{N}$.

## Source correspondence

* : `plusOneFormula`, `plus_one_valuation`, and
  `plus_one_valuation_mod`.
* : `borrowCount_pow_mul`,
  `padicValNat_choose_pow_mul`, and `scaling_valuation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37754

/-! ### 1. The Plus-One Formula and Companion Lemmas -/

/-- The plus-one valuation formula $M_+(m, p, N)$, equal to $1$ when the base-$p$ digit sum of
$N$ equals $m$ and $0$ otherwise. -/
def plusOneFormula (m p N : ℕ) : ℕ := if (Nat.digits p N).sum = m then 1 else 0

/-- Definitional unfolding of `plusOneFormula`. -/
lemma plusOneFormula_def (m p N : ℕ) :
    plusOneFormula m p N = if (Nat.digits p N).sum = m then 1 else 0 := rfl

/-- Evaluation of `plusOneFormula` when the base-$p$ digit sum equals $m$. -/
@[simp]
lemma plusOneFormula_of_eq {m p N : ℕ} (h : (Nat.digits p N).sum = m) :
    plusOneFormula m p N = 1 := by
  rw [plusOneFormula_def]
  split_ifs
  rfl

/-- Evaluation of `plusOneFormula` when the base-$p$ digit sum differs from $m$. -/
@[simp]
lemma plusOneFormula_of_ne {m p N : ℕ} (h : (Nat.digits p N).sum ≠ m) :
    plusOneFormula m p N = 0 := by
  rw [plusOneFormula_def]
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- Characterization of when `plusOneFormula` equals $1$. -/
@[simp, grind =]
lemma plusOneFormula_eq_one_iff {m p N : ℕ} :
    plusOneFormula m p N = 1 ↔ (Nat.digits p N).sum = m := by
  rw [plusOneFormula_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Characterization of when `plusOneFormula` equals $0$. -/
@[simp, grind =]
lemma plusOneFormula_eq_zero_iff {m p N : ℕ} :
    plusOneFormula m p N = 0 ↔ (Nat.digits p N).sum ≠ m := by
  rw [plusOneFormula_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-! ### 2. The Plus-One Valuation Theorem -/

private lemma modEq_digits_sum_of_modEq {m p n : ℕ} (hm : 0 < m) (hpm : p ≡ 1 [MOD m]) :
    n ≡ (Nat.digits p n).sum [MOD m] := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
  · rw [Nat.ModEq, Nat.mod_one, Nat.mod_one]
  · have hmod1 : p % m = 1 := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hm1] at hpm
    exact Nat.modEq_digits_sum m p hmod1 n

private lemma dvd_iff_dvd_digits_sum {m p n : ℕ} (hm : 0 < m) (hpm : p ≡ 1 [MOD m]) :
    m ∣ n ↔ m ∣ (Nat.digits p n).sum := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, modEq_digits_sum_of_modEq hm hpm]

private lemma lt_of_prime_of_modEq_one {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hpm : p ≡ 1 [MOD m]) : m < p := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
  · exact hp.one_lt
  · have hmod1 : p % m = 1 := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hm1] at hpm
    by_contra hle
    have hpm_le : p ≤ m := Nat.not_lt.mp hle
    rcases hpm_le.eq_or_lt with rfl | hlt
    · simp at hmod1
    · rw [Nat.mod_eq_of_lt hlt] at hmod1
      have := hp.two_le
      lia

private lemma digits_sum_pos {p n : ℕ} (hn : 0 < n) : 0 < (Nat.digits p n).sum := by
  by_contra h0
  have hsum0 : (Nat.digits p n).sum = 0 := Nat.eq_zero_of_not_pos h0
  have hall0 : ∀ d ∈ Nat.digits p n, d = 0 := List.sum_eq_zero_iff.mp hsum0
  exact Nat.getLast_digit_ne_zero p hn.ne'
    (hall0 _ (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')))

private lemma digitSums_le_of_digits_le {p N k : ℕ}
    (h : ∀ i, (Nat.digits p k).getD i 0 ≤ (Nat.digits p N).getD i 0) :
    evenDigitSum p k ≤ evenDigitSum p N ∧ oddDigitSum p k ≤ oddDigitSum p N := by
  let B := max (Nat.digits p k).length (Nat.digits p N).length
  rw [evenDigitSum_eq_sum_range (le_max_left _ _ : (Nat.digits p k).length ≤ B),
    evenDigitSum_eq_sum_range (le_max_right _ _ : (Nat.digits p N).length ≤ B),
    oddDigitSum_eq_sum_range (le_max_left _ _ : (Nat.digits p k).length ≤ B),
    oddDigitSum_eq_sum_range (le_max_right _ _ : (Nat.digits p N).length ≤ B)]
  exact ⟨Finset.sum_le_sum fun i _ ↦ h i, Finset.sum_le_sum fun i _ ↦ h i⟩

private lemma eq_of_digits_le_and_sum_eq {p N k : ℕ} (hp : 2 ≤ p)
    (h : ∀ i, (Nat.digits p k).getD i 0 ≤ (Nat.digits p N).getD i 0)
    (hsum : (Nat.digits p k).sum = (Nat.digits p N).sum) :
    k = N := by
  have ⟨hev_le, hodd_le⟩ := digitSums_le_of_digits_le h
  have hadd_eq : evenDigitSum p k + oddDigitSum p k = evenDigitSum p N + oddDigitSum p N := by
    rwa [evenDigitSum_add_oddDigitSum, evenDigitSum_add_oddDigitSum]
  have hev_eq : evenDigitSum p k = evenDigitSum p N := by lia
  have hodd_eq : oddDigitSum p k = oddDigitSum p N := by lia
  let B := max (Nat.digits p k).length (Nat.digits p N).length
  rw [evenDigitSum_eq_sum_range (le_max_left _ _ : (Nat.digits p k).length ≤ B),
    evenDigitSum_eq_sum_range (le_max_right _ _ : (Nat.digits p N).length ≤ B)] at hev_eq
  rw [oddDigitSum_eq_sum_range (le_max_left _ _ : (Nat.digits p k).length ≤ B),
    oddDigitSum_eq_sum_range (le_max_right _ _ : (Nat.digits p N).length ≤ B)] at hodd_eq
  have hev_all : ∀ i ∈ (Finset.range B).filter Even,
      (Nat.digits p k).getD i 0 = (Nat.digits p N).getD i 0 :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ h i).mp hev_eq
  have hodd_all : ∀ i ∈ (Finset.range B).filter Odd,
      (Nat.digits p k).getD i 0 = (Nat.digits p N).getD i 0 :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ h i).mp hodd_eq
  have hall : ∀ i, (Nat.digits p k).getD i 0 = (Nat.digits p N).getD i 0 := by
    intro i
    by_cases hi : i < B
    · rcases Nat.even_or_odd i with he | ho
      · exact hev_all i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, he⟩)
      · exact hodd_all i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ho⟩)
    · have hge : B ≤ i := Nat.not_lt.mp hi
      rw [List.getD_eq_default _ _ ((le_max_left _ _).trans hge),
        List.getD_eq_default _ _ ((le_max_right _ _).trans hge)]
  have hle1 : k ≤ N := (le_and_borrowCount_eq_zero_of_digits_le hp h).1
  have hle2 : N ≤ k :=
    (le_and_borrowCount_eq_zero_of_digits_le hp fun i ↦ (hall i).symm.le).1
  exact le_antisymm hle1 hle2

private lemma digits_sum_eq_sum_range (p N : ℕ) :
    (Nat.digits p N).sum =
      ∑ i ∈ Finset.range (Nat.digits p N).length, (Nat.digits p N).getD i 0 := by
  rw [← evenDigitSum_add_oddDigitSum p N, evenDigitSum_def, oddDigitSum_def]
  have hunion : (Finset.range (Nat.digits p N).length).filter Even ∪
      (Finset.range (Nat.digits p N).length).filter Odd =
      Finset.range (Nat.digits p N).length := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦
      (Nat.even_or_odd i).imp (fun he ↦ ⟨hi, he⟩) (fun ho ↦ ⟨hi, ho⟩)⟩
  have hdisj : Disjoint ((Finset.range (Nat.digits p N).length).filter Even)
      ((Finset.range (Nat.digits p N).length).filter Odd) := by
    rw [Finset.disjoint_filter]
    intro i _ he ho
    exact (Nat.not_odd_iff_even.mpr he) ho
  rw [← Finset.sum_union hdisj, hunion]

private lemma mod_pow_succ_div_pow {p : ℕ} (hp : 0 < p) (x j : ℕ) :
    (x % p ^ (j + 1)) / p ^ j = x / p ^ j % p := by
  have hpow_pos : 0 < p ^ j := Nat.pow_pos hp
  have hdecomp : x = p ^ j * (p * (x / p ^ (j + 1))) + x % p ^ (j + 1) := by
    have h0 := (Nat.div_add_mod x (p ^ (j + 1))).symm
    rwa [pow_succ, mul_assoc] at h0
  have hdiv : x / p ^ j = p * (x / p ^ (j + 1)) + (x % p ^ (j + 1)) / p ^ j := by
    conv_lhs => rw [hdecomp, Nat.mul_add_div hpow_pos]
  have hlt : (x % p ^ (j + 1)) / p ^ j < p := by
    rw [Nat.div_lt_iff_lt_mul hpow_pos, mul_comm, ← pow_succ]
    exact Nat.mod_lt x (Nat.pow_pos hp)
  rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma exists_one_borrow_witness_plus_one {m N p : ℕ} (hm : 0 < m) (hN : m ∣ N)
    (hlt : m < N) (hp : p.Prime) (hpm : p ≡ 1 [MOD m]) (hsum : (Nat.digits p N).sum = m) :
    ∃ k, 0 < k ∧ k < N ∧ m ∣ k ∧ padicValNat p (N.choose k) ≤ 1 := by
  have hmp : m < p := lt_of_prime_of_modEq_one hm hp hpm
  have hN0 : 0 < N := hm.trans hlt
  have hlen : 2 ≤ (Nat.digits p N).length := by
    by_contra hlt2
    have hle1 : (Nat.digits p N).length ≤ 1 := Nat.not_lt.mp hlt2
    have hNp : N < p := by
      simpa using (Nat.digits_length_le_iff hp.one_lt N).mp hle1
    have hdig1 : Nat.digits p N = [N] := Nat.digits_of_lt p N hN0.ne' hNp
    rw [hdig1, List.sum_singleton] at hsum
    lia
  let b := (Nat.digits p N).length - 1
  have hb1 : 1 ≤ b := by lia
  have hblen : b + 1 = (Nat.digits p N).length := by lia
  have hb_log : Nat.log p N = b := by
    have hld := Nat.length_digits p N hp.one_lt hN0.ne'
    lia
  have hpow_le : p ^ b ≤ N :=
    (Nat.lt_digits_length_iff hp.one_lt N).mp (by lia : b < (Nat.digits p N).length)
  have hlt_pow : N < p ^ (b + 1) :=
    (Nat.digits_length_le_iff hp.one_lt N).mp hblen.symm.le
  have hdb_pos : 0 < (Nat.digits p N).getD b 0 := by
    rw [Nat.getD_digits N b hp.two_le]
    have hq_lt : N / p ^ b < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos b), ← pow_succ']
      exact hlt_pow
    have hq_ge : 1 ≤ N / p ^ b := by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos b), one_mul]
      exact hpow_le
    rw [Nat.mod_eq_of_lt hq_lt]
    exact hq_ge
  have hd_sub_add : (Nat.digits p N).getD (b - 1) 0 + (Nat.digits p N).getD b 0 ≤ m := by
    rw [← hsum, digits_sum_eq_sum_range]
    have hsub : {b - 1, b} ⊆ Finset.range (Nat.digits p N).length := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by lia)
    have hne : b - 1 ≠ b := by lia
    have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ (Nat.digits p N).getD i 0) hsub
    rwa [Finset.sum_pair hne] at hle
  have hd_prev_lt : (Nat.digits p N).getD (b - 1) 0 + 2 ≤ p := by lia
  let q := p ^ (b - 1)
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hpb_eq : p ^ b = q * p := by
    have hsucc : (b - 1) + 1 = b := by lia
    conv_lhs => rw [← hsucc, pow_succ]
  let k := N - p ^ b + q
  have hk0 : 0 < k := Nat.add_pos_right _ hq_pos
  have hkN : k < N := by
    have hq_lt_pb : q < p ^ b := by
      rw [hpb_eq]
      exact lt_mul_of_one_lt_right hq_pos hp.one_lt
    lia
  have hmk : m ∣ k := by
    have hpmZ : (p : ℤ) ≡ 1 [ZMOD m] := Int.natCast_modEq_iff.mpr hpm
    have hpbZ : (p : ℤ) ^ b ≡ 1 [ZMOD m] := by simpa using hpmZ.pow b
    have hqZ : (q : ℤ) ≡ 1 [ZMOD m] := by
      simpa [q] using hpmZ.pow (b - 1)
    have hNZ : (N : ℤ) ≡ 0 [ZMOD m] := (Int.natCast_dvd_natCast.mpr hN).modEq_zero_int
    have hkZ : (k : ℤ) = (N : ℤ) - (p : ℤ) ^ b + (q : ℤ) := by
      dsimp [k]
      rw [Nat.cast_sub hpow_le, Nat.cast_pow]
    have hmodZ : (k : ℤ) ≡ 0 [ZMOD m] := by
      rw [hkZ]
      simpa using (hNZ.sub hpbZ).add hqZ
    exact Int.ofNat_dvd.mp (Int.modEq_zero_iff_dvd.mp hmodZ)
  refine ⟨k, hk0, hkN, hmk, ?_⟩
  rw [kummer_valuation hp hkN.le]
  have hdiv_prev : (N % p ^ b) / q = (Nat.digits p N).getD (b - 1) 0 := by
    have hsucc : b = (b - 1) + 1 := by lia
    rw [Nat.getD_digits N (b - 1) hp.two_le]
    conv_lhs => rw [hsucc]
    exact mod_pow_succ_div_pow hp.pos N (b - 1)
  have hlt_pb : N % p ^ b + q < p ^ b := by
    have hdecomp : N % p ^ b = q * ((N % p ^ b) / q) + (N % p ^ b) % q :=
      (Nat.div_add_mod (N % p ^ b) q).symm
    have hrem_lt : (N % p ^ b) % q < q := Nat.mod_lt _ hq_pos
    have hmul_le : q * ((N % p ^ b) / q + 2) ≤ p ^ b := by
      rw [hdiv_prev, hpb_eq]
      exact Nat.mul_le_mul_left q hd_prev_lt
    calc
      N % p ^ b + q = q * ((N % p ^ b) / q) + (N % p ^ b) % q + q := by
        conv_lhs => rw [hdecomp]
      _ < q * ((N % p ^ b) / q) + q + q := by lia
      _ = q * ((N % p ^ b) / q + 2) := by ring
      _ ≤ p ^ b := hmul_le
  have hmod_b : N % p ^ b < k % p ^ b := by
    have hdiv_pos : 1 ≤ N / p ^ b := by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos b), one_mul]
      exact hpow_le
    have hN_split : N = p ^ b * (N / p ^ b - 1) + p ^ b + N % p ^ b := by
      have h1 := (Nat.div_add_mod N (p ^ b)).symm
      have h2 : p ^ b * (N / p ^ b) = p ^ b * (N / p ^ b - 1) + p ^ b := by
        have h3 : N / p ^ b = (N / p ^ b - 1) + 1 := by lia
        conv_lhs => rw [h3, mul_add, mul_one]
      lia
    have hk_split : k = p ^ b * (N / p ^ b - 1) + (N % p ^ b + q) := by
      dsimp [k]
      lia
    rw [hk_split, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_pb]
    lia
  have hfilt : (Finset.Ico 1 (Nat.log p N + 1)).filter (fun i ↦ N % p ^ i < k % p ^ i) = {b} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton, hb_log]
    constructor
    · rintro ⟨⟨hi1, hib⟩, hlt_i⟩
      by_contra hne
      have hi_le : i ≤ b - 1 := by lia
      have hN_eq : N = k + q * (p - 1) := by
        have hpb_sub : p ^ b - q = q * (p - 1) := by
          rw [hpb_eq, Nat.mul_sub_left_distrib, mul_one]
        have hq_le_pb : q ≤ p ^ b := by
          rw [hpb_eq]
          exact Nat.le_mul_of_pos_right q hp.pos
        dsimp [k]
        lia
      have hdvd_q : p ^ i ∣ q := Nat.pow_dvd_pow p hi_le
      rcases hdvd_q with ⟨t, ht⟩
      have hmod_eq : N % p ^ i = k % p ^ i := by
        rw [hN_eq, ht, mul_assoc, Nat.add_mul_mod_self_left]
      exact (Nat.not_lt.mpr hmod_eq.ge) hlt_i
    · rintro rfl
      exact ⟨⟨hb1, Nat.lt_succ_self b⟩, hmod_b⟩
  rw [borrowCount_def, hfilt, Finset.card_singleton]

/-- Plus-one valuation formula (`Nat.ModEq` form): for $0 < m < N$ with $m \mid N$ and prime
$p \equiv 1 \pmod m$, the $p$-adic valuation of $G(N; m)$ equals $1$ if the base-$p$ digit sum
of $N$ is $m$, and $0$ otherwise. -/
theorem plus_one_valuation_mod {m N p : ℕ} (hm : 0 < m) (hN : m ∣ N) (hlt : m < N)
    (hp : p.Prime) (hpm : p ≡ 1 [MOD m]) :
    padicValNat p (restrictedBinomGcd N m) = plusOneFormula m p N := by
  have hN0 : 0 < N := hm.trans hlt
  have hsum_pos : 0 < (Nat.digits p N).sum := digits_sum_pos hN0
  have hsum_dvd : m ∣ (Nat.digits p N).sum := (dvd_iff_dvd_digits_sum hm hpm).mp hN
  have hsum_ge : m ≤ (Nat.digits p N).sum := Nat.le_of_dvd hsum_pos hsum_dvd
  by_cases hsum : (Nat.digits p N).sum = m
  · rw [plusOneFormula_of_eq hsum]
    apply padicValNat_restrictedBinomGcd_eq_of_le_of_exists hp hm hlt
    · intro k hk0 hkN hmk
      by_contra hlt1
      have hval0 : padicValNat p (N.choose k) = 0 := by lia
      have hdig := (padicValNat_choose_eq_zero_iff_digits_le hp hkN.le).mp hval0
      have ⟨hev_le, hodd_le⟩ := digitSums_le_of_digits_le hdig
      have hksum_le : (Nat.digits p k).sum ≤ (Nat.digits p N).sum := by
        rw [← evenDigitSum_add_oddDigitSum p k, ← evenDigitSum_add_oddDigitSum p N]
        exact Nat.add_le_add hev_le hodd_le
      have hksum_pos : 0 < (Nat.digits p k).sum := digits_sum_pos hk0
      have hksum_dvd : m ∣ (Nat.digits p k).sum := (dvd_iff_dvd_digits_sum hm hpm).mp hmk
      have hksum_ge : m ≤ (Nat.digits p k).sum := Nat.le_of_dvd hksum_pos hksum_dvd
      have hksum_eq : (Nat.digits p k).sum = (Nat.digits p N).sum := by lia
      exact hkN.ne (eq_of_digits_le_and_sum_eq hp.two_le hdig hksum_eq)
    · exact exists_one_borrow_witness_plus_one hm hN hlt hp hpm hsum
  · rw [plusOneFormula_of_ne hsum]
    have hm_le_sum : m ≤ (Nat.digits p N).sum := hsum_ge
    obtain ⟨k, hkN_le, hdig, hksum⟩ := exists_subdigits_sum_eq hp.two_le hm_le_sum
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [Nat.digits_zero, List.sum_nil] at hksum
        lia
      · exact hkpos
    have hkN : k < N := by
      rcases hkN_le.eq_or_lt with rfl | hklt
      · exact False.elim (hsum hksum)
      · exact hklt
    have hmk : m ∣ k := by
      rw [dvd_iff_dvd_digits_sum hm hpm, hksum]
    have hval0 : padicValNat p (N.choose k) = 0 :=
      (padicValNat_choose_eq_zero_iff_digits_le hp hkN.le).mpr hdig
    exact padicValNat_restrictedBinomGcd_eq_of_le_of_exists hp hm hlt
      (fun _ _ _ _ ↦ Nat.zero_le _) ⟨k, hk0, hkN, hmk, hval0.le⟩

/-- Plus-one valuation formula (`Int.ModEq` form): for $0 < m < N$ with $m \mid N$ and prime
$p \equiv 1 \pmod m$, the $p$-adic valuation of $G(N; m)$ equals $1$ if the base-$p$ digit sum
of $N$ is $m$, and $0$ otherwise. -/
theorem plus_one_valuation {m N p : ℕ} (hm : 0 < m) (hN : m ∣ N) (hlt : m < N) (hp : p.Prime)
    (hpm : (p : ℤ) ≡ 1 [ZMOD m]) :
    padicValNat p (restrictedBinomGcd N m) = plusOneFormula m p N := by
  have hpm_nat : p ≡ 1 [MOD m] := Int.natCast_modEq_iff.mp (by simpa using hpm)
  exact plus_one_valuation_mod hm hN hlt hp hpm_nat

/-! ### 3. Scaling Reduction -/

/-- Multiplying both $N$ and $k$ by $p^c$ appends $c$ trailing base-$p$ zeros and preserves the
base-$p$ subtraction borrow count. -/
theorem borrowCount_pow_mul {p : ℕ} (hp : 1 < p) (c N k : ℕ) (hkn : k ≤ N) :
    borrowCount p (p ^ c * N) (p ^ c * k) = borrowCount p N k := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hpc0 : 0 < p ^ c := pow_pos hp0 c
  have hlog_lt : Nat.log p (p ^ c * N) < c + Nat.log p N + 1 := by
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · have hN_lt : N < p ^ (Nat.log p N + 1) := Nat.lt_pow_succ_log_self hp N
      have hmul_lt : p ^ c * N < p ^ (c + Nat.log p N + 1) := by
        rw [add_assoc, pow_add]
        exact Nat.mul_lt_mul_of_pos_left hN_lt hpc0
      exact (Nat.log_lt_iff_lt_pow hp (mul_ne_zero hpc0.ne' hN0)).mpr hmul_lt
  have hckn : p ^ c * k ≤ p ^ c * N := Nat.mul_le_mul_left (p ^ c) hkn
  rw [borrowCount_eq_card_Ico hp hckn hlog_lt, borrowCount_def]
  let S₁ := (Finset.Ico 1 (Nat.log p N + 1)).filter (fun j ↦ N % p ^ j < k % p ^ j)
  let S₂ := (Finset.Ico 1 (c + Nat.log p N + 1)).filter
    (fun i ↦ (p ^ c * N) % p ^ i < (p ^ c * k) % p ^ i)
  change S₂.card = S₁.card
  have hmap : S₂ = S₁.map ⟨(c + ·), add_right_injective c⟩ := by
    ext i
    simp only [S₂, S₁, Finset.mem_filter, Finset.mem_Ico, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hi1, hi_lt⟩, hmod⟩
      have hci : c < i := by
        by_contra hic
        have hle : i ≤ c := Nat.not_lt.mp hic
        have hdvd : p ^ i ∣ p ^ c := Nat.pow_dvd_pow p hle
        have h1 : (p ^ c * N) % p ^ i = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd N)
        have h2 : (p ^ c * k) % p ^ i = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd k)
        rw [h1, h2] at hmod
        exact Nat.lt_irrefl 0 hmod
      refine ⟨i - c, ⟨⟨by lia, by lia⟩, ?_⟩, by lia⟩
      have hi_eq : i = c + (i - c) := by lia
      rw [hi_eq, pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
      exact Nat.lt_of_mul_lt_mul_left hmod
    · rintro ⟨j, ⟨⟨hj1, hj_lt⟩, hmod⟩, rfl⟩
      refine ⟨⟨by lia, by lia⟩, ?_⟩
      rw [pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      exact Nat.mul_lt_mul_of_pos_left hmod hpc0
  rw [hmap, Finset.card_map]

/-- Multiplying both parameters of $\binom{N}{k}$ by $p^c$ preserves the $p$-adic valuation. -/
theorem padicValNat_choose_pow_mul {p : ℕ} (hp : p.Prime) (c N k : ℕ) :
    padicValNat p ((p ^ c * N).choose (p ^ c * k)) = padicValNat p (N.choose k) := by
  have hpc0 : 0 < p ^ c := pow_pos hp.pos c
  rcases le_or_gt k N with hkn | hNk
  · have hckn : p ^ c * k ≤ p ^ c * N := Nat.mul_le_mul_left (p ^ c) hkn
    rw [kummer_valuation hp hckn, kummer_valuation hp hkn,
      borrowCount_pow_mul hp.one_lt c N k hkn]
  · have hNck : p ^ c * N < p ^ c * k := Nat.mul_lt_mul_of_pos_left hNk hpc0
    rw [Nat.choose_eq_zero_of_lt hNk, Nat.choose_eq_zero_of_lt hNck]

/-- Scaling reduction: for every prime $p$ and all $c, q, N' \in \mathbb{N}$,
$v_p(G(p^c N'; p^c q)) = v_p(G(N'; q))$. -/
theorem scaling_valuation {p : ℕ} (hp : p.Prime) (c q N' : ℕ) :
    padicValNat p (restrictedBinomGcd (p ^ c * N') (p ^ c * q)) =
      padicValNat p (restrictedBinomGcd N' q) := by
  have hpc0 : 0 < p ^ c := pow_pos hp.pos c
  by_cases hq : 0 < q ∧ q < N'
  · rcases hq with ⟨hq0, hqN⟩
    have hpcq0 : 0 < p ^ c * q := Nat.mul_pos hpc0 hq0
    have hpcqN : p ^ c * q < p ^ c * N' := Nat.mul_lt_mul_of_pos_left hqN hpc0
    apply le_antisymm
    · rw [le_padicValNat_restrictedBinomGcd_iff hp hq0 hqN]
      intro k hk0 hkN hqk
      have hK0 : 0 < p ^ c * k := Nat.mul_pos hpc0 hk0
      have hKN : p ^ c * k < p ^ c * N' := Nat.mul_lt_mul_of_pos_left hkN hpc0
      have hqK : p ^ c * q ∣ p ^ c * k := Nat.mul_dvd_mul_left (p ^ c) hqk
      have hle := (le_padicValNat_restrictedBinomGcd_iff hp hpcq0 hpcqN).mp le_rfl
        (p ^ c * k) hK0 hKN hqK
      rwa [padicValNat_choose_pow_mul hp c N' k] at hle
    · rw [le_padicValNat_restrictedBinomGcd_iff hp hpcq0 hpcqN]
      intro K hK0 hKN hqK
      have hpcK : p ^ c ∣ K := dvd_trans (dvd_mul_right (p ^ c) q) hqK
      rcases hpcK with ⟨k, rfl⟩
      have hk0 : 0 < k := Nat.pos_of_mul_pos_left hK0
      have hkN : k < N' := Nat.lt_of_mul_lt_mul_left hKN
      have hqk : q ∣ k := (Nat.mul_dvd_mul_iff_left hpc0).mp hqK
      have hle := (le_padicValNat_restrictedBinomGcd_iff hp hq0 hqN).mp le_rfl k hk0 hkN hqk
      rwa [← padicValNat_choose_pow_mul hp c N' k] at hle
  · have hS₁ : (Finset.Ioo 0 N').filter (q ∣ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk hqk
      rw [Finset.mem_Ioo] at hk
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · rw [zero_dvd_iff] at hqk
        exact hk.1.ne' hqk
      · have hqN : N' ≤ q := by
          by_contra hlt
          exact hq ⟨hq0, Nat.lt_of_not_ge hlt⟩
        have hqk_le : q ≤ k := Nat.le_of_dvd hk.1 hqk
        exact (hqN.trans hqk_le).not_gt hk.2
    have hS₂ : (Finset.Ioo 0 (p ^ c * N')).filter ((p ^ c * q) ∣ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro K hK hqK
      rw [Finset.mem_Ioo] at hK
      have hpcK : p ^ c ∣ K := dvd_trans (dvd_mul_right (p ^ c) q) hqK
      rcases hpcK with ⟨k, rfl⟩
      have hk0 : 0 < k := Nat.pos_of_mul_pos_left hK.1
      have hkN : k < N' := Nat.lt_of_mul_lt_mul_left hK.2
      have hqk : q ∣ k := (Nat.mul_dvd_mul_iff_left hpc0).mp hqK
      have hk_mem : k ∈ (Finset.Ioo 0 N').filter (q ∣ ·) := by simp [hk0, hkN, hqk]
      rw [hS₁] at hk_mem
      exact Finset.notMem_empty k hk_mem
    rw [restrictedBinomGcd_def, hS₂, Finset.gcd_empty,
      restrictedBinomGcd_def, hS₁, Finset.gcd_empty]

end Papers.arxiv_2609_37754
