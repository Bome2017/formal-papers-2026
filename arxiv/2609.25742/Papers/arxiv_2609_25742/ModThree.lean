module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Zai-Ting Huang, Louis Kao,
   "Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes", arXiv:2609.25742v1,
   https://arxiv.org/abs/2609.25742v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_25742.Prelim

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Case `p = 3`: Ternary Carry Formula, Support Characterization, and Residues

This module formalizes the first half of Section 4 (`p = 3`) of Sen-Peng Eu, Zai-Ting Huang, and
Louis Kao, *Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes*, `arXiv:2609.25742`,
covering the ternary carry formula for `padicValNat 3 (tt n)`, weakly increasing ternary expansions
`u_{i,j}`, and exact modulo-`3` residue formulas. Zero-run records and the spectrum `Z_{3,m}` are
developed in `Papers.arxiv_2609_25742.ModThreeSpectrum`.

## Main declarations

* `Papers.arxiv_2609_25742.trailingTwoCount`: number of trailing `2`s in the base-`3`
  expansion of `n`, proven equal to `padicValNat 3 (n + 1)` and `linearCarryCount 3 1 1 n`.
* `Papers.arxiv_2609_25742.ternaryCarryEps`: the ternary carry sequence `\epsilon_i` governing
  `linearCarryCount 3 2 1 n`, with `intCast_padicValNat_three_tt_eq_sum_range` and
  `padicValNat_three_tt_eq_sum_Ico`.
* `Papers.arxiv_2609_25742.IsWeaklyIncreasingTernary`,
  `Papers.arxiv_2609_25742.ternaryU`: weakly increasing base-`3` expansions and their explicit
  parametrization `u_{i,j} = (3^i + 3^j - 2) / 2` for `j ≤ i`.
* `Papers.arxiv_2609_25742.not_three_dvd_tt_iff`,
  `Papers.arxiv_2609_25742.tt_zmod_three_eq`,
  `Papers.arxiv_2609_25742.tt_mod_three_eq`: exact characterization of `3 ∤ \mathcal{TT}_n`
  and the exact residue `\mathcal{TT}_n \bmod 3`.

## Source correspondence

* Lemma 4.1 (`\label{lem:ternarycarry}`): `trailingTwoCount`, `ternaryCarryEps`,
  `intCast_padicValNat_three_tt_eq_sum_range`, `padicValNat_three_tt_eq_sum_Ico`.
* Theorem 4.2 (`\label{thm:mod3}`): `IsWeaklyIncreasingTernary`, `ternaryU`,
  `not_three_dvd_tt_iff`, `tt_zmod_three_eq_one_of`, `tt_zmod_three_eq_two_of`,
  `tt_zmod_three_eq`, `tt_mod_three_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25742

open Finset Nat

private lemma one_le_three_pow (k : ℕ) : 1 ≤ 3 ^ k :=
  Nat.one_le_pow k 3 (by decide)

private lemma three_le_three_pow {k : ℕ} (hk : 1 ≤ k) : 3 ≤ 3 ^ k := by
  calc
    3 = 3 ^ 1 := by decide
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk

/-! ### Trailing Base-`3` Twos and the Ternary Carry Lemma -/

/-- Number of trailing `2`s in the little-endian base-`3` expansion of `n`. -/
def trailingTwoCount (n : ℕ) : ℕ :=
  ((Nat.digits 3 n).takeWhile (· = 2)).length

/-- Definitional expansion of `trailingTwoCount`. -/
theorem trailingTwoCount_def (n : ℕ) :
    trailingTwoCount n = ((Nat.digits 3 n).takeWhile (· = 2)).length :=
  rfl

/-- `0` has no trailing `2` digits in base `3`. -/
@[simp]
theorem trailingTwoCount_zero : trailingTwoCount 0 = 0 := by
  simp [trailingTwoCount_def]

/-- Base-`3` step recurrence for `trailingTwoCount (3 * m + d)` (`d < 3`). -/
theorem trailingTwoCount_three_mul_add {d : ℕ} (hd : d < 3) (m : ℕ) :
    trailingTwoCount (3 * m + d) = if d = 2 then trailingTwoCount m + 1 else 0 := by
  rcases eq_or_ne (3 * m + d) 0 with h0 | hpos
  · have hm : m = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hm hd0; simp
  · have hdig : Nat.digits 3 (3 * m + d) = d :: Nat.digits 3 m := by
      have hm_eq : (3 * m + d) % 3 = d := by omega
      have hdiv_eq : (3 * m + d) / 3 = m := by omega
      rw [Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hpos), hm_eq, hdiv_eq]
    rw [trailingTwoCount_def, hdig]
    by_cases h2 : d = 2
    · subst h2; simp [trailingTwoCount_def]
    · simp [h2]

/-- The number of trailing `2`s in base `3` equals `padicValNat 3 (n + 1)`. -/
theorem trailingTwoCount_eq_padicValNat (n : ℕ) :
    trailingTwoCount n = padicValNat 3 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Nat.padicValNat_def]
    · have hdecomp : 3 * (n / 3) + n % 3 = n := by omega
      have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
      have hdiv_lt : n / 3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
      conv_lhs => rw [← hdecomp, trailingTwoCount_three_mul_add hlt (n / 3)]
      by_cases h2 : n % 3 = 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)), ih (n / 3) hdiv_lt]
        have hmul : n + 1 = 3 * (n / 3 + 1) := by omega
        simp only [Nat.padicValNat_def]
        rw [hmul, Nat.multiplicity_mul (by decide : 3 ≠ 0) (Nat.succ_ne_zero _),
          multiplicity_self (by decide : 1 < 3), Nat.add_comm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]
        have hndvd : ¬ 3 ∣ n + 1 := by omega
        simp only [Nat.padicValNat_def]; exact (multiplicity_eq_zero_of_not_dvd hndvd).symm

/-- `3 ^ trailingTwoCount n` divides `n + 1`. -/
theorem three_pow_trailingTwoCount_dvd_succ (n : ℕ) : 3 ^ trailingTwoCount n ∣ n + 1 := by
  rw [trailingTwoCount_eq_padicValNat, Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 (n + 1)

/-- `3 ^ (trailingTwoCount n + 1)` does not divide `n + 1`. -/
theorem not_three_pow_succ_trailingTwoCount_dvd_succ (n : ℕ) :
    ¬ 3 ^ (trailingTwoCount n + 1) ∣ n + 1 := by
  rw [trailingTwoCount_eq_padicValNat, Nat.padicValNat_def,
    multiplicity_dvd_iff_le (Nat.succ_ne_zero n), Nat.succ_eq_add_one]; omega

/-- If `n < 3 ^ N`, then `trailingTwoCount n ≤ N`. -/
theorem trailingTwoCount_le_of_lt_pow {n N : ℕ} (hn : n < 3 ^ N) :
    trailingTwoCount n ≤ N := by
  have hdvd : 3 ^ trailingTwoCount n ≤ n + 1 :=
    Nat.le_of_dvd (Nat.succ_pos n) (three_pow_trailingTwoCount_dvd_succ n)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (by omega)

/-- Base-`3` digits below `trailingTwoCount n` are all `2`. -/
theorem div_pow_mod_three_eq_two_of_lt_trailingTwoCount {n i : ℕ}
    (hi : i < trailingTwoCount n) : (n / 3 ^ i) % 3 = 2 := by
  induction i generalizing n with
  | zero =>
    have h1 : 3 ^ 1 ∣ n + 1 :=
      dvd_trans (Nat.pow_dvd_pow 3 hi) (three_pow_trailingTwoCount_dvd_succ n)
    omega
  | succ i ih =>
    have hdecomp : 3 * (n / 3) + n % 3 = n := by omega
    have htc := trailingTwoCount_three_mul_add (Nat.mod_lt n (by decide)) (n / 3)
    rw [hdecomp] at htc
    have h2 : n % 3 = 2 := by
      by_contra hne; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))] at htc; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2))] at htc
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact ih (by omega)

/-- The base-`3` digit of `n` at position `trailingTwoCount n` is not `2` (so it is `0` or `1`). -/
theorem div_pow_mod_three_ne_two_at_trailingTwoCount (n : ℕ) :
    (n / 3 ^ trailingTwoCount n) % 3 ≠ 2 := by
  set r := trailingTwoCount n
  obtain ⟨q, hq⟩ := three_pow_trailingTwoCount_dvd_succ n
  have hndvd : ¬ 3 ∣ q := fun ⟨q', hq'⟩ ↦
    not_three_pow_succ_trailingTwoCount_dvd_succ n ⟨q', by rw [hq, hq', Nat.pow_succ]; ring⟩
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
  have hpow_pos : 0 < 3 ^ r := pow_pos (by decide) r
  have hn_eq : n = 3 ^ r * (q - 1) + (3 ^ r - 1) := by zify [hqpos, hpow_pos] at hq ⊢; linarith
  have hdiv : n / 3 ^ r = q - 1 := by
    rw [hn_eq, Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [hdiv]; omega

/-- Adding `1` to `n` in base `3` produces `trailingTwoCount n` carries. -/
theorem linearCarryCount_three_one_one (n : ℕ) :
    linearCarryCount 3 1 1 n = trailingTwoCount n := by
  rw [linearCarryCount_one_one (by decide : 2 ≤ 3), trailingTwoCount_eq_padicValNat]

/-- The ternary carry sequence `\epsilon_i` used to compute `c_3(2n + 1)`. -/
def ternaryCarryEps (n : ℕ) : ℕ → ℕ
  | 0 => if n % 3 = 0 then 0 else 1
  | i + 1 =>
    let d := (n / 3 ^ (i + 1)) % 3
    if d = 0 then 0 else if d = 1 then ternaryCarryEps n i else 1

/-- Definitional case-expansion of `ternaryCarryEps`. -/
theorem ternaryCarryEps_def (n i : ℕ) :
    ternaryCarryEps n i =
      match i with
      | 0 => if n % 3 = 0 then 0 else 1
      | j + 1 =>
        let d := (n / 3 ^ (j + 1)) % 3
        if d = 0 then 0 else if d = 1 then ternaryCarryEps n j else 1 := by
  cases i <;> rfl

/-- Base case `ternaryCarryEps n 0`. -/
@[simp]
theorem ternaryCarryEps_zero (n : ℕ) :
    ternaryCarryEps n 0 = if n % 3 = 0 then 0 else 1 := rfl

/-- Successor recurrence `ternaryCarryEps n (i + 1)`. -/
theorem ternaryCarryEps_succ (n i : ℕ) :
    ternaryCarryEps n (i + 1) =
      let d := (n / 3 ^ (i + 1)) % 3
      if d = 0 then 0 else if d = 1 then ternaryCarryEps n i else 1 := rfl

/-- Every ternary carry value `ternaryCarryEps n i` is at most `1`. -/
theorem ternaryCarryEps_le_one (n i : ℕ) : ternaryCarryEps n i ≤ 1 := by
  induction i with
  | zero => rw [ternaryCarryEps_zero]; split_ifs <;> omega
  | succ i _ => rw [ternaryCarryEps_succ]; dsimp only; split_ifs <;> omega

/-- Each ternary carry `ternaryCarryEps n i` is bounded by the `i`-th base-`3` digit of `n`. -/
theorem ternaryCarryEps_le_digit (n i : ℕ) : ternaryCarryEps n i ≤ (n / 3 ^ i) % 3 := by
  cases i with
  | zero => rw [ternaryCarryEps_zero, Nat.pow_zero, Nat.div_one]; split_ifs <;> omega
  | succ i =>
    rw [ternaryCarryEps_succ]; dsimp only
    have hle := ternaryCarryEps_le_one n i
    have hlt : (n / 3 ^ (i + 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
    split_ifs <;> omega

/-- All ternary carries below `trailingTwoCount n` equal `1`. -/
theorem ternaryCarryEps_eq_one_of_lt_trailingTwoCount {n i : ℕ}
    (hi : i < trailingTwoCount n) : ternaryCarryEps n i = 1 := by
  have hd : (n / 3 ^ i) % 3 = 2 := div_pow_mod_three_eq_two_of_lt_trailingTwoCount hi
  cases i with
  | zero => rw [Nat.pow_zero, Nat.div_one] at hd; simp [ternaryCarryEps_zero, hd]
  | succ i => rw [ternaryCarryEps_succ]; dsimp only; simp [hd]

/-- At `n = 0`, `ternaryCarryEps 0 i = 0` for all `i`. -/
@[simp]
theorem ternaryCarryEps_zero_left (i : ℕ) : ternaryCarryEps 0 i = 0 := by
  induction i with
  | zero => simp [ternaryCarryEps_zero]
  | succ i _ => simp [ternaryCarryEps_succ]

private def ternaryCarryEpsWith (c n : ℕ) : ℕ → ℕ
  | 0 => (2 * (n % 3) + c) / 3
  | i + 1 => (2 * ((n / 3 ^ (i + 1)) % 3) + ternaryCarryEpsWith c n i) / 3

private lemma ternaryCarryEpsWith_one (n i : ℕ) :
    ternaryCarryEpsWith 1 n i = ternaryCarryEps n i := by
  induction i with
  | zero =>
    rw [ternaryCarryEpsWith, ternaryCarryEps_zero]
    have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
    interval_cases h : n % 3 <;> simp
  | succ i ih =>
    rw [ternaryCarryEpsWith, ternaryCarryEps_succ, ih]; dsimp only
    have hm : (n / 3 ^ (i + 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hle := ternaryCarryEps_le_one n i
    interval_cases h : (n / 3 ^ (i + 1)) % 3 <;> simp <;> omega

private lemma ternaryCarryEpsWith_div_three (c n i : ℕ) :
    ternaryCarryEpsWith ((2 * (n % 3) + c) / 3) (n / 3) i = ternaryCarryEpsWith c n (i + 1) := by
  induction i with
  | zero => simp [ternaryCarryEpsWith]
  | succ i ih =>
    rw [ternaryCarryEpsWith, ternaryCarryEpsWith, ih]; congr 2
    rw [Nat.pow_succ' (n := i + 1), ← Nat.div_div_eq_div_mul]

private lemma ternaryCarryEpsWith_zero_right {c : ℕ} (hc : c ≤ 1) (i : ℕ) :
    ternaryCarryEpsWith c 0 i = 0 := by
  induction i with
  | zero => rw [ternaryCarryEpsWith]; omega
  | succ i ih => rw [ternaryCarryEpsWith, ih]; simp

private lemma div_three_lt_pow {k n : ℕ} (h : n < 3 ^ (k + 1)) : n / 3 < 3 ^ k := by
  rw [Nat.pow_succ'] at h; omega

private lemma normalizeCarriesAux_map_two_mul :
    ∀ (k n c : ℕ), c ≤ 1 → n < 3 ^ k →
      normalizeCarriesAux 3 ((Nat.digits 3 n).map (2 * ·)) c =
        ∑ i ∈ Finset.range k, ternaryCarryEpsWith c n i
  | 0, n, c, _, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [normalizeCarriesAux_nil_eq_zero_of_lt (by omega : c < 3)]
  | k + 1, n, c, hc, hn => by
    rcases eq_or_ne n 0 with rfl | hpos
    · simp only [Nat.digits_zero, List.map_nil,
        normalizeCarriesAux_nil_eq_zero_of_lt (by omega : c < 3)]
      exact (Finset.sum_eq_zero fun i _ ↦ ternaryCarryEpsWith_zero_right hc i).symm
    · have hdig : Nat.digits 3 n = n % 3 :: Nat.digits 3 (n / 3) :=
        Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hpos)
      have hdiv_lt : n / 3 < 3 ^ k := div_three_lt_pow hn
      set c' := (2 * (n % 3) + c) / 3
      have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
      have hc' : c' ≤ 1 := by omega
      rw [hdig, List.map_cons, normalizeCarriesAux_cons (by decide : 2 ≤ 3),
        show (2 * (n % 3) + c) / 3 = c' by rfl,
        normalizeCarriesAux_map_two_mul k (n / 3) c' hc' hdiv_lt, Finset.sum_range_succ',
        Nat.add_comm c']
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ ↦ ternaryCarryEpsWith_div_three c n i) rfl

/-- `c_3(3n + 1)` equals the base-`3` digit sum of `n`. -/
theorem linearCarryCount_three_three_one (n : ℕ) :
    linearCarryCount 3 3 1 n = (Nat.digits 3 n).sum :=
  linearCarryCount_base_mul_add (by decide : 2 ≤ 3) (by decide : 1 < 3) n

/-- Base-`3` digit sum expressed as a finite sum over `Finset.range k` for `n < 3 ^ k`. -/
theorem sum_digits_three_eq_sum_range :
    ∀ {k n : ℕ}, n < 3 ^ k → (Nat.digits 3 n).sum = ∑ i ∈ Finset.range k, (n / 3 ^ i) % 3
  | 0, n, hn => by
    have h0 : n = 0 := by simpa using hn
    subst h0; simp
  | k + 1, n, hn => by
    rcases eq_or_ne n 0 with rfl | hpos
    · simp
    · have hdig : Nat.digits 3 n = n % 3 :: Nat.digits 3 (n / 3) :=
        Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hpos)
      rw [hdig, List.sum_cons, sum_digits_three_eq_sum_range (div_three_lt_pow hn),
        Finset.sum_range_succ', Nat.add_comm]
      simp only [Nat.pow_zero, Nat.div_one, Nat.pow_succ', ← Nat.div_div_eq_div_mul]

/-- `c_3(2n + 1)` equals `∑ i ∈ Finset.range k, ternaryCarryEps n i` whenever `n < 3 ^ k`. -/
theorem linearCarryCount_three_two_one {n k : ℕ} (hk : n < 3 ^ k) :
    linearCarryCount 3 2 1 n = ∑ i ∈ Finset.range k, ternaryCarryEps n i := by
  rcases eq_or_ne n 0 with rfl | hpos
  · simp [normalizeCarries_cons (by decide : 2 ≤ 3)]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; simp only [Nat.pow_zero, Nat.lt_one_iff] at hk; exact hpos hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hkpos
    have hdiv_lt : n / 3 < 3 ^ k' := div_three_lt_pow hk
    have hdig : Nat.digits 3 n = n % 3 :: Nat.digits 3 (n / 3) :=
      Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hpos)
    rw [linearCarryCount_def, linPreDigits_def, hdig]
    dsimp only
    rw [normalizeCarries_def, normalizeCarriesAux_cons (by decide : 2 ≤ 3), Nat.add_zero]
    have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
    have hc' : (2 * (n % 3) + 1) / 3 ≤ 1 := by omega
    rw [normalizeCarriesAux_map_two_mul k' (n / 3) ((2 * (n % 3) + 1) / 3) hc' hdiv_lt,
      Finset.sum_range_succ' (fun i ↦ ternaryCarryEps n i), Nat.add_comm _ (ternaryCarryEps n 0)]
    refine congrArg₂ (· + ·) (ternaryCarryEpsWith_one n 0) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [ternaryCarryEpsWith_div_three 1 n i, ternaryCarryEpsWith_one n (i + 1)]

/-- Full-range form of the ternary carry lemma for `padicValNat 3 (tt n)`. -/
theorem intCast_padicValNat_three_tt_eq_sum_range {n N : ℕ} (hN : n < 3 ^ N) :
    (padicValNat 3 (tt n) : ℤ) =
      ∑ i ∈ Finset.range N, (((n / 3 ^ i % 3 : ℕ) : ℤ) - ternaryCarryEps n i) -
        trailingTwoCount n := by
  rw [intCast_padicValNat_tt_eq_carry (by decide : Nat.Prime 3) n,
    linearCarryCount_three_three_one n, sum_digits_three_eq_sum_range hN,
    linearCarryCount_three_two_one hN, linearCarryCount_three_one_one n]
  simp only [Nat.cast_sum, Finset.sum_sub_distrib]

/-- Truncated `[r, N)` form of the ternary carry lemma for `padicValNat 3 (tt n)`. -/
theorem padicValNat_three_tt_eq_sum_Ico {n N : ℕ} (hN : n < 3 ^ N) :
    padicValNat 3 (tt n) =
      ∑ i ∈ Finset.Ico (trailingTwoCount n) N, ((n / 3 ^ i) % 3 - ternaryCarryEps n i) := by
  set r := trailingTwoCount n
  have hrN : r ≤ N := trailingTwoCount_le_of_lt_pow hN
  have hint := intCast_padicValNat_three_tt_eq_sum_range hN
  have hsplit : Finset.range N = Finset.range r ∪ Finset.Ico r N := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le r) hrN]
  have hdisj : Disjoint (Finset.range r) (Finset.Ico r N) := Finset.disjoint_left.mpr fun i h1 h2 ↦
    by rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hpref :
      ∑ i ∈ Finset.range r, (((n / 3 ^ i % 3 : ℕ) : ℤ) - ternaryCarryEps n i) = r := by
    have hconst :
        ∑ i ∈ Finset.range r, (((n / 3 ^ i % 3 : ℕ) : ℤ) - ternaryCarryEps n i) =
          ∑ _ ∈ Finset.range r, (1 : ℤ) := Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [div_pow_mod_three_eq_two_of_lt_trailingTwoCount hi,
        ternaryCarryEps_eq_one_of_lt_trailingTwoCount hi]; norm_num
    rw [hconst]; simp
  have hsuff :
      ∑ i ∈ Finset.Ico r N, (((n / 3 ^ i % 3 : ℕ) : ℤ) - ternaryCarryEps n i) =
        ((∑ i ∈ Finset.Ico r N, ((n / 3 ^ i) % 3 - ternaryCarryEps n i) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Nat.cast_sub (ternaryCarryEps_le_digit n i)).symm
  rw [hsplit, Finset.sum_union hdisj, hpref, hsuff] at hint; omega

/-! ### Weakly Increasing Base-`3` Expansions and `tt n mod 3` -/

/-- The base-`3` expansion of `n` is weakly increasing from most-significant to least-significant
digit (equivalently, non-increasing from least-significant to most-significant digit). -/
def IsWeaklyIncreasingTernary (n : ℕ) : Prop :=
  List.Pairwise (· ≤ ·) (Nat.digits 3 n).reverse

/-- Definitional expansion of `IsWeaklyIncreasingTernary`. -/
theorem isWeaklyIncreasingTernary_def (n : ℕ) :
    IsWeaklyIncreasingTernary n ↔ List.Pairwise (· ≤ ·) (Nat.digits 3 n).reverse :=
  Iff.rfl

/-- Decidability instance for `IsWeaklyIncreasingTernary`. -/
instance instDecidableIsWeaklyIncreasingTernary : DecidablePred IsWeaklyIncreasingTernary :=
  fun n ↦ decidable_of_iff (List.Pairwise (· ≤ ·) (Nat.digits 3 n).reverse)
    (isWeaklyIncreasingTernary_def n).symm

/-- Chain characterization of `IsWeaklyIncreasingTernary`. -/
theorem isWeaklyIncreasingTernary_iff_chain (n : ℕ) :
    IsWeaklyIncreasingTernary n ↔ (Nat.digits 3 n).reverse.IsChain (· ≤ ·) :=
  List.isChain_iff_pairwise.symm

private lemma isWeaklyIncreasingTernary_iff_pairwise_ge (n : ℕ) :
    IsWeaklyIncreasingTernary n ↔ List.Pairwise (· ≥ ·) (Nat.digits 3 n) := by
  rw [isWeaklyIncreasingTernary_def, List.pairwise_reverse]

/-- Adjacent base-`3` digit monotonicity characterization of `IsWeaklyIncreasingTernary`. -/
theorem isWeaklyIncreasingTernary_iff_succ_div_pow_mod (n : ℕ) :
    IsWeaklyIncreasingTernary n ↔ ∀ i, (n / 3 ^ (i + 1)) % 3 ≤ (n / 3 ^ i) % 3 := by
  rw [isWeaklyIncreasingTernary_iff_pairwise_ge]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hdig : Nat.digits 3 n = n % 3 :: Nat.digits 3 (n / 3) :=
        Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hn0)
      have hdiv_lt : n / 3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
      have hih := ih (n / 3) hdiv_lt
      rw [hdig]
      rcases eq_or_ne (n / 3) 0 with hq0 | hqpos
      · simp only [hq0, Nat.digits_zero, List.pairwise_singleton, true_iff]
        intro i; cases i with
        | zero => simp [hq0]
        | succ i =>
          have h1 : n / 3 ^ (i + 1) = 0 := by
            rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hq0, Nat.zero_div]
          have h2 : n / 3 ^ (i + 2) = 0 := by
            rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hq0, Nat.zero_div]
          simp [h1, h2]
      · have hdig_q : Nat.digits 3 (n / 3) = (n / 3) % 3 :: Nat.digits 3 (n / 3 / 3) :=
          Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hqpos)
        rw [← List.isChain_iff_pairwise, hdig_q, List.isChain_cons_cons,
          List.isChain_iff_pairwise, ← hdig_q, hih]
        constructor
        · rintro ⟨h0, hrest⟩ i; cases i with
          | zero => simpa using h0
          | succ i => simpa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] using hrest i
        · intro hall; refine ⟨by simpa using hall 0, fun i ↦ ?_⟩
          simpa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] using hall (i + 1)

/-- Pairwise base-`3` digit monotonicity characterization of `IsWeaklyIncreasingTernary`. -/
theorem isWeaklyIncreasingTernary_iff_div_pow_mod (n : ℕ) :
    IsWeaklyIncreasingTernary n ↔ ∀ i j, i ≤ j → (n / 3 ^ j) % 3 ≤ (n / 3 ^ i) % 3 := by
  rw [isWeaklyIncreasingTernary_iff_succ_div_pow_mod]
  constructor
  · intro h i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction k with
    | zero => simp
    | succ k ih => exact le_trans (by simpa [Nat.add_assoc] using h (i + k)) (ih (by omega))
  · exact fun h i ↦ h i (i + 1) (Nat.le_succ i)

/-- `0` is weakly increasing in base `3`. -/
@[simp]
theorem isWeaklyIncreasingTernary_zero : IsWeaklyIncreasingTernary 0 := by
  simp [isWeaklyIncreasingTernary_def]

/-- Appending least-significant digit `2` preserves `IsWeaklyIncreasingTernary`. -/
theorem isWeaklyIncreasingTernary_three_mul_add_two (n : ℕ) :
    IsWeaklyIncreasingTernary (3 * n + 2) ↔ IsWeaklyIncreasingTernary n := by
  rw [isWeaklyIncreasingTernary_iff_succ_div_pow_mod,
    isWeaklyIncreasingTernary_iff_succ_div_pow_mod]
  have hshift : ∀ k, (3 * n + 2) / 3 ^ (k + 1) = n / 3 ^ k := fun k ↦ by
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; congr 1; omega
  constructor
  · exact fun h i ↦ by simpa [hshift] using h (i + 1)
  · intro h i; cases i with
    | zero =>
      have hm0 : (3 * n + 2) % 3 = 2 := by omega
      have hlt : ((3 * n + 2) / 3 ^ 1) % 3 < 3 := Nat.mod_lt _ (by decide)
      rw [Nat.pow_zero, Nat.div_one, hm0]; omega
    | succ i => rw [hshift i, hshift (i + 1)]; exact h i

/-- The weakly increasing base-`3` integer `(1^{i-j} 2^j)_3 = (3^i + 3^j - 2) / 2` for `j ≤ i`. -/
def ternaryU (i j : ℕ) : ℕ := (3 ^ i + 3 ^ j - 2) / 2

/-- Definitional expansion of `ternaryU`. -/
theorem ternaryU_def (i j : ℕ) : ternaryU i j = (3 ^ i + 3 ^ j - 2) / 2 := rfl

private lemma three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Linear identity `2 * ternaryU i j + 2 = 3 ^ i + 3 ^ j`. -/
theorem two_mul_ternaryU (i j : ℕ) : 2 * ternaryU i j + 2 = 3 ^ i + 3 ^ j := by
  have hi := three_pow_mod_two i; have hj := three_pow_mod_two j
  have h1 := one_le_three_pow i; have h2 := one_le_three_pow j
  rw [ternaryU_def, Nat.mul_div_cancel' (by omega : 2 ∣ 3 ^ i + 3 ^ j - 2)]; omega

/-- Base evaluation `ternaryU 0 0 = 0`. -/
theorem ternaryU_zero_zero : ternaryU 0 0 = 0 := by decide

/-- Diagonal evaluation `ternaryU i i = 3 ^ i - 1`. -/
@[simp] theorem ternaryU_self (i : ℕ) : ternaryU i i = 3 ^ i - 1 := by
  have h := two_mul_ternaryU i i; have := one_le_three_pow i; omega

/-- Right-zero evaluation `ternaryU i 0 = (3 ^ i - 1) / 2`. -/
theorem ternaryU_zero_right (i : ℕ) : ternaryU i 0 = (3 ^ i - 1) / 2 := by
  rw [ternaryU_def, Nat.pow_zero]; congr 1

/-- Left-successor recurrence at `j = 0`: `ternaryU (i + 1) 0 = 3 * ternaryU i 0 + 1`. -/
theorem ternaryU_succ_zero (i : ℕ) : ternaryU (i + 1) 0 = 3 * ternaryU i 0 + 1 := by
  have h1 := two_mul_ternaryU (i + 1) 0; have h2 := two_mul_ternaryU i 0
  rw [Nat.pow_succ, Nat.pow_zero] at h1; rw [Nat.pow_zero] at h2; omega

/-- Joint successor recurrence `ternaryU (i + 1) (j + 1) = 3 * ternaryU i j + 2`. -/
theorem ternaryU_succ_succ (i j : ℕ) : ternaryU (i + 1) (j + 1) = 3 * ternaryU i j + 2 := by
  have h1 := two_mul_ternaryU (i + 1) (j + 1); have h2 := two_mul_ternaryU i j
  rw [Nat.pow_succ, Nat.pow_succ] at h1; omega

/-- Step identity `ternaryU i (j - 1) + 3 ^ (j - 1) = ternaryU i j` for `1 ≤ j`. -/
theorem ternaryU_add_pow {i j : ℕ} (hj : 1 ≤ j) :
    ternaryU i (j - 1) + 3 ^ (j - 1) = ternaryU i j := by
  have h1 := two_mul_ternaryU i (j - 1); have h2 := two_mul_ternaryU i j
  have hp : 3 ^ j = 3 * 3 ^ (j - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hj, Nat.pow_succ']
  omega

/-- Evaluation `ternaryU i 1 = ternaryU i 0 + 1`. -/
theorem ternaryU_succ_right_zero (i : ℕ) : ternaryU i 1 = ternaryU i 0 + 1 := by
  simpa using (ternaryU_add_pow (i := i) (j := 1) le_rfl).symm

/-- Cross-scale identity `ternaryU (i + 1) 0 = ternaryU i i + 1 + (3 ^ i - 1) / 2`. -/
theorem ternaryU_succ_zero_eq_self_add (i : ℕ) :
    ternaryU (i + 1) 0 = ternaryU i i + 1 + (3 ^ i - 1) / 2 := by
  rw [ternaryU_self, ← ternaryU_zero_right]
  have h1 := two_mul_ternaryU (i + 1) 0; have h2 := two_mul_ternaryU i 0
  rw [Nat.pow_succ', Nat.pow_zero] at h1; rw [Nat.pow_zero] at h2
  have := one_le_three_pow i; omega

private lemma ofDigits_replicate_one (a : ℕ) :
    2 * Nat.ofDigits 3 (List.replicate a 1) = 3 ^ a - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, Nat.pow_succ']; have := one_le_three_pow a; omega

private lemma ofDigits_replicate_two (j : ℕ) :
    Nat.ofDigits 3 (List.replicate j 2) = 3 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, Nat.pow_succ']; have := one_le_three_pow j; omega

/-- Little-endian base-`3` digits of `ternaryU i j` (`j ≤ i`). -/
theorem digits_ternaryU {i j : ℕ} (hj : j ≤ i) :
    Nat.digits 3 (ternaryU i j) = List.replicate j 2 ++ List.replicate (i - j) 1 := by
  have hof : Nat.ofDigits 3 (List.replicate j 2 ++ List.replicate (i - j) 1) = ternaryU i j := by
    rw [Nat.ofDigits_append, List.length_replicate, ofDigits_replicate_two]
    have h1 := ofDigits_replicate_one (i - j); have h2 := two_mul_ternaryU i j
    have hm : 2 * (3 ^ j * Nat.ofDigits 3 (List.replicate (i - j) 1)) = 3 ^ i - 3 ^ j := by
      rw [Nat.mul_left_comm, h1, Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add,
        show j + (i - j) = i by omega]
    have hle : 3 ^ j ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) hj
    have h1j := one_le_three_pow j; omega
  rw [← hof]
  refine Nat.digits_ofDigits 3 (by decide : 1 < 3) _ (fun d hd ↦ ?_) (fun hne ↦ ?_)
  · rcases List.mem_append.mp hd with h2 | h1
    · rw [(List.mem_replicate.mp h2).2]; decide
    · rw [(List.mem_replicate.mp h1).2]; decide
  · by_cases hsub : i - j = 0
    · have hji : j = i := by omega
      subst hji; simp only [Nat.sub_self, List.replicate_zero, List.append_nil] at hne ⊢
      rw [List.getLast_replicate]; decide
    · rw [List.getLast_append_of_right_ne_nil _ _ (by simp [hsub]), List.getLast_replicate]; decide

/-- Exact length `i` of the base-`3` expansion of `ternaryU i j` (`j ≤ i`). -/
theorem length_digits_ternaryU {i j : ℕ} (hj : j ≤ i) :
    (Nat.digits 3 (ternaryU i j)).length = i := by
  rw [digits_ternaryU hj, List.length_append, List.length_replicate, List.length_replicate]; omega

/-- Lower bound `3 ^ (i - 1) ≤ ternaryU i j` for `1 ≤ i`. -/
theorem pow_pred_le_ternaryU {i : ℕ} (hi : 1 ≤ i) (j : ℕ) : 3 ^ (i - 1) ≤ ternaryU i j := by
  have h1 := two_mul_ternaryU i j
  have hpow : 3 ^ i = 3 * 3 ^ (i - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hi, Nat.pow_succ']
  have h1j := one_le_three_pow j; have h1p := one_le_three_pow (i - 1); omega

/-- Upper bound `ternaryU i j < 3 ^ i` for `j ≤ i`. -/
theorem ternaryU_lt_pow {i j : ℕ} (hj : j ≤ i) : ternaryU i j < 3 ^ i := by
  have h1 := two_mul_ternaryU i j
  have hle : 3 ^ j ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) hj; omega

/-- Strict monotonicity of `ternaryU i` in its second argument. -/
theorem ternaryU_lt_of_lt {i j₁ j₂ : ℕ} (hj : j₁ < j₂) : ternaryU i j₁ < ternaryU i j₂ := by
  have h1 := two_mul_ternaryU i j₁; have h2 := two_mul_ternaryU i j₂
  have hpow : 3 ^ j₁ < 3 ^ j₂ := Nat.pow_lt_pow_right (by decide) hj; omega

/-- Weak monotonicity of `ternaryU i` in its second argument. -/
theorem ternaryU_le_of_le {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) : ternaryU i j₁ ≤ ternaryU i j₂ :=
  hj.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (ternaryU_lt_of_lt h).le)

/-- Inter-block strict ordering: `ternaryU i₁ j₁ < ternaryU i₂ j₂` whenever `i₁ < i₂` and
`j₁ ≤ i₁`. -/
theorem ternaryU_lt_of_block_lt {i₁ j₁ i₂ j₂ : ℕ} (hi : i₁ < i₂) (hj₁ : j₁ ≤ i₁) :
    ternaryU i₁ j₁ < ternaryU i₂ j₂ := by
  have := ternaryU_lt_pow hj₁
  have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : i₁ ≤ i₂ - 1)
  have := pow_pred_le_ternaryU (by omega : 1 ≤ i₂) j₂; omega

/-- Injectivity of `(i, j) ↦ ternaryU i j` on `{ (i, j) | j ≤ i }`. -/
theorem ternaryU_inj {i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ ≤ i₁) (hj₂ : j₂ ≤ i₂)
    (heq : ternaryU i₁ j₁ = ternaryU i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hlen : i₁ = i₂ := by rw [← length_digits_ternaryU hj₁, ← length_digits_ternaryU hj₂, heq]
  subst hlen; refine ⟨rfl, ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (ternaryU_lt_of_lt hlt).ne heq
  · exact (ternaryU_lt_of_lt hlt).ne heq.symm

/-- Every `ternaryU i j` with `j ≤ i` is weakly increasing in base `3`. -/
theorem isWeaklyIncreasingTernary_ternaryU {i j : ℕ} (hj : j ≤ i) :
    IsWeaklyIncreasingTernary (ternaryU i j) := by
  rw [isWeaklyIncreasingTernary_iff_pairwise_ge, digits_ternaryU hj, List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
    List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb ↦ ?_⟩
  rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]; decide

/-- Characterization of weakly increasing base-`3` integers as `0` or `ternaryU i j`. -/
theorem isWeaklyIncreasingTernary_iff_exists_ternaryU (n : ℕ) :
    IsWeaklyIncreasingTernary n ↔ ∃ i j : ℕ, j ≤ i ∧ n = ternaryU i j := by
  constructor
  · intro hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact ⟨0, 0, le_rfl, ternaryU_zero_zero.symm⟩
      · have hdiv_lt : n / 3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
        have hsucc := (isWeaklyIncreasingTernary_iff_succ_div_pow_mod n).mp hn
        have hm_inc : IsWeaklyIncreasingTernary (n / 3) := by
          rw [isWeaklyIncreasingTernary_iff_succ_div_pow_mod]; intro i
          simpa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] using hsucc (i + 1)
        obtain ⟨i, j, hji, hmeq⟩ := ih (n / 3) hdiv_lt hm_inc
        have hd_ge : (n / 3) % 3 ≤ n % 3 := by simpa using hsucc 0
        have hdecomp : n = 3 * (n / 3) + n % 3 := by omega
        have hmod_lt : n % 3 < 3 := Nat.mod_lt n (by decide)
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have hj0 : j = 0 := by omega
          subst hj0; rw [ternaryU_zero_zero] at hmeq
          rw [hmeq, Nat.mul_zero, Nat.zero_add] at hdecomp
          interval_cases hmod : n % 3
          · omega
          · exact ⟨1, 0, by omega, by rw [hdecomp, ternaryU_succ_zero, ternaryU_zero_zero]⟩
          · exact ⟨1, 1, le_rfl, by rw [hdecomp, ternaryU_succ_succ, ternaryU_zero_zero]⟩
        · rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · have hm_form : n / 3 = 3 * ternaryU (i - 1) 0 + 1 := by
              rw [hmeq, ← ternaryU_succ_zero, Nat.sub_add_cancel hipos]
            have hm_mod : (n / 3) % 3 = 1 := by rw [hm_form]; omega
            interval_cases hmod : n % 3
            · omega
            · exact ⟨i + 1, 0, Nat.zero_le _, by rw [hdecomp, hmeq, ternaryU_succ_zero]⟩
            · exact ⟨i + 1, 1, by omega,
                by rw [hdecomp, hmeq, ternaryU_succ_right_zero, ternaryU_succ_zero]⟩
          · have hm_form : n / 3 = 3 * ternaryU (i - 1) (j - 1) + 2 := by
              rw [hmeq, ← ternaryU_succ_succ, Nat.sub_add_cancel hipos, Nat.sub_add_cancel hjpos]
            have hm_mod : (n / 3) % 3 = 2 := by rw [hm_form]; omega
            have hmod_eq : n % 3 = 2 := by omega
            exact ⟨i + 1, j + 1, by omega, by rw [hdecomp, hmeq, hmod_eq, ternaryU_succ_succ]⟩
  · rintro ⟨i, j, hj, rfl⟩; exact isWeaklyIncreasingTernary_ternaryU hj

/-- Positive-index variant characterizing weakly increasing base-`3` integers as `0` or
`ternaryU i j` with `1 ≤ i` and `j ≤ i`. -/
theorem isWeaklyIncreasingTernary_iff_zero_or_exists_pos_ternaryU (n : ℕ) :
    IsWeaklyIncreasingTernary n ↔ n = 0 ∨ ∃ i j : ℕ, 1 ≤ i ∧ j ≤ i ∧ n = ternaryU i j := by
  rw [isWeaklyIncreasingTernary_iff_exists_ternaryU]
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have hj0 : j = 0 := by omega
      subst hj0; exact Or.inl ternaryU_zero_zero
    · exact Or.inr ⟨i, j, hipos, hj, rfl⟩
  · rintro (rfl | ⟨i, j, _, hj, rfl⟩)
    · exact ⟨0, 0, le_rfl, ternaryU_zero_zero.symm⟩
    · exact ⟨i, j, hj, rfl⟩

private lemma ternaryCarryEps_at_trailingTwoCount (n : ℕ) :
    ternaryCarryEps n (trailingTwoCount n) = (n / 3 ^ trailingTwoCount n) % 3 := by
  have hne2 := div_pow_mod_three_ne_two_at_trailingTwoCount n
  have hlt : (n / 3 ^ trailingTwoCount n) % 3 < 3 := Nat.mod_lt _ (by decide)
  cases hr : trailingTwoCount n with
  | zero =>
    simp only [hr, Nat.pow_zero, Nat.div_one, ternaryCarryEps_zero] at hne2 hlt ⊢
    split_ifs <;> omega
  | succ r' =>
    have heps : ternaryCarryEps n r' = 1 :=
      ternaryCarryEps_eq_one_of_lt_trailingTwoCount (by omega : r' < trailingTwoCount n)
    simp only [hr, ternaryCarryEps_succ, heps] at hne2 hlt ⊢
    split_ifs <;> omega

/-- `tt n` is not divisible by `3` if and only if the base-`3` expansion of `n` is weakly
increasing from left to right. -/
theorem not_three_dvd_tt_iff (n : ℕ) : ¬ 3 ∣ tt n ↔ IsWeaklyIncreasingTernary n := by
  rw [not_dvd_tt_iff_padicValNat_eq_zero (by decide : Nat.Prime 3)]
  have hn_lt : n < 3 ^ n := Nat.lt_pow_self (by decide : 1 < 3)
  rw [padicValNat_three_tt_eq_sum_Ico hn_lt, Finset.sum_eq_zero_iff]
  have hiff_all :
      (∀ i ∈ Finset.Ico (trailingTwoCount n) n, (n / 3 ^ i) % 3 - ternaryCarryEps n i = 0) ↔
        ∀ i, trailingTwoCount n ≤ i → (n / 3 ^ i) % 3 = ternaryCarryEps n i := by
    constructor
    · intro h i hi
      by_cases hin : i < n
      · have h0 := h i (Finset.mem_Ico.mpr ⟨hi, hin⟩)
        have hle := ternaryCarryEps_le_digit n i
        omega
      · have hle_n : n ≤ i := Nat.le_of_not_lt hin
        have hpow : n < 3 ^ i := lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide) hle_n)
        have hdiv : n / 3 ^ i = 0 := Nat.div_eq_of_lt hpow
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have hn0 : n = 0 := by omega
          subst hn0
          simp
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hipos
          rw [hdiv, Nat.zero_mod, ternaryCarryEps_succ]
          simp [hdiv]
    · intro h i hi
      rw [h i (Finset.mem_Ico.mp hi).1, Nat.sub_self]
  rw [hiff_all]
  constructor
  · intro h
    rw [isWeaklyIncreasingTernary_iff_succ_div_pow_mod]
    intro i
    rcases lt_trichotomy (i + 1) (trailingTwoCount n) with hlt | heq | hgt
    · rw [div_pow_mod_three_eq_two_of_lt_trailingTwoCount hlt,
        div_pow_mod_three_eq_two_of_lt_trailingTwoCount (by omega)]
    · have hi_lt : i < trailingTwoCount n := by omega
      rw [div_pow_mod_three_eq_two_of_lt_trailingTwoCount hi_lt, heq]
      have hlt_r : (n / 3 ^ trailingTwoCount n) % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    · have ha1 := h i (by omega)
      have ha2 := h (i + 1) (by omega)
      have heps2 := ha2
      rw [ternaryCarryEps_succ] at heps2; dsimp only at heps2
      have hle1 := ternaryCarryEps_le_one n i
      have hlt3 : (n / 3 ^ (i + 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
      rw [ha1]; split_ifs at heps2 <;> omega
  · intro h i hi
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    induction t with
    | zero => rw [Nat.add_zero]; exact (ternaryCarryEps_at_trailingTwoCount n).symm
    | succ t ih =>
      have ih' := ih (Nat.le_add_right _ t)
      have hdec := (isWeaklyIncreasingTernary_iff_div_pow_mod n).mp h
      have hle_k := hdec (trailingTwoCount n + t) (trailingTwoCount n + t + 1) (by omega)
      have hle_r := hdec (trailingTwoCount n) (trailingTwoCount n + t + 1) (by omega)
      have hle_kr := hdec (trailingTwoCount n) (trailingTwoCount n + t) (by omega)
      have hne2 := div_pow_mod_three_ne_two_at_trailingTwoCount n
      have hltr : (n / 3 ^ trailingTwoCount n) % 3 < 3 := Nat.mod_lt _ (by decide)
      rw [← Nat.add_assoc, ternaryCarryEps_succ]; dsimp only
      have hmod_lt : (n / 3 ^ (trailingTwoCount n + t + 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases hdig : (n / 3 ^ (trailingTwoCount n + t + 1)) % 3
      · simp
      · have hk1 : (n / 3 ^ (trailingTwoCount n + t)) % 3 = 1 := by omega
        have heps1 : ternaryCarryEps n (trailingTwoCount n + t) = 1 := ih'.symm.trans hk1
        simp [heps1]
      · omega

/-- `3`-adic valuation zero criterion: `padicValNat 3 (tt n) = 0 ↔ IsWeaklyIncreasingTernary n`.
-/
theorem padicValNat_three_tt_eq_zero_iff (n : ℕ) :
    padicValNat 3 (tt n) = 0 ↔ IsWeaklyIncreasingTernary n := by
  rw [← not_dvd_tt_iff_padicValNat_eq_zero (by decide : Nat.Prime 3), not_three_dvd_tt_iff]

/-- Nonzero criterion in `ZMod 3` for `tt n`. -/
theorem tt_zmod_three_ne_zero_iff (n : ℕ) :
    (tt n : ZMod 3) ≠ 0 ↔ IsWeaklyIncreasingTernary n := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, not_three_dvd_tt_iff]

/-- Vanishing criterion in `ZMod 3` for `tt n`. -/
theorem tt_zmod_three_eq_zero_iff (n : ℕ) :
    (tt n : ZMod 3) = 0 ↔ ¬ IsWeaklyIncreasingTernary n := by
  rw [← tt_zmod_three_ne_zero_iff, not_not]

private def twoModThreeCount (N K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, (N / 3 ^ j + 1) / 3

private lemma twoModThreeCount_succ_range (N K : ℕ) :
    twoModThreeCount N (K + 1) = (N + 1) / 3 + twoModThreeCount (N / 3) K := by
  rw [twoModThreeCount, Finset.sum_range_succ', Nat.add_comm]
  simp only [Nat.pow_zero, Nat.div_one]
  exact congrArg ((N + 1) / 3 + ·) (Finset.sum_congr rfl fun j _ ↦ by
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul])

private lemma twoModThreeCount_three_mul (N K : ℕ) :
    twoModThreeCount (3 * N) (K + 1) = N + twoModThreeCount N K := by
  rw [twoModThreeCount_succ_range, Nat.mul_div_right N (by decide : 0 < 3),
    show (3 * N + 1) / 3 = N by omega]

private lemma twoModThreeCount_three_mul_add_one (N K : ℕ) :
    twoModThreeCount (3 * N + 1) (K + 1) = N + twoModThreeCount N K := by
  rw [twoModThreeCount_succ_range, show (3 * N + 1) / 3 = N by omega,
    show (3 * N + 1 + 1) / 3 = N by omega]

private lemma twoModThreeCount_three_mul_add_two (N K : ℕ) :
    twoModThreeCount (3 * N + 2) (K + 1) = (N + 1) + twoModThreeCount N K := by
  rw [twoModThreeCount_succ_range, show (3 * N + 2) / 3 = N by omega,
    show (3 * N + 2 + 1) / 3 = N + 1 by omega]

private lemma twoModThreeCount_three_pow (i : ℕ) :
    twoModThreeCount (3 ^ i) (i + 1) = (3 ^ i - 1) / 2 := by
  induction i with
  | zero => simp [twoModThreeCount]
  | succ i ih =>
    rw [Nat.pow_succ', twoModThreeCount_three_mul, ih]; have := one_le_three_pow i; omega

private lemma twoModThreeCount_eq_of_lt_pow {N K₁ K₂ : ℕ} (h₁ : N < 3 ^ K₁)
    (h₂ : K₁ ≤ K₂) : twoModThreeCount N K₂ = twoModThreeCount N K₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h₂
  rw [twoModThreeCount, twoModThreeCount, Finset.sum_range_add, Nat.add_eq_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hpow : N < 3 ^ (K₁ + j) :=
    lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right K₁ j))
  rw [Nat.div_eq_of_lt hpow]; decide

private lemma zmod_three_ordCompl_factorial_step (N : ℕ) :
    ((ordCompl[3] (N !) : ℕ) : ZMod 3) =
      (-1 : ZMod 3) ^ ((N + 1) / 3) * ((ordCompl[3] ((N / 3) !) : ℕ) : ZMod 3) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.mul_comm (N + 1), Nat.ordCompl_mul, Nat.cast_mul, ih]
    set q := N / 3
    have hN : N = 3 * q + N % 3 := by omega
    have hlt : N % 3 < 3 := Nat.mod_lt N (by decide)
    have h3z : (3 : ZMod 3) = 0 := by decide
    interval_cases hr : N % 3
    · have hndvd : ¬ 3 ∣ N + 1 := by omega
      have hord : ordCompl[3] (N + 1) = N + 1 :=
        (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (N + 1) (by decide : Nat.Prime 3)).mpr
          (Or.inr hndvd)
      have hz : ((N + 1 : ℕ) : ZMod 3) = 1 := by
        rw [hN]; push_cast; change (3 : ZMod 3) * (q : ZMod 3) + 0 + 1 = 1
        rw [h3z, zero_mul, zero_add, zero_add]
      have h1 : (N + 1) / 3 = q := by omega
      have h2 : (N + 1 + 1) / 3 = q := by omega
      rw [hord, hz, mul_one, h2, h1]
    · have hndvd : ¬ 3 ∣ N + 1 := by omega
      have hord : ordCompl[3] (N + 1) = N + 1 :=
        (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (N + 1) (by decide : Nat.Prime 3)).mpr
          (Or.inr hndvd)
      have hz : ((N + 1 : ℕ) : ZMod 3) = (-1 : ZMod 3) := by
        rw [hN]; push_cast; change (3 : ZMod 3) * (q : ZMod 3) + 1 + 1 = (-1 : ZMod 3)
        rw [h3z, zero_mul, zero_add]; decide
      have h1 : (N + 1) / 3 = q := by omega
      have h2 : (N + 1 + 1) / 3 = q + 1 := by omega
      rw [hord, hz, h2, h1, pow_succ]; ring
    · have hmul3 : N + 1 = 3 ^ 1 * (q + 1) := by omega
      have hord : ordCompl[3] (N + 1) = ordCompl[3] (q + 1) := by
        rw [hmul3]; exact Nat.ordCompl_self_pow_mul (q + 1) 1 (by decide : Nat.Prime 3)
      have h1 : (N + 1) / 3 = q + 1 := by omega
      have h2 : (N + 1 + 1) / 3 = q + 1 := by omega
      have hq_fac : ordCompl[3] ((q + 1)!) = ordCompl[3] (q !) * ordCompl[3] (q + 1) := by
        rw [Nat.factorial_succ, Nat.mul_comm (q + 1), Nat.ordCompl_mul]
      rw [hord, h2, h1, hq_fac, Nat.cast_mul]; ring

private lemma zmod_three_ordCompl_factorial :
    ∀ {K N : ℕ}, N < 3 ^ K →
      ((ordCompl[3] (N !) : ℕ) : ZMod 3) = (-1 : ZMod 3) ^ twoModThreeCount N K
  | 0, N, hN => by
    have h0 : N = 0 := by simpa using hN
    subst h0; simp [twoModThreeCount]
  | K + 1, N, hN => by
    rw [zmod_three_ordCompl_factorial_step N,
      zmod_three_ordCompl_factorial (div_three_lt_pow hN), twoModThreeCount_succ_range, pow_add]

private lemma neg_one_pow_two_mul (k : ℕ) : (-1 : ZMod 3) ^ (2 * k) = 1 := by
  rw [pow_mul]; norm_num

private lemma neg_one_pow_add_two_mul (a k : ℕ) :
    (-1 : ZMod 3) ^ (a + 2 * k) = (-1 : ZMod 3) ^ a := by
  rw [pow_add, neg_one_pow_two_mul, mul_one]

private lemma tt_zmod_three_eq_neg_one_pow {n K : ℕ} (hn : IsWeaklyIncreasingTernary n)
    (hK : 3 * n + 1 < 3 ^ K) :
    (tt n : ZMod 3) =
      (-1 : ZMod 3) ^ (twoModThreeCount (3 * n + 1) K + twoModThreeCount (2 * n + 1) K +
        twoModThreeCount (n + 1) K) := by
  have hndvd : ¬ 3 ∣ tt n := (not_three_dvd_tt_iff n).mpr hn
  have hord_tt : ordCompl[3] (tt n) = tt n :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (tt n) (by decide : Nat.Prime 3)).mpr (Or.inr hndvd)
  have hfac := congrArg (fun m ↦ ordCompl[3] m) (tt_mul_factorial n)
  rw [Nat.ordCompl_mul, Nat.ordCompl_mul, hord_tt] at hfac
  have hcast := congrArg (fun m : ℕ ↦ (m : ZMod 3)) hfac
  simp only [Nat.cast_mul] at hcast
  rw [zmod_three_ordCompl_factorial (by omega : n + 1 < 3 ^ K),
    zmod_three_ordCompl_factorial (by omega : 2 * n + 1 < 3 ^ K),
    zmod_three_ordCompl_factorial hK] at hcast
  set E := twoModThreeCount (n + 1) K + twoModThreeCount (2 * n + 1) K
  have hmul := congrArg (· * (-1 : ZMod 3) ^ E) hcast
  calc
    (tt n : ZMod 3) = (tt n : ZMod 3) * (-1 : ZMod 3) ^ (2 * E) := by
      rw [neg_one_pow_two_mul, mul_one]
    _ = (tt n : ZMod 3) * (-1 : ZMod 3) ^ twoModThreeCount (n + 1) K *
          (-1 : ZMod 3) ^ twoModThreeCount (2 * n + 1) K * (-1 : ZMod 3) ^ E := by
      rw [Nat.two_mul, pow_add, pow_add]; ring
    _ = (-1 : ZMod 3) ^ twoModThreeCount (3 * n + 1) K * (-1 : ZMod 3) ^ E := hmul
    _ = (-1 : ZMod 3) ^ (twoModThreeCount (3 * n + 1) K + twoModThreeCount (2 * n + 1) K +
          twoModThreeCount (n + 1) K) := by rw [← pow_add]; congr 1; omega

/-- Multiplication by `3` and adding `2` preserves `tt n` modulo `3`. -/
theorem tt_zmod_three_three_mul_add_two (n : ℕ) :
    (tt (3 * n + 2) : ZMod 3) = (tt n : ZMod 3) := by
  by_cases hn : IsWeaklyIncreasingTernary n
  · have hn' : IsWeaklyIncreasingTernary (3 * n + 2) :=
      (isWeaklyIncreasingTernary_three_mul_add_two n).mpr hn
    set K0 := 3 * (3 * n + 2) + 1
    have hlt_pow : K0 < 3 ^ K0 := Nat.lt_pow_self (by decide : 1 < 3)
    have hK : 3 * n + 1 < 3 ^ (K0 + 1) :=
      lt_of_lt_of_le (by omega)
        (lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by decide) (by omega)))
    have hK' : 3 * (3 * n + 2) + 1 < 3 ^ (K0 + 2) :=
      lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by decide) (by omega))
    rw [tt_zmod_three_eq_neg_one_pow hn hK, tt_zmod_three_eq_neg_one_pow hn' hK']
    have hs1 : twoModThreeCount (3 * n + 2 + 1) (K0 + 2) =
        (n + 1) + twoModThreeCount (n + 1) (K0 + 1) := by
      rw [show 3 * n + 2 + 1 = 3 * (n + 1) by omega, twoModThreeCount_three_mul]
    have hs2 : twoModThreeCount (2 * (3 * n + 2) + 1) (K0 + 2) =
        (2 * n + 2) + twoModThreeCount (2 * n + 1) (K0 + 1) := by
      rw [show 2 * (3 * n + 2) + 1 = 3 * (2 * n + 1) + 2 by omega,
        twoModThreeCount_three_mul_add_two]
    have hs3 : twoModThreeCount (3 * (3 * n + 2) + 1) (K0 + 2) =
        (3 * n + 3) + twoModThreeCount (3 * n + 1) (K0 + 1) := by
      rw [twoModThreeCount_three_mul_add_one, twoModThreeCount_three_mul_add_two,
        twoModThreeCount_three_mul_add_one]; omega
    rw [hs1, hs2, hs3, show (3 * n + 3 + twoModThreeCount (3 * n + 1) (K0 + 1)) +
        (2 * n + 2 + twoModThreeCount (2 * n + 1) (K0 + 1)) +
        (n + 1 + twoModThreeCount (n + 1) (K0 + 1)) =
      (twoModThreeCount (3 * n + 1) (K0 + 1) + twoModThreeCount (2 * n + 1) (K0 + 1) +
        twoModThreeCount (n + 1) (K0 + 1)) + 2 * (3 * n + 3) by omega]
    exact neg_one_pow_add_two_mul _ _
  · have hn' : ¬ IsWeaklyIncreasingTernary (3 * n + 2) := by
      rwa [isWeaklyIncreasingTernary_three_mul_add_two]
    rw [(tt_zmod_three_eq_zero_iff n).mpr hn, (tt_zmod_three_eq_zero_iff (3 * n + 2)).mpr hn']

/-- For every `i : ℕ`, `tt (3 ^ i - 1) ≡ 1 (mod 3)`. -/
theorem tt_zmod_three_three_pow_sub_one (i : ℕ) : (tt (3 ^ i - 1) : ZMod 3) = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := one_le_three_pow i
    rw [show 3 ^ (i + 1) - 1 = 3 * (3 ^ i - 1) + 2 by rw [Nat.pow_succ']; omega,
      tt_zmod_three_three_mul_add_two, ih]

private lemma tt_zmod_three_ternaryU_zero {i : ℕ} (hi : 1 ≤ i) :
    (tt (ternaryU i 0) : ZMod 3) = 2 := by
  set n := ternaryU i 0; set m := ternaryU (i - 1) 0
  have hn_inc : IsWeaklyIncreasingTernary n := isWeaklyIncreasingTernary_ternaryU (Nat.zero_le i)
  have hn_lt : n < 3 ^ i := ternaryU_lt_pow (Nat.zero_le i)
  have hK1 : 3 * n + 1 < 3 ^ (i + 1) := by rw [Nat.pow_succ']; omega
  have hK : 3 * n + 1 < 3 ^ (i + 2) :=
    lt_of_lt_of_le hK1 (Nat.pow_le_pow_right (by decide) (Nat.le_succ (i + 1)))
  rw [tt_zmod_three_eq_neg_one_pow hn_inc hK]
  have hm_eq : n = 3 * m + 1 := by
    dsimp [n, m]; conv_lhs => rw [← Nat.sub_add_cancel hi, ternaryU_succ_zero]
  have h2n : 2 * n + 1 = 3 ^ i := by
    have h := two_mul_ternaryU i 0; rw [Nat.pow_zero] at h; omega
  have hs1 : twoModThreeCount (n + 1) (i + 2) = twoModThreeCount n (i + 2) + 1 := by
    rw [show n + 1 = 3 * m + 2 by omega, hm_eq, twoModThreeCount_three_mul_add_two,
      twoModThreeCount_three_mul_add_one]; omega
  have hs2 : twoModThreeCount (2 * n + 1) (i + 2) = n := by
    have hlt_p : 3 ^ i < 3 ^ (i + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self i)
    rw [h2n, twoModThreeCount_eq_of_lt_pow hlt_p (Nat.le_succ (i + 1)),
      twoModThreeCount_three_pow, ← ternaryU_zero_right]
  have hs3 : twoModThreeCount (3 * n + 1) (i + 2) = n + twoModThreeCount n (i + 2) := by
    rw [twoModThreeCount_three_mul_add_one,
      twoModThreeCount_eq_of_lt_pow hn_lt (by omega : i ≤ i + 1),
      twoModThreeCount_eq_of_lt_pow hn_lt (by omega : i ≤ i + 2)]
  rw [hs1, hs2, hs3, show (n + twoModThreeCount n (i + 2)) + n +
      (twoModThreeCount n (i + 2) + 1) = 1 + 2 * (n + twoModThreeCount n (i + 2)) by omega,
    neg_one_pow_add_two_mul, pow_one]; decide

private lemma tt_zmod_three_ternaryU_of_lt {i j : ℕ} (hj : j < i) :
    (tt (ternaryU i j) : ZMod 3) = 2 := by
  induction j generalizing i with
  | zero => exact tt_zmod_three_ternaryU_zero hj
  | succ j ih =>
    have hipos : 1 ≤ i := by omega
    conv_lhs =>
      rw [← Nat.sub_add_cancel hipos, ternaryU_succ_succ, tt_zmod_three_three_mul_add_two]
    exact ih (by omega)

/-- For `n = 0` or `n = 3 ^ i - 1` (`i ≥ 1`), `tt n ≡ 1 (mod 3)`. -/
theorem tt_zmod_three_eq_one_of {n : ℕ} (h : n = 0 ∨ ∃ i ≥ 1, n = 3 ^ i - 1) :
    (tt n : ZMod 3) = 1 := by
  rcases h with rfl | ⟨i, _, rfl⟩
  · simp
  · exact tt_zmod_three_three_pow_sub_one i

/-- For `n = ternaryU i j` with `1 ≤ i` and `j < i`, `tt n ≡ 2 (mod 3)`. -/
theorem tt_zmod_three_eq_two_of {n : ℕ}
    (h : ∃ i j : ℕ, 1 ≤ i ∧ j < i ∧ n = ternaryU i j) : (tt n : ZMod 3) = 2 := by
  rcases h with ⟨i, j, _, hji, rfl⟩; exact tt_zmod_three_ternaryU_of_lt hji

/-- If `n` is not weakly increasing in base `3`, then `tt n ≡ 0 (mod 3)`. -/
theorem tt_zmod_three_eq_zero_of_not {n : ℕ} (h : ¬ IsWeaklyIncreasingTernary n) :
    (tt n : ZMod 3) = 0 :=
  (tt_zmod_three_eq_zero_iff n).mpr h

/-- Criterion for `tt n ≡ 1 (mod 3)`: `n = 0` or `n = 3 ^ i - 1` (`i ≥ 1`). -/
theorem tt_zmod_three_eq_one_iff (n : ℕ) :
    (tt n : ZMod 3) = 1 ↔ n = 0 ∨ ∃ i ≥ 1, n = 3 ^ i - 1 := by
  constructor
  · intro h
    have hnz : (tt n : ZMod 3) ≠ 0 := by rw [h]; decide
    obtain rfl | ⟨i, j, hi, hj, rfl⟩ :=
      (isWeaklyIncreasingTernary_iff_zero_or_exists_pos_ternaryU n).mp
        ((tt_zmod_three_ne_zero_iff n).mp hnz)
    · exact Or.inl rfl
    · rcases hj.eq_or_lt with hj_eq | hlt
      · rw [hj_eq]; exact Or.inr ⟨i, hi, ternaryU_self i⟩
      · rw [tt_zmod_three_ternaryU_of_lt hlt] at h; exact absurd h (by decide)
  · exact tt_zmod_three_eq_one_of

/-- Criterion for `tt n ≡ 2 (mod 3)`: `n = ternaryU i j` with `1 ≤ i` and `j < i`. -/
theorem tt_zmod_three_eq_two_iff (n : ℕ) :
    (tt n : ZMod 3) = 2 ↔ ∃ i j : ℕ, 1 ≤ i ∧ j < i ∧ n = ternaryU i j := by
  constructor
  · intro h
    have hnz : (tt n : ZMod 3) ≠ 0 := by rw [h]; decide
    obtain rfl | ⟨i, j, hi, hj, rfl⟩ :=
      (isWeaklyIncreasingTernary_iff_zero_or_exists_pos_ternaryU n).mp
        ((tt_zmod_three_ne_zero_iff n).mp hnz)
    · rw [tt_zero] at h; exact absurd h (by decide)
    · rcases hj.eq_or_lt with hj_eq | hlt
      · rw [hj_eq, ternaryU_self, tt_zmod_three_three_pow_sub_one] at h
        exact absurd h (by decide)
      · exact ⟨i, j, hi, hlt, rfl⟩
  · exact tt_zmod_three_eq_two_of

private lemma exists_three_pow_sub_one_iff_le (n : ℕ) :
    (n = 0 ∨ ∃ i ≥ 1, n = 3 ^ i - 1) ↔ n = 0 ∨ ∃ i ≤ n, 1 ≤ i ∧ n = 3 ^ i - 1 := by
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · have hlt : i < 3 ^ i := Nat.lt_pow_self (by decide : 1 < 3)
      exact Or.inr ⟨i, by omega, hi, rfl⟩
  · rintro (rfl | ⟨i, _, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hi, rfl⟩

/-- Exact residue formula for `(tt n : ZMod 3)`. -/
theorem tt_zmod_three_eq (n : ℕ) :
    (tt n : ZMod 3) =
      if n = 0 ∨ ∃ i ≤ n, 1 ≤ i ∧ n = 3 ^ i - 1 then 1
      else if IsWeaklyIncreasingTernary n then 2 else 0 := by
  split_ifs with h1 h2
  · exact tt_zmod_three_eq_one_of ((exists_three_pow_sub_one_iff_le n).mpr h1)
  · obtain rfl | ⟨i, j, hi, hj, rfl⟩ :=
      (isWeaklyIncreasingTernary_iff_zero_or_exists_pos_ternaryU n).mp h2
    · exact absurd (Or.inl rfl) h1
    · rcases hj.eq_or_lt with hj_eq | hlt
      · rw [hj_eq] at h1 ⊢
        exact absurd ((exists_three_pow_sub_one_iff_le _).mp
          (Or.inr ⟨i, hi, ternaryU_self i⟩)) h1
      · exact tt_zmod_three_ternaryU_of_lt hlt
  · exact tt_zmod_three_eq_zero_of_not h2

/-- Natural-number remainder formula for `tt n % 3`. -/
theorem tt_mod_three_eq (n : ℕ) :
    tt n % 3 =
      if n = 0 ∨ ∃ i ≤ n, 1 ≤ i ∧ n = 3 ^ i - 1 then 1
      else if IsWeaklyIncreasingTernary n then 2 else 0 := by
  have hcast := tt_zmod_three_eq n
  have hlt : tt n % 3 < 3 := Nat.mod_lt _ (by decide)
  have hval : ((tt n % 3 : ℕ) : ZMod 3) = (tt n : ZMod 3) := by rw [ZMod.natCast_mod]
  rw [hcast] at hval
  have h1v : (1 : ZMod 3).val = 1 := by decide
  have h2v : (2 : ZMod 3).val = 2 := by decide
  split_ifs at hval ⊢ with h1 h2
  · simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, h1v] using congrArg ZMod.val hval
  · simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, h2v] using congrArg ZMod.val hval
  · simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using congrArg ZMod.val hval

/-! ### Benchmark Evaluations -/

example :
    (Finset.range 27).filter (fun n ↦ (tt n : ZMod 3) ≠ 0) =
      {0, 1, 2, 4, 5, 8, 13, 14, 17, 26} := by
  ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
    tt_zmod_three_ne_zero_iff]
  constructor
  · rintro ⟨hn, hinc⟩
    obtain rfl | ⟨i, j, hi, hj, rfl⟩ :=
      (isWeaklyIncreasingTernary_iff_zero_or_exists_pos_ternaryU n).mp hinc
    · simp
    · have hi3 : i ≤ 3 := by
        have := pow_pred_le_ternaryU hi j; by_contra hgt
        have := three_le_three_pow (by omega : 1 ≤ i - 1)
        have := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 3)
          (by omega : 3 ≤ i - 1)); omega
      interval_cases i <;> interval_cases j <;> simp_all [ternaryU_def]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨by decide, by decide⟩

end Papers.arxiv_2609_25742
