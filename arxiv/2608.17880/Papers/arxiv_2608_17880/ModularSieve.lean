module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique, "A
   Kernel-Checked Exclusion Certificate for Erdős Problem 647", arXiv:2608.17880 (v1),
   https://arxiv.org/abs/2608.17880. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_17880.Defs

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Structural Modular Sieve for Erdős Problem 647

Proves the modular divisibility and prime-shift congruence restrictions satisfied by any
solution `n` to Erdős Problem 647:

1. **Dutta's divisibility (`2520 ∣ n`)**: every solution `n > 1770` satisfies `2520 ∣ n`.
2. **Prime-shift congruence filters**: every solution `n > 233320` satisfies
   - `n % 11 ∈ [0, 7]`,
   - `n % 13 ∈ [0, 7, 11]`,
   - `n % 17 ∈ [0, 7, 11, 13, 14, 15, 16]`,
   - `n % 19 ∈ [0, 7, 11, 13, 14, 15, 16, 17]`,
   - `n % 23 ∈ [0, 7, 11, 13, 14, 15, 16, 17, 19, 21, 22]`.
3. **Chinese Remainder Theorem candidate reduction**: every integer `n ∈ (233320, 10 ^ 9]`
   satisfying these six congruences is uniquely determined modulo
   `M = 2520 * 11 * 13 * 17 * 19 * 23 = 2677114440`.

## Main declarations

- `dvd_2520_of_isErdos647Solution`: `1770 < n → IsErdos647Solution n → 2520 ∣ n`.
- `mod_filters_of_isErdos647Solution`: congruence filters modulo `11, 13, 17, 19, 23` for
  `233320 < n`.
- `crtModulus`, `crtLift`: explicit Chinese Remainder Theorem lift modulo `2677114440`.
- `eq_crtLift_of_congruences`: uniqueness
  `n = crtLift (n % 11) (n % 13) (n % 17) (n % 19) (n % 23)` for any `n ≤ 10 ^ 9` with `2520 ∣ n`.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:related}`, "Structural
  results"): Dutta's divisibility `2520 ∣ n` and prime-shift congruence sieve modulo
  `11, 13, 17, 19, 23`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Papers.arxiv_2608_17880

private lemma sigma_zero_sub_le {n k : ℕ} (h : IsErdos647Solution n)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    σ 0 (n - k) ≤ k + 2 := by
  rw [isErdos647Solution_def] at h
  have hm := h (n - k) (by omega)
  omega

private lemma two_mul_sigma_zero_le_of_dvd_of_sq_lt {d m : ℕ}
    (hd_pos : 0 < d) (hdvd : d ∣ m) (hsq : d ^ 2 < m) :
    2 * σ 0 d ≤ σ 0 m := by
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hsq
  set q := m / d
  have hmul : d * q = m := Nat.mul_div_cancel' hdvd
  have hq_gt : d < q := by
    nlinarith
  set S₁ : Finset ℕ := d.divisors
  set S₂ : Finset ℕ := d.divisors.image (fun x => x * q)
  have hS₁ : S₁ ⊆ m.divisors := Nat.divisors_subset_of_dvd (by omega) hdvd
  have hS₂ : S₂ ⊆ m.divisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Nat.mem_divisors] at hx ⊢
    refine ⟨?_, by omega⟩
    rw [← hmul]
    exact mul_dvd_mul hx.1 dvd_rfl
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp hy₂ with ⟨x, hx, rfl⟩
    rw [Nat.mem_divisors] at hy₁ hx
    have hy_le : x * q ≤ d := Nat.le_of_dvd hd_pos hy₁.1
    have hx_pos : 1 ≤ x := Nat.pos_of_dvd_of_pos hx.1 hd_pos
    have hxq_ge : q ≤ x * q := Nat.le_mul_of_pos_left q hx_pos
    omega
  have hcard₂ : S₂.card = S₁.card :=
    Finset.card_image_of_injective _ (mul_left_injective₀ (by omega : q ≠ 0))
  rw [sigma_zero_apply, sigma_zero_apply]
  calc 2 * d.divisors.card = d.divisors.card + d.divisors.card := by omega
    _ = S₁.card + S₂.card := by rw [hcard₂]
    _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ m.divisors.card := Finset.card_le_card (Finset.union_subset hS₁ hS₂)

private lemma false_of_shift_dvd {n k d : ℕ}
    (h : IsErdos647Solution n) (hk1 : 1 ≤ k) (hkn : k < n)
    (hd_pos : 0 < d) (hdvd : d ∣ n - k) (hsq : d ^ 2 < n - k)
    (hgt : k + 2 < 2 * σ 0 d) : False := by
  have h1 := sigma_zero_sub_le h hk1 hkn
  have h2 := two_mul_sigma_zero_le_of_dvd_of_sq_lt hd_pos hdvd hsq
  omega

private lemma eight_dvd_of_isErdos647Solution {n : ℕ} (hn : 70 < n)
    (h : IsErdos647Solution n) : 8 ∣ n := by
  have h2 : 2 ∣ n := by
    by_contra hndvd
    have hdvd : 2 ∣ n - 1 := by omega
    have htau : 3 < 2 * σ 0 2 := by decide
    exact false_of_shift_dvd h (by omega) (by omega) (by omega) hdvd (by omega) htau
  have h4 : 4 ∣ n := by
    by_contra hndvd
    have hdvd : 4 ∣ n - 2 := by omega
    have htau : 4 < 2 * σ 0 4 := by decide
    exact false_of_shift_dvd h (by omega) (by omega) (by omega) hdvd (by omega) htau
  by_contra hndvd
  have hdvd : 8 ∣ n - 4 := by omega
  have htau : 6 < 2 * σ 0 8 := by decide
  exact false_of_shift_dvd h (by omega) (by omega) (by omega) hdvd (by omega) htau

private lemma nine_dvd_of_isErdos647Solution {n : ℕ} (hn : 340 < n)
    (h : IsErdos647Solution n) (h2 : 2 ∣ n) : 9 ∣ n := by
  have h3 : 3 ∣ n := by
    by_contra hndvd
    have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hr1 | hr2
    · have hdvd : 3 ∣ n - 1 := by omega
      have htau : 3 < 2 * σ 0 3 := by decide
      exact false_of_shift_dvd h (by omega) (by omega) (by omega) hdvd (by omega) htau
    · have hdvd : 6 ∣ n - 2 := by omega
      have htau : 4 < 2 * σ 0 6 := by decide
      exact false_of_shift_dvd h (by omega) (by omega) (by omega) hdvd (by omega) htau
  by_contra hndvd
  have hmod9 : n % 9 = 3 ∨ n % 9 = 6 := by omega
  rcases hmod9 with hr3 | hr6
  · have hdvd : 9 ∣ n - 3 := by omega
    have htau : 5 < 2 * σ 0 9 := by decide
    exact false_of_shift_dvd h (by omega) (by omega) (by omega) hdvd (by omega) htau
  · have hdvd : 18 ∣ n - 6 := by omega
    have htau : 8 < 2 * σ 0 18 := by decide
    exact false_of_shift_dvd h (by omega) (by omega) (by omega) hdvd (by omega) htau

private lemma five_dvd_of_isErdos647Solution {n : ℕ} (hn : 410 < n)
    (h : IsErdos647Solution n) (h8 : 8 ∣ n) (h9 : 9 ∣ n) : 5 ∣ n := by
  by_contra hndvd
  set r := n % 5
  have hr_bounds : 1 ≤ r ∧ r ≤ 4 := by omega
  have hr_dvd_n : r ∣ n := by
    have hr24 : r ∣ 24 := by
      have hdec : ∀ k ∈ Finset.Icc 1 4, k ∣ 24 := by decide
      exact hdec r (Finset.mem_Icc.mpr hr_bounds)
    have h24n : 24 ∣ n := by omega
    exact dvd_trans hr24 h24n
  have hr_sub : r ∣ n - r := Nat.dvd_sub hr_dvd_n dvd_rfl
  have h5_sub : 5 ∣ n - r := by omega
  have hcop : Nat.Coprime r 5 := by
    have hdec : ∀ k ∈ Finset.Icc 1 4, Nat.Coprime k 5 := by decide
    exact hdec r (Finset.mem_Icc.mpr hr_bounds)
  have hd_dvd : r * 5 ∣ n - r := hcop.mul_dvd_of_dvd_of_dvd hr_sub h5_sub
  have hd_sq_le : (r * 5) ^ 2 ≤ 400 := by nlinarith
  have hd_sq : (r * 5) ^ 2 < n - r := by omega
  have htau : r + 2 < 2 * σ 0 (r * 5) := by
    have hdec : ∀ k ∈ Finset.Icc 1 4, k + 2 < 2 * σ 0 (k * 5) := by decide
    exact hdec r (Finset.mem_Icc.mpr hr_bounds)
  exact false_of_shift_dvd h hr_bounds.1 (by omega) (by omega) hd_dvd hd_sq htau

private lemma seven_dvd_of_isErdos647Solution {n : ℕ} (hn : 1770 < n)
    (h : IsErdos647Solution n) (h360 : 360 ∣ n) : 7 ∣ n := by
  by_contra hndvd
  set r := n % 7
  have hr_bounds : 1 ≤ r ∧ r ≤ 6 := by omega
  have hr_dvd_n : r ∣ n := by
    have hr360 : r ∣ 360 := by
      have hdec : ∀ k ∈ Finset.Icc 1 6, k ∣ 360 := by decide
      exact hdec r (Finset.mem_Icc.mpr hr_bounds)
    exact dvd_trans hr360 h360
  have hr_sub : r ∣ n - r := Nat.dvd_sub hr_dvd_n dvd_rfl
  have h7_sub : 7 ∣ n - r := by omega
  have hcop : Nat.Coprime r 7 := by
    have hdec : ∀ k ∈ Finset.Icc 1 6, Nat.Coprime k 7 := by decide
    exact hdec r (Finset.mem_Icc.mpr hr_bounds)
  have hd_dvd : r * 7 ∣ n - r := hcop.mul_dvd_of_dvd_of_dvd hr_sub h7_sub
  have hd_sq_le : (r * 7) ^ 2 ≤ 1764 := by nlinarith
  have hd_sq : (r * 7) ^ 2 < n - r := by omega
  have htau : r + 2 < 2 * σ 0 (r * 7) := by
    have hdec : ∀ k ∈ Finset.Icc 1 6, k + 2 < 2 * σ 0 (k * 7) := by decide
    exact hdec r (Finset.mem_Icc.mpr hr_bounds)
  exact false_of_shift_dvd h hr_bounds.1 (by omega) (by omega) hd_dvd hd_sq htau

private lemma prime_shift_filter {n p : ℕ} (hn : 233320 < n)
    (h : IsErdos647Solution n) (h2520 : 2520 ∣ n)
    (hp_prime : p.Prime) (hp_gt : 7 < p) (hp_le : p ≤ 23)
    {allowed : List ℕ} (h0 : 0 ∈ allowed)
    (hcheck : ∀ r ∈ Finset.Ico 1 p, r ∉ allowed → r + 2 < 2 * σ 0 (Nat.gcd r 2520 * p)) :
    n % p ∈ allowed := by
  by_contra hnot_mem
  set r := n % p
  have hr_lt : r < p := Nat.mod_lt n hp_prime.pos
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    rw [hr0] at hnot_mem
    exact hnot_mem h0
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne0
  set g := Nat.gcd r 2520
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r 2520
  have hg_dvd_n : g ∣ n := dvd_trans (Nat.gcd_dvd_right r 2520) h2520
  have hg_sub : g ∣ n - r := Nat.dvd_sub hg_dvd_n hg_dvd_r
  have hp_dvd_sub : p ∣ n - r := Nat.dvd_sub_mod n
  have hg_le21 : g ≤ 21 := by
    have hdec : ∀ k ∈ Finset.Icc 1 22, Nat.gcd k 2520 ≤ 21 := by decide
    exact hdec r (Finset.mem_Icc.mpr ⟨hr_pos, by omega⟩)
  have hcop : Nat.Coprime g p := by
    refine ((hp_prime.coprime_iff_not_dvd).mpr fun hdvd => ?_).symm
    have hp2520 : p ∣ 2520 := dvd_trans hdvd (Nat.gcd_dvd_right r 2520)
    have hdec : ∀ q ∈ Finset.Icc 8 23, Nat.Prime q → ¬ (q ∣ 2520) := by decide
    exact hdec p (Finset.mem_Icc.mpr ⟨by omega, hp_le⟩) hp_prime hp2520
  have hd_dvd : g * p ∣ n - r := hcop.mul_dvd_of_dvd_of_dvd hg_sub hp_dvd_sub
  have hd_le : g * p ≤ 483 := le_trans (Nat.mul_le_mul hg_le21 hp_le) (by decide)
  have hd_sq_le : (g * p) ^ 2 ≤ 233289 := le_trans (Nat.pow_le_pow_left hd_le 2) (by decide)
  have hd_sq : (g * p) ^ 2 < n - r := by omega
  have htau : r + 2 < 2 * σ 0 (g * p) :=
    hcheck r (Finset.mem_Ico.mpr ⟨hr_pos, hr_lt⟩) hnot_mem
  exact false_of_shift_dvd h hr_pos (by omega)
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left 2520 hr_pos) hp_prime.pos) hd_dvd hd_sq htau

public section

/-- Dutta's divisibility theorem: every solution `n > 1770` to Erdős Problem 647 is divisible
by `2520 = 2^3 * 3^2 * 5 * 7`. -/
theorem dvd_2520_of_isErdos647Solution {n : ℕ} (hn : 1770 < n)
    (h : IsErdos647Solution n) : 2520 ∣ n := by
  have h8 : 8 ∣ n := eight_dvd_of_isErdos647Solution (by omega) h
  have h9 : 9 ∣ n := nine_dvd_of_isErdos647Solution (by omega) h (dvd_trans (by decide : 2 ∣ 8) h8)
  have h5 : 5 ∣ n := five_dvd_of_isErdos647Solution (by omega) h h8 h9
  have h360 : 360 ∣ n := by omega
  have h7 : 7 ∣ n := seven_dvd_of_isErdos647Solution (by omega) h h360
  omega

/-- Prime-shift congruence sieve modulo `11, 13, 17, 19, 23` for any solution `n > 233320`. -/
theorem mod_filters_of_isErdos647Solution {n : ℕ} (hn : 233320 < n)
    (h : IsErdos647Solution n) :
    2520 ∣ n ∧
      n % 11 ∈ ([0, 7] : List ℕ) ∧
      n % 13 ∈ ([0, 7, 11] : List ℕ) ∧
      n % 17 ∈ ([0, 7, 11, 13, 14, 15, 16] : List ℕ) ∧
      n % 19 ∈ ([0, 7, 11, 13, 14, 15, 16, 17] : List ℕ) ∧
      n % 23 ∈ ([0, 7, 11, 13, 14, 15, 16, 17, 19, 21, 22] : List ℕ) := by
  have h2520 : 2520 ∣ n := dvd_2520_of_isErdos647Solution (by omega) h
  refine ⟨h2520, ?_, ?_, ?_, ?_, ?_⟩
  · exact prime_shift_filter hn h h2520 (by decide) (by omega) (by omega) (by simp) (by decide)
  · exact prime_shift_filter hn h h2520 (by decide) (by omega) (by omega) (by simp) (by decide)
  · exact prime_shift_filter hn h h2520 (by decide) (by omega) (by omega) (by simp) (by decide)
  · exact prime_shift_filter hn h h2520 (by decide) (by omega) (by omega) (by simp) (by decide)
  · exact prime_shift_filter hn h h2520 (by decide) (by omega) (by omega) (by simp) (by decide)

end

@[expose] public section

/-- Chinese Remainder Theorem modulus `2520 * 11 * 13 * 17 * 19 * 23 = 2677114440 > 10 ^ 9`. -/
def crtModulus : ℕ :=
  2677114440

/-- Explicit Chinese Remainder Theorem lift reconstructing `n % crtModulus` from
`(n % 11, n % 13, n % 17, n % 19, n % 23)` whenever `2520 ∣ n`. -/
def crtLift (r11 r13 r17 r19 r23 : ℕ) : ℕ :=
  (1703618280 * r11 + 1235591280 * r13 + 629909280 * r17 +
    2395312920 * r19 + 1978736760 * r23) % crtModulus

end

private lemma crt_sum_mod_eq {m a1 a2 a3 a4 a5 r11 r13 r17 r19 r23 : ℕ}
    (hm : m ∣ crtModulus)
    (h1 : a1 % m = 0) (h2 : a2 % m = 0) (h3 : a3 % m = 0)
    (h4 : a4 % m = 0) (h5 : a5 % m = 0) :
    ((a1 * r11 + a2 * r13 + a3 * r17 + a4 * r19 + a5 * r23) % crtModulus) % m = 0 := by
  rw [Nat.mod_mod_of_dvd _ hm]
  have g1 : a1 * r11 ≡ 0 [MOD m] := by
    simpa [Nat.ModEq, h1] using Nat.ModEq.mul_right r11 (show a1 ≡ 0 [MOD m] from h1)
  have g2 : a2 * r13 ≡ 0 [MOD m] := by
    simpa [Nat.ModEq, h2] using Nat.ModEq.mul_right r13 (show a2 ≡ 0 [MOD m] from h2)
  have g3 : a3 * r17 ≡ 0 [MOD m] := by
    simpa [Nat.ModEq, h3] using Nat.ModEq.mul_right r17 (show a3 ≡ 0 [MOD m] from h3)
  have g4 : a4 * r19 ≡ 0 [MOD m] := by
    simpa [Nat.ModEq, h4] using Nat.ModEq.mul_right r19 (show a4 ≡ 0 [MOD m] from h4)
  have g5 : a5 * r23 ≡ 0 [MOD m] := by
    simpa [Nat.ModEq, h5] using Nat.ModEq.mul_right r23 (show a5 ≡ 0 [MOD m] from h5)
  have gsum : a1 * r11 + a2 * r13 + a3 * r17 + a4 * r19 + a5 * r23 ≡ 0 [MOD m] := by
    simpa using (((g1.add g2).add g3).add g4).add g5
  simpa [Nat.ModEq] using gsum

private lemma crt_sum_mod_pick1 {m a1 a2 a3 a4 a5 r11 r13 r17 r19 r23 : ℕ}
    (hm_gt1 : 1 < m) (hm : m ∣ crtModulus)
    (h1 : a1 % m = 1) (h2 : a2 % m = 0) (h3 : a3 % m = 0)
    (h4 : a4 % m = 0) (h5 : a5 % m = 0) :
    ((a1 * r11 + a2 * r13 + a3 * r17 + a4 * r19 + a5 * r23) % crtModulus) % m = r11 % m := by
  rw [Nat.mod_mod_of_dvd _ hm]
  have ha1 : a1 ≡ 1 [MOD m] := h1.trans (Nat.mod_eq_of_lt hm_gt1).symm
  have g1 : a1 * r11 ≡ r11 [MOD m] := by
    simpa [Nat.ModEq] using Nat.ModEq.mul_right r11 ha1
  have g2 : a2 * r13 ≡ 0 [MOD m] := by
    simpa [Nat.ModEq, h2] using Nat.ModEq.mul_right r13 (show a2 ≡ 0 [MOD m] from h2)
  have g3 : a3 * r17 ≡ 0 [MOD m] := by
    simpa [Nat.ModEq, h3] using Nat.ModEq.mul_right r17 (show a3 ≡ 0 [MOD m] from h3)
  have g4 : a4 * r19 ≡ 0 [MOD m] := by
    simpa [Nat.ModEq, h4] using Nat.ModEq.mul_right r19 (show a4 ≡ 0 [MOD m] from h4)
  have g5 : a5 * r23 ≡ 0 [MOD m] := by
    simpa [Nat.ModEq, h5] using Nat.ModEq.mul_right r23 (show a5 ≡ 0 [MOD m] from h5)
  have gsum : a1 * r11 + a2 * r13 + a3 * r17 + a4 * r19 + a5 * r23 ≡ r11 [MOD m] := by
    simpa using (((g1.add g2).add g3).add g4).add g5
  exact gsum

private lemma crtLift_mods (r11 r13 r17 r19 r23 : ℕ) :
    crtLift r11 r13 r17 r19 r23 % 2520 = 0 ∧
      crtLift r11 r13 r17 r19 r23 % 11 = r11 % 11 ∧
      crtLift r11 r13 r17 r19 r23 % 13 = r13 % 13 ∧
      crtLift r11 r13 r17 r19 r23 % 17 = r17 % 17 ∧
      crtLift r11 r13 r17 r19 r23 % 19 = r19 % 19 ∧
      crtLift r11 r13 r17 r19 r23 % 23 = r23 % 23 := by
  unfold crtLift
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact crt_sum_mod_eq (m := 2520) (a1 := 1703618280) (a2 := 1235591280) (a3 := 629909280)
      (a4 := 2395312920) (a5 := 1978736760)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact crt_sum_mod_pick1 (m := 11) (a1 := 1703618280) (a2 := 1235591280) (a3 := 629909280)
      (a4 := 2395312920) (a5 := 1978736760)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := crt_sum_mod_pick1 (m := 13) (a1 := 1235591280) (a2 := 1703618280)
      (a3 := 629909280) (a4 := 2395312920) (a5 := 1978736760)
      (r11 := r13) (r13 := r11) (r17 := r17) (r19 := r19) (r23 := r23)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert h using 3
    ac_rfl
  · have h := crt_sum_mod_pick1 (m := 17) (a1 := 629909280) (a2 := 1703618280)
      (a3 := 1235591280) (a4 := 2395312920) (a5 := 1978736760)
      (r11 := r17) (r13 := r11) (r17 := r13) (r19 := r19) (r23 := r23)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert h using 3
    ac_rfl
  · have h := crt_sum_mod_pick1 (m := 19) (a1 := 2395312920) (a2 := 1703618280)
      (a3 := 1235591280) (a4 := 629909280) (a5 := 1978736760)
      (r11 := r19) (r13 := r11) (r17 := r13) (r19 := r17) (r23 := r23)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert h using 3
    ac_rfl
  · have h := crt_sum_mod_pick1 (m := 23) (a1 := 1978736760) (a2 := 1703618280)
      (a3 := 1235591280) (a4 := 629909280) (a5 := 2395312920)
      (r11 := r23) (r13 := r11) (r17 := r13) (r19 := r17) (r23 := r19)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert h using 3
    ac_rfl

private lemma dvd_sub_of_mod_eq {m a b : ℕ} (hba : b ≤ a) (hmod : a % m = b % m) :
    m ∣ a - b := by
  refine ⟨a / m - b / m, ?_⟩
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hdiv : b / m ≤ a / m := Nat.div_le_div_right hba
  have hmul : m * (a / m - b / m) + m * (b / m) = m * (a / m) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hdiv]
  omega

private lemma crtModulus_dvd_sub {a b : ℕ} (hba : b ≤ a)
    (h0 : a % 2520 = b % 2520) (h1 : a % 11 = b % 11) (h2 : a % 13 = b % 13)
    (h3 : a % 17 = b % 17) (h4 : a % 19 = b % 19) (h5 : a % 23 = b % 23) :
    crtModulus ∣ a - b := by
  have c1 : (2520 * 11) ∣ a - b :=
    (by decide : Nat.Coprime 2520 11).mul_dvd_of_dvd_of_dvd
      (dvd_sub_of_mod_eq hba h0) (dvd_sub_of_mod_eq hba h1)
  have c2 : (2520 * 11 * 13) ∣ a - b :=
    (by decide : Nat.Coprime (2520 * 11) 13).mul_dvd_of_dvd_of_dvd c1 (dvd_sub_of_mod_eq hba h2)
  have c3 : (2520 * 11 * 13 * 17) ∣ a - b :=
    (by decide : Nat.Coprime (2520 * 11 * 13) 17).mul_dvd_of_dvd_of_dvd
      c2 (dvd_sub_of_mod_eq hba h3)
  have c4 : (2520 * 11 * 13 * 17 * 19) ∣ a - b :=
    (by decide : Nat.Coprime (2520 * 11 * 13 * 17) 19).mul_dvd_of_dvd_of_dvd
      c3 (dvd_sub_of_mod_eq hba h4)
  exact (by decide : Nat.Coprime (2520 * 11 * 13 * 17 * 19) 23).mul_dvd_of_dvd_of_dvd
    c4 (dvd_sub_of_mod_eq hba h5)

public section

/-- Any `n ≤ 10 ^ 9` divisible by `2520` equals
`crtLift (n % 11) (n % 13) (n % 17) (n % 19) (n % 23)`. -/
theorem eq_crtLift_of_congruences {n : ℕ} (hn_le : n ≤ 10 ^ 9) (h2520 : 2520 ∣ n) :
    n = crtLift (n % 11) (n % 13) (n % 17) (n % 19) (n % 23) := by
  have hmods := crtLift_mods (n % 11) (n % 13) (n % 17) (n % 19) (n % 23)
  simp only [Nat.mod_mod] at hmods
  have hR_lt : crtLift (n % 11) (n % 13) (n % 17) (n % 19) (n % 23) < crtModulus :=
    Nat.mod_lt _ (by decide)
  have hn_lt : n < crtModulus := lt_of_le_of_lt hn_le (by decide)
  have hn2520 : n % 2520 = 0 := Nat.mod_eq_zero_of_dvd h2520
  rcases le_total (crtLift (n % 11) (n % 13) (n % 17) (n % 19) (n % 23)) n with hRn | hnR
  · have hd := crtModulus_dvd_sub hRn (hn2520.trans hmods.1.symm)
      hmods.2.1.symm hmods.2.2.1.symm hmods.2.2.2.1.symm hmods.2.2.2.2.1.symm hmods.2.2.2.2.2.symm
    have hzero : n - crtLift (n % 11) (n % 13) (n % 17) (n % 19) (n % 23) = 0 :=
      Nat.eq_zero_of_dvd_of_lt hd (Nat.sub_lt_of_lt hn_lt)
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hzero) hRn
  · have hd := crtModulus_dvd_sub hnR (hmods.1.trans hn2520.symm)
      hmods.2.1 hmods.2.2.1 hmods.2.2.2.1 hmods.2.2.2.2.1 hmods.2.2.2.2.2
    have hzero : crtLift (n % 11) (n % 13) (n % 17) (n % 19) (n % 23) - n = 0 :=
      Nat.eq_zero_of_dvd_of_lt hd (Nat.sub_lt_of_lt hR_lt)
    exact le_antisymm hnR (Nat.sub_eq_zero_iff_le.mp hzero)

end

end Papers.arxiv_2608_17880
