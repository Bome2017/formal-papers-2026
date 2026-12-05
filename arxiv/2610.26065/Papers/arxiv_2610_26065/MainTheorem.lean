module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayat Bensella, "On Carmichael Numbers
   Constructed from Consecutive Jacobsthal Numbers", arXiv:2610.26065,
   https://arxiv.org/abs/2610.26065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26065.Preliminaries

/-!
# Nonexistence of Carmichael Numbers from Consecutive Jacobsthal Numbers

This module formalizes the proof that no Carmichael number has the form
`(2 ^ m * J_n + 1) * (2 ^ m * J_{n+1} + 1) * (2 ^ m * J_{n+2} + 1)` for `m, n ≥ 1` when all
three factors are prime, together with the Binet-parameterized formulation and concrete prime
non-Carmichael witnesses (`(m, n) = (1, 2)` and `(1, 4)`).

## Main declarations

* `Papers.arxiv_2610_26065.odd_of_first_divisibility`: deduces `Odd n` when `n ≥ 5` and
  `J_n ∣ (-1) ^ n * 2 ^ m + 2`.
* `Papers.arxiv_2610_26065.le_four_of_first_two_divisibilities`: deduces `n ≤ 4` from the first
  two Korselt divisibility conditions for `n ≥ 1`.
* `Papers.arxiv_2610_26065.not_isCarmichael_jacobsthal_triple_of_le_four`: rules out the small
  indices `1 ≤ n ≤ 4` via squarefreeness (`n = 1`) and modular arithmetic (`n = 2, 3, 4`).
* `Papers.arxiv_2610_26065.not_isCarmichael_jacobsthal_triple`: proves that no three-prime
  product `(2 ^ m * J_n + 1) * (2 ^ m * J_{n+1} + 1) * (2 ^ m * J_{n+2} + 1)` with `m, n ≥ 1`
  is a Carmichael number.
* `Papers.arxiv_2610_26065.not_isCarmichael_of_three_mul_eq_binet`: equivalent Binet-equation
  formulation.
* `Papers.arxiv_2610_26065.jacobsthal_triple_prime_witness_one_two`,
  `Papers.arxiv_2610_26065.jacobsthal_triple_prime_witness_one_four`: concrete intended-domain
  witnesses showing the prime hypotheses are jointly inhabited on `(1, 2)` (`231 = 3 * 7 * 11`)
  and `(1, 4)` (`10879 = 11 * 23 * 43`).

## Source correspondence

* `sn-article.tex`:
  * Section 3, Subsection 3.1 (First divisibility): `odd_of_first_divisibility`.
  * Section 3, Subsection 3.2 (Second divisibility): `le_four_of_first_two_divisibilities`.
  * Section 3, Subsection 3.3 (Small cases): `not_isCarmichael_jacobsthal_triple_of_le_four`.
  * Section 1 / Section 3, Theorem : `not_isCarmichael_jacobsthal_triple` and
    `not_isCarmichael_of_three_mul_eq_binet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26065

private lemma neg_one_pow_cases (k : ℕ) : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
  rcases Nat.even_or_odd k with hk | hk
  · exact Or.inl hk.neg_one_pow
  · exact Or.inr hk.neg_one_pow

private lemma jacobsthal_four : Nat.jacobsthal 4 = 5 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.jacobsthal_add_two, Nat.jacobsthal_three,
    Nat.jacobsthal_two]

private lemma jacobsthal_five : Nat.jacobsthal 5 = 11 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, Nat.jacobsthal_add_two, jacobsthal_four,
    Nat.jacobsthal_three]

private lemma jacobsthal_six : Nat.jacobsthal 6 = 21 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, Nat.jacobsthal_add_two, jacobsthal_five, jacobsthal_four]

private lemma zmod3_pow_two : (2 : ZMod 3) ^ 2 = 1 := by decide

private lemma zmod5_pow_four : (2 : ZMod 5) ^ 4 = 1 := by decide

private lemma zmod11_pow_ten : (2 : ZMod 11) ^ 10 = 1 := by decide

private lemma zmod11_pow_add_one_eq_zero :
    ∀ r : Fin 10, 1 + (2 : ZMod 11) ^ (r : ℕ) = 0 → r = 5 := by decide

private lemma zmod5_pow_add_two_eq_zero :
    ∀ r : Fin 4, (2 : ZMod 5) ^ (r : ℕ) + 2 = 0 → r = 3 := by decide

private lemma zmod11_three_sub_pow_eq_zero :
    ∀ r : Fin 10, 3 - (2 : ZMod 11) ^ (r : ℕ) = 0 → r = 8 := by decide

private lemma zmod_intCast_eq_zero_of_dvd {p : ℕ} (a : ℤ) (h : (p : ℤ) ∣ a) :
    (a : ZMod p) = 0 := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr h

/-- If `5 ≤ n` and `J_n` divides `(-1) ^ n * 2 ^ m + 2`, then `n` is odd. -/
theorem odd_of_first_divisibility {m n : ℕ} (hn : 5 ≤ n)
    (hdvd : (Nat.jacobsthal n : ℤ) ∣ (-1 : ℤ) ^ n * (2 : ℤ) ^ m + 2) : Odd n := by
  let ε : ℤ := (-1 : ℤ) ^ n
  have hε : ε = 1 ∨ ε = -1 := neg_one_pow_cases n
  have hdvd3 : (2 : ℤ) ^ n - ε ∣ 3 * (ε * (2 : ℤ) ^ m + 2) := by
    rw [← three_mul_jacobsthal_int n]
    exact mul_dvd_mul_left 3 hdvd
  let q := m / n
  let r := m % n
  have hm_eq : m = n * q + r := (Nat.div_add_mod m n).symm
  have hr_lt : r < n := Nat.mod_lt m (by omega)
  let σ : ℤ := ε ^ (q + 1)
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ]
    rcases hε with h1 | h1
    · left
      rw [h1, one_pow]
    · rw [h1]
      exact neg_one_pow_cases (q + 1)
  have hsub : (2 : ℤ) ^ n - ε ∣ (2 : ℤ) ^ (n * q) - ε ^ q := by
    simpa only [pow_mul] using sub_dvd_pow_sub_pow ((2 : ℤ) ^ n) ε q
  have hdiff : 3 * (ε * (2 : ℤ) ^ m + 2) - 3 * (σ * (2 : ℤ) ^ r + 2) =
      3 * ε * (2 : ℤ) ^ r * ((2 : ℤ) ^ (n * q) - ε ^ q) := by
    rw [hm_eq, pow_add]
    dsimp [σ]
    rw [pow_succ']
    ring
  let M : ℤ := (2 : ℤ) ^ n - ε
  have hdvd_r : M ∣ 3 * (σ * (2 : ℤ) ^ r + 2) := by
    have heq : 3 * (σ * (2 : ℤ) ^ r + 2) =
        3 * (ε * (2 : ℤ) ^ m + 2) - 3 * ε * (2 : ℤ) ^ r * ((2 : ℤ) ^ (n * q) - ε ^ q) := by
      linarith [hdiff]
    rw [heq]
    exact dvd_sub hdvd3 (dvd_mul_of_dvd_right hsub _)
  have hX : (32 : ℤ) ≤ (2 : ℤ) ^ n := by
    calc
      (32 : ℤ) = ((2 ^ 5 : ℕ) : ℤ) := by norm_num
      _ ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
      _ = (2 : ℤ) ^ n := by push_cast; rfl
  have hYr : (1 : ℤ) ≤ (2 : ℤ) ^ r := by
    exact_mod_cast Nat.one_le_two_pow
  have h2Y : 2 * (2 : ℤ) ^ r ≤ (2 : ℤ) ^ n := by
    have hnat : 2 ^ (r + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr_lt
    have hcast : ((2 ^ (r + 1) : ℕ) : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hcast
    rw [pow_succ'] at hcast
    exact hcast
  have hbound : |3 * (σ * (2 : ℤ) ^ r + 2)| < 2 * M := by
    refine abs_lt.mpr ⟨?_, ?_⟩
    · rcases hε with h1 | h1 <;> rcases hσ with h2 | h2 <;>
        simp only [M, h1, h2] <;> omega
    · rcases hε with h1 | h1 <;> rcases hσ with h2 | h2 <;>
        simp only [M, h1, h2] <;> omega
  obtain ⟨δ, hδ_eq⟩ := hdvd_r
  have hM_pos : 0 < M := by
    rcases hε with h1 | h1 <;> dsimp [M] <;> linarith
  have hδ_cases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by
    have hlt := hδ_eq ▸ hbound
    have h1 : -(2 * M) < M * δ := (abs_lt.mp hlt).1
    have h2 : M * δ < 2 * M := (abs_lt.mp hlt).2
    have hlow : -2 < δ := by nlinarith
    have hhigh : δ < 2 := by nlinarith
    omega
  have hr_pos : 1 ≤ r := by
    by_contra! hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, pow_zero, mul_one] at hδ_eq
    rcases hε with h1 | h1 <;> rcases hσ with h2 | h2 <;> rcases hδ_cases with h3 | h3 | h3 <;>
      simp only [M, h1, h2, h3] at hδ_eq <;> linarith
  have h2r : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hr_pos]
  have h2n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hδ0 : δ = 0 := by
    rcases hδ_cases with rfl | rfl | rfl
    · dsimp [M] at hδ_eq
      rw [h2r, h2n] at hδ_eq
      rcases hε with h1 | h1 <;> rcases hσ with h2 | h2 <;>
        simp only [h1, h2] at hδ_eq <;> omega
    · rfl
    · dsimp [M] at hδ_eq
      rw [h2r, h2n] at hδ_eq
      rcases hε with h1 | h1 <;> rcases hσ with h2 | h2 <;>
        simp only [h1, h2] at hδ_eq <;> omega
  rw [hδ0, mul_zero] at hδ_eq
  have hσ_neg : σ = -1 := by
    rcases hσ with h2 | h2
    · rw [h2, one_mul] at hδ_eq
      omega
    · exact h2
  have hε_neg : ε = -1 := by
    rcases hε with h1 | h1
    · have hσ1 : σ = 1 := by
        dsimp [σ]
        rw [h1, one_pow]
      omega
    · exact h1
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have h1 : ε = 1 := hn_even.neg_one_pow
    omega
  · exact hn_odd

/-- If `1 ≤ n` and the first two Korselt divisibility relations hold for `n`, then `n ≤ 4`. -/
theorem le_four_of_first_two_divisibilities {m n : ℕ} (hn : 1 ≤ n)
    (hdvd1 : (Nat.jacobsthal n : ℤ) ∣ (-1 : ℤ) ^ n * (2 : ℤ) ^ m + 2)
    (hdvd2 : (Nat.jacobsthal (n + 1) : ℤ) ∣ 3 - (-1 : ℤ) ^ n * (2 : ℤ) ^ m) : n ≤ 4 := by
  rcases (by omega : (1 ≤ n ∧ n ≤ 4) ∨ 5 ≤ n) with h14 | hn5
  · exact h14.2
  · exfalso
    have hn_odd : Odd n := odd_of_first_divisibility hn5 hdvd1
    have hε : (-1 : ℤ) ^ n = -1 := hn_odd.neg_one_pow
    have hε1 : (-1 : ℤ) ^ (n + 1) = 1 := hn_odd.add_one.neg_one_pow
    rw [hε] at hdvd2
    have hdvd2' : (Nat.jacobsthal (n + 1) : ℤ) ∣ 3 + (2 : ℤ) ^ m := by
      simpa using hdvd2
    have hdvd_mul3 : (2 : ℤ) ^ (n + 1) - 1 ∣ 3 * (3 + (2 : ℤ) ^ m) := by
      have hJ : (3 : ℤ) * (Nat.jacobsthal (n + 1) : ℤ) = (2 : ℤ) ^ (n + 1) - 1 := by
        rw [three_mul_jacobsthal_int (n + 1), hε1]
      rw [← hJ]
      exact mul_dvd_mul_left 3 hdvd2'
    let q' := m / (n + 1)
    let s := m % (n + 1)
    have hm_eq : m = (n + 1) * q' + s := (Nat.div_add_mod m (n + 1)).symm
    have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Nat.mod_lt m (Nat.succ_pos n))
    have hsub : (2 : ℤ) ^ (n + 1) - 1 ∣ (2 : ℤ) ^ ((n + 1) * q') - 1 := by
      simpa only [pow_mul, one_pow] using sub_dvd_pow_sub_pow ((2 : ℤ) ^ (n + 1)) 1 q'
    have hdiff : 3 * (3 + (2 : ℤ) ^ m) - 3 * (3 + (2 : ℤ) ^ s) =
        3 * (2 : ℤ) ^ s * ((2 : ℤ) ^ ((n + 1) * q') - 1) := by
      rw [hm_eq, pow_add]
      ring
    have hdvd_s : (2 : ℤ) ^ (n + 1) - 1 ∣ 3 * (3 + (2 : ℤ) ^ s) := by
      have heq : 3 * (3 + (2 : ℤ) ^ s) =
          3 * (3 + (2 : ℤ) ^ m) - 3 * (2 : ℤ) ^ s * ((2 : ℤ) ^ ((n + 1) * q') - 1) := by
        linarith [hdiff]
      rw [heq]
      exact dvd_sub hdvd_mul3 (dvd_mul_of_dvd_right hsub _)
    have hs_pow : (2 : ℤ) ^ s ≤ (2 : ℤ) ^ n := by
      have hnat : 2 ^ s ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs_le
      exact_mod_cast hnat
    have hn_pow : (32 : ℤ) ≤ (2 : ℤ) ^ n := by
      have hnat : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn5
      have hcast : ((2 ^ 5 : ℕ) : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hnat
      norm_num at hcast
      exact hcast
    have hs_pos : (1 : ℤ) ≤ (2 : ℤ) ^ s := by exact_mod_cast Nat.one_le_two_pow
    have h2n1 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ']
    obtain ⟨k, hk⟩ := hdvd_s
    have hpos_lhs : 0 < 3 * (3 + (2 : ℤ) ^ s) := by linarith
    have hlt_lhs : 3 * (3 + (2 : ℤ) ^ s) < 2 * ((2 : ℤ) ^ (n + 1) - 1) := by omega
    have hM_ge : (63 : ℤ) ≤ (2 : ℤ) ^ (n + 1) - 1 := by omega
    have hk_pos : 0 < k := by nlinarith
    have hk_lt : k < 2 := by nlinarith
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    have heq : (2 : ℤ) ^ (n + 1) = 3 * (2 : ℤ) ^ s + 10 := by linarith
    have h2n1_ge : (64 : ℤ) ≤ (2 : ℤ) ^ (n + 1) := by omega
    rcases s with _ | _ | s'
    · rw [pow_zero, mul_one] at heq
      omega
    · rw [pow_one] at heq
      omega
    · have h2n1_4 : (2 : ℤ) ^ (n + 1) = 4 * (2 : ℤ) ^ (n - 1) := by
        rw [show n + 1 = n - 1 + 2 by omega, pow_add]
        norm_num
        ring
      have h2s_4 : (2 : ℤ) ^ (s' + 2) = 4 * (2 : ℤ) ^ s' := by
        rw [pow_add]
        norm_num
        ring
      rw [h2n1_4, h2s_4] at heq
      omega

/-- No three-prime product `(2 ^ m * J_n + 1) * (2 ^ m * J_{n+1} + 1) * (2 ^ m * J_{n+2} + 1)`
with `m ≥ 1` and `1 ≤ n ≤ 4` is a Carmichael number. -/
theorem not_isCarmichael_jacobsthal_triple_of_le_four {m n : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n)
    (hn4 : n ≤ 4) (hp1 : Nat.Prime (2 ^ m * Nat.jacobsthal n + 1))
    (hp2 : Nat.Prime (2 ^ m * Nat.jacobsthal (n + 1) + 1))
    (hp3 : Nat.Prime (2 ^ m * Nat.jacobsthal (n + 2) + 1)) :
    ¬ Nat.IsCarmichael ((2 ^ m * Nat.jacobsthal n + 1) *
      (2 ^ m * Nat.jacobsthal (n + 1) + 1) * (2 ^ m * Nat.jacobsthal (n + 2) + 1)) := by
  intro hN
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hsq := hN.squarefree
    have hp1' : Nat.Prime (2 ^ m * 1 + 1) := by
      simpa only [Nat.jacobsthal_one] using hp1
    have hdvd_sq : (2 ^ m * 1 + 1) * (2 ^ m * 1 + 1) ∣
        (2 ^ m * Nat.jacobsthal 1 + 1) * (2 ^ m * Nat.jacobsthal (1 + 1) + 1) *
          (2 ^ m * Nat.jacobsthal (1 + 2) + 1) := by
      rw [Nat.jacobsthal_one, show (1 + 1 : ℕ) = 2 from rfl, Nat.jacobsthal_two]
      exact ⟨2 ^ m * Nat.jacobsthal (1 + 2) + 1, by ring⟩
    exact hp1'.not_isUnit (hsq _ hdvd_sq)
  · obtain ⟨_, hdvd2, _⟩ := korselt_jacobsthal_dvd hm hn1 hp1 hp2 hp3 hN
    have hdvd3 : (3 : ℤ) ∣ 3 - (2 : ℤ) ^ m := by
      simpa only [show (2 + 1 : ℕ) = 3 from rfl, Nat.jacobsthal_three, Nat.cast_ofNat,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, one_mul] using hdvd2
    have h3_dvd_pow : (3 : ℤ) ∣ (2 : ℤ) ^ m := by
      have hsub := dvd_sub (dvd_refl (3 : ℤ)) hdvd3
      simpa only [sub_sub_cancel] using hsub
    have hnat_dvd : 3 ∣ 2 ^ m := by
      exact Int.natCast_dvd_natCast.mp (by simpa using h3_dvd_pow)
    have h3_dvd_2 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hnat_dvd
    exact absurd h3_dvd_2 (by decide)
  · obtain ⟨hdvd1, _, hdvd3⟩ := korselt_jacobsthal_dvd hm hn1 hp1 hp2 hp3 hN
    have hdvd_mod3 : (3 : ℤ) ∣ -(2 : ℤ) ^ m + 2 := by
      simpa only [Nat.jacobsthal_three, Nat.cast_ofNat, show (-1 : ℤ) ^ 3 = -1 by norm_num,
        neg_one_mul] using hdvd1
    have hdvd_mod11 : (11 : ℤ) ∣ 1 + (2 : ℤ) ^ (m - 1) := by
      simpa only [show (3 + 2 : ℕ) = 5 from rfl, jacobsthal_five, Nat.cast_ofNat,
        show (-1 : ℤ) ^ 3 = -1 by norm_num, neg_one_mul, sub_neg_eq_add] using hdvd3
    have hz3 : ((-(2 : ℤ) ^ m + 2 : ℤ) : ZMod 3) = 0 :=
      zmod_intCast_eq_zero_of_dvd _ hdvd_mod3
    push_cast at hz3
    have hz3_pow : (2 : ZMod 3) ^ m = 2 := by
      calc
        (2 : ZMod 3) ^ m = -(-(2 : ZMod 3) ^ m + 2) + 2 := by ring
        _ = -0 + 2 := by rw [hz3]
        _ = 2 := by ring
    have hz3_red : (2 : ZMod 3) ^ m = (2 : ZMod 3) ^ (m % 2) := by
      conv_lhs => rw [← Nat.div_add_mod m 2]
      rw [pow_add, pow_mul, zmod3_pow_two, one_pow, one_mul]
    rw [hz3_red] at hz3_pow
    have hm_odd : m % 2 = 1 := by
      rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0 | h1
      · rw [h0] at hz3_pow
        exact absurd hz3_pow (by decide)
      · exact h1
    have hz11 : ((1 + (2 : ℤ) ^ (m - 1) : ℤ) : ZMod 11) = 0 :=
      zmod_intCast_eq_zero_of_dvd _ hdvd_mod11
    push_cast at hz11
    have hz11_red : (2 : ZMod 11) ^ (m - 1) = (2 : ZMod 11) ^ ((m - 1) % 10) := by
      conv_lhs => rw [← Nat.div_add_mod (m - 1) 10]
      rw [pow_add, pow_mul, zmod11_pow_ten, one_pow, one_mul]
    rw [hz11_red] at hz11
    let r : Fin 10 := ⟨(m - 1) % 10, Nat.mod_lt (m - 1) (by decide)⟩
    have hr5 : r = 5 := zmod11_pow_add_one_eq_zero r hz11
    have hmod10 : (m - 1) % 10 = 5 := congrArg Fin.val hr5
    omega
  · obtain ⟨hdvd1, hdvd2, _⟩ := korselt_jacobsthal_dvd hm hn1 hp1 hp2 hp3 hN
    have hdvd_mod5 : (5 : ℤ) ∣ (2 : ℤ) ^ m + 2 := by
      simpa only [jacobsthal_four, Nat.cast_ofNat, show (-1 : ℤ) ^ 4 = 1 by norm_num,
        one_mul] using hdvd1
    have hdvd_mod11 : (11 : ℤ) ∣ 3 - (2 : ℤ) ^ m := by
      simpa only [show (4 + 1 : ℕ) = 5 from rfl, jacobsthal_five, Nat.cast_ofNat,
        show (-1 : ℤ) ^ 4 = 1 by norm_num, one_mul] using hdvd2
    have hz5 : (((2 : ℤ) ^ m + 2 : ℤ) : ZMod 5) = 0 :=
      zmod_intCast_eq_zero_of_dvd _ hdvd_mod5
    push_cast at hz5
    have hz5_red : (2 : ZMod 5) ^ m = (2 : ZMod 5) ^ (m % 4) := by
      conv_lhs => rw [← Nat.div_add_mod m 4]
      rw [pow_add, pow_mul, zmod5_pow_four, one_pow, one_mul]
    rw [hz5_red] at hz5
    let r4 : Fin 4 := ⟨m % 4, Nat.mod_lt m (by decide)⟩
    have hr4 : r4 = 3 := zmod5_pow_add_two_eq_zero r4 hz5
    have hmod4 : m % 4 = 3 := congrArg Fin.val hr4
    have hz11 : ((3 - (2 : ℤ) ^ m : ℤ) : ZMod 11) = 0 :=
      zmod_intCast_eq_zero_of_dvd _ hdvd_mod11
    push_cast at hz11
    have hz11_red : (2 : ZMod 11) ^ m = (2 : ZMod 11) ^ (m % 10) := by
      conv_lhs => rw [← Nat.div_add_mod m 10]
      rw [pow_add, pow_mul, zmod11_pow_ten, one_pow, one_mul]
    rw [hz11_red] at hz11
    let r10 : Fin 10 := ⟨m % 10, Nat.mod_lt m (by decide)⟩
    have hr10 : r10 = 8 := zmod11_three_sub_pow_eq_zero r10 hz11
    have hmod10 : m % 10 = 8 := congrArg Fin.val hr10
    omega

/-- No three-prime product `(2 ^ m * J_n + 1) * (2 ^ m * J_{n+1} + 1) * (2 ^ m * J_{n+2} + 1)`
with `m, n ≥ 1` is a Carmichael number. -/
theorem not_isCarmichael_jacobsthal_triple {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hp1 : Nat.Prime (2 ^ m * Nat.jacobsthal n + 1))
    (hp2 : Nat.Prime (2 ^ m * Nat.jacobsthal (n + 1) + 1))
    (hp3 : Nat.Prime (2 ^ m * Nat.jacobsthal (n + 2) + 1)) :
    ¬ Nat.IsCarmichael ((2 ^ m * Nat.jacobsthal n + 1) *
      (2 ^ m * Nat.jacobsthal (n + 1) + 1) * (2 ^ m * Nat.jacobsthal (n + 2) + 1)) := by
  intro hN
  obtain ⟨hdvd1, hdvd2, _⟩ := korselt_jacobsthal_dvd hm hn hp1 hp2 hp3 hN
  have hn4 : n ≤ 4 := le_four_of_first_two_divisibilities hn hdvd1 hdvd2
  exact not_isCarmichael_jacobsthal_triple_of_le_four hm hn hn4 hp1 hp2 hp3 hN

/-- Equivalent Binet-characterized formulation: if `3 * j0 = 2 ^ n - (-1) ^ n`,
`3 * j1 = 2 ^ (n + 1) - (-1) ^ (n + 1)`, `3 * j2 = 2 ^ (n + 2) - (-1) ^ (n + 2)`, `m, n ≥ 1`,
and all three factors `2 ^ m * j_i + 1` are prime, their product is not a Carmichael number. -/
theorem not_isCarmichael_of_three_mul_eq_binet {m n j0 j1 j2 : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hj0 : (3 : ℤ) * j0 = (2 : ℤ) ^ n - (-1 : ℤ) ^ n)
    (hj1 : (3 : ℤ) * j1 = (2 : ℤ) ^ (n + 1) - (-1 : ℤ) ^ (n + 1))
    (hj2 : (3 : ℤ) * j2 = (2 : ℤ) ^ (n + 2) - (-1 : ℤ) ^ (n + 2))
    (hp1 : Nat.Prime (2 ^ m * j0 + 1)) (hp2 : Nat.Prime (2 ^ m * j1 + 1))
    (hp3 : Nat.Prime (2 ^ m * j2 + 1)) :
    ¬ Nat.IsCarmichael ((2 ^ m * j0 + 1) * (2 ^ m * j1 + 1) * (2 ^ m * j2 + 1)) := by
  have h0 : j0 = Nat.jacobsthal n := by
    have h := three_mul_jacobsthal_int n
    omega
  have h1 : j1 = Nat.jacobsthal (n + 1) := by
    have h := three_mul_jacobsthal_int (n + 1)
    omega
  have h2 : j2 = Nat.jacobsthal (n + 2) := by
    have h := three_mul_jacobsthal_int (n + 2)
    omega
  subst h0 h1 h2
  exact not_isCarmichael_jacobsthal_triple hm hn hp1 hp2 hp3

/-- Intended-domain witness for `(m, n) = (1, 2)`: the three factors are the primes `3, 7, 11`,
and their product `231` is not a Carmichael number. -/
theorem jacobsthal_triple_prime_witness_one_two :
    2 ^ 1 * Nat.jacobsthal 2 + 1 = 3 ∧
      2 ^ 1 * Nat.jacobsthal 3 + 1 = 7 ∧
      2 ^ 1 * Nat.jacobsthal 4 + 1 = 11 ∧
      Nat.Prime (2 ^ 1 * Nat.jacobsthal 2 + 1) ∧
      Nat.Prime (2 ^ 1 * Nat.jacobsthal 3 + 1) ∧
      Nat.Prime (2 ^ 1 * Nat.jacobsthal 4 + 1) ∧
      (2 ^ 1 * Nat.jacobsthal 2 + 1) * (2 ^ 1 * Nat.jacobsthal 3 + 1) *
        (2 ^ 1 * Nat.jacobsthal 4 + 1) = 231 ∧
      ¬ Nat.IsCarmichael 231 := by
  have h1 : 2 ^ 1 * Nat.jacobsthal 2 + 1 = 3 := by rw [Nat.jacobsthal_two]; norm_num
  have h2 : 2 ^ 1 * Nat.jacobsthal 3 + 1 = 7 := by rw [Nat.jacobsthal_three]; norm_num
  have h3 : 2 ^ 1 * Nat.jacobsthal 4 + 1 = 11 := by rw [jacobsthal_four]; norm_num
  have hp1 : Nat.Prime (2 ^ 1 * Nat.jacobsthal 2 + 1) := by rw [h1]; decide
  have hp2 : Nat.Prime (2 ^ 1 * Nat.jacobsthal 3 + 1) := by rw [h2]; decide
  have hp3 : Nat.Prime (2 ^ 1 * Nat.jacobsthal 4 + 1) := by rw [h3]; decide
  have hprod : (2 ^ 1 * Nat.jacobsthal 2 + 1) * (2 ^ 1 * Nat.jacobsthal 3 + 1) *
      (2 ^ 1 * Nat.jacobsthal 4 + 1) = 231 := by
    rw [h1, h2, h3]
  have hnot : ¬ Nat.IsCarmichael 231 := by
    rw [← hprod]
    exact not_isCarmichael_jacobsthal_triple (m := 1) (n := 2) le_rfl (by decide) hp1 hp2 hp3
  exact ⟨h1, h2, h3, hp1, hp2, hp3, hprod, hnot⟩

/-- Intended-domain witness for `(m, n) = (1, 4)`: the three factors are the primes `11, 23, 43`,
and their product `10879` is not a Carmichael number. -/
theorem jacobsthal_triple_prime_witness_one_four :
    2 ^ 1 * Nat.jacobsthal 4 + 1 = 11 ∧
      2 ^ 1 * Nat.jacobsthal 5 + 1 = 23 ∧
      2 ^ 1 * Nat.jacobsthal 6 + 1 = 43 ∧
      Nat.Prime (2 ^ 1 * Nat.jacobsthal 4 + 1) ∧
      Nat.Prime (2 ^ 1 * Nat.jacobsthal 5 + 1) ∧
      Nat.Prime (2 ^ 1 * Nat.jacobsthal 6 + 1) ∧
      (2 ^ 1 * Nat.jacobsthal 4 + 1) * (2 ^ 1 * Nat.jacobsthal 5 + 1) *
        (2 ^ 1 * Nat.jacobsthal 6 + 1) = 10879 ∧
      ¬ Nat.IsCarmichael 10879 := by
  have h1 : 2 ^ 1 * Nat.jacobsthal 4 + 1 = 11 := by rw [jacobsthal_four]; norm_num
  have h2 : 2 ^ 1 * Nat.jacobsthal 5 + 1 = 23 := by rw [jacobsthal_five]; norm_num
  have h3 : 2 ^ 1 * Nat.jacobsthal 6 + 1 = 43 := by rw [jacobsthal_six]; norm_num
  have hp1 : Nat.Prime (2 ^ 1 * Nat.jacobsthal 4 + 1) := by rw [h1]; decide
  have hp2 : Nat.Prime (2 ^ 1 * Nat.jacobsthal 5 + 1) := by rw [h2]; decide
  have hp3 : Nat.Prime (2 ^ 1 * Nat.jacobsthal 6 + 1) := by rw [h3]; decide
  have hprod : (2 ^ 1 * Nat.jacobsthal 4 + 1) * (2 ^ 1 * Nat.jacobsthal 5 + 1) *
      (2 ^ 1 * Nat.jacobsthal 6 + 1) = 10879 := by
    rw [h1, h2, h3]
  have hnot : ¬ Nat.IsCarmichael 10879 := by
    rw [← hprod]
    exact not_isCarmichael_jacobsthal_triple (m := 1) (n := 4) le_rfl (by decide) hp1 hp2 hp3
  exact ⟨h1, h2, h3, hp1, hp2, hp3, hprod, hnot⟩

end Papers.arxiv_2610_26065
