module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuda Ye, "Classification of the Orbits of
   Three Quadratic Collatz-type Maps", arXiv:2610.10660, https://arxiv.org/abs/2610.10660.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_10660.Defs

import PaperLib.NumberTheory.Diophantine.SzalayTrinomial
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Szalay's Trinomial Equation, the Key Orbit Equation, and `2`-Adic Descent

This module formalizes Section 3 ("The exponential Diophantine equation") of Xuda Ye,
*Classification of the Orbits of Three Quadratic Collatz-type Maps* (`arXiv:2610.10660`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Szalay's Diophantine classification**: bridge lemmas re-exporting the unconditional
   classifications of $2^a + 2^b + 1 = z^2$ and $2^a - 2^b + 1 = z^2$ from
   `PaperLib.NumberTheory.Diophantine.SzalayTrinomial`.
2. **The key terminal-step equation**: completing the square (`sq_two_pow_mul_add_eq`), the three
   explicit solution identities, and complete classification (`key_equation_iff`,
   `not_exists_key_equation_plus`, `key_equation_minus_iff`) of $k(2^j k + \varepsilon) =
   2^m + \delta$ for $j, m \ge 1$, odd $k \ge 3$, and $\varepsilon, \delta \in \{1, -1\}$.
3. **Modulo-$2^N$ bijectivity and `2`-adic descent**: bijectivity of $k \mapsto 2^j k^2 + k$ on
   $\mathbb{Z}/2^N\mathbb{Z}$, existence of odd modular solutions to $k(2^j k + 1) \equiv 2^m + 1
   \pmod{2^N}$, and `2`-adic descent for $k(2^j k - 1) = 2^m - 1$ stopping at $(1, 3, 4)$ with
   $h_1 = 1$.

## Main declarations

* `Papers.arxiv_2610_10660.szalay_add_eq_sq_iff`,
  `Papers.arxiv_2610_10660.szalay_sub_eq_sq_iff`: Szalay's classification for $2^a \pm 2^b + 1
  = z^2$.
* `Papers.arxiv_2610_10660.sq_two_pow_mul_add_eq`,
  `Papers.arxiv_2610_10660.key_equation_solutions_hold`,
  `Papers.arxiv_2610_10660.key_equation_iff`,
  `Papers.arxiv_2610_10660.not_exists_key_equation_plus`,
  `Papers.arxiv_2610_10660.not_exists_key_equation_plus_int`,
  `Papers.arxiv_2610_10660.key_equation_minus_iff`,
  `Papers.arxiv_2610_10660.key_equation_minus_int_iff`: complete solution of
  $k(2^j k + \varepsilon) = 2^m + \delta$.
* `Papers.arxiv_2610_10660.two_pow_mul_sq_add_sub`,
  `Papers.arxiv_2610_10660.bijective_two_pow_mul_sq_add_zmod`,
  `Papers.arxiv_2610_10660.exists_odd_modEq_two_pow_mul_sq_add`,
  `Papers.arxiv_2610_10660.descent_step_minus`,
  `Papers.arxiv_2610_10660.descent_stops_at_one_three_four`: modular bijectivity and
  `2`-adic descent obstruction.

## Source correspondence

* `main.tex`, Section 3 (`\label{sec: equation}`, lines 256–325):
  Lemma 4, Equations (4)–(6), Lemma 5, Remark 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10660

/-! ### Szalay's Trinomial Equation (`lem: szalay`) -/

/-- Classification of positive-integer solutions to $2^a + 2^b + 1 = z^2$ with $a \ge b \ge 1$. -/
theorem szalay_add_eq_sq_iff {a b z : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a)
    (hz : 1 ≤ z) :
    2 ^ a + 2 ^ b + 1 = z ^ 2 ↔
      (∃ u : ℕ, 1 ≤ u ∧ a = 2 * u ∧ b = u + 1 ∧ z = 2 ^ u + 1) ∨
        (a = 5 ∧ b = 4 ∧ z = 7) ∨ (a = 9 ∧ b = 4 ∧ z = 23) :=
  Nat.two_pow_add_two_pow_add_one_eq_sq_iff ha hb hba hz

/-- Classification of positive-integer solutions to $2^a - 2^b + 1 = z^2$ with $a > b \ge 1$. -/
theorem szalay_sub_eq_sq_iff {a b z : ℕ} (hb : 1 ≤ b) (hba : b < a) (hz : 1 ≤ z) :
    2 ^ a - 2 ^ b + 1 = z ^ 2 ↔
      (∃ u : ℕ, 2 ≤ u ∧ a = 2 * u ∧ b = u + 1 ∧ z = 2 ^ u - 1) ∨
        (a = 5 ∧ b = 3 ∧ z = 5) ∨ (a = 7 ∧ b = 3 ∧ z = 11) ∨ (a = 15 ∧ b = 3 ∧ z = 181) :=
  Nat.two_pow_sub_two_pow_add_one_eq_sq_iff hb hba hz

/-! ### Completing the Square and Complete Solution of the Key Equation (`lem: key`) -/

/-- Completing-the-square implication transforming $k(2^j k + \varepsilon) = 2^m + \delta$
($\varepsilon \in \{1, -1\}$) into $(2^{j+1} k + \varepsilon)^2 = 2^{m+j+2} + \delta 2^{j+2} + 1$.
-/
theorem sq_two_pow_mul_add_eq {j m k : ℕ} {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + ε) = (2 : ℤ) ^ m + δ) :
    ((2 : ℤ) ^ (j + 1) * (k : ℤ) + ε) ^ 2 =
      (2 : ℤ) ^ (m + j + 2) + δ * (2 : ℤ) ^ (j + 2) + 1 :=
  (key_eq_iff_square_eq hε).mp h

/-- Verification of the three numerical solutions to $k(2^j k + \varepsilon) = 2^m + \delta$. -/
theorem key_equation_solutions_hold :
    (3 : ℤ) * (2 * 3 - 1) = (2 : ℤ) ^ 4 - 1 ∧
      (3 : ℤ) * (4 * 3 - 1) = (2 : ℤ) ^ 5 + 1 ∧
      (45 : ℤ) * (2 * 45 + 1) = (2 : ℤ) ^ 12 - 1 := by
  norm_num

/-- Complete classification of solutions to $k(2^j k + \varepsilon) = 2^m + \delta$ with
$j, m \ge 1$, odd $k \ge 3$, and $\varepsilon, \delta \in \{1, -1\}$. -/
theorem key_equation_iff {j m k : ℕ} {ε δ : ℤ} (hj : 1 ≤ j) (hm : 1 ≤ m) (hk : 3 ≤ k)
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + ε) = (2 : ℤ) ^ m + δ ↔
      (j = 1 ∧ k = 3 ∧ ε = -1 ∧ m = 4 ∧ δ = -1) ∨
        (j = 2 ∧ k = 3 ∧ ε = -1 ∧ m = 5 ∧ δ = 1) ∨
        (j = 1 ∧ k = 45 ∧ ε = 1 ∧ m = 12 ∧ δ = -1) := by
  constructor
  · intro heq
    have hsq := sq_two_pow_mul_add_eq hε heq
    set zℤ : ℤ := (2 : ℤ) ^ (j + 1) * (k : ℤ) + ε
    have h2j1 : (4 : ℤ) ≤ (2 : ℤ) ^ (j + 1) := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 2 ≤ j + 1)
      norm_num at h; exact h
    have hz_pos : 1 ≤ zℤ := by
      have hkℤ : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      rcases hε with rfl | rfl <;> nlinarith
    set z : ℕ := Int.natAbs zℤ
    have hzℤ : (z : ℤ) = zℤ := Int.natAbs_of_nonneg (by omega)
    rw [← hzℤ] at hsq
    have hclass := (Int.two_pow_add_pm_two_pow_add_one_eq_sq_iff (a := m + j + 2)
      (b := j + 2) (z := z) (by omega) (by omega) hδ).mp hsq
    rcases hclass with ⟨u, hu, ha_eq, hb_eq, hzeq⟩ | ⟨rfl, ha, hb, hz5⟩ |
        ⟨rfl, ha, hb, hz9⟩ | ⟨rfl, ha, hb, hz5⟩ | ⟨rfl, ha, hb, hz7⟩ | ⟨rfl, ha, hb, hz15⟩
    · exfalso
      have huj : u = j + 1 := by omega
      rw [huj] at hzeq
      have hdiff : (2 : ℤ) ^ (j + 1) * ((k : ℤ) - 1) = δ - ε := by
        have : (2 : ℤ) ^ (j + 1) * (k : ℤ) + ε = (2 : ℤ) ^ (j + 1) + δ := by
          linarith [hzℤ, hzeq]
        linarith
      have hbig : (8 : ℤ) ≤ (2 : ℤ) ^ (j + 1) * ((k : ℤ) - 1) := by
        have hk2 : (2 : ℤ) ≤ (k : ℤ) - 1 := by
          have hkZ : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
          linarith
        nlinarith
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> linarith
    · exfalso; have hj2 : j = 2 := by omega
      have hge : (23 : ℤ) ≤ zℤ := by
        have hkℤ : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
        dsimp only [zℤ]; rw [hj2]; rcases hε with rfl | rfl <;> norm_num <;> linarith
      omega
    · right; left
      have hj2 : j = 2 := by omega
      have hm5 : m = 5 := by omega
      have hz23 : (2 : ℤ) ^ (j + 1) * (k : ℤ) + ε = 23 := by linarith [hzℤ, hz9]
      rw [hj2] at hz23
      rcases hε with rfl | rfl
      · exfalso; omega
      · exact ⟨hj2, by omega, rfl, hm5, rfl⟩
    · exfalso; have hj1 : j = 1 := by omega
      have hge : (11 : ℤ) ≤ zℤ := by
        have hkℤ : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
        dsimp only [zℤ]; rw [hj1]; rcases hε with rfl | rfl <;> norm_num <;> linarith
      omega
    · left
      have hj1 : j = 1 := by omega
      have hm4 : m = 4 := by omega
      have hz11 : (2 : ℤ) ^ (j + 1) * (k : ℤ) + ε = 11 := by linarith [hzℤ, hz7]
      rw [hj1] at hz11
      rcases hε with rfl | rfl
      · exfalso; omega
      · exact ⟨hj1, by omega, rfl, hm4, rfl⟩
    · right; right
      have hj1 : j = 1 := by omega
      have hm12 : m = 12 := by omega
      have hz181 : (2 : ℤ) ^ (j + 1) * (k : ℤ) + ε = 181 := by linarith [hzℤ, hz15]
      rw [hj1] at hz181
      rcases hε with rfl | rfl
      · exact ⟨hj1, by omega, rfl, hm12, rfl⟩
      · exfalso; omega
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩) <;>
      norm_num

/-- Part (i) of the key-equation classification (in `ℤ`): `k * (2 ^ j * k + 1) = 2 ^ m + 1` has
no solution with `j, m ≥ 1` and `k ≥ 3`. -/
theorem not_exists_key_equation_plus_int {j m k : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) (hk : 3 ≤ k)
    (heq : (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + 1) = (2 : ℤ) ^ m + 1) : False := by
  rcases (key_equation_iff hj hm hk (Or.inl rfl) (Or.inl rfl)).mp heq with
    ⟨_, _, he1, _⟩ | ⟨_, _, he1, _⟩ | ⟨_, _, _, _, hd1⟩
  · norm_num at he1
  · norm_num at he1
  · norm_num at hd1

/-- Part (i) of the key-equation classification (in `ℕ`): `k * (2 ^ j * k + 1) = 2 ^ m + 1` has
no solution with `j, m ≥ 1` and `k ≥ 3`. -/
theorem not_exists_key_equation_plus {j m k : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) (hk : 3 ≤ k)
    (heq : k * (2 ^ j * k + 1) = 2 ^ m + 1) : False :=
  not_exists_key_equation_plus_int hj hm hk (by exact_mod_cast heq)

/-- Part (ii) of the key-equation classification (in `ℤ`): the unique solution to
`k * (2 ^ j * k - 1) = 2 ^ m - 1` (`j, m ≥ 1`, `k ≥ 3`) is `(j, k, m) = (1, 3, 4)`. -/
theorem key_equation_minus_int_iff {j m k : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) (hk : 3 ≤ k) :
    (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + (-1)) = (2 : ℤ) ^ m + (-1) ↔
      j = 1 ∧ k = 3 ∧ m = 4 := by
  rw [key_equation_iff hj hm hk (Or.inr rfl) (Or.inr rfl)]
  constructor
  · rintro (⟨rfl, rfl, _, rfl, _⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h, _⟩)
    · exact ⟨rfl, rfl, rfl⟩
    · norm_num at h
    · norm_num at h
  · rintro ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Part (ii) of the key-equation classification (in `ℕ`): the unique solution to
`k * (2 ^ j * k - 1) = 2 ^ m - 1` (`j, m ≥ 1`, `k ≥ 3`) is `(j, k, m) = (1, 3, 4)`. -/
theorem key_equation_minus_iff {j m k : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) (hk : 3 ≤ k) :
    k * (2 ^ j * k - 1) = 2 ^ m - 1 ↔ j = 1 ∧ k = 3 ∧ m = 4 := by
  have hk0 : 1 ≤ 2 ^ j * k := Nat.mul_pos (Nat.two_pow_pos (w := j)) (by omega)
  have hm0 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hZ : k * (2 ^ j * k - 1) = 2 ^ m - 1 ↔
      (k : ℤ) * ((2 : ℤ) ^ j * (k : ℤ) + (-1)) = (2 : ℤ) ^ m + (-1) := by
    constructor <;> intro h
    · have hc : ((k * (2 ^ j * k - 1) : ℕ) : ℤ) = ((2 ^ m - 1 : ℕ) : ℤ) := by exact_mod_cast h
      rw [Nat.cast_mul, Nat.cast_sub hk0, Nat.cast_sub hm0] at hc
      push_cast at hc; linarith
    · exact_mod_cast (by
        rw [Nat.cast_mul, Nat.cast_sub hk0, Nat.cast_sub hm0]
        push_cast; linarith : ((k * (2 ^ j * k - 1) : ℕ) : ℤ) = ((2 ^ m - 1 : ℕ) : ℤ))
  rw [hZ]
  exact key_equation_minus_int_iff hj hm hk

/-! ### Modulo-`2^N` Bijectivity and `2`-Adic Descent (`rem: descent`) -/

/-- Algebraic factorization `(2 ^ j * k ^ 2 + k) - (2 ^ j * k' ^ 2 + k') =
(k - k') * (2 ^ j * (k + k') + 1)`. -/
theorem two_pow_mul_sq_add_sub (j : ℕ) (k k' : ℤ) :
    ((2 : ℤ) ^ j * k ^ 2 + k) - ((2 : ℤ) ^ j * k' ^ 2 + k') =
      (k - k') * ((2 : ℤ) ^ j * (k + k') + 1) := by
  ring

private lemma isUnit_two_pow_mul_add_one_zmod {N j : ℕ} (hj : 1 ≤ j) (x : ZMod (2 ^ N)) :
    IsUnit ((2 : ZMod (2 ^ N)) ^ j * x + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsub : Subsingleton (ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    rw [Subsingleton.elim ((2 : ZMod (2 ^ 0)) ^ j * x + 1) 1]
    exact isUnit_one
  · have h2dvd : 2 ∣ 2 ^ N := dvd_pow_self 2 hN.ne'
    have h2j : (2 : ZMod (2 ^ N)) ^ j = 2 * (2 : ZMod (2 ^ N)) ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    have hodd : ¬ (2 ∣ ((2 : ZMod (2 ^ N)) ^ j * x + 1).val) := by
      intro hd
      have hcast : (((2 : ZMod (2 ^ N)) ^ j * x + 1).val : ZMod (2 ^ N)) =
          (2 : ZMod (2 ^ N)) ^ j * x + 1 := ZMod.natCast_zmod_val _
      have hzero : ZMod.castHom h2dvd (ZMod 2) ((2 : ZMod (2 ^ N)) ^ j * x + 1) = 0 := by
        rw [← hcast, map_natCast, ZMod.natCast_eq_zero_iff]; exact hd
      rw [map_add, map_mul, h2j, map_mul, map_ofNat, (by decide : (2 : ZMod 2) = 0),
        zero_mul, zero_mul, zero_add, map_one] at hzero
      exact one_ne_zero hzero
    rw [← ZMod.natCast_zmod_val ((2 : ZMod (2 ^ N)) ^ j * x + 1), ZMod.isUnit_iff_coprime]
    have hodd' : Odd ((2 : ZMod (2 ^ N)) ^ j * x + 1).val := by
      rw [Nat.odd_iff]; omega
    exact (Nat.coprime_two_right.mpr hodd').pow_right _

/-- For fixed `j ≥ 1` and `N : ℕ`, the polynomial map `k ↦ 2 ^ j * k ^ 2 + k` is bijective on
`ZMod (2 ^ N)`. -/
theorem bijective_two_pow_mul_sq_add_zmod {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    Function.Bijective (fun k : ZMod (2 ^ N) ↦ (2 : ZMod (2 ^ N)) ^ j * k ^ 2 + k) := by
  have : NeZero (2 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  refine Finite.injective_iff_bijective.mp fun k k' hkk' ↦ ?_
  have hdiff : (k - k') * ((2 : ZMod (2 ^ N)) ^ j * (k + k') + 1) = 0 := by
    have h0 : ((2 : ZMod (2 ^ N)) ^ j * k ^ 2 + k) -
        ((2 : ZMod (2 ^ N)) ^ j * k' ^ 2 + k') = 0 := sub_eq_zero.mpr hkk'
    linear_combination h0
  exact sub_eq_zero.mp ((isUnit_two_pow_mul_add_one_zmod hj (k + k')).mul_left_eq_zero.mp hdiff)

/-- For every `j ≥ 1`, `m ≥ 1`, and `N : ℕ`, the congruence
`k * (2 ^ j * k + 1) ≡ 2 ^ m + 1 [MOD 2 ^ N]` has an odd solution `k : ℕ`. -/
theorem exists_odd_modEq_two_pow_mul_sq_add {j m : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) (N : ℕ) :
    ∃ k : ℕ, Odd k ∧ k * (2 ^ j * k + 1) ≡ 2 ^ m + 1 [MOD 2 ^ N] := by
  rcases (bijective_two_pow_mul_sq_add_zmod hj (max N 1)).2
      (((2 ^ m + 1 : ℕ) : ZMod (2 ^ (max N 1)))) with
    ⟨x, hx⟩
  set k := x.val
  have hk_mod : k * (2 ^ j * k + 1) ≡ 2 ^ m + 1 [MOD 2 ^ (max N 1)] := by
    rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
    have hxk : (k : ZMod (2 ^ max N 1)) = x := ZMod.natCast_zmod_val x
    calc ((k * (2 ^ j * k + 1) : ℕ) : ZMod (2 ^ max N 1))
        = (k : ZMod (2 ^ max N 1)) * ((2 : ZMod (2 ^ max N 1)) ^ j *
            (k : ZMod (2 ^ max N 1)) + 1) := by push_cast; rfl
      _ = (2 : ZMod (2 ^ max N 1)) ^ j * x ^ 2 + x := by rw [hxk]; ring
      _ = ((2 ^ m + 1 : ℕ) : ZMod (2 ^ max N 1)) := hx
  have hk_odd : Odd k := by
    have h2 : k * (2 ^ j * k + 1) ≡ 2 ^ m + 1 [MOD 2] :=
      hk_mod.of_dvd (pow_dvd_pow 2 (le_max_right N 1))
    have hpow2 : (2 ^ m + 1) % 2 = 1 := by
      rw [show m = (m - 1) + 1 by omega, pow_succ']; omega
    have hodd_prod : k * (2 ^ j * k + 1) % 2 = 1 := Eq.trans h2 hpow2
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | hko
    · exfalso; rw [ht, show (t + t) * (2 ^ j * (t + t) + 1) =
        2 * (t * (2 ^ j * (t + t) + 1)) by ring] at hodd_prod
      omega
    · exact hko
  exact ⟨k, hk_odd, hk_mod.of_dvd (pow_dvd_pow 2 (le_max_left N 1))⟩

/-- One step of the `2`-adic descent for `k * (2 ^ j * k - 1) = 2 ^ m - 1` with `j, m ≥ 1` and
odd `k ≥ 3`: writing `k - 1 = 2 ^ α₁ * h₁` with `Odd h₁` forces `j < m`, `α₁ = j`,
`k ^ 2 - h₁ = 2 ^ (m - j)`, and `2 ^ (2 * j) * h₁ ^ 2 + 2 ^ (j + 1) * h₁ + 1 - h₁ = 2 ^ (m - j)`.
-/
theorem descent_step_minus {j m k α₁ h₁ : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) (hk : 3 ≤ k)
    (hk_odd : Odd k) (hh₁_odd : Odd h₁) (hdesc : k - 1 = 2 ^ α₁ * h₁)
    (heq : k * (2 ^ j * k - 1) = 2 ^ m - 1) :
    j < m ∧ α₁ = j ∧ k = 2 ^ j * h₁ + 1 ∧ h₁ ≤ k ^ 2 ∧
      k ^ 2 - h₁ = 2 ^ (m - j) ∧
      2 ^ (m - j) + h₁ = 2 ^ (2 * j) * h₁ ^ 2 + 2 ^ (j + 1) * h₁ + 1 := by
  have hk_mul : 1 ≤ 2 ^ j * k := Nat.mul_pos (Nat.two_pow_pos (w := j)) (by omega)
  have h2m : 2 ≤ 2 ^ m := Nat.le_self_pow (Nat.ne_of_gt hm) 2
  have hm1 : 1 ≤ 2 ^ m := by omega
  have heqZ : (2 : ℤ) ^ j * (k : ℤ) ^ 2 - (k : ℤ) + 1 = (2 : ℤ) ^ m := by
    have hnat : ((k * (2 ^ j * k - 1) : ℕ) : ℤ) = ((2 ^ m - 1 : ℕ) : ℤ) := by exact_mod_cast heq
    rw [Nat.cast_mul, Nat.cast_sub hk_mul, Nat.cast_sub hm1] at hnat
    push_cast at hnat; linarith
  have hk_le_k2 : (k : ℤ) - 1 < (2 : ℤ) ^ j * (k : ℤ) ^ 2 := by
    have hkZ : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have h2jZ : (2 : ℤ) ≤ (2 : ℤ) ^ j := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hj
    nlinarith
  have hjm : j < m := by
    have h2j_lt : (2 : ℤ) ^ j < (2 : ℤ) ^ m := by
      have hkZ : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ j := by positivity
      nlinarith
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by exact_mod_cast h2j_lt)
  have hh₁_pos : 1 ≤ h₁ := by rcases hh₁_odd with ⟨t, rfl⟩; omega
  have h2α_eq : (2 : ℤ) ^ α₁ * (h₁ : ℤ) = (k : ℤ) - 1 := by
    have hnat : ((k - 1 : ℕ) : ℤ) = ((2 ^ α₁ * h₁ : ℕ) : ℤ) := by exact_mod_cast hdesc
    rw [Nat.cast_sub (by omega : 1 ≤ k)] at hnat; push_cast at hnat; linarith
  have hval_eq : (2 : ℤ) ^ j * (k : ℤ) ^ 2 - (2 : ℤ) ^ α₁ * (h₁ : ℤ) = (2 : ℤ) ^ m := by linarith
  have hk2_odd : Odd ((k : ℤ) ^ 2) := by
    rcases hk_odd with ⟨tk, rfl⟩
    exact ⟨2 * tk ^ 2 + 2 * tk, by push_cast; ring⟩
  have hh₁Z_odd : Odd (h₁ : ℤ) := by
    rcases hh₁_odd with ⟨th, rfl⟩; exact ⟨th, by push_cast; ring⟩
  have hα_le_j : α₁ ≤ j := by
    by_contra hlt
    have hgt : j + 1 ≤ α₁ := by omega
    have hd_m : (2 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ m := pow_dvd_pow 2 hjm
    have hd_α : (2 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ α₁ * (h₁ : ℤ) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 hgt) _
    have hd_jk : (2 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ j * (k : ℤ) ^ 2 := by
      have h := dvd_add hd_m hd_α
      rwa [show (2 : ℤ) ^ m + (2 : ℤ) ^ α₁ * (h₁ : ℤ) =
        (2 : ℤ) ^ j * (k : ℤ) ^ 2 by linarith] at h
    have hd_k2 : (2 : ℤ) ∣ (k : ℤ) ^ 2 := by
      rcases hd_jk with ⟨c, hc⟩
      have hc2 : (2 : ℤ) ^ j * (k : ℤ) ^ 2 = (2 : ℤ) ^ j * (2 * c) := by
        rw [hc, pow_succ]; ring
      exact ⟨c, mul_left_cancel₀ (by positivity : (2 : ℤ) ^ j ≠ 0) hc2⟩
    exact (Int.not_even_iff_odd.mpr hk2_odd) (even_iff_two_dvd.mpr hd_k2)
  have hj_le_α : j ≤ α₁ := by
    by_contra hlt
    have hgt : α₁ + 1 ≤ j := by omega
    have hd_m : (2 : ℤ) ^ (α₁ + 1) ∣ (2 : ℤ) ^ m := pow_dvd_pow 2 (by omega)
    have hd_jk : (2 : ℤ) ^ (α₁ + 1) ∣ (2 : ℤ) ^ j * (k : ℤ) ^ 2 :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 hgt) _
    have hd_αh : (2 : ℤ) ^ (α₁ + 1) ∣ (2 : ℤ) ^ α₁ * (h₁ : ℤ) := by
      have h := dvd_sub hd_jk hd_m
      rwa [show (2 : ℤ) ^ j * (k : ℤ) ^ 2 - (2 : ℤ) ^ m = (2 : ℤ) ^ α₁ * (h₁ : ℤ) by linarith]
        at h
    have hd_h1 : (2 : ℤ) ∣ (h₁ : ℤ) := by
      rcases hd_αh with ⟨c, hc⟩
      have hc2 : (2 : ℤ) ^ α₁ * (h₁ : ℤ) = (2 : ℤ) ^ α₁ * (2 * c) := by
        rw [hc, pow_succ]; ring
      exact ⟨c, mul_left_cancel₀ (by positivity : (2 : ℤ) ^ α₁ ≠ 0) hc2⟩
    exact (Int.not_even_iff_odd.mpr hh₁Z_odd) (even_iff_two_dvd.mpr hd_h1)
  have hαj : α₁ = j := by omega
  have hkeq : k = 2 ^ j * h₁ + 1 := by rw [← hαj]; omega
  have hk2_h1 : (k : ℤ) ^ 2 - (h₁ : ℤ) = (2 : ℤ) ^ (m - j) := by
    have hsplit : (2 : ℤ) ^ m = (2 : ℤ) ^ j * (2 : ℤ) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjm.le]
    rw [hαj, hsplit] at hval_eq
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ j ≠ 0) (by linarith)
  have hleN : h₁ ≤ k ^ 2 := by
    exact_mod_cast (by linarith [(by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (m - j))] :
      (h₁ : ℤ) ≤ (k : ℤ) ^ 2)
  have hsubN : k ^ 2 - h₁ = 2 ^ (m - j) := by
    exact_mod_cast (by rw [Nat.cast_sub hleN]; push_cast; exact hk2_h1 :
      ((k ^ 2 - h₁ : ℕ) : ℤ) = ((2 ^ (m - j) : ℕ) : ℤ))
  have hexpZ : ((2 ^ (m - j) + h₁ : ℕ) : ℤ) =
      ((2 ^ (2 * j) * h₁ ^ 2 + 2 ^ (j + 1) * h₁ + 1 : ℕ) : ℤ) := by
    have hkeqZ : (k : ℤ) = (2 : ℤ) ^ j * (h₁ : ℤ) + 1 := by exact_mod_cast hkeq
    have hk2sq :
        (k : ℤ) ^ 2 = (2 : ℤ) ^ (2 * j) * (h₁ : ℤ) ^ 2 + (2 : ℤ) ^ (j + 1) * (h₁ : ℤ) + 1 := by
      rw [hkeqZ, mul_comm 2 j, pow_mul, pow_succ']; ring
    push_cast; linarith
  exact ⟨hjm, hαj, hkeq, hleN, hsubN, by exact_mod_cast hexpZ⟩

/-- At the unique solution `(j, k, m) = (1, 3, 4)` of `k * (2 ^ j * k - 1) = 2 ^ m - 1`, the
first `2`-adic descent parameter satisfies `h₁ = 1`, so `h₁ - 1 = 0` and the descent stops. -/
theorem descent_stops_at_one_three_four :
    3 * (2 ^ 1 * 3 - 1) = 2 ^ 4 - 1 ∧ 3 - 1 = 2 ^ 1 * 1 ∧ 1 - 1 = 0 := by
  decide

end Papers.arxiv_2610_10660
