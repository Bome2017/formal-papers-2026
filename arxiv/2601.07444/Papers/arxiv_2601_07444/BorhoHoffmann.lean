module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Chen, Haolun Tang, Jingyi Zhan,
   "Formalization of Amicable Numbers Theory", arXiv:2601.07444,
   https://arxiv.org/abs/2601.07444. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07444.Defs
import Papers.arxiv_2601_07444.PrimalityCert
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Borho--Hoffmann Breeding Method

This module formalizes the Borho--Hoffmann breeding method (`\label{thm:borho}`,
`main.tex:178--188`, Section 3.7.6 `main.tex:542--603`) from *Formalization of Amicable Numbers
Theory* (`arXiv:2601.07444`).

## Formalization Notes on `\label{thm:borho}`

The literal source statement (`main.tex:178--188, 548--578`) requires `IsAmicablePair (a * u) a`
and sets `t = σ(u)`. Because no two amicable numbers can divide one another
(`not_isAmicablePair_mul_right`), the literal hypothesis `BorhoHoffmannLiteralHypothesis` is
uninhabited for all `a, u, n : ℕ` (`not_borhoHoffmannLiteralHypothesis`).

Following Borho and Hoffmann (1986), a genuine *breeder* is a pair `(a * u, a)` with an auxiliary
positive integer `x` satisfying `σ(a * u) = a * (u + x) = σ(a) * (x + 1)` (`IsBreederPair`), with
parameter `t = u + x + 1` (which equals `u + σ(u)` whenever `a.Coprime u`, rather than `σ(u)`).
Under this repaired hypothesis (`BorhoHoffmannHypothesis`), we prove the full breeding theorem
(`borho_hoffmann_rule`) and verify a concrete non-degenerate witness at `(a, u, x, n) =
(4, 55, 71, 2)` arising from the Pythagorean pair `(220, 284) = (4 * 55, 4 * 71)`, producing the
13-digit amicable pair `(3204978428740, 4195612705532)`.

## Main definitions

* `Papers.arxiv_2601_07444.BorhoHoffmannLiteralHypothesis`: literal hypothesis from
  `main.tex:563--569` (proved uninhabited).
* `Papers.arxiv_2601_07444.IsBreederPair`: genuine Borho--Hoffmann breeder condition.
* `Papers.arxiv_2601_07444.tBorho`, `p1Borho`, `p2Borho`, `mBorho`, `nBorho`: repaired
  Borho--Hoffmann parameters and generated pair members.
* `Papers.arxiv_2601_07444.BorhoHoffmannHypothesis`: repaired breeding hypothesis.

## Main results

* `Papers.arxiv_2601_07444.not_borhoHoffmannLiteralHypothesis`: literal hypothesis is empty.
* `Papers.arxiv_2601_07444.borho_hoffmann_rule`: repaired Borho--Hoffmann breeding theorem.
* `Papers.arxiv_2601_07444.borhoHoffmannHypothesis_4_55_71_2`: unconditional non-degenerate
  joint-hypothesis witness.
* `Papers.arxiv_2601_07444.isAmicablePair_borho_4_55_71_2`: concrete bred amicable pair
  `(3204978428740, 4195612705532)`.
-/

public section

namespace Papers.arxiv_2601_07444

open Finset

/-! ### Literal Source Hypothesis and Impossibility Proof -/

/-- Literal `t_borho` definition from `main.tex:549`, equal to `σ(u)`. -/
def tBorhoLiteral (u : ℕ) : ℕ :=
  u + ((∑ d ∈ u.divisors, d) - u)

/-- Literal `M_borho_bh` definition from `main.tex:551--553`. -/
def mBorhoLiteral (a u n : ℕ) : ℕ :=
  let t := tBorhoLiteral u
  a * u * t ^ n * (t ^ n * (u + 1) - 1)

/-- Literal `N_borho_bh` definition from `main.tex:555--557`. -/
def nBorhoLiteral (a u n : ℕ) : ℕ :=
  let t := tBorhoLiteral u
  a * t ^ n * (t ^ n * (u + 1) * (t - u) - 1)

/-- Literal `BorhoHoffmannHypothesis` from `main.tex:178--188, 563--569`. -/
def BorhoHoffmannLiteralHypothesis (a u n : ℕ) : Prop :=
  let t := tBorhoLiteral u
  let p₁ := t ^ n * (u + 1) - 1
  let p₂ := t ^ n * (u + 1) * (t - u) - 1
  IsAmicablePair (a * u) a ∧ t.Prime ∧ p₁.Prime ∧ p₂.Prime ∧
    (a * u).Coprime t ∧ (a * u).Coprime p₁ ∧ a.Coprime p₂

/-- The literal hypothesis `BorhoHoffmannLiteralHypothesis a u n` from `main.tex:178--188, 563--569`
is uninhabited for every `a, u, n : ℕ`, because `IsAmicablePair (a * u) a` never holds. -/
theorem not_borhoHoffmannLiteralHypothesis (a u n : ℕ) :
    ¬ BorhoHoffmannLiteralHypothesis a u n :=
  fun h ↦ not_isAmicablePair_mul_right a u h.1

/-! ### Genuine Borho--Hoffmann Breeder Definitions and Rules -/

/-- A Borho--Hoffmann *breeder* `(a, u, x)` consists of positive integers with `1 < u` satisfying
`σ(a * u) = a * (u + x) = σ(a) * (x + 1)` (Borho--Hoffmann 1986).

When `x` is prime and `a.Coprime x`, `(a * u, a * x)` is an amicable pair. -/
def IsBreederPair (a u x : ℕ) : Prop :=
  0 < a ∧ 1 < u ∧ 0 < x ∧
  (∑ d ∈ (a * u).divisors, d) = a * (u + x) ∧
  (∑ d ∈ a.divisors, d) * (x + 1) = a * (u + x)

/-- Every amicable pair `(a * u, a * x)` with `1 < u`, `x` prime, and `a.Coprime x` yields a
Borho--Hoffmann breeder `IsBreederPair a u x`. -/
theorem IsBreederPair.of_isAmicablePair_prime {a u x : ℕ}
    (h : IsAmicablePair (a * u) (a * x)) (hu : 1 < u) (hx : x.Prime) (hax : a.Coprime x) :
    IsBreederPair a u x := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.ne_zero_left
  have hsig := (isAmicablePair_iff_sum_divisors h.ne_zero_left h.ne_zero_right h.ne).mp h
  have hau : ∑ d ∈ (a * u).divisors, d = a * (u + x) := by
    rw [hsig.1, ← mul_add]
  have hax_sig : (∑ d ∈ a.divisors, d) * (x + 1) = a * (u + x) := by
    have h1 := hsig.2
    rw [sum_divisors_mul_of_coprime hax, sum_divisors_prime hx, ← mul_add] at h1
    exact h1
  exact ⟨Nat.pos_of_ne_zero ha0, hu, hx.pos, hau, hax_sig⟩

/-- Conversely, a breeder `(a, u, x)` with `x` prime, `a.Coprime x`, and `u ≠ x` produces the
amicable pair `(a * u, a * x)`. -/
theorem IsBreederPair.isAmicablePair_of_prime {a u x : ℕ}
    (h : IsBreederPair a u x) (hx : x.Prime) (hax : a.Coprime x) (hux : u ≠ x) :
    IsAmicablePair (a * u) (a * x) := by
  obtain ⟨ha, hu, _, hau, hsig⟩ := h
  have hau0 : a * u ≠ 0 := mul_ne_zero (Nat.ne_of_gt ha) (by omega)
  have hax0 : a * x ≠ 0 := mul_ne_zero (Nat.ne_of_gt ha) hx.ne_zero
  have hne : a * u ≠ a * x := fun heq ↦ hux (Nat.eq_of_mul_eq_mul_left ha heq)
  rw [isAmicablePair_iff_sum_divisors hau0 hax0 hne]
  refine ⟨by rw [hau, mul_add], ?_⟩
  rw [sum_divisors_mul_of_coprime hax, sum_divisors_prime hx, hsig, mul_add]

/-- When `a` and `u` are coprime, a breeder `(a, u, x)` satisfies `x + 1 = σ(u)`. -/
theorem IsBreederPair.x_add_one_eq_sum_divisors {a u x : ℕ}
    (h : IsBreederPair a u x) (hau : a.Coprime u) :
    x + 1 = ∑ d ∈ u.divisors, d := by
  obtain ⟨ha, _, _, hsig_au, hsig_a⟩ := h
  rw [sum_divisors_mul_of_coprime hau] at hsig_au
  have hsa_pos : 0 < ∑ d ∈ a.divisors, d := by
    have h1 : 1 ∈ a.divisors := Nat.one_mem_divisors.mpr (Nat.ne_of_gt ha)
    exact Finset.sum_pos' (fun d hd ↦ Nat.zero_le d) ⟨1, h1, by decide⟩
  exact Nat.eq_of_mul_eq_mul_left hsa_pos (hsig_a.trans hsig_au.symm)

/-- Borho--Hoffmann parameter `t = u + x + 1` (equal to `u + σ(u)` when `a.Coprime u`). -/
def tBorho (u x : ℕ) : ℕ :=
  u + x + 1

/-- First bred prime candidate `p₁ = t ^ n * (u + 1) - 1`. -/
def p1Borho (u x n : ℕ) : ℕ :=
  (tBorho u x) ^ n * (u + 1) - 1

/-- Second bred prime candidate `p₂ = t ^ n * (u + 1) * (t - u) - 1`. -/
def p2Borho (u x n : ℕ) : ℕ :=
  (tBorho u x) ^ n * (u + 1) * (tBorho u x - u) - 1

/-- First member `M = a * u * t ^ n * p₁` of a Borho--Hoffmann bred pair. -/
def mBorho (a u x n : ℕ) : ℕ :=
  a * u * (tBorho u x) ^ n * p1Borho u x n

/-- Second member `N = a * t ^ n * p₂` of a Borho--Hoffmann bred pair. -/
def nBorho (a u x n : ℕ) : ℕ :=
  a * (tBorho u x) ^ n * p2Borho u x n

/-- Repaired Borho--Hoffmann breeding hypothesis: `(a, u, x)` is a genuine breeder, `t`, `p₁`,
and `p₂` are prime, and the required coprimality conditions hold. -/
def BorhoHoffmannHypothesis (a u x n : ℕ) : Prop :=
  IsBreederPair a u x ∧
  (tBorho u x).Prime ∧
  (p1Borho u x n).Prime ∧
  (p2Borho u x n).Prime ∧
  (a * u).Coprime (tBorho u x) ∧
  (a * u).Coprime (p1Borho u x n) ∧
  a.Coprime (p2Borho u x n)

/-- For coprime breeders `a.Coprime u`, `tBorho u x = u + σ(u)`. -/
theorem tBorho_eq_add_sum_divisors {a u x : ℕ}
    (h : IsBreederPair a u x) (hau : a.Coprime u) :
    tBorho u x = u + ∑ d ∈ u.divisors, d := by
  unfold tBorho
  rw [← h.x_add_one_eq_sum_divisors hau, add_assoc]

/-! ### Proof of the Repaired Borho--Hoffmann Breeding Theorem -/

private lemma coprime_mul_sub_one {k m : ℕ} (h : 1 ≤ k * m) : k.Coprime (k * m - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := k.gcd (k * m - 1)
  have hd1 : d ∣ k := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ k * m - 1 := Nat.gcd_dvd_right _ _
  have hd3 : d ∣ k * m := dvd_mul_of_dvd_left hd1 m
  have hd4 : d ∣ k * m - (k * m - 1) := Nat.dvd_sub hd3 hd2
  rw [Nat.sub_sub_self h] at hd4
  exact Nat.eq_one_of_dvd_one hd4

private lemma p1Borho_base_ge_one (u x n : ℕ) : 1 ≤ (tBorho u x) ^ n * (u + 1) :=
  Nat.mul_pos (Nat.pow_pos (by unfold tBorho; omega)) (Nat.succ_pos u)

private lemma p2Borho_base_ge_one (u x n : ℕ) :
    1 ≤ (tBorho u x) ^ n * (u + 1) * (tBorho u x - u) :=
  Nat.mul_pos (p1Borho_base_ge_one u x n) (by unfold tBorho; omega)

/-- Coprimality of `t ^ n` and `p₁ = t ^ n * (u + 1) - 1`. -/
theorem coprime_tBorho_pow_p1Borho (u x n : ℕ) :
    ((tBorho u x) ^ n).Coprime (p1Borho u x n) :=
  coprime_mul_sub_one (p1Borho_base_ge_one u x n)

/-- Coprimality of `t ^ n` and `p₂ = t ^ n * (u + 1) * (t - u) - 1`. -/
theorem coprime_tBorho_pow_p2Borho (u x n : ℕ) :
    ((tBorho u x) ^ n).Coprime (p2Borho u x n) := by
  unfold p2Borho
  rw [mul_assoc]
  exact coprime_mul_sub_one (by rw [← mul_assoc]; exact p2Borho_base_ge_one u x n)

/-- Multiplicative formula for `σ(mBorho a u x n)`. -/
theorem sigma_mBorho {a u x n : ℕ} (hyp : BorhoHoffmannHypothesis a u x n) :
    ∑ d ∈ (mBorho a u x n).divisors, d =
      (∑ d ∈ (a * u).divisors, d) *
      (∑ d ∈ ((tBorho u x) ^ n).divisors, d) *
      (p1Borho u x n + 1) := by
  obtain ⟨_, _, hp1, _, hau_t, hau_p1, _⟩ := hyp
  have hau_tn : (a * u).Coprime ((tBorho u x) ^ n) := hau_t.pow_right n
  have htn_p1 : ((tBorho u x) ^ n).Coprime (p1Borho u x n) := coprime_tBorho_pow_p1Borho u x n
  have hleft : (a * u * (tBorho u x) ^ n).Coprime (p1Borho u x n) := hau_p1.mul_left htn_p1
  unfold mBorho
  rw [sum_divisors_mul_of_coprime hleft, sum_divisors_mul_of_coprime hau_tn,
    sum_divisors_prime hp1]

/-- Multiplicative formula for `σ(nBorho a u x n)`. -/
theorem sigma_nBorho {a u x n : ℕ} (hyp : BorhoHoffmannHypothesis a u x n) :
    ∑ d ∈ (nBorho a u x n).divisors, d =
      (∑ d ∈ a.divisors, d) *
      (∑ d ∈ ((tBorho u x) ^ n).divisors, d) *
      (p2Borho u x n + 1) := by
  obtain ⟨_, _, _, hp2, hau_t, _, ha_p2⟩ := hyp
  have ha_t : a.Coprime (tBorho u x) := hau_t.coprime_mul_right
  have ha_tn : a.Coprime ((tBorho u x) ^ n) := ha_t.pow_right n
  have htn_p2 : ((tBorho u x) ^ n).Coprime (p2Borho u x n) := coprime_tBorho_pow_p2Borho u x n
  have hleft : (a * (tBorho u x) ^ n).Coprime (p2Borho u x n) := ha_p2.mul_left htn_p2
  unfold nBorho
  rw [sum_divisors_mul_of_coprime hleft, sum_divisors_mul_of_coprime ha_tn,
    sum_divisors_prime hp2]

/-- Equality of divisor sums `σ(mBorho a u x n) = σ(nBorho a u x n)`. -/
theorem sigma_mBorho_eq_sigma_nBorho {a u x n : ℕ} (hyp : BorhoHoffmannHypothesis a u x n) :
    ∑ d ∈ (mBorho a u x n).divisors, d = ∑ d ∈ (nBorho a u x n).divisors, d := by
  rw [sigma_mBorho hyp, sigma_nBorho hyp]
  obtain ⟨⟨_, _, _, hsig_au, hsig_a⟩, _, _, _, _, _, _⟩ := hyp
  have hp1 : p1Borho u x n + 1 = (tBorho u x) ^ n * (u + 1) := by
    unfold p1Borho; exact Nat.sub_add_cancel (p1Borho_base_ge_one u x n)
  have hp2 : p2Borho u x n + 1 = (tBorho u x) ^ n * (u + 1) * (x + 1) := by
    unfold p2Borho
    rw [Nat.sub_add_cancel (p2Borho_base_ge_one u x n)]
    have htu : tBorho u x - u = x + 1 := by unfold tBorho; omega
    rw [htu]
  rw [hsig_au, ← hsig_a, hp1, hp2]
  ring

/-- Core polynomial verification `σ(mBorho a u x n) = mBorho a u x n + nBorho a u x n` via
multiplication by `t - 1`, `zify`, and `ring` (`main.tex:599, 647`). -/
theorem sigma_mBorho_eq_add {a u x n : ℕ} (hyp : BorhoHoffmannHypothesis a u x n) :
    ∑ d ∈ (mBorho a u x n).divisors, d = mBorho a u x n + nBorho a u x n := by
  have ⟨⟨_, _, _, hsig_au, _⟩, ht, _, _, _, _, _⟩ := hyp
  have ht1_pos : 0 < tBorho u x - 1 := by have := ht.two_le; omega
  apply Nat.eq_of_mul_eq_mul_left ht1_pos
  rw [sigma_mBorho hyp, hsig_au]
  have hgeom := sub_one_mul_sum_divisors_prime_pow ht n
  have hmul :
      (tBorho u x - 1) *
        (a * (u + x) * (∑ d ∈ ((tBorho u x) ^ n).divisors, d) * (p1Borho u x n + 1)) =
      a * (u + x) * ((tBorho u x - 1) * ∑ d ∈ ((tBorho u x) ^ n).divisors, d) *
        (p1Borho u x n + 1) := by
    ring
  rw [hmul, hgeom]
  unfold mBorho nBorho p1Borho p2Borho
  have h1 := p1Borho_base_ge_one u x n
  have h2 := p2Borho_base_ge_one u x n
  have h3 : 1 ≤ tBorho u x := ht.one_le
  have h4 : 1 ≤ (tBorho u x) ^ (n + 1) := Nat.one_le_pow _ _ ht.pos
  have h5 : u ≤ tBorho u x := by unfold tBorho; omega
  have ht_def : (tBorho u x : ℤ) = (u : ℤ) + (x : ℤ) + 1 := by
    unfold tBorho; push_cast; ring
  have hpow : ((tBorho u x : ℤ)) ^ (n + 1) = (tBorho u x : ℤ) ^ n * (tBorho u x : ℤ) :=
    pow_succ _ n
  zify [h1, h2, h3, h4, h5]
  rw [hpow, ht_def]
  ring

/-- Any `BorhoHoffmannHypothesis a u x n` automatically forces `0 < n` (since at `n = 0`,
`p₁ = u` cannot be coprime to `a * u` when `1 < u`). -/
theorem BorhoHoffmannHypothesis.pos_n {a u x n : ℕ} (hyp : BorhoHoffmannHypothesis a u x n) :
    0 < n := by
  obtain ⟨⟨_, hu, _, _, _⟩, _, _, _, _, hau_p1, _⟩ := hyp
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  have hp1_eq : p1Borho u x 0 = u := by unfold p1Borho; simp
  rw [hp1_eq] at hau_p1
  have hu_cop : u.Coprime u := hau_p1.coprime_mul_left
  rw [Nat.coprime_self] at hu_cop
  omega

/-- Repaired Borho--Hoffmann breeding theorem (`\label{thm:borho}`, `main.tex:178--188, 574`):
from any genuine breeder `(a, u, x)` and `n : ℕ` satisfying `BorhoHoffmannHypothesis a u x n`
(which automatically forces `0 < n`), `(mBorho a u x n, nBorho a u x n)` is an amicable pair. -/
theorem borho_hoffmann_rule (a u x n : ℕ)
    (hyp : BorhoHoffmannHypothesis a u x n) :
    IsAmicablePair (mBorho a u x n) (nBorho a u x n) := by
  have ⟨⟨ha, hu, _, _, _⟩, ht, hp1, hp2, _, _, _⟩ := hyp
  have htn0 : (tBorho u x) ^ n ≠ 0 := pow_ne_zero n ht.ne_zero
  have hm0 : mBorho a u x n ≠ 0 := by
    unfold mBorho
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.ne_of_gt ha) (by omega)) htn0) hp1.ne_zero
  have hn0 : nBorho a u x n ≠ 0 := by
    unfold nBorho
    exact mul_ne_zero (mul_ne_zero (Nat.ne_of_gt ha) htn0) hp2.ne_zero
  have hne : mBorho a u x n ≠ nBorho a u x n := by
    unfold mBorho nBorho
    intro heq
    have hpos : 0 < a * (tBorho u x) ^ n := Nat.mul_pos ha (Nat.pos_of_ne_zero htn0)
    have h1 : a * (tBorho u x) ^ n * (u * p1Borho u x n) =
        a * (tBorho u x) ^ n * p2Borho u x n := by
      calc a * (tBorho u x) ^ n * (u * p1Borho u x n)
          = a * u * (tBorho u x) ^ n * p1Borho u x n := by ring
        _ = a * (tBorho u x) ^ n * p2Borho u x n := heq
    have hmul : u * p1Borho u x n = p2Borho u x n := Nat.eq_of_mul_eq_mul_left hpos h1
    rcases hp2.eq_one_or_self_of_dvd u ⟨p1Borho u x n, hmul.symm⟩ with hu1 | hup2
    · omega
    · have hp1_one : p1Borho u x n = 1 :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) (hmul.trans (by rw [← hup2, mul_one]))
      exact hp1.ne_one hp1_one
  rw [isAmicablePair_iff_sum_divisors hm0 hn0 hne]
  exact ⟨sigma_mBorho_eq_add hyp,
    (sigma_mBorho_eq_sigma_nBorho hyp).symm.trans (sigma_mBorho_eq_add hyp)⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

private lemma prime_903223 : Nat.Prime 903223 :=
  prime_of_lucas_cert 903223 3 [(2, 1), (3, 2), (19, 2), (139, 1)]
    (by decide) (by decide) (by rfl)
    (by decide) (by rfl) (by decide)

private lemma prime_20857 : Nat.Prime 20857 :=
  prime_of_lucas_cert 20857 10 [(2, 3), (3, 1), (11, 1), (79, 1)]
    (by decide) (by decide) (by rfl)
    (by decide) (by rfl) (by decide)

private lemma prime_1559 : Nat.Prime 1559 :=
  prime_of_lucas_cert 1559 19 [(2, 1), (19, 1), (41, 1)]
    (by decide) (by decide) (by rfl)
    (by decide) (by rfl) (by decide)

private lemma prime_65032127 : Nat.Prime 65032127 :=
  prime_of_lucas_cert 65032127 5 [(2, 1), (1559, 1), (20857, 1)]
    (by decide) (by decide) (by rfl)
    (by
      intro qe hqe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
      rcases hqe with rfl | rfl | rfl
      · decide
      · exact prime_1559
      · exact prime_20857)
    (by rfl) (by decide)

/-- The Pythagorean pair `(220, 284) = (4 * 55, 4 * 71)` gives the breeder `(4, 55, 71)`. -/
theorem isBreederPair_4_55_71 : IsBreederPair 4 55 71 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    have h55 : (55 : ℕ) = 5 * 11 := by decide
    have hcop1 : (2 ^ 2).Coprime (5 * 11) := by decide
    have hcop2 : (5 : ℕ).Coprime 11 := by decide
    rw [h4, h55, sum_divisors_mul_of_coprime hcop1, sum_divisors_mul_of_coprime hcop2,
      sum_divisors_two_pow, sum_divisors_prime (by decide : Nat.Prime 5),
      sum_divisors_prime (by decide : Nat.Prime 11)]
    decide
  · have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4, sum_divisors_two_pow]
    decide

/-- Unconditional non-degenerate joint-hypothesis witness for `borho_hoffmann_rule` at
`(a, u, x, n) = (4, 55, 71, 2)` (`t = 127`, `p₁ = 903223`, `p₂ = 65032127`). -/
theorem borhoHoffmannHypothesis_4_55_71_2 : BorhoHoffmannHypothesis 4 55 71 2 := by
  refine ⟨isBreederPair_4_55_71, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Nat.Prime 127
    decide
  · change Nat.Prime 903223
    exact prime_903223
  · change Nat.Prime 65032127
    exact prime_65032127
  · decide
  · decide
  · decide

/-- Concrete 13-digit amicable pair `(3204978428740, 4195612705532)` produced by
`borho_hoffmann_rule` from the breeder `(4, 55, 71)` at `n = 2`. -/
theorem isAmicablePair_borho_4_55_71_2 : IsAmicablePair 3204978428740 4195612705532 := by
  have h := borho_hoffmann_rule 4 55 71 2 borhoHoffmannHypothesis_4_55_71_2
  simpa [mBorho, nBorho, p1Borho, p2Borho, tBorho] using h

end Papers.arxiv_2601_07444
