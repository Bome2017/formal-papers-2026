module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namhun Koo, Soonhak Kwon, Minwoo Ko,
   Byunguk Kim, "On APN Exponents and the Differential and Boomerang Properties of Binomials in
   Characteristic 3", arXiv:2605.23224 (v1), https://arxiv.org/abs/2605.23224v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2605_23224.Defs

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2605_23224.BinomialFramework
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Differential and Boomerang Properties of Welch-Type Binomials in Characteristic 3

This module formalizes Section 4.2 of `arXiv:2605.23224v1` over finite fields $F$ of cardinality
$3^n$ ($n$ odd) under standard Lean axioms, studying the unit binomial
$F_{2 \cdot 3^\ell + 1}(x) = x^{2 \cdot 3^\ell + 1}(1 + \chi(x))$ where $\ell = (n - 1) / 2$.
All auxiliary power-difference fiber results cited from Dobbertin, Helleseth, Kumar, and
Martinsen (`[DHKM01]`) are proved directly from first principles.

## Main declarations

* `Papers.arxiv_2605_23224.dhkmMap`, `Papers.arxiv_2605_23224.dhkmSetS`,
  `Papers.arxiv_2605_23224.dhkmSetS'`, `Papers.arxiv_2605_23224.dhkmSetP`,
  `Papers.arxiv_2605_23224.dhkmSetP'`: the auxiliary map
  $g(x) = (x - 1)^{2 \cdot 3^\ell + 1} - (x + 1)^{2 \cdot 3^\ell + 1}$ and quadratic-character
  partition sets $S, S', P, P'$.
* `Papers.arxiv_2605_23224.dhkmMap_mem_dhkmSetP`,
  `Papers.arxiv_2605_23224.dhkmMap_mem_dhkmSetP'`,
  `Papers.arxiv_2605_23224.dhkmMap_eq_one_of_mem_bot`,
  `Papers.arxiv_2605_23224.dhkmMap_eq_one_iff`,
  `Papers.arxiv_2605_23224.card_filter_dhkmSetS_dhkmMap_eq`,
  `Papers.arxiv_2605_23224.card_filter_dhkmSetS'_dhkmMap_eq`,
  `Papers.arxiv_2605_23224.dhkm_lemma`: image, prime-subfield fiber, and exact $4$-to-$1$ /
  $2$-to-$1$ fiber cardinalities of `dhkmMap` on $S$ and $S'$.
* `Papers.arxiv_2605_23224.diffPairCount_false_false_welch_le_one`,
  `Papers.arxiv_2605_23224.quadraticChar_eq_one_of_diffPairCount_false_false_welch_eq_one`,
  `Papers.arxiv_2605_23224.exists_diffPairCount_false_false_welch_converse_counterexample`,
  `Papers.arxiv_2605_23224.exists_galoisField_three_three_welch_converse_counterexample`:
  upper bound and forward character condition for $D_{00}(b)$, together with the universal odd
  $n \ge 3$ and concrete $\mathbb{F}_{27}$ counterexamples to the converse.
* `Papers.arxiv_2605_23224.diffPairCount_false_true_welch_eq_one_iff`,
  `Papers.arxiv_2605_23224.diffPairCount_true_false_welch_eq_one_iff`,
  `Papers.arxiv_2605_23224.diffPairCount_false_true_add_true_false_welch_eq_one_iff`:
  exact quadratic-character criteria for $D_{01}(b) = 1$, $D_{10}(b) = 1$, and
  $D_{01}(b) + D_{10}(b) = 1$.
* `Papers.arxiv_2605_23224.isLocallyPN_welchBinomial`,
  `Papers.arxiv_2605_23224.differentialUniformity_welchBinomial`,
  `Papers.arxiv_2605_23224.differentialCount_welchBinomial_zero`,
  `Papers.arxiv_2605_23224.boomerangUniformity_welchBinomial`,
  `Papers.arxiv_2605_23224.differentialSpectrum_welchBinomial`,
  `Papers.arxiv_2605_23224.welchBinomial_properties`: locally-PN property, differential
  uniformity $(3^n + 1) / 4$, boomerang uniformity $0$, and three-valued differential spectrum
  of $F_{2 \cdot 3^\ell + 1}$.

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 4.2, Lem 4.3 (`\label{DHKM01_lemma}`, `OnAPNexponentsArxiv.tex:1010-1025`).
* Sec 4.2, Lem 4.4 (`\label{DU_lemma S00 r=2*3^l+1}`, `OnAPNexponentsArxiv.tex:1033-1049`).
* Sec 4.2, Lem 4.5 (`\label{DU_lemma r=2*3^l+1}`, `OnAPNexponentsArxiv.tex:1054-1075`).
* Sec 4.2, Thm 4.6 (`\label{DU_theorem r=2*3^l+1}`, `OnAPNexponentsArxiv.tex:1079-1095`).

## Formalization notes

* In Lemma 4.4, the converse implication
  $\chi(b(b^{2 \cdot 3^{\ell + 1} - 3} + 1)) = 1 \implies D_{00}(b) = 1$ is false for every odd
  $n \ge 3$: the image of $S'$ under $g$ is only half of $P' \setminus \{0\}$, so
  $\#\{b \in F^\times : D_{00}(b) = 1\} = (3^n - 3) / 4$ whereas
  $\#\{b \in F^\times : \chi(b(b^{2 \cdot 3^{\ell + 1} - 3} + 1)) = 1\} = (3^n - 3) / 2$
  ($6 < 12$ on $\mathbb{F}_{27}$). Only the forward implication is valid and used in Theorem 4.6.
* In Theorem 4.6, the three-valued differential spectrum
  formula requires $n \ge 3$ because at $n = 1$ ($|F| = 3$) the index $(3^1 + 1) / 4 = 1$
  collides with $i = 1$.
-/

public section

namespace Papers.arxiv_2605_23224

open Finset FiniteField

section Definitions

/-- The Welch-type power-difference polynomial
$g(x) = (x - 1)^{2 \cdot 3^\ell + 1} - (x + 1)^{2 \cdot 3^\ell + 1}$ over a field $F$. -/
def dhkmMap (F : Type*) [Field F] (ℓ : ℕ) (x : F) : F :=
  (x - 1) ^ (2 * 3 ^ ℓ + 1) - (x + 1) ^ (2 * 3 ^ ℓ + 1)

/-- Definitional unfolding of `dhkmMap`. -/
theorem dhkmMap_def (F : Type*) [Field F] (ℓ : ℕ) :
    dhkmMap F ℓ = fun x : F ↦ (x - 1) ^ (2 * 3 ^ ℓ + 1) - (x + 1) ^ (2 * 3 ^ ℓ + 1) := by rfl

@[simp, grind =]
theorem dhkmMap_apply (F : Type*) [Field F] (ℓ : ℕ) (x : F) :
    dhkmMap F ℓ x = (x - 1) ^ (2 * 3 ^ ℓ + 1) - (x + 1) ^ (2 * 3 ^ ℓ + 1) := by rfl

private lemma quadraticChar_congr_decidable' {F : Type*} [Field F] [Fintype F]
    (d₁ d₂ : DecidableEq F) (x : F) :
    @quadraticChar F _ _ d₁ x = @quadraticChar F _ _ d₂ x := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂; cases h; rfl

/-- The subset $S = \{x \in F^\times : \chi(x^2 - 1) = -1\}$ of a finite field $F$. -/
noncomputable def dhkmSetS (F : Type*) [Field F] [Fintype F] : Finset F :=
  let _ := Classical.decEq F
  univ.filter fun x : F ↦ x ≠ 0 ∧ quadraticChar F (x ^ 2 - 1) = -1

/-- Definitional unfolding of `dhkmSetS`. -/
theorem dhkmSetS_def (F : Type*) [Field F] [Fintype F] :
    dhkmSetS F =
      let _ := Classical.decEq F
      univ.filter fun x : F ↦ x ≠ 0 ∧ quadraticChar F (x ^ 2 - 1) = -1 := by rfl

@[simp, grind =]
theorem mem_dhkmSetS {F : Type*} [Field F] [Fintype F] [DecidableEq F] {x : F} :
    x ∈ dhkmSetS F ↔ x ≠ 0 ∧ quadraticChar F (x ^ 2 - 1) = -1 := by
  rw [dhkmSetS_def]; simp only [mem_filter, mem_univ, true_and]
  rw [quadraticChar_congr_decidable' (Classical.decEq F) ‹DecidableEq F›]

/-- The subset $S' = \{x \in F^\times : \chi(x^2 - 1) = 1\}$ of a finite field $F$. -/
noncomputable def dhkmSetS' (F : Type*) [Field F] [Fintype F] : Finset F :=
  let _ := Classical.decEq F
  univ.filter fun x : F ↦ x ≠ 0 ∧ quadraticChar F (x ^ 2 - 1) = 1

/-- Definitional unfolding of `dhkmSetS'`. -/
theorem dhkmSetS'_def (F : Type*) [Field F] [Fintype F] :
    dhkmSetS' F =
      let _ := Classical.decEq F
      univ.filter fun x : F ↦ x ≠ 0 ∧ quadraticChar F (x ^ 2 - 1) = 1 := by rfl

@[simp, grind =]
theorem mem_dhkmSetS' {F : Type*} [Field F] [Fintype F] [DecidableEq F] {x : F} :
    x ∈ dhkmSetS' F ↔ x ≠ 0 ∧ quadraticChar F (x ^ 2 - 1) = 1 := by
  rw [dhkmSetS'_def]; simp only [mem_filter, mem_univ, true_and]
  rw [quadraticChar_congr_decidable' (Classical.decEq F) ‹DecidableEq F›]

/-- The codomain subset $P = \{x \in F : \chi(x^{3 - 2 \cdot 3^{\ell + 1}} - 1) = 1\}$. -/
noncomputable def dhkmSetP (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) : Finset F :=
  let _ := Classical.decEq F
  univ.filter fun x : F ↦ quadraticChar F (x ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) - 1) = 1

/-- Definitional unfolding of `dhkmSetP`. -/
theorem dhkmSetP_def (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) :
    dhkmSetP F ℓ =
      let _ := Classical.decEq F
      univ.filter fun x : F ↦ quadraticChar F (x ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) - 1) = 1 := by rfl

@[simp, grind =]
theorem mem_dhkmSetP {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ℓ : ℕ} {x : F} :
    x ∈ dhkmSetP F ℓ ↔ quadraticChar F (x ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) - 1) = 1 := by
  rw [dhkmSetP_def]; simp only [mem_filter, mem_univ, true_and]
  rw [quadraticChar_congr_decidable' (Classical.decEq F) ‹DecidableEq F›]

/-- The codomain subset $P' = \{x \in F : \chi(x^{3 - 2 \cdot 3^{\ell + 1}} - 1) = -1\}$. -/
noncomputable def dhkmSetP' (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) : Finset F :=
  let _ := Classical.decEq F
  univ.filter fun x : F ↦ quadraticChar F (x ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) - 1) = -1

/-- Definitional unfolding of `dhkmSetP'`. -/
theorem dhkmSetP'_def (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) :
    dhkmSetP' F ℓ =
      let _ := Classical.decEq F
      univ.filter fun x : F ↦ quadraticChar F (x ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) - 1) = -1 := by rfl

@[simp, grind =]
theorem mem_dhkmSetP' {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ℓ : ℕ} {x : F} :
    x ∈ dhkmSetP' F ℓ ↔ quadraticChar F (x ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) - 1) = -1 := by
  rw [dhkmSetP'_def]; simp only [mem_filter, mem_univ, true_and]
  rw [quadraticChar_congr_decidable' (Classical.decEq F) ‹DecidableEq F›]

end Definitions

section FieldCharThree

variable {F : Type*} [Field F] [CharP F 3]

private lemma three_eq_zero_in_F : (3 : F) = 0 := by
  simpa using (CharP.cast_eq_zero F 3)

private lemma two_eq_neg_one_in_F : (2 : F) = -1 := by
  linear_combination three_eq_zero_in_F (F := F)

private lemma two_ne_zero_in_F : (2 : F) ≠ 0 := by
  rw [two_eq_neg_one_in_F]; exact neg_ne_zero.mpr one_ne_zero

private lemma add_pow_three (a b : F) : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  linear_combination (a ^ 2 * b + a * b ^ 2) * three_eq_zero_in_F (F := F)

private lemma sub_pow_three (a b : F) : (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
  linear_combination (-a ^ 2 * b + a * b ^ 2) * three_eq_zero_in_F (F := F)

private lemma add_pow_three_pow (a b : F) :
    ∀ k : ℕ, (a + b) ^ (3 ^ k) = a ^ (3 ^ k) + b ^ (3 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, add_pow_three_pow a b k, add_pow_three, ← pow_mul, ← pow_mul]

private lemma sub_pow_three_pow (a b : F) (k : ℕ) :
    (a - b) ^ (3 ^ k) = a ^ (3 ^ k) - b ^ (3 ^ k) := by
  have hneg : (-b) ^ (3 ^ k) = -(b ^ (3 ^ k)) := Odd.neg_pow (Odd.pow (by decide : Odd 3)) b
  rw [sub_eq_add_neg, add_pow_three_pow, hneg, ← sub_eq_add_neg]

omit [CharP F 3] in
private lemma pow_three_pow_eq_self_of_pow_three_eq {x : F} (hx : x ^ 3 = x) :
    ∀ k : ℕ, x ^ (3 ^ k) = x
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_mul, pow_three_pow_eq_self_of_pow_three_eq hx k, hx]

omit [CharP F 3] in
private lemma dhkmMap_neg (ℓ : ℕ) (x : F) : dhkmMap F ℓ (-x) = dhkmMap F ℓ x := by
  rw [dhkmMap_apply, dhkmMap_apply]
  have hodd : Odd (2 * 3 ^ ℓ + 1) := ⟨3 ^ ℓ, rfl⟩
  rw [show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, hodd.neg_pow, hodd.neg_pow]
  ring

private lemma dhkmMap_eq_trinomial (ℓ : ℕ) (x : F) :
    dhkmMap F ℓ x = (x ^ (3 ^ ℓ)) ^ 2 - x ^ (3 ^ ℓ) * x + 1 := by
  set u : F := x ^ (3 ^ ℓ)
  have h1 : (x - 1) ^ (2 * 3 ^ ℓ + 1) = (u - 1) ^ 2 * (x - 1) := by
    rw [pow_add, pow_one, mul_comm 2 (3 ^ ℓ), pow_mul, sub_pow_three_pow, one_pow]
  have h2 : (x + 1) ^ (2 * 3 ^ ℓ + 1) = (u + 1) ^ 2 * (x + 1) := by
    rw [pow_add, pow_one, mul_comm 2 (3 ^ ℓ), pow_mul, add_pow_three_pow, one_pow]
  rw [dhkmMap_apply, h1, h2]
  linear_combination -(u ^ 2 + u * x + 1) * three_eq_zero_in_F (F := F)

private lemma mem_bot_iff_pow_three_eq (x : F) : x ∈ (⊥ : Subfield F) ↔ x ^ 3 = x := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact Subfield.mem_bot_iff_pow_eq_self F 3

/-- On the prime subfield $\mathbb{F}_3 = \bot \subseteq F$, `dhkmMap` takes the constant value
$1$. -/
theorem dhkmMap_eq_one_of_mem_bot (ℓ : ℕ) {x : F} (hx : x ∈ (⊥ : Subfield F)) :
    dhkmMap F ℓ x = 1 := by
  rw [dhkmMap_eq_trinomial,
    pow_three_pow_eq_self_of_pow_three_eq ((mem_bot_iff_pow_three_eq x).mp hx) ℓ]
  ring

omit [CharP F 3] in
private lemma pow_three_eq_self_iff_cubic (x : F) :
    x ^ 3 = x ↔ x = 0 ∨ x ^ 2 - 1 = 0 := by
  rw [← sub_eq_zero, show x ^ 3 - x = x * (x ^ 2 - 1) by ring, mul_eq_zero]

private lemma quad_root_sq_identity (x₀ v₀ t : F) :
    (t + x₀ - v₀) ^ 2 - (t ^ 2 - (1 - v₀ * x₀) * t + (x₀ - v₀) ^ 2) =
      t * (1 - x₀) * (1 + v₀) := by
  linear_combination (x₀ - v₀) * t * three_eq_zero_in_F (F := F)

private lemma dhkmMap_sub_one_eq (ℓ : ℕ) (x : F) :
    dhkmMap F ℓ (x - 1) = (x + 1) ^ (2 * 3 ^ ℓ + 1) - x ^ (2 * 3 ^ ℓ + 1) := by
  rw [dhkmMap_apply, show x - 1 - 1 = x + 1 by linear_combination -three_eq_zero_in_F (F := F),
    sub_add_cancel]

end FieldCharThree

section DHKMLemma

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

omit [Field F] [CharP F 3] in
private lemma card_mod_four_eq_three_of_odd {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) : Fintype.card F % 4 = 3 := by
  rcases hn with ⟨ℓ, rfl⟩
  rw [hcard, pow_add, pow_one, pow_mul]; norm_num [Nat.mul_mod, Nat.pow_mod]

omit [CharP F 3] in
private lemma quadraticChar_neg_one_char_three [DecidableEq F] {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) : quadraticChar F (-1) = -1 :=
  quadraticChar_neg_one_of_card_mod_four_eq_three (card_mod_four_eq_three_of_odd hn hcard)

omit [CharP F 3] in
private lemma quadraticChar_sq_eq_one [DecidableEq F] {a : F} (ha : a ≠ 0) :
    quadraticChar F (a ^ 2) = 1 := by
  rw [map_pow, quadraticChar_sq_one ha]

omit [CharP F 3] in
private lemma quadraticChar_pow_odd [DecidableEq F] {a : F} (ha : a ≠ 0) {k : ℕ} (hk : Odd k) :
    quadraticChar F (a ^ k) = quadraticChar F a := by
  rcases hk with ⟨m, rfl⟩
  rw [map_pow, pow_add, pow_one, pow_mul, quadraticChar_sq_one ha, one_pow, one_mul]

omit [CharP F 3] in
private lemma sigma_apply_u {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (x : F) :
    (x ^ (3 ^ ((n - 1) / 2))) ^ (3 ^ ((n - 1) / 2 + 1)) = x := by
  have h2l : (n - 1) / 2 + ((n - 1) / 2 + 1) = n := by rcases hn with ⟨k, rfl⟩; omega
  rw [← pow_mul, ← pow_add, h2l, ← hcard]; exact FiniteField.pow_card x

omit [Fintype F] in
private lemma sigma_inj {k : ℕ} {a b : F} (h : a ^ (3 ^ k) = b ^ (3 ^ k)) : a = b := by
  have hdiff : (a - b) ^ (3 ^ k) = 0 := by rw [sub_pow_three_pow, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff)

private lemma dhkmMap_pow_diff_eq {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (x : F) :
    let ℓ := (n - 1) / 2
    (dhkmMap F ℓ x) ^ (2 * 3 ^ (ℓ + 1)) - (dhkmMap F ℓ x) ^ 3 =
      (x ^ 2 - 1) * (x + x ^ (3 ^ (ℓ + 1))) ^ 2 := by
  intro ℓ
  set u : F := x ^ (3 ^ ℓ); set v : F := x ^ (3 ^ (ℓ + 1))
  have hv : v = u ^ 3 := by dsimp [u, v]; rw [pow_succ, pow_mul]
  have hsu : u ^ (3 ^ (ℓ + 1)) = x := sigma_apply_u hn hcard x
  have hy : dhkmMap F ℓ x = u ^ 2 - u * x + 1 := dhkmMap_eq_trinomial ℓ x
  have hsy : (dhkmMap F ℓ x) ^ (3 ^ (ℓ + 1)) = x ^ 2 - x * v + 1 := by
    rw [hy, add_pow_three_pow, sub_pow_three_pow, mul_pow, pow_right_comm u 2, hsu, one_pow]
  have hy2 : (dhkmMap F ℓ x) ^ (2 * 3 ^ (ℓ + 1)) = (x ^ 2 - x * v + 1) ^ 2 := by
    rw [mul_comm 2, pow_mul, hsy]
  have hy3 : (dhkmMap F ℓ x) ^ 3 = v ^ 2 - v * x ^ 3 + 1 := by
    rw [hy, add_pow_three, sub_pow_three, mul_pow, pow_right_comm u 2 3, ← hv, one_pow]
  rw [hy2, hy3]
  linear_combination (x ^ 2 - x ^ 3 * v) * three_eq_zero_in_F (F := F)

private lemma add_sigma_eq_zero_iff {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n)
    (x : F) : x + x ^ (3 ^ ((n - 1) / 2 + 1)) = 0 ↔ x = 0 := by
  set ℓ := (n - 1) / 2
  refine ⟨fun h ↦ ?_, fun hx ↦ by rw [hx, zero_add, zero_pow (pow_ne_zero _ (by decide))]⟩
  have hv : x ^ (3 ^ (ℓ + 1)) = -x := by linear_combination h
  have h1 : (x ^ (3 ^ (ℓ + 1))) ^ (3 ^ ℓ) = x := by
    have hexp : (ℓ + 1) + ℓ = n := by rcases hn with ⟨k, rfl⟩; omega
    rw [← pow_mul, ← pow_add, hexp, ← hcard]; exact FiniteField.pow_card x
  have hu : x ^ (3 ^ ℓ) = -x := by
    have h2 := congrArg (fun z : F ↦ z ^ (3 ^ ℓ)) hv
    rw [h1, Odd.neg_pow (Odd.pow (by decide : Odd 3))] at h2
    linear_combination h2
  have hx3 : x ^ 3 = x := by
    have h3 : x ^ (3 ^ (ℓ + 1)) = (x ^ (3 ^ ℓ)) ^ 3 := by rw [pow_succ, pow_mul]
    rw [hu, Odd.neg_pow (by decide : Odd 3), hv] at h3
    linear_combination h3
  have hux : x ^ (3 ^ ℓ) = x := pow_three_pow_eq_self_of_pow_three_eq hx3 ℓ
  exact mul_left_cancel₀ two_ne_zero_in_F (by linear_combination -hux + hu)

/-- Over a finite field $F$ of cardinality $3^n$ ($n$ odd), `dhkmMap F ((n - 1) / 2) x = 1` holds
if and only if $x$ belongs to the prime subfield $\mathbb{F}_3 = \bot$. -/
theorem dhkmMap_eq_one_iff {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (x : F) :
    dhkmMap F ((n - 1) / 2) x = 1 ↔ x ∈ (⊥ : Subfield F) := by
  refine ⟨fun h1 ↦ ?_, dhkmMap_eq_one_of_mem_bot _⟩
  rw [mem_bot_iff_pow_three_eq, pow_three_eq_self_iff_cubic]
  have hid := dhkmMap_pow_diff_eq hn hcard x; dsimp only at hid
  rw [h1, one_pow, one_pow, sub_self] at hid
  rcases mul_eq_zero.mp hid.symm with hx2 | hxv
  · exact Or.inr hx2
  · exact Or.inl ((add_sigma_eq_zero_iff hn hcard x).mp (eq_zero_of_pow_eq_zero hxv))

private lemma dhkmMap_ne_zero_of_notMem_bot {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n)
    {x : F} (hx : x ∉ (⊥ : Subfield F)) : dhkmMap F ((n - 1) / 2) x ≠ 0 := by
  intro hy0; apply hx
  rw [mem_bot_iff_pow_three_eq, pow_three_eq_self_iff_cubic]
  have hid := dhkmMap_pow_diff_eq hn hcard x; dsimp only at hid
  rw [hy0, zero_pow (by positivity), zero_pow (by decide), sub_self] at hid
  rcases mul_eq_zero.mp hid.symm with hx2 | hxv
  · exact Or.inr hx2
  · exact Or.inl ((add_sigma_eq_zero_iff hn hcard x).mp (eq_zero_of_pow_eq_zero hxv))

private lemma quadraticChar_dhkmMap_zpow_sub_one [DecidableEq F] {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) {x : F} (hx : x ∉ (⊥ : Subfield F)) :
    quadraticChar F
        ((dhkmMap F ((n - 1) / 2) x) ^ ((3 : ℤ) - 2 * 3 ^ ((n - 1) / 2 + 1)) - 1) =
      -quadraticChar F (x ^ 2 - 1) := by
  set ℓ := (n - 1) / 2; set y : F := dhkmMap F ℓ x
  have hy0 : y ≠ 0 := dhkmMap_ne_zero_of_notMem_bot hn hcard hx
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ (⊥ : Subfield F).zero_mem)
  have hxv0 : x + x ^ (3 ^ (ℓ + 1)) ≠ 0 := fun h ↦ hx0 ((add_sigma_eq_zero_iff hn hcard x).mp h)
  have hid : y ^ (2 * 3 ^ (ℓ + 1)) * (y ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) - 1) =
      -((x ^ 2 - 1) * (x + x ^ (3 ^ (ℓ + 1))) ^ 2) := by
    have hzpow : y ^ (2 * 3 ^ (ℓ + 1)) * y ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) = y ^ 3 := by
      rw [← zpow_natCast y (2 * 3 ^ (ℓ + 1)), ← zpow_add₀ hy0]; norm_num
    calc
      y ^ (2 * 3 ^ (ℓ + 1)) * (y ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) - 1)
        = y ^ (2 * 3 ^ (ℓ + 1)) * y ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) - y ^ (2 * 3 ^ (ℓ + 1)) := by
            ring
      _ = -(y ^ (2 * 3 ^ (ℓ + 1)) - y ^ 3) := by rw [hzpow]; ring
      _ = -((x ^ 2 - 1) * (x + x ^ (3 ^ (ℓ + 1))) ^ 2) := by rw [dhkmMap_pow_diff_eq hn hcard x]
  have hχ_lhs : quadraticChar F (y ^ (2 * 3 ^ (ℓ + 1))) = 1 := by
    rw [pow_mul, map_pow, quadraticChar_sq_eq_one hy0, one_pow]
  have hcongr := congrArg (quadraticChar F) hid
  rw [map_mul, hχ_lhs, one_mul, show -((x ^ 2 - 1) * (x + x ^ (3 ^ (ℓ + 1))) ^ 2) =
      (-1) * (x ^ 2 - 1) * (x + x ^ (3 ^ (ℓ + 1))) ^ 2 by ring,
    map_mul, map_mul, quadraticChar_neg_one_char_three hn hcard, quadraticChar_sq_eq_one hxv0,
    mul_one] at hcongr
  linear_combination hcongr

private lemma notMem_bot_of_ne_zero_of_chi_ne_zero [DecidableEq F] {x : F} (hx0 : x ≠ 0)
    (hχ : quadraticChar F (x ^ 2 - 1) ≠ 0) : x ∉ (⊥ : Subfield F) := by
  intro hbot
  rw [mem_bot_iff_pow_three_eq, pow_three_eq_self_iff_cubic] at hbot
  rcases hbot with rfl | hx2
  · exact hx0 rfl
  · rw [hx2, quadraticChar_zero] at hχ; exact hχ rfl

/-- Over a finite field $F$ of cardinality $3^n$ ($n$ odd), `dhkmMap` maps $S$ into $P$. -/
theorem dhkmMap_mem_dhkmSetP {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) {x : F}
    (hx : x ∈ dhkmSetS F) : dhkmMap F ((n - 1) / 2) x ∈ dhkmSetP F ((n - 1) / 2) := by
  classical
  rw [mem_dhkmSetS] at hx
  have hxbot := notMem_bot_of_ne_zero_of_chi_ne_zero hx.1 (by rw [hx.2]; decide)
  rw [mem_dhkmSetP, quadraticChar_dhkmMap_zpow_sub_one hn hcard hxbot, hx.2]; ring

/-- Over a finite field $F$ of cardinality $3^n$ ($n$ odd), `dhkmMap` maps $S'$ into $P'$. -/
theorem dhkmMap_mem_dhkmSetP' {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) {x : F}
    (hx : x ∈ dhkmSetS' F) : dhkmMap F ((n - 1) / 2) x ∈ dhkmSetP' F ((n - 1) / 2) := by
  classical
  rw [mem_dhkmSetS'] at hx
  have hxbot := notMem_bot_of_ne_zero_of_chi_ne_zero hx.1 (by rw [hx.2]; decide)
  rw [mem_dhkmSetP', quadraticChar_dhkmMap_zpow_sub_one hn hcard hxbot, hx.2]

private lemma mem_dhkmSetS'_of_dhkmMap_eq {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n)
    {x₀ x : F} (hx₀ : x₀ ∈ dhkmSetS' F)
    (heq : dhkmMap F ((n - 1) / 2) x = dhkmMap F ((n - 1) / 2) x₀) : x ∈ dhkmSetS' F := by
  classical
  have hyP' := heq ▸ dhkmMap_mem_dhkmSetP' hn hcard hx₀
  rw [mem_dhkmSetP'] at hyP'
  have hxbot : x ∉ (⊥ : Subfield F) := fun hbot ↦ by
    rw [dhkmMap_eq_one_of_mem_bot _ hbot, one_zpow, sub_self, quadraticChar_zero] at hyP'
    exact absurd hyP' (by decide)
  have hx0 : x ≠ 0 := fun h ↦ hxbot (h ▸ (⊥ : Subfield F).zero_mem)
  rw [quadraticChar_dhkmMap_zpow_sub_one hn hcard hxbot] at hyP'
  exact mem_dhkmSetS'.mpr ⟨hx0, by linear_combination -hyP'⟩

private lemma mem_dhkmSetS_of_dhkmMap_eq {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n)
    {x₀ x : F} (hx₀ : x₀ ∈ dhkmSetS F)
    (heq : dhkmMap F ((n - 1) / 2) x = dhkmMap F ((n - 1) / 2) x₀) : x ∈ dhkmSetS F := by
  classical
  have hyP := heq ▸ dhkmMap_mem_dhkmSetP hn hcard hx₀
  rw [mem_dhkmSetP] at hyP
  have hxbot : x ∉ (⊥ : Subfield F) := fun hbot ↦ by
    rw [dhkmMap_eq_one_of_mem_bot _ hbot, one_zpow, sub_self, quadraticChar_zero] at hyP
    exact absurd hyP (by decide)
  have hx0 : x ≠ 0 := fun h ↦ hxbot (h ▸ (⊥ : Subfield F).zero_mem)
  rw [quadraticChar_dhkmMap_zpow_sub_one hn hcard hxbot] at hyP
  exact mem_dhkmSetS.mpr ⟨hx0, by linear_combination -hyP⟩

private lemma sq_satisfies_cubic_of_dhkmMap_eq {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) {x₀ x : F}
    (heq : dhkmMap F ((n - 1) / 2) x = dhkmMap F ((n - 1) / 2) x₀) :
    x ^ 2 = x₀ ^ 2 ∨
      (x ^ 2) ^ 2 - (1 - x₀ ^ (3 ^ ((n - 1) / 2 + 1)) * x₀) * x ^ 2 +
        (x₀ - x₀ ^ (3 ^ ((n - 1) / 2 + 1))) ^ 2 = 0 := by
  set ℓ := (n - 1) / 2; set v₀ : F := x₀ ^ (3 ^ (ℓ + 1)); set t : F := x ^ 2
  set u₀ : F := x₀ ^ (3 ^ ℓ); set u : F := x ^ (3 ^ ℓ); set v : F := x ^ (3 ^ (ℓ + 1))
  set c : F := x₀ ^ 2 - x₀ * v₀; set d : F := v₀ ^ 2 - v₀ * x₀ ^ 3
  have hsu₀ : u₀ ^ (3 ^ (ℓ + 1)) = x₀ := sigma_apply_u hn hcard x₀
  have hsu : u ^ (3 ^ (ℓ + 1)) = x := sigma_apply_u hn hcard x
  have hv₀ : v₀ = u₀ ^ 3 := by dsimp [u₀, v₀]; rw [pow_succ, pow_mul]
  have hv : v = u ^ 3 := by dsimp [u, v]; rw [pow_succ, pow_mul]
  have htr : u ^ 2 - u * x = u₀ ^ 2 - u₀ * x₀ := by
    linear_combination -(dhkmMap_eq_trinomial ℓ x) + dhkmMap_eq_trinomial ℓ x₀ + heq
  have hsigma : x ^ 2 - x * v = c := by
    have h := congrArg (fun z : F ↦ z ^ (3 ^ (ℓ + 1))) htr
    rw [sub_pow_three_pow, sub_pow_three_pow, mul_pow, mul_pow, pow_right_comm u 2,
      pow_right_comm u₀ 2, hsu, hsu₀] at h
    exact h
  have hcube : v ^ 2 - v * x ^ 3 = d := by
    have h := congrArg (fun z : F ↦ z ^ 3) htr
    rw [sub_pow_three, sub_pow_three, mul_pow, mul_pow, pow_right_comm u 2 3,
      pow_right_comm u₀ 2 3, ← hv, ← hv₀] at h
    exact h
  have htc : t - c = x * v := by dsimp [t]; linear_combination hsigma
  have hv2 : v ^ 2 = t * (t - c) + d := by rw [htc]; dsimp [t]; linear_combination hcube
  have hP : (t - c) ^ 2 - t ^ 2 * (t - c) - d * t = 0 := by
    have h1 : (t - c) ^ 2 = t * v ^ 2 := by rw [htc]; dsimp [t]; ring
    rw [h1, hv2]; ring
  have hfac : (t - c) ^ 2 - t ^ 2 * (t - c) - d * t =
      -(t - x₀ ^ 2) * (t ^ 2 - (1 - v₀ * x₀) * t + (x₀ - v₀) ^ 2) := by dsimp [c, d]; ring
  rw [hfac, neg_mul, neg_eq_zero, mul_eq_zero, sub_eq_zero] at hP
  exact hP

private lemma quadraticChar_one_sub_mul_one_add_sigma [DecidableEq F] {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) {x₀ : F} (hx₀ : x₀ ∉ (⊥ : Subfield F)) :
    quadraticChar F ((1 - x₀) * (1 + x₀ ^ (3 ^ ((n - 1) / 2 + 1)))) =
      -quadraticChar F (x₀ ^ 2 - 1) := by
  set ℓ := (n - 1) / 2
  have hx1 : 1 + x₀ ≠ 0 := fun h ↦ hx₀ <| by
    rw [mem_bot_iff_pow_three_eq, show x₀ = -1 by linear_combination h]; ring
  set k : ℕ := (3 ^ (ℓ + 1) - 1) / 2
  have hk : 3 ^ (ℓ + 1) = k * 2 + 1 := by
    rcases Odd.pow (n := ℓ + 1) (by decide : Odd 3) with ⟨m, hm⟩; omega
  have h1v : 1 + x₀ ^ (3 ^ (ℓ + 1)) = (1 + x₀) * ((1 + x₀) ^ k) ^ 2 := by
    have hadd : (1 + x₀) ^ (3 ^ (ℓ + 1)) = 1 + x₀ ^ (3 ^ (ℓ + 1)) := by
      rw [add_pow_three_pow, one_pow]
    rw [← hadd, hk, pow_add, pow_one, pow_mul]; ring
  rw [h1v, show (1 - x₀) * ((1 + x₀) * ((1 + x₀) ^ k) ^ 2) =
      (-1) * (x₀ ^ 2 - 1) * ((1 + x₀) ^ k) ^ 2 by ring,
    map_mul, map_mul, quadraticChar_neg_one_char_three hn hcard,
    quadraticChar_sq_eq_one (pow_ne_zero k hx1), mul_one]
  ring

omit [Fintype F] in
private lemma one_sub_and_one_add_sigma_ne_zero {x₀ : F} (hx₀ : x₀ ∉ (⊥ : Subfield F))
    (ℓ : ℕ) : 1 - x₀ ≠ 0 ∧ 1 + x₀ ^ (3 ^ (ℓ + 1)) ≠ 0 := by
  refine ⟨fun h ↦ hx₀ ((show x₀ = 1 by linear_combination -h) ▸ (⊥ : Subfield F).one_mem), ?_⟩
  have hv : 1 + x₀ ^ (3 ^ (ℓ + 1)) = (1 + x₀) ^ (3 ^ (ℓ + 1)) := by
    rw [add_pow_three_pow, one_pow]
  rw [hv]
  refine pow_ne_zero _ (fun h ↦ hx₀ ?_)
  rw [show x₀ = -1 by linear_combination h]
  exact (⊥ : Subfield F).neg_mem (⊥ : Subfield F).one_mem

private lemma eq_or_eq_neg_of_dhkmMap_eq_of_mem_dhkmSetS' {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) {x₀ x : F} (hx₀ : x₀ ∈ dhkmSetS' F)
    (heq : dhkmMap F ((n - 1) / 2) x = dhkmMap F ((n - 1) / 2) x₀) :
    x = x₀ ∨ x = -x₀ := by
  classical
  set ℓ := (n - 1) / 2
  have hxS' := mem_dhkmSetS'_of_dhkmMap_eq hn hcard hx₀ heq
  rw [mem_dhkmSetS'] at hx₀ hxS'
  have hx₀bot := notMem_bot_of_ne_zero_of_chi_ne_zero hx₀.1 (by rw [hx₀.2]; decide)
  rcases sq_satisfies_cubic_of_dhkmMap_eq hn hcard heq with hsq | hQ
  · exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · exfalso
    set v₀ : F := x₀ ^ (3 ^ (ℓ + 1)); set t : F := x ^ 2
    have hid := quad_root_sq_identity x₀ v₀ t
    rw [hQ, sub_zero] at hid
    obtain ⟨h1x₀, h1v₀⟩ := one_sub_and_one_add_sigma_ne_zero hx₀bot ℓ
    have hlhs_ne : t + x₀ - v₀ ≠ 0 := fun h ↦ by
      rw [h, zero_pow (by decide)] at hid
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hxS'.1) h1x₀) h1v₀ hid.symm
    have hχ := congrArg (quadraticChar F) hid
    rw [quadraticChar_sq_eq_one hlhs_ne, mul_assoc, map_mul, quadraticChar_sq_eq_one hxS'.1,
      one_mul, quadraticChar_one_sub_mul_one_add_sigma hn hcard hx₀bot, hx₀.2] at hχ
    exact absurd hχ (by decide)

/-- Over a finite field $F$ of cardinality $3^n$ ($n$ odd), the restriction of `dhkmMap` to $S'$
is $2$-to-$1$. -/
theorem card_filter_dhkmSetS'_dhkmMap_eq [DecidableEq F] {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) {x₀ : F} (hx₀ : x₀ ∈ dhkmSetS' F) :
    ((dhkmSetS' F).filter fun x ↦
      dhkmMap F ((n - 1) / 2) x = dhkmMap F ((n - 1) / 2) x₀).card = 2 := by
  have hx₀' := mem_dhkmSetS'.mp hx₀
  have hnx₀ : -x₀ ∈ dhkmSetS' F :=
    mem_dhkmSetS'.mpr ⟨neg_ne_zero.mpr hx₀'.1, by rw [neg_sq]; exact hx₀'.2⟩
  have hne : x₀ ≠ -x₀ :=
    fun h ↦ hx₀'.1 (mul_left_cancel₀ two_ne_zero_in_F (by linear_combination h))
  have hset : ((dhkmSetS' F).filter fun x ↦
      dhkmMap F ((n - 1) / 2) x = dhkmMap F ((n - 1) / 2) x₀) = {x₀, -x₀} := by
    ext x; simp only [mem_filter, mem_insert, mem_singleton]
    refine ⟨fun hx ↦ eq_or_eq_neg_of_dhkmMap_eq_of_mem_dhkmSetS' hn hcard hx₀ hx.2, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨hx₀, rfl⟩
    · exact ⟨hnx₀, dhkmMap_neg _ x₀⟩
  rw [hset, card_insert_of_notMem (by simp [hne]), card_singleton]

/-- Over a finite field $F$ of cardinality $3^n$ ($n$ odd), the restriction of `dhkmMap` to $S$
is $4$-to-$1$. -/
theorem card_filter_dhkmSetS_dhkmMap_eq [DecidableEq F] {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) {x₀ : F} (hx₀ : x₀ ∈ dhkmSetS F) :
    ((dhkmSetS F).filter fun x ↦
      dhkmMap F ((n - 1) / 2) x = dhkmMap F ((n - 1) / 2) x₀).card = 4 := by
  set ℓ := (n - 1) / 2
  have hx₀S := mem_dhkmSetS.mp hx₀
  have hx₀bot := notMem_bot_of_ne_zero_of_chi_ne_zero hx₀S.1 (by rw [hx₀S.2]; decide)
  set u₀ : F := x₀ ^ (3 ^ ℓ); set v₀ : F := x₀ ^ (3 ^ (ℓ + 1))
  set b : F := dhkmMap F ℓ x₀; set c : F := x₀ ^ 2 - x₀ * v₀
  set d : F := v₀ ^ 2 - v₀ * x₀ ^ 3; set t₀ : F := x₀ ^ 2
  have hsu₀ : u₀ ^ (3 ^ (ℓ + 1)) = x₀ := sigma_apply_u hn hcard x₀
  have hv₀ : v₀ = u₀ ^ 3 := by dsimp [u₀, v₀]; rw [pow_succ, pow_mul]
  have hsv₀ : v₀ ^ (3 ^ (ℓ + 1)) = x₀ ^ 3 := by rw [hv₀, pow_right_comm u₀ 3, hsu₀]
  have hb1 : b ≠ 1 := fun h1 ↦ hx₀bot ((dhkmMap_eq_one_iff hn hcard x₀).mp h1)
  have hbtr : b - 1 = u₀ ^ 2 - u₀ * x₀ := by dsimp [b]; linear_combination dhkmMap_eq_trinomial ℓ x₀
  have hc_pow : c = (b - 1) ^ (3 ^ (ℓ + 1)) := by
    have h := congrArg (fun z : F ↦ z ^ (3 ^ (ℓ + 1))) hbtr.symm
    rw [sub_pow_three_pow, mul_pow, pow_right_comm u₀ 2, hsu₀] at h
    exact h
  have hd_pow : d = (b - 1) ^ 3 := by
    have h := congrArg (fun z : F ↦ z ^ 3) hbtr.symm
    rw [sub_pow_three, mul_pow, pow_right_comm u₀ 2 3, ← hv₀] at h
    exact h
  set m : ℕ := (3 ^ (ℓ + 1) + 1) / 2
  have hm2 : 2 * m = 3 ^ (ℓ + 1) + 1 := by
    rcases Odd.pow (n := ℓ + 1) (by decide : Odd 3) with ⟨k, hk⟩; omega
  have h1x₀2_ne : 1 - x₀ ^ 2 ≠ 0 := by
    rw [show 1 - x₀ ^ 2 = -(x₀ ^ 2 - 1) by ring, neg_ne_zero]
    intro h0; rw [h0, quadraticChar_zero] at hx₀S; exact absurd hx₀S.2 (by decide)
  have hχ_1x₀2 : quadraticChar F (1 - x₀ ^ 2) = 1 := by
    rw [show 1 - x₀ ^ 2 = (-1) * (x₀ ^ 2 - 1) by ring, map_mul,
      quadraticChar_neg_one_char_three hn hcard, hx₀S.2]; ring
  set δ : F := (1 - x₀ ^ 2) ^ m
  have hδ_sq : δ ^ 2 = (1 - x₀ ^ 2) * (1 - v₀ ^ 2) := by
    have h1v2 : (1 - x₀ ^ 2) ^ (3 ^ (ℓ + 1)) = 1 - v₀ ^ 2 := by
      rw [sub_pow_three_pow, one_pow, pow_right_comm x₀ 2]
    dsimp [δ]; rw [← pow_mul, mul_comm m 2, hm2, pow_add, pow_one, h1v2, mul_comm]
  have hsδ : δ ^ (3 ^ (ℓ + 1)) = (1 - x₀ ^ 2) * δ := by
    rcases (quadraticChar_one_iff_isSquare h1x₀2_ne).mp hχ_1x₀2 with ⟨α, hα⟩
    have hα0 : α ≠ 0 := fun h ↦ h1x₀2_ne (by simp [hα, h])
    set N : ℕ := (3 ^ n - 1) / 2
    have h3n_pos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have hN2 : 2 * N = 3 ^ n - 1 := by
      rcases Odd.pow (n := n) (by decide : Odd 3) with ⟨k, hk⟩; omega
    have hpowN : (1 - x₀ ^ 2) ^ N = 1 := by
      rw [hα, ← sq, ← pow_mul, hN2, ← hcard]
      exact FiniteField.pow_card_sub_one_eq_one α hα0
    have hexp : m * 3 ^ (ℓ + 1) = 3 * N + m + 1 := by
      have h2l2 : 3 ^ (ℓ + 1) * 3 ^ (ℓ + 1) = 3 * 3 ^ n := by
        have hl : (ℓ + 1) + (ℓ + 1) = n + 1 := by rcases hn with ⟨k, rfl⟩; omega
        rw [← pow_add, hl, pow_succ, mul_comm]
      have hmul2 : 2 * (m * 3 ^ (ℓ + 1)) = 2 * (3 * N + m + 1) := by
        calc
          2 * (m * 3 ^ (ℓ + 1)) = (2 * m) * 3 ^ (ℓ + 1) := by ring
          _ = 3 ^ (ℓ + 1) * 3 ^ (ℓ + 1) + 3 ^ (ℓ + 1) := by rw [hm2]; ring
          _ = 3 * 3 ^ n + 3 ^ (ℓ + 1) := by rw [h2l2]
          _ = 2 * (3 * N + m + 1) := by omega
      omega
    dsimp [δ]
    rw [← pow_mul, hexp, pow_add, pow_add, pow_one, mul_comm 3 N, pow_mul, hpowN, one_pow,
      one_mul, mul_comm]
  set tp : F := v₀ * x₀ - 1 + δ
  set tm : F := v₀ * x₀ - 1 - δ
  have hQ_fac : ∀ t : F,
      t ^ 2 - (1 - v₀ * x₀) * t + (x₀ - v₀) ^ 2 = (t - tp) * (t - tm) := fun t ↦ by
    have hdisc : (1 - v₀ * x₀) ^ 2 - (x₀ - v₀) ^ 2 = δ ^ 2 := by rw [hδ_sq]; ring
    dsimp [tp, tm]
    linear_combination -hdisc - (1 - v₀ * x₀) * t * three_eq_zero_in_F (F := F)
  have hP_fac : ∀ t : F,
      (t - c) ^ 2 - t ^ 2 * (t - c) - d * t = -(t - t₀) * (t - tp) * (t - tm) := fun t ↦ by
    have h1 : (t - c) ^ 2 - t ^ 2 * (t - c) - d * t =
        -(t - t₀) * (t ^ 2 - (1 - v₀ * x₀) * t + (x₀ - v₀) ^ 2) := by dsimp [c, d, t₀]; ring
    rw [h1, hQ_fac, mul_assoc]
  have hQ_t₀_ne : (t₀ - tp) * (t₀ - tm) ≠ 0 := by
    rw [← hQ_fac t₀]
    have hQt₀ : t₀ ^ 2 - (1 - v₀ * x₀) * t₀ + (x₀ - v₀) ^ 2 = (x₀ + v₀) * (x₀ + u₀) ^ 3 := by
      rw [add_pow_three, ← hv₀]; dsimp [t₀]
      linear_combination -x₀ * v₀ * three_eq_zero_in_F (F := F)
    rw [hQt₀]
    have hxv0 : x₀ + v₀ ≠ 0 := fun h ↦ hx₀S.1 ((add_sigma_eq_zero_iff hn hcard x₀).mp h)
    have hxu0 : x₀ + u₀ ≠ 0 := fun h ↦ by
      have hs := congrArg (fun z : F ↦ z ^ (3 ^ (ℓ + 1))) h
      rw [add_pow_three_pow, hsu₀, zero_pow (pow_ne_zero _ (by decide)), add_comm] at hs
      exact hxv0 hs
    exact mul_ne_zero hxv0 (pow_ne_zero 3 hxu0)
  have hQ_zero_ne : ∀ t : F, t ^ 2 - (1 - v₀ * x₀) * t + (x₀ - v₀) ^ 2 = 0 →
      t ≠ 0 ∧ quadraticChar F t = 1 := by
    intro t hQt
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add] at hQt
      have hxv_eq : x₀ = v₀ := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hQt)
      have hs : x₀ ^ 3 = x₀ := by rw [← hsv₀, ← hxv_eq]; exact hxv_eq.symm
      exact hx₀bot ((mem_bot_iff_pow_three_eq x₀).mpr hs)
    have hid := quad_root_sq_identity x₀ v₀ t; rw [hQt, sub_zero] at hid
    obtain ⟨h1x₀, h1v₀⟩ := one_sub_and_one_add_sigma_ne_zero hx₀bot ℓ
    have hlhs_ne : t + x₀ - v₀ ≠ 0 := fun h ↦ by
      rw [h, zero_pow (by decide)] at hid
      exact mul_ne_zero (mul_ne_zero ht0 h1x₀) h1v₀ hid.symm
    have hχ := congrArg (quadraticChar F) hid
    rw [quadraticChar_sq_eq_one hlhs_ne, mul_assoc, map_mul,
      quadraticChar_one_sub_mul_one_add_sigma hn hcard hx₀bot, hx₀S.2] at hχ
    exact ⟨ht0, by linear_combination -hχ⟩
  have hχ_t₀c : quadraticChar F (t₀ - c) = 1 := by
    have hsq : t₀ - c = (x₀ ^ m) ^ 2 := by
      have h1 : t₀ - c = x₀ * v₀ := by dsimp [t₀, c]; ring
      rw [h1]; dsimp [v₀]; rw [← pow_succ', show 3 ^ (ℓ + 1) + 1 = m * 2 by omega, pow_mul]
    rw [hsq]; exact quadraticChar_sq_eq_one (pow_ne_zero m hx₀S.1)
  have hprod_c : (t₀ - c) * ((tp - c) * (tm - c)) = -d * c := by
    have hPc := hP_fac c
    rw [sub_self, zero_pow (by decide), mul_zero, sub_zero, zero_sub] at hPc
    linear_combination -hPc
  have hχ_ndc : quadraticChar F (-d * c) = -1 := by
    have hb1_ne : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
    set k : ℕ := (3 ^ (ℓ + 1) + 3) / 2
    have hk2 : 3 + 3 ^ (ℓ + 1) = k * 2 := by
      rcases Odd.pow (n := ℓ + 1) (by decide : Odd 3) with ⟨q, hq⟩; omega
    have hdc_sq : -d * c = (-1) * ((b - 1) ^ k) ^ 2 := by
      rw [hd_pow, hc_pow, neg_mul, ← pow_add, hk2, pow_mul]; ring
    rw [hdc_sq, map_mul, quadraticChar_neg_one_char_three hn hcard,
      quadraticChar_sq_eq_one (pow_ne_zero k hb1_ne), mul_one]
  have hχ_prod : quadraticChar F ((tp - c) * (tm - c)) = -1 := by
    have hχ := congrArg (quadraticChar F) hprod_c
    rw [map_mul, hχ_t₀c, one_mul, hχ_ndc] at hχ; exact hχ
  have htc_ne : tp - c ≠ 0 := fun h ↦ by
    rw [h, zero_mul, quadraticChar_zero] at hχ_prod; exact absurd hχ_prod (by decide)
  have hex_eps : ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
      quadraticChar F ((v₀ * x₀ - 1 + ε * δ) - c) = 1 ∧
      quadraticChar F ((v₀ * x₀ - 1 - ε * δ) - c) = -1 := by
    rcases quadraticChar_dichotomy htc_ne with hχp | hχp
    · refine ⟨1, Or.inl rfl, by simpa [tp] using hχp, ?_⟩
      rw [map_mul, hχp, one_mul] at hχ_prod; simpa [tm, sub_eq_add_neg] using hχ_prod
    · refine ⟨-1, Or.inr rfl, ?_, by simpa [tp, sub_eq_add_neg] using hχp⟩
      rw [map_mul, hχp] at hχ_prod
      have hχm : quadraticChar F (tm - c) = 1 := by linear_combination -hχ_prod
      simpa [tm, sub_eq_add_neg] using hχm
  obtain ⟨ε, hε, hχ_t₁c, hχ_t₂c⟩ := hex_eps
  set t₁ : F := v₀ * x₀ - 1 + ε * δ
  set t₂ : F := v₀ * x₀ - 1 - ε * δ
  have ht₁₂_set : ∀ t : F, (t = tp ∨ t = tm) ↔ (t = t₁ ∨ t = t₂) := fun t ↦ by
    rcases hε with rfl | rfl <;> simp [t₁, t₂, tp, tm, sub_eq_add_neg, or_comm]
  have hQt₁ : t₁ ^ 2 - (1 - v₀ * x₀) * t₁ + (x₀ - v₀) ^ 2 = 0 := by
    rw [hQ_fac]; rcases (ht₁₂_set t₁).mpr (Or.inl rfl) with h | h <;> simp [h]
  obtain ⟨ht₁_ne, hχ_t₁⟩ := hQ_zero_ne t₁ hQt₁
  have ht₁_ne_t₀ : t₁ ≠ t₀ := fun heq ↦ hQ_t₀_ne <| by
    rw [← heq]; rcases (ht₁₂_set t₁).mpr (Or.inl rfl) with h | h <;> simp [h]
  have hsε : ε ^ (3 ^ (ℓ + 1)) = ε := by
    rcases hε with rfl | rfl
    · exact one_pow _
    · exact (Odd.neg_pow (Odd.pow (by decide : Odd 3)) 1).trans (by simp)
  have hst₁ : t₁ ^ (3 ^ (ℓ + 1)) = t₁ * (t₁ - c) + d := by
    have lhs_eq : t₁ ^ (3 ^ (ℓ + 1)) = x₀ ^ 3 * v₀ - 1 + ε * (1 - x₀ ^ 2) * δ := by
      dsimp [t₁]
      rw [add_pow_three_pow, sub_pow_three_pow, mul_pow, mul_pow, hsv₀, one_pow, hsε, hsδ]; ring
    rw [lhs_eq]; dsimp [t₁, c, d] at hQt₁ ⊢
    linear_combination -hQt₁ - x₀ * v₀ * three_eq_zero_in_F (F := F) +
      x₀ ^ 3 * v₀ * three_eq_zero_in_F (F := F)
  have hPt₁ : (t₁ - c) ^ 2 = t₁ * t₁ ^ (3 ^ (ℓ + 1)) := by
    have hP0 := hP_fac t₁
    have hrhs0 : -(t₁ - t₀) * (t₁ - tp) * (t₁ - tm) = 0 := by
      rcases (ht₁₂_set t₁).mpr (Or.inl rfl) with h | h <;> simp [h]
    rw [hrhs0] at hP0; rw [hst₁]; linear_combination hP0
  rcases (quadraticChar_one_iff_isSquare ht₁_ne).mp hχ_t₁ with ⟨x₁, hx₁_sq⟩
  have hx₁_sq' : x₁ ^ 2 = t₁ := by rw [sq, ← hx₁_sq]
  have hx₁0 : x₁ ≠ 0 := fun h ↦ ht₁_ne (by simp [← hx₁_sq', h])
  have htc_sq_x₁ : (t₁ - c) ^ 2 = (x₁ * x₁ ^ (3 ^ (ℓ + 1))) ^ 2 := by
    rw [hPt₁, ← hx₁_sq', mul_pow, pow_right_comm x₁ 2]
  have hχ_x₁s : quadraticChar F (x₁ * x₁ ^ (3 ^ (ℓ + 1))) = 1 := by
    have hsq : x₁ * x₁ ^ (3 ^ (ℓ + 1)) = (x₁ ^ m) ^ 2 := by
      rw [← pow_succ', show 3 ^ (ℓ + 1) + 1 = m * 2 by omega, pow_mul]
    rw [hsq]; exact quadraticChar_sq_eq_one (pow_ne_zero m hx₁0)
  have htc_eq_x₁s : t₁ - c = x₁ * x₁ ^ (3 ^ (ℓ + 1)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp htc_sq_x₁ with hpos | hneg
    · exact hpos
    · exfalso
      have hχ := congrArg (quadraticChar F) hneg
      rw [hχ_t₁c, show -(x₁ * x₁ ^ (3 ^ (ℓ + 1))) = (-1) * (x₁ * x₁ ^ (3 ^ (ℓ + 1))) by ring,
        map_mul, quadraticChar_neg_one_char_three hn hcard, hχ_x₁s, mul_one] at hχ
      exact absurd hχ (by decide)
  have hg_x₁ : dhkmMap F ℓ x₁ = b := by
    apply sigma_inj (k := ℓ + 1)
    have hsu₁ : (x₁ ^ (3 ^ ℓ)) ^ (3 ^ (ℓ + 1)) = x₁ := sigma_apply_u hn hcard x₁
    have h1 : (dhkmMap F ℓ x₁) ^ (3 ^ (ℓ + 1)) = x₁ ^ 2 - x₁ * x₁ ^ (3 ^ (ℓ + 1)) + 1 := by
      rw [dhkmMap_eq_trinomial ℓ x₁, add_pow_three_pow, sub_pow_three_pow, mul_pow,
        pow_right_comm (x₁ ^ (3 ^ ℓ)) 2, hsu₁, one_pow]
    have h2 : b ^ (3 ^ (ℓ + 1)) = c + 1 := by rw [hc_pow, sub_pow_three_pow, one_pow]; ring
    rw [h1, h2, hx₁_sq']; linear_combination htc_eq_x₁s
  have hx₁S : x₁ ∈ dhkmSetS F := mem_dhkmSetS_of_dhkmMap_eq hn hcard hx₀ hg_x₁
  have hnx₀S : -x₀ ∈ dhkmSetS F := mem_dhkmSetS_of_dhkmMap_eq hn hcard hx₀ (dhkmMap_neg ℓ x₀)
  have hnx₁S : -x₁ ∈ dhkmSetS F :=
    mem_dhkmSetS_of_dhkmMap_eq hn hcard hx₀ ((dhkmMap_neg ℓ x₁).trans hg_x₁)
  have hset : ((dhkmSetS F).filter fun x ↦ dhkmMap F ℓ x = b) = {x₀, -x₀, x₁, -x₁} := by
    ext x; simp only [mem_filter, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxS, hgx⟩
      have hx_ne : x ≠ 0 := (mem_dhkmSetS.mp hxS).1
      have hχ_xc : quadraticChar F (x ^ 2 - c) = 1 := by
        have hsu : (x ^ (3 ^ ℓ)) ^ (3 ^ (ℓ + 1)) = x := sigma_apply_u hn hcard x
        have htr : (x ^ (3 ^ ℓ)) ^ 2 - x ^ (3 ^ ℓ) * x = b - 1 := by
          linear_combination -(dhkmMap_eq_trinomial ℓ x) + hgx
        have hs := congrArg (fun z : F ↦ z ^ (3 ^ (ℓ + 1))) htr
        rw [sub_pow_three_pow, mul_pow, pow_right_comm (x ^ (3 ^ ℓ)) 2, hsu, ← hc_pow] at hs
        have hxc : x ^ 2 - c = (x ^ m) ^ 2 := by
          have h1 : x ^ 2 - c = x * x ^ (3 ^ (ℓ + 1)) := by linear_combination hs
          rw [h1, ← pow_succ', show 3 ^ (ℓ + 1) + 1 = m * 2 by omega, pow_mul]
        rw [hxc]; exact quadraticChar_sq_eq_one (pow_ne_zero m hx_ne)
      rcases sq_satisfies_cubic_of_dhkmMap_eq hn hcard hgx with hsq0 | hQx
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq0 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rw [hQ_fac, mul_eq_zero, sub_eq_zero, sub_eq_zero, ht₁₂_set] at hQx
        rcases hQx with hsq1 | hsq2
        · rw [← hx₁_sq'] at hsq1
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · exfalso; rw [hsq2, hχ_t₂c] at hχ_xc; exact absurd hχ_xc (by decide)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hx₀, rfl⟩
      · exact ⟨hnx₀S, dhkmMap_neg ℓ x₀⟩
      · exact ⟨hx₁S, hg_x₁⟩
      · exact ⟨hnx₁S, (dhkmMap_neg ℓ x₁).trans hg_x₁⟩
  have hne0 : x₀ ≠ -x₀ :=
    fun h ↦ hx₀S.1 (mul_left_cancel₀ two_ne_zero_in_F (by linear_combination h))
  have hne1 : x₁ ≠ -x₁ :=
    fun h ↦ hx₁0 (mul_left_cancel₀ two_ne_zero_in_F (by linear_combination h))
  have hsq_ne : ∀ y z : F, y ^ 2 = t₀ → z ^ 2 = t₁ → y ≠ z :=
    fun y z hy hz h ↦ ht₁_ne_t₀ (hz.symm.trans (h ▸ hy))
  rw [hset,
    card_insert_of_notMem (by
      simp [hne0, hsq_ne x₀ x₁ rfl hx₁_sq', hsq_ne x₀ (-x₁) rfl (by rw [neg_sq, hx₁_sq'])]),
    card_insert_of_notMem (by
      simp [hsq_ne (-x₀) x₁ (by rw [neg_sq]) hx₁_sq',
        hsq_ne (-x₀) (-x₁) (by rw [neg_sq]) (by rw [neg_sq, hx₁_sq'])]),
    card_insert_of_notMem (by simp [hne1]), card_singleton]

/-- Complete statement of the Dobbertin-Helleseth-Kumar-Martinsen power-difference lemma over a
finite field $F$ of cardinality $3^n$ ($n$ odd):
(1) `dhkmMap` maps $S \to P$, $S' \to P'$, and $\mathbb{F}_3 \to \{1\}$;
(2) `dhkmMap` is $4$-to-$1$ on $S$ and $2$-to-$1$ on $S'$. -/
theorem dhkm_lemma [DecidableEq F] {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) :
    let ℓ := (n - 1) / 2
    ((∀ x ∈ dhkmSetS F, dhkmMap F ℓ x ∈ dhkmSetP F ℓ) ∧
      (∀ x ∈ dhkmSetS' F, dhkmMap F ℓ x ∈ dhkmSetP' F ℓ) ∧
      (∀ x ∈ (⊥ : Subfield F), dhkmMap F ℓ x = 1)) ∧
    ((∀ x₀ ∈ dhkmSetS F,
        ((dhkmSetS F).filter fun x ↦ dhkmMap F ℓ x = dhkmMap F ℓ x₀).card = 4) ∧
      (∀ x₀ ∈ dhkmSetS' F,
        ((dhkmSetS' F).filter fun x ↦ dhkmMap F ℓ x = dhkmMap F ℓ x₀).card = 2)) :=
  ⟨⟨fun _ hx ↦ dhkmMap_mem_dhkmSetP hn hcard hx,
    fun _ hx ↦ dhkmMap_mem_dhkmSetP' hn hcard hx,
    fun _ hx ↦ dhkmMap_eq_one_of_mem_bot _ hx⟩,
   ⟨fun _ hx₀ ↦ card_filter_dhkmSetS_dhkmMap_eq hn hcard hx₀,
    fun _ hx₀ ↦ card_filter_dhkmSetS'_dhkmMap_eq hn hcard hx₀⟩⟩

end DHKMLemma

section DifferentialCountsAndSpectrum

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

private lemma welch_inv_mul_identity {n : ℕ} (hn : Odd n) :
    (2 * 3 ^ ((n - 1) / 2) + 1) * (2 * 3 ^ ((n - 1) / 2 + 1) - 3) = 4 * (3 ^ n - 1) + 1 := by
  set ℓ := (n - 1) / 2
  have h3n : 3 ^ n = 3 * (3 ^ ℓ) ^ 2 := by
    have h2l : n = 2 * ℓ + 1 := by rcases hn with ⟨k, rfl⟩; omega
    rw [h2l, pow_add, pow_one, mul_comm 2 ℓ, pow_mul, mul_comm]
  have h3l1 : 3 ^ (ℓ + 1) = 3 * 3 ^ ℓ := by rw [pow_succ, mul_comm]
  have hpos : 1 ≤ 3 ^ ℓ := Nat.one_le_pow ℓ 3 (by decide)
  rw [h3n, h3l1]
  zify [show 3 ≤ 2 * (3 * 3 ^ ℓ) by omega, show 1 ≤ 3 * (3 ^ ℓ) ^ 2 by nlinarith]
  ring

private lemma welch_gcd_eq_one {n : ℕ} (hn : Odd n) :
    Nat.gcd (2 * 3 ^ ((n - 1) / 2) + 1) (3 ^ n - 1) = 1 := by
  set r := 2 * 3 ^ ((n - 1) / 2) + 1
  set e := 2 * 3 ^ ((n - 1) / 2 + 1) - 3
  have hid : r * e = 4 * (3 ^ n - 1) + 1 := welch_inv_mul_identity hn
  apply Nat.dvd_one.mp
  have hdvd1 : Nat.gcd r (3 ^ n - 1) ∣ r * e := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) e
  have hdvd2 : Nat.gcd r (3 ^ n - 1) ∣ 4 * (3 ^ n - 1) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 4
  have hdvd_diff := Nat.dvd_sub hdvd1 hdvd2
  rwa [hid, Nat.add_sub_cancel_left] at hdvd_diff

omit [CharP F 3] in
private lemma welch_pow_inv {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (z : F) :
    (z ^ (2 * 3 ^ ((n - 1) / 2) + 1)) ^ (2 * 3 ^ ((n - 1) / 2 + 1) - 3) = z ∧
      (z ^ (2 * 3 ^ ((n - 1) / 2 + 1) - 3)) ^ (2 * 3 ^ ((n - 1) / 2) + 1) = z := by
  set r := 2 * 3 ^ ((n - 1) / 2) + 1
  set e := 2 * 3 ^ ((n - 1) / 2 + 1) - 3
  have hid : r * e = 4 * (3 ^ n - 1) + 1 := welch_inv_mul_identity hn
  have hre : z ^ (r * e) = z := by
    by_cases hz : z = 0
    · subst hz; rw [hid]; exact zero_pow (by positivity)
    · rw [hid, pow_add, pow_one, mul_comm 4, pow_mul, ← hcard,
        FiniteField.pow_card_sub_one_eq_one z hz, one_pow, one_mul]
  exact ⟨by rw [← pow_mul, hre], by rw [← pow_mul, mul_comm e r, hre]⟩

private lemma welch_exp_odd (ℓ : ℕ) : Odd (2 * 3 ^ (ℓ + 1) - 3) := by
  have hge : 6 ≤ 2 * 3 ^ (ℓ + 1) := by
    have := Nat.one_le_pow ℓ 3 (by decide); rw [pow_succ]; omega
  exact ⟨3 ^ (ℓ + 1) - 2, by omega⟩

private lemma sub_one_mem_dhkmSetS'_of_mem_quadPairSet_false_false {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) {x : F} (hx : x ∈ quadPairSet F false false) :
    x - 1 ∈ dhkmSetS' F := by
  classical
  rw [mem_quadPairSet, quadSign_false] at hx; rw [mem_dhkmSetS']
  have hx1_ne : x - 1 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h, show (1 : F) + 1 = -1 by linear_combination three_eq_zero_in_F (F := F),
      quadraticChar_neg_one_char_three hn hcard] at hx
    exact absurd hx.2 (by decide)
  have hsq : (x - 1) ^ 2 - 1 = x * (x + 1) := by
    linear_combination -x * three_eq_zero_in_F (F := F)
  exact ⟨hx1_ne, by rw [hsq, map_mul, hx.1, hx.2, mul_one]⟩

private lemma subsingleton_quadPairSet_false_false_welch {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) (c : F) :
    Set.Subsingleton {x : F |
      x ∈ quadPairSet F false false ∧ (x + 1) ^ (2 * 3 ^ ((n - 1) / 2) + 1) -
        x ^ (2 * 3 ^ ((n - 1) / 2) + 1) = c} := by
  classical
  set ℓ := (n - 1) / 2
  rintro x₁ ⟨hx₁, heq₁⟩ x₂ ⟨hx₂, heq₂⟩
  have hy₁ := sub_one_mem_dhkmSetS'_of_mem_quadPairSet_false_false hn hcard hx₁
  have hg : dhkmMap F ℓ (x₂ - 1) = dhkmMap F ℓ (x₁ - 1) := by
    rw [dhkmMap_sub_one_eq, dhkmMap_sub_one_eq, heq₁, heq₂]
  rcases eq_or_eq_neg_of_dhkmMap_eq_of_mem_dhkmSetS' hn hcard hy₁ hg with hpos | hneg
  · linear_combination -hpos
  · exfalso
    have hx₂_eq : x₂ = -(x₁ + 1) := by
      linear_combination hneg + three_eq_zero_in_F (F := F)
    rw [mem_quadPairSet, quadSign_false] at hx₁ hx₂
    have hχ₂ := hx₂.1
    rw [hx₂_eq, show -(x₁ + 1) = (-1) * (x₁ + 1) by ring, map_mul,
      quadraticChar_neg_one_char_three hn hcard, hx₁.2, mul_one] at hχ₂
    exact absurd hχ₂ (by decide)

/-- Over a finite field $F$ of cardinality $3^n$ ($n$ odd) with $\ell = (n - 1) / 2$, the
differential count on $S_{00}$ satisfies $D_{00}(b) \le 1$ for every $b \in F^\times$. -/
theorem diffPairCount_false_false_welch_le_one {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) {b : F} (hb : b ≠ 0) :
    diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) false false b ≤ 1 :=
  diffPairCount_false_false_le_one (card_mod_four_eq_three_of_odd hn hcard)
    (fun c _ ↦ subsingleton_quadPairSet_false_false_welch hn hcard c) hb

/-- Forward implication of the $S_{00}$ character lemma for $r = 2 \cdot 3^\ell + 1$: if
$D_{00}(b) = 1$ ($b \in F^\times$), then $\chi(b(b^{2 \cdot 3^{\ell + 1} - 3} + 1)) = 1$. -/
theorem quadraticChar_eq_one_of_diffPairCount_false_false_welch_eq_one [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) {b : F} (hb : b ≠ 0)
    (hD00 : diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) false false b = 1) :
    quadraticChar F (b * (b ^ (2 * 3 ^ ((n - 1) / 2 + 1) - 3) + 1)) = 1 := by
  set ℓ := (n - 1) / 2; set r := 2 * 3 ^ ℓ + 1; set e := 2 * 3 ^ (ℓ + 1) - 3
  rw [diffPairCount_eq_card] at hD00
  rcases card_pos.mp (hD00.symm ▸ zero_lt_one) with ⟨x, hx⟩
  rw [mem_filter] at hx
  have hx00 := (mem_quadPairSet F).mp hx.1; rw [quadSign_false] at hx00
  have hgx : dhkmMap F ℓ (x - 1) = -b := by
    have hf1 : unitBinomialMap F r (x + 1) = -(x + 1) ^ r := by
      rw [unitBinomialMap_apply, hx00.2, Int.cast_one]
      linear_combination (x + 1) ^ r * three_eq_zero_in_F (F := F)
    have hf0 : unitBinomialMap F r x = -x ^ r := by
      rw [unitBinomialMap_apply, hx00.1, Int.cast_one]
      linear_combination x ^ r * three_eq_zero_in_F (F := F)
    rw [dhkmMap_sub_one_eq]; linear_combination -hx.2 + hf1 - hf0
  have hnbP' : -b ∈ dhkmSetP' F ℓ := hgx ▸ dhkmMap_mem_dhkmSetP' hn hcard
    (sub_one_mem_dhkmSetS'_of_mem_quadPairSet_false_false hn hcard hx.1)
  rw [mem_dhkmSetP'] at hnbP'
  have hexp_z : (3 : ℤ) - 2 * 3 ^ (ℓ + 1) = -(e : ℤ) := by
    dsimp [e]
    have hge : 3 ≤ 2 * 3 ^ (ℓ + 1) := by
      have := Nat.one_le_pow ℓ 3 (by decide); rw [pow_succ]; omega
    zify [hge]; ring
  have he_odd : Odd e := welch_exp_odd ℓ
  have hzpow_nb : (-b) ^ ((3 : ℤ) - 2 * 3 ^ (ℓ + 1)) - 1 = -((b ^ e + 1) / b ^ e) := by
    rw [hexp_z, zpow_neg, zpow_natCast, he_odd.neg_pow]
    have hbe0 : b ^ e ≠ 0 := pow_ne_zero e hb
    field_simp; ring
  rw [hzpow_nb, show -((b ^ e + 1) / b ^ e) = (-1) * ((b ^ e + 1) / b ^ e) by ring,
    map_mul, quadraticChar_neg_one_char_three hn hcard, quadraticChar_div,
    quadraticChar_pow_odd hb he_odd] at hnbP'
  rw [map_mul]; linear_combination -hnbP'

/-- Universal counterexample to the converse of the $S_{00}$ character lemma: for every finite
field $F$ of cardinality $3^n$ with $n \ge 3$ odd and $\ell = (n - 1) / 2$, there exists
$b \in F^\times$ satisfying $\chi(b(b^{2 \cdot 3^{\ell + 1} - 3} + 1)) = 1$ while
$D_{00}(b) = 0$. -/
theorem exists_diffPairCount_false_false_welch_converse_counterexample [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) :
    ∃ b : F, b ≠ 0 ∧
      quadraticChar F (b * (b ^ (2 * 3 ^ ((n - 1) / 2 + 1) - 3) + 1)) = 1 ∧
      diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) false false b = 0 := by
  set ℓ := (n - 1) / 2; set r := 2 * 3 ^ ℓ + 1; set e := 2 * 3 ^ (ℓ + 1) - 3
  have hcard4 : Fintype.card F % 4 = 3 := card_mod_four_eq_three_of_odd hn hcard
  have hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, welch_gcd_eq_one hn]; exact one_dvd 2
  have hcard_tt : (quadPairSet F true true).card = (3 ^ n - 3) / 4 := by
    have hd := diffPairCount_true_true_zero hcard4 1
    rw [diffPairCount_eq_card, hcard] at hd
    have hfilt : (quadPairSet F true true).filter
        (fun x : F ↦ unitBinomialMap F 1 (x + 1) - unitBinomialMap F 1 x = 0) =
        quadPairSet F true true := by
      rw [filter_eq_self]; intro x hx; rw [mem_quadPairSet, quadSign_true] at hx
      rw [unitBinomialMap_apply, unitBinomialMap_apply, hx.1, hx.2]; simp
    rwa [hfilt] at hd
  have hcard_ff : (quadPairSet F false false).card = (3 ^ n - 3) / 4 := by
    rw [← hcard_tt]
    refine Finset.card_bij (fun x _ ↦ -x - 1) ?_ (fun x₁ _ x₂ _ h ↦ by linear_combination -h) ?_
    · intro x hx; rw [mem_quadPairSet, quadSign_false] at hx
      rw [mem_quadPairSet, quadSign_true]
      exact ⟨by rw [show -x - 1 = (-1) * (x + 1) by ring, map_mul,
          quadraticChar_neg_one_char_three hn hcard, hx.2, mul_one],
        by rw [show -x - 1 + 1 = (-1) * x by ring, map_mul,
          quadraticChar_neg_one_char_three hn hcard, hx.1, mul_one]⟩
    · intro y hy; rw [mem_quadPairSet, quadSign_true] at hy
      refine ⟨-y - 1, mem_quadPairSet _ |>.mpr ?_, by ring⟩
      rw [quadSign_false]
      exact ⟨by rw [show -y - 1 = (-1) * (y + 1) by ring, map_mul,
          quadraticChar_neg_one_char_three hn hcard, hy.2]; ring,
        by rw [show -y - 1 + 1 = (-1) * y by ring, map_mul,
          quadraticChar_neg_one_char_three hn hcard, hy.1]; ring⟩
  set A : Finset F := univ.filter fun b : F ↦ b ≠ 0 ∧ diffPairCount F r false false b = 1
  set B : Finset F := univ.filter fun b : F ↦ b ≠ 0 ∧ quadraticChar F (b * (b ^ e + 1)) = 1
  have hcard_A : A.card = (3 ^ n - 3) / 4 := by
    rw [← hcard_ff]
    refine (Finset.card_bij (fun x _ ↦ unitBinomialMap F r (x + 1) - unitBinomialMap F r x)
      ?_ ?_ ?_).symm
    · intro x hx
      set b := unitBinomialMap F r (x + 1) - unitBinomialMap F r x
      have hb0 : b ≠ 0 := fun h0 ↦ by
        have hd0 := diffPairCount_false_false_zero hcard4 hgcd
        rw [diffPairCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem] at hd0
        exact hd0 x (mem_filter.mpr ⟨hx, h0⟩)
      have hle := diffPairCount_false_false_welch_le_one hn hcard hb0
      have hpos : 1 ≤ diffPairCount F r false false b := by
        rw [diffPairCount_eq_card]
        exact Nat.succ_le_iff.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)
      exact mem_filter.mpr ⟨mem_univ _, hb0, le_antisymm hle hpos⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      set b := unitBinomialMap F r (x₁ + 1) - unitBinomialMap F r x₁
      have hb0 : b ≠ 0 := fun h0 ↦ by
        have hd0 := diffPairCount_false_false_zero hcard4 hgcd
        rw [diffPairCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem] at hd0
        exact hd0 x₁ (mem_filter.mpr ⟨hx₁, h0⟩)
      have hle := diffPairCount_false_false_welch_le_one hn hcard hb0
      rw [diffPairCount_eq_card, card_le_one] at hle
      exact hle x₁ (mem_filter.mpr ⟨hx₁, rfl⟩) x₂ (mem_filter.mpr ⟨hx₂, heq.symm⟩)
    · intro b hb; rw [mem_filter] at hb
      have h1 := hb.2.2; rw [diffPairCount_eq_card] at h1
      rcases card_pos.mp (h1.symm ▸ zero_lt_one) with ⟨x, hx⟩
      rw [mem_filter] at hx; exact ⟨x, hx.1, hx.2⟩
  have hcard_B : B.card = 2 * ((3 ^ n - 3) / 4) := by
    have hdisj : Disjoint (quadPairSet F false false) (quadPairSet F true true) := by
      rw [disjoint_left]; intro z hz₁ hz₂
      rw [mem_quadPairSet, quadSign_false] at hz₁; rw [mem_quadPairSet, quadSign_true] at hz₂
      exact absurd (hz₁.1.symm.trans hz₂.1) (by decide)
    have hcard_u : (quadPairSet F false false ∪ quadPairSet F true true).card =
        2 * ((3 ^ n - 3) / 4) := by
      rw [card_union_of_disjoint hdisj, hcard_ff, hcard_tt, two_mul]
    rw [← hcard_u]
    have hr_odd : Odd r := ⟨3 ^ ℓ, rfl⟩
    refine (Finset.card_bij (fun z _ ↦ z ^ r) ?_ ?_ ?_).symm
    · intro z hz
      have hz0 : z ≠ 0 := by rintro rfl; simp [mem_quadPairSet] at hz
      rw [mem_filter]
      refine ⟨mem_univ _, pow_ne_zero r hz0, ?_⟩
      rw [map_mul, quadraticChar_pow_odd hz0 hr_odd, (welch_pow_inv hn hcard z).1]
      rw [mem_union, mem_quadPairSet, mem_quadPairSet, quadSign_false, quadSign_true] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
    · intro z₁ _ z₂ _ heq
      have h := congrArg (fun w : F ↦ w ^ e) heq
      rwa [(welch_pow_inv hn hcard z₁).1, (welch_pow_inv hn hcard z₂).1] at h
    · intro b hb; rw [mem_filter] at hb
      have hz_r : (b ^ e) ^ r = b := (welch_pow_inv hn hcard b).2
      have hz0 : b ^ e ≠ 0 := pow_ne_zero e hb.2.1
      have hz1 : b ^ e + 1 ≠ 0 := fun h0 ↦ by
        have h := hb.2.2; rw [h0, mul_zero, quadraticChar_zero] at h; exact absurd h (by decide)
      have hχb : quadraticChar F (b ^ e) = quadraticChar F b :=
        quadraticChar_pow_odd hb.2.1 (welch_exp_odd ℓ)
      refine ⟨b ^ e, ?_, hz_r⟩
      have hprod : quadraticChar F (b ^ e) * quadraticChar F (b ^ e + 1) = 1 := by
        rw [hχb, ← map_mul]; exact hb.2.2
      rw [mem_union, mem_quadPairSet, mem_quadPairSet, quadSign_false, quadSign_true]
      rcases quadraticChar_dichotomy hz0 with h1 | hm1 <;>
        rcases quadraticChar_dichotomy hz1 with h2 | hm2
      · exact Or.inl ⟨h1, h2⟩
      · rw [h1, hm2] at hprod; exact absurd hprod (by decide)
      · rw [hm1, h2] at hprod; exact absurd hprod (by decide)
      · exact Or.inr ⟨hm1, hm2⟩
  have hlt : A.card < B.card := by
    have h27 : 27 ≤ 3 ^ n :=
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn3
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨b, hbB, hbA⟩
  rw [mem_filter] at hbB hbA
  have hle : diffPairCount F r false false b ≤ 1 :=
    diffPairCount_false_false_welch_le_one hn hcard hbB.2.1
  have hne1 : diffPairCount F r false false b ≠ 1 := fun h1 ↦ hbA ⟨mem_univ _, hbB.2.1, h1⟩
  exact ⟨b, hbB.2.1, hbB.2.2, by omega⟩

/-- Concrete counterexample on $\mathbb{F}_{27} = \mathrm{GaloisField}\; 3\; 3$ ($n = 3, \ell = 1$)
to the converse of the $S_{00}$ character lemma: there exists $b \in \mathbb{F}_{27}^\times$ with
$\chi(b(b^{2 \cdot 3^2 - 3} + 1)) = 1$ and $D_{00}(b) = 0$. -/
theorem exists_galoisField_three_three_welch_converse_counterexample :
    let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
    let _ : DecidableEq (GaloisField 3 3) := Classical.decEq (GaloisField 3 3)
    ∃ b : GaloisField 3 3, b ≠ 0 ∧
      quadraticChar (GaloisField 3 3) (b * (b ^ (2 * 3 ^ 2 - 3) + 1)) = 1 ∧
      diffPairCount (GaloisField 3 3) (2 * 3 ^ 1 + 1) false false b = 0 := by
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  let _ : DecidableEq (GaloisField 3 3) := Classical.decEq (GaloisField 3 3)
  have hcard : Fintype.card (GaloisField 3 3) = 3 ^ 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 3 (by decide)]
  exact exists_diffPairCount_false_false_welch_converse_counterexample
    (F := GaloisField 3 3) (n := 3) ⟨1, rfl⟩ (le_refl 3) hcard

/-- Characterization of $D_{01}(b) = 1$ for $r = 2 \cdot 3^\ell + 1$ over a finite field $F$ of
cardinality $3^n$ ($n$ odd, $\ell = (n - 1) / 2$). -/
theorem diffPairCount_false_true_welch_eq_one_iff [DecidableEq F] {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) (b : F) :
    diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) false true b = 1 ↔
      quadraticChar F b = 1 ∧
        quadraticChar F (b ^ (2 * 3 ^ ((n - 1) / 2 + 1) - 3) + 1) = -1 := by
  set ℓ := (n - 1) / 2; set r := 2 * 3 ^ ℓ + 1; set e := 2 * 3 ^ (ℓ + 1) - 3
  have hcard4 : Fintype.card F % 4 = 3 := card_mod_four_eq_three_of_odd hn hcard
  have hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, welch_gcd_eq_one hn]; exact one_dvd 2
  have hle1 : diffPairCount F r false true b ≤ 1 :=
    (Nat.le_add_right _ _).trans (diffPairCount_false_true_add_true_false_le_one hcard4 hgcd b)
  have hf_on_01 : ∀ {x : F}, x ∈ quadPairSet F false true →
      unitBinomialMap F r (x + 1) - unitBinomialMap F r x = x ^ r := by
    intro x hx; rw [mem_quadPairSet, quadSign_false, quadSign_true] at hx
    rw [unitBinomialMap_apply, unitBinomialMap_apply, hx.1, hx.2]
    simp only [Int.cast_neg, Int.cast_one, add_neg_cancel, mul_zero, zero_sub]
    linear_combination -x ^ r * three_eq_zero_in_F (F := F)
  constructor
  · intro h1; rw [diffPairCount_eq_card] at h1
    rcases card_pos.mp (h1.symm ▸ zero_lt_one) with ⟨x, hx⟩
    rw [mem_filter] at hx
    have hxr : x ^ r = b := (hf_on_01 hx.1).symm.trans hx.2
    obtain ⟨hχx, hχx1⟩ := (mem_quadPairSet F).mp hx.1
    rw [quadSign_false] at hχx; rw [quadSign_true] at hχx1
    have hbe : b ^ e = x := by rw [← hxr, (welch_pow_inv hn hcard x).1]
    exact ⟨by rw [← hxr, map_pow, hχx, one_pow], by rw [hbe, hχx1]⟩
  · rintro ⟨hχb, hχbe⟩
    set x : F := b ^ e
    have hxr : x ^ r = b := (welch_pow_inv hn hcard b).2
    have hχx : quadraticChar F x = 1 := by dsimp [x]; rw [map_pow, hχb, one_pow]
    have hx01 : x ∈ quadPairSet F false true := by
      rw [mem_quadPairSet, quadSign_false, quadSign_true]; exact ⟨hχx, hχbe⟩
    have hpos : 1 ≤ diffPairCount F r false true b := by
      rw [diffPairCount_eq_card]
      exact Nat.succ_le_iff.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx01, (hf_on_01 hx01).trans hxr⟩⟩)
    exact le_antisymm hle1 hpos

/-- Characterization of $D_{10}(b) = 1$ for $r = 2 \cdot 3^\ell + 1$ over a finite field $F$ of
cardinality $3^n$ ($n$ odd, $\ell = (n - 1) / 2$). -/
theorem diffPairCount_true_false_welch_eq_one_iff [DecidableEq F] {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) (b : F) :
    diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) true false b = 1 ↔
      quadraticChar F b = -1 ∧
        quadraticChar F (b ^ (2 * 3 ^ ((n - 1) / 2 + 1) - 3) + 1) = 1 := by
  set ℓ := (n - 1) / 2; set r := 2 * 3 ^ ℓ + 1; set e := 2 * 3 ^ (ℓ + 1) - 3
  have hr_odd : Odd r := ⟨3 ^ ℓ, rfl⟩
  have he_odd : Odd e := welch_exp_odd ℓ
  have hcard4 : Fintype.card F % 4 = 3 := card_mod_four_eq_three_of_odd hn hcard
  have hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, welch_gcd_eq_one hn]; exact one_dvd 2
  have hle1 : diffPairCount F r true false b ≤ 1 :=
    (Nat.le_add_left _ _).trans (diffPairCount_false_true_add_true_false_le_one hcard4 hgcd b)
  have hf_on_10 : ∀ {x : F}, x ∈ quadPairSet F true false →
      unitBinomialMap F r (x + 1) - unitBinomialMap F r x = (-(x + 1)) ^ r := by
    intro x hx; rw [mem_quadPairSet, quadSign_true, quadSign_false] at hx
    rw [unitBinomialMap_apply, unitBinomialMap_apply, hx.1, hx.2, hr_odd.neg_pow]
    simp only [Int.cast_neg, Int.cast_one, add_neg_cancel, mul_zero, sub_zero]
    linear_combination (x + 1) ^ r * three_eq_zero_in_F (F := F)
  constructor
  · intro h1; rw [diffPairCount_eq_card] at h1
    rcases card_pos.mp (h1.symm ▸ zero_lt_one) with ⟨x, hx⟩
    rw [mem_filter] at hx
    have hxr : (-(x + 1)) ^ r = b := (hf_on_10 hx.1).symm.trans hx.2
    obtain ⟨hχx, hχx1⟩ := (mem_quadPairSet F).mp hx.1
    rw [quadSign_true] at hχx; rw [quadSign_false] at hχx1
    have hbe : b ^ e = -(x + 1) := by rw [← hxr, (welch_pow_inv hn hcard (-(x + 1))).1]
    refine ⟨?_, ?_⟩
    · rw [← hxr, hr_odd.neg_pow, show -((x + 1) ^ r) = (-1) * (x + 1) ^ r by ring,
        map_mul, quadraticChar_neg_one_char_three hn hcard, map_pow, hχx1, one_pow, mul_one]
    · rw [hbe, show -(x + 1) + 1 = (-1) * x by ring, map_mul,
        quadraticChar_neg_one_char_three hn hcard, hχx]; ring
  · rintro ⟨hχb, hχbe⟩
    set x : F := -(b ^ e + 1)
    have hx1 : -(x + 1) = b ^ e := by dsimp [x]; ring
    have hxr : (-(x + 1)) ^ r = b := by rw [hx1, (welch_pow_inv hn hcard b).2]
    have hχx : quadraticChar F x = -1 := by
      dsimp [x]
      rw [show -(b ^ e + 1) = (-1) * (b ^ e + 1) by ring, map_mul,
        quadraticChar_neg_one_char_three hn hcard, hχbe, mul_one]
    have hχx1 : quadraticChar F (x + 1) = 1 := by
      rw [show x + 1 = (-1) * b ^ e by dsimp [x]; ring, map_mul,
        quadraticChar_neg_one_char_three hn hcard, map_pow, hχb, he_odd.neg_pow, one_pow]; ring
    have hx10 : x ∈ quadPairSet F true false := by
      rw [mem_quadPairSet, quadSign_true, quadSign_false]; exact ⟨hχx, hχx1⟩
    have hpos : 1 ≤ diffPairCount F r true false b := by
      rw [diffPairCount_eq_card]
      exact Nat.succ_le_iff.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx10, (hf_on_10 hx10).trans hxr⟩⟩)
    exact le_antisymm hle1 hpos

/-- Characterization of $D_{01}(b) + D_{10}(b) = 1$ for $r = 2 \cdot 3^\ell + 1$ over a finite
field $F$ of cardinality $3^n$ ($n$ odd, $\ell = (n - 1) / 2$). -/
theorem diffPairCount_false_true_add_true_false_welch_eq_one_iff [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (b : F) :
    diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) false true b +
        diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) true false b = 1 ↔
      quadraticChar F (b * (b ^ (2 * 3 ^ ((n - 1) / 2 + 1) - 3) + 1)) = -1 := by
  set ℓ := (n - 1) / 2; set r := 2 * 3 ^ ℓ + 1; set e := 2 * 3 ^ (ℓ + 1) - 3
  have hcard4 : Fintype.card F % 4 = 3 := card_mod_four_eq_three_of_odd hn hcard
  have hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, welch_gcd_eq_one hn]; exact one_dvd 2
  have hle1 := diffPairCount_false_true_add_true_false_le_one hcard4 hgcd b
  have hsum1 : diffPairCount F r false true b + diffPairCount F r true false b = 1 ↔
      diffPairCount F r false true b = 1 ∨ diffPairCount F r true false b = 1 := by omega
  rw [hsum1, diffPairCount_false_true_welch_eq_one_iff hn hcard b,
    diffPairCount_true_false_welch_eq_one_iff hn hcard b, map_mul]
  by_cases hb0 : b = 0
  · subst hb0; simp
  by_cases hbe0 : b ^ e + 1 = 0
  · rw [hbe0, quadraticChar_zero, mul_zero]; simp
  · rcases quadraticChar_dichotomy hb0 with hχ1 | hχ1 <;>
      rcases quadraticChar_dichotomy hbe0 with hχ2 | hχ2 <;>
      rw [hχ1, hχ2] <;> norm_num

private lemma diffPairCount_false_false_welch_two {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) :
    diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) false false 2 = 0 := by
  classical
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_in_F
  have hle1 := diffPairCount_false_false_welch_le_one hn hcard h2_ne
  by_contra hne0
  have heq1 : diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) false false 2 = 1 := by omega
  have hχ := quadraticChar_eq_one_of_diffPairCount_false_false_welch_eq_one hn hcard h2_ne heq1
  have h2pow : (2 : F) ^ (2 * 3 ^ ((n - 1) / 2 + 1) - 3) + 1 = 0 := by
    rw [two_eq_neg_one_in_F, (welch_exp_odd ((n - 1) / 2)).neg_pow, one_pow, neg_add_cancel]
  rw [h2pow, mul_zero, quadraticChar_zero] at hχ
  exact absurd hχ (by decide)

private lemma welch_disjoint_counts {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n)
    (b : F) (hb : b ≠ 0) :
    ¬ (diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) false false b = 1 ∧
      diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) false true b +
        diffPairCount F (2 * 3 ^ ((n - 1) / 2) + 1) true false b = 1) := by
  classical
  rintro ⟨h00, h0110⟩
  have h1 := quadraticChar_eq_one_of_diffPairCount_false_false_welch_eq_one hn hcard hb h00
  have hm1 := (diffPairCount_false_true_add_true_false_welch_eq_one_iff hn hcard b).mp h0110
  exact absurd (h1.symm.trans hm1) (by decide)

private lemma welch_locallyPN_core {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) :
    let f := unitBinomialMap F (2 * 3 ^ ((n - 1) / 2) + 1)
    IsLocallyPN f ∧
      (∀ b : F, b ≠ 0 → differentialCount f 1 b ≤ 1) ∧
      differentialUniformity f = (3 ^ n + 1) / 4 ∧
      differentialSpectrum f 0 = (3 ^ n - 3) / 4 := by
  have hcard4 := card_mod_four_eq_three_of_odd hn hcard
  have hr : 1 < 2 * 3 ^ ((n - 1) / 2) + 1 := by
    have := Nat.one_le_pow ((n - 1) / 2) 3 (by decide); omega
  have hgcd : Nat.gcd (2 * 3 ^ ((n - 1) / 2) + 1) (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, welch_gcd_eq_one hn]; exact one_dvd 2
  have h := isLocallyPN_of_diffPairCount hcard4 hr hgcd
    (fun c _ ↦ subsingleton_quadPairSet_false_false_welch hn hcard c)
    (diffPairCount_false_false_welch_two hn hcard)
    (welch_disjoint_counts hn hcard)
  rwa [hcard] at h

/-- Over a finite field $F$ of cardinality $3^n$ ($n$ odd), the Welch-type binomial
$F_{2 \cdot 3^\ell + 1}$ ($\ell = (n - 1) / 2$) is locally-PN. -/
theorem isLocallyPN_welchBinomial {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) :
    IsLocallyPN (unitBinomialMap F (2 * 3 ^ ((n - 1) / 2) + 1)) :=
  (welch_locallyPN_core hn hcard).1

/-- Over a finite field $F$ of cardinality $3^n$ ($n$ odd), the differential uniformity of
$F_{2 \cdot 3^\ell + 1}$ ($\ell = (n - 1) / 2$) equals $(3^n + 1) / 4$. -/
theorem differentialUniformity_welchBinomial {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) :
    differentialUniformity (unitBinomialMap F (2 * 3 ^ ((n - 1) / 2) + 1)) =
      (3 ^ n + 1) / 4 :=
  (welch_locallyPN_core hn hcard).2.2.1

omit [CharP F 3] in
/-- Over a finite field $F$ of cardinality $3^n$ ($n$ odd), the differential entry of
$F_{2 \cdot 3^\ell + 1}$ ($\ell = (n - 1) / 2$) at $(1, 0)$ equals $(3^n + 1) / 4$. -/
theorem differentialCount_welchBinomial_zero {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) :
    differentialCount (unitBinomialMap F (2 * 3 ^ ((n - 1) / 2) + 1)) 1 0 =
      (3 ^ n + 1) / 4 := by
  have hr : 1 < 2 * 3 ^ ((n - 1) / 2) + 1 := by
    have := Nat.one_le_pow ((n - 1) / 2) 3 (by decide); omega
  have hgcd : Nat.gcd (2 * 3 ^ ((n - 1) / 2) + 1) (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, welch_gcd_eq_one hn]; exact one_dvd 2
  have h := differentialCount_unitBinomialMap_zero (card_mod_four_eq_three_of_odd hn hcard) hr hgcd
  rwa [hcard] at h

/-- Over a finite field $F$ of cardinality $3^n$ ($n$ odd), the boomerang uniformity of
$F_{2 \cdot 3^\ell + 1}$ ($\ell = (n - 1) / 2$) is $0$. -/
theorem boomerangUniformity_welchBinomial {n : ℕ} (hn : Odd n)
    (hcard : Fintype.card F = 3 ^ n) :
    boomerangUniformity (unitBinomialMap F (2 * 3 ^ ((n - 1) / 2) + 1)) = 0 := by
  have hgcd_mem :
      Nat.gcd (2 * 3 ^ ((n - 1) / 2) + 1) (Fintype.card F - 1) ∈ ({1, 2} : Set ℕ) := by
    simp [hcard, welch_gcd_eq_one hn]
  exact (boomerangUniformity_eq_zero_iff (card_mod_four_eq_three_of_odd hn hcard) hgcd_mem).mpr
    (welch_locallyPN_core hn hcard).2.1

/-- Over a finite field $F$ of cardinality $3^n$ with $n \ge 3$ odd and $\ell = (n - 1) / 2$, the
differential spectrum of $F_{2 \cdot 3^\ell + 1}$ is three-valued with
$\omega_0 = (3^n - 3) / 4$, $\omega_1 = (3 \cdot 3^n - 1) / 4$, $\omega_{(3^n + 1) / 4} = 1$,
and $\omega_i = 0$ for all other $i$. -/
theorem differentialSpectrum_welchBinomial {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (hcard : Fintype.card F = 3 ^ n) :
    let f := unitBinomialMap F (2 * 3 ^ ((n - 1) / 2) + 1)
    differentialSpectrum f 0 = (3 ^ n - 3) / 4 ∧
      differentialSpectrum f 1 = (3 * 3 ^ n - 1) / 4 ∧
      differentialSpectrum f ((3 ^ n + 1) / 4) = 1 ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (3 ^ n + 1) / 4 → differentialSpectrum f i = 0 := by
  intro f
  have hcard3 : 3 < Fintype.card F := by
    have h27 : 27 ≤ 3 ^ n :=
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn3
    omega
  have hr : 1 < 2 * 3 ^ ((n - 1) / 2) + 1 := by
    have := Nat.one_le_pow ((n - 1) / 2) 3 (by decide); omega
  have hgcd : Nat.gcd (2 * 3 ^ ((n - 1) / 2) + 1) (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, welch_gcd_eq_one hn]; exact one_dvd 2
  have hspec := differentialSpectrum_of_locallyPN (card_mod_four_eq_three_of_odd hn hcard) hcard3
    hr hgcd (fun c _ ↦ subsingleton_quadPairSet_false_false_welch hn hcard c)
    (diffPairCount_false_false_welch_two hn hcard) (welch_disjoint_counts hn hcard)
  rwa [hcard] at hspec

/-- Combined differential and boomerang properties of $F_{2 \cdot 3^\ell + 1}$ over a finite field
$F$ of cardinality $3^n$ ($n \ge 3$ odd, $\ell = (n - 1) / 2$): $F_{2 \cdot 3^\ell + 1}$ is
locally-PN with $\delta_{F_{2 \cdot 3^\ell + 1}} = \delta_{F_{2 \cdot 3^\ell + 1}}(1, 0) =
(3^n + 1) / 4$, boomerang uniformity $0$, and three-valued differential spectrum. -/
theorem welchBinomial_properties {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (hcard : Fintype.card F = 3 ^ n) :
    let f := unitBinomialMap F (2 * 3 ^ ((n - 1) / 2) + 1)
    IsLocallyPN f ∧
      differentialUniformity f = (3 ^ n + 1) / 4 ∧
      differentialCount f 1 0 = (3 ^ n + 1) / 4 ∧
      boomerangUniformity f = 0 ∧
      differentialSpectrum f 0 = (3 ^ n - 3) / 4 ∧
      differentialSpectrum f 1 = (3 * 3 ^ n - 1) / 4 ∧
      differentialSpectrum f ((3 ^ n + 1) / 4) = 1 ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (3 ^ n + 1) / 4 → differentialSpectrum f i = 0) :=
  ⟨isLocallyPN_welchBinomial hn hcard,
   differentialUniformity_welchBinomial hn hcard,
   differentialCount_welchBinomial_zero hn hcard,
   boomerangUniformity_welchBinomial hn hcard,
   differentialSpectrum_welchBinomial hn hn3 hcard⟩

end DifferentialCountsAndSpectrum

end Papers.arxiv_2605_23224
