module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Benli, Cécile Dartyge, Charlotte
   Dombrowsky, Paul Pollack, Lola Thompson, "On the digits of the sum of proper divisors",
   arXiv:2607.18981, https://arxiv.org/abs/2607.18981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.ProperDivisors
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Shared Definitions for "On the digits of the sum of proper divisors"

Core definitions and foundational API for Benli–Dartyge–Dombrowsky–Pollack–Thompson,
*On the digits of the sum of proper divisors* (`arXiv:2607.18981`), proved under standard Lean
axioms:

* `missingDigitsSet` ($\mathcal{W}_{\mathcal{D}}$), `missingDigitsUpTo`
  ($\mathcal{W}_{\mathcal{D}}(M)$), and `suffixDigitsFinset` for base-$g$ trailing digits.
* `lastKDigits`, `firstKDigits`, `hasAllDigitsInLastK`, and `hasAllDigitsInFirstK`.
* `specialPrimeDivisor` ($\gamma(n)$), the maximal power of the least prime factor dividing $n$.
* `isConvenient`, the auxiliary family of integers used to disprove Benford's law for $s(n)$
  with respect to natural density.
* `oddPrimeOddValCount` ($R(n)$) and `modNegOneOddValCount` ($R_q(n)$).
-/

public section

namespace Papers.arxiv_2607_18981

open Finset

/-! ### 1. Missing-digit sets ($\mathcal{W}_{\mathcal{D}}$) -/

/-- The set $\mathcal{W}_{\mathcal{D}}$ of positive integers whose base-$g$ digits all belong to
`D`. -/
def missingDigitsSet (g : ℕ) (D : Finset ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ d ∈ Nat.digits g n, d ∈ D}

/-- Definitional equation for `missingDigitsSet`. -/
theorem missingDigitsSet_def (g : ℕ) (D : Finset ℕ) :
    missingDigitsSet g D = {n : ℕ | 1 ≤ n ∧ ∀ d ∈ Nat.digits g n, d ∈ D} := by
  rfl

/-- Membership characterization for `missingDigitsSet`. -/
@[simp]
theorem mem_missingDigitsSet {g : ℕ} {D : Finset ℕ} {n : ℕ} :
    n ∈ missingDigitsSet g D ↔ 1 ≤ n ∧ ∀ d ∈ Nat.digits g n, d ∈ D := by
  rfl

/-- Decidability of membership in `missingDigitsSet g D`. -/
instance instDecidableMemMissingDigitsSet (g : ℕ) (D : Finset ℕ) (n : ℕ) :
    Decidable (n ∈ missingDigitsSet g D) :=
  decidable_of_iff (1 ≤ n ∧ ∀ d ∈ Nat.digits g n, d ∈ D) mem_missingDigitsSet.symm

/-- Zero does not belong to `missingDigitsSet g D`. -/
theorem zero_not_mem_missingDigitsSet (g : ℕ) (D : Finset ℕ) :
    0 ∉ missingDigitsSet g D := by
  simp

/-- Monotonicity of `missingDigitsSet` in the allowed digit set `D`. -/
theorem missingDigitsSet_mono {g : ℕ} {D₁ D₂ : Finset ℕ} (h : D₁ ⊆ D₂) :
    missingDigitsSet g D₁ ⊆ missingDigitsSet g D₂ := fun _ hn ↦
  ⟨hn.1, fun d hd ↦ h (hn.2 d hd)⟩

private lemma ofDigits_two_replicate_one (j : ℕ) :
    Nat.ofDigits 2 (List.replicate j 1) = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- A natural number has binary expansion consisting solely of the digit `1` iff it equals
`2 ^ j - 1` for some `j ≥ 1`. -/
theorem mem_missingDigitsSet_binary_singleton_one {n : ℕ} :
    n ∈ missingDigitsSet 2 {1} ↔ ∃ j : ℕ, 1 ≤ j ∧ n = 2 ^ j - 1 := by
  rw [mem_missingDigitsSet]
  constructor
  · rintro ⟨hn, hdig⟩
    set k := (Nat.digits 2 n).length
    refine ⟨k, List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)), ?_⟩
    have hrep : Nat.digits 2 n = List.replicate k 1 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ by simpa using hdig d hd⟩
    calc n = Nat.ofDigits 2 (Nat.digits 2 n) := (Nat.ofDigits_digits 2 n).symm
      _ = Nat.ofDigits 2 (List.replicate k 1) := congrArg (Nat.ofDigits 2) hrep
      _ = 2 ^ k - 1 := ofDigits_two_replicate_one k
  · rintro ⟨j, hj, rfl⟩
    have h1 : 1 ≤ 2 ^ j - 1 := by
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      omega
    refine ⟨h1, fun d hd ↦ ?_⟩
    have hrep : Nat.digits 2 (2 ^ j - 1) = List.replicate j 1 := by
      rw [← ofDigits_two_replicate_one j]
      apply Nat.digits_ofDigits 2 (by norm_num)
      · intro l hl; rw [(List.mem_replicate.mp hl).2]; norm_num
      · intro hne
        rw [(List.mem_replicate.mp (List.getLast_mem hne)).2]; norm_num
    rw [hrep] at hd
    simp [(List.mem_replicate.mp hd).2]

/-- No positive integer has all base-`g` digits equal to `0`. -/
theorem missingDigitsSet_singleton_zero (g : ℕ) : missingDigitsSet g {0} = ∅ := by
  ext n
  simp only [mem_missingDigitsSet, Set.mem_empty_iff_false, iff_false, not_and]
  intro hn hdig
  have hne : Nat.digits g n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  exact Nat.getLast_digit_ne_zero g (m := n) (by omega)
    (by simpa using hdig _ (List.getLast_mem hne))

/-- No positive integer has binary expansion consisting solely of the digit `0`. -/
theorem missingDigitsSet_binary_singleton_zero : missingDigitsSet 2 {0} = ∅ :=
  missingDigitsSet_singleton_zero 2

/-! ### 2. Bounded missing-digit finsets and trailing-digit residue classes -/

/-- The finset $\mathcal{W}_{\mathcal{D}}(M)$ of integers `1 ≤ n ≤ M` whose base-`g` digits all
lie in `D`. -/
def missingDigitsUpTo (g : ℕ) (D : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun n ↦ ∀ d ∈ Nat.digits g n, d ∈ D)

/-- Definitional equation for `missingDigitsUpTo`. -/
theorem missingDigitsUpTo_def (g : ℕ) (D : Finset ℕ) (M : ℕ) :
    missingDigitsUpTo g D M = (Finset.Icc 1 M).filter (fun n ↦ ∀ d ∈ Nat.digits g n, d ∈ D) := by
  rfl

/-- Membership characterization for `missingDigitsUpTo`. -/
@[simp]
theorem mem_missingDigitsUpTo {g : ℕ} {D : Finset ℕ} {M n : ℕ} :
    n ∈ missingDigitsUpTo g D M ↔ 1 ≤ n ∧ n ≤ M ∧ ∀ d ∈ Nat.digits g n, d ∈ D := by
  simp [missingDigitsUpTo, and_assoc]

/-- Relation between `missingDigitsUpTo` and `missingDigitsSet`. -/
theorem mem_missingDigitsUpTo_iff_mem_missingDigitsSet {g : ℕ} {D : Finset ℕ} {M n : ℕ} :
    n ∈ missingDigitsUpTo g D M ↔ n ∈ missingDigitsSet g D ∧ n ≤ M := by
  simp only [mem_missingDigitsUpTo, mem_missingDigitsSet]; tauto

/-- Residue classes `b < g ^ k` whose `k` base-`g` digits `(b / g ^ j) % g` (`0 ≤ j < k`),
padded with leading zeros, all belong to `D`. -/
def suffixDigitsFinset (g : ℕ) (D : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range (g ^ k)).filter (fun b ↦ ∀ j < k, (b / g ^ j) % g ∈ D)

/-- Definitional equation for `suffixDigitsFinset`. -/
theorem suffixDigitsFinset_def (g : ℕ) (D : Finset ℕ) (k : ℕ) :
    suffixDigitsFinset g D k =
      (Finset.range (g ^ k)).filter (fun b ↦ ∀ j < k, (b / g ^ j) % g ∈ D) := by
  rfl

/-- Membership characterization for `suffixDigitsFinset`. -/
@[simp]
theorem mem_suffixDigitsFinset {g : ℕ} {D : Finset ℕ} {k b : ℕ} :
    b ∈ suffixDigitsFinset g D k ↔ b < g ^ k ∧ ∀ j < k, (b / g ^ j) % g ∈ D := by
  simp [suffixDigitsFinset]

/-- Exact cardinality of `suffixDigitsFinset g D k`: for `g ≥ 2` and `D ⊆ {0, ..., g - 1}`,
there are exactly `|D| ^ k` residue classes modulo `g ^ k` with all `k` digits in `D`. -/
theorem card_suffixDigitsFinset {g : ℕ} (hg : 2 ≤ g) {D : Finset ℕ}
    (hD : D ⊆ Finset.range g) (k : ℕ) :
    (suffixDigitsFinset g D k).card = D.card ^ k := by
  have hg_pos : 0 < g := by omega
  induction k with
  | zero =>
    have hset : suffixDigitsFinset g D 0 = {0} := by ext b; simp
    simp [hset]
  | succ k ih =>
    have hbij : (D ×ˢ suffixDigitsFinset g D k).card = (suffixDigitsFinset g D (k + 1)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1 + g * p.2) ?_ ?_ ?_
      · rintro ⟨d, q⟩ hp
        simp only [mem_product, mem_suffixDigitsFinset] at hp ⊢
        rcases hp with ⟨hd, hq_lt, hq_dig⟩
        have hd_lt : d < g := Finset.mem_range.mp (hD hd)
        refine ⟨?_, ?_⟩
        · calc d + g * q < g + g * q := by omega
            _ = g * (q + 1) := by ring
            _ ≤ g * g ^ k := Nat.mul_le_mul_left g hq_lt
            _ = g ^ (k + 1) := by rw [pow_succ']
        · intro j hj
          cases j with
          | zero =>
            simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt]
            exact hd
          | succ j' =>
            have hdiv : (d + g * q) / g ^ (j' + 1) = q / g ^ j' := by
              rw [pow_succ', ← Nat.div_div_eq_div_mul,
                Nat.add_mul_div_left _ _ hg_pos, Nat.div_eq_of_lt hd_lt, zero_add]
            rw [hdiv]
            exact hq_dig j' (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨d₁, q₁⟩ h₁ ⟨d₂, q₂⟩ h₂ heq
        simp only [mem_product] at h₁ h₂
        have hd₁ : d₁ < g := Finset.mem_range.mp (hD h₁.1)
        have hd₂ : d₂ < g := Finset.mem_range.mp (hD h₂.1)
        have hmod := congrArg (· % g) heq
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd₁,
          Nat.mod_eq_of_lt hd₂] at hmod
        have hdiv := congrArg (· / g) heq
        simp only [Nat.add_mul_div_left _ _ hg_pos, Nat.div_eq_of_lt hd₁,
          Nat.div_eq_of_lt hd₂, zero_add] at hdiv
        exact Prod.ext hmod hdiv
      · intro b hb
        rw [mem_suffixDigitsFinset] at hb
        refine ⟨(b % g, b / g), ?_, Nat.mod_add_div b g⟩
        simp only [mem_product, mem_suffixDigitsFinset]
        refine ⟨by simpa using hb.2 0 (Nat.zero_lt_succ k),
          Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hb.1), fun j hj ↦ ?_⟩
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hb.2 (j + 1) (Nat.succ_lt_succ hj)
    rw [← hbij, Finset.card_product, ih, pow_succ']

/-- For `g ≥ 2`, `g ^ k ≤ n` implies `k < (Nat.digits g n).length`. -/
theorem lt_length_digits_of_pow_le {g k n : ℕ} (hg : 2 ≤ g) (hn : g ^ k ≤ n) :
    k < (Nat.digits g n).length := by
  by_contra hle
  push Not at hle
  exact absurd ((Nat.digits_length_le_iff (by omega) n).mp hle) (not_lt_of_ge hn)

/-- The `j`-th base-`g` digit of `n` equals `(n / g ^ j) % g` for `j < (Nat.digits g n).length`. -/
theorem nth_digits_eq_div_mod {g n j : ℕ} (hg : 2 ≤ g) (hj : j < (Nat.digits g n).length) :
    (Nat.digits g n)[j] = (n / g ^ j) % g := by
  induction j generalizing n with
  | zero =>
    have hn : n ≠ 0 := fun h0 ↦ by simp [h0] at hj
    simp [Nat.digits_eq_cons_digits_div (b := g) (n := n) (by omega) hn]
  | succ j' ih =>
    have hn : n ≠ 0 := fun h0 ↦ by simp [h0] at hj
    have hcons := Nat.digits_eq_cons_digits_div (b := g) (n := n) (by omega) hn
    have hj' : j' < (Nat.digits g (n / g)).length := by
      rw [hcons, List.length_cons] at hj; exact Nat.lt_of_succ_lt_succ hj
    have hget : (Nat.digits g n)[j' + 1] = (Nat.digits g (n / g))[j'] := by simp [hcons]
    rw [hget, ih hj', Nat.div_div_eq_div_mul, ← pow_succ']

/-- If `g ^ k ≤ m` and the `k` least significant base-`g` digits of `m` lie in `D`, then
`m % g ^ k ∈ suffixDigitsFinset g D k`. -/
theorem mod_pow_mem_suffixDigitsFinset_of_digits_subset {g k m : ℕ} {D : Finset ℕ}
    (hg : 2 ≤ g) (hm : g ^ k ≤ m) (hdig : ∀ d ∈ (Nat.digits g m).take k, d ∈ D) :
    m % g ^ k ∈ suffixDigitsFinset g D k := by
  have hg_pos : 0 < g := by omega
  rw [mem_suffixDigitsFinset]
  refine ⟨Nat.mod_lt m (pow_pos hg_pos k), fun j hj ↦ ?_⟩
  have hlen : k < (Nat.digits g m).length := lt_length_digits_of_pow_le hg hm
  have hj_len : j < (Nat.digits g m).length := lt_trans hj hlen
  have hmod_eq : ((m % g ^ k) / g ^ j) % g = (m / g ^ j) % g := by
    have hdecomp : m = m % g ^ k + g ^ j * (g * g ^ (k - 1 - j) * (m / g ^ k)) := by
      have h2 : g ^ k = g ^ j * (g * g ^ (k - 1 - j)) := by
        conv_lhs => rw [show k = j + 1 + (k - 1 - j) by omega]
        rw [pow_add, pow_add, pow_one, mul_assoc]
      calc m = m % g ^ k + g ^ k * (m / g ^ k) := (Nat.mod_add_div m (g ^ k)).symm
        _ = m % g ^ k + g ^ j * (g * g ^ (k - 1 - j) * (m / g ^ k)) := by rw [h2, mul_assoc]
    conv_rhs => rw [hdecomp]
    rw [Nat.add_mul_div_left _ _ (pow_pos hg_pos j)]
    rw [show g * g ^ (k - 1 - j) * (m / g ^ k) = g * (g ^ (k - 1 - j) * (m / g ^ k)) by ring,
      Nat.add_mul_mod_self_left]
  rw [hmod_eq, ← nth_digits_eq_div_mod hg hj_len]
  apply hdig
  have hj_take : j < ((Nat.digits g m).take k).length := by
    rw [List.length_take, Nat.min_eq_left hlen.le]; exact hj
  simpa [List.getElem_take] using List.getElem_mem hj_take

/-- When `0 ∈ D`, `missingDigitsUpTo g D (g ^ k - 1)` embeds into `suffixDigitsFinset g D k`,
so its cardinality is at most `|D| ^ k`. -/
theorem card_missingDigitsUpTo_pow_sub_one_le_of_zero_mem {g : ℕ} (hg : 2 ≤ g)
    {D : Finset ℕ} (hD : D ⊆ Finset.range g) (h0 : 0 ∈ D) (k : ℕ) :
    (missingDigitsUpTo g D (g ^ k - 1)).card ≤ D.card ^ k := by
  rw [← card_suffixDigitsFinset hg hD k]
  apply Finset.card_le_card
  intro n hn
  rcases mem_missingDigitsUpTo.mp hn with ⟨_, hn_le, hdig⟩
  have hg_pow_pos : 1 ≤ g ^ k := Nat.one_le_pow k g (by omega)
  rw [mem_suffixDigitsFinset]
  refine ⟨by omega, fun j _ ↦ ?_⟩
  by_cases hj : j < (Nat.digits g n).length
  · rw [← nth_digits_eq_div_mod hg hj]; exact hdig _ (List.getElem_mem hj)
  · push Not at hj
    have hn_lt_pow : n < g ^ j := lt_of_lt_of_le
      ((Nat.digits_length_le_iff (by omega) n).mp le_rfl) (Nat.pow_le_pow_right (by omega) hj)
    rw [Nat.div_eq_of_lt hn_lt_pow, Nat.zero_mod]; exact h0

/-- General cardinality upper bound for `missingDigitsUpTo g D (g ^ k - 1)` by digit length,
without assuming `0 ∈ D`. -/
theorem card_missingDigitsUpTo_pow_sub_one_le_sum {g : ℕ} (hg : 2 ≤ g)
    {D : Finset ℕ} (hD : D ⊆ Finset.range g) (k : ℕ) :
    (missingDigitsUpTo g D (g ^ k - 1)).card ≤ ∑ j ∈ Finset.Icc 1 k, D.card ^ j := by
  have hsub : missingDigitsUpTo g D (g ^ k - 1) ⊆
      (Finset.Icc 1 k).biUnion (fun j ↦ suffixDigitsFinset g D j) := by
    intro n hn
    rcases mem_missingDigitsUpTo.mp hn with ⟨hn1, hn_le, hdig⟩
    have hg_pow_pos : 1 ≤ g ^ k := Nat.one_le_pow k g (by omega)
    refine Finset.mem_biUnion.mpr ⟨(Nat.digits g n).length, Finset.mem_Icc.mpr
      ⟨List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)),
        (Nat.digits_length_le_iff (by omega) n).mpr (by omega)⟩, ?_⟩
    rw [mem_suffixDigitsFinset]
    refine ⟨(Nat.digits_length_le_iff (by omega) n).mp le_rfl, fun i hi ↦ ?_⟩
    rw [← nth_digits_eq_div_mod hg hi]; exact hdig _ (List.getElem_mem hi)
  calc (missingDigitsUpTo g D (g ^ k - 1)).card
      ≤ ((Finset.Icc 1 k).biUnion (fun j ↦ suffixDigitsFinset g D j)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.Icc 1 k, (suffixDigitsFinset g D j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.Icc 1 k, D.card ^ j :=
        Finset.sum_congr rfl fun j _ ↦ card_suffixDigitsFinset hg hD j

/-- Simplified cardinality bound `(missingDigitsUpTo g D (g ^ k - 1)).card ≤ k * |D| ^ k`. -/
theorem card_missingDigitsUpTo_pow_sub_one_le_mul {g : ℕ} (hg : 2 ≤ g)
    {D : Finset ℕ} (hD : D ⊆ Finset.range g) (k : ℕ) :
    (missingDigitsUpTo g D (g ^ k - 1)).card ≤ k * D.card ^ k := by
  by_cases hDe : D = ∅
  · subst hDe
    have h0 : missingDigitsUpTo g ∅ (g ^ k - 1) = ∅ := by
      ext n
      simp only [mem_missingDigitsUpTo, notMem_empty, imp_false, iff_false, not_and]
      intro hn _ hdig
      exact hdig _ (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)))
    simp [h0]
  · have hcard_pos : 1 ≤ D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hDe)
    calc (missingDigitsUpTo g D (g ^ k - 1)).card
        ≤ ∑ j ∈ Finset.Icc 1 k, D.card ^ j := card_missingDigitsUpTo_pow_sub_one_le_sum hg hD k
      _ ≤ ∑ _j ∈ Finset.Icc 1 k, D.card ^ k :=
          Finset.sum_le_sum fun _ hj ↦ Nat.pow_le_pow_right hcard_pos (Finset.mem_Icc.mp hj).2
      _ = k * D.card ^ k := by simp

/-! ### 3. Last `k` and first `k` base-`g` digits -/

/-- The `k` rightmost (least significant) base-`g` digits of `n`, in least-significant-first
order. -/
def lastKDigits (g k n : ℕ) : List ℕ :=
  (Nat.digits g n).take k

/-- Definitional equation for `lastKDigits`. -/
theorem lastKDigits_def (g k n : ℕ) : lastKDigits g k n = (Nat.digits g n).take k := by rfl

/-- The `k` leftmost (most significant) base-`g` digits of `n`, in most-significant-first order. -/
def firstKDigits (g k n : ℕ) : List ℕ :=
  (Nat.digits g n).reverse.take k

/-- Definitional equation for `firstKDigits`. -/
theorem firstKDigits_def (g k n : ℕ) : firstKDigits g k n = (Nat.digits g n).reverse.take k := by
  rfl

/-- Predicate asserting that all `g` base-`g` digits appear among the last `k` digits of `n`. -/
def hasAllDigitsInLastK (g k n : ℕ) : Prop :=
  ∀ d < g, d ∈ lastKDigits g k n

/-- Definitional equation for `hasAllDigitsInLastK`. -/
theorem hasAllDigitsInLastK_def (g k n : ℕ) :
    hasAllDigitsInLastK g k n = (∀ d < g, d ∈ lastKDigits g k n) := by rfl

/-- Characterization of `hasAllDigitsInLastK`. -/
@[simp]
theorem hasAllDigitsInLastK_iff {g k n : ℕ} :
    hasAllDigitsInLastK g k n ↔ ∀ d < g, d ∈ lastKDigits g k n := by rfl

/-- Predicate asserting that all `g` base-`g` digits appear among the first `k` digits of `n`. -/
def hasAllDigitsInFirstK (g k n : ℕ) : Prop :=
  ∀ d < g, d ∈ firstKDigits g k n

/-- Definitional equation for `hasAllDigitsInFirstK`. -/
theorem hasAllDigitsInFirstK_def (g k n : ℕ) :
    hasAllDigitsInFirstK g k n = (∀ d < g, d ∈ firstKDigits g k n) := by rfl

/-- Characterization of `hasAllDigitsInFirstK`. -/
@[simp]
theorem hasAllDigitsInFirstK_iff {g k n : ℕ} :
    hasAllDigitsInFirstK g k n ↔ ∀ d < g, d ∈ firstKDigits g k n := by rfl

/-- Monotonicity of `hasAllDigitsInLastK` in `k`. -/
theorem hasAllDigitsInLastK_mono {g k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂)
    (h : hasAllDigitsInLastK g k₁ n) : hasAllDigitsInLastK g k₂ n := fun d hd ↦
  (List.take_prefix_take_left hk).subset (h d hd)

/-- Monotonicity of `hasAllDigitsInFirstK` in `k`. -/
theorem hasAllDigitsInFirstK_mono {g k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂)
    (h : hasAllDigitsInFirstK g k₁ n) : hasAllDigitsInFirstK g k₂ n := fun d hd ↦
  (List.take_prefix_take_left hk).subset (h d hd)

/-- Negation characterization of `hasAllDigitsInLastK`. -/
theorem not_hasAllDigitsInLastK_iff {g k n : ℕ} :
    ¬ hasAllDigitsInLastK g k n ↔ ∃ a < g, ∀ d ∈ lastKDigits g k n, d ≠ a := by
  simp only [hasAllDigitsInLastK_iff]; push Not
  exact ⟨fun ⟨a, ha, hm⟩ ↦ ⟨a, ha, fun _ hd hda ↦ hm (hda ▸ hd)⟩,
    fun ⟨a, ha, hne⟩ ↦ ⟨a, ha, fun hm ↦ hne a hm rfl⟩⟩

/-- Negation characterization of `hasAllDigitsInFirstK`. -/
theorem not_hasAllDigitsInFirstK_iff {g k n : ℕ} :
    ¬ hasAllDigitsInFirstK g k n ↔ ∃ a < g, ∀ d ∈ firstKDigits g k n, d ≠ a := by
  simp only [hasAllDigitsInFirstK_iff]; push Not
  exact ⟨fun ⟨a, ha, hm⟩ ↦ ⟨a, ha, fun _ hd hda ↦ hm (hda ▸ hd)⟩,
    fun ⟨a, ha, hne⟩ ↦ ⟨a, ha, fun hm ↦ hne a hm rfl⟩⟩

/-- If `g ^ k ≤ n` (for `g ≥ 2`), then `lastKDigits g k n` has length `k`. -/
theorem length_lastKDigits_eq {g k n : ℕ} (hg : 2 ≤ g) (hn : g ^ k ≤ n) :
    (lastKDigits g k n).length = k := by
  rw [lastKDigits_def, List.length_take]
  exact Nat.min_eq_left (lt_length_digits_of_pow_le hg hn).le

/-- If `g ^ k ≤ n` (for `g ≥ 2`), then `firstKDigits g k n` has length `k`. -/
theorem length_firstKDigits_eq {g k n : ℕ} (hg : 2 ≤ g) (hn : g ^ k ≤ n) :
    (firstKDigits g k n).length = k := by
  rw [firstKDigits_def, List.length_take, List.length_reverse]
  exact Nat.min_eq_left (lt_length_digits_of_pow_le hg hn).le

/-! ### 4. Special prime divisor ($\gamma(n)$) -/

/-- The special prime divisor $\gamma(n)$ of $n \ge 2$ is the exact power $p^e \parallel n$ of the
least prime factor $p = P^-(n)$ dividing $n$, with $\gamma(0) = \gamma(1) = 1$. -/
def specialPrimeDivisor (n : ℕ) : ℕ :=
  if 2 ≤ n then n.minFac ^ (n.factorization n.minFac) else 1

/-- Definitional equation for `specialPrimeDivisor`. -/
theorem specialPrimeDivisor_def (n : ℕ) :
    specialPrimeDivisor n = if 2 ≤ n then n.minFac ^ (n.factorization n.minFac) else 1 := by
  rfl

/-- Explicit formula for `specialPrimeDivisor n` when `2 ≤ n`. -/
theorem specialPrimeDivisor_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    specialPrimeDivisor n = n.minFac ^ (n.factorization n.minFac) := by
  rw [specialPrimeDivisor_def]; split_ifs; rfl

/-- `specialPrimeDivisor n` is always positive. -/
theorem specialPrimeDivisor_pos (n : ℕ) : 0 < specialPrimeDivisor n := by
  rw [specialPrimeDivisor_def]
  split_ifs
  · exact pow_pos (Nat.minFac_pos n) _
  · norm_num

/-- `specialPrimeDivisor n` always divides `n`. -/
theorem specialPrimeDivisor_dvd (n : ℕ) : specialPrimeDivisor n ∣ n := by
  rw [specialPrimeDivisor_def]
  split_ifs
  · exact Nat.ordProj_dvd n n.minFac
  · exact one_dvd n

/-- `specialPrimeDivisor n * (n / specialPrimeDivisor n) = n`. -/
theorem specialPrimeDivisor_mul_div (n : ℕ) :
    specialPrimeDivisor n * (n / specialPrimeDivisor n) = n :=
  Nat.mul_div_cancel' (specialPrimeDivisor_dvd n)

/-- `specialPrimeDivisor n` is coprime to the complementary quotient `n / specialPrimeDivisor n`. -/
theorem specialPrimeDivisor_coprime_div {n : ℕ} (hn : 1 ≤ n) :
    (specialPrimeDivisor n).Coprime (n / specialPrimeDivisor n) := by
  by_cases h2 : 2 ≤ n
  · rw [specialPrimeDivisor_of_two_le h2]
    exact (Nat.coprime_ordCompl (Nat.minFac_prime (by omega)) (by omega)).pow_left _
  · have hn1 : n = 1 := by omega
    subst hn1
    simp [specialPrimeDivisor_def]

/-- Every prime factor of `n / specialPrimeDivisor n` is strictly larger than `n.minFac`. -/
theorem minFac_gt_of_div_specialPrimeDivisor {n : ℕ} (hn : 2 ≤ n) {q : ℕ}
    (hq : q ∈ (n / specialPrimeDivisor n).primeFactors) : n.minFac < q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd_div : q ∣ n / specialPrimeDivisor n := Nat.dvd_of_mem_primeFactors hq
  have hle : n.minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le
    (hqdvd_div.trans (Nat.div_dvd_of_dvd (specialPrimeDivisor_dvd n)))
  have hne : n.minFac ≠ q := by
    intro heq
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hfac_pos : 0 < n.factorization n.minFac :=
      hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
    have hp_dvd_γ : n.minFac ∣ specialPrimeDivisor n := by
      rw [specialPrimeDivisor_of_two_le hn]; exact dvd_pow_self n.minFac hfac_pos.ne'
    have hcop := specialPrimeDivisor_coprime_div (by omega : 1 ≤ n)
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_γ (heq ▸ hqdvd_div))
  omega

/-- Characterization of `specialPrimeDivisor n = p ^ e` for a prime `p` and exponent `e ≥ 1`. -/
theorem specialPrimeDivisor_eq_iff {n p e : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (he : 1 ≤ e) :
    specialPrimeDivisor n = p ^ e ↔
      ∃ m : ℕ, 1 ≤ m ∧ n = p ^ e * m ∧ ∀ q ∈ m.primeFactors, p < q := by
  constructor
  · intro hγ
    have hminp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hfac_pos : 0 < n.factorization n.minFac :=
      hminp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
    have hmin_eq : n.minFac = p := by
      have hdvd : n.minFac ∣ p ^ e := by
        rw [← hγ, specialPrimeDivisor_of_two_le hn]; exact dvd_pow_self n.minFac hfac_pos.ne'
      exact (Nat.prime_dvd_prime_iff_eq hminp hp).mp (hminp.dvd_of_dvd_pow hdvd)
    refine ⟨n / specialPrimeDivisor n, ?_, ?_, ?_⟩
    · have hmul := specialPrimeDivisor_mul_div n
      by_contra h0; push Not at h0
      have hdiv0 : n / specialPrimeDivisor n = 0 := Nat.lt_one_iff.mp h0
      rw [hdiv0, mul_zero] at hmul; omega
    · rw [← hγ, specialPrimeDivisor_mul_div]
    · intro q hq; rw [← hmin_eq]; exact minFac_gt_of_div_specialPrimeDivisor hn hq
  · rintro ⟨m, hm1, rfl, hq_gt⟩
    have hmin_eq : (p ^ e * m).minFac = p := by
      have hle : (p ^ e * m).minFac ≤ p :=
        Nat.minFac_le_of_dvd hp.two_le ((dvd_pow_self p (by omega)).trans (dvd_mul_right _ _))
      have hminp : (p ^ e * m).minFac.Prime := Nat.minFac_prime (by omega)
      rcases hminp.dvd_mul.mp (Nat.minFac_dvd _) with h1 | h2
      · exact (Nat.prime_dvd_prime_iff_eq hminp hp).mp (hminp.dvd_of_dvd_pow h1)
      · exact absurd (hq_gt _ (Nat.mem_primeFactors.mpr ⟨hminp, h2, by omega⟩))
          (not_lt_of_ge hle)
    have hp_not_dvd_m : ¬ p ∣ m := fun hd ↦
      lt_irrefl p (hq_gt p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
    have hfac_eq : (p ^ e * m).factorization p = e := by
      rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega), Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_m, add_zero]
    rw [specialPrimeDivisor_of_two_le hn, hmin_eq, hfac_eq]

/-- Upper bound `n / σ(n) ≤ γ(n) / σ(γ(n))` for every `n ≥ 1`. -/
theorem self_div_sigma_le_of_specialPrimeDivisor {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (ArithmeticFunction.sigma 1 n : ℝ) ≤
      (specialPrimeDivisor n : ℝ) / (ArithmeticFunction.sigma 1 (specialPrimeDivisor n) : ℝ) := by
  set γ := specialPrimeDivisor n
  set m := n / γ
  have hγ_pos : 0 < γ := specialPrimeDivisor_pos n
  have hmul : γ * m = n := specialPrimeDivisor_mul_div n
  have hm_pos : 1 ≤ m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := Nat.lt_one_iff.mp h0
    rw [hm0, mul_zero] at hmul; omega
  have hsig_mul : ArithmeticFunction.sigma 1 n =
      ArithmeticFunction.sigma 1 γ * ArithmeticFunction.sigma 1 m := by
    rw [← hmul]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (specialPrimeDivisor_coprime_div hn)
  have hm_le_sig : m ≤ ArithmeticFunction.sigma 1 m := by
    have := Nat.sumProperDivisors_add_self hm_pos; omega
  have hsig_m_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hm_pos hm_le_sig)
  have hcast_n : (n : ℝ) = (γ : ℝ) * (m : ℝ) := by exact_mod_cast hmul.symm
  have hcast_sig : (ArithmeticFunction.sigma 1 n : ℝ) =
      (ArithmeticFunction.sigma 1 γ : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ) := by
    exact_mod_cast hsig_mul
  rw [hcast_n, hcast_sig, mul_div_mul_comm]
  have hratio : (m : ℝ) / (ArithmeticFunction.sigma 1 m : ℝ) ≤ 1 :=
    (div_le_one hsig_m_pos).mpr (by exact_mod_cast hm_le_sig)
  calc (γ : ℝ) / (ArithmeticFunction.sigma 1 γ : ℝ) *
        ((m : ℝ) / (ArithmeticFunction.sigma 1 m : ℝ))
      ≤ (γ : ℝ) / (ArithmeticFunction.sigma 1 γ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (γ : ℝ) / (ArithmeticFunction.sigma 1 γ : ℝ) := mul_one _

/-- For `2 ≤ n`, the ratio `γ(n) / σ(γ(n))` is strictly less than `1`. -/
theorem specialPrimeDivisor_div_sigma_lt_one {n : ℕ} (hn : 2 ≤ n) :
    (specialPrimeDivisor n : ℝ) / (ArithmeticFunction.sigma 1 (specialPrimeDivisor n) : ℝ) < 1 := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hfac_pos : 1 ≤ n.factorization n.minFac :=
    hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
  have hγ_ge : 2 ≤ specialPrimeDivisor n := by
    rw [specialPrimeDivisor_of_two_le hn]
    calc 2 ≤ n.minFac := hp.two_le
      _ = n.minFac ^ 1 := (pow_one _).symm
      _ ≤ n.minFac ^ n.factorization n.minFac := Nat.pow_le_pow_right hp.pos hfac_pos
  have hs_pos := Nat.sumProperDivisors_pos_of_two_le hγ_ge
  have hadd := Nat.sumProperDivisors_add_self (by omega : 1 ≤ specialPrimeDivisor n)
  have hlt : specialPrimeDivisor n < ArithmeticFunction.sigma 1 (specialPrimeDivisor n) := by omega
  have hsig_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 (specialPrimeDivisor n) : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
  exact (div_lt_one hsig_pos).mpr (by exact_mod_cast hlt)

/-! ### 5. Convenient integers for the natural-density Benford disproof -/

/-- An integer `n` is `(g, N)`-convenient if `n ∈ [g ^ N, g ^ N + g ^ (N - 100)]`, `6 ∣ n`, and
`n / 6` has no prime factors `≤ g ^ 300`. -/
def isConvenient (g N n : ℕ) : Prop :=
  g ^ N ≤ n ∧ n ≤ g ^ N + g ^ (N - 100) ∧ 6 ∣ n ∧ ∀ p ∈ (n / 6).primeFactors, g ^ 300 < p

/-- Definitional equation for `isConvenient`. -/
theorem isConvenient_def (g N n : ℕ) :
    isConvenient g N n =
      (g ^ N ≤ n ∧ n ≤ g ^ N + g ^ (N - 100) ∧ 6 ∣ n ∧
        ∀ p ∈ (n / 6).primeFactors, g ^ 300 < p) := by
  rfl

/-- Characterization of `isConvenient`. -/
@[simp]
theorem isConvenient_iff {g N n : ℕ} :
    isConvenient g N n ↔
      g ^ N ≤ n ∧ n ≤ g ^ N + g ^ (N - 100) ∧ 6 ∣ n ∧
        ∀ p ∈ (n / 6).primeFactors, g ^ 300 < p := by
  rfl

/-! ### 6. Prime-divisor odd-valuation counters ($R(n)$ and $R_q(n)$) -/

/-- The count $R(n)$ of odd prime divisors $p \mid n$ with odd $p$-adic valuation $\nu_p(n)$. -/
def oddPrimeOddValCount (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2 ∧ Odd (n.factorization p))).card

/-- Definitional equation for `oddPrimeOddValCount`. -/
theorem oddPrimeOddValCount_def (n : ℕ) :
    oddPrimeOddValCount n =
      (n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2 ∧ Odd (n.factorization p))).card := by
  rfl

/-- The count $R_q(n)$ of prime divisors $p \mid n$ satisfying $p \equiv -1 \pmod{q}$ with odd
$p$-adic valuation $\nu_p(n)$. -/
def modNegOneOddValCount (q n : ℕ) : ℕ :=
  (n.primeFactors.filter
    (fun p : ℕ ↦ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ Odd (n.factorization p))).card

/-- Definitional equation for `modNegOneOddValCount`. -/
theorem modNegOneOddValCount_def (q n : ℕ) :
    modNegOneOddValCount q n =
      (n.primeFactors.filter
        (fun p : ℕ ↦ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ Odd (n.factorization p))).card := by
  rfl

/-- For every `n`, `oddPrimeOddValCount n` coincides with `modNegOneOddValCount 2 n`. -/
theorem oddPrimeOddValCount_eq_modNegOneOddValCount_two (n : ℕ) :
    oddPrimeOddValCount n = modNegOneOddValCount 2 n := by
  rw [oddPrimeOddValCount_def, modNegOneOddValCount_def]
  congr 1
  refine Finset.filter_congr fun p hp ↦ and_congr_left fun _ ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  constructor
  · intro hne
    have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hne
    rw [Int.ModEq]; omega
  · intro hmod heq
    subst heq; rw [Int.ModEq] at hmod; norm_num at hmod

/-- `modNegOneOddValCount q 0 = 0`. -/
@[simp]
theorem modNegOneOddValCount_zero (q : ℕ) : modNegOneOddValCount q 0 = 0 := by
  simp [modNegOneOddValCount_def]

/-- `modNegOneOddValCount q 1 = 0`. -/
@[simp]
theorem modNegOneOddValCount_one (q : ℕ) : modNegOneOddValCount q 1 = 0 := by
  simp [modNegOneOddValCount_def]

/-- Value of `modNegOneOddValCount q` at a prime power `p ^ k`. -/
theorem modNegOneOddValCount_prime_pow (q : ℕ) {p k : ℕ} (hp : p.Prime) :
    modNegOneOddValCount q (p ^ k) =
      if (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ Odd k then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [modNegOneOddValCount_def, Nat.primeFactors_pow p hk, hp.primeFactors,
      Finset.filter_singleton, hp.factorization_pow, Finsupp.single_eq_same]
    split_ifs <;> simp

/-- Value of `modNegOneOddValCount q` at a prime `p`. -/
theorem modNegOneOddValCount_prime (q : ℕ) {p : ℕ} (hp : p.Prime) :
    modNegOneOddValCount q p = if (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] then 1 else 0 := by
  simpa [pow_one, odd_one] using modNegOneOddValCount_prime_pow q (k := 1) hp

/-- Additivity of `modNegOneOddValCount q` on coprime arguments. -/
theorem modNegOneOddValCount_mul_of_coprime (q : ℕ) {m n : ℕ} (hcop : m.Coprime n) :
    modNegOneOddValCount q (m * n) = modNegOneOddValCount q m + modNegOneOddValCount q n := by
  by_cases hm : m = 0
  · subst hm
    have hn : n = 1 := by simpa using hcop.gcd_eq_one
    subst hn; simp
  by_cases hn : n = 0
  · subst hn
    have hm1 : m = 1 := by simpa using hcop.gcd_eq_one
    subst hm1; simp
  rw [modNegOneOddValCount_def, modNegOneOddValCount_def, modNegOneOddValCount_def]
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  rw [Nat.primeFactors_mul hm hn, Finset.filter_union,
    Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · congr 1
    refine Finset.filter_congr fun p hp ↦ ?_
    have hndvd : ¬ p ∣ n := fun hd ↦ Finset.disjoint_left.mp hdisj hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  · congr 1
    refine Finset.filter_congr fun p hp ↦ ?_
    have hmdvd : ¬ p ∣ m := fun hd ↦ Finset.disjoint_right.mp hdisj hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hmdvd, zero_add]

/-- `oddPrimeOddValCount 0 = 0`. -/
@[simp]
theorem oddPrimeOddValCount_zero : oddPrimeOddValCount 0 = 0 := by
  rw [oddPrimeOddValCount_eq_modNegOneOddValCount_two, modNegOneOddValCount_zero]

/-- `oddPrimeOddValCount 1 = 0`. -/
@[simp]
theorem oddPrimeOddValCount_one : oddPrimeOddValCount 1 = 0 := by
  rw [oddPrimeOddValCount_eq_modNegOneOddValCount_two, modNegOneOddValCount_one]

/-- Additivity of `oddPrimeOddValCount` on coprime arguments. -/
theorem oddPrimeOddValCount_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    oddPrimeOddValCount (m * n) = oddPrimeOddValCount m + oddPrimeOddValCount n := by
  simp only [oddPrimeOddValCount_eq_modNegOneOddValCount_two]
  exact modNegOneOddValCount_mul_of_coprime 2 hcop

end Papers.arxiv_2607_18981
