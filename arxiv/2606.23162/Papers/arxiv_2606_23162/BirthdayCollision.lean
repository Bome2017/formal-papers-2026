module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birthday-Paradox Collision Detection (`Lemma \ref{KscK}`)

Proves `Lemma \ref{KscK}` (`main.tex:412-414`): if a map `Ψ : Γ → G` on a finite domain `Γ` has
`|Γ_*| ≥ |Γ| / 8`, then `m = 1200 * (Nat.sqrt |Γ| + 1) = O(√|Γ|)` independent uniformly random
samples `x⁽¹⁾, …, x⁽ᵐ⁾ ∈ Γ` contain a collision `x⁽ᵏ⁾ ≠ x⁽ʲ⁾` with `Ψ(x⁽ᵏ⁾) = Ψ(x⁽ʲ⁾)` with
probability at least `5 / 6`.

The proof splits the `m = 2K` samples into two independent halves of size `K`, extracts at least
`|Γ_*| / 3 ≥ |Γ| / 24` disjoint colliding pairs via `exists_disjoint_collision_pairs`, bounds the
number of pairs hit by the first half via negative correlation and Chebyshev's inequality, and
applies the elementary rational bound `(1 - x)^K ≤ 1 / (1 + K x)` to the second half.

## Main definitions

* `birthdayHalfSamples`, `birthdaySamples`: explicit sample counts `K = 600 * (Nat.sqrt n + 1)`
  and `m = 2 * K`.
* `HasCollisionSample`: predicate asserting that a sample tuple contains `x_j ≠ x_k` with
  `Ψ x_j = Ψ x_k`.

## Main results

* `birthday_collision_prob_ge`: `Lemma \ref{KscK}` (`main.tex:412-414`), showing that at least
  `(5 / 6) * |Γ|^m` tuples of length `m = birthdaySamples |Γ|` witness a collision.
-/

public section

namespace Papers.arxiv_2606_23162

open Finset

/-- Half-sample size `K(n) = 600 * (Nat.sqrt n + 1)` used in the two-half birthday analysis. -/
def birthdayHalfSamples (n : ℕ) : ℕ :=
  600 * (Nat.sqrt n + 1)

/-- Total sample count `m(n) = 2 * birthdayHalfSamples n = O(√n)` for `Lemma \ref{KscK}`. -/
def birthdaySamples (n : ℕ) : ℕ :=
  2 * birthdayHalfSamples n

/-- Closed-form formula for `birthdaySamples n`. -/
theorem birthdaySamples_eq (n : ℕ) : birthdaySamples n = 1200 * (Nat.sqrt n + 1) := by
  unfold birthdaySamples birthdayHalfSamples; ring

/-- A tuple `xs : Fin m → Γ` detects a collision of `Ψ` if it contains two distinct values with
equal `Ψ`-images (`main.tex:352, 413`). -/
@[expose]
def HasCollisionSample {Γ G : Type*} {m : ℕ} (Ψ : Γ → G) (xs : Fin m → Γ) : Prop :=
  ∃ j k : Fin m, xs j ≠ xs k ∧ Ψ (xs j) = Ψ (xs k)

/-- Decidability of `HasCollisionSample` on types with decidable equality. -/
instance instDecidableHasCollisionSample {Γ G : Type*} [DecidableEq Γ] [DecidableEq G] {m : ℕ}
    (Ψ : Γ → G) (xs : Fin m → Γ) : Decidable (HasCollisionSample Ψ xs) :=
  inferInstanceAs (Decidable (∃ j k : Fin m, xs j ≠ xs k ∧ Ψ (xs j) = Ψ (xs k)))

/-- Partitioning a finset by a predicate and its negation preserves total cardinality. -/
private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

/-- Elementary Bernoulli inequality: `(1 - x)^k * (1 + k * x) ≤ 1` for `0 ≤ x ≤ 1`. -/
private theorem one_sub_pow_mul_one_add_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k * (1 + (k : ℝ) * x) ≤ 1 := by
  have h1 : 1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      have hpos : 0 ≤ 1 + x := by linarith
      have hmul : (1 + (k : ℝ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
        mul_le_mul_of_nonneg_right ih hpos
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [pow_succ]
      nlinarith [sq_nonneg x]
  have h2 : (1 - x) ^ k * (1 + (k : ℝ) * x) ≤ (1 - x) ^ k * (1 + x) ^ k :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) k)
  have h3 : (1 - x) ^ k * (1 + x) ^ k = (1 - x ^ 2) ^ k := by
    rw [← mul_pow]; congr 1; ring
  have h4 : (1 - x ^ 2) ^ k ≤ 1 ^ k :=
    pow_le_pow_left₀ (by nlinarith) (by nlinarith) k
  rw [one_pow] at h4
  linarith

/-- Rational upper bound `(1 - x)^k ≤ 1 / (1 + k * x)` for `0 ≤ x ≤ 1`. -/
private theorem one_sub_pow_le_inv_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ 1 / (1 + (k : ℝ) * x) := by
  have hden : 0 < 1 + (k : ℝ) * x := by positivity
  rw [le_div_iff₀ hden]
  exact one_sub_pow_mul_one_add_le_one hx0 hx1 k

/-- Counting tuples `Fin K → Γ` avoiding a finset `A ⊆ Finset.univ`. -/
private theorem card_avoid_finset {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (K : ℕ) (A : Finset Γ) :
    (Finset.univ.filter fun u : Fin K → Γ => ∀ i : Fin K, u i ∉ A).card =
      (Fintype.card Γ - A.card) ^ K := by
  let S : Finset Γ := Finset.univ \ A
  have hScard : S.card = Fintype.card Γ - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  have hbij : (Finset.univ.filter fun u : Fin K → Γ => ∀ i : Fin K, u i ∉ A).card =
      Fintype.card (Fin K → S) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun u hu => fun i =>
        ⟨u i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2 i⟩⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro u₁ _ u₂ _ hEq
      ext i
      exact congrArg Subtype.val (congrFun hEq i)
    · intro f _
      refine ⟨fun i => (f i).val, ?_, by ext i; rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      intro i
      exact (Finset.mem_sdiff.mp (f i).property).2
  rw [hbij, Fintype.card_pi]
  simp only [Fintype.card_coe, hScard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- First and second moment bounds for the number of disjoint colliding pairs hit by a random
half-sample `u : Fin K → Γ`. -/
private theorem birthday_hit_moments {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (K : ℕ)
    (hN_ge4 : 4 ≤ Fintype.card Γ) (pairs : Finset (Γ × Γ))
    (hpair_ne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hpair_disj : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    let N : ℕ := Fintype.card Γ
    let p₀ : ℝ := 1 - (1 - 2 / (N : ℝ)) ^ K
    let μ : ℝ := (pairs.card : ℝ) * p₀
    let M (u : Fin K → Γ) : ℕ := (pairs.filter fun p => ∃ i : Fin K, u i = p.1 ∨ u i = p.2).card
    (∑ u : Fin K → Γ, (M u : ℝ)) = μ * (N : ℝ) ^ K ∧
    (∑ u : Fin K → Γ, (M u : ℝ) ^ 2) ≤ (μ ^ 2 + μ) * (N : ℝ) ^ K := by
  classical
  intro N p₀ μ M
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNK_pos : (0 : ℝ) < (N : ℝ) ^ K := pow_pos hN_pos K
  let hitPair (p : Γ × Γ) (u : Fin K → Γ) : Prop := ∃ i : Fin K, u i = p.1 ∨ u i = p.2
  have hhit_one : ∀ p ∈ pairs,
      (Finset.univ.filter fun u : Fin K → Γ => hitPair p u).card + (N - 2) ^ K = N ^ K := by
    intro p hp
    have hcompl : (Finset.univ.filter fun u : Fin K → Γ => ¬ hitPair p u).card = (N - 2) ^ K := by
      have heq : (Finset.univ.filter fun u : Fin K → Γ => ¬ hitPair p u) =
          Finset.univ.filter fun u : Fin K → Γ => ∀ i : Fin K, u i ∉ ({p.1, p.2} : Finset Γ) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, hitPair, not_exists, not_or,
          mem_insert, mem_singleton]
      rw [heq, card_avoid_finset, Finset.card_pair (hpair_ne p hp)]
    rw [← hcompl, card_filter_add_not, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hhit_two : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
      (Finset.univ.filter fun u : Fin K → Γ => hitPair p u ∧ hitPair q u).card +
        2 * (N - 2) ^ K = N ^ K + (N - 4) ^ K := by
    intro p hp q hq hpq
    obtain ⟨h11, h12, h21, h22⟩ := hpair_disj p hp q hq hpq
    let A : Finset (Fin K → Γ) := Finset.univ.filter fun u => ¬ hitPair p u
    let B : Finset (Fin K → Γ) := Finset.univ.filter fun u => ¬ hitPair q u
    have hA : A.card = (N - 2) ^ K := by
      have heq : A = Finset.univ.filter fun u : Fin K → Γ =>
          ∀ i : Fin K, u i ∉ ({p.1, p.2} : Finset Γ) := by ext u; simp [A, hitPair]
      rw [heq, card_avoid_finset, Finset.card_pair (hpair_ne p hp)]
    have hB : B.card = (N - 2) ^ K := by
      have heq : B = Finset.univ.filter fun u : Fin K → Γ =>
          ∀ i : Fin K, u i ∉ ({q.1, q.2} : Finset Γ) := by ext u; simp [B, hitPair]
      rw [heq, card_avoid_finset, Finset.card_pair (hpair_ne q hq)]
    have hAB : (A ∩ B).card = (N - 4) ^ K := by
      let S4 : Finset Γ := {p.1, p.2, q.1, q.2}
      have hS4_card : S4.card = 4 := by
        simp only [S4]
        rw [Finset.card_insert_of_notMem (by simp [hpair_ne p hp, h11, h12]),
          Finset.card_insert_of_notMem (by simp [h21, h22]),
          Finset.card_pair (hpair_ne q hq)]
      have heq : A ∩ B = Finset.univ.filter fun u : Fin K → Γ => ∀ i : Fin K, u i ∉ S4 := by
        ext u
        simp only [A, B, S4, mem_inter, mem_filter, mem_univ, true_and, hitPair, not_exists,
          not_or, mem_insert, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ i => ⟨(h1 i).1, (h1 i).2, (h2 i).1, (h2 i).2⟩,
          fun h => ⟨fun i => ⟨(h i).1, (h i).2.1⟩, fun i => ⟨(h i).2.2.1, (h i).2.2.2⟩⟩⟩
      rw [heq, card_avoid_finset, hS4_card]
    have hcompl : (Finset.univ.filter fun u : Fin K → Γ => hitPair p u ∧ hitPair q u).card +
        (A ∪ B).card = N ^ K := by
      have hneg :
          A ∪ B = Finset.univ.filter fun u : Fin K → Γ => ¬ (hitPair p u ∧ hitPair q u) := by
        ext u; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, not_and_or]
      rw [hneg, card_filter_add_not, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hinc := Finset.card_union_add_card_inter A B
    omega
  have h2N_eq : ((N - 2 : ℕ) : ℝ) / (N : ℝ) = 1 - 2 / (N : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]; field_simp
  have h4N_eq : ((N - 4 : ℕ) : ℝ) / (N : ℝ) = 1 - 4 / (N : ℝ) := by
    rw [Nat.cast_sub (by omega : 4 ≤ N), Nat.cast_ofNat]; field_simp
  constructor
  · have hnat : ∑ u : Fin K → Γ, M u =
        ∑ p ∈ pairs, (Finset.univ.filter fun u : Fin K → Γ => hitPair p u).card := by
      simp only [M, hitPair, Finset.card_filter]; rw [Finset.sum_comm]
    have hR : (∑ u : Fin K → Γ, (M u : ℝ)) =
        ∑ p ∈ pairs, ((Finset.univ.filter fun u : Fin K → Γ => hitPair p u).card : ℝ) := by
      exact_mod_cast hnat
    rw [hR]
    have hterm : ∀ p ∈ pairs,
        ((Finset.univ.filter fun u : Fin K → Γ => hitPair p u).card : ℝ) = p₀ * (N : ℝ) ^ K := by
      intro p hp
      have h1 : ((Finset.univ.filter fun u : Fin K → Γ => hitPair p u).card : ℝ) +
          ((N - 2 : ℕ) : ℝ) ^ K = (N : ℝ) ^ K := by exact_mod_cast hhit_one p hp
      have hpow2 : ((N - 2 : ℕ) : ℝ) ^ K = (1 - 2 / (N : ℝ)) ^ K * (N : ℝ) ^ K := by
        rw [← h2N_eq, div_pow, div_mul_cancel₀ _ (ne_of_gt hNK_pos)]
      dsimp only [p₀]; linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    dsimp only [μ]; ring
  · have hnat : ∑ u : Fin K → Γ, M u ^ 2 =
        ∑ p ∈ pairs, ∑ q ∈ pairs,
          (Finset.univ.filter fun u : Fin K → Γ => hitPair p u ∧ hitPair q u).card := by
      calc ∑ u : Fin K → Γ, M u ^ 2
          = ∑ u : Fin K → Γ, (∑ p ∈ pairs, if hitPair p u then 1 else 0) *
              (∑ q ∈ pairs, if hitPair q u then 1 else 0) :=
            Finset.sum_congr rfl fun u _ => by simp only [M, hitPair, Finset.card_filter, sq]
        _ = ∑ u : Fin K → Γ, ∑ p ∈ pairs, ∑ q ∈ pairs,
              (if hitPair p u then 1 else 0) * (if hitPair q u then 1 else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = ∑ p ∈ pairs, ∑ q ∈ pairs, ∑ u : Fin K → Γ,
              (if hitPair p u ∧ hitPair q u then 1 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => by
              split_ifs <;> simp_all
        _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
            rw [Finset.card_filter]
    have hR : (∑ u : Fin K → Γ, (M u : ℝ) ^ 2) =
        ∑ p ∈ pairs, ∑ q ∈ pairs,
          ((Finset.univ.filter fun u : Fin K → Γ => hitPair p u ∧ hitPair q u).card : ℝ) := by
      exact_mod_cast hnat
    rw [hR]
    have hpair_le : ∀ p ∈ pairs, ∀ q ∈ pairs,
        ((Finset.univ.filter fun u : Fin K → Γ => hitPair p u ∧ hitPair q u).card : ℝ) ≤
          (if p = q then p₀ else p₀ ^ 2) * (N : ℝ) ^ K := by
      intro p hp q hq
      by_cases hpq : p = q
      · subst hpq
        simp only [ite_true, and_self]
        have h1 : ((Finset.univ.filter fun u : Fin K → Γ => hitPair p u).card : ℝ) +
            ((N - 2 : ℕ) : ℝ) ^ K = (N : ℝ) ^ K := by exact_mod_cast hhit_one p hp
        have hpow2 : ((N - 2 : ℕ) : ℝ) ^ K = (1 - 2 / (N : ℝ)) ^ K * (N : ℝ) ^ K := by
          rw [← h2N_eq, div_pow, div_mul_cancel₀ _ (ne_of_gt hNK_pos)]
        dsimp only [p₀]; linarith
      · simp only [hpq, ↓reduceIte]
        have h1 : ((Finset.univ.filter fun u : Fin K → Γ => hitPair p u ∧ hitPair q u).card : ℝ) +
            2 * ((N - 2 : ℕ) : ℝ) ^ K = (N : ℝ) ^ K + ((N - 4 : ℕ) : ℝ) ^ K := by
          exact_mod_cast hhit_two p hp q hq hpq
        have hpow2 : ((N - 2 : ℕ) : ℝ) ^ K = (1 - 2 / (N : ℝ)) ^ K * (N : ℝ) ^ K := by
          rw [← h2N_eq, div_pow, div_mul_cancel₀ _ (ne_of_gt hNK_pos)]
        have hpow4 : ((N - 4 : ℕ) : ℝ) ^ K = (1 - 4 / (N : ℝ)) ^ K * (N : ℝ) ^ K := by
          rw [← h4N_eq, div_pow, div_mul_cancel₀ _ (ne_of_gt hNK_pos)]
        have hneg_corr : (1 - 4 / (N : ℝ)) ^ K ≤ ((1 - 2 / (N : ℝ)) ^ 2) ^ K := by
          refine pow_le_pow_left₀ ?_ ?_ K
          · rw [sub_nonneg, div_le_one hN_pos]; exact_mod_cast hN_ge4
          · have hsq : (1 - 2 / (N : ℝ)) ^ 2 = 1 - 4 / (N : ℝ) + (2 / (N : ℝ)) ^ 2 := by ring
            linarith [sq_nonneg (2 / (N : ℝ))]
        have hpow_sq : ((1 - 2 / (N : ℝ)) ^ 2) ^ K = ((1 - 2 / (N : ℝ)) ^ K) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        have hp₀_sq : p₀ ^ 2 = 1 - 2 * (1 - 2 / (N : ℝ)) ^ K + ((1 - 2 / (N : ℝ)) ^ K) ^ 2 := by
          dsimp only [p₀]; ring
        rw [hpow_sq] at hneg_corr
        have hmul : (1 - 4 / (N : ℝ)) ^ K * (N : ℝ) ^ K ≤
            ((1 - 2 / (N : ℝ)) ^ K) ^ 2 * (N : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right hneg_corr (le_of_lt hNK_pos)
        linarith
    calc ∑ p ∈ pairs, ∑ q ∈ pairs,
            ((Finset.univ.filter fun u : Fin K → Γ => hitPair p u ∧ hitPair q u).card : ℝ)
        ≤ ∑ p ∈ pairs, ∑ q ∈ pairs, (if p = q then p₀ else p₀ ^ 2) * (N : ℝ) ^ K :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair_le p hp q hq
      _ = (∑ p ∈ pairs, ∑ q ∈ pairs, (if p = q then p₀ else p₀ ^ 2)) * (N : ℝ) ^ K := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
      _ ≤ (μ ^ 2 + μ) * (N : ℝ) ^ K := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hNK_pos)
          have hinner : ∀ p ∈ pairs,
              ∑ q ∈ pairs, (if p = q then p₀ else p₀ ^ 2) ≤ p₀ + (pairs.card : ℝ) * p₀ ^ 2 := by
            intro p hp
            have hle : ∀ q ∈ pairs,
                (if p = q then p₀ else p₀ ^ 2) ≤ (if p = q then p₀ else 0) + p₀ ^ 2 := by
              intro q _; split_ifs <;> linarith only [sq_nonneg p₀]
            calc ∑ q ∈ pairs, (if p = q then p₀ else p₀ ^ 2)
                ≤ ∑ q ∈ pairs, ((if p = q then p₀ else 0) + p₀ ^ 2) := Finset.sum_le_sum hle
              _ = (∑ q ∈ pairs, if p = q then p₀ else 0) + ∑ _q ∈ pairs, p₀ ^ 2 :=
                  Finset.sum_add_distrib
              _ = p₀ + (pairs.card : ℝ) * p₀ ^ 2 := by
                  rw [Finset.sum_ite_eq pairs p (fun _ => p₀), Finset.sum_const, nsmul_eq_mul]
                  simp only [hp, ↓reduceIte]
          calc ∑ p ∈ pairs, ∑ q ∈ pairs, (if p = q then p₀ else p₀ ^ 2)
              ≤ ∑ _p ∈ pairs, (p₀ + (pairs.card : ℝ) * p₀ ^ 2) := Finset.sum_le_sum hinner
            _ = (pairs.card : ℝ) * (p₀ + (pairs.card : ℝ) * p₀ ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = μ ^ 2 + μ := by dsimp only [μ]; ring

/-- Core birthday-collision bound for any half-sample size `K ≥ 1200` with `K² > 360000 * |Γ|`. -/
private theorem birthday_collision_prob_ge_of_K {Γ G : Type*} [Fintype Γ] [DecidableEq Γ]
    [DecidableEq G] (Ψ : Γ → G)
    (hnonuniq : (Fintype.card Γ : ℝ) / 8 ≤ ((nonUniqueImageSet Ψ).card : ℝ))
    (hne : 0 < Fintype.card Γ) (K : ℕ) (hK_ge : 1200 ≤ K)
    (hK_sq : 360000 * Fintype.card Γ < K ^ 2) :
    (5 / 6 : ℝ) * ((Fintype.card Γ : ℝ) ^ (2 * K)) ≤
      ((Finset.univ.filter fun xs : Fin (2 * K) → Γ =>
          HasCollisionSample Ψ xs).card : ℝ) := by
  classical
  set N : ℕ := Fintype.card Γ with hN_def
  set m : ℕ := 2 * K with hm_def
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hne
  have hm_eq : m = 2 * K := rfl
  -- Complimentary count: suffices to bound non-colliding tuples by (1/6) * N^m.
  suffices hbad :
      ((Finset.univ.filter fun xs : Fin m → Γ => ¬ HasCollisionSample Ψ xs).card : ℝ) ≤
        (1 / 6 : ℝ) * ((N : ℝ) ^ m) by
    have hpart :
        (Finset.univ.filter fun xs : Fin m → Γ => HasCollisionSample Ψ xs).card +
        (Finset.univ.filter fun xs : Fin m → Γ => ¬ HasCollisionSample Ψ xs).card = N ^ m := by
      rw [card_filter_add_not, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hpartR :
        ((Finset.univ.filter fun xs : Fin m → Γ => HasCollisionSample Ψ xs).card : ℝ) +
        ((Finset.univ.filter fun xs : Fin m → Γ => ¬ HasCollisionSample Ψ xs).card : ℝ) =
        (N : ℝ) ^ m := by exact_mod_cast hpart
    linarith
  -- Extract P disjoint colliding pairs with 24 * P ≥ N.
  obtain ⟨pairs, hcard_pairs, hpair_prop, hpair_disj⟩ := exists_disjoint_collision_pairs Ψ
  set P : ℕ := pairs.card with hP_def
  have h24P : N ≤ 24 * P := by
    have h1 : (N : ℝ) ≤ 8 * ((nonUniqueImageSet Ψ).card : ℝ) := by linarith
    have h2 : ((nonUniqueImageSet Ψ).card : ℝ) ≤ 3 * (P : ℝ) := by exact_mod_cast hcard_pairs
    have h3 : (N : ℝ) ≤ 24 * (P : ℝ) := by linarith
    exact_mod_cast h3
  have hP_pos : 0 < P := by omega
  -- Subcase 1: P < 100 (small N < 2400). One pair suffices.
  by_cases hP_small : P < 100
  · have hN_lt : N < 2400 := by omega
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hP_pos
    obtain ⟨hne₀, hΨ₀⟩ := hpair_prop p₀ hp₀
    have hsub :
        (Finset.univ.filter fun xs : Fin m → Γ => ¬ HasCollisionSample Ψ xs) ⊆
          (Finset.univ.filter fun xs : Fin m → Γ => ∀ i : Fin m, xs i ∉ ({p₀.1} : Finset Γ)) ∪
          (Finset.univ.filter fun xs : Fin m → Γ => ∀ i : Fin m, xs i ∉ ({p₀.2} : Finset Γ)) := by
      intro xs hxs
      have hnc := (Finset.mem_filter.mp hxs).2
      by_cases h1 : ∃ i : Fin m, xs i = p₀.1
      · obtain ⟨i, hi⟩ := h1
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩)
        rw [Finset.mem_singleton] at hj
        exact hnc ⟨i, j, by rw [hi, hj]; exact hne₀, by rw [hi, hj]; exact hΨ₀⟩
      · push Not at h1
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩)
        exact h1 i (Finset.mem_singleton.mp hi)
    have hcard_le :
        (Finset.univ.filter fun xs : Fin m → Γ => ¬ HasCollisionSample Ψ xs).card ≤
          2 * (N - 1) ^ m := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le
        (Finset.univ.filter fun xs : Fin m → Γ => ∀ i : Fin m, xs i ∉ ({p₀.1} : Finset Γ))
        (Finset.univ.filter fun xs : Fin m → Γ => ∀ i : Fin m, xs i ∉ ({p₀.2} : Finset Γ))
      simp only [card_avoid_finset, Finset.card_singleton, ← hN_def] at h2
      omega
    have h1_le_N : 1 ≤ N := hne
    have hN1_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) * (1 - 1 / (N : ℝ)) := by
      rw [Nat.cast_sub h1_le_N, Nat.cast_one]
      field_simp
    have hpow : (((N - 1 : ℕ) ^ m : ℕ) : ℝ) = (N : ℝ) ^ m * (1 - 1 / (N : ℝ)) ^ m := by
      rw [Nat.cast_pow, hN1_eq, mul_pow]
    have hbern := one_sub_pow_le_inv_one_add
      (x := 1 / (N : ℝ)) (by positivity) (by rw [div_le_one hN_pos]; exact_mod_cast h1_le_N) m
    have hm_large : 12 * (N : ℝ) ≤ (m : ℝ) := by
      have hm_nat : 12 * N ≤ m := by
        have hsq : (12 * N) ^ 2 < m ^ 2 := by
          have hm2 : m ^ 2 = 4 * K ^ 2 := by rw [hm_eq]; ring
          have h144 : (12 * N) ^ 2 = 144 * (N * N) := by ring
          have hlt2 : 144 * (N * N) < 144 * (2400 * N) := by
            have := Nat.mul_lt_mul_of_pos_right hN_lt hne
            exact Nat.mul_lt_mul_of_pos_left this (by decide)
          have hlt3 : 144 * (2400 * N) ≤ 4 * (360000 * N) := by omega
          have hlt4 : 4 * (360000 * N) < 4 * K ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hK_sq (by decide)
          omega
        nlinarith only [hsq]
      exact_mod_cast hm_nat
    have hfrac : (1 : ℝ) / (1 + (m : ℝ) * (1 / (N : ℝ))) ≤ 1 / 13 := by
      have h13 : (13 : ℝ) ≤ 1 + (m : ℝ) * (1 / (N : ℝ)) := by
        have : (12 : ℝ) ≤ (m : ℝ) / (N : ℝ) := by
          rw [le_div_iff₀ hN_pos]; linarith
        linarith [show (m : ℝ) * (1 / (N : ℝ)) = (m : ℝ) / (N : ℝ) by ring]
      exact one_div_le_one_div_of_le (by norm_num) h13
    have hcard_R :
        ((Finset.univ.filter fun xs : Fin m → Γ => ¬ HasCollisionSample Ψ xs).card : ℝ) ≤
          2 * ((N : ℝ) ^ m * (1 - 1 / (N : ℝ)) ^ m) := by
      rw [← hpow]
      exact_mod_cast hcard_le
    have hpow_pos : (0 : ℝ) ≤ (N : ℝ) ^ m := by positivity
    have hstep : 2 * ((N : ℝ) ^ m * (1 - 1 / (N : ℝ)) ^ m) ≤ (2 / 13 : ℝ) * (N : ℝ) ^ m := by
      have hcomb : (1 - 1 / (N : ℝ)) ^ m ≤ 1 / 13 := hbern.trans hfrac
      have hmul := mul_le_mul_of_nonneg_left hcomb hpow_pos
      linarith only [hmul]
    linarith only [hcard_R, hstep, hpow_pos]
  -- Subcase 2: P ≥ 100. Split Fin (2 * K) → Γ into first half u and second half v.
  · push Not at hP_small
    -- Since all pairs are disjoint and inside Γ, 2 * P ≤ N, so N ≥ 200.
    have h2P_le_N : 2 * P ≤ N := by
      let elems : Finset Γ := pairs.biUnion fun p => {p.1, p.2}
      have hdisj :
          Set.PairwiseDisjoint (pairs : Set (Γ × Γ)) (fun p => ({p.1, p.2} : Finset Γ)) := by
        intro p hp q hq hpq
        change Disjoint ({p.1, p.2} : Finset Γ) ({q.1, q.2} : Finset Γ)
        rw [Finset.disjoint_left]
        intro x hxp hxq
        obtain ⟨h11, h12, h21, h22⟩ := hpair_disj p hp q hq hpq
        simp only [mem_insert, mem_singleton] at hxp hxq
        rcases hxp with rfl | rfl <;> rcases hxq with h | h
        · exact h11 h
        · exact h12 h
        · exact h21 h
        · exact h22 h
      have hcard_e : elems.card = 2 * P := by
        rw [Finset.card_biUnion hdisj]
        have h2 : ∀ p ∈ pairs, ({p.1, p.2} : Finset Γ).card = 2 := fun p hp =>
          Finset.card_pair (hpair_prop p hp).1
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      have hle : elems.card ≤ N := by
        simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ elems)
      omega
    have hN_ge4 : 4 ≤ N := by omega
    -- Bijection between (Fin m → Γ) and (Fin K → Γ) × (Fin K → Γ).
    let splitEquiv : (Fin m → Γ) ≃ (Fin K → Γ) × (Fin K → Γ) :=
      { toFun := fun xs =>
          (fun i => xs ⟨i.val, by omega⟩, fun i => xs ⟨K + i.val, by omega⟩)
        invFun := fun uv i =>
          if hi : i.val < K then uv.1 ⟨i.val, hi⟩ else uv.2 ⟨i.val - K, by omega⟩
        left_inv := fun xs => by
          ext i
          by_cases hi : i.val < K
          · simp only [hi, ↓reduceDIte]
          · simp only [hi, ↓reduceDIte]
            congr 1
            apply Fin.ext
            change K + (i.val - K) = i.val
            omega
        right_inv := fun uv => by
          ext i
          · simp only [i.isLt, ↓reduceDIte]
          · have hnot : ¬ (K + i.val < K) := by omega
            simp only [hnot, ↓reduceDIte]
            exact congrArg uv.2 (Fin.ext (Nat.add_sub_cancel_left K i.val)) }
    -- Count hits M(u) of pairs by the first half u : Fin K → Γ.
    let hitPair (p : Γ × Γ) (u : Fin K → Γ) : Prop :=
      ∃ i : Fin K, u i = p.1 ∨ u i = p.2
    let M (u : Fin K → Γ) : ℕ := (pairs.filter fun p => hitPair p u).card
    let p₀ : ℝ := 1 - (1 - 2 / (N : ℝ)) ^ K
    let μ : ℝ := (P : ℝ) * p₀
    have hNK_pos : (0 : ℝ) < (N : ℝ) ^ K := pow_pos hN_pos K
    obtain ⟨hsum_M, hsum_M_sq⟩ := birthday_hit_moments K hN_ge4 pairs
      (fun p hp => (hpair_prop p hp).1) hpair_disj
    -- Lower bound μ ≥ 50 and K * (μ / 2) / N ≥ 12.
    have hp₀_lb : (2 * (K : ℝ)) / ((N : ℝ) + 2 * (K : ℝ)) ≤ p₀ := by
      have hbern := one_sub_pow_le_inv_one_add (x := 2 / (N : ℝ)) (by positivity)
        (by rw [div_le_one hN_pos]; exact_mod_cast (by omega : 2 ≤ N)) K
      have halg : 1 - 1 / (1 + (K : ℝ) * (2 / (N : ℝ))) =
          2 * (K : ℝ) / ((N : ℝ) + 2 * (K : ℝ)) := by
        have hden : (N : ℝ) + 2 * (K : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      dsimp only [p₀]
      linarith
    have hμ_ge50 : 50 ≤ μ := by
      by_cases h2KN : 2 * K ≤ N
      · have h2KN_R : 2 * (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2KN
        have hp₀_KN : (K : ℝ) / (N : ℝ) ≤ p₀ := by
          refine le_trans ?_ hp₀_lb
          rw [div_le_div_iff₀ hN_pos (by positivity)]
          have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          nlinarith only [h2KN_R, hK_nn]
        have hP_N24 : (N : ℝ) / 24 ≤ (P : ℝ) := by
          have : (N : ℝ) ≤ 24 * (P : ℝ) := by exact_mod_cast h24P
          linarith
        have hK_ge1200 : (1200 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
        calc (50 : ℝ) = 1200 / 24 := by norm_num
          _ ≤ (K : ℝ) / 24 := by linarith
          _ = ((N : ℝ) / 24) * ((K : ℝ) / (N : ℝ)) := by field_simp
          _ ≤ (P : ℝ) * p₀ := mul_le_mul hP_N24 hp₀_KN (by positivity) (by positivity)
      · push Not at h2KN
        have h2KN_R : (N : ℝ) < 2 * (K : ℝ) := by exact_mod_cast h2KN
        have hp₀_half : (1 / 2 : ℝ) ≤ p₀ := by
          refine le_trans ?_ hp₀_lb
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        have hP_100 : (100 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_small
        calc (50 : ℝ) = 100 * (1 / 2) := by norm_num
          _ ≤ (P : ℝ) * p₀ := mul_le_mul hP_100 hp₀_half (by norm_num) (by positivity)
    have hKμ_ge12 : 12 * (N : ℝ) ≤ (K : ℝ) * (μ / 2) := by
      by_cases h2KN : 2 * K ≤ N
      · have h2KN_R : 2 * (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2KN
        have hp₀_KN : (K : ℝ) / (N : ℝ) ≤ p₀ := by
          refine le_trans ?_ hp₀_lb
          rw [div_le_div_iff₀ hN_pos (by positivity)]
          have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          nlinarith only [h2KN_R, hK_nn]
        have hP_N24 : (N : ℝ) / 24 ≤ (P : ℝ) := by
          have : (N : ℝ) ≤ 24 * (P : ℝ) := by exact_mod_cast h24P
          linarith
        have hμ_K24 : (K : ℝ) / 24 ≤ μ := by
          calc (K : ℝ) / 24 = ((N : ℝ) / 24) * ((K : ℝ) / (N : ℝ)) := by field_simp
            _ ≤ (P : ℝ) * p₀ := mul_le_mul hP_N24 hp₀_KN (by positivity) (by positivity)
        have hKsq_R : 360000 * (N : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast le_of_lt hK_sq
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith only [hμ_K24, hKsq_R, hK_nn, hN_pos]
      · push Not at h2KN
        have h2KN_R : (N : ℝ) < 2 * (K : ℝ) := by exact_mod_cast h2KN
        nlinarith only [h2KN_R, hμ_ge50, hN_pos]
    -- Partition first halves u into Low (M u < μ / 2) and High (μ / 2 ≤ M u).
    let LowU : Finset (Fin K → Γ) := Finset.univ.filter fun u => (M u : ℝ) < μ / 2
    let HighU : Finset (Fin K → Γ) := Finset.univ.filter fun u => μ / 2 ≤ (M u : ℝ)
    -- Bound LowU by Chebyshev: |LowU| ≤ (4 / μ) * N^K ≤ (2 / 25) * N^K.
    have hLow_card : (LowU.card : ℝ) ≤ (2 / 25 : ℝ) * (N : ℝ) ^ K := by
      have hvar : ∑ u : Fin K → Γ, ((M u : ℝ) - μ) ^ 2 ≤ μ * (N : ℝ) ^ K := by
        have hexp : ∑ u : Fin K → Γ, ((M u : ℝ) - μ) ^ 2 =
            (∑ u : Fin K → Γ, (M u : ℝ) ^ 2) - 2 * μ * (∑ u : Fin K → Γ, (M u : ℝ)) +
              μ ^ 2 * (N : ℝ) ^ K := by
          have h1 : ∀ u : Fin K → Γ, ((M u : ℝ) - μ) ^ 2 =
              (M u : ℝ) ^ 2 - 2 * μ * (M u : ℝ) + μ ^ 2 := fun u => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow]
          ring
        rw [hexp, hsum_M]
        linarith
      have hmarkov : (LowU.card : ℝ) * (μ / 2) ^ 2 ≤ ∑ u : Fin K → Γ, ((M u : ℝ) - μ) ^ 2 := by
        calc (LowU.card : ℝ) * (μ / 2) ^ 2
            = ∑ _u ∈ LowU, (μ / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ LowU, ((M u : ℝ) - μ) ^ 2 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hlt : (M u : ℝ) < μ / 2 := (Finset.mem_filter.mp hu).2
              nlinarith only [hlt, hμ_ge50]
          _ ≤ ∑ u : Fin K → Γ, ((M u : ℝ) - μ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => sq_nonneg _)
      have hcheb : (LowU.card : ℝ) * (μ / 2) ^ 2 ≤ μ * (N : ℝ) ^ K := hmarkov.trans hvar
      have hμ_pos : 0 < μ := by linarith only [hμ_ge50]
      have hLow_nn : (0 : ℝ) ≤ (LowU.card : ℝ) := Nat.cast_nonneg _
      have h1 : μ * ((25 / 2 : ℝ) * (LowU.card : ℝ)) ≤ (LowU.card : ℝ) * (μ / 2) ^ 2 := by
        have hstep : (25 / 2 : ℝ) * μ ≤ (μ / 2) ^ 2 := by nlinarith only [hμ_ge50]
        have hmul := mul_le_mul_of_nonneg_left hstep hLow_nn
        linarith only [hmul]
      have h2 : (25 / 2 : ℝ) * (LowU.card : ℝ) ≤ (N : ℝ) ^ K :=
        le_of_mul_le_mul_left (h1.trans hcheb) hμ_pos
      linarith only [h2]
    -- For each u ∈ HighU, bound the number of v : Fin K → Γ with ¬ HasCollisionSample Ψ (u, v).
    have hHigh_v : ∀ u ∈ HighU,
        ((Finset.univ.filter fun v : Fin K → Γ =>
            ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ) ≤
          (1 / 13 : ℝ) * (N : ℝ) ^ K := by
      intro u hu
      have hMu : μ / 2 ≤ (M u : ℝ) := (Finset.mem_filter.mp hu).2
      by_cases hu_coll : HasCollisionSample Ψ u
      · -- u already has a collision, so NO v avoids collision!
        have hempty : (Finset.univ.filter fun v : Fin K → Γ =>
            ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v _
          push Not
          obtain ⟨j, k, hne_jk, hΨ_jk⟩ := hu_coll
          refine ⟨⟨j.val, by omega⟩, ⟨k.val, by omega⟩, ?_, ?_⟩
          · simpa [splitEquiv, j.isLt, k.isLt] using hne_jk
          · simpa [splitEquiv, j.isLt, k.isLt] using hΨ_jk
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        positivity
      · -- For each p ∈ pairs hit by u, pick its partner missing from u.
        let hitS : Finset (Γ × Γ) := pairs.filter fun p => hitPair p u
        let partner (p : Γ × Γ) : Γ := if ∃ i : Fin K, u i = p.1 then p.2 else p.1
        let targets : Finset Γ := hitS.image partner
        have hinj_partner : Set.InjOn partner (hitS : Set (Γ × Γ)) := by
          intro p hp q hq hEq
          by_contra hpq
          have hp_mem : p ∈ pairs := (Finset.mem_filter.mp hp).1
          have hq_mem : q ∈ pairs := (Finset.mem_filter.mp hq).1
          obtain ⟨h11, h12, h21, h22⟩ := hpair_disj p hp_mem q hq_mem hpq
          dsimp only [partner] at hEq
          split_ifs at hEq
          · exact h22 hEq
          · exact h21 hEq
          · exact h12 hEq
          · exact h11 hEq
        have htargets_card : targets.card = M u := Finset.card_image_of_injOn hinj_partner
        have hsub_v :
            (Finset.univ.filter fun v : Fin K → Γ =>
              ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))) ⊆
            (Finset.univ.filter fun v : Fin K → Γ => ∀ j : Fin K, v j ∉ targets) := by
          intro v hv
          have hnc := (Finset.mem_filter.mp hv).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
          obtain ⟨p, hp_hit, hp_eq⟩ := Finset.mem_image.mp hj
          have hp_pairs : p ∈ pairs := (Finset.mem_filter.mp hp_hit).1
          have hp_h : hitPair p u := (Finset.mem_filter.mp hp_hit).2
          obtain ⟨hne_p, hΨ_p⟩ := hpair_prop p hp_pairs
          dsimp only [partner] at hp_eq
          by_cases h1 : ∃ i : Fin K, u i = p.1
          · simp only [h1, ↓reduceIte] at hp_eq
            obtain ⟨i, hi⟩ := h1
            apply hnc
            refine ⟨⟨i.val, by omega⟩, ⟨K + j.val, by omega⟩, ?_, ?_⟩
            · have hnot : ¬ (K + j.val < K) := by omega
              have hsub : K + j.val - K = j.val := by omega
              simp only [splitEquiv, i.isLt, hnot, ↓reduceDIte, Equiv.coe_fn_symm_mk]
              have hfj : (⟨K + j.val - K, by omega⟩ : Fin K) = j := Fin.ext hsub
              rw [hfj, hi, ← hp_eq]
              exact hne_p
            · have hnot : ¬ (K + j.val < K) := by omega
              have hsub : K + j.val - K = j.val := by omega
              simp only [splitEquiv, i.isLt, hnot, ↓reduceDIte, Equiv.coe_fn_symm_mk]
              have hfj : (⟨K + j.val - K, by omega⟩ : Fin K) = j := Fin.ext hsub
              rw [hfj, hi, ← hp_eq]
              exact hΨ_p
          · simp only [h1, ↓reduceIte] at hp_eq
            obtain ⟨i, hi⟩ := hp_h
            have hi2 : u i = p.2 := hi.resolve_left fun h => h1 ⟨i, h⟩
            apply hnc
            refine ⟨⟨i.val, by omega⟩, ⟨K + j.val, by omega⟩, ?_, ?_⟩
            · have hnot : ¬ (K + j.val < K) := by omega
              have hsub : K + j.val - K = j.val := by omega
              simp only [splitEquiv, i.isLt, hnot, ↓reduceDIte, Equiv.coe_fn_symm_mk]
              have hfj : (⟨K + j.val - K, by omega⟩ : Fin K) = j := Fin.ext hsub
              rw [hfj, hi2, ← hp_eq]
              exact hne_p.symm
            · have hnot : ¬ (K + j.val < K) := by omega
              have hsub : K + j.val - K = j.val := by omega
              simp only [splitEquiv, i.isLt, hnot, ↓reduceDIte, Equiv.coe_fn_symm_mk]
              have hfj : (⟨K + j.val - K, by omega⟩ : Fin K) = j := Fin.ext hsub
              rw [hfj, hi2, ← hp_eq]
              exact hΨ_p.symm
        have hcard_v :
            (Finset.univ.filter fun v : Fin K → Γ =>
              ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card ≤ (N - M u) ^ K := by
          have h1 := Finset.card_le_card hsub_v
          rw [card_avoid_finset, htargets_card] at h1
          exact h1
        have hMu_le_N : M u ≤ N := by
          have h1 : M u ≤ P := Finset.card_filter_le _ _
          omega
        have hNM_eq : ((N - M u : ℕ) : ℝ) = (N : ℝ) * (1 - (M u : ℝ) / (N : ℝ)) := by
          rw [Nat.cast_sub hMu_le_N]
          field_simp
        have hpow_v : (((N - M u : ℕ) ^ K : ℕ) : ℝ) =
            (N : ℝ) ^ K * (1 - (M u : ℝ) / (N : ℝ)) ^ K := by
          rw [Nat.cast_pow, hNM_eq, mul_pow]
        have hbern := one_sub_pow_le_inv_one_add (x := (M u : ℝ) / (N : ℝ)) (by positivity)
          (by rw [div_le_one hN_pos]; exact_mod_cast hMu_le_N) K
        have h13 : (13 : ℝ) ≤ 1 + (K : ℝ) * ((M u : ℝ) / (N : ℝ)) := by
          have hKM : 12 * (N : ℝ) ≤ (K : ℝ) * (M u : ℝ) := by
            have hmulK : (K : ℝ) * (μ / 2) ≤ (K : ℝ) * (M u : ℝ) :=
              mul_le_mul_of_nonneg_left hMu (Nat.cast_nonneg K)
            linarith only [hKμ_ge12, hmulK]
          have hdiv : (12 : ℝ) ≤ (K : ℝ) * (M u : ℝ) / (N : ℝ) := by
            rw [le_div_iff₀ hN_pos]; linarith only [hKM]
          have hring : (K : ℝ) * ((M u : ℝ) / (N : ℝ)) = (K : ℝ) * (M u : ℝ) / (N : ℝ) := by ring
          linarith only [hdiv, hring]
        have hfrac : (1 - (M u : ℝ) / (N : ℝ)) ^ K ≤ 1 / 13 :=
          hbern.trans (one_div_le_one_div_of_le (by norm_num) h13)
        have hR : ((Finset.univ.filter fun v : Fin K → Γ =>
            ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ) ≤
            (N : ℝ) ^ K * (1 - (M u : ℝ) / (N : ℝ)) ^ K := by
          rw [← hpow_v]
          exact_mod_cast hcard_v
        have hmul := mul_le_mul_of_nonneg_left hfrac (le_of_lt hNK_pos)
        linarith only [hR, hmul]
    -- Combine LowU and HighU totals via splitEquiv.
    have hsplit_card :
        (Finset.univ.filter fun xs : Fin m → Γ => ¬ HasCollisionSample Ψ xs).card =
          ∑ u : Fin K → Γ,
            (Finset.univ.filter fun v : Fin K → Γ =>
              ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card := by
      have h1 : (Finset.univ.filter fun xs : Fin m → Γ => ¬ HasCollisionSample Ψ xs).card =
          (Finset.univ.filter fun uv : (Fin K → Γ) × (Fin K → Γ) =>
            ¬ HasCollisionSample Ψ (splitEquiv.symm uv)).card := by
        refine Finset.card_bij (fun xs _ => splitEquiv xs) ?_ ?_ ?_
        · intro xs hxs
          simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at hxs ⊢
          exact hxs
        · intro x₁ _ x₂ _ hEq; exact splitEquiv.injective hEq
        · intro uv huv
          refine ⟨splitEquiv.symm uv, ?_, Equiv.apply_symm_apply _ _⟩
          simp only [mem_filter, mem_univ, true_and] at huv ⊢
          exact huv
      rw [h1, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter]
    have hR_total :
        ((Finset.univ.filter fun xs : Fin m → Γ => ¬ HasCollisionSample Ψ xs).card : ℝ) =
          ∑ u : Fin K → Γ,
            ((Finset.univ.filter fun v : Fin K → Γ =>
              ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ) := by
      exact_mod_cast hsplit_card
    have hdisj_LH : Disjoint LowU HighU := by
      rw [Finset.disjoint_left]
      intro u hL hH
      have h1 := (Finset.mem_filter.mp hL).2
      have h2 := (Finset.mem_filter.mp hH).2
      linarith only [h1, h2]
    have hunion_LH : LowU ∪ HighU = Finset.univ := by
      ext u
      simp only [LowU, HighU, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact lt_or_ge _ _
    have hsplit_LH :
        (∑ u : Fin K → Γ, ((Finset.univ.filter fun v : Fin K → Γ =>
            ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ)) =
        (∑ u ∈ LowU, ((Finset.univ.filter fun v : Fin K → Γ =>
            ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ)) +
        (∑ u ∈ HighU, ((Finset.univ.filter fun v : Fin K → Γ =>
            ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ)) := by
      let f_u (u : Fin K → Γ) : ℝ := ((Finset.univ.filter fun v : Fin K → Γ =>
        ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ)
      change ∑ u ∈ Finset.univ, f_u u = ∑ u ∈ LowU, f_u u + ∑ u ∈ HighU, f_u u
      rw [← hunion_LH, Finset.sum_union hdisj_LH]
    rw [hR_total, hsplit_LH]
    have hLow_sum :
        ∑ u ∈ LowU, ((Finset.univ.filter fun v : Fin K → Γ =>
            ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ) ≤
          (LowU.card : ℝ) * (N : ℝ) ^ K := by
      calc ∑ u ∈ LowU, ((Finset.univ.filter fun v : Fin K → Γ =>
              ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ)
          ≤ ∑ _u ∈ LowU, (N : ℝ) ^ K := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hle : (Finset.univ.filter fun v : Fin K → Γ =>
                ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card ≤ N ^ K := by
              calc _ ≤ (Finset.univ : Finset (Fin K → Γ)).card := Finset.card_filter_le _ _
                _ = N ^ K := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            exact_mod_cast hle
        _ = (LowU.card : ℝ) * (N : ℝ) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
    have hHigh_sum :
        ∑ u ∈ HighU, ((Finset.univ.filter fun v : Fin K → Γ =>
            ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ) ≤
          (1 / 13 : ℝ) * (N : ℝ) ^ K * (N : ℝ) ^ K := by
      calc ∑ u ∈ HighU, ((Finset.univ.filter fun v : Fin K → Γ =>
              ¬ HasCollisionSample Ψ (splitEquiv.symm (u, v))).card : ℝ)
          ≤ ∑ _u ∈ HighU, ((1 / 13 : ℝ) * (N : ℝ) ^ K) := Finset.sum_le_sum hHigh_v
        _ = (HighU.card : ℝ) * ((1 / 13 : ℝ) * (N : ℝ) ^ K) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ K * ((1 / 13 : ℝ) * (N : ℝ) ^ K) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : HighU.card ≤ N ^ K := by
              calc HighU.card ≤ (Finset.univ : Finset (Fin K → Γ)).card := Finset.card_filter_le _ _
                _ = N ^ K := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            exact_mod_cast hle
        _ = (1 / 13 : ℝ) * (N : ℝ) ^ K * (N : ℝ) ^ K := by ring
    have hNm_eq : (N : ℝ) ^ m = (N : ℝ) ^ K * (N : ℝ) ^ K := by
      rw [hm_eq, two_mul, pow_add]
    have hLow_bound :
        (LowU.card : ℝ) * (N : ℝ) ^ K ≤ (2 / 25 : ℝ) * ((N : ℝ) ^ K * (N : ℝ) ^ K) := by
      have := mul_le_mul_of_nonneg_right hLow_card (le_of_lt hNK_pos)
      linarith only [this]
    rw [hNm_eq]
    have hpos_sq : (0 : ℝ) < (N : ℝ) ^ K * (N : ℝ) ^ K := mul_pos hNK_pos hNK_pos
    linarith only [hLow_sum, hLow_bound, hHigh_sum, hpos_sq]

/-- **Lemma `KscK`** (`main.tex:412-414`): If `|Γ_*| ≥ |Γ| / 8` (and `Γ` is nonempty), then
among all `|Γ|^m` tuples of `m = birthdaySamples |Γ|` elements of `Γ`, at least `(5 / 6) * |Γ|^m`
contain a pair `x_j ≠ x_k` with `Ψ x_j = Ψ x_k`. -/
theorem birthday_collision_prob_ge {Γ G : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq G]
    (Ψ : Γ → G) (hnonuniq : (Fintype.card Γ : ℝ) / 8 ≤ ((nonUniqueImageSet Ψ).card : ℝ))
    (hne : 0 < Fintype.card Γ) :
    (5 / 6 : ℝ) * ((Fintype.card Γ : ℝ) ^ birthdaySamples (Fintype.card Γ)) ≤
      ((Finset.univ.filter fun xs : Fin (birthdaySamples (Fintype.card Γ)) → Γ =>
          HasCollisionSample Ψ xs).card : ℝ) := by
  have hK_ge : 1200 ≤ birthdayHalfSamples (Fintype.card Γ) := by
    unfold birthdayHalfSamples
    have : 1 ≤ Nat.sqrt (Fintype.card Γ) := Nat.sqrt_pos.mpr hne
    omega
  have hK_sq : 360000 * Fintype.card Γ < birthdayHalfSamples (Fintype.card Γ) ^ 2 := by
    unfold birthdayHalfSamples
    rw [mul_pow]
    have h600 : 600 ^ 2 = 360000 := by decide
    have hsqrt : Fintype.card Γ < (Nat.sqrt (Fintype.card Γ) + 1) ^ 2 := by
      simpa only [sq] using Nat.lt_succ_sqrt (Fintype.card Γ)
    rw [h600]
    exact Nat.mul_lt_mul_of_pos_left hsqrt (by decide)
  exact birthday_collision_prob_ge_of_K Ψ hnonuniq hne (birthdayHalfSamples (Fintype.card Γ))
    hK_ge hK_sq

end Papers.arxiv_2606_23162
