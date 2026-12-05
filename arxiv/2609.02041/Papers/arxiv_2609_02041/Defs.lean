module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "Sparse $k$-AP
   Covering Sets and the Arithmetic Kakeya Conjecture", arXiv:2609.02041,
   https://arxiv.org/abs/2609.02041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Sparse $k$-AP Covering Sets: Definitions, Counting Lower Bound, and Tensor Power

This module introduces the foundational definitions and reusable base-$N$ tensor-power machinery
from Pitchayut Saengrungkongka's paper *Sparse $k$-AP Covering Sets and the Arithmetic Kakeya
Conjecture* (`arXiv:2609.02041`).

## Main declarations

* `IsAPCovering`: predicate expressing that `A ⊆ ℕ` is $k$-AP covering (every sufficiently large
  integer `x` admits `d : ℕ` with `j * d ≤ x` and `x - j * d ∈ A` for `1 ≤ j < k`), together with
  unfolding lemmas, integer-subtraction equivalence `isAPCovering_iff_int`, monotonicity, and
  elementary witnesses (`isAPCovering_univ`, `not_isAPCovering_singleton_zero_three`).
* `KissSandorYangConjecture`: the Kiss–Sándor–Yang conjecture asserting that every $k$-AP covering
  set satisfies `|A ∩ {0, ..., n}| > c_k * n ^ ((k - 2) / (k - 1))` for infinitely many `n`.
* `ncard_inter_Icc_zero_eq`: equivalence between `Set.ncard (A ∩ Set.Icc 0 n)` and the filtered
  interval cardinality `((Finset.Icc 0 n).filter (· ∈ A)).card`.
* `threeAPCovering_card_lower_bound`: the elementary counting lower bound showing that every $3$-AP
  covering set satisfies `|A ∩ {0, ..., n}| > (√2 - ε) * √n` for all sufficiently large `n`.
* `baseNDigitSet`, `isAPCovering_baseNDigitSet`, `ncard_baseNDigitSet_inter_Icc_le_pow`,
  `ncard_baseNDigitSet_inter_Icc_le`, `eventually_ncard_lt_rpow_of_le_mul_rpow`, and
  `exists_eventually_ncard_lt_rpow_baseNDigitSet`: the base-$N$ digit-set tensor-power
  construction turning a finite covering block `B` into a sparse $k$-AP covering set `A ⊆ ℕ`.

## Source correspondence

Formalizes Section 1 (Definition 1, Proposition 2, and Conjecture 3 ) and
the reusable base-$N$ tensor-power argument appearing in the proofs of Theorem 4 and Theorem 5 of
`ap_covering_paper.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_02041

section APCovering

/-- A subset `A ⊆ ℕ` is `k`-AP covering if there exists a threshold `n₀` such that every
`x > n₀` admits a common difference `d : ℕ` for which all nonnegative terms
`x - d, x - 2d, ..., x - (k - 1)d` lie in `A`. The side condition `j * d ≤ x` guards against
truncated natural-number subtraction. -/
def IsAPCovering (k : ℕ) (A : Set ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ x : ℕ, n₀ < x → ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ x ∧ x - j * d ∈ A

/-- Definitional unfolding for `IsAPCovering`. -/
lemma isAPCovering_def (k : ℕ) (A : Set ℕ) :
    IsAPCovering k A =
      (∃ n₀ : ℕ, ∀ x : ℕ, n₀ < x → ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ x ∧ x - j * d ∈ A) :=
  rfl

/-- Logical characterization of `IsAPCovering`. -/
@[simp, grind =]
lemma isAPCovering_iff (k : ℕ) (A : Set ℕ) :
    IsAPCovering k A ↔
      ∃ n₀ : ℕ, ∀ x : ℕ, n₀ < x → ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ x ∧ x - j * d ∈ A :=
  Iff.rfl

/-- Characterization of `IsAPCovering` via integer subtraction: `x - j * d` belongs to `A` as a
nonnegative integer if and only if `(x : ℤ) - (j : ℤ) * (d : ℤ)` lies in `(↑) '' A`. -/
lemma isAPCovering_iff_int (k : ℕ) (A : Set ℕ) :
    IsAPCovering k A ↔
      ∃ n₀ : ℕ, ∀ x : ℕ, n₀ < x →
        ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k,
          ((x : ℤ) - (j : ℤ) * (d : ℤ)) ∈ ((Nat.cast : ℕ → ℤ) '' A) := by
  constructor
  · rintro ⟨n₀, h⟩
    refine ⟨n₀, fun x hx ↦ ?_⟩
    obtain ⟨d, hd⟩ := h x hx
    refine ⟨d, fun j hj ↦ ?_⟩
    obtain ⟨hle, hmem⟩ := hd j hj
    refine ⟨x - j * d, hmem, ?_⟩
    omega
  · rintro ⟨n₀, h⟩
    refine ⟨n₀, fun x hx ↦ ?_⟩
    obtain ⟨d, hd⟩ := h x hx
    refine ⟨d, fun j hj ↦ ?_⟩
    obtain ⟨a, ha, heq⟩ := hd j hj
    have hle : j * d ≤ x := by omega
    have ha_eq : a = x - j * d := by omega
    exact ⟨hle, ha_eq ▸ ha⟩

/-- `IsAPCovering` is antitone in the progression length `k`. -/
lemma isAPCovering_anti {l k : ℕ} (hlk : l ≤ k) {A : Set ℕ} (hA : IsAPCovering k A) :
    IsAPCovering l A := by
  obtain ⟨n₀, h⟩ := hA
  refine ⟨n₀, fun x hx ↦ ?_⟩
  obtain ⟨d, hd⟩ := h x hx
  exact ⟨d, fun j hj ↦ hd j (Finset.Ico_subset_Ico_right hlk hj)⟩

/-- `IsAPCovering` is monotone in the covering set `A`. -/
lemma isAPCovering_mono_set {k : ℕ} {A B : Set ℕ} (hAB : A ⊆ B) (hA : IsAPCovering k A) :
    IsAPCovering k B := by
  obtain ⟨n₀, h⟩ := hA
  refine ⟨n₀, fun x hx ↦ ?_⟩
  obtain ⟨d, hd⟩ := h x hx
  exact ⟨d, fun j hj ↦ ⟨(hd j hj).1, hAB (hd j hj).2⟩⟩

/-- The full set `ℕ` is `k`-AP covering for every `k`. -/
lemma isAPCovering_univ (k : ℕ) : IsAPCovering k Set.univ :=
  ⟨0, fun _ _ ↦ ⟨0, fun _ _ ↦ ⟨Nat.zero_le _, Set.mem_univ _⟩⟩⟩

/-- Every subset `A ⊆ ℕ` is `0`-AP covering, since `Finset.Ico 1 0` is empty. -/
lemma isAPCovering_zero (A : Set ℕ) : IsAPCovering 0 A :=
  ⟨0, fun _ _ ↦ ⟨0, fun _ hj ↦ by simp at hj⟩⟩

/-- Every subset `A ⊆ ℕ` is `1`-AP covering, since `Finset.Ico 1 1` is empty. -/
lemma isAPCovering_one (A : Set ℕ) : IsAPCovering 1 A :=
  ⟨0, fun _ _ ↦ ⟨0, fun _ hj ↦ by simp at hj⟩⟩

/-- Sharpness check for the natural-subtraction guard: `{0}` is not `3`-AP covering. -/
theorem not_isAPCovering_singleton_zero_three : ¬ IsAPCovering 3 ({0} : Set ℕ) := by
  rintro ⟨n₀, h⟩
  obtain ⟨d, hd⟩ := h (n₀ + 1) (Nat.lt_succ_self n₀)
  have h1 := hd 1 (by decide)
  have h2 := hd 2 (by decide)
  simp only [Set.mem_singleton_iff] at h1 h2
  omega

end APCovering

section CardinalityAndConjecture

/-- Equivalence between `Set.ncard (A ∩ Set.Icc 0 n)` and the cardinality of the filtered
interval `(Finset.Icc 0 n).filter (· ∈ A)`. -/
lemma ncard_inter_Icc_zero_eq (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    (A ∩ Set.Icc 0 n).ncard = ((Finset.Icc 0 n).filter (· ∈ A)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

/-- The **Kiss–Sándor–Yang conjecture** at length `k`: there exists a constant `c > 0` such that
every `k`-AP covering set `A ⊆ ℕ` satisfies `|A ∩ {0, 1, ..., n}| > c * n ^ ((k - 2) / (k - 1))`
for infinitely many nonnegative integers `n`. -/
def KissSandorYangConjecture (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, IsAPCovering k A →
    ∃ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) < ((A ∩ Set.Icc 0 n).ncard : ℝ)

/-- Definitional unfolding for `KissSandorYangConjecture`. -/
lemma kissSandorYangConjecture_def (k : ℕ) :
    KissSandorYangConjecture k =
      (∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, IsAPCovering k A →
        ∃ᶠ n : ℕ in Filter.atTop,
          c * (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) < ((A ∩ Set.Icc 0 n).ncard : ℝ)) :=
  rfl

/-- Logical characterization of `KissSandorYangConjecture`. -/
@[simp, grind =]
lemma kissSandorYangConjecture_iff (k : ℕ) :
    KissSandorYangConjecture k ↔
      ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, IsAPCovering k A →
        ∃ᶠ n : ℕ in Filter.atTop,
          c * (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) < ((A ∩ Set.Icc 0 n).ncard : ℝ) :=
  Iff.rfl

end CardinalityAndConjecture

section ThreeAPLowerBound

private lemma two_mul_card_ordered_pairs {α : Type*} [LinearOrder α]
    (S : Finset α) :
    2 * ((S ×ˢ S).filter (fun p ↦ p.1 ≤ p.2)).card = S.card * (S.card + 1) := by
  let P₁ := (S ×ˢ S).filter (fun p ↦ p.1 ≤ p.2)
  let P₂ := (S ×ˢ S).filter (fun p ↦ p.2 ≤ p.1)
  have hP₂ : P₂.card = P₁.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P₁, P₂, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p q _ _ h
      ext <;> simp_all
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [P₁, P₂, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hunion : P₁ ∪ P₂ = S ×ˢ S := by
    ext p
    simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total p.1 p.2 with h12 | h21
      · exact Or.inl ⟨h, h12⟩
      · exact Or.inr ⟨h, h21⟩
  have hinter : P₁ ∩ P₂ = S.image (fun x ↦ (x, x)) := by
    ext p
    simp only [P₁, P₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hp1, _⟩, h12⟩, ⟨_, h21⟩⟩
      exact ⟨p.1, hp1, Prod.ext rfl (le_antisymm h12 h21)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨⟨hx, hx⟩, le_rfl⟩⟩
  have hcard := Finset.card_union_add_card_inter P₁ P₂
  rw [hunion, hinter, Finset.card_product, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    simpa using h), hP₂] at hcard
  linarith

/-- Every `3`-AP covering set `A ⊆ ℕ` satisfies `|A ∩ {0, ..., n}| > (√2 - ε) * √n` for all
sufficiently large `n`. -/
theorem threeAPCovering_card_lower_bound {A : Set ℕ} (hA : IsAPCovering 3 A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.sqrt 2 - ε) * Real.sqrt (n : ℝ) < ((A ∩ Set.Icc 0 n).ncard : ℝ) := by
  classical
  obtain ⟨n₀, hcov⟩ := hA
  have h_nat_bound : ∀ n : ℕ, n₀ < n →
      2 * (n - n₀) ≤ (A ∩ Set.Icc 0 n).ncard * ((A ∩ Set.Icc 0 n).ncard + 1) := by
    intro n hn
    let S := (Finset.Icc 0 n).filter (· ∈ A)
    let P₁ := (S ×ˢ S).filter (fun p ↦ p.1 ≤ p.2)
    have hS : (A ∩ Set.Icc 0 n).ncard = S.card := ncard_inter_Icc_zero_eq A n
    rw [hS, ← two_mul_card_ordered_pairs S]
    refine Nat.mul_le_mul_left 2 ?_
    have hsub : Finset.Ioc n₀ n ⊆ P₁.image (fun p ↦ 2 * p.2 - p.1) := by
      intro x hx
      rw [Finset.mem_Ioc] at hx
      obtain ⟨d, hd⟩ := hcov x hx.1
      have hd1 := hd 1 (by decide)
      have hd2 := hd 2 (by decide)
      simp only [one_mul] at hd1
      refine Finset.mem_image.mpr ⟨(x - 2 * d, x - d), ?_, by omega⟩
      simp only [P₁, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, zero_le, true_and]
      refine ⟨⟨⟨by omega, hd2.2⟩, ⟨by omega, hd1.2⟩⟩, by omega⟩
    calc
      n - n₀ = (Finset.Ioc n₀ n).card := (Nat.card_Ioc n₀ n).symm
      _ ≤ (P₁.image (fun p ↦ 2 * p.2 - p.1)).card := Finset.card_le_card hsub
      _ ≤ P₁.card := Finset.card_image_le
  by_cases hε_ge : Real.sqrt 2 ≤ ε
  · refine Filter.eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ ?_⟩
    have hn' : n₀ < n := by omega
    have hpos : 0 < (A ∩ Set.Icc 0 n).ncard := by
      have h2 := h_nat_bound n hn'
      by_contra h0
      have hz : (A ∩ Set.Icc 0 n).ncard = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz] at h2
      omega
    have h_lhs : (Real.sqrt 2 - ε) * Real.sqrt (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε_ge) (Real.sqrt_nonneg _)
    have h_rhs : (0 : ℝ) < ((A ∩ Set.Icc 0 n).ncard : ℝ) := Nat.cast_pos.mpr hpos
    exact lt_of_le_of_lt h_lhs h_rhs
  · have hδ_pos : 0 < Real.sqrt 2 - ε := sub_pos.mpr (lt_of_not_ge hε_ge)
    set δ : ℝ := Real.sqrt 2 - ε
    have hδ_lt : δ < Real.sqrt 2 := sub_lt_self _ hε
    have hδ_sq : δ ^ 2 < 2 := by
      have hsq : δ ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
      simpa using hsq
    set c : ℝ := 2 - δ ^ 2
    have hc_pos : 0 < c := sub_pos.mpr hδ_sq
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * δ / c) ^ 2)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * (n₀ : ℝ) / c)
    refine Filter.eventually_atTop.mpr ⟨max (n₀ + 1) (max (N₁ + 1) (N₂ + 1)), fun n hn ↦ ?_⟩
    have hn₀ : n₀ < n := by omega
    have hn₁ : (2 * δ / c) ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (by omega))
    have hn₂ : 4 * (n₀ : ℝ) / c < (n : ℝ) :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (by omega))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_gt : 2 * δ / c < Real.sqrt (n : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
      simpa [Real.sq_sqrt hn_pos.le] using hn₁
    have hterm1 : δ * Real.sqrt (n : ℝ) < (c / 2) * (n : ℝ) := by
      have hmul : (2 * δ / c) * Real.sqrt (n : ℝ) < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_lt_mul_of_pos_right hsqrt_gt (Real.sqrt_pos.mpr hn_pos)
      rw [Real.mul_self_sqrt hn_pos.le] at hmul
      have hdiv : δ * Real.sqrt (n : ℝ) < (c / 2) * (n : ℝ) := by
        have : δ * Real.sqrt (n : ℝ) = (c / 2) * ((2 * δ / c) * Real.sqrt (n : ℝ)) := by
          field_simp [hc_pos.ne']
        rw [this]
        exact mul_lt_mul_of_pos_left hmul (by positivity)
      exact hdiv
    have hterm2 : 2 * (n₀ : ℝ) < (c / 2) * (n : ℝ) := by
      have : 4 * (n₀ : ℝ) < (n : ℝ) * c := (div_lt_iff₀ hc_pos).mp hn₂
      linarith
    have h2nat : 2 * ((n : ℝ) - (n₀ : ℝ)) ≤
        ((A ∩ Set.Icc 0 n).ncard : ℝ) * (((A ∩ Set.Icc 0 n).ncard : ℝ) + 1) := by
      have h := h_nat_bound n hn₀
      have hcast : ((2 * (n - n₀) : ℕ) : ℝ) ≤
          (((A ∩ Set.Icc 0 n).ncard * ((A ∩ Set.Icc 0 n).ncard + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr h
      push_cast [Nat.cast_sub hn₀.le] at hcast
      exact hcast
    have hsq_lt : (δ * Real.sqrt (n : ℝ) + 1 / 2) ^ 2 <
        (((A ∩ Set.Icc 0 n).ncard : ℝ) + 1 / 2) ^ 2 := by
      have hexp1 : (δ * Real.sqrt (n : ℝ) + 1 / 2) ^ 2 =
          δ ^ 2 * (n : ℝ) + δ * Real.sqrt (n : ℝ) + 1 / 4 := by
        calc
          (δ * Real.sqrt (n : ℝ) + 1 / 2) ^ 2
              = δ ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 + δ * Real.sqrt (n : ℝ) + 1 / 4 := by ring
          _ = δ ^ 2 * (n : ℝ) + δ * Real.sqrt (n : ℝ) + 1 / 4 := by
              rw [Real.sq_sqrt hn_pos.le]
      have hexp2 : (((A ∩ Set.Icc 0 n).ncard : ℝ) + 1 / 2) ^ 2 =
          ((A ∩ Set.Icc 0 n).ncard : ℝ) * (((A ∩ Set.Icc 0 n).ncard : ℝ) + 1) + 1 / 4 := by
        ring
      rw [hexp1, hexp2]
      have hcombined : δ ^ 2 * (n : ℝ) + δ * Real.sqrt (n : ℝ) + 1 / 4 <
          2 * ((n : ℝ) - (n₀ : ℝ)) + 1 / 4 := by
        have hc_eq : c = 2 - δ ^ 2 := rfl
        linarith
      linarith
    have hlt_half : δ * Real.sqrt (n : ℝ) + 1 / 2 < ((A ∩ Set.Icc 0 n).ncard : ℝ) + 1 / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
    linarith

end ThreeAPLowerBound

section BaseNDigitSet

/-- The set of nonnegative integers whose base-`N` expansion uses only digits from `B`,
i.e. sums `∑ i ∈ Fin (m + 1), e i * N ^ i.val` with `e i ∈ B`. -/
def baseNDigitSet (N : ℕ) (B : Finset ℕ) : Set ℕ :=
  {x : ℕ | ∃ (m : ℕ) (e : Fin (m + 1) → ℕ), (∀ i, e i ∈ B) ∧ x = ∑ i, e i * N ^ i.val}

/-- Definitional unfolding for `baseNDigitSet`. -/
lemma baseNDigitSet_def (N : ℕ) (B : Finset ℕ) :
    baseNDigitSet N B =
      {x : ℕ | ∃ (m : ℕ) (e : Fin (m + 1) → ℕ), (∀ i, e i ∈ B) ∧ x = ∑ i, e i * N ^ i.val} :=
  rfl

/-- Membership characterization for `baseNDigitSet`. -/
@[simp, grind =]
lemma mem_baseNDigitSet (N : ℕ) (B : Finset ℕ) (x : ℕ) :
    x ∈ baseNDigitSet N B ↔
      ∃ (m : ℕ) (e : Fin (m + 1) → ℕ), (∀ i, e i ∈ B) ∧ x = ∑ i, e i * N ^ i.val :=
  Iff.rfl

/-- If `0 ∈ B`, then `0 ∈ baseNDigitSet N B`. -/
lemma zero_mem_baseNDigitSet {N : ℕ} {B : Finset ℕ} (h0 : 0 ∈ B) :
    0 ∈ baseNDigitSet N B :=
  ⟨0, fun _ ↦ 0, fun _ ↦ h0, by simp⟩

/-- For `k ≥ 2` and `N > 0`, any finite covering block `B` covering `Finset.range N` contains `0`
(obtained by taking `a = 0` and `j = 1`). -/
lemma zero_mem_of_apCovering_range {k N : ℕ} {B : Finset ℕ} (hk : 2 ≤ k) (hN : 0 < N)
    (hB : ∀ a ∈ Finset.range N, ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ B) :
    0 ∈ B := by
  obtain ⟨d, hd⟩ := hB 0 (Finset.mem_range.mpr hN)
  have h1 := hd 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  simpa using h1.2

private lemma ofDigits_eq_fin_sum (N : ℕ) :
    ∀ (L : List ℕ) (hne : L ≠ []),
      Nat.ofDigits N L =
        ∑ i : Fin (L.length - 1 + 1), L[i.val]'(by
          have hpos : 0 < L.length := List.length_pos_iff.mpr hne
          omega) * N ^ i.val
  | [], hne => absurd rfl hne
  | [a], _ => by simp [Nat.ofDigits]
  | a :: b :: t, _ => by
    have hne' : b :: t ≠ [] := List.cons_ne_nil b t
    have ih := ofDigits_eq_fin_sum N (b :: t) hne'
    have hlen : (a :: b :: t).length - 1 + 1 = ((b :: t).length - 1 + 1) + 1 := by simp
    have hsum_cast :
        (∑ i : Fin ((a :: b :: t).length - 1 + 1),
          (a :: b :: t)[i.val]'(by simp only [List.length_cons]; omega) * N ^ i.val) =
        ∑ i : Fin (((b :: t).length - 1 + 1) + 1),
          (a :: b :: t)[i.val]'(by simp only [List.length_cons]; omega) * N ^ i.val := by
      refine Finset.sum_bij (fun i _ ↦ Fin.cast hlen i)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x y _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨Fin.cast hlen.symm j, Finset.mem_univ _, by ext; simp⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_cast, Fin.sum_univ_succ]
    calc
      Nat.ofDigits N (a :: b :: t)
          = a + N * Nat.ofDigits N (b :: t) := rfl
      _ = a + N * ∑ i : Fin ((b :: t).length - 1 + 1),
            (b :: t)[i.val]'(by simp only [List.length_cons]; omega) * N ^ i.val := by
          rw [ih]
      _ = a * N ^ 0 + ∑ i : Fin ((b :: t).length - 1 + 1),
            (b :: t)[i.val]'(by simp only [List.length_cons]; omega) * N ^ (i.val + 1) := by
          rw [pow_zero, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ']
          ring
      _ = (a :: b :: t)[(0 : Fin (((b :: t).length - 1 + 1) + 1)).val] *
            N ^ (0 : Fin (((b :: t).length - 1 + 1) + 1)).val +
            ∑ i : Fin ((b :: t).length - 1 + 1),
              (a :: b :: t)[i.succ.val]'(by simp only [List.length_cons]; omega) *
                N ^ i.succ.val := by
          simp

private lemma digits_sum_repr {N x : ℕ} (hN : 2 ≤ N) (hx : 0 < x) :
    ∃ (m : ℕ) (e : Fin (m + 1) → ℕ),
      (∀ i, e i < N) ∧ x = ∑ i, e i * N ^ i.val := by
  have hne : Nat.digits N x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  have hlen : 0 < (Nat.digits N x).length := List.length_pos_iff.mpr hne
  refine ⟨(Nat.digits N x).length - 1,
    fun i ↦ (Nat.digits N x)[i.val]'(by omega), fun i ↦ ?_, ?_⟩
  · exact Nat.digits_lt_base (by omega : 1 < N) (List.getElem_mem _)
  · simpa [Nat.ofDigits_digits] using (ofDigits_eq_fin_sum N (Nat.digits N x) hne)

/-- **Tensor-power covering lemma**: if `N ≥ 2` and `B` `k`-AP covers `Finset.range N`, then the
base-`N` digit set `baseNDigitSet N B` is `k`-AP covering. -/
theorem isAPCovering_baseNDigitSet {k N : ℕ} {B : Finset ℕ} (hN : 2 ≤ N)
    (hB : ∀ a ∈ Finset.range N, ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ B) :
    IsAPCovering k (baseNDigitSet N B) := by
  refine ⟨0, fun x hx ↦ ?_⟩
  obtain ⟨m, e, he_lt, rfl⟩ := digits_sum_repr hN hx
  choose d hd using fun i : Fin (m + 1) ↦ hB (e i) (Finset.mem_range.mpr (he_lt i))
  refine ⟨∑ i, d i * N ^ i.val, fun j hj ↦ ?_⟩
  have hj_le : ∀ i, j * d i ≤ e i := fun i ↦ (hd i j hj).1
  have hmul : j * (∑ i, d i * N ^ i.val) = ∑ i, (j * d i) * N ^ i.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hle : j * (∑ i, d i * N ^ i.val) ≤ ∑ i, e i * N ^ i.val := by
    rw [hmul]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hj_le i)
  refine ⟨hle, m, fun i ↦ e i - j * d i, fun i ↦ (hd i j hj).2, ?_⟩
  have hadd : (∑ i, (e i - j * d i) * N ^ i.val) + j * (∑ i, d i * N ^ i.val) =
      ∑ i, e i * N ^ i.val := by
    rw [hmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Nat.add_mul, Nat.sub_add_cancel (hj_le i)]
  exact Nat.sub_eq_of_eq_add hadd.symm

/-- Natural-number cardinality bound on `baseNDigitSet N B ∩ Set.Icc 0 n`: for `N ≥ 2` and
`0 ∈ B`, there are at most `B.card ^ (Nat.log N n + 1)` elements of `baseNDigitSet N B` in
`{0, 1, ..., n}`. -/
theorem ncard_baseNDigitSet_inter_Icc_le_pow {N : ℕ} {B : Finset ℕ} (hN : 2 ≤ N)
    (h0 : 0 ∈ B) (n : ℕ) :
    (baseNDigitSet N B ∩ Set.Icc 0 n).ncard ≤ B.card ^ (Nat.log N n + 1) := by
  classical
  let M := Nat.log N n
  let Φ : (Fin (M + 1) → B) → ℕ := fun e ↦ ∑ i : Fin (M + 1), (e i : ℕ) * N ^ i.val
  have hsub : baseNDigitSet N B ∩ Set.Icc 0 n ⊆ Set.range Φ := by
    intro x hx
    rcases hx with ⟨⟨m, e, heB, rfl⟩, ⟨_, hxn⟩⟩
    let f : ℕ → ℕ := fun k ↦ if hk : k < m + 1 then e ⟨k, hk⟩ * N ^ k else 0
    have hsum_m : (∑ i : Fin (m + 1), e i * N ^ i.val) = ∑ k ∈ Finset.range (m + 1), f k := by
      rw [← Fin.sum_univ_eq_sum_range f (m + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [f]
      split_ifs
      · rfl
      · omega
    by_cases hm : m ≤ M
    · let e' : Fin (M + 1) → B := fun i ↦
        if hi : i.val < m + 1 then ⟨e ⟨i.val, hi⟩, heB _⟩ else ⟨0, h0⟩
      refine ⟨e', ?_⟩
      have hsum_M : Φ e' = ∑ k ∈ Finset.range (M + 1), f k := by
        dsimp [Φ]
        rw [← Fin.sum_univ_eq_sum_range f (M + 1)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [e', f]
        split_ifs <;> simp
      rw [hsum_M, hsum_m]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ M + 1)) fun k _ hkn ↦ ?_
      rw [Finset.mem_range] at hkn
      dsimp [f]
      exact dite_eq_right (fun hk ↦ absurd hk hkn)
    · have hM_lt : M < m := Nat.lt_of_not_ge hm
      have hlt_pow : n < N ^ (M + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < N) n
      have he_zero : ∀ i : Fin (m + 1), M + 1 ≤ i.val → e i = 0 := by
        intro i hi
        have hterm_le : e i * N ^ i.val ≤ ∑ j : Fin (m + 1), e j * N ^ j.val :=
          Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ e j * N ^ j.val)
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hpow_le : N ^ (M + 1) ≤ N ^ i.val :=
          Nat.pow_le_pow_right (by omega : 0 < N) hi
        have hlt_term : e i * N ^ i.val < N ^ i.val := lt_of_le_of_lt (hterm_le.trans hxn)
          (lt_of_lt_of_le hlt_pow hpow_le)
        by_contra hne
        have hge1 : 1 ≤ e i := Nat.pos_of_ne_zero hne
        have : N ^ i.val ≤ e i * N ^ i.val := by simpa using Nat.mul_le_mul_right (N ^ i.val) hge1
        omega
      let e' : Fin (M + 1) → B := fun i ↦ ⟨e ⟨i.val, by omega⟩, heB _⟩
      refine ⟨e', ?_⟩
      have hsum_M : Φ e' = ∑ k ∈ Finset.range (M + 1), f k := by
        dsimp [Φ]
        rw [← Fin.sum_univ_eq_sum_range f (M + 1)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [e', f]
        split_ifs
        · rfl
        · omega
      rw [hsum_M, hsum_m]
      refine Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ m + 1)) fun k hk hkn ↦ ?_
      rw [Finset.mem_range] at hk hkn
      have hlt : f k = e ⟨k, hk⟩ * N ^ k := by
        dsimp [f]
        split_ifs
        rfl
      rw [hlt]
      have hk_ge : M + 1 ≤ (⟨k, hk⟩ : Fin (m + 1)).val := Nat.not_lt.mp hkn
      rw [he_zero ⟨k, hk⟩ hk_ge, zero_mul]
  have hfin_range : (Set.range Φ).Finite := Set.finite_range Φ
  have h1 : (baseNDigitSet N B ∩ Set.Icc 0 n).ncard ≤ (Set.range Φ).ncard :=
    Set.ncard_le_ncard hsub hfin_range
  have h2 : (Set.range Φ).ncard ≤ (Set.univ : Set (Fin (M + 1) → B)).ncard := by
    rw [← Set.image_univ]
    exact Set.ncard_image_le Set.finite_univ
  have h3 : (Set.univ : Set (Fin (M + 1) → B)).ncard = B.card ^ (M + 1) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe]
  exact h1.trans (h2.trans_eq h3)

/-- Real-exponent cardinality bound on `baseNDigitSet N B ∩ Set.Icc 0 n`: for `N ≥ 2`, `0 ∈ B`,
and `n ≥ 1`, `|baseNDigitSet N B ∩ {0, ..., n}| ≤ |B| * n ^ (log |B| / log N)`. -/
theorem ncard_baseNDigitSet_inter_Icc_le {N : ℕ} {B : Finset ℕ} (hN : 2 ≤ N)
    (h0 : 0 ∈ B) {n : ℕ} (hn : 1 ≤ n) :
    ((baseNDigitSet N B ∩ Set.Icc 0 n).ncard : ℝ) ≤
      (B.card : ℝ) * (n : ℝ) ^ (Real.log (B.card : ℝ) / Real.log (N : ℝ)) := by
  have hpow := ncard_baseNDigitSet_inter_Icc_le_pow hN h0 n
  have hpow_r : ((baseNDigitSet N B ∩ Set.Icc 0 n).ncard : ℝ) ≤
      (B.card : ℝ) * (B.card : ℝ) ^ (Nat.log N n) := by
    have := (Nat.cast_le (α := ℝ)).mpr hpow
    simpa [pow_succ'] using this
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hB_ge1 : (1 : ℝ) ≤ (B.card : ℝ) :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hlogB_nonneg : 0 ≤ Real.log (B.card : ℝ) := Real.log_nonneg hB_ge1
  have hexp_nonneg : 0 ≤ Real.log (B.card : ℝ) / Real.log (N : ℝ) :=
    div_nonneg hlogB_nonneg hlogN_pos.le
  have hB_eq : (B.card : ℝ) = (N : ℝ) ^ (Real.log (B.card : ℝ) / Real.log (N : ℝ)) := by
    rw [Real.rpow_def_of_pos hN_pos]
    have : Real.log (N : ℝ) * (Real.log (B.card : ℝ) / Real.log (N : ℝ)) = Real.log (B.card : ℝ) :=
      mul_div_cancel₀ _ hlogN_pos.ne'
    rw [this, Real.exp_log hB_pos]
  have hpow_log : (B.card : ℝ) ^ (Nat.log N n) =
      ((N : ℝ) ^ (Nat.log N n : ℝ)) ^ (Real.log (B.card : ℝ) / Real.log (N : ℝ)) := by
    calc
      (B.card : ℝ) ^ (Nat.log N n)
          = ((N : ℝ) ^ (Real.log (B.card : ℝ) / Real.log (N : ℝ))) ^ (Nat.log N n : ℝ) := by
            conv_lhs => rw [hB_eq, ← Real.rpow_natCast]
      _ = (N : ℝ) ^ ((Real.log (B.card : ℝ) / Real.log (N : ℝ)) * (Nat.log N n : ℝ)) := by
            rw [← Real.rpow_mul hN_pos.le]
      _ = (N : ℝ) ^ ((Nat.log N n : ℝ) * (Real.log (B.card : ℝ) / Real.log (N : ℝ))) := by
            ring_nf
      _ = ((N : ℝ) ^ (Nat.log N n : ℝ)) ^ (Real.log (B.card : ℝ) / Real.log (N : ℝ)) := by
            rw [Real.rpow_mul hN_pos.le]
  have hN_pow_le : (N : ℝ) ^ (Nat.log N n : ℝ) ≤ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self N (by omega : n ≠ 0)
  have hrpow_le : ((N : ℝ) ^ (Nat.log N n : ℝ)) ^ (Real.log (B.card : ℝ) / Real.log (N : ℝ)) ≤
      (n : ℝ) ^ (Real.log (B.card : ℝ) / Real.log (N : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hN_pow_le hexp_nonneg
  calc
    ((baseNDigitSet N B ∩ Set.Icc 0 n).ncard : ℝ)
        ≤ (B.card : ℝ) * (B.card : ℝ) ^ (Nat.log N n) := hpow_r
    _ = (B.card : ℝ) *
          ((N : ℝ) ^ (Nat.log N n : ℝ)) ^ (Real.log (B.card : ℝ) / Real.log (N : ℝ)) := by
          rw [hpow_log]
    _ ≤ (B.card : ℝ) * (n : ℝ) ^ (Real.log (B.card : ℝ) / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le hB_pos.le

/-- Asymptotic absorption of the leading constant: if `|A ∩ {0, ..., n}| ≤ C * n ^ α`
eventually and `α < β`, then `|A ∩ {0, ..., n}| < n ^ β` eventually. -/
theorem eventually_ncard_lt_rpow_of_le_mul_rpow {A : Set ℕ} {C α β : ℝ}
    (hbound : ∀ᶠ n : ℕ in Filter.atTop, ((A ∩ Set.Icc 0 n).ncard : ℝ) ≤ C * (n : ℝ) ^ α)
    (hαβ : α < β) :
    ∀ᶠ n : ℕ in Filter.atTop, ((A ∩ Set.Icc 0 n).ncard : ℝ) < (n : ℝ) ^ β := by
  have hdiff_pos : 0 < β - α := sub_pos.mpr hαβ
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hbound
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (M ^ (1 / (β - α)))
  refine Filter.eventually_atTop.mpr ⟨max N₀ (max N₁ 2), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle := hN₀ n (by omega)
  have hn_gt : M ^ (1 / (β - α)) < (n : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (by omega))
  have hM_lt : M < (n : ℝ) ^ (β - α) := by
    calc
      M = (M ^ (1 / (β - α))) ^ (β - α) := by
        rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hdiff_pos.ne', Real.rpow_one]
      _ < (n : ℝ) ^ (β - α) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hM_pos.le _) hn_gt hdiff_pos
  have hC_lt : C < (n : ℝ) ^ (β - α) := lt_of_le_of_lt (le_max_left C 1) hM_lt
  have hrpow_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  calc
    ((A ∩ Set.Icc 0 n).ncard : ℝ) ≤ C * (n : ℝ) ^ α := hle
    _ < (n : ℝ) ^ (β - α) * (n : ℝ) ^ α := mul_lt_mul_of_pos_right hC_lt hrpow_pos
    _ = (n : ℝ) ^ β := by
      rw [← Real.rpow_add hn_pos]
      ring_nf

/-- Combined tensor-power theorem: given `k ≥ 2`, `N ≥ 2`, a covering block `B` for
`Finset.range N` satisfying `|B| < N ^ β`, the base-`N` digit set `baseNDigitSet N B` is
`k`-AP covering and satisfies `|A ∩ {0, ..., n}| < n ^ (β - ε)` eventually for some `ε > 0`. -/
theorem exists_eventually_ncard_lt_rpow_baseNDigitSet {k N : ℕ} {B : Finset ℕ} {β : ℝ}
    (hk : 2 ≤ k) (hN : 2 ≤ N)
    (hB : ∀ a ∈ Finset.range N, ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ B)
    (hcard : (B.card : ℝ) < (N : ℝ) ^ β) :
    IsAPCovering k (baseNDigitSet N B) ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          ((baseNDigitSet N B ∩ Set.Icc 0 n).ncard : ℝ) < (n : ℝ) ^ (β - ε) := by
  have h0 : 0 ∈ B := zero_mem_of_apCovering_range hk (by omega) hB
  have hcov : IsAPCovering k (baseNDigitSet N B) := isAPCovering_baseNDigitSet hN hB
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hlog_lt : Real.log (B.card : ℝ) < β * Real.log (N : ℝ) := by
    have hlog := Real.log_lt_log hB_pos hcard
    rwa [Real.log_rpow hN_pos] at hlog
  have hdiv_lt : Real.log (B.card : ℝ) / Real.log (N : ℝ) < β :=
    (div_lt_iff₀ hlogN_pos).mpr hlog_lt
  let ε : ℝ := (β - Real.log (B.card : ℝ) / Real.log (N : ℝ)) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hαβ : Real.log (B.card : ℝ) / Real.log (N : ℝ) < β - ε := by dsimp [ε]; linarith
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      ((baseNDigitSet N B ∩ Set.Icc 0 n).ncard : ℝ) ≤
        (B.card : ℝ) * (n : ℝ) ^ (Real.log (B.card : ℝ) / Real.log (N : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ncard_baseNDigitSet_inter_Icc_le hN h0 hn⟩
  exact ⟨hcov, ε, hε_pos, eventually_ncard_lt_rpow_of_le_mul_rpow hbound hαβ⟩

end BaseNDigitSet

end Papers.arxiv_2609_02041
