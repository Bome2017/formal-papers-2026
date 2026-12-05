module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Sumset Perturbations, Chinese Remainder Lifts, and Digit Coverings

This module formalizes the modular sumset and residue-avoidance lemmas from Section 2 of
Shi-Qiang Chen's preprint `arXiv:2609.38865` under standard Lean axioms:

* Zero-sum bounded integer shifts avoiding a forbidden residue class modulo an odd prime `ℓ`
  coprime to a step `Q`, together with sumset inclusion, cardinality bounds, and `ℓ^∞`-type
  sumset approximation for the perturbed sets `daggerSet`.
* Chinese remainder lifts `crtLiftSet` of families of residue sets modulo pairwise coprime
  moduli `q₁, ..., q_d ≥ 2` into `[0, Q - 1]`, establishing exact product cardinalities,
  sumset compatibility modulo `Q`, coset disjointness, and single-coordinate specialization.
* Base-`m` digit coverings of `ZMod q` of size `m = ⌈q^{1/d}⌉ < q` shifted to avoid an
  arbitrary forbidden residue class `c ∈ ZMod q` for primes `q ≥ 5` and `2 ≤ d ≤ h`.

## Main declarations

* `Papers.arxiv_2609_38865.lem22_shifts`: existence of zero-sum bounded shifts `t_i` avoiding
  a residue class modulo `ℓ`.
* `Papers.arxiv_2609_38865.daggerSet`: shifted integer set `F^\dagger` avoiding `b (mod ℓ)`.
* `Papers.arxiv_2609_38865.lem22`: sumset inclusion, cardinality bound, and sumset proximity
  for `daggerSet`.
* `Papers.arxiv_2609_38865.crtLiftSet`: canonical `[0, Q - 1]` Chinese remainder lift of
  residue sets modulo `q₁, ..., q_d`.
* `Papers.arxiv_2609_38865.lem23`: Chinese remainder lift cardinality, sumset congruence
  characterization, coset avoidance, and single-factor reduction.
* `Papers.arxiv_2609_38865.lem24`: translated base-`⌈q^{1/d}⌉` coverings of `ZMod q` avoiding
  a prescribed residue `c`.

## Source correspondence

* Lemma 2.2, equation `(2.6)`: `lem22_shifts`.
* Lemma 2.2, equations `(2.7)`–`(2.9)`: `daggerSet`, `daggerSet_def`, `mem_daggerSet`,
  `mem_daggerSet_modEq_base`,
  `daggerSet_subset_Icc`, `lem22`.
* Lemma 2.3, equations `(2.10)`–`(2.14)` (–):
  `crtLiftSet`, `crtLiftSet_def`, `mem_crtLiftSet`, `crtLiftSet_subset_Ico`, `lem23_card`,
  `lem23_sumset_mod`, `lem23_sumset_mod_set`, `lem23_disjoint_coset`,
  `lem23_sumset_mod_single`, `lem23`.
* Lemma 2.4: `lem24_of_two_le`, `lem24`, `lem24_example_five_two`.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2609_38865

/-! ### Internal sumset and divisibility helpers -/

private lemma mem_fintype_finset_sum {ι α : Type*} [Fintype ι] [AddCommMonoid α] [DecidableEq α]
    (F : ι → Finset α) (a : α) :
    a ∈ ∑ i : ι, F i ↔ ∃ g : ι → α, (∀ i, g i ∈ F i) ∧ ∑ i, g i = a := by
  rw [← Finset.mem_coe, Finset.coe_sum, Set.mem_fintype_sum]
  simp

private lemma natCast_ne_of_lt {ℓ a b : ℕ} (ha : a < ℓ) (hb : b < ℓ) (hab : a ≠ b) :
    (a : ZMod ℓ) ≠ (b : ZMod ℓ) := by
  have : NeZero ℓ := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
  exact hab hval

private lemma prod_dvd_of_coprime_nat {s : Finset ℕ} {q : ℕ → ℕ} {a : ℕ}
    (hcop : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → Nat.Coprime (q μ) (q ν))
    (hdvd : ∀ ν ∈ s, q ν ∣ a) : (∏ ν ∈ s, q ν) ∣ a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert μ t hμt ih =>
    rw [Finset.prod_insert hμt]
    have hcop_prod : Nat.Coprime (q μ) (∏ ν ∈ t, q ν) :=
      Nat.Coprime.prod_right fun ν hν ↦
        hcop μ (Finset.mem_insert_self μ t) ν (Finset.mem_insert_of_mem hν)
          (by rintro rfl; exact hμt hν)
    exact hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd μ (Finset.mem_insert_self μ t))
      (ih (fun x hx y hy ↦ hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
        fun ν hν ↦ hdvd ν (Finset.mem_insert_of_mem hν))

/-! ### Zero-sum modular shifts and perturbed sumsets -/

/-- Given `Q ≥ 1`, `m ≥ 2`, an odd prime `ℓ` coprime to `Q`, integers `x₁, ..., x_m`, and a
forbidden residue `b`, there exist integers `t₁, ..., t_m` summing to `0` with `|t_i| ≤ m + 1`
such that `x_i + t_i * Q ≢ b (mod ℓ)` for every `i`. -/
theorem lem22_shifts {Q m ℓ : ℕ} (hQ : 1 ≤ Q) (hm : 2 ≤ m) (hℓ_prime : Nat.Prime ℓ)
    (hℓ_odd : 2 < ℓ) (hcop : Nat.Coprime Q ℓ) (x : Fin m → ℤ) (b : ℤ) :
    ∃ t : Fin m → ℤ, (∑ i, t i = 0) ∧ (∀ i, |t i| ≤ (m : ℤ) + 1) ∧
      ∀ i, ¬ (x i + t i * (Q : ℤ) ≡ b [ZMOD (ℓ : ℤ)]) := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  have hQ_ne : (Q : ZMod ℓ) ≠ 0 := by
    rcases Nat.exists_eq_add_of_le hQ with ⟨k, rfl⟩
    rw [Ne, ZMod.natCast_eq_zero_iff, ← hℓ_prime.coprime_iff_not_dvd]
    exact hcop.symm
  have h01 : (0 : ZMod ℓ) ≠ 1 := zero_ne_one
  have h02 : (0 : ZMod ℓ) ≠ 2 := by
    have := natCast_ne_of_lt (by omega : 0 < ℓ) hℓ_odd (by decide)
    simpa using this
  have h12 : (1 : ZMod ℓ) ≠ 2 := by
    have := natCast_ne_of_lt (by omega : 1 < ℓ) hℓ_odd (by decide)
    simpa using this
  let c : Fin m → ZMod ℓ := fun i ↦ ((b : ZMod ℓ) - (x i : ZMod ℓ)) * (Q : ZMod ℓ)⁻¹
  let i₁ : Fin m := ⟨m - 2, by omega⟩
  let i₂ : Fin m := ⟨m - 1, by omega⟩
  have hi₁₂ : i₁ ≠ i₂ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [i₁, i₂] at hval
    omega
  let t₀ : Fin m → ℤ := fun i ↦ if (i : ℕ) < m - 2 then (if c i = 0 then 1 else 0) else 0
  let s : ℤ := ∑ i : Fin m, t₀ i
  have ht₀_nonneg : ∀ i, 0 ≤ t₀ i := by
    intro i
    dsimp [t₀]
    split_ifs <;> omega
  have ht₀_i₁ : t₀ i₁ = 0 := by
    dsimp [t₀, i₁]
    split_ifs <;> omega
  have ht₀_i₂ : t₀ i₂ = 0 := by
    dsimp [t₀, i₂]
    split_ifs <;> omega
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ ht₀_nonneg i
  have hs_le : s ≤ (m : ℤ) - 2 := by
    have hpt : ∀ i : Fin m,
        t₀ i ≤ 1 - (if i = i₁ then (1 : ℤ) else 0) - (if i = i₂ then (1 : ℤ) else 0) := by
      intro i
      by_cases h1 : i = i₁
      · subst h1
        simp only [ht₀_i₁, ↓reduceIte, hi₁₂]
        omega
      · by_cases h2 : i = i₂
        · subst h2
          simp only [ht₀_i₂, h1, ↓reduceIte]
          omega
        · simp only [h1, h2, ↓reduceIte, sub_zero]
          dsimp [t₀]
          split_ifs <;> omega
    calc
      s = ∑ i : Fin m, t₀ i := rfl
      _ ≤ ∑ i : Fin m,
            (1 - (if i = i₁ then (1 : ℤ) else 0) - (if i = i₂ then (1 : ℤ) else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (m : ℤ) - 2 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
  let bad₁ : ZMod ℓ := c i₁
  let bad₂ : ZMod ℓ := -(s : ZMod ℓ) - c i₂
  let u : ℤ :=
    if (0 : ZMod ℓ) ≠ bad₁ ∧ (0 : ZMod ℓ) ≠ bad₂ then 0
    else if (1 : ZMod ℓ) ≠ bad₁ ∧ (1 : ZMod ℓ) ≠ bad₂ then 1
    else 2
  have hu_bounds : 0 ≤ u ∧ u ≤ 2 := by
    dsimp [u]
    split_ifs <;> omega
  have hu_avoid : (u : ZMod ℓ) ≠ bad₁ ∧ (u : ZMod ℓ) ≠ bad₂ := by
    dsimp [u]
    split_ifs with h0 h1
    · simpa using h0
    · simpa using h1
    · push Not at h0 h1
      constructor
      · intro h2b1
        have h2cast : ((2 : ℤ) : ZMod ℓ) = 2 := by norm_num
        rw [h2cast] at h2b1
        by_cases h0b1 : (0 : ZMod ℓ) = bad₁
        · exact h02 (h0b1.trans h2b1.symm)
        · have h0b2 := h0 h0b1
          by_cases h1b1 : (1 : ZMod ℓ) = bad₁
          · exact h12 (h1b1.trans h2b1.symm)
          · have h1b2 := h1 h1b1
            exact h01 (h0b2.trans h1b2.symm)
      · intro h2b2
        have h2cast : ((2 : ℤ) : ZMod ℓ) = 2 := by norm_num
        rw [h2cast] at h2b2
        by_cases h0b1 : (0 : ZMod ℓ) = bad₁
        · by_cases h1b1 : (1 : ZMod ℓ) = bad₁
          · exact h01 (h0b1.trans h1b1.symm)
          · have h1b2 := h1 h1b1
            exact h12 (h1b2.trans h2b2.symm)
        · have h0b2 := h0 h0b1
          exact h02 (h0b2.trans h2b2.symm)
  let t : Fin m → ℤ := fun i ↦
    t₀ i + (if i = i₁ then u else 0) + (if i = i₂ then -s - u else 0)
  refine ⟨t, ?_, ?_, ?_⟩
  · dsimp [t]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp [s]
    ring
  · intro i
    dsimp [t]
    by_cases h1 : i = i₁
    · subst h1
      simp only [ht₀_i₁, ↓reduceIte, hi₁₂, zero_add, add_zero]
      rw [abs_le]
      omega
    · by_cases h2 : i = i₂
      · subst h2
        simp only [ht₀_i₂, h1, ↓reduceIte, add_zero, zero_add]
        rw [abs_le]
        omega
      · simp only [h1, h2, ↓reduceIte, add_zero]
        dsimp [t₀]
        rw [abs_le]
        split_ifs <;> omega
  · intro i hmod
    rw [← ZMod.intCast_eq_intCast_iff] at hmod
    push_cast at hmod
    have htc : (t i : ZMod ℓ) = c i := by
      dsimp [c]
      apply mul_right_cancel₀ hQ_ne
      rw [inv_mul_cancel_right₀ hQ_ne, eq_sub_iff_add_eq']
      exact hmod
    by_cases h1 : i = i₁
    · subst h1
      have hti : t i₁ = u := by simp [t, ht₀_i₁, hi₁₂]
      rw [hti] at htc
      exact hu_avoid.1 htc
    · by_cases h2 : i = i₂
      · subst h2
        have hti : t i₂ = -s - u := by simp [t, ht₀_i₂, h1]
        rw [hti] at htc
        push_cast at htc
        apply hu_avoid.2
        dsimp [bad₂]
        linear_combination -htc
      · have hilt : (i : ℕ) < m - 2 := by
          have hi_lt : (i : ℕ) < m := i.2
          have h1v : (i : ℕ) ≠ m - 2 := fun hv ↦ h1 (Fin.ext hv)
          have h2v : (i : ℕ) ≠ m - 1 := fun hv ↦ h2 (Fin.ext hv)
          omega
        have hti : t i = if c i = 0 then 1 else 0 := by
          simp [t, t₀, h1, h2, hilt]
        rw [hti] at htc
        by_cases hci : c i = 0
        · simp only [hci, ↓reduceIte, Int.cast_one] at htc
          exact h01 htc.symm
        · simp only [hci, ↓reduceIte, Int.cast_zero] at htc
          exact hci htc.symm

/-- For an integer finset `F`, modulus `Q`, shift parameter `m`, odd prime `ℓ`, and integer `b`,
the perturbed set of integers `x + t * Q` with `x ∈ F`, `|t| ≤ m + 1`, and
`x + t * Q ≢ b (mod ℓ)`. -/
def daggerSet (Q m ℓ : ℕ) (b : ℤ) (F : Finset ℤ) : Finset ℤ :=
  ((F ×ˢ Finset.Icc (-((m : ℤ) + 1)) ((m : ℤ) + 1)).filter
    fun p ↦ ¬ (p.1 + p.2 * (Q : ℤ) ≡ b [ZMOD (ℓ : ℤ)])).image
    fun p ↦ p.1 + p.2 * (Q : ℤ)

/-- Explicit formula for `daggerSet`. -/
theorem daggerSet_def (Q m ℓ : ℕ) (b : ℤ) (F : Finset ℤ) :
    daggerSet Q m ℓ b F =
      ((F ×ˢ Finset.Icc (-((m : ℤ) + 1)) ((m : ℤ) + 1)).filter
        fun p ↦ ¬ (p.1 + p.2 * (Q : ℤ) ≡ b [ZMOD (ℓ : ℤ)])).image
        fun p ↦ p.1 + p.2 * (Q : ℤ) := by
  rfl

/-- Membership characterization for `daggerSet`. -/
@[simp, grind =]
theorem mem_daggerSet {Q m ℓ : ℕ} {b z : ℤ} {F : Finset ℤ} :
    z ∈ daggerSet Q m ℓ b F ↔
      ∃ x ∈ F, ∃ t : ℤ, |t| ≤ (m : ℤ) + 1 ∧
        ¬ (x + t * (Q : ℤ) ≡ b [ZMOD (ℓ : ℤ)]) ∧ z = x + t * (Q : ℤ) := by
  simp only [daggerSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Prod.exists]
  constructor
  · rintro ⟨x, t, ⟨⟨hx, ht1, ht2⟩, hmod⟩, rfl⟩
    exact ⟨x, hx, t, abs_le.mpr ⟨ht1, ht2⟩, hmod, rfl⟩
  · rintro ⟨x, hx, t, ht, hmod, rfl⟩
    exact ⟨x, t, ⟨⟨hx, (abs_le.mp ht).1, (abs_le.mp ht).2⟩, hmod⟩, rfl⟩

/-- Every element of `daggerSet Q m ℓ b F` is congruent modulo `Q` to some base element of `F`
and avoids the residue class `b` modulo `ℓ`. -/
theorem mem_daggerSet_modEq_base {Q m ℓ : ℕ} {b z : ℤ} {F : Finset ℤ}
    (hz : z ∈ daggerSet Q m ℓ b F) :
    (∃ x ∈ F, z ≡ x [ZMOD (Q : ℤ)]) ∧ ¬ (z ≡ b [ZMOD (ℓ : ℤ)]) := by
  rcases mem_daggerSet.mp hz with ⟨x, hx, t, _, hmod, rfl⟩
  refine ⟨⟨x, hx, ?_⟩, hmod⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨-t, by ring⟩

/-- If `F` lies inside `[u + (m + 2) Q, v - (m + 2) Q]` and `1 ≤ Q`, then `daggerSet Q m ℓ b F`
lies inside `[u, v]`. -/
theorem daggerSet_subset_Icc {Q m ℓ : ℕ} {b u v : ℤ} {F : Finset ℤ} (hQ : 1 ≤ Q)
    (hF : ∀ x ∈ F, u + ((m : ℤ) + 2) * (Q : ℤ) ≤ x ∧ x ≤ v - ((m : ℤ) + 2) * (Q : ℤ)) :
    ∀ z ∈ daggerSet Q m ℓ b F, u ≤ z ∧ z ≤ v := by
  intro z hz
  rcases mem_daggerSet.mp hz with ⟨x, hx, t, ht, _, rfl⟩
  rcases hF x hx with ⟨hxl, hxu⟩
  rcases abs_le.mp ht with ⟨htl, htu⟩
  have hQ_pos : (1 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ
  constructor <;> nlinarith

/-- Perturbing finite integer sets `F₁, ..., F_m` via `daggerSet` preserves every sum in
`F₁ + ⋯ + F_m`, multiplies each set's cardinality by at most `2m + 3`, and keeps every sum in
`F₁^\dagger + ⋯ + F_m^\dagger` within distance `m(m + 1)Q` of `F₁ + ⋯ + F_m`. -/
theorem lem22 {Q m ℓ : ℕ} (hQ : 1 ≤ Q) (hm : 2 ≤ m) (hℓ_prime : Nat.Prime ℓ)
    (hℓ_odd : 2 < ℓ) (hcop : Nat.Coprime Q ℓ) (b : ℤ) (F : Fin m → Finset ℤ) :
    (∑ i : Fin m, F i) ⊆ ∑ i : Fin m, daggerSet Q m ℓ b (F i) ∧
      (∀ i : Fin m, #(daggerSet Q m ℓ b (F i)) ≤ (2 * m + 3) * #(F i)) ∧
      ∀ y ∈ ∑ i : Fin m, daggerSet Q m ℓ b (F i),
        ∃ y₀ ∈ ∑ i : Fin m, F i, |y - y₀| ≤ (m : ℤ) * ((m : ℤ) + 1) * (Q : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [mem_fintype_finset_sum] at hy ⊢
    rcases hy with ⟨x, hx, rfl⟩
    rcases lem22_shifts hQ hm hℓ_prime hℓ_odd hcop x b with ⟨t, hsum, hbound, havoid⟩
    refine ⟨fun i ↦ x i + t i * (Q : ℤ), fun i ↦ ?_, ?_⟩
    · exact mem_daggerSet.mpr ⟨x i, hx i, t i, hbound i, havoid i, rfl⟩
    · calc
        ∑ i : Fin m, (x i + t i * (Q : ℤ))
          = ∑ i : Fin m, x i + (∑ i : Fin m, t i) * (Q : ℤ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = ∑ i : Fin m, x i := by rw [hsum, zero_mul, add_zero]
  · intro i
    calc
      #(daggerSet Q m ℓ b (F i))
        ≤ #((F i ×ˢ Finset.Icc (-((m : ℤ) + 1)) ((m : ℤ) + 1)).filter
            fun p ↦ ¬ (p.1 + p.2 * (Q : ℤ) ≡ b [ZMOD (ℓ : ℤ)])) := Finset.card_image_le
      _ ≤ #(F i ×ˢ Finset.Icc (-((m : ℤ) + 1)) ((m : ℤ) + 1)) := Finset.card_filter_le _ _
      _ = #(F i) * #(Finset.Icc (-((m : ℤ) + 1)) ((m : ℤ) + 1)) := Finset.card_product _ _
      _ = (2 * m + 3) * #(F i) := by
          rw [Int.card_Icc, Nat.mul_comm]
          congr 1
          omega
  · intro y hy
    rw [mem_fintype_finset_sum] at hy
    rcases hy with ⟨z, hz, rfl⟩
    have hmem : ∀ i, ∃ x ∈ F i, ∃ t : ℤ, |t| ≤ (m : ℤ) + 1 ∧ z i = x + t * (Q : ℤ) := by
      intro i
      rcases mem_daggerSet.mp (hz i) with ⟨x, hx, t, ht, _, hzi⟩
      exact ⟨x, hx, t, ht, hzi⟩
    choose x hx t ht hzi using hmem
    refine ⟨∑ i : Fin m, x i, (mem_fintype_finset_sum F _).mpr ⟨x, hx, rfl⟩, ?_⟩
    have hdiff : (∑ i : Fin m, z i) - ∑ i : Fin m, x i = (∑ i : Fin m, t i) * (Q : ℤ) := by
      calc
        (∑ i : Fin m, z i) - ∑ i : Fin m, x i
          = ∑ i : Fin m, (z i - x i) := (Finset.sum_sub_distrib z x).symm
        _ = ∑ i : Fin m, t i * (Q : ℤ) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hzi i]; ring
        _ = (∑ i : Fin m, t i) * (Q : ℤ) := (Finset.sum_mul _ _ _).symm
    rw [hdiff, abs_mul, abs_of_nonneg (a := (Q : ℤ)) (Nat.cast_nonneg Q)]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg Q)
    calc
      |∑ i : Fin m, t i|
        ≤ ∑ i : Fin m, |t i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, ((m : ℤ) + 1) := Finset.sum_le_sum fun i _ ↦ ht i
      _ = (m : ℤ) * ((m : ℤ) + 1) := by
          simp [Finset.sum_const]

/-! ### Chinese remainder lifts of modular sumsets -/

/-- The canonical lift into `[0, ∏_{ν=1}^d q_ν - 1] ∩ ℤ` of a family of residue sets
`S ν ⊆ ZMod (q ν)` for `1 ≤ ν ≤ d`. -/
def crtLiftSet (d : ℕ) (q : ℕ → ℕ) (S : (ν : ℕ) → Finset (ZMod (q ν))) : Finset ℤ :=
  @Finset.filter ℤ (fun r ↦ ∀ ν ∈ Finset.Icc 1 d, (r : ZMod (q ν)) ∈ S ν)
    (fun r ↦ @Finset.decidableDforallFinset _ (Finset.Icc 1 d)
      (fun ν _ ↦ (r : ZMod (q ν)) ∈ S ν) fun _ _ ↦ Finset.decidableMem _ _)
    (Finset.Ico (0 : ℤ) ((∏ ν ∈ Finset.Icc 1 d, q ν : ℕ) : ℤ))

/-- Explicit formula for `crtLiftSet`. -/
theorem crtLiftSet_def (d : ℕ) (q : ℕ → ℕ) (S : (ν : ℕ) → Finset (ZMod (q ν))) :
    crtLiftSet d q S =
      @Finset.filter ℤ (fun r ↦ ∀ ν ∈ Finset.Icc 1 d, (r : ZMod (q ν)) ∈ S ν)
        (fun r ↦ @Finset.decidableDforallFinset _ (Finset.Icc 1 d)
          (fun ν _ ↦ (r : ZMod (q ν)) ∈ S ν) fun _ _ ↦ Finset.decidableMem _ _)
        (Finset.Ico (0 : ℤ) ((∏ ν ∈ Finset.Icc 1 d, q ν : ℕ) : ℤ)) := by
  rfl

/-- Membership characterization for `crtLiftSet`. -/
@[simp, grind =]
theorem mem_crtLiftSet {d : ℕ} {q : ℕ → ℕ} {S : (ν : ℕ) → Finset (ZMod (q ν))} {r : ℤ} :
    r ∈ crtLiftSet d q S ↔
      0 ≤ r ∧ r < ((∏ ν ∈ Finset.Icc 1 d, q ν : ℕ) : ℤ) ∧
        ∀ ν ∈ Finset.Icc 1 d, (r : ZMod (q ν)) ∈ S ν := by
  simp only [crtLiftSet, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- Every element of `crtLiftSet d q S` belongs to `[0, ∏_{ν=1}^d q_ν)`. -/
theorem crtLiftSet_subset_Ico (d : ℕ) (q : ℕ → ℕ) (S : (ν : ℕ) → Finset (ZMod (q ν))) :
    crtLiftSet d q S ⊆ Finset.Ico (0 : ℤ) ((∏ ν ∈ Finset.Icc 1 d, q ν : ℕ) : ℤ) :=
  Finset.filter_subset _ _

private def crtHom (d : ℕ) (q : ℕ → ℕ) :
    ZMod (∏ ν ∈ Finset.Icc 1 d, q ν) →+* ((ν : Finset.Icc 1 d) → ZMod (q ν)) :=
  RingHom.pi fun ν ↦ ZMod.castHom (Finset.dvd_prod_of_mem q ν.2) (ZMod (q ν))

private lemma crtHom_intCast_apply (d : ℕ) (q : ℕ → ℕ) (u : ℤ) (ν : Finset.Icc 1 d) :
    crtHom d q (u : ZMod (∏ μ ∈ Finset.Icc 1 d, q μ)) ν = (u : ZMod (q ν)) := by
  simp [crtHom]

private lemma crtHom_bijective {d : ℕ} {q : ℕ → ℕ}
    (hq2 : ∀ ν ∈ Finset.Icc 1 d, 2 ≤ q ν)
    (hcop : ∀ μ ∈ Finset.Icc 1 d, ∀ ν ∈ Finset.Icc 1 d, μ ≠ ν → Nat.Coprime (q μ) (q ν)) :
    Function.Bijective (crtHom d q) := by
  let Q := ∏ ν ∈ Finset.Icc 1 d, q ν
  have hQ_pos : 0 < Q := Finset.prod_pos fun ν hν ↦ by have := hq2 ν hν; omega
  have : NeZero Q := ⟨by omega⟩
  have hne : ∀ ν : Finset.Icc 1 d, NeZero (q ν) := fun ν ↦ ⟨by have := hq2 ν.1 ν.2; omega⟩
  let _ : ∀ ν : Finset.Icc 1 d, Fintype (ZMod (q ν)) := fun _ ↦ inferInstance
  have hinj : Function.Injective (crtHom d q) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    have hdvd_nat : ∀ ν ∈ Finset.Icc 1 d, q ν ∣ z.natAbs := by
      intro ν hν
      have h0 : (z : ZMod (q ν)) = 0 := by
        simpa [crtHom_intCast_apply] using congrFun hx ⟨ν, hν⟩
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact Int.ofNat_dvd_left.mp h0
    have hQ_dvd : (Q : ℤ) ∣ z :=
      Int.ofNat_dvd_left.mpr (prod_dvd_of_coprime_nat hcop hdvd_nat)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z Q).mpr hQ_dvd
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  rw [ZMod.card, Fintype.card_pi]
  simp only [ZMod.card]
  exact (Finset.prod_coe_sort (Finset.Icc 1 d) q).symm

private lemma intCast_injOn_Ico_nat (Q : ℕ) :
    Set.InjOn (Int.cast : ℤ → ZMod Q) (Finset.Ico (0 : ℤ) (Q : ℤ)) := by
  intro r₁ hr₁ r₂ hr₂ heq
  simp only [Finset.coe_Ico, Set.mem_Ico] at hr₁ hr₂
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
  rcases heq with ⟨k, hk⟩
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma mem_image_crtLiftSet_iff {d : ℕ} {q : ℕ → ℕ}
    (hq2 : ∀ ν ∈ Finset.Icc 1 d, 2 ≤ q ν)
    (S : (ν : ℕ) → Finset (ZMod (q ν))) (x : ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) :
    x ∈ (crtLiftSet d q S).image (Int.cast : ℤ → ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) ↔
      ∀ ν : Finset.Icc 1 d, crtHom d q x ν ∈ S ν.1 := by
  let Q := ∏ ν ∈ Finset.Icc 1 d, q ν
  have hQ_pos : 0 < Q := Finset.prod_pos fun ν hν ↦ by have := hq2 ν hν; omega
  have : NeZero Q := ⟨by omega⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases mem_crtLiftSet.mp hr with ⟨_, _, hrS⟩
    intro ν
    rw [crtHom_intCast_apply]
    exact hrS ν.1 ν.2
  · intro hx
    refine ⟨(x.val : ℤ), mem_crtLiftSet.mpr ⟨Int.natCast_nonneg _, ?_, ?_⟩, ?_⟩
    · exact_mod_cast ZMod.val_lt x
    · intro ν hν
      have hcast : ((x.val : ℤ) : ZMod Q) = x := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hνx := hx ⟨ν, hν⟩
      rw [← hcast, crtHom_intCast_apply] at hνx
      exact hνx
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The cardinality of each Chinese remainder lift `crtLiftSet d q (fun ν ↦ S ν i)` equals the
product `∏_{ν=1}^d #(S ν i)`. -/
theorem lem23_card {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {q : ℕ → ℕ}
    (hq2 : ∀ ν ∈ Finset.Icc 1 d, 2 ≤ q ν)
    (hcop : ∀ μ ∈ Finset.Icc 1 d, ∀ ν ∈ Finset.Icc 1 d, μ ≠ ν → Nat.Coprime (q μ) (q ν))
    (S : (ν : ℕ) → Fin m → Finset (ZMod (q ν))) :
    ∀ i : Fin m, #(crtLiftSet d q (fun ν ↦ S ν i)) = ∏ ν ∈ Finset.Icc 1 d, #(S ν i) := by
  classical
  rcases Nat.exists_eq_add_of_le hd with ⟨d₀, rfl⟩
  rcases Nat.exists_eq_add_of_le hm with ⟨_, rfl⟩
  intro i
  let Q := ∏ ν ∈ Finset.Icc 1 (1 + d₀), q ν
  have hQ_pos : 0 < Q := Finset.prod_pos fun ν hν ↦ by have := hq2 ν hν; omega
  have : NeZero Q := ⟨by omega⟩
  have hinj_ico : Set.InjOn (Int.cast : ℤ → ZMod Q)
      (crtLiftSet (1 + d₀) q (fun ν ↦ S ν i) : Set ℤ) :=
    (intCast_injOn_Ico_nat Q).mono (crtLiftSet_subset_Ico (1 + d₀) q _)
  rw [← Finset.card_image_of_injOn hinj_ico]
  have hbij := crtHom_bijective hq2 hcop
  let e := Equiv.ofBijective (crtHom (1 + d₀) q) hbij
  have himg :
      ((crtLiftSet (1 + d₀) q (fun ν ↦ S ν i)).image (Int.cast : ℤ → ZMod Q)).map e.toEmbedding =
        Fintype.piFinset (fun ν : Finset.Icc 1 (1 + d₀) ↦ S ν.1 i) := by
    ext f
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Fintype.mem_piFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩ ν
      exact (mem_image_crtLiftSet_iff hq2 _ x).mp hx ν
    · intro hf
      refine ⟨e.symm f, (mem_image_crtLiftSet_iff hq2 _ _).mpr fun ν ↦ ?_, e.apply_symm_apply f⟩
      change e (e.symm f) ν ∈ S ν.1 i
      rw [e.apply_symm_apply]
      exact hf ν
  rw [← Finset.card_map e.toEmbedding, himg, Fintype.card_piFinset]
  exact Finset.prod_coe_sort (Finset.Icc 1 (1 + d₀)) fun ν ↦ #(S ν i)

/-- An integer `u` lies modulo `Q = ∏_{ν=1}^d q_ν` in the sumset of the Chinese remainder lifts
`R_i` if and only if `u mod q_ν` lies in `S_{ν,1} + ⋯ + S_{ν,m}` for every `1 ≤ ν ≤ d`. -/
theorem lem23_sumset_mod {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {q : ℕ → ℕ}
    (hq2 : ∀ ν ∈ Finset.Icc 1 d, 2 ≤ q ν)
    (hcop : ∀ μ ∈ Finset.Icc 1 d, ∀ ν ∈ Finset.Icc 1 d, μ ≠ ν → Nat.Coprime (q μ) (q ν))
    (S : (ν : ℕ) → Fin m → Finset (ZMod (q ν))) :
    ∀ u : ℤ,
      (u : ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) ∈
          (∑ i : Fin m, crtLiftSet d q (fun ν ↦ S ν i)).image
            (Int.cast : ℤ → ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) ↔
        ∀ ν ∈ Finset.Icc 1 d, (u : ZMod (q ν)) ∈ ∑ i : Fin m, S ν i := by
  rcases Nat.exists_eq_add_of_le hd with ⟨d₀, rfl⟩
  rcases Nat.exists_eq_add_of_le hm with ⟨m₀, rfl⟩
  intro u
  let Q := ∏ ν ∈ Finset.Icc 1 (1 + d₀), q ν
  let R : Fin (1 + m₀) → Finset ℤ := fun i ↦ crtLiftSet (1 + d₀) q (fun ν ↦ S ν i)
  have hbij := crtHom_bijective hq2 hcop
  let e := RingEquiv.ofBijective (crtHom (1 + d₀) q) hbij
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hyu⟩ ν hν
    rw [mem_fintype_finset_sum] at hy ⊢
    rcases hy with ⟨r, hr, rfl⟩
    refine ⟨fun i ↦ (r i : ZMod (q ν)), fun i ↦ (mem_crtLiftSet.mp (hr i)).2.2 ν hν, ?_⟩
    have happ := congrFun (congrArg (crtHom (1 + d₀) q) hyu) ⟨ν, hν⟩
    simp only [crtHom_intCast_apply] at happ
    rw [← happ, Int.cast_sum]
  · intro hu
    have hcoord : ∀ ν : Finset.Icc 1 (1 + d₀),
        ∃ g : Fin (1 + m₀) → ZMod (q ν.1),
          (∀ i, g i ∈ S ν.1 i) ∧ ∑ i, g i = (u : ZMod (q ν.1)) :=
      fun ν ↦ (mem_fintype_finset_sum (S ν.1) _).mp (hu ν.1 ν.2)
    choose g hg_mem hg_sum using hcoord
    have hx_mem : ∀ i : Fin (1 + m₀), ∃ r ∈ R i, (r : ZMod Q) = e.symm (fun ν ↦ g ν i) := by
      intro i
      have himg : e.symm (fun ν ↦ g ν i) ∈ (R i).image (Int.cast : ℤ → ZMod Q) := by
        rw [mem_image_crtLiftSet_iff hq2]
        intro ν
        change e (e.symm (fun μ ↦ g μ i)) ν ∈ S ν.1 i
        rw [e.apply_symm_apply]
        exact hg_mem ν i
      exact Finset.mem_image.mp himg
    choose r hr_mem hr_eq using hx_mem
    refine ⟨∑ i : Fin (1 + m₀), r i, (mem_fintype_finset_sum R _).mpr ⟨r, hr_mem, rfl⟩, ?_⟩
    apply e.injective
    ext ν
    rw [Int.cast_sum, map_sum, Finset.sum_apply]
    have hsum_eq : ∑ i : Fin (1 + m₀), e (r i : ZMod Q) ν = ∑ i : Fin (1 + m₀), g ν i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hr_eq i, e.apply_symm_apply]
    rw [hsum_eq, hg_sum ν]
    exact (crtHom_intCast_apply (1 + d₀) q u ν).symm

/-- Set-level form of the Chinese remainder sumset characterization modulo
`Q = ∏_{ν=1}^d q_ν`. -/
theorem lem23_sumset_mod_set {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {q : ℕ → ℕ}
    (hq2 : ∀ ν ∈ Finset.Icc 1 d, 2 ≤ q ν)
    (hcop : ∀ μ ∈ Finset.Icc 1 d, ∀ ν ∈ Finset.Icc 1 d, μ ≠ ν → Nat.Coprime (q μ) (q ν))
    (S : (ν : ℕ) → Fin m → Finset (ZMod (q ν))) :
    (((∑ i : Fin m, crtLiftSet d q (fun ν ↦ S ν i)).image
        (Int.cast : ℤ → ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) :
        Finset (ZMod (∏ ν ∈ Finset.Icc 1 d, q ν))) :
        Set (ZMod (∏ ν ∈ Finset.Icc 1 d, q ν))) =
      (Int.cast : ℤ → ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) ''
        {u : ℤ | ∀ ν ∈ Finset.Icc 1 d, (u : ZMod (q ν)) ∈ ∑ i : Fin m, S ν i} := by
  ext x
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x
  simp only [Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq]
  rw [lem23_sumset_mod hd hm hq2 hcop S u]
  constructor
  · intro hu
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u', hu', hu'u⟩ ν hν
    have heq := congrFun (congrArg (crtHom d q) hu'u) ⟨ν, hν⟩
    simp only [crtHom_intCast_apply] at heq
    rw [← heq]
    exact hu' ν hν

/-- If `c mod q_ν ∉ S_{ν,i}`, then the Chinese remainder lift `R_i` is disjoint from the residue
class `c + q_ν ℤ`. -/
theorem lem23_disjoint_coset {d m : ℕ} {q : ℕ → ℕ}
    (S : (ν : ℕ) → Fin m → Finset (ZMod (q ν))) :
    ∀ i : Fin m, ∀ ν ∈ Finset.Icc 1 d, ∀ c : ℤ, (c : ZMod (q ν)) ∉ S ν i →
      ∀ r ∈ crtLiftSet d q (fun μ ↦ S μ i), ¬ (r ≡ c [ZMOD (q ν : ℤ)]) := by
  intro i ν hν c hc r hr hmod
  have hrS := (mem_crtLiftSet.mp hr).2.2 ν hν
  rw [← ZMod.intCast_eq_intCast_iff] at hmod
  rw [hmod] at hrS
  exact hc hrS

/-- When `S_{ν,1} + ⋯ + S_{ν,m} = ZMod (q_ν)` for every `ν ≠ j`, membership in
`(R_1 + ⋯ + R_m) mod Q` depends solely on the `j`-th coordinate modulo `q_j`. -/
theorem lem23_sumset_mod_single {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {q : ℕ → ℕ}
    (hq2 : ∀ ν ∈ Finset.Icc 1 d, 2 ≤ q ν)
    (hcop : ∀ μ ∈ Finset.Icc 1 d, ∀ ν ∈ Finset.Icc 1 d, μ ≠ ν → Nat.Coprime (q μ) (q ν))
    (S : (ν : ℕ) → Fin m → Finset (ZMod (q ν))) {j : ℕ} (hj : j ∈ Finset.Icc 1 d)
    (hfull : ∀ ν ∈ Finset.Icc 1 d, ν ≠ j → ∀ w : ZMod (q ν), w ∈ ∑ i : Fin m, S ν i) :
    ∀ u : ℤ,
      (u : ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) ∈
          (∑ i : Fin m, crtLiftSet d q (fun ν ↦ S ν i)).image
            (Int.cast : ℤ → ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) ↔
        (u : ZMod (q j)) ∈ ∑ i : Fin m, S j i := by
  intro u
  rw [lem23_sumset_mod hd hm hq2 hcop S u]
  constructor
  · intro hu
    exact hu j hj
  · intro huj ν hν
    by_cases hνj : ν = j
    · subst hνj
      exact huj
    · exact hfull ν hν hνj (u : ZMod (q ν))

/-- Bundled Chinese remainder lift properties for modular sumsets: exact product cardinality,
coordinatewise sumset congruence characterization, coset avoidance, and single-factor
reduction. -/
theorem lem23 {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {q : ℕ → ℕ}
    (hq2 : ∀ ν ∈ Finset.Icc 1 d, 2 ≤ q ν)
    (hcop : ∀ μ ∈ Finset.Icc 1 d, ∀ ν ∈ Finset.Icc 1 d, μ ≠ ν → Nat.Coprime (q μ) (q ν))
    (S : (ν : ℕ) → Fin m → Finset (ZMod (q ν))) :
    (∀ i : Fin m, #(crtLiftSet d q (fun ν ↦ S ν i)) = ∏ ν ∈ Finset.Icc 1 d, #(S ν i)) ∧
      (∀ u : ℤ,
        (u : ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) ∈
            (∑ i : Fin m, crtLiftSet d q (fun ν ↦ S ν i)).image
              (Int.cast : ℤ → ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) ↔
          ∀ ν ∈ Finset.Icc 1 d, (u : ZMod (q ν)) ∈ ∑ i : Fin m, S ν i) ∧
      (∀ i : Fin m, ∀ ν ∈ Finset.Icc 1 d, ∀ c : ℤ, (c : ZMod (q ν)) ∉ S ν i →
        ∀ r ∈ crtLiftSet d q (fun μ ↦ S μ i), ¬ (r ≡ c [ZMOD (q ν : ℤ)])) ∧
      ∀ j ∈ Finset.Icc 1 d,
        (∀ ν ∈ Finset.Icc 1 d, ν ≠ j → ∀ w : ZMod (q ν), w ∈ ∑ i : Fin m, S ν i) →
        ∀ u : ℤ,
          (u : ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) ∈
              (∑ i : Fin m, crtLiftSet d q (fun ν ↦ S ν i)).image
                (Int.cast : ℤ → ZMod (∏ ν ∈ Finset.Icc 1 d, q ν)) ↔
            (u : ZMod (q j)) ∈ ∑ i : Fin m, S j i :=
  ⟨lem23_card hd hm hq2 hcop S,
    lem23_sumset_mod hd hm hq2 hcop S,
    lem23_disjoint_coset S,
    fun _ hj hfull ↦ lem23_sumset_mod_single hd hm hq2 hcop S hj hfull⟩

/-! ### Translated base-`m` coverings of `ZMod q` avoiding a residue -/

private lemma sum_base_digits_eq_mod {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, ((n / m ^ i) % m) * m ^ i = n % m ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_base_digits_eq_mod hm n k]
    set r := n % m ^ k + (n / m ^ k % m) * m ^ k
    have hpow_pos : 0 < m ^ k := Nat.pow_pos hm
    have hr_lt : r < m ^ (k + 1) := by
      have h1 : n % m ^ k < m ^ k := Nat.mod_lt n hpow_pos
      have h2 : n / m ^ k % m ≤ m - 1 := by
        have := Nat.mod_lt (n / m ^ k) hm
        omega
      have h3 : (n / m ^ k % m) * m ^ k ≤ (m - 1) * m ^ k := Nat.mul_le_mul_right _ h2
      have h4 : m ^ k + (m - 1) * m ^ k = m ^ (k + 1) := by
        calc
          m ^ k + (m - 1) * m ^ k = (1 + (m - 1)) * m ^ k := by ring
          _ = m * m ^ k := by rw [show 1 + (m - 1) = m by omega]
          _ = m ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
      omega
    have hn_eq : (n / m ^ k / m) * m ^ (k + 1) + r = n := by
      have hd1 := Nat.div_add_mod n (m ^ k)
      have hd2 := Nat.div_add_mod (n / m ^ k) m
      calc
        (n / m ^ k / m) * m ^ (k + 1) + r
          = m ^ k * (m * (n / m ^ k / m) + n / m ^ k % m) + n % m ^ k := by
            dsimp [r]; rw [pow_succ]; ring
        _ = m ^ k * (n / m ^ k) + n % m ^ k := by rw [hd2]
        _ = n := hd1
    rw [← hn_eq, Nat.mul_comm (n / m ^ k / m) (m ^ (k + 1)), Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt hr_lt]

/-- For a prime `q ≥ 5`, an integer `d ≥ 2`, and `c ∈ ZMod q`, setting
`m = ⌈q^{1/d}⌉` gives `m < q` and `d` subsets `S₀, ..., S_{d-1} ⊆ ZMod q \ {c}` of cardinality
`m` whose sumset covers `ZMod q`. -/
theorem lem24_of_two_le {q d : ℕ} (hq_prime : Nat.Prime q) (hq5 : 5 ≤ q) (hd2 : 2 ≤ d)
    (c : ZMod q) :
    let m := ⌈(q : ℝ) ^ (1 / (d : ℝ))⌉₊
    m < q ∧ ∃ S : Fin d → Finset (ZMod q),
      (∀ i : Fin d, c ∉ S i) ∧ (∀ i : Fin d, #(S i) = m) ∧
        ∀ u : ZMod q, u ∈ ∑ i : Fin d, S i := by
  classical
  dsimp only
  set m := ⌈(q : ℝ) ^ (1 / (d : ℝ))⌉₊
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have : NeZero q := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hq_le_md : q ≤ m ^ d := by
    have hceil : (q : ℝ) ^ (1 / (d : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
    have hpow : ((q : ℝ) ^ (1 / (d : ℝ))) ^ d ≤ (m : ℝ) ^ d :=
      pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q) _) hceil d
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (Nat.cast_nonneg q),
      one_div_mul_cancel hd_ne, Real.rpow_one] at hpow
    exact_mod_cast hpow
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m ≤ 1 := by omega
    have hmd1 : m ^ d ≤ 1 := by
      calc
        m ^ d ≤ 1 ^ d := Nat.pow_le_pow_left hm1 d
        _ = 1 := one_pow d
    omega
  have hm_lt_q : m < q := by
    have hq_quad : q ≤ (q - 1) ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq5
      have hsub : 5 + k - 1 = k + 4 := by omega
      rw [hsub]
      nlinarith
    have hq_pow : q ≤ (q - 1) ^ d :=
      hq_quad.trans (Nat.pow_le_pow_right (by omega) hd2)
    have hq_real : (q : ℝ) ≤ ((q - 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hq_pow
    have hrpow : (q : ℝ) ^ (1 / (d : ℝ)) ≤ (((q - 1 : ℕ) : ℝ) ^ d) ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg q) hq_real (by positivity)
    rw [← Real.rpow_natCast ((q - 1 : ℕ) : ℝ) d,
      ← Real.rpow_mul (Nat.cast_nonneg (q - 1)), mul_one_div_cancel hd_ne,
      Real.rpow_one] at hrpow
    have hm_le : m ≤ q - 1 := Nat.ceil_le.mpr hrpow
    omega
  refine ⟨hm_lt_q, ?_⟩
  let D : Fin d → Finset (ZMod q) := fun i ↦
    (Finset.range m).image fun t : ℕ ↦ ((t * m ^ (i : ℕ) : ℕ) : ZMod q)
  have hm_ne_zero : (m : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hm_lt_q
  have hD_card : ∀ i : Fin d, #(D i) = m := by
    intro i
    dsimp [D]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
    push_cast at heq
    have hpow_ne : ((m : ZMod q) ^ (i : ℕ)) ≠ 0 := pow_ne_zero (i : ℕ) hm_ne_zero
    have ht_eq : (t₁ : ZMod q) = (t₂ : ZMod q) := mul_right_cancel₀ hpow_ne heq
    have hval := congrArg ZMod.val ht_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (ht₁.trans hm_lt_q),
      Nat.mod_eq_of_lt (ht₂.trans hm_lt_q)] at hval
    exact hval
  have hD_sum : ∀ w : ZMod q, w ∈ ∑ i : Fin d, D i := by
    intro w
    rw [mem_fintype_finset_sum]
    let n := w.val
    have hn_lt : n < m ^ d := (ZMod.val_lt w).trans_le hq_le_md
    refine ⟨fun i ↦ (((n / m ^ (i : ℕ)) % m * m ^ (i : ℕ) : ℕ) : ZMod q), fun i ↦ ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(n / m ^ (i : ℕ)) % m,
        Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
    · rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range
        (fun i ↦ ((n / m ^ i) % m) * m ^ i) d,
        sum_base_digits_eq_mod (by omega) n d, Nat.mod_eq_of_lt hn_lt]
      exact ZMod.natCast_zmod_val w
  have hv_exists : ∀ i : Fin d, ∃ v : ZMod q, ∀ x ∈ D i, x + v ≠ c := by
    intro i
    let bad : Finset (ZMod q) := (D i).image fun x ↦ c - x
    have hbad_lt : #bad < #(Finset.univ : Finset (ZMod q)) := by
      calc
        #bad ≤ #(D i) := Finset.card_image_le
        _ = m := hD_card i
        _ < q := hm_lt_q
        _ = #(Finset.univ : Finset (ZMod q)) := by rw [Finset.card_univ, ZMod.card]
    have hne_empty : ((Finset.univ : Finset (ZMod q)) \ bad).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff]
      have hle : #(bad ∩ Finset.univ) ≤ #bad := Finset.card_le_card Finset.inter_subset_left
      omega
    rcases hne_empty with ⟨v, hv⟩
    rw [Finset.mem_sdiff] at hv
    refine ⟨v, fun x hx hxv ↦ hv.2 ?_⟩
    exact Finset.mem_image.mpr ⟨x, hx, by linear_combination -hxv⟩
  choose v hv using hv_exists
  let S : Fin d → Finset (ZMod q) := fun i ↦ (D i).image fun x ↦ x + v i
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i hci
    rcases Finset.mem_image.mp hci with ⟨x, hx, hxv⟩
    exact hv i x hx hxv
  · intro i
    dsimp [S]
    rw [Finset.card_image_of_injective _ (add_left_injective (v i)), hD_card i]
  · intro u
    rw [mem_fintype_finset_sum]
    rcases (mem_fintype_finset_sum D (u - ∑ i : Fin d, v i)).mp
        (hD_sum (u - ∑ i : Fin d, v i)) with ⟨g, hg, hg_sum⟩
    refine ⟨fun i ↦ g i + v i, fun i ↦ Finset.mem_image.mpr ⟨g i, hg i, rfl⟩, ?_⟩
    rw [Finset.sum_add_distrib, hg_sum, sub_add_cancel]

/-- For a prime `q ≥ 5`, integers `2 ≤ d ≤ h`, and `c ∈ ZMod q`, setting `m = ⌈q^{1/d}⌉` gives
`m < q` and `d` subsets `S₀, ..., S_{d-1} ⊆ ZMod q \ {c}` of cardinality `m` whose sumset covers
`ZMod q`. -/
theorem lem24 {q d h : ℕ} (hq_prime : Nat.Prime q) (hq5 : 5 ≤ q) (hd2 : 2 ≤ d) (hdh : d ≤ h)
    (c : ZMod q) :
    let m := ⌈(q : ℝ) ^ (1 / (d : ℝ))⌉₊
    m < q ∧ ∃ S : Fin d → Finset (ZMod q),
      (∀ i : Fin d, c ∉ S i) ∧ (∀ i : Fin d, #(S i) = m) ∧
        ∀ u : ZMod q, u ∈ ∑ i : Fin d, S i := by
  rcases Nat.exists_eq_add_of_le hdh with ⟨_, rfl⟩
  exact lem24_of_two_le hq_prime hq5 hd2 c

/-- Concrete non-vacuity sanity check for `lem24` at `q = 5`, `d = 2`, `h = 2`, and `c = 0`:
there exist two `3`-element subsets of `ZMod 5 \ {0}` whose sumset is all of `ZMod 5`. -/
theorem lem24_example_five_two :
    ∃ S : Fin 2 → Finset (ZMod 5),
      (∀ i : Fin 2, (0 : ZMod 5) ∉ S i) ∧ (∀ i : Fin 2, #(S i) = 3) ∧
        ∀ u : ZMod 5, u ∈ ∑ i : Fin 2, S i := by
  have h5_prime : Nat.Prime 5 := by decide
  obtain ⟨_, S, hc, hcard, hcov⟩ := lem24 h5_prime (le_refl 5) (le_refl 2) (le_refl 2) (0 : ZMod 5)
  have hceil : ⌈(5 : ℝ) ^ (1 / (2 : ℝ))⌉₊ = 3 := by
    apply le_antisymm
    · rw [Nat.ceil_le]
      have hle : (5 : ℝ) ≤ (3 : ℝ) ^ (2 : ℕ) := by norm_num
      have hr := Real.rpow_le_rpow (by norm_num) hle (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ))
      rw [← Real.rpow_natCast (3 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr
      exact hr
    · refine Nat.lt_ceil.mpr ?_
      have hlt : (2 : ℝ) ^ (2 : ℕ) < (5 : ℝ) := by norm_num
      have hr := Real.rpow_lt_rpow (by norm_num) hlt (by positivity : (0 : ℝ) < 1 / (2 : ℝ))
      rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr
      simpa using hr
  exact ⟨S, hc, fun i ↦ (hcard i).trans hceil, hcov⟩

end Papers.arxiv_2609_38865
