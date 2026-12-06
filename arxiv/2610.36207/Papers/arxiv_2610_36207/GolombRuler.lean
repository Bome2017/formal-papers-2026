/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Data.Set.Card

/-!
# Additive Golomb Rulers, Diameter, and Order-Embedding Split Helpers

Theory of $\gamma$-Golomb rulers ($\gamma$-thin Sidon sets) in `ℤ` for `arXiv:2610.36207`:
finite-fiber-guarded definition `IsAddGolomb`, decidable finite characterization, equivalence at
`γ = 1` with `Set.IsAddSidon`, translation and negation invariance, additive diameter `addDiam` on
`Finset ℤ`, and order-embedding prefix/suffix helpers.

## Main declarations

* `Papers.arxiv_2610_36207.IsAddGolomb`, `Papers.arxiv_2610_36207.isAddGolomb_def`,
  `Papers.arxiv_2610_36207.isAddGolomb_iff`,
  `Papers.arxiv_2610_36207.isAddGolomb_one_iff_isAddSidon`,
  `Papers.arxiv_2610_36207.isAddGolomb_coe_iff_card_filter`:
  $\gamma$-Golomb rulers on `Set ℤ` and `Finset ℤ`.
* `Papers.arxiv_2610_36207.addDiam`, `Papers.arxiv_2610_36207.coe_addDiam`,
  `Papers.arxiv_2610_36207.card_sub_one_le_addDiam`,
  `Papers.arxiv_2610_36207.exists_min_zero_translate`: diameter of finite subsets of `ℤ` and
  normalization to `min = 0`.
* `Papers.arxiv_2610_36207.orderEmbOfFin_zero_eq_min'`,
  `Papers.arxiv_2610_36207.orderEmbOfFin_last_eq_max'`,
  `Papers.arxiv_2610_36207.card_filter_le_orderEmbOfFin`,
  `Papers.arxiv_2610_36207.card_filter_orderEmbOfFin_le`: prefix/suffix split helpers for ordered
  `Finset ℤ`.

## Source correspondence

Corresponds to the definition of $\gamma$-Golomb rulers in Subsection 1.2 of
`main.tex` (`arXiv:2610.36207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

open scoped Pointwise Finset

section GolombPredicate

open Set

/-- A set `S : Set ℤ` is a `γ`-Golomb ruler if for every nonzero `n : ℤ`, the set of pairs
`(a, b) ∈ S × S` with `a - b = n` is finite of cardinality at most `γ`. -/
@[expose, nolint defsWithUnderscore]
def IsAddGolomb (γ : ℕ) (S : Set ℤ) : Prop :=
  ∀ n : ℤ, n ≠ 0 →
    ({p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} : Set (ℤ × ℤ)).Finite ∧
      Set.ncard {p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} ≤ γ

/-- Definitional unfolding of `IsAddGolomb`. -/
theorem isAddGolomb_def (γ : ℕ) (S : Set ℤ) :
    IsAddGolomb γ S =
      (∀ n : ℤ, n ≠ 0 →
        ({p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} : Set (ℤ × ℤ)).Finite ∧
          Set.ncard {p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} ≤ γ) :=
  rfl

/-- Logical characterization of `IsAddGolomb`. -/
@[grind =]
theorem isAddGolomb_iff {γ : ℕ} {S : Set ℤ} :
    IsAddGolomb γ S ↔
      ∀ n : ℤ, n ≠ 0 →
        ({p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} : Set (ℤ × ℤ)).Finite ∧
          Set.ncard {p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} ≤ γ :=
  Iff.rfl

/-- Monotonicity of `IsAddGolomb` in both the set and the multiplicity bound. -/
theorem IsAddGolomb.mono {γ₁ γ₂ : ℕ} {S T : Set ℤ} (hST : S ⊆ T) (hγ : γ₁ ≤ γ₂)
    (hT : IsAddGolomb γ₁ T) : IsAddGolomb γ₂ S := by
  intro n hn
  obtain ⟨hfin, hcard⟩ := hT n hn
  have hsub : {p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} ⊆
      {p : ℤ × ℤ | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 - p.2 = n} :=
    fun p ⟨hp1, hp2, hpn⟩ ↦ ⟨hST hp1, hST hp2, hpn⟩
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard |>.trans hγ⟩

@[simp]
theorem isAddGolomb_empty (γ : ℕ) : IsAddGolomb γ (∅ : Set ℤ) := by
  intro n _
  simp

/-- Every subsingleton subset of `ℤ` is a `γ`-Golomb ruler. -/
theorem isAddGolomb_of_subsingleton {γ : ℕ} {S : Set ℤ} (hS : S.Subsingleton) :
    IsAddGolomb γ S := by
  intro n hn
  have hemp : {p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} = ∅ := by
    ext ⟨a, b⟩
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro ha hb hsub
    rw [← hsub] at hn
    exact hn (sub_eq_zero.mpr (hS ha hb))
  simp [hemp]

@[simp]
theorem isAddGolomb_singleton (γ : ℕ) (a : ℤ) : IsAddGolomb γ ({a} : Set ℤ) :=
  isAddGolomb_of_subsingleton subsingleton_singleton

/-- A set `S : Set ℤ` is a `1`-Golomb ruler if and only if `S` is an additive Sidon set. -/
theorem isAddGolomb_one_iff_isAddSidon (S : Set ℤ) :
    IsAddGolomb 1 S ↔ Set.IsAddSidon S := by
  rw [Set.isAddSidon_iff_sub_eq_sub]
  refine ⟨fun h a ha b hb c hc d hd hab hsub ↦ ?_, fun h n hn ↦ ?_⟩
  · have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    obtain ⟨hfin, hcard⟩ := h (a - b) hne
    have hss := (Set.ncard_le_one hfin).mp hcard
    exact Prod.ext_iff.mp (hss (a, b) ⟨ha, hb, rfl⟩ (c, d) ⟨hc, hd, hsub.symm⟩)
  · have hss : ({p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} : Set (ℤ × ℤ)).Subsingleton := by
      rintro ⟨a, b⟩ ⟨ha, hb, rfl⟩ ⟨c, d⟩ ⟨hc, hd, hcd⟩
      have hab : a ≠ b := fun heq ↦ hn (sub_eq_zero.mpr heq)
      obtain ⟨rfl, rfl⟩ := h ha hb hc hd hab hcd.symm
      rfl
    exact ⟨hss.finite, (Set.ncard_le_one_iff hss.finite).mpr fun hx hy ↦ hss hx hy⟩

private lemma ncard_diffFiber_vadd_eq (S : Set ℤ) (c n : ℤ) :
    Set.ncard {p : ℤ × ℤ | p.1 ∈ c +ᵥ S ∧ p.2 ∈ c +ᵥ S ∧ p.1 - p.2 = n} =
      Set.ncard {p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} ∧
    (({p : ℤ × ℤ | p.1 ∈ c +ᵥ S ∧ p.2 ∈ c +ᵥ S ∧ p.1 - p.2 = n} : Set (ℤ × ℤ)).Finite ↔
      ({p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} : Set (ℤ × ℤ)).Finite) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 - c, p.2 - c)
      invFun := fun p ↦ (c + p.1, c + p.2)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
      right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp }
  have he : e '' {p : ℤ × ℤ | p.1 ∈ c +ᵥ S ∧ p.2 ∈ c +ᵥ S ∧ p.1 - p.2 = n} =
      {p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = n} := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_ofPred_eq, mem_vadd_set, vadd_eq_add, Prod.exists, e,
      Equiv.coe_fn_mk, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hsub⟩, ha, hb⟩
      have hxu : u = x := by omega
      have hyv : v = y := by omega
      exact ⟨hxu ▸ hu, hyv ▸ hv, by omega⟩
    · rintro ⟨hx, hy, hsub⟩
      exact ⟨c + x, c + y, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, by omega⟩, by ring, by ring⟩
  refine ⟨?_, ?_⟩
  · rw [← he, Set.ncard_image_of_injective _ e.injective]
  · rw [← he, Set.finite_image_iff e.injective.injOn]

/-- Translation invariance of `IsAddGolomb`. -/
theorem IsAddGolomb.vadd_set {γ : ℕ} {S : Set ℤ} (hS : IsAddGolomb γ S) (c : ℤ) :
    IsAddGolomb γ (c +ᵥ S) := by
  intro n hn
  obtain ⟨hfin, hcard⟩ := hS n hn
  have h := ncard_diffFiber_vadd_eq S c n
  exact ⟨h.2.mpr hfin, h.1.le.trans hcard⟩

@[simp]
theorem isAddGolomb_vadd_set {γ : ℕ} {S : Set ℤ} {c : ℤ} :
    IsAddGolomb γ (c +ᵥ S) ↔ IsAddGolomb γ S :=
  ⟨fun h ↦ by simpa using h.vadd_set (-c), fun h ↦ h.vadd_set c⟩

/-- Negation invariance of `IsAddGolomb`. -/
theorem IsAddGolomb.neg {γ : ℕ} {S : Set ℤ} (hS : IsAddGolomb γ S) : IsAddGolomb γ (-S) := by
  intro n hn
  obtain ⟨hfin, hcard⟩ := hS (-n) (neg_ne_zero.mpr hn)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (-p.1, -p.2)
      invFun := fun p ↦ (-p.1, -p.2)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  have he : e '' {p : ℤ × ℤ | p.1 ∈ -S ∧ p.2 ∈ -S ∧ p.1 - p.2 = n} =
      {p : ℤ × ℤ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = -n} := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_ofPred_eq, mem_neg, Prod.exists, e, Equiv.coe_fn_mk, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, ⟨ha, hb, hsub⟩, rfl, rfl⟩
      exact ⟨ha, hb, by omega⟩
    · rintro ⟨hx, hy, hsub⟩
      exact ⟨-x, -y, ⟨by simpa using hx, by simpa using hy, by omega⟩, by simp, by simp⟩
  refine ⟨(Set.finite_image_iff e.injective.injOn).mp (he.symm ▸ hfin), ?_⟩
  rw [← Set.ncard_image_of_injective _ e.injective, he]
  exact hcard

@[simp]
theorem isAddGolomb_neg {γ : ℕ} {S : Set ℤ} : IsAddGolomb γ (-S) ↔ IsAddGolomb γ S :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

private lemma diffFiber_coe_eq (A : Finset ℤ) (n : ℤ) :
    (((A ×ˢ A).filter fun p ↦ p.1 - p.2 = n : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      {p : ℤ × ℤ | p.1 ∈ (A : Set ℤ) ∧ p.2 ∈ (A : Set ℤ) ∧ p.1 - p.2 = n} := by
  ext ⟨a, b⟩
  simp [Finset.mem_product, and_assoc]

/-- Finite-set characterization of `IsAddGolomb` by counting difference pairs. -/
theorem isAddGolomb_coe_iff_card_filter {γ : ℕ} {A : Finset ℤ} :
    IsAddGolomb γ (A : Set ℤ) ↔ ∀ n : ℤ, n ≠ 0 → #{p ∈ A ×ˢ A | p.1 - p.2 = n} ≤ γ := by
  simp only [isAddGolomb_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have hcard := (h n hn).2
    rw [← diffFiber_coe_eq A n, Set.ncard_coe_finset] at hcard
    exact hcard
  · rw [← diffFiber_coe_eq A n]
    exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset]; exact h n hn⟩

/-- Decidable finite-difference characterization restricted to `A - A`. -/
theorem isAddGolomb_coe_iff_mem_sub {γ : ℕ} {A : Finset ℤ} :
    IsAddGolomb γ (A : Set ℤ) ↔
      ∀ n ∈ A - A, n ≠ 0 → #{p ∈ A ×ˢ A | p.1 - p.2 = n} ≤ γ := by
  rw [isAddGolomb_coe_iff_card_filter]
  refine ⟨fun h n _ hn ↦ h n hn, fun h n hn ↦ ?_⟩
  by_cases hmem : n ∈ A - A
  · exact h n hmem hn
  · have hemp : ((A ×ˢ A).filter fun p ↦ p.1 - p.2 = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hab hsub
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      exact hmem (Finset.sub_mem_sub ha hb |> fun hmem' ↦ hsub ▸ hmem')
    simp [hemp]

/-- Decidability of `IsAddGolomb γ (A : Set ℤ)` for finite subsets `A : Finset ℤ`. -/
@[nolint defsWithUnderscore]
instance IsAddGolomb.instDecidable {γ : ℕ} {A : Finset ℤ} :
    Decidable (IsAddGolomb γ (A : Set ℤ)) :=
  decidable_of_iff _ isAddGolomb_coe_iff_mem_sub.symm

/-- Non-vacuity witness: `{0, 1, 3}` is a `1`-Golomb ruler in `ℤ`. -/
theorem exists_isAddGolomb_one_int :
    ∃ A : Finset ℤ, #A = 3 ∧ IsAddGolomb 1 (A : Set ℤ) :=
  ⟨{0, 1, 3}, by decide⟩

/-- `{0, 1, 2}` is a `2`-Golomb ruler in `ℤ` that is not a `1`-Golomb ruler. -/
theorem exists_isAddGolomb_two_not_one_int :
    ∃ A : Finset ℤ, IsAddGolomb 2 (A : Set ℤ) ∧ ¬ IsAddGolomb 1 (A : Set ℤ) :=
  ⟨{0, 1, 2}, by decide⟩

/-- The `5`-element Erdős parabola set in `ℕ` embeds into `ℤ` as a `5`-element `1`-Golomb ruler. -/
theorem erdosParabolaSidon_five_isAddGolomb :
    let A := (Finset.erdosParabolaSidon 5).image Int.ofNat
    #A = 5 ∧ IsAddGolomb 1 (A : Set ℤ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A := (Finset.erdosParabolaSidon 5).image Int.ofNat
  refine ⟨?_, ?_⟩
  · simp only [Finset.card_image_of_injective _ Int.ofNat_injective,
      Finset.card_erdosParabolaSidon 5]
  · rw [isAddGolomb_one_iff_isAddSidon]
    intro a ha b hb c hc d hd hsum
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at ha hb hc hd
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    rcases hc with ⟨c', hc', rfl⟩
    rcases hd with ⟨d', hd', rfl⟩
    have hsum' : a' + b' = c' + d' := by
      change (a' : ℤ) + (b' : ℤ) = (c' : ℤ) + (d' : ℤ) at hsum
      exact_mod_cast hsum
    rcases Finset.isAddSidon_erdosParabolaSidon (p := 5) (by decide)
        ha' hb' hc' hd' hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

end GolombPredicate

section Diameter

open Finset

/-- The diameter `max(A) - min(A)` of a nonempty finite set `A : Finset ℤ` (or `0` if empty). -/
@[expose, nolint defsWithUnderscore]
def addDiam (A : Finset ℤ) : ℕ :=
  if h : A.Nonempty then (A.max' h - A.min' h).toNat else 0

/-- Definitional unfolding of `addDiam`. -/
theorem addDiam_def (A : Finset ℤ) :
    addDiam A = if h : A.Nonempty then (A.max' h - A.min' h).toNat else 0 :=
  rfl

@[simp]
theorem addDiam_empty : addDiam (∅ : Finset ℤ) = 0 := by
  simp [addDiam_def]

@[simp]
theorem addDiam_singleton (a : ℤ) : addDiam ({a} : Finset ℤ) = 0 := by
  simp [addDiam_def]

/-- Integer cast of `addDiam A` for nonempty `A : Finset ℤ`. -/
theorem coe_addDiam {A : Finset ℤ} (hA : A.Nonempty) :
    (addDiam A : ℤ) = A.max' hA - A.min' hA := by
  simp only [addDiam_def, hA, ↓reduceDIte]
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (min'_le _ _ (max'_mem A hA)))

/-- Real cast of `addDiam A` for nonempty `A : Finset ℤ`. -/
theorem addDiam_real {A : Finset ℤ} (hA : A.Nonempty) :
    (addDiam A : ℝ) = (A.max' hA : ℝ) - (A.min' hA : ℝ) := by
  exact_mod_cast coe_addDiam hA

theorem mem_Icc_min'_max' {A : Finset ℤ} (hA : A.Nonempty) {a : ℤ} (ha : a ∈ A) :
    a ∈ Set.Icc (A.min' hA) (A.max' hA) :=
  ⟨min'_le A a ha, le_max' A a ha⟩

/-- Any finite `A : Finset ℤ` satisfies `#A - 1 ≤ addDiam A`. -/
theorem card_sub_one_le_addDiam (A : Finset ℤ) : #A - 1 ≤ addDiam A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have hsub : A ⊆ Finset.Icc (A.min' hA) (A.max' hA) := fun a ha ↦
      Finset.mem_Icc.mpr ⟨min'_le A a ha, le_max' A a ha⟩
    have hle := card_le_card hsub
    rw [Int.card_Icc] at hle
    have h0 : 0 ≤ A.max' hA + 1 - A.min' hA := by
      have := min'_le A _ (max'_mem A hA)
      omega
    zify at hle
    rw [Int.toNat_of_nonneg h0] at hle
    have hdiam := coe_addDiam hA
    omega

/-- Any finite set `A : Finset ℤ` with at least two elements has positive diameter. -/
theorem addDiam_pos_of_two_le {A : Finset ℤ} (hA : 2 ≤ #A) : 0 < addDiam A := by
  have h := card_sub_one_le_addDiam A
  omega

/-- Translation invariance of `addDiam`. -/
theorem addDiam_image_add_const (A : Finset ℤ) (c : ℤ) :
    addDiam (A.image (· + c)) = addDiam A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have hAc : (A.image (· + c)).Nonempty := hA.image _
    have hmono : Monotone (fun x : ℤ ↦ x + c) := fun x y (h : x ≤ y) ↦ by dsimp only; omega
    have hmax : (A.image (· + c)).max' hAc = A.max' hA + c :=
      (hmono.map_finset_max' hA).symm
    have hmin : (A.image (· + c)).min' hAc = A.min' hA + c :=
      (hmono.map_finset_min' hA).symm
    zify
    rw [coe_addDiam hAc, coe_addDiam hA, hmax, hmin]
    ring

/-- Negation invariance of `addDiam`. -/
theorem addDiam_image_neg (A : Finset ℤ) : addDiam (A.image (-·)) = addDiam A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have hAn : (A.image (-·)).Nonempty := hA.image _
    have hmax : (A.image (-·)).max' hAn = -A.min' hA := by
      apply le_antisymm
      · refine max'_le _ _ _ fun y hy ↦ ?_
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        exact neg_le_neg (min'_le A x hx)
      · exact le_max' _ _ (mem_image.mpr ⟨_, min'_mem A hA, rfl⟩)
    have hmin : (A.image (-·)).min' hAn = -A.max' hA := by
      apply le_antisymm
      · exact min'_le _ _ (mem_image.mpr ⟨_, max'_mem A hA, rfl⟩)
      · refine le_min' _ _ _ fun y hy ↦ ?_
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        exact neg_le_neg (le_max' A x hx)
    zify
    rw [coe_addDiam hAn, coe_addDiam hA, hmax, hmin]
    ring

/-- Translating any nonempty `A : Finset ℤ` by `-A.min' hA` produces `B ⊆ [0, addDiam B]`
preserving cardinality, diameter, and every `γ`-Golomb property. -/
theorem exists_min_zero_translate {A : Finset ℤ} (hA : A.Nonempty) :
    ∃ B : Finset ℤ, ∃ hB : B.Nonempty, #B = #A ∧ addDiam B = addDiam A ∧
      B.min' hB = 0 ∧ B.max' hB = (addDiam B : ℤ) ∧
      (∀ b ∈ B, 0 ≤ b ∧ b ≤ (addDiam B : ℤ)) ∧
      (∀ γ : ℕ, IsAddGolomb γ (A : Set ℤ) → IsAddGolomb γ (B : Set ℤ)) := by
  let c : ℤ := -A.min' hA
  let B : Finset ℤ := A.image (· + c)
  have hB : B.Nonempty := hA.image _
  have hinj : Function.Injective (fun x : ℤ ↦ x + c) := fun _ _ h ↦ add_right_cancel h
  have hmono : Monotone (fun x : ℤ ↦ x + c) := fun x y (h : x ≤ y) ↦ by dsimp only; omega
  have hmin : B.min' hB = 0 := by
    dsimp [B, c]
    rw [← hmono.map_finset_min' hA]
    omega
  have hmax : B.max' hB = (addDiam B : ℤ) := by
    rw [coe_addDiam hB, hmin, sub_zero]
  refine ⟨B, hB, card_image_of_injective A hinj, addDiam_image_add_const A c, hmin, hmax, ?_, ?_⟩
  · intro b hb
    exact ⟨hmin ▸ min'_le B b hb, hmax ▸ le_max' B b hb⟩
  · intro γ hG
    have hcoe : (B : Set ℤ) = c +ᵥ (A : Set ℤ) := by
      ext x
      simp only [B, Finset.coe_image, Finset.mem_coe, Set.mem_image, Set.mem_vadd_set,
        vadd_eq_add, c]
      constructor <;> rintro ⟨y, hy, hyx⟩ <;> exact ⟨y, hy, by omega⟩
    rw [hcoe]
    exact hG.vadd_set c

/-- Monotonicity of `addDiam` under inclusion of nonempty finite sets. -/
theorem addDiam_le_of_subset {A B : Finset ℤ} (hAB : A ⊆ B) (hA : A.Nonempty) :
    addDiam A ≤ addDiam B := by
  have hB : B.Nonempty := hA.mono hAB
  zify
  rw [coe_addDiam hA, coe_addDiam hB]
  exact sub_le_sub (le_max' B _ (hAB (max'_mem A hA))) (min'_le B _ (hAB (min'_mem A hA)))

end Diameter

section OrderEmbedding

open Finset

/-- The initial element `A.orderEmbOfFin rfl ⟨0, hA.card_pos⟩` equals `A.min' hA`. -/
theorem orderEmbOfFin_zero_eq_min' {A : Finset ℤ} (hA : A.Nonempty) :
    A.orderEmbOfFin rfl ⟨0, hA.card_pos⟩ = A.min' hA := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ : ∃ j : Fin #A, A.orderEmbOfFin rfl j = A.min' hA := by
      have hmem : A.min' hA ∈ Set.range (A.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact min'_mem A hA
      exact hmem
    rw [← hj]
    exact (A.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
  · exact min'_le A _ (orderEmbOfFin_mem A rfl ⟨0, hA.card_pos⟩)

/-- The final element `A.orderEmbOfFin rfl ⟨#A - 1, _⟩` equals `A.max' hA`. -/
theorem orderEmbOfFin_last_eq_max' {A : Finset ℤ} (hA : A.Nonempty) :
    A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA.card_pos zero_lt_one⟩ = A.max' hA := by
  apply le_antisymm
  · exact le_max' A _ (orderEmbOfFin_mem A rfl _)
  · obtain ⟨j, hj⟩ : ∃ j : Fin #A, A.orderEmbOfFin rfl j = A.max' hA := by
      have hmem : A.max' hA ∈ Set.range (A.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact max'_mem A hA
      exact hmem
    rw [← hj]
    refine (A.orderEmbOfFin rfl).monotone ?_
    change j.1 ≤ #A - 1
    omega

/-- Prefix cardinality: `#{a ∈ A | a ≤ A.orderEmbOfFin rfl i} = i.1 + 1`. -/
theorem card_filter_le_orderEmbOfFin (A : Finset ℤ) (i : Fin #A) :
    #{a ∈ A | a ≤ A.orderEmbOfFin rfl i} = i.1 + 1 := by
  have heq : (Finset.univ.filter fun j : Fin #A ↦ j ≤ i).image (A.orderEmbOfFin rfl) =
      A.filter fun a ↦ a ≤ A.orderEmbOfFin rfl i := by
    ext a
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem A rfl j, (A.orderEmbOfFin rfl).monotone hj⟩
    · rintro ⟨ha, hle⟩
      have hmem : a ∈ Set.range (A.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact ha
      rcases hmem with ⟨j, rfl⟩
      exact ⟨j, (A.orderEmbOfFin rfl).le_iff_le.mp hle, rfl⟩
  rw [← heq, card_image_of_injective _ (A.orderEmbOfFin rfl).injective]
  have hfin : (Finset.univ.filter fun j : Fin #A ↦ j ≤ i) =
      (Finset.range (i.1 + 1)).attach.map
        ⟨fun n ↦ ⟨n.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp n.2) i.2⟩,
         fun x y h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext ⟨j, hj⟩
    rw [mem_filter, mem_map]
    refine ⟨fun hji ↦ ⟨⟨j, mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp hji.2))⟩,
      mem_attach _ _, Fin.ext rfl⟩, ?_⟩
    rintro ⟨⟨n, hn⟩, -, hnj⟩
    have heq' : n = j := congrArg Fin.val hnj
    subst heq'
    exact ⟨mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ (mem_range.mp hn))⟩
  rw [hfin, card_map, card_attach, card_range]

/-- Suffix cardinality: `#{a ∈ A | A.orderEmbOfFin rfl i ≤ a} = #A - i.1`. -/
theorem card_filter_orderEmbOfFin_le (A : Finset ℤ) (i : Fin #A) :
    #{a ∈ A | A.orderEmbOfFin rfl i ≤ a} = #A - i.1 := by
  have hdisj : Disjoint (A.filter fun a ↦ a < A.orderEmbOfFin rfl i)
      (A.filter fun a ↦ A.orderEmbOfFin rfl i ≤ a) := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  have hunion : (A.filter fun a ↦ a < A.orderEmbOfFin rfl i) ∪
      (A.filter fun a ↦ A.orderEmbOfFin rfl i ≤ a) = A := by
    ext a; simp only [mem_union, mem_filter]; constructor
    · rintro (h | h) <;> exact h.1
    · intro ha; rcases lt_or_ge a (A.orderEmbOfFin rfl i) with h | h <;>
        [exact Or.inl ⟨ha, h⟩; exact Or.inr ⟨ha, h⟩]
  have hlt_eq : #{a ∈ A | a < A.orderEmbOfFin rfl i} = i.1 := by
    have hsplit : (A.filter fun a ↦ a ≤ A.orderEmbOfFin rfl i) =
        insert (A.orderEmbOfFin rfl i) (A.filter fun a ↦ a < A.orderEmbOfFin rfl i) := by
      ext a
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨ha, hle⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨ha, hlt⟩
      · rintro (rfl | ⟨ha, hlt⟩)
        · exact ⟨orderEmbOfFin_mem A rfl i, le_rfl⟩
        · exact ⟨ha, hlt.le⟩
    have hnot : A.orderEmbOfFin rfl i ∉ A.filter fun a ↦ a < A.orderEmbOfFin rfl i := by
      simp [mem_filter]
    have hc := card_filter_le_orderEmbOfFin A i
    rw [hsplit, card_insert_of_notMem hnot] at hc
    omega
  have htot := card_union_of_disjoint hdisj
  rw [hunion, hlt_eq] at htot
  omega

end OrderEmbedding

end Papers.arxiv_2610_36207
