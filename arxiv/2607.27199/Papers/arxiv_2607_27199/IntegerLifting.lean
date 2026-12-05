module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haowei Lin, Shanda Li, "Settling the
   Optimal Exponent Relating Sumsets and Difference Sets", arXiv:2607.27199,
   https://arxiv.org/abs/2607.27199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Lifting Modular Sumset and Difference-Set Bounds to the Integers

This module formalizes the two-block integer lifting construction and cardinality inequalities
relating the integer sumset and difference set of `A = R + q * {0, 1}` to the corresponding
modular sumset and difference set modulo `q` for `R ⊆ {0, 1, ..., q - 1}`.

## Main declarations

- `Additive.SumDiff.doubleBlock`: the two-block integer set `R + q * {0, 1}`.
- `Additive.SumDiff.doubleBlock_def`: definitional unfolding of `doubleBlock`.
- `Additive.SumDiff.doubleBlock_eq_union`: union decomposition `R ∪ (R + q)` of `doubleBlock`.
- `Additive.SumDiff.mem_doubleBlock`, `Additive.SumDiff.doubleBlock_empty`: membership and
  empty-set API for `doubleBlock`.
- `Additive.SumDiff.card_doubleBlock`: exact size `#(doubleBlock q R) = 2 * #R` when
  `R ⊆ {0, 1, ..., q - 1}`.
- `Additive.SumDiff.three_mul_card_zmod_add_le_card_add`: sumset lifting lower bound
  `3 * #((R + R).image ((↑) : ℤ → ZMod q)) ≤ #(doubleBlock q R + doubleBlock q R)`.
- `Additive.SumDiff.card_sub_le_four_mul_card_zmod_sub`: difference-set lifting upper bound
  `#(doubleBlock q R - doubleBlock q R) ≤ 4 * #((R - R).image ((↑) : ℤ → ZMod q))`.

## Source correspondence

- `main.tex`, Section 2.4 (`eq:A-definition`, `eq:A-size`, lines
  456–463): `Additive.SumDiff.doubleBlock`, `Additive.SumDiff.doubleBlock_eq_union`,
  `Additive.SumDiff.card_doubleBlock`.
- `main.tex`, Section 2.5 (`lem:lifting`, lines 504–528):
  `Additive.SumDiff.three_mul_card_zmod_add_le_card_add`,
  `Additive.SumDiff.card_sub_le_four_mul_card_zmod_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Additive.SumDiff

/-- Given a modulus `q : ℕ` and a finite integer set `R`, `doubleBlock q R` is the two-block
sumset `R + q * {0, 1}`. -/
def doubleBlock (q : ℕ) (R : Finset ℤ) : Finset ℤ :=
  R + (({0, 1} : Finset ℤ).image ((q : ℤ) * ·))

/-- Definitional unfolding of `doubleBlock`. -/
theorem doubleBlock_def (q : ℕ) (R : Finset ℤ) :
    doubleBlock q R = R + (({0, 1} : Finset ℤ).image ((q : ℤ) * ·)) :=
  rfl

/-- `doubleBlock q R` equals the union of `R` and its translate `R + q`. -/
theorem doubleBlock_eq_union (q : ℕ) (R : Finset ℤ) :
    doubleBlock q R = R ∪ R.image (· + (q : ℤ)) := by
  ext x
  simp only [doubleBlock, mem_add, mem_image, mem_insert, mem_singleton, mem_union]
  constructor
  · rintro ⟨r, hr, b, ⟨k, hk, rfl⟩, rfl⟩
    rcases hk with rfl | rfl
    · left
      simpa using hr
    · right
      exact ⟨r, hr, by simp⟩
  · rintro (hx | ⟨r, hr, rfl⟩)
    · exact ⟨x, hx, 0, ⟨0, Or.inl rfl, mul_zero _⟩, add_zero x⟩
    · exact ⟨r, hr, (q : ℤ), ⟨1, Or.inr rfl, mul_one _⟩, rfl⟩

/-- Membership characterization for `doubleBlock q R`. -/
@[simp]
theorem mem_doubleBlock (q : ℕ) (R : Finset ℤ) (x : ℤ) :
    x ∈ doubleBlock q R ↔ x ∈ R ∨ ∃ r ∈ R, r + (q : ℤ) = x := by
  rw [doubleBlock_eq_union, mem_union, mem_image]

/-- The double block of the empty set is empty. -/
@[simp]
theorem doubleBlock_empty (q : ℕ) : doubleBlock q ∅ = ∅ := by
  rw [doubleBlock_eq_union, image_empty, union_empty]

/-- For `R ⊆ {0, 1, ..., q - 1}`, the two shifted copies in `doubleBlock q R` are disjoint and
`#(doubleBlock q R) = 2 * #R`. -/
theorem card_doubleBlock (q : ℕ) (R : Finset ℤ) (hR : ∀ r ∈ R, 0 ≤ r ∧ r < (q : ℤ)) :
    #(doubleBlock q R) = 2 * #R := by
  rw [doubleBlock_eq_union]
  have hdisj : Disjoint R (R.image (· + (q : ℤ))) := by
    rw [disjoint_left]
    intro x hxR hxImg
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hxImg
    have hx_bd := hR (r + (q : ℤ)) hxR
    have hr_bd := hR r hr
    omega
  rw [card_union_of_disjoint hdisj, card_image_of_injective R (add_left_injective (q : ℤ)),
    two_mul]

private lemma eq_empty_of_forall_lt_zero {R : Finset ℤ}
    (hR : ∀ r ∈ R, 0 ≤ r ∧ r < (0 : ℤ)) : R = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro r hr
  have hr_bd := hR r hr
  omega

/-- Lifting modular sumset counts to integers: for `R ⊆ {0, 1, ..., q - 1}`, the integer
sumset of `doubleBlock q R` has cardinality at least three times that of `(R + R) mod q`. -/
theorem three_mul_card_zmod_add_le_card_add (q : ℕ) (R : Finset ℤ)
    (hR : ∀ r ∈ R, 0 ≤ r ∧ r < (q : ℤ)) :
    3 * #((R + R).image ((↑) : ℤ → ZMod q)) ≤ #(doubleBlock q R + doubleBlock q R) := by
  classical
  set S : Finset (ZMod q) := (R + R).image ((↑) : ℤ → ZMod q)
  by_cases hq : q = 0
  · subst hq
    have hR_empty : R = ∅ := eq_empty_of_forall_lt_zero (by simpa using hR)
    simp [S, hR_empty]
  · have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hq)
    let rep : ZMod q → ℤ := fun c ↦
      if hc : c ∈ S then (mem_image.mp hc).choose else 0
    let K : Finset ℤ := {0, 1, 2}
    let f : ℤ × ZMod q → ℤ := fun p ↦ rep p.2 + p.1 * (q : ℤ)
    have hcard_K : #K = 3 := by decide
    have hmaps : ∀ p ∈ K ×ˢ S, f p ∈ doubleBlock q R + doubleBlock q R := by
      intro p hp
      obtain ⟨hpK, hpS⟩ := mem_product.mp hp
      have hrep_mem : rep p.2 ∈ R + R := by
        simpa [rep, hpS] using (mem_image.mp hpS).choose_spec.1
      obtain ⟨r₁, hr₁, r₂, hr₂, hr_eq⟩ := mem_add.mp hrep_mem
      have hmem₁ : r₁ ∈ doubleBlock q R := (mem_doubleBlock q R r₁).mpr (Or.inl hr₁)
      have hmem₂ : r₂ ∈ doubleBlock q R := (mem_doubleBlock q R r₂).mpr (Or.inl hr₂)
      have hmem₁q : r₁ + (q : ℤ) ∈ doubleBlock q R :=
        (mem_doubleBlock q R (r₁ + (q : ℤ))).mpr (Or.inr ⟨r₁, hr₁, rfl⟩)
      have hmem₂q : r₂ + (q : ℤ) ∈ doubleBlock q R :=
        (mem_doubleBlock q R (r₂ + (q : ℤ))).mpr (Or.inr ⟨r₂, hr₂, rfl⟩)
      simp only [K, mem_insert, mem_singleton] at hpK
      rcases hpK with h0 | h1 | h2
      · have hfp : f p = r₁ + r₂ := by simp [f, h0, hr_eq]
        rw [hfp]
        exact add_mem_add hmem₁ hmem₂
      · have hfp : f p = r₁ + (r₂ + (q : ℤ)) := by
          simp only [f, h1, one_mul]
          omega
        rw [hfp]
        exact add_mem_add hmem₁ hmem₂q
      · have hfp : f p = (r₁ + (q : ℤ)) + (r₂ + (q : ℤ)) := by
          simp only [f, h2]
          omega
        rw [hfp]
        exact add_mem_add hmem₁q hmem₂q
    have hinj : Set.InjOn f ↑(K ×ˢ S) := by
      intro p₁ hp₁ p₂ hp₂ hfeq
      rw [mem_coe, mem_product] at hp₁ hp₂
      have hrep₁ : (rep p₁.2 : ZMod q) = p₁.2 := by
        simpa [rep, hp₁.2] using (mem_image.mp hp₁.2).choose_spec.2
      have hrep₂ : (rep p₂.2 : ZMod q) = p₂.2 := by
        simpa [rep, hp₂.2] using (mem_image.mp hp₂.2).choose_spec.2
      have hcast : ((f p₁ : ℤ) : ZMod q) = ((f p₂ : ℤ) : ZMod q) :=
        congrArg ((↑) : ℤ → ZMod q) hfeq
      have hc_eq : p₁.2 = p₂.2 := by
        simpa [f, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
          mul_zero, add_zero, hrep₁, hrep₂] using hcast
      have hmul : p₁.1 * (q : ℤ) = p₂.1 * (q : ℤ) := by
        dsimp [f] at hfeq
        rw [hc_eq] at hfeq
        omega
      have hk_eq : p₁.1 = p₂.1 := mul_right_cancel₀ hq_pos.ne' hmul
      exact Prod.ext hk_eq hc_eq
    calc
      3 * #S = #(K ×ˢ S) := by rw [card_product, hcard_K]
      _ ≤ #(doubleBlock q R + doubleBlock q R) := card_le_card_of_injOn f hmaps hinj

private lemma exists_shift_of_mem_doubleBlock {q : ℕ} {R : Finset ℤ} {a : ℤ}
    (ha : a ∈ doubleBlock q R) :
    ∃ r ∈ R, ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ a = r + b * (q : ℤ) := by
  rcases (mem_doubleBlock q R a).mp ha with hr | ⟨r, hr, rfl⟩
  · exact ⟨a, hr, 0, Or.inl rfl, by omega⟩
  · exact ⟨r, hr, 1, Or.inr rfl, by omega⟩

/-- Lifting modular difference-set counts to integers: for `R ⊆ {0, 1, ..., q - 1}`, the
integer difference set of `doubleBlock q R` has cardinality at most four times that of
`(R - R) mod q`. -/
theorem card_sub_le_four_mul_card_zmod_sub (q : ℕ) (R : Finset ℤ)
    (hR : ∀ r ∈ R, 0 ≤ r ∧ r < (q : ℤ)) :
    #(doubleBlock q R - doubleBlock q R) ≤ 4 * #((R - R).image ((↑) : ℤ → ZMod q)) := by
  classical
  set T : Finset (ZMod q) := (R - R).image ((↑) : ℤ → ZMod q)
  by_cases hq : q = 0
  · subst hq
    have hR_empty : R = ∅ := eq_empty_of_forall_lt_zero (by simpa using hR)
    simp [hR_empty]
  · have hq_ne : NeZero q := ⟨hq⟩
    have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hq)
    let M : Finset ℤ := {-2, -1, 0, 1}
    let g : ℤ × ZMod q → ℤ := fun p ↦ (p.2.val : ℤ) + p.1 * (q : ℤ)
    have hcard_M : #M = 4 := by decide
    have hsub : doubleBlock q R - doubleBlock q R ⊆ (M ×ˢ T).image g := by
      intro x hx
      obtain ⟨a₁, ha₁, a₂, ha₂, hx_eq⟩ := mem_sub.mp hx
      obtain ⟨r₁, hr₁, b₁, hb₁, rfl⟩ := exists_shift_of_mem_doubleBlock ha₁
      obtain ⟨r₂, hr₂, b₂, hb₂, rfl⟩ := exists_shift_of_mem_doubleBlock ha₂
      have hd_mem : ((x : ℤ) : ZMod q) ∈ T := by
        refine mem_image.mpr ⟨r₁ - r₂, sub_mem_sub hr₁ hr₂, ?_⟩
        rw [← hx_eq]
        simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_self, mul_zero, add_zero]
      obtain ⟨m, hm⟩ := (ZMod.intCast_eq_iff q x ((x : ℤ) : ZMod q)).mp rfl
      have hval_nonneg : (0 : ℤ) ≤ (((x : ℤ) : ZMod q).val : ℤ) := Int.natCast_nonneg _
      have hval_lt : (((x : ℤ) : ZMod q).val : ℤ) < (q : ℤ) :=
        Int.ofNat_lt.mpr (ZMod.val_lt _)
      have hr₁_bd := hR r₁ hr₁
      have hr₂_bd := hR r₂ hr₂
      have hx_lb : -2 * (q : ℤ) < x := by
        rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> omega
      have hx_ub : x < 2 * (q : ℤ) := by
        rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> omega
      have hm_lb : -3 * (q : ℤ) < (q : ℤ) * m := by omega
      have hm_ub : (q : ℤ) * m < 2 * (q : ℤ) := by omega
      have hm_gt : -3 < m := by
        have hlt : (q : ℤ) * (-3) < (q : ℤ) * m := by
          rw [mul_comm (q : ℤ) (-3)]
          exact hm_lb
        exact lt_of_mul_lt_mul_left hlt hq_pos.le
      have hm_lt : m < 2 := by
        have hlt : (q : ℤ) * m < (q : ℤ) * 2 := by
          rw [mul_comm (q : ℤ) 2]
          exact hm_ub
        exact lt_of_mul_lt_mul_left hlt hq_pos.le
      have hm_mem : m ∈ M := by
        simp only [M, mem_insert, mem_singleton]
        omega
      refine mem_image.mpr ⟨(m, ((x : ℤ) : ZMod q)), mem_product.mpr ⟨hm_mem, hd_mem⟩, ?_⟩
      dsimp [g]
      rw [mul_comm m (q : ℤ), ← hm]
    calc
      #(doubleBlock q R - doubleBlock q R) ≤ #((M ×ˢ T).image g) := card_le_card hsub
      _ ≤ #(M ×ˢ T) := card_image_le
      _ = 4 * #T := by rw [card_product, hcard_M]

end Additive.SumDiff
