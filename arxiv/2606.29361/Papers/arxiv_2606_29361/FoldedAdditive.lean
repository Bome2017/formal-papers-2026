module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "A sharp 5/8 bound for an
   Erdős–Sós pairwise-sums problem", arXiv:2606.29361, https://arxiv.org/abs/2606.29361.
   Original paper copyright (c) 2026 Ricky Cipollini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2606_29361.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# The Folded Additive Lemma

This module formalizes Section 2 ("The folded additive lemma", Lemma `lem:folded`) of Ricky
Cipollini's paper (`arXiv:2606.29361`), proving that every folded-sum-free subset
`B ⊆ [1, m - 1]` satisfies `4 * |B| ≤ 4 * |C(B)| + m + 8`, or equivalently
`|B| - |C(B)| ≤ m / 4 + 2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_29361.card_four_union_bound`: the four-set inclusion-exclusion union bound
  `∑ |Tᵢ| ≤ |⋃ Tᵢ| + ∑_{i < j} |Tᵢ ∩ Tⱼ|`.
* `Papers.arxiv_2606_29361.four_mul_card_le_add_four_mul_foldedCollisions`: the integer form
  `4 * B.card ≤ 4 * (foldedCollisions m B).card + m + 8` of the folded additive lemma.
* `Papers.arxiv_2606_29361.card_sub_card_foldedCollisions_le`: the real-valued inequality
  `|B| - |C(B)| ≤ m / 4 + 2` (`lem:folded`).
* `Papers.arxiv_2606_29361.isFoldedSumFree_benchmark_thirteen` and
  `Papers.arxiv_2606_29361.isFoldedSumFree_collision_benchmark`: concrete sanity checks
  verifying `IsFoldedSumFree` and `foldedCollisions` on non-trivial examples.

## Source correspondence

* Section 2 (`Erdos865.tex`, lines 82–239, Lemma `\label{lem:folded}`):
  `card_four_union_bound`, `four_mul_card_le_add_four_mul_foldedCollisions`, and
  `card_sub_card_foldedCollisions_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29361

/-- Inclusion-exclusion union bound for four finite sets: the sum of their cardinalities is at
most the cardinality of their union plus the sum of the cardinalities of the six pairwise
intersections. -/
theorem card_four_union_bound {α : Type*} [DecidableEq α] (T₁ T₂ T₃ T₄ : Finset α) :
    T₁.card + T₂.card + T₃.card + T₄.card ≤
      (T₁ ∪ T₂ ∪ T₃ ∪ T₄).card +
        (T₁ ∩ T₂).card + (T₁ ∩ T₃).card + (T₁ ∩ T₄).card +
        (T₂ ∩ T₃).card + (T₂ ∩ T₄).card + (T₃ ∩ T₄).card := by
  have h12 := Finset.card_union_add_card_inter T₁ T₂
  have h123 := Finset.card_union_add_card_inter (T₁ ∪ T₂) T₃
  have h1234 := Finset.card_union_add_card_inter (T₁ ∪ T₂ ∪ T₃) T₄
  have hi3 : ((T₁ ∪ T₂) ∩ T₃).card ≤ (T₁ ∩ T₃).card + (T₂ ∩ T₃).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_le _ _
  have hi4 : ((T₁ ∪ T₂ ∪ T₃) ∩ T₄).card ≤
      (T₁ ∩ T₄).card + (T₂ ∩ T₄).card + (T₃ ∩ T₄).card := by
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right]
    have hstep1 := Finset.card_union_le (T₁ ∩ T₄ ∪ T₂ ∩ T₄) (T₃ ∩ T₄)
    have hstep2 := Finset.card_union_le (T₁ ∩ T₄) (T₂ ∩ T₄)
    omega
  omega

private lemma eq_or_eq_add_of_mod_eq {u r m : ℕ} (hu : u < 2 * m)
    (hmod : u % m = r) : u = r ∨ u = m + r := by
  by_cases hlt : u < m
  · left
    rw [Nat.mod_eq_of_lt hlt] at hmod
    exact hmod
  · right
    have hsub : u % m = u - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma mod_eq_mod_of_zmod_eq {m : ℕ} {a b : ℕ}
    (h : (a : ZMod m) = (b : ZMod m)) : a % m = b % m := by
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  exact hval

private lemma nat_eq_of_zmod_eq {m : ℕ} {a b : ℕ}
    (ha : a < m) (hb : b < m) (h : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hmod := mod_eq_mod_of_zmod_eq h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

private def foldedT1 (m : ℕ) (B : Finset ℕ) : Finset (ZMod m) :=
  B.image ((↑) : ℕ → ZMod m)

private def foldedT2 (m : ℕ) (B : Finset ℕ) : Finset (ZMod m) :=
  B.image (fun b : ℕ ↦ -(b : ZMod m))

private def foldedT3 (m : ℕ) (B : Finset ℕ) (α : ℕ) : Finset (ZMod m) :=
  (B.image (fun b : ℕ ↦ (b : ZMod m) - (α : ZMod m))).erase 0

private def foldedT4 (m : ℕ) (B : Finset ℕ) (β : ℕ) : Finset (ZMod m) :=
  (B.image (fun b : ℕ ↦ (β : ZMod m) - (b : ZMod m))).erase 0

private lemma foldedT1_def (m : ℕ) (B : Finset ℕ) :
    foldedT1 m B = B.image ((↑) : ℕ → ZMod m) := rfl

private lemma foldedT2_def (m : ℕ) (B : Finset ℕ) :
    foldedT2 m B = B.image (fun b : ℕ ↦ -(b : ZMod m)) := rfl

private lemma foldedT3_def (m : ℕ) (B : Finset ℕ) (α : ℕ) :
    foldedT3 m B α = (B.image (fun b : ℕ ↦ (b : ZMod m) - (α : ZMod m))).erase 0 := rfl

private lemma foldedT4_def (m : ℕ) (B : Finset ℕ) (β : ℕ) :
    foldedT4 m B β = (B.image (fun b : ℕ ↦ (β : ZMod m) - (b : ZMod m))).erase 0 := rfl

private lemma mem_foldedT1 {m : ℕ} {B : Finset ℕ} {z : ZMod m} :
    z ∈ foldedT1 m B ↔ ∃ b ∈ B, (b : ZMod m) = z := by
  rw [foldedT1_def, Finset.mem_image]

private lemma mem_foldedT2 {m : ℕ} {B : Finset ℕ} {z : ZMod m} :
    z ∈ foldedT2 m B ↔ ∃ b ∈ B, -(b : ZMod m) = z := by
  rw [foldedT2_def, Finset.mem_image]

private lemma mem_foldedT3 {m α : ℕ} {B : Finset ℕ} {z : ZMod m} :
    z ∈ foldedT3 m B α ↔ z ≠ 0 ∧ ∃ b ∈ B, (b : ZMod m) - (α : ZMod m) = z := by
  rw [foldedT3_def, Finset.mem_erase, Finset.mem_image]

private lemma mem_foldedT4 {m β : ℕ} {B : Finset ℕ} {z : ZMod m} :
    z ∈ foldedT4 m B β ↔ z ≠ 0 ∧ ∃ b ∈ B, (β : ZMod m) - (b : ZMod m) = z := by
  rw [foldedT4_def, Finset.mem_erase, Finset.mem_image]

private lemma card_foldedT1 {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) : (foldedT1 m B).card = B.card := by
  rw [foldedT1_def]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hxIcc := Finset.mem_Icc.mp (hB hx)
  have hyIcc := Finset.mem_Icc.mp (hB hy)
  exact nat_eq_of_zmod_eq (by omega) (by omega) hxy

private lemma card_foldedT2 {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) : (foldedT2 m B).card = B.card := by
  rw [foldedT2_def]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hxIcc := Finset.mem_Icc.mp (hB hx)
  have hyIcc := Finset.mem_Icc.mp (hB hy)
  exact nat_eq_of_zmod_eq (by omega) (by omega) (neg_inj.mp hxy)

private lemma card_foldedT3 {m α : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hα : α ∈ B) :
    (foldedT3 m B α).card = B.card - 1 := by
  rw [foldedT3_def]
  have hmem0 : (0 : ZMod m) ∈ B.image (fun b : ℕ ↦ (b : ZMod m) - (α : ZMod m)) :=
    Finset.mem_image.mpr ⟨α, hα, sub_self _⟩
  rw [Finset.card_erase_of_mem hmem0]
  congr 1
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hxIcc := Finset.mem_Icc.mp (hB hx)
  have hyIcc := Finset.mem_Icc.mp (hB hy)
  exact nat_eq_of_zmod_eq (by omega) (by omega) (sub_left_inj.mp hxy)

private lemma card_foldedT4 {m β : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hβ : β ∈ B) :
    (foldedT4 m B β).card = B.card - 1 := by
  rw [foldedT4_def]
  have hmem0 : (0 : ZMod m) ∈ B.image (fun b : ℕ ↦ (β : ZMod m) - (b : ZMod m)) :=
    Finset.mem_image.mpr ⟨β, hβ, sub_self _⟩
  rw [Finset.card_erase_of_mem hmem0]
  congr 1
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hxIcc := Finset.mem_Icc.mp (hB hx)
  have hyIcc := Finset.mem_Icc.mp (hB hy)
  exact nat_eq_of_zmod_eq (by omega) (by omega) (sub_right_inj.mp hxy)

private lemma zero_notMem_foldedT1 {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) : (0 : ZMod m) ∉ foldedT1 m B := by
  rw [mem_foldedT1]
  rintro ⟨b, hb, hb0⟩
  have hbIcc := Finset.mem_Icc.mp (hB hb)
  have hmod := mod_eq_mod_of_zmod_eq (a := b) (b := 0) (by simpa using hb0)
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hmod
  omega

private lemma zero_notMem_foldedT2 {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) : (0 : ZMod m) ∉ foldedT2 m B := by
  rw [mem_foldedT2]
  rintro ⟨b, hb, hb0⟩
  have hb1 : (b : ZMod m) = 0 := neg_eq_zero.mp hb0
  exact zero_notMem_foldedT1 hB (mem_foldedT1.mpr ⟨b, hb, hb1⟩)

private lemma card_foldedT1_inter_foldedT2_le {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hOK : IsFoldedSumFree m B) :
    (foldedT1 m B ∩ foldedT2 m B).card ≤ 1 ∧
      (m % 2 = 1 → (foldedT1 m B ∩ foldedT2 m B).card = 0) := by
  have hmem : ∀ z ∈ foldedT1 m B ∩ foldedT2 m B,
      ∃ x ∈ B, 2 * x = m ∧ z = (x : ZMod m) := by
    intro z hz
    rw [Finset.mem_inter, mem_foldedT1, mem_foldedT2] at hz
    rcases hz with ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyz⟩⟩
    have hxIcc := Finset.mem_Icc.mp (hB hx)
    have hyIcc := Finset.mem_Icc.mp (hB hy)
    have hadd0 : ((x + y : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by
      rw [Nat.cast_add, Nat.cast_zero]
      exact eq_neg_iff_add_eq_zero.mp hyz.symm
    have hmod := mod_eq_mod_of_zmod_eq hadd0
    rw [Nat.zero_mod] at hmod
    have hsum : x + y = m := by
      rcases eq_or_eq_add_of_mod_eq (by omega) hmod with h0 | hm
      · omega
      · omega
    by_cases hxy : x = y
    · exact ⟨x, hx, by omega, rfl⟩
    · exact False.elim (hOK.add_ne hx hy hxy hsum)
  constructor
  · have hsub : foldedT1 m B ∩ foldedT2 m B ⊆ {((m / 2 : ℕ) : ZMod m)} := by
      intro z hz
      rcases hmem z hz with ⟨x, -, h2x, rfl⟩
      rw [Finset.mem_singleton]
      have hx_eq : x = m / 2 := by omega
      rw [hx_eq]
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  · intro hodd
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rcases hmem z hz with ⟨x, -, h2x, -⟩
    omega

private lemma card_foldedT1_inter_foldedT3_le {m α : ℕ} {B : Finset ℕ}
    (hOK : IsFoldedSumFree m B) (hα : α ∈ B) :
    (foldedT1 m B ∩ foldedT3 m B α).card ≤ 1 := by
  have hsub : foldedT1 m B ∩ foldedT3 m B α ⊆ {(α : ZMod m)} := by
    intro z hz
    rw [Finset.mem_inter, mem_foldedT1, mem_foldedT3] at hz
    rcases hz with ⟨⟨x, hx, rfl⟩, -, ⟨b, hb, hbz⟩⟩
    have hadd : ((α + x : ℕ) : ZMod m) = (b : ZMod m) := by
      rw [Nat.cast_add, add_comm]
      exact (eq_sub_iff_add_eq.mp hbz.symm)
    have hmod := mod_eq_mod_of_zmod_eq hadd
    by_cases hxα : x = α
    · rw [Finset.mem_singleton, hxα]
    · exact False.elim (hOK.mod_ne hα hx (Ne.symm hxα) hb hmod)
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])

private lemma card_foldedT1_inter_foldedT4_le {m β : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hOK : IsFoldedSumFree m B) (hβ : β ∈ B) :
    (foldedT1 m B ∩ foldedT4 m B β).card ≤ 2 := by
  have hβIcc := Finset.mem_Icc.mp (hB hβ)
  have hsub : foldedT1 m B ∩ foldedT4 m B β ⊆
      {((β / 2 : ℕ) : ZMod m), (((m + β) / 2 : ℕ) : ZMod m)} := by
    intro z hz
    rw [Finset.mem_inter, mem_foldedT1, mem_foldedT4] at hz
    rcases hz with ⟨⟨x, hx, rfl⟩, -, ⟨b, hb, hbz⟩⟩
    have hxIcc := Finset.mem_Icc.mp (hB hx)
    have hadd : ((x + b : ℕ) : ZMod m) = (β : ZMod m) := by
      rw [Nat.cast_add]
      exact eq_sub_iff_add_eq.mp hbz.symm
    have hmod := mod_eq_mod_of_zmod_eq hadd
    by_cases hxb : x = b
    · have h2x : (2 * x) % m = β := by
        rw [Nat.two_mul]
        rw [← hxb] at hmod
        have hβm : β % m = β := Nat.mod_eq_of_lt (by omega)
        rw [hβm] at hmod
        exact hmod
      rcases eq_or_eq_add_of_mod_eq (by omega) h2x with h1 | h2
      · have hx1 : x = β / 2 := by omega
        rw [Finset.mem_insert, Finset.mem_singleton, hx1]
        left; rfl
      · have hx2 : x = (m + β) / 2 := by omega
        rw [Finset.mem_insert, Finset.mem_singleton, hx2]
        right; rfl
    · exact False.elim (hOK.mod_ne hx hb hxb hβ hmod)
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private lemma card_foldedT2_inter_foldedT3_le {m α : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hOK : IsFoldedSumFree m B) (hα : α ∈ B)
    (hmin₁ : ∀ x ∈ B, α ≤ x) :
    (foldedT2 m B ∩ foldedT3 m B α).card ≤ 1 := by
  have hαIcc := Finset.mem_Icc.mp (hB hα)
  have hsub : foldedT2 m B ∩ foldedT3 m B α ⊆ {-(((m + α) / 2 : ℕ) : ZMod m)} := by
    intro z hz
    rw [Finset.mem_inter, mem_foldedT2, mem_foldedT3] at hz
    rcases hz with ⟨⟨u, hu, rfl⟩, -, ⟨b, hb, hbz⟩⟩
    have huIcc := Finset.mem_Icc.mp (hB hu)
    have hadd : ((u + b : ℕ) : ZMod m) = (α : ZMod m) := by
      rw [Nat.cast_add]
      have h1 : (b : ZMod m) - (α : ZMod m) = -(u : ZMod m) := hbz
      have h2 : (b : ZMod m) = -(u : ZMod m) + (α : ZMod m) := sub_eq_iff_eq_add.mp h1
      calc
        (u : ZMod m) + (b : ZMod m)
            = (u : ZMod m) + (-(u : ZMod m) + (α : ZMod m)) := by rw [h2]
        _ = ((u : ZMod m) + -(u : ZMod m)) + (α : ZMod m) := by rw [add_assoc]
        _ = (α : ZMod m) := by rw [add_neg_cancel, zero_add]
    have hmod := mod_eq_mod_of_zmod_eq hadd
    by_cases hub : u = b
    · have h2u : (2 * u) % m = α := by
        rw [Nat.two_mul]
        rw [← hub] at hmod
        have hαm : α % m = α := Nat.mod_eq_of_lt (by omega)
        rw [hαm] at hmod
        exact hmod
      have hαu : α ≤ u := hmin₁ u hu
      rcases eq_or_eq_add_of_mod_eq (by omega) h2u with h1 | h2
      · omega
      · have hu_eq : u = (m + α) / 2 := by omega
        rw [Finset.mem_singleton, hu_eq]
    · exact False.elim (hOK.mod_ne hu hb hub hα hmod)
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])

private lemma card_foldedT2_inter_foldedT4_le {m β : ℕ} {B : Finset ℕ}
    (hOK : IsFoldedSumFree m B) (hβ : β ∈ B) :
    (foldedT2 m B ∩ foldedT4 m B β).card ≤ 1 := by
  have hsub : foldedT2 m B ∩ foldedT4 m B β ⊆ {-(β : ZMod m)} := by
    intro z hz
    rw [Finset.mem_inter, mem_foldedT2, mem_foldedT4] at hz
    rcases hz with ⟨⟨u, hu, rfl⟩, -, ⟨b, hb, hbz⟩⟩
    have hadd : ((u + β : ℕ) : ZMod m) = (b : ZMod m) := by
      rw [Nat.cast_add]
      have h1 : (β : ZMod m) - (b : ZMod m) = -(u : ZMod m) := hbz
      have h2 : (β : ZMod m) = -(u : ZMod m) + (b : ZMod m) := sub_eq_iff_eq_add.mp h1
      calc
        (u : ZMod m) + (β : ZMod m)
            = (u : ZMod m) + (-(u : ZMod m) + (b : ZMod m)) := by rw [h2]
        _ = ((u : ZMod m) + -(u : ZMod m)) + (b : ZMod m) := by rw [add_assoc]
        _ = (b : ZMod m) := by rw [add_neg_cancel, zero_add]
    have hmod := mod_eq_mod_of_zmod_eq hadd
    by_cases huβ : u = β
    · rw [Finset.mem_singleton, huβ]
    · exact False.elim (hOK.mod_ne hu hβ huβ hb hmod)
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])

private lemma card_foldedT3_inter_foldedT4_le {m α β : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hα : α ∈ B) (hβ : β ∈ B) (hαβ : α < β)
    (hmin₁ : ∀ x ∈ B, α ≤ x) (hmin₂ : ∀ x ∈ B, x ≠ α → β ≤ x)
    (hsum_lt : α + β < m) (hnotC : α + β ∉ foldedCollisions m B) :
    (foldedT3 m B α ∩ foldedT4 m B β).card ≤ 2 := by
  have hsub : foldedT3 m B α ∩ foldedT4 m B β ⊆
      {(β : ZMod m) - (α : ZMod m),
        (((m + α + β) / 2 : ℕ) : ZMod m) - (α : ZMod m)} := by
    intro z hz
    rw [Finset.mem_inter, mem_foldedT3, mem_foldedT4] at hz
    rcases hz with ⟨⟨hz3_ne, b, hb, rfl⟩, ⟨-, b', hb', hbz'⟩⟩
    have hbIcc := Finset.mem_Icc.mp (hB hb)
    have hb'Icc := Finset.mem_Icc.mp (hB hb')
    have hαIcc := Finset.mem_Icc.mp (hB hα)
    have hβIcc := Finset.mem_Icc.mp (hB hβ)
    have hbα : b ≠ α := by
      intro heq
      apply hz3_ne
      rw [heq, sub_self]
    have hb'β : b' ≠ β := by
      intro heq
      apply hz3_ne
      rw [← hbz', heq, sub_self]
    have hadd : ((b + b' : ℕ) : ZMod m) = ((α + β : ℕ) : ZMod m) := by
      rw [Nat.cast_add, Nat.cast_add]
      have h1 : (b : ZMod m) + (b' : ZMod m) = (β : ZMod m) + (α : ZMod m) :=
        sub_eq_sub_iff_add_eq_add.mp hbz'.symm
      rw [h1, add_comm]
    have hmod := mod_eq_mod_of_zmod_eq hadd
    rw [Nat.mod_eq_of_lt hsum_lt] at hmod
    rcases eq_or_eq_add_of_mod_eq (by omega) hmod with hsum1 | hsum2
    · have hb_ge : β ≤ b := hmin₂ b hb hbα
      have hb'_ge : α ≤ b' := hmin₁ b' hb'
      have hb_eq : b = β := by omega
      rw [Finset.mem_insert, Finset.mem_singleton, hb_eq]
      left; rfl
    · have hbb' : b = b' := by
        by_contra hne
        have hlow : α + β ∈ foldedLowSums m B :=
          mem_foldedLowSums.mpr ⟨α, hα, β, hβ, ne_of_lt hαβ, hsum_lt, rfl⟩
        have hhigh : α + β ∈ foldedHighSums m B :=
          mem_foldedHighSums.mpr ⟨b, hb, b', hb', hne, by omega, by omega⟩
        exact hnotC (mem_foldedCollisions.mpr ⟨hlow, hhigh⟩)
      have hb_eq : b = (m + α + β) / 2 := by omega
      rw [Finset.mem_insert, Finset.mem_singleton, hb_eq]
      right; rfl
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma case2_card_bound {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hOK : IsFoldedSumFree m B) (hcard : 2 ≤ B.card)
    {α β : ℕ} (hα : α ∈ B) (hβ : β ∈ B) (hαβ : α < β)
    (hmin₁ : ∀ x ∈ B, α ≤ x) (hmin₂ : ∀ x ∈ B, x ≠ α → β ≤ x)
    (hsum_lt : α + β < m) (hnotC : α + β ∉ foldedCollisions m B) :
    4 * B.card ≤ m + 8 := by
  have hm_ge : 3 ≤ m := by
    have hle : B.card ≤ (Finset.Icc 1 (m - 1)).card := Finset.card_le_card hB
    rw [Nat.card_Icc] at hle
    omega
  have hm_ne : NeZero m := ⟨by omega⟩
  have h1 := card_foldedT1 hB
  have h2 := card_foldedT2 hB
  have h3 := card_foldedT3 hB hα
  have h4 := card_foldedT4 hB hβ
  have hunion_sub : foldedT1 m B ∪ foldedT2 m B ∪ foldedT3 m B α ∪ foldedT4 m B β ⊆
      Finset.univ.erase (0 : ZMod m) := by
    intro z hz
    rw [Finset.mem_erase]
    refine ⟨fun hz0 ↦ ?_, Finset.mem_univ _⟩
    rw [hz0] at hz
    simp only [Finset.mem_union] at hz
    rcases hz with ((hz1 | hz2) | hz3) | hz4
    · exact zero_notMem_foldedT1 hB hz1
    · exact zero_notMem_foldedT2 hB hz2
    · exact (mem_foldedT3.mp hz3).1 rfl
    · exact (mem_foldedT4.mp hz4).1 rfl
  have hunion_card :
      (foldedT1 m B ∪ foldedT2 m B ∪ foldedT3 m B α ∪ foldedT4 m B β).card ≤ m - 1 := by
    have hle := Finset.card_le_card hunion_sub
    have hcard_erase : (Finset.univ.erase (0 : ZMod m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hi12 := card_foldedT1_inter_foldedT2_le hB hOK
  have hi13 := card_foldedT1_inter_foldedT3_le hOK hα
  have hi14 := card_foldedT1_inter_foldedT4_le hB hOK hβ
  have hi23 := card_foldedT2_inter_foldedT3_le hB hOK hα hmin₁
  have hi24 := card_foldedT2_inter_foldedT4_le hOK hβ
  have hi34 := card_foldedT3_inter_foldedT4_le hB hα hβ hαβ hmin₁ hmin₂ hsum_lt hnotC
  have hbound := card_four_union_bound (foldedT1 m B) (foldedT2 m B)
    (foldedT3 m B α) (foldedT4 m B β)
  by_cases hodd : m % 2 = 1
  · have hi12_zero := hi12.2 hodd
    omega
  · have hi12_one := hi12.1
    omega

private lemma folded_step_of_small_sum {m : ℕ} {B : Finset ℕ}
    (ih : ∀ B' : Finset ℕ, B'.card < B.card → B' ⊆ Finset.Icc 1 (m - 1) →
      IsFoldedSumFree m B' → 4 * B'.card ≤ 4 * (foldedCollisions m B').card + m + 8)
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hOK : IsFoldedSumFree m B) (hcard : 2 ≤ B.card)
    {α β : ℕ} (hα : α ∈ B) (hβ : β ∈ B) (hαβ : α < β)
    (hmin₁ : ∀ x ∈ B, α ≤ x) (hmin₂ : ∀ x ∈ B, x ≠ α → β ≤ x) (hsum_lt : α + β < m) :
    4 * B.card ≤ 4 * (foldedCollisions m B).card + m + 8 := by
  by_cases hcol : α + β ∈ foldedCollisions m B
  · let B' := B.erase α
    have hB'sub : B' ⊆ B := Finset.erase_subset α B
    have hB'Icc : B' ⊆ Finset.Icc 1 (m - 1) := hB'sub.trans hB
    have hOK' : IsFoldedSumFree m B' := hOK.mono hB'sub
    have hB'card : B'.card + 1 = B.card := Finset.card_erase_add_one hα
    have hIH := ih B' (by omega) hB'Icc hOK'
    have hnotC' : α + β ∉ foldedCollisions m B' := by
      intro hmem
      have hlow := (mem_foldedCollisions.mp hmem).1
      rcases mem_foldedLowSums.mp hlow with ⟨x, hx, y, hy, -, -, hsum⟩
      have hxB : x ∈ B := Finset.mem_of_mem_erase hx
      have hyB : y ∈ B := Finset.mem_of_mem_erase hy
      have hxne : x ≠ α := Finset.ne_of_mem_erase hx
      have hyne : y ≠ α := Finset.ne_of_mem_erase hy
      have hx_ge : β ≤ x := hmin₂ x hxB hxne
      have hy_ge : β ≤ y := hmin₂ y hyB hyne
      omega
    have hCsub : insert (α + β) (foldedCollisions m B') ⊆ foldedCollisions m B := by
      intro r hr
      rw [Finset.mem_insert] at hr
      rcases hr with rfl | hr'
      · exact hcol
      · exact foldedCollisions_mono hB'sub hr'
    have hCcard : (foldedCollisions m B').card + 1 ≤ (foldedCollisions m B).card := by
      calc
        (foldedCollisions m B').card + 1
            = (insert (α + β) (foldedCollisions m B')).card :=
          (Finset.card_insert_of_notMem hnotC').symm
        _ ≤ (foldedCollisions m B).card := Finset.card_le_card hCsub
    omega
  · have hbound :=
      case2_card_bound hB hOK hcard hα hβ hαβ hmin₁ hmin₂ hsum_lt hcol
    omega

/-- Integer form of the folded additive lemma: every folded-sum-free subset `B ⊆ [1, m - 1]`
satisfies `4 * |B| ≤ 4 * |C(B)| + m + 8`. -/
theorem four_mul_card_le_add_four_mul_foldedCollisions {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hOK : IsFoldedSumFree m B) :
    4 * B.card ≤ 4 * (foldedCollisions m B).card + m + 8 := by
  have hstrong : ∀ n : ℕ, ∀ B : Finset ℕ, B.card = n →
      B ⊆ Finset.Icc 1 (m - 1) → IsFoldedSumFree m B →
      4 * B.card ≤ 4 * (foldedCollisions m B).card + m + 8 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B hn hB hOK
      by_cases hle1 : B.card ≤ 1
      · omega
      · have hcard : 2 ≤ B.card := by omega
        have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
        let α := B.min' hBne
        have hα : α ∈ B := Finset.min'_mem B hBne
        have hmin₁ : ∀ x ∈ B, α ≤ x := fun x hx ↦ Finset.min'_le B x hx
        have hBne' : (B.erase α).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem hα]
          omega
        let β := (B.erase α).min' hBne'
        have hβ_erase : β ∈ B.erase α := Finset.min'_mem (B.erase α) hBne'
        have hβ : β ∈ B := Finset.mem_of_mem_erase hβ_erase
        have hαβ_ne : α ≠ β := (Finset.ne_of_mem_erase hβ_erase).symm
        have hαβ : α < β := lt_of_le_of_ne (hmin₁ β hβ) hαβ_ne
        have hmin₂ : ∀ x ∈ B, x ≠ α → β ≤ x := fun x hx hne ↦
          Finset.min'_le (B.erase α) x (Finset.mem_erase.mpr ⟨hne, hx⟩)
        have hIH : ∀ B' : Finset ℕ, B'.card < B.card → B' ⊆ Finset.Icc 1 (m - 1) →
            IsFoldedSumFree m B' → 4 * B'.card ≤ 4 * (foldedCollisions m B').card + m + 8 :=
          fun B' hlt ↦ ih B'.card (hn ▸ hlt) B' rfl
        by_cases hsum_lt : α + β < m
        · exact folded_step_of_small_sum hIH hB hOK hcard hα hβ hαβ hmin₁ hmin₂ hsum_lt
        · let u := B.max' hBne
          have hu : u ∈ B := Finset.max'_mem B hBne
          have hmax₁ : ∀ x ∈ B, x ≤ u := fun x hx ↦ Finset.le_max' B x hx
          have hBne_u : (B.erase u).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_erase_of_mem hu]
            omega
          let v := (B.erase u).max' hBne_u
          have hv_erase : v ∈ B.erase u := Finset.max'_mem (B.erase u) hBne_u
          have hv : v ∈ B := Finset.mem_of_mem_erase hv_erase
          have hvu_ne : v ≠ u := Finset.ne_of_mem_erase hv_erase
          have hvu : v < u := lt_of_le_of_ne (hmax₁ v hv) hvu_ne
          have hmax₂ : ∀ x ∈ B, x ≠ u → x ≤ v := fun x hx hne ↦
            Finset.le_max' (B.erase u) x (Finset.mem_erase.mpr ⟨hne, hx⟩)
          have hαu_ne : α ≠ u := ne_of_lt (lt_of_lt_of_le hαβ (hmax₁ β hβ))
          have hαv_le : α ≤ v := hmax₂ α hα hαu_ne
          have hβu_le : β ≤ u := hmax₁ β hβ
          have hvu_gt : m < v + u := by
            have hne_m : v + u ≠ m := hOK.add_ne hv hu hvu_ne
            omega
          let R := foldedReflect m B
          have hRIcc : R ⊆ Finset.Icc 1 (m - 1) := foldedReflect_subset_Icc hB
          have hROK : IsFoldedSumFree m R := hOK.foldedReflect hB
          have hRcard : R.card = B.card := card_foldedReflect hB
          have hRCcard : (foldedCollisions m R).card = (foldedCollisions m B).card :=
            card_foldedCollisions_foldedReflect hB
          have huIcc := Finset.mem_Icc.mp (hB hu)
          have hvIcc := Finset.mem_Icc.mp (hB hv)
          let α₁ := m - u
          let β₁ := m - v
          have hα₁ : α₁ ∈ R := mem_foldedReflect.mpr ⟨u, hu, rfl⟩
          have hβ₁ : β₁ ∈ R := mem_foldedReflect.mpr ⟨v, hv, rfl⟩
          have hα₁β₁ : α₁ < β₁ := by omega
          have hminR₁ : ∀ z ∈ R, α₁ ≤ z := by
            intro z hz
            rcases mem_foldedReflect.mp hz with ⟨b, hb, rfl⟩
            have hbu := hmax₁ b hb
            omega
          have hminR₂ : ∀ z ∈ R, z ≠ α₁ → β₁ ≤ z := by
            intro z hz hne
            rcases mem_foldedReflect.mp hz with ⟨b, hb, rfl⟩
            have hbIcc := Finset.mem_Icc.mp (hB hb)
            have hbu_ne : b ≠ u := by
              intro hEq
              apply hne
              rw [hEq]
            have hbv := hmax₂ b hb hbu_ne
            omega
          have hsumR_lt : α₁ + β₁ < m := by omega
          have hIHR : ∀ B' : Finset ℕ, B'.card < R.card → B' ⊆ Finset.Icc 1 (m - 1) →
              IsFoldedSumFree m B' → 4 * B'.card ≤ 4 * (foldedCollisions m B').card + m + 8 :=
            fun B' hlt ↦ hIH B' (hRcard ▸ hlt)
          have hres := folded_step_of_small_sum hIHR hRIcc hROK (hRcard ▸ hcard)
            hα₁ hβ₁ hα₁β₁ hminR₁ hminR₂ hsumR_lt
          rw [hRcard, hRCcard] at hres
          exact hres
  exact hstrong B.card B rfl hB hOK

/-- The folded additive lemma: every folded-sum-free subset `B ⊆ [1, m - 1]` satisfies
`|B| - |C(B)| ≤ m / 4 + 2`. -/
theorem card_sub_card_foldedCollisions_le {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hOK : IsFoldedSumFree m B) :
    (B.card : ℝ) - ((foldedCollisions m B).card : ℝ) ≤ (m : ℝ) / 4 + 2 := by
  have hnat := four_mul_card_le_add_four_mul_foldedCollisions hB hOK
  have hreal : ((4 * B.card : ℕ) : ℝ) ≤
      ((4 * (foldedCollisions m B).card + m + 8 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

/-- Concrete benchmark check: `{1, 2, 4, 7} ⊆ [1, 12]` is folded-sum-free modulo `13` with no
folded collisions, matching `4 * |B| = 16 ≤ 4 * 0 + 13 + 8 = 21`. -/
theorem isFoldedSumFree_benchmark_thirteen :
    ({1, 2, 4, 7} : Finset ℕ) ⊆ Finset.Icc 1 (13 - 1) ∧
      IsFoldedSumFree 13 {1, 2, 4, 7} ∧
      foldedCollisions 13 {1, 2, 4, 7} = ∅ := by
  have hsub : ({1, 2, 4, 7} : Finset ℕ) ⊆ Finset.Icc 1 (13 - 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  have hOK : IsFoldedSumFree 13 {1, 2, 4, 7} := by
    rw [isFoldedSumFree_iff_mod_notMem hsub]
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    omega
  have hC : foldedCollisions 13 {1, 2, 4, 7} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    have hhigh := (mem_foldedCollisions.mp hr).2
    rcases mem_foldedHighSums.mp hhigh with ⟨x, hx, y, hy, hxy, hgt, -⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  exact ⟨hsub, hOK, hC⟩

/-- Concrete collision benchmark: `{1, 4, 7, 10} ⊆ [1, 11]` is folded-sum-free modulo `12` and
has collision `5 ∈ C(B)` from `1 + 4 = 5` and `7 + 10 - 12 = 5`. -/
theorem isFoldedSumFree_collision_benchmark :
    ({1, 4, 7, 10} : Finset ℕ) ⊆ Finset.Icc 1 (12 - 1) ∧
      IsFoldedSumFree 12 {1, 4, 7, 10} ∧
      5 ∈ foldedCollisions 12 {1, 4, 7, 10} := by
  have hsub : ({1, 4, 7, 10} : Finset ℕ) ⊆ Finset.Icc 1 (12 - 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  have hOK : IsFoldedSumFree 12 {1, 4, 7, 10} := by
    rw [isFoldedSumFree_iff_mod_notMem hsub]
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    omega
  have hcol : 5 ∈ foldedCollisions 12 {1, 4, 7, 10} := by
    rw [mem_foldedCollisions]
    constructor
    · exact mem_foldedLowSums.mpr ⟨1, by simp, 4, by simp, by omega, by omega, rfl⟩
    · exact mem_foldedHighSums.mpr ⟨7, by simp, 10, by simp, by omega, by omega, rfl⟩
  exact ⟨hsub, hOK, hcol⟩

end Papers.arxiv_2606_29361
