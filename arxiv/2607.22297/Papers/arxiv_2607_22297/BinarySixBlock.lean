module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.Algebra.CharP.Two

/-!
# Binary $6$-Space Support Helpers and Block Lemma (`lem:block34`)

This module formalizes the binary $6$-space vectors, support and weight infrastructure, the family
`W34` ($\mathcal{W}$), and Lemma `lem:block34` from Section 7 ("An Extendable Additive Code with No
Additive Extension") of Alderson (`arXiv:2607.22297v1`), under standard Lean axioms:

1. Ambient binary $6$-space vectors (`allOnes6`, `stdBasis6`) and the family `W34` ($\mathcal{W}$)
   of $3$-dimensional $\mathbb{F}_2$-subspaces of $\mathbb{F}_2^6$ whose nonzero vectors all have
   Hamming weight $3$ or $4$.
2. Support (`supp6`), indicator (`ind6`), symmetric-difference weight identities, parity-to-sum
   characterizations (`sumFunctional6`), weight-level counts (`card_filter_hammingNorm_eq`), and
   vanishing of the sum over $2$-dimensional subspaces (`sum_submodule_eq_zero_of_finrank_two`).
3. Lemma `lem:block34` (`exists_hammingNorm_three_or_four_of_finrank_three`): every
   $3$-dimensional subspace of $\mathbb{F}_2^6$ contains a nonzero vector of weight $3$ or $4$.

## Main declarations

* `allOnes6`, `allOnes6_def`, `allOnes6_apply`, `stdBasis6`, `stdBasis6_def`, `stdBasis6_apply`
* `W34`, `W34_def`, `mem_W34_iff`, `hammingNorm_allOnes6`, `hammingNorm_stdBasis6`, `sum_stdBasis6`
* `supp6`, `supp6_def`, `mem_supp6`, `mem_supp6_iff_eq_one`, `ind6`, `ind6_def`, `ind6_apply`
* `hammingNorm_eq_card_supp6`, `supp6_ind6`, `ind6_supp6`, `supp6_injective`, `hammingNorm_ind6`
* `supp6_add`, `hammingNorm_add_add_two_mul_inter`, `sum_eq_natCast_hammingNorm`,
  `sum_eq_zero_iff_even_hammingNorm`, `card_filter_hammingNorm_eq`
* `sumFunctional6`, `sumFunctional6_apply`, `sum_submodule_eq_zero_of_finrank_two`,
  `evenSubspace_finrank`, `card_add_finrank_two_coset`
* `exists_hammingNorm_three_or_four_of_finrank_three`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Section `\label{sec:counter}`, Lemma `\label{lem:block34}`:
  `allOnes6`, `stdBasis6`, `exists_hammingNorm_three_or_four_of_finrank_three`.
* Section `\label{sec:counter}`, definition of $\mathcal{W}$: `W34`, `W34_def`, `mem_W34_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

/-! ### 1. Binary $6$-Space Vectors, Hamming Weight Helpers, and $\mathcal{W}$ -/

section BinarySixSpace

/-- The all-one vector $\mathbf{1} = (1, 1, 1, 1, 1, 1)$ in $\mathbb{F}_2^6$. -/
def allOnes6 : Fin 6 → ZMod 2 := fun _ ↦ 1

/-- Definitional unfolding of `allOnes6`. -/
theorem allOnes6_def : allOnes6 = fun _ ↦ (1 : ZMod 2) := by rfl

/-- Coordinate value of `allOnes6`. -/
@[simp, grind =]
theorem allOnes6_apply (i : Fin 6) : allOnes6 i = 1 := by rw [allOnes6_def]

/-- The $i$-th standard basis vector $e_i$ in $\mathbb{F}_2^6$. -/
def stdBasis6 (i : Fin 6) : Fin 6 → ZMod 2 := Pi.single i 1

/-- Definitional unfolding of `stdBasis6`. -/
theorem stdBasis6_def : stdBasis6 = fun i : Fin 6 ↦ Pi.single i (1 : ZMod 2) := by rfl

/-- Coordinate value of `stdBasis6`. -/
@[simp, grind =]
theorem stdBasis6_apply (i j : Fin 6) : stdBasis6 i j = if j = i then 1 else 0 := by
  simp [stdBasis6_def, Pi.single_apply]

/-- The family $\mathcal{W}$ of $3$-dimensional $\mathbb{F}_2$-subspaces of $\mathbb{F}_2^6$
whose nonzero vectors all have Hamming weight $3$ or $4$. -/
def W34 : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  {W | Module.finrank (ZMod 2) W = 3 ∧
    ∀ v ∈ W, v ≠ 0 → hammingNorm v = 3 ∨ hammingNorm v = 4}

/-- Definitional unfolding of `W34`. -/
theorem W34_def :
    W34 = {W : Submodule (ZMod 2) (Fin 6 → ZMod 2) |
      Module.finrank (ZMod 2) W = 3 ∧
        ∀ v ∈ W, v ≠ 0 → hammingNorm v = 3 ∨ hammingNorm v = 4} := by rfl

/-- Membership characterization for `W34`. -/
@[simp, grind =]
theorem mem_W34_iff {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} :
    W ∈ W34 ↔ Module.finrank (ZMod 2) W = 3 ∧
      ∀ v ∈ W, v ≠ 0 → hammingNorm v = 3 ∨ hammingNorm v = 4 := by rfl

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An element of `ZMod 2` is nonzero if and only if it equals `1`. -/
theorem zmod2_ne_zero_iff {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- The coordinate support of a binary vector `v : Fin 6 → ZMod 2`. -/
def supp6 (v : Fin 6 → ZMod 2) : Finset (Fin 6) := Finset.univ.filter fun i ↦ v i ≠ 0

/-- Definitional unfolding of `supp6`. -/
theorem supp6_def :
    supp6 = fun v : Fin 6 → ZMod 2 ↦ Finset.univ.filter fun i ↦ v i ≠ 0 := by rfl

/-- The indicator vector in `Fin 6 → ZMod 2` of a subset `A : Finset (Fin 6)`. -/
def ind6 (A : Finset (Fin 6)) : Fin 6 → ZMod 2 := fun i ↦ if i ∈ A then 1 else 0

/-- Definitional unfolding of `ind6`. -/
theorem ind6_def :
    ind6 = fun (A : Finset (Fin 6)) (i : Fin 6) ↦ if i ∈ A then (1 : ZMod 2) else 0 := by rfl

/-- Membership criterion for `supp6`. -/
@[simp]
theorem mem_supp6 {v : Fin 6 → ZMod 2} {i : Fin 6} : i ∈ supp6 v ↔ v i ≠ 0 := by simp [supp6_def]

/-- In `ZMod 2`, coordinate `i` lies in `supp6 v` if and only if `v i = 1`. -/
theorem mem_supp6_iff_eq_one {v : Fin 6 → ZMod 2} {i : Fin 6} : i ∈ supp6 v ↔ v i = 1 := by
  rw [mem_supp6, zmod2_ne_zero_iff]

/-- Coordinate value of `ind6`. -/
@[simp]
theorem ind6_apply (A : Finset (Fin 6)) (i : Fin 6) :
    ind6 A i = if i ∈ A then 1 else 0 := by rw [ind6_def]

/-- The Hamming weight of `v : Fin 6 → ZMod 2` equals `(supp6 v).card`. -/
theorem hammingNorm_eq_card_supp6 (v : Fin 6 → ZMod 2) : hammingNorm v = (supp6 v).card := by
  rw [supp6_def]; rfl

/-- Taking the support of an indicator vector recovers the original `Finset`. -/
theorem supp6_ind6 (A : Finset (Fin 6)) : supp6 (ind6 A) = A := by ext i; simp

/-- Taking the indicator of `supp6 v` recovers `v`. -/
theorem ind6_supp6 (v : Fin 6 → ZMod 2) : ind6 (supp6 v) = v := by
  ext i
  simp only [ind6_apply, mem_supp6]
  rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h]

/-- `supp6` is injective on `Fin 6 → ZMod 2`. -/
theorem supp6_injective : Function.Injective supp6 := by
  intro u v huv; rw [← ind6_supp6 u, ← ind6_supp6 v, huv]

/-- The Hamming weight of `ind6 A` equals `A.card`. -/
theorem hammingNorm_ind6 (A : Finset (Fin 6)) : hammingNorm (ind6 A) = A.card := by
  rw [hammingNorm_eq_card_supp6, supp6_ind6]

/-- Over `ZMod 2`, the support of `u + v` is the symmetric difference of `supp6 u` and `supp6 v`. -/
theorem supp6_add (u v : Fin 6 → ZMod 2) : supp6 (u + v) = symmDiff (supp6 u) (supp6 v) := by
  ext i
  simp only [mem_supp6, Finset.mem_symmDiff, Pi.add_apply]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (v i) with hv | hv <;> simp [hu, hv, h2]

private lemma card_symmDiff_add_two_mul_card_inter {α : Type*} [DecidableEq α]
    (A B : Finset α) : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_self_left.mono_right sdiff_le
  rw [show symmDiff A B = A \ B ∪ B \ A from rfl, Finset.card_union_of_disjoint hdisj]
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  omega

/-- Inclusion-exclusion for Hamming weights in `Fin 6 → ZMod 2`. -/
theorem hammingNorm_add_add_two_mul_inter (u v : Fin 6 → ZMod 2) :
    hammingNorm (u + v) + 2 * (supp6 u ∩ supp6 v).card = hammingNorm u + hammingNorm v := by
  rw [hammingNorm_eq_card_supp6, hammingNorm_eq_card_supp6, hammingNorm_eq_card_supp6, supp6_add]
  exact card_symmDiff_add_two_mul_card_inter (supp6 u) (supp6 v)

/-- The coordinate sum of `v : Fin 6 → ZMod 2` equals `(hammingNorm v : ZMod 2)`. -/
theorem sum_eq_natCast_hammingNorm (v : Fin 6 → ZMod 2) :
    ∑ i : Fin 6, v i = (hammingNorm v : ZMod 2) := by
  rw [hammingNorm_eq_card_supp6, supp6_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h]

/-- A binary vector in `Fin 6 → ZMod 2` has zero coordinate sum iff its Hamming weight is even. -/
theorem sum_eq_zero_iff_even_hammingNorm (v : Fin 6 → ZMod 2) :
    ∑ i : Fin 6, v i = 0 ↔ Even (hammingNorm v) := by
  rw [sum_eq_natCast_hammingNorm, CharTwo.natCast_eq_ite]
  split_ifs with h <;> simp [h]

/-- The Hamming weight of `allOnes6` is `6`. -/
@[simp]
theorem hammingNorm_allOnes6 : hammingNorm allOnes6 = 6 := by
  have h : allOnes6 = ind6 Finset.univ := by ext i; simp
  rw [h, hammingNorm_ind6, Finset.card_univ, Fintype.card_fin]

/-- The Hamming weight of `stdBasis6 i` is `1`. -/
@[simp]
theorem hammingNorm_stdBasis6 (i : Fin 6) : hammingNorm (stdBasis6 i) = 1 := by
  have h : stdBasis6 i = ind6 {i} := by ext j; simp
  rw [h, hammingNorm_ind6, Finset.card_singleton]

/-- The standard basis vectors `stdBasis6 i` sum to `allOnes6`. -/
theorem sum_stdBasis6 : ∑ i : Fin 6, stdBasis6 i = allOnes6 := by
  ext j; simp [Finset.sum_apply]

/-- The number of vectors in `Fin 6 → ZMod 2` of Hamming weight `k` is `Nat.choose 6 k`. -/
theorem card_filter_hammingNorm_eq (k : ℕ) :
    (Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ hammingNorm v = k).card = Nat.choose 6 k := by
  let P := (Finset.univ : Finset (Fin 6)).powersetCard k
  have hcardP : P.card = Nat.choose 6 k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcardP]
  refine Finset.card_bij (fun v _ ↦ supp6 v) ?_ (fun u _ v _ h ↦ supp6_injective h) ?_
  · intro v hv
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← hammingNorm_eq_card_supp6]
    exact (Finset.mem_filter.mp hv).2
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    refine ⟨ind6 A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, supp6_ind6 A⟩
    rw [hammingNorm_ind6, hA.2]

private lemma supp6_stdBasis6 (a : Fin 6) : supp6 (stdBasis6 a) = {a} := by
  ext i; simp [stdBasis6_apply]

private lemma eq_allOnes6_of_hammingNorm_eq_six {v : Fin 6 → ZMod 2}
    (hv : hammingNorm v = 6) : v = allOnes6 := by
  rw [hammingNorm_eq_card_supp6] at hv
  have hs : supp6 v = Finset.univ :=
    Finset.eq_univ_of_card (supp6 v) (by simpa [Fintype.card_fin] using hv)
  rw [← ind6_supp6 v, hs]; ext i; simp

private lemma exists_stdBasis6_of_hammingNorm_eq_one {v : Fin 6 → ZMod 2}
    (hv : hammingNorm v = 1) : ∃ a : Fin 6, v = stdBasis6 a := by
  rw [hammingNorm_eq_card_supp6, Finset.card_eq_one] at hv
  rcases hv with ⟨a, ha⟩
  exact ⟨a, by rw [← ind6_supp6 v, ha]; ext i; simp⟩

private lemma exists_add_stdBasis6_of_hammingNorm_eq_five {v : Fin 6 → ZMod 2}
    (hv : hammingNorm v = 5) : ∃ a : Fin 6, v = allOnes6 + stdBasis6 a := by
  have hcompl : (supp6 v)ᶜ.card = 1 := by
    have := Finset.card_compl (supp6 v)
    rw [← hammingNorm_eq_card_supp6, hv, Fintype.card_fin] at this; omega
  rcases Finset.card_eq_one.mp hcompl with ⟨a, ha⟩
  refine ⟨a, ?_⟩; ext i
  have hi : i ∈ supp6 v ↔ i ≠ a := by
    have h1 : i ∈ (supp6 v)ᶜ ↔ i = a := by rw [ha, Finset.mem_singleton]
    simpa [Finset.mem_compl] using not_congr h1
  by_cases hia : i = a
  · have hni : v a = 0 := not_ne_iff.mp fun hnz ↦ (hi.mp (mem_supp6.mpr (hia ▸ hnz))) hia
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [hia, hni, h2]
  · simp [hia, mem_supp6_iff_eq_one.mp (hi.mpr hia)]

private lemma hammingNorm_stdBasis6_add_allOnes6_add_stdBasis6 {a b : Fin 6} (hab : a ≠ b) :
    hammingNorm (stdBasis6 a + (allOnes6 + stdBasis6 b)) = 4 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  have hsupp : supp6 (stdBasis6 a + (allOnes6 + stdBasis6 b)) =
      (Finset.univ : Finset (Fin 6)) \ {a, b} := by
    ext i
    simp only [mem_supp6, Pi.add_apply, stdBasis6_apply, allOnes6_apply,
      Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
    by_cases hia : i = a <;> by_cases hib : i = b <;> simp [hia, hib, hab, hab.symm, h2]
  rw [hammingNorm_eq_card_supp6, hsupp, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, Finset.card_pair hab]

end BinarySixSpace

/-! ### 2. Coordinate Sum Functional and Lemma `lem:block34` -/

section Block34

private lemma eq_pair_of_mem_of_card_eq_two {α : Type*} [DecidableEq α]
    {S : Finset α} {a b : α} (hab : a ≠ b) (hcard : S.card = 2) (ha : a ∈ S) (hb : b ∈ S) :
    S = {a, b} := by
  refine (Finset.eq_of_subset_of_card_le (s := {a, b}) (t := S) ?_ ?_).symm
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ha
    · rw [Finset.mem_singleton.mp ht']; exact hb
  · rw [hcard, Finset.card_pair hab]

private lemma mem_other_of_inter_pair {a b : Fin 6} {D : Finset (Fin 6)}
    (hinter : ({a, b} ∩ D).Nonempty) (ha : a ∉ D) : b ∈ D := by
  rcases hinter with ⟨t, ht⟩
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht.1 with rfl | rfl
  · exact False.elim (ha ht.2)
  · exact ht.2

private lemma exists_other_of_mem_card_two {α : Type*} [DecidableEq α]
    {A : Finset α} {x : α} (hA : A.card = 2) (hx : x ∈ A) : ∃ a, a ≠ x ∧ A = {x, a} := by
  have h1 : (A.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hA]
  rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
  refine ⟨a, fun h ↦ (Finset.mem_erase.mp (by rw [ha, h]; simp : x ∈ A.erase x)).1 rfl, ?_⟩
  rw [← Finset.insert_erase hx, ha]

private lemma symmDiff_singleton_of_notMem {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) : symmDiff s {a} = insert a s := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  rcases eq_or_ne x a with rfl | hxa
  · simp [ha]
  · simp [hxa]

private lemma symmDiff_three_shared {α : Type*} [DecidableEq α] {x a₁ a₂ a₃ : α}
    (hx1 : x ≠ a₁) (hx2 : x ≠ a₂) (hx3 : x ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    symmDiff (symmDiff ({x, a₁} : Finset α) {x, a₂}) {x, a₃} = {x, a₁, a₂, a₃} := by
  ext i
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  rcases eq_or_ne i x with rfl | hix
  · simp [hx1, hx2, hx3]
  · rcases eq_or_ne i a₁ with rfl | hi1
    · simp [hix, h12, h13]
    · rcases eq_or_ne i a₂ with rfl | hi2
      · simp [hix, hi1, h23]
      · rcases eq_or_ne i a₃ with rfl | hi3
        · simp [hix, hi1, hi2]
        · simp [hix, hi1, hi2, hi3]

private lemma exists_common_of_pairwise_nonDisjoint_card_two
    {E : Finset (Finset (Fin 6))} (h4 : 4 ≤ E.card)
    (hcard : ∀ A ∈ E, A.card = 2)
    (hinter : ∀ A ∈ E, ∀ B ∈ E, (A ∩ B).Nonempty) :
    ∃ x : Fin 6, ∀ A ∈ E, x ∈ A := by
  rcases Finset.card_pos.mp (by omega : 0 < E.card) with ⟨A0, hA0⟩
  rcases Finset.card_eq_two.mp (hcard A0 hA0) with ⟨x, y, hxy, rfl⟩
  by_cases hx : ∀ A ∈ E, x ∈ A
  · exact ⟨x, hx⟩
  push Not at hx
  rcases hx with ⟨B, hB, hxB⟩
  have hyB : y ∈ B := mem_other_of_inter_pair (hinter {x, y} hA0 B hB) hxB
  rcases Finset.card_eq_two.mp (hcard B hB) with ⟨u, v, huv, rfl⟩
  have hB_pair : ∃ z, z ≠ x ∧ z ≠ y ∧ ({u, v} : Finset (Fin 6)) = {y, z} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyB hxB
    rcases hyB with hyu | hyv
    · refine ⟨v, fun h ↦ hxB (Or.inr h.symm), by rw [hyu]; exact huv.symm, by rw [hyu]⟩
    · refine ⟨u, fun h ↦ hxB (Or.inl h.symm), by rw [hyv]; exact huv, ?_⟩
      rw [hyv, Finset.pair_comm]
  rcases hB_pair with ⟨z, hzx, hzy, hB_eq⟩
  rw [hB_eq] at hB
  by_cases hy : ∀ A ∈ E, y ∈ A
  · exact ⟨y, hy⟩
  push Not at hy
  rcases hy with ⟨C, hC, hyC⟩
  have hxC : x ∈ C :=
    mem_other_of_inter_pair (Finset.pair_comm x y ▸ hinter {x, y} hA0 C hC) hyC
  have hzC : z ∈ C := mem_other_of_inter_pair (hinter {y, z} hB C hC) hyC
  have hC_eq : C = {x, z} := eq_pair_of_mem_of_card_eq_two hzx.symm (hcard C hC) hxC hzC
  rw [hC_eq] at hC
  have hsub : E ⊆ ({({x, y} : Finset (Fin 6)), {y, z}, {x, z}} : Finset (Finset (Fin 6))) := by
    intro D hD
    have hDA := hinter D hD {x, y} hA0
    have hDB := hinter D hD {y, z} hB
    have hDC := hinter D hD {x, z} hC
    by_cases hxD : x ∈ D
    · by_cases hyD : y ∈ D
      · simp [eq_pair_of_mem_of_card_eq_two hxy (hcard D hD) hxD hyD]
      · have hzD : z ∈ D := mem_other_of_inter_pair (Finset.inter_comm D {y, z} ▸ hDB) hyD
        simp [eq_pair_of_mem_of_card_eq_two hzx.symm (hcard D hD) hxD hzD]
    · have hyD : y ∈ D := mem_other_of_inter_pair (Finset.inter_comm D {x, y} ▸ hDA) hxD
      have hzD : z ∈ D := mem_other_of_inter_pair (Finset.inter_comm D {x, z} ▸ hDC) hxD
      simp [eq_pair_of_mem_of_card_eq_two hzy.symm (hcard D hD) hyD hzD]
  have hle : E.card ≤ 3 := (Finset.card_le_card hsub).trans Finset.card_le_three
  omega

private lemma exists_three_distinct_of_card_ge_three {α : Type*}
    {S : Finset α} (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨a, ha⟩
  have hS1 : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  rcases Finset.card_pos.mp (by omega : 0 < (S.erase a).card) with ⟨b, hb⟩
  have hS2 : 1 ≤ ((S.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
  rcases Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card) with ⟨c, hc⟩
  rw [Finset.mem_erase, Finset.mem_erase] at hc; rw [Finset.mem_erase] at hb
  exact ⟨a, ha, b, hb.2, c, hc.2.2, hb.1.symm, hc.2.1.symm, hc.1.symm⟩

private lemma exists_four_distinct_of_card_eq_four {α : Type*} [DecidableEq α]
    {S : Finset α} (h : S.card = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ S = {a, b, c, d} := by
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨a, ha⟩
  rcases Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem ha, h]) with
    ⟨b, c, d, hbc, hbd, hcd, hEq⟩
  have hne : ∀ u ∈ ({b, c, d} : Finset α), u ≠ a := fun u hu heq ↦
    (Finset.mem_erase.mp (hEq ▸ heq ▸ hu)).1 rfl
  refine ⟨a, b, c, d, (hne b (by simp)).symm, (hne c (by simp)).symm,
    (hne d (by simp)).symm, hbc, hbd, hcd, ?_⟩
  rw [← Finset.insert_erase ha, hEq]

/-- The $\mathbb{F}_2$-linear coordinate sum functional $v \mapsto \sum_i v_i$ on
`Fin 6 → ZMod 2`. -/
def sumFunctional6 : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ i : Fin 6, v i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- Evaluation formula for `sumFunctional6`. -/
@[simp]
theorem sumFunctional6_apply (v : Fin 6 → ZMod 2) :
    sumFunctional6 v = ∑ i : Fin 6, v i := by rfl

/-- In any $3$-dimensional subspace `W` of `Fin 6 → ZMod 2`, the even-weight kernel of
`sumFunctional6.comp W.subtype` has dimension `3` (all vectors even) or `2` (surjective parity). -/
theorem evenSubspace_finrank (W : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (hW : Module.finrank (ZMod 2) W = 3) :
    let f := sumFunctional6.comp W.subtype
    (LinearMap.range f = ⊥ ∧ Module.finrank (ZMod 2) (LinearMap.ker f) = 3) ∨
      (LinearMap.range f = ⊤ ∧ Module.finrank (ZMod 2) (LinearMap.ker f) = 2) := by
  intro f
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hW] at hdim
  have hle : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
    calc Module.finrank (ZMod 2) (LinearMap.range f)
        ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
      _ = 1 := Module.finrank_self (ZMod 2)
  have hcases : Module.finrank (ZMod 2) (LinearMap.range f) = 0 ∨
      Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by omega
  rcases hcases with h0 | h1
  · exact Or.inl ⟨Submodule.finrank_eq_zero.mp h0, by omega⟩
  · exact Or.inr ⟨Submodule.eq_top_of_finrank_eq
      (h1.trans (Module.finrank_self (ZMod 2)).symm), by omega⟩

/-- The sum of all elements of a $2$-dimensional $\mathbb{F}_2$-subspace of `Fin 6 → ZMod 2`
is `0`. -/
theorem sum_submodule_eq_zero_of_finrank_two
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} [Fintype W]
    (hW : Module.finrank (ZMod 2) W = 2) :
    ∑ w : W, (w : Fin 6 → ZMod 2) = 0 := by
  let e : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] W :=
    LinearEquiv.ofFinrankEq (Fin 2 → ZMod 2) W (by simp [hW])
  rw [(Fintype.sum_bijective e e.bijective _ _ fun _ ↦ rfl).symm]
  have hx : ∀ x : Fin 2 → ZMod 2, (e x : Fin 6 → ZMod 2) =
      x 0 • (e (Pi.single 0 1) : Fin 6 → ZMod 2) +
        x 1 • (e (Pi.single 1 1) : Fin 6 → ZMod 2) := by
    intro x
    have hx0 : x = x 0 • Pi.single 0 (1 : ZMod 2) + x 1 • Pi.single 1 (1 : ZMod 2) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hx0, map_add, map_smul, map_smul]
    rfl
  rw [Finset.sum_congr rfl (fun x _ ↦ hx x), Finset.sum_add_distrib]
  let ev : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hc0 : ∑ x : Fin 2 → ZMod 2, x 0 = 0 := by
    rw [Fintype.sum_equiv ev (fun x ↦ x 0) (fun p ↦ p.1) fun _ ↦ rfl, Fintype.sum_prod_type]; decide
  have hc1 : ∑ x : Fin 2 → ZMod 2, x 1 = 0 := by
    rw [Fintype.sum_equiv ev (fun x ↦ x 1) (fun p ↦ p.2) fun _ ↦ rfl, Fintype.sum_prod_type]; decide
  rw [← Finset.sum_smul, hc0, zero_smul, ← Finset.sum_smul, hc1, zero_smul, add_zero]

/-- When `sumFunctional6` takes value `1` on `W` with $2$-dimensional kernel `We`, the odd-weight
vectors of `W` form the coset `w0 + We`. -/
theorem card_add_finrank_two_coset
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (h1_mem : (1 : ZMod 2) ∈ LinearMap.range (sumFunctional6.comp W.subtype))
    (hker : Module.finrank (ZMod 2) (LinearMap.ker (sumFunctional6.comp W.subtype)) = 2) :
    ∃ (w0 : Fin 6 → ZMod 2) (We : Submodule (ZMod 2) (Fin 6 → ZMod 2)),
      w0 ∈ W ∧ sumFunctional6 w0 = 1 ∧ We ≤ W ∧ Module.finrank (ZMod 2) We = 2 ∧
      (∀ u ∈ We, sumFunctional6 u = 0) ∧
      ∀ v ∈ W, ¬ Even (hammingNorm v) ↔ ∃ u ∈ We, v = w0 + u := by
  let f := sumFunctional6.comp W.subtype
  let We : Submodule (ZMod 2) (Fin 6 → ZMod 2) := (LinearMap.ker f).map W.subtype
  have hWe_le : We ≤ W := Submodule.map_subtype_le W _
  have hWe_finrank : Module.finrank (ZMod 2) We = 2 := by
    rw [Submodule.finrank_map_subtype_eq]; exact hker
  rcases h1_mem with ⟨w0, hw0⟩
  have hw0' : sumFunctional6 (w0 : Fin 6 → ZMod 2) = 1 := hw0
  refine ⟨w0, We, w0.2, hw0', hWe_le, hWe_finrank, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hx
  · intro v hv
    rw [← sum_eq_zero_iff_even_hammingNorm, ← sumFunctional6_apply, ← ne_eq, zmod2_ne_zero_iff]
    constructor
    · intro hsum
      have hdiff_ker : ⟨v + w0, W.add_mem hv w0.2⟩ ∈ LinearMap.ker f := by
        change sumFunctional6 (v + w0) = 0
        rw [map_add, hsum, hw0']; decide
      refine ⟨v + w0, ⟨⟨v + w0, W.add_mem hv w0.2⟩, hdiff_ker, rfl⟩, ?_⟩
      rw [← add_assoc, add_comm (w0 : Fin 6 → ZMod 2) v, add_assoc,
        TauCeti.add_self_eq_zero_of_charTwo (ZMod 2), add_zero]
    · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : sumFunctional6 (W.subtype x) = 0 := hx
      rw [map_add, hw0', hx', add_zero]

/-- **Lemma (`lem:block34`)**: Every $3$-dimensional $\mathbb{F}_2$-subspace of $\mathbb{F}_2^6$
contains a nonzero vector of Hamming weight $3$ or $4$. -/
theorem exists_hammingNorm_three_or_four_of_finrank_three
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (hW : Module.finrank (ZMod 2) W = 3) :
    ∃ v ∈ W, v ≠ 0 ∧ (hammingNorm v = 3 ∨ hammingNorm v = 4) := by
  classical
  by_contra hno
  push Not at hno
  have hno' : ∀ v ∈ W, v ≠ 0 → hammingNorm v ≠ 3 ∧ hammingNorm v ≠ 4 := fun v hv hv0 ↦
    hno v hv hv0
  let _ : Fintype W := Fintype.ofFinite W
  have hcardW : Fintype.card W = 8 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card, hW]; decide
  rcases evenSubspace_finrank W hW with ⟨hrange, _⟩ | ⟨hrange, hker⟩
  · have heven : ∀ v ∈ W, Even (hammingNorm v) := by
      intro v hv
      rw [← sum_eq_zero_iff_even_hammingNorm, ← sumFunctional6_apply]
      have : sumFunctional6 (⟨v, hv⟩ : W) ∈ LinearMap.range (sumFunctional6.comp W.subtype) :=
        ⟨⟨v, hv⟩, rfl⟩
      rwa [hrange] at this
    let S2 : Finset W := Finset.univ.filter fun w : W ↦ hammingNorm (w : Fin 6 → ZMod 2) = 2
    let S06 : Finset W := Finset.univ.filter fun w : W ↦
      hammingNorm (w : Fin 6 → ZMod 2) = 0 ∨ hammingNorm (w : Fin 6 → ZMod 2) = 6
    have hunion : S2 ∪ S06 = Finset.univ := by
      ext w
      simp only [S2, S06, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_cases hw0 : (w : Fin 6 → ZMod 2) = 0
      · right; left; simp [hw0]
      · have hne34 := hno' w w.2 hw0
        have hev := heven w w.2
        have hle6 : hammingNorm (w : Fin 6 → ZMod 2) ≤ 6 := by
          simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := (w : Fin 6 → ZMod 2))
        have hpos : 0 < hammingNorm (w : Fin 6 → ZMod 2) := hammingNorm_pos_iff.mpr hw0
        rcases hev with ⟨k, hk⟩; omega
    have hS06_sub : S06.card ≤ 2 := by
      let T : Finset (Fin 6 → ZMod 2) := {0, allOnes6}
      have hinj : ∀ w ∈ S06, (w : Fin 6 → ZMod 2) ∈ T := by
        intro w hw
        simp only [S06, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [T, Finset.mem_insert, Finset.mem_singleton]
        rcases hw with h0 | h6
        · left; exact hammingNorm_eq_zero.mp h0
        · right; exact eq_allOnes6_of_hammingNorm_eq_six h6
      have hcard_img : (S06.image (Subtype.val : W → Fin 6 → ZMod 2)).card ≤ T.card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hinj)
      rw [Finset.card_image_of_injective S06 Subtype.coe_injective] at hcard_img
      exact hcard_img.trans Finset.card_le_two
    have hS2_ge : 6 ≤ S2.card := by
      have hsum := Finset.card_union_le S2 S06
      rw [hunion, Finset.card_univ, hcardW] at hsum; omega
    let E : Finset (Finset (Fin 6)) := S2.image fun w : W ↦ supp6 (w : Fin 6 → ZMod 2)
    have hE_card : 6 ≤ E.card := by
      dsimp [E]
      rw [Finset.card_image_of_injective S2 (fun _ _ h ↦ Subtype.ext (supp6_injective h))]
      exact hS2_ge
    have hE_two : ∀ A ∈ E, A.card = 2 := by
      rintro A hA; rcases Finset.mem_image.mp hA with ⟨w, hw, rfl⟩
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rwa [← hammingNorm_eq_card_supp6]
    have hE_inter : ∀ A ∈ E, ∀ B ∈ E, (A ∩ B).Nonempty := by
      intro A hA B hB
      rcases Finset.mem_image.mp hA with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨v, hv, rfl⟩
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      by_contra hdisj
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj
      have hadd_wt := hammingNorm_add_add_two_mul_inter (u : Fin 6 → ZMod 2) (v : Fin 6 → ZMod 2)
      rw [hdisj, Finset.card_empty, hu, hv] at hadd_wt
      have hw4 : hammingNorm ((u : Fin 6 → ZMod 2) + (v : Fin 6 → ZMod 2)) = 4 := by omega
      have hne : (u : Fin 6 → ZMod 2) + (v : Fin 6 → ZMod 2) ≠ 0 := by
        rw [← hammingNorm_pos_iff, hw4]; omega
      exact (hno' _ (W.add_mem u.2 v.2) hne).2 hw4
    rcases exists_common_of_pairwise_nonDisjoint_card_two (by omega : 4 ≤ E.card)
        hE_two hE_inter with ⟨x, hxE⟩
    rcases exists_three_distinct_of_card_ge_three (by omega : 3 ≤ E.card) with
      ⟨A₁, hA₁, A₂, hA₂, A₃, hA₃, h12, h13, h23⟩
    rcases exists_other_of_mem_card_two (hE_two A₁ hA₁) (hxE A₁ hA₁) with ⟨a₁, ha₁x, rfl⟩
    rcases exists_other_of_mem_card_two (hE_two A₂ hA₂) (hxE A₂ hA₂) with ⟨a₂, ha₂x, rfl⟩
    rcases exists_other_of_mem_card_two (hE_two A₃ hA₃) (hxE A₃ hA₃) with ⟨a₃, ha₃x, rfl⟩
    have ha12 : a₁ ≠ a₂ := fun h ↦ h12 (by rw [h])
    have ha13 : a₁ ≠ a₃ := fun h ↦ h13 (by rw [h])
    have ha23 : a₂ ≠ a₃ := fun h ↦ h23 (by rw [h])
    rcases Finset.mem_image.mp hA₁ with ⟨v₁, _, hv₁⟩
    rcases Finset.mem_image.mp hA₂ with ⟨v₂, _, hv₂⟩
    rcases Finset.mem_image.mp hA₃ with ⟨v₃, _, hv₃⟩
    let vsum : Fin 6 → ZMod 2 := (v₁ : Fin 6 → ZMod 2) + v₂ + v₃
    have hvsum_supp : supp6 vsum = {x, a₁, a₂, a₃} := by
      dsimp [vsum]; rw [supp6_add, supp6_add, hv₁, hv₂, hv₃]
      exact symmDiff_three_shared ha₁x.symm ha₂x.symm ha₃x.symm ha12 ha13 ha23
    have hcard4 : ({x, a₁, a₂, a₃} : Finset (Fin 6)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair ha23]
      · simp [ha12, ha13]
      · simp [ha₁x.symm, ha₂x.symm, ha₃x.symm]
    have hwt4 : hammingNorm vsum = 4 := by rw [hammingNorm_eq_card_supp6, hvsum_supp, hcard4]
    have hne0 : vsum ≠ 0 := by rw [← hammingNorm_pos_iff, hwt4]; omega
    exact (hno' vsum (W.add_mem (W.add_mem v₁.2 v₂.2) v₃.2) hne0).2 hwt4
  · have h1_mem : (1 : ZMod 2) ∈ LinearMap.range (sumFunctional6.comp W.subtype) := by
      rw [hrange]; trivial
    rcases card_add_finrank_two_coset h1_mem hker with
      ⟨w0, We, hw0_mem, _, hWe_le, hWe_finrank, _, hodd_iff⟩
    let _ : Fintype We := Fintype.ofFinite We
    have hWe_card : Fintype.card We = 4 := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := We), ZMod.card, hWe_finrank]; decide
    have hcoset_inj : Function.Injective (fun u : We ↦ w0 + (u : Fin 6 → ZMod 2)) :=
      fun _ _ h ↦ Subtype.ext (add_left_cancel h)
    let O : Finset (Fin 6 → ZMod 2) := Finset.univ.image fun u : We ↦ w0 + (u : Fin 6 → ZMod 2)
    have hO_card : O.card = 4 := by
      rw [Finset.card_image_of_injective _ hcoset_inj, Finset.card_univ, hWe_card]
    have hO_mem : ∀ v ∈ O, v ∈ W := by
      rintro v hv; rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
      exact W.add_mem hw0_mem (hWe_le u.2)
    have hO_odd : ∀ v ∈ O, ¬ Even (hammingNorm v) := by
      rintro v hv; rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
      exact (hodd_iff (w0 + u) (W.add_mem hw0_mem (hWe_le u.2))).mpr ⟨u, u.2, rfl⟩
    have hO_sum : ∑ v ∈ O, v = 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hcoset_inj h), Finset.sum_add_distrib]
      have h1 : ∑ _u : We, w0 = 0 := by
        rw [Finset.sum_const, Finset.card_univ, hWe_card, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
        have h40 : ((4 : ℕ) : ZMod 2) = 0 := by decide
        rw [h40, zero_smul]
      rw [h1, sum_submodule_eq_zero_of_finrank_two hWe_finrank, add_zero]
    have hO_type : ∀ v ∈ O, (∃ a, v = stdBasis6 a) ∨ (∃ a, v = allOnes6 + stdBasis6 a) := by
      intro v hv
      have hv_odd := hO_odd v hv
      have hv_ne0 : v ≠ 0 := by intro h0; subst h0; exact hv_odd (by simp)
      have hne34 := hno' v (hO_mem v hv) hv_ne0
      have hle6 : hammingNorm v ≤ 6 := by
        simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := v)
      have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv_ne0
      have h15 : hammingNorm v = 1 ∨ hammingNorm v = 5 := by
        rcases Nat.even_or_odd (hammingNorm v) with hev | ⟨k, hk⟩
        · exact False.elim (hv_odd hev)
        · omega
      rcases h15 with h1 | h5
      · exact Or.inl (exists_stdBasis6_of_hammingNorm_eq_one h1)
      · exact Or.inr (exists_add_stdBasis6_of_hammingNorm_eq_five h5)
    have hno_mix : ∀ a b : Fin 6, stdBasis6 a ∈ O → allOnes6 + stdBasis6 b ∈ O → a = b := by
      intro a b ha hb; by_contra hab
      have hwt4 := hammingNorm_stdBasis6_add_allOnes6_add_stdBasis6 hab
      have hne0 : stdBasis6 a + (allOnes6 + stdBasis6 b) ≠ 0 := by
        rw [← hammingNorm_pos_iff, hwt4]; omega
      exact (hno' _ (W.add_mem (hO_mem _ ha) (hO_mem _ hb)) hne0).2 hwt4
    have hnot_both : ¬ ((∃ v ∈ O, hammingNorm v = 1) ∧ (∃ v ∈ O, hammingNorm v = 5)) := by
      rintro ⟨⟨v₁, hv₁, h1⟩, ⟨v₅, hv₅, h5⟩⟩
      rcases exists_stdBasis6_of_hammingNorm_eq_one h1 with ⟨a, rfl⟩
      rcases exists_add_stdBasis6_of_hammingNorm_eq_five h5 with ⟨b, rfl⟩
      have hab := hno_mix a b hv₁ hv₅; subst hab
      have hsub : O ⊆ {stdBasis6 a, allOnes6 + stdBasis6 a} := by
        intro v hv
        rcases hO_type v hv with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · simp [hno_mix c a hv hv₅]
        · simp [hno_mix a c hv₁ hv]
      have hle2 : O.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    rcases exists_four_distinct_of_card_eq_four hO_card with
      ⟨v₁, v₂, v₃, v₄, h12, h13, h14, h23, h24, h34, hO_eq⟩
    have hO_all1_or_all5 : (∀ v ∈ O, ∃ a, v = stdBasis6 a) ∨
        (∀ v ∈ O, ∃ a, v = allOnes6 + stdBasis6 a) := by
      by_cases h1 : ∃ v ∈ O, hammingNorm v = 1
      · left; intro v hv
        rcases hO_type v hv with h | ⟨a, rfl⟩
        · exact h
        · refine False.elim (hnot_both ⟨h1, ⟨allOnes6 + stdBasis6 a, hv, ?_⟩⟩)
          have hadd := hammingNorm_add_add_two_mul_inter allOnes6 (stdBasis6 a)
          have hinter : (supp6 allOnes6 ∩ supp6 (stdBasis6 a)).card = 1 := by
            have : supp6 allOnes6 ∩ supp6 (stdBasis6 a) = {a} := by ext i; simp [mem_supp6]
            rw [this, Finset.card_singleton]
          rw [hinter, hammingNorm_allOnes6, hammingNorm_stdBasis6] at hadd; omega
      · right; intro v hv
        rcases hO_type v hv with ⟨a, rfl⟩ | h
        · exact False.elim (h1 ⟨stdBasis6 a, hv, hammingNorm_stdBasis6 a⟩)
        · exact h
    have hsum_ne0 : ∑ v ∈ O, v ≠ 0 := by
      have hv1O : v₁ ∈ O := by rw [hO_eq]; simp
      have hv2O : v₂ ∈ O := by rw [hO_eq]; simp
      have hv3O : v₃ ∈ O := by rw [hO_eq]; simp
      have hv4O : v₄ ∈ O := by rw [hO_eq]; simp
      have hsum_O : ∑ v ∈ O, v = v₁ + v₂ + v₃ + v₄ := by
        rw [hO_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · abel
        · simp [h34]
        · simp [h23, h24]
        · simp [h12, h13, h14]
      rw [hsum_O]
      have hfour_wt : ∀ a₁ a₂ a₃ a₄ : Fin 6,
          a₁ ≠ a₂ → a₁ ≠ a₃ → a₁ ≠ a₄ → a₂ ≠ a₃ → a₂ ≠ a₄ → a₃ ≠ a₄ →
          hammingNorm (stdBasis6 a₁ + stdBasis6 a₂ + stdBasis6 a₃ + stdBasis6 a₄) = 4 := by
        intro a₁ a₂ a₃ a₄ ha12 ha13 ha14 ha23 ha24 ha34
        have hsupp : supp6 (stdBasis6 a₁ + stdBasis6 a₂ + stdBasis6 a₃ + stdBasis6 a₄) =
            insert a₄ (insert a₃ (insert a₂ {a₁})) := by
          rw [supp6_add, supp6_add, supp6_add, supp6_stdBasis6, supp6_stdBasis6,
            supp6_stdBasis6, supp6_stdBasis6]
          have hs1 : symmDiff ({a₁} : Finset (Fin 6)) {a₂} = {a₂, a₁} :=
            symmDiff_singleton_of_notMem (by simp [ha12.symm])
          have hs2 : symmDiff ({a₂, a₁} : Finset (Fin 6)) {a₃} = {a₃, a₂, a₁} :=
            symmDiff_singleton_of_notMem (by simp [ha13.symm, ha23.symm])
          have hs3 : symmDiff ({a₃, a₂, a₁} : Finset (Fin 6)) {a₄} = {a₄, a₃, a₂, a₁} :=
            symmDiff_singleton_of_notMem (by simp [ha14.symm, ha24.symm, ha34.symm])
          rw [hs1, hs2, hs3]
        have hc4 : (insert a₄ (insert a₃ (insert a₂ ({a₁} : Finset (Fin 6))))).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_pair ha12.symm]
          · simp [ha13.symm, ha23.symm]
          · simp [ha14.symm, ha24.symm, ha34.symm]
        rw [hammingNorm_eq_card_supp6, hsupp, hc4]
      rcases hO_all1_or_all5 with hall1 | hall5
      · rcases hall1 v₁ hv1O with ⟨a₁, rfl⟩
        rcases hall1 v₂ hv2O with ⟨a₂, rfl⟩
        rcases hall1 v₃ hv3O with ⟨a₃, rfl⟩
        rcases hall1 v₄ hv4O with ⟨a₄, rfl⟩
        have hwt4 := hfour_wt a₁ a₂ a₃ a₄
          (fun h ↦ h12 (by rw [h])) (fun h ↦ h13 (by rw [h])) (fun h ↦ h14 (by rw [h]))
          (fun h ↦ h23 (by rw [h])) (fun h ↦ h24 (by rw [h])) (fun h ↦ h34 (by rw [h]))
        rw [← hammingNorm_pos_iff, hwt4]; omega
      · rcases hall5 v₁ hv1O with ⟨a₁, rfl⟩
        rcases hall5 v₂ hv2O with ⟨a₂, rfl⟩
        rcases hall5 v₃ hv3O with ⟨a₃, rfl⟩
        rcases hall5 v₄ hv4O with ⟨a₄, rfl⟩
        have h2 : allOnes6 + allOnes6 = 0 :=
          TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) allOnes6
        have hcollapse : (allOnes6 + stdBasis6 a₁) + (allOnes6 + stdBasis6 a₂) +
            (allOnes6 + stdBasis6 a₃) + (allOnes6 + stdBasis6 a₄) =
            stdBasis6 a₁ + stdBasis6 a₂ + stdBasis6 a₃ + stdBasis6 a₄ := by
          calc (allOnes6 + stdBasis6 a₁) + (allOnes6 + stdBasis6 a₂) +
              (allOnes6 + stdBasis6 a₃) + (allOnes6 + stdBasis6 a₄)
              = (allOnes6 + allOnes6) + (allOnes6 + allOnes6) +
                  (stdBasis6 a₁ + stdBasis6 a₂ + stdBasis6 a₃ + stdBasis6 a₄) := by abel
            _ = stdBasis6 a₁ + stdBasis6 a₂ + stdBasis6 a₃ + stdBasis6 a₄ := by
                rw [h2, add_zero, zero_add]
        rw [hcollapse]
        have hwt4 := hfour_wt a₁ a₂ a₃ a₄
          (fun h ↦ h12 (by rw [h])) (fun h ↦ h13 (by rw [h])) (fun h ↦ h14 (by rw [h]))
          (fun h ↦ h23 (by rw [h])) (fun h ↦ h24 (by rw [h])) (fun h ↦ h34 (by rw [h]))
        rw [← hammingNorm_pos_iff, hwt4]; omega
    exact hsum_ne0 hO_sum

end Block34

end Papers.arxiv_2607_22297
