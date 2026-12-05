module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexa Gopaulsingh, "When are Two Subgroups
   Independent?", arXiv:2603.11309 (v2), https://arxiv.org/abs/2603.11309v2. Original paper
   copyright (c) 2026 Alexa Gopaulsingh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2603_11309.NormalityCriteria

import Mathlib.Tactic.FinCases

/-!
# Section 4 — Open Problem Examples and Normal-Closure Tightness

Formalizes the concrete examples and structural remarks from Section 4 (lines 712–747) of Alexa
Gopaulsingh, *When are Two Subgroups Independent?* (`arXiv:2603.11309v2`,
`When_are_Two_Subgroups_Independent.tex`):

1. **Example `\label{mainEg2}` (lines 717–726)**:
   Inside `Equiv.Perm (Fin 6)` ($S_6$), `exMainEg2A = ⟨(12), (56)⟩ ≃ V_4` and
   `exMainEg2B = ⟨(13)(24)⟩ ≃ C_2` are mutually separated (`IsSeparatedFrom exMainEg2A exMainEg2B`
   and `IsSeparatedFrom exMainEg2B exMainEg2A`), yet not independent: the automorphism of
   `exMainEg2A` swapping `(12)` and `(56)` cannot extend jointly with `id` on `exMainEg2B`.
2. **Remark 3 (line 728)**:
   Subgroup independence is not invariant under abstract group isomorphisms of the factors:
   inside `Equiv.Perm (Fin 4)` ($S_4$), `A = ⟨(12)⟩ ≃ A' = ⟨(13)⟩` and `B = ⟨(34)⟩ ≃ B' = ⟨(34)⟩`
   satisfy `IsIndependent A B` (by elementwise commutativity) while `¬ IsIndependent A' B'`
   (since `|(13)| = 2 ∤ 3 = |(13)(34)|`).
3. **Section 4 normal-closure disjointness tightness (lines 730–736)**:
   If `normalClosureOfIn A (A ⊔ B) ⊓ normalClosureOfIn B (A ⊔ B) = ⊥`, then every commutator
   `a * b * a⁻¹ * b⁻¹` lies in the intersection and hence vanishes, forcing `A` and `B` to
   commute elementwise, be normal in `A ⊔ B`, and be independent.

## Main declarations

- `Papers.arxiv_2603_11309.exMainEg2A`, `Papers.arxiv_2603_11309.exMainEg2B`,
  `Papers.arxiv_2603_11309.exMainEg2_mem_sup_iff`,
  `Papers.arxiv_2603_11309.exMainEg2_mem_normalClosure_A_iff`,
  `Papers.arxiv_2603_11309.exMainEg2_mem_normalClosure_B_iff`,
  `Papers.arxiv_2603_11309.exMainEg2_separated`,
  `Papers.arxiv_2603_11309.exMainEg2_not_isIndependent`: mutual separation does not imply
  subgroup independence.
- `Papers.arxiv_2603_11309.remark3A`, `Papers.arxiv_2603_11309.remark3A'`,
  `Papers.arxiv_2603_11309.remark3B`,
  `Papers.arxiv_2603_11309.remark3_not_iso_invariant`: non-invariance of independence under
  factor isomorphism (Remark 3).
- `Papers.arxiv_2603_11309.commute_of_normalClosures_disjoint`,
  `Papers.arxiv_2603_11309.isIndependent_of_normalClosures_disjoint`: sufficiency of disjoint
  normal closures in `A ⊔ B` (Section 4 tightness analysis).

## Source correspondence

- `When_are_Two_Subgroups_Independent.tex`, Section 4:
  - Example `\label{mainEg2}` (lines 717–726): `exMainEg2A`, `exMainEg2B`, `exMainEg2JoinSet`,
    `exMainEg2_mem_sup_iff`, `exMainEg2NormalClosureASet`,
    `exMainEg2_mem_normalClosure_A_iff`, `exMainEg2NormalClosureBSet`,
    `exMainEg2_mem_normalClosure_B_iff`, `exMainEg2_separated`, `exMainEg2_not_isIndependent`.
  - Remark 3 (line 728): `remark3A`, `remark3A'`, `remark3B`, `remark3_not_iso_invariant`.
  - Section 4 tightness analysis (lines 730–736): `commute_of_normalClosures_disjoint`,
    `isIndependent_of_normalClosures_disjoint` (paired with
    `exMainEg_normalClosures_nontrivial_inf` in `SectionTwoExamples.lean`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_11309

open Subgroup Equiv

section ExampleMainEg2

/-- Generator `(1 2)` (`swap 0 1`) in `Perm (Fin 6)`. -/
def exMainEg2GenA1 : Perm (Fin 6) :=
  swap (0 : Fin 6) 1

/-- Explicit unfolding formula for `exMainEg2GenA1`. -/
theorem exMainEg2GenA1_def : exMainEg2GenA1 = swap (0 : Fin 6) 1 := by
  rfl

/-- Generator `(5 6)` (`swap 4 5`) in `Perm (Fin 6)`. -/
def exMainEg2GenA2 : Perm (Fin 6) :=
  swap (4 : Fin 6) 5

/-- Explicit unfolding formula for `exMainEg2GenA2`. -/
theorem exMainEg2GenA2_def : exMainEg2GenA2 = swap (4 : Fin 6) 5 := by
  rfl

/-- Generator `(1 3)(2 4)` (`swap 0 2 * swap 1 3`) in `Perm (Fin 6)`. -/
def exMainEg2GenB : Perm (Fin 6) :=
  swap (0 : Fin 6) 2 * swap 1 3

/-- Explicit unfolding formula for `exMainEg2GenB`. -/
theorem exMainEg2GenB_def : exMainEg2GenB = swap (0 : Fin 6) 2 * swap 1 3 := by
  rfl

/-- Subgroup `A = ⟨(1 2), (5 6)⟩ = {e, (12), (56), (12)(56)}` of `Perm (Fin 6)`. -/
def exMainEg2A : Subgroup (Perm (Fin 6)) :=
  closure {exMainEg2GenA1, exMainEg2GenA2}

/-- Explicit unfolding formula for `exMainEg2A`. -/
theorem exMainEg2A_def : exMainEg2A = closure {exMainEg2GenA1, exMainEg2GenA2} := by
  rfl

/-- Subgroup `B = ⟨(1 3)(2 4)⟩` of `Perm (Fin 6)`. -/
def exMainEg2B : Subgroup (Perm (Fin 6)) :=
  zpowers exMainEg2GenB

/-- Explicit unfolding formula for `exMainEg2B`. -/
theorem exMainEg2B_def : exMainEg2B = zpowers exMainEg2GenB := by
  rfl

private def d4SixBase : List (Perm (Fin 6)) :=
  [ 1,
    swap 0 1,
    swap 2 3,
    swap 0 1 * swap 2 3,
    swap 0 2 * swap 1 3,
    swap 0 3 * swap 1 2,
    swap 0 1 * (swap 0 2 * swap 1 3),
    (swap 0 2 * swap 1 3) * swap 0 1 ]

private def ncASixBase : List (Perm (Fin 6)) :=
  [ 1,
    swap 0 1,
    swap 2 3,
    swap 0 1 * swap 2 3 ]

/-- Explicit 16-element carrier of `exMainEg2A ⊔ exMainEg2B`, equal to `D_4 · {e, (56)}`. -/
def exMainEg2JoinSet : Finset (Perm (Fin 6)) :=
  (d4SixBase ++ d4SixBase.map (· * swap (4 : Fin 6) 5)).toFinset

/-- Explicit unfolding formula for `exMainEg2JoinSet`. -/
theorem exMainEg2JoinSet_def :
    exMainEg2JoinSet =
      { 1,
        swap (0 : Fin 6) 1,
        swap 2 3,
        swap 0 1 * swap 2 3,
        swap 0 2 * swap 1 3,
        swap 0 3 * swap 1 2,
        swap 0 1 * (swap 0 2 * swap 1 3),
        (swap 0 2 * swap 1 3) * swap 0 1,
        swap 4 5,
        swap 0 1 * swap 4 5,
        swap 2 3 * swap 4 5,
        swap 0 1 * swap 2 3 * swap 4 5,
        swap 0 2 * swap 1 3 * swap 4 5,
        swap 0 3 * swap 1 2 * swap 4 5,
        swap 0 1 * (swap 0 2 * swap 1 3) * swap 4 5,
        (swap 0 2 * swap 1 3) * swap 0 1 * swap 4 5 } := by
  decide

/-- Explicit 8-element carrier of `⟨Conj(A)⟩` in `exMainEg2A ⊔ exMainEg2B`. -/
def exMainEg2NormalClosureASet : Finset (Perm (Fin 6)) :=
  (ncASixBase ++ ncASixBase.map (· * swap (4 : Fin 6) 5)).toFinset

/-- Explicit unfolding formula for `exMainEg2NormalClosureASet`. -/
theorem exMainEg2NormalClosureASet_def :
    exMainEg2NormalClosureASet =
      { 1,
        swap (0 : Fin 6) 1,
        swap 2 3,
        swap 0 1 * swap 2 3,
        swap 4 5,
        swap 0 1 * swap 4 5,
        swap 2 3 * swap 4 5,
        swap 0 1 * swap 2 3 * swap 4 5 } := by
  decide

/-- Explicit 4-element carrier of `⟨Conj(B)⟩` in `exMainEg2A ⊔ exMainEg2B`. -/
def exMainEg2NormalClosureBSet : Finset (Perm (Fin 6)) :=
  { 1,
    swap (0 : Fin 6) 2 * swap 1 3,
    swap 0 1 * swap 2 3,
    swap 0 3 * swap 1 2 }

/-- Explicit unfolding formula for `exMainEg2NormalClosureBSet`. -/
theorem exMainEg2NormalClosureBSet_def :
    exMainEg2NormalClosureBSet =
      { 1,
        swap (0 : Fin 6) 2 * swap 1 3,
        swap 0 1 * swap 2 3,
        swap 0 3 * swap 1 2 } := by
  rfl

private theorem exMainEg2A_mem_iff (σ : Perm (Fin 6)) :
    σ ∈ exMainEg2A ↔
      σ = 1 ∨ σ = swap 0 1 ∨ σ = swap 4 5 ∨ σ = swap 0 1 * swap 4 5 := by
  let S : Subgroup (Perm (Fin 6)) :=
    { carrier := {σ | σ = 1 ∨ σ = swap 0 1 ∨ σ = swap 4 5 ∨ σ = swap 0 1 * swap 4 5}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro x y hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
      inv_mem' := by
        intro x hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide }
  have hle : exMainEg2A ≤ S := by
    rw [exMainEg2A_def, closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl exMainEg2GenA1_def)
    · exact Or.inr (Or.inr (Or.inl exMainEg2GenA2_def))
  constructor
  · exact fun h ↦ hle h
  · have h1 : swap (0 : Fin 6) 1 ∈ exMainEg2A := by
      rw [exMainEg2A_def, ← exMainEg2GenA1_def]
      exact subset_closure (Set.mem_insert _ _)
    have h2 : swap (4 : Fin 6) 5 ∈ exMainEg2A := by
      rw [exMainEg2A_def, ← exMainEg2GenA2_def]
      exact subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact h1
    · exact h2
    · exact mul_mem h1 h2

private theorem exMainEg2B_mem_iff (σ : Perm (Fin 6)) :
    σ ∈ exMainEg2B ↔ σ = 1 ∨ σ = swap 0 2 * swap 1 3 := by
  have hsq : exMainEg2GenB * exMainEg2GenB = 1 := by rw [exMainEg2GenB_def]; decide
  have hinv : exMainEg2GenB⁻¹ = exMainEg2GenB := inv_eq_of_mul_eq_one_right hsq
  have hnat : ∀ n : ℕ, exMainEg2GenB ^ n = 1 ∨ exMainEg2GenB ^ n = exMainEg2GenB := by
    intro n
    induction n with
    | zero => exact Or.inl (pow_zero _)
    | succ n ih =>
      rw [pow_succ]
      rcases ih with h | h
      · exact Or.inr (by rw [h, one_mul])
      · exact Or.inl (by rw [h, hsq])
  rw [exMainEg2B_def, mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | ofNat n =>
      simpa [exMainEg2GenB_def] using hnat n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, hinv]
      simpa [exMainEg2GenB_def] using hnat (n + 1)
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, by rw [zpow_one, exMainEg2GenB_def]⟩

private theorem exMainEg2JoinSet_one : (1 : Perm (Fin 6)) ∈ exMainEg2JoinSet := by
  decide

private theorem exMainEg2JoinSet_mul :
    ∀ x ∈ exMainEg2JoinSet, ∀ y ∈ exMainEg2JoinSet, x * y ∈ exMainEg2JoinSet := by
  decide

private theorem exMainEg2JoinSet_inv :
    ∀ x ∈ exMainEg2JoinSet, x⁻¹ ∈ exMainEg2JoinSet := by
  decide

/-- Membership characterization of `exMainEg2A ⊔ exMainEg2B`: its 16 elements are precisely
`exMainEg2JoinSet`. -/
theorem exMainEg2_mem_sup_iff (σ : Perm (Fin 6)) :
    σ ∈ exMainEg2A ⊔ exMainEg2B ↔ σ ∈ exMainEg2JoinSet := by
  let J : Subgroup (Perm (Fin 6)) :=
    { carrier := (exMainEg2JoinSet : Set (Perm (Fin 6)))
      one_mem' := exMainEg2JoinSet_one
      mul_mem' := fun hx hy ↦ exMainEg2JoinSet_mul _ hx _ hy
      inv_mem' := fun hx ↦ exMainEg2JoinSet_inv _ hx }
  have hle : exMainEg2A ⊔ exMainEg2B ≤ J := by
    refine sup_le ?_ ?_
    · intro x hx
      change x ∈ exMainEg2JoinSet
      rcases (exMainEg2A_mem_iff x).mp hx with rfl | rfl | rfl | rfl <;> decide
    · intro x hx
      change x ∈ exMainEg2JoinSet
      rcases (exMainEg2B_mem_iff x).mp hx with rfl | rfl <;> decide
  have ha1 : swap (0 : Fin 6) 1 ∈ exMainEg2A ⊔ exMainEg2B :=
    mem_sup_left ((exMainEg2A_mem_iff _).mpr (Or.inr (Or.inl rfl)))
  have ha2 : swap (4 : Fin 6) 5 ∈ exMainEg2A ⊔ exMainEg2B :=
    mem_sup_left ((exMainEg2A_mem_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have hb : swap (0 : Fin 6) 2 * swap 1 3 ∈ exMainEg2A ⊔ exMainEg2B :=
    mem_sup_right ((exMainEg2B_mem_iff _).mpr (Or.inr rfl))
  have hbase : ∀ x ∈ d4SixBase, x ∈ exMainEg2A ⊔ exMainEg2B := by
    have h23 : swap (2 : Fin 6) 3 ∈ exMainEg2A ⊔ exMainEg2B := by
      have heq : (swap (0 : Fin 6) 2 * swap 1 3) * swap 0 1 *
          (swap 0 2 * swap 1 3) = swap 2 3 := by decide
      rw [← heq]
      exact mul_mem (mul_mem hb ha1) hb
    have h0123 : swap (0 : Fin 6) 1 * swap 2 3 ∈ exMainEg2A ⊔ exMainEg2B := mul_mem ha1 h23
    have h0312 : swap (0 : Fin 6) 3 * swap 1 2 ∈ exMainEg2A ⊔ exMainEg2B := by
      have heq : (swap (0 : Fin 6) 1 * swap 2 3) * (swap 0 2 * swap 1 3) =
          swap 0 3 * swap 1 2 := by decide
      rw [← heq]
      exact mul_mem h0123 hb
    intro x hx
    simp only [d4SixBase, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact ha1
    · exact h23
    · exact h0123
    · exact hb
    · exact h0312
    · exact mul_mem ha1 hb
    · exact mul_mem hb ha1
  constructor
  · exact fun h ↦ hle h
  · intro h
    simp only [exMainEg2JoinSet, List.mem_toFinset, List.mem_append, List.mem_map] at h
    rcases h with hx | ⟨y, hy, rfl⟩
    · exact hbase σ hx
    · exact mul_mem (hbase y hy) ha2

private theorem exMainEg2NormalClosureASet_one :
    (1 : Perm (Fin 6)) ∈ exMainEg2NormalClosureASet := by
  decide

private theorem exMainEg2NormalClosureASet_mul :
    ∀ x ∈ exMainEg2NormalClosureASet, ∀ y ∈ exMainEg2NormalClosureASet,
      x * y ∈ exMainEg2NormalClosureASet := by
  decide

private theorem exMainEg2NormalClosureASet_inv :
    ∀ x ∈ exMainEg2NormalClosureASet, x⁻¹ ∈ exMainEg2NormalClosureASet := by
  decide

private theorem exMainEg2NormalClosureASet_conj :
    ∀ x ∈ exMainEg2NormalClosureASet, ∀ g ∈ exMainEg2JoinSet,
      g * x * g⁻¹ ∈ exMainEg2NormalClosureASet := by
  decide

/-- Characterization of `⟨Conj(A)⟩` in `exMainEg2A ⊔ exMainEg2B`: its elements are precisely
`exMainEg2NormalClosureASet`. -/
theorem exMainEg2_mem_normalClosure_A_iff (x : ↥(exMainEg2A ⊔ exMainEg2B)) :
    x ∈ normalClosureOfIn exMainEg2A (exMainEg2A ⊔ exMainEg2B) ↔
      (x : Perm (Fin 6)) ∈ exMainEg2NormalClosureASet := by
  let N : Subgroup ↥(exMainEg2A ⊔ exMainEg2B) :=
    { carrier := {y | (y : Perm (Fin 6)) ∈ exMainEg2NormalClosureASet}
      one_mem' := exMainEg2NormalClosureASet_one
      mul_mem' := fun hx hy ↦ exMainEg2NormalClosureASet_mul _ hx _ hy
      inv_mem' := fun hx ↦ exMainEg2NormalClosureASet_inv _ hx }
  have hN : N.Normal :=
    ⟨fun y hy g ↦ exMainEg2NormalClosureASet_conj _ hy _ ((exMainEg2_mem_sup_iff g.1).mp g.2)⟩
  have hle : normalClosureOfIn exMainEg2A (exMainEg2A ⊔ exMainEg2B) ≤ N := by
    rw [normalClosureOfIn_le_iff]
    intro y hy
    change (y : Perm (Fin 6)) ∈ exMainEg2NormalClosureASet
    rcases (exMainEg2A_mem_iff y.1).mp hy with h | h | h | h <;> (rw [h]; decide)
  constructor
  · exact fun h ↦ hle h
  · intro hx
    let a1 : ↥(exMainEg2A ⊔ exMainEg2B) :=
      ⟨swap 0 1, mem_sup_left ((exMainEg2A_mem_iff _).mpr (Or.inr (Or.inl rfl)))⟩
    let a2 : ↥(exMainEg2A ⊔ exMainEg2B) :=
      ⟨swap 4 5, mem_sup_left ((exMainEg2A_mem_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩
    let b0 : ↥(exMainEg2A ⊔ exMainEg2B) :=
      ⟨swap 0 2 * swap 1 3, mem_sup_right ((exMainEg2B_mem_iff _).mpr (Or.inr rfl))⟩
    have ha1 : a1 ∈ normalClosureOfIn exMainEg2A (exMainEg2A ⊔ exMainEg2B) :=
      subset_normalClosureOfIn ((exMainEg2A_mem_iff _).mpr (Or.inr (Or.inl rfl)))
    have ha2 : a2 ∈ normalClosureOfIn exMainEg2A (exMainEg2A ⊔ exMainEg2B) :=
      subset_normalClosureOfIn ((exMainEg2A_mem_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    have h23 : (⟨swap 2 3, (exMainEg2_mem_sup_iff _).mpr (by decide)⟩ :
        ↥(exMainEg2A ⊔ exMainEg2B)) ∈
        normalClosureOfIn exMainEg2A (exMainEg2A ⊔ exMainEg2B) := by
      have heq : b0 * a1 * b0⁻¹ =
          (⟨swap 2 3, (exMainEg2_mem_sup_iff _).mpr (by decide)⟩ :
            ↥(exMainEg2A ⊔ exMainEg2B)) := by
        apply Subtype.ext; decide
      rw [← heq]
      exact Subgroup.Normal.conj_mem (self := instNormalNormalClosureOfIn _ _) _ ha1 b0
    have hbase : ∀ y : ↥(exMainEg2A ⊔ exMainEg2B), (y : Perm (Fin 6)) ∈ ncASixBase →
        y ∈ normalClosureOfIn exMainEg2A (exMainEg2A ⊔ exMainEg2B) := by
      intro y hy
      simp only [ncASixBase, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h | h
      · exact (Subtype.ext h : y = 1) ▸ one_mem _
      · exact (Subtype.ext h : y = a1) ▸ ha1
      · exact (Subtype.ext h : y = ⟨swap 2 3, (exMainEg2_mem_sup_iff _).mpr (by decide)⟩) ▸ h23
      · have heq : y = a1 * ⟨swap 2 3, (exMainEg2_mem_sup_iff _).mpr (by decide)⟩ :=
          Subtype.ext h
        exact heq ▸ mul_mem ha1 h23
    simp only [exMainEg2NormalClosureASet, List.mem_toFinset, List.mem_append, List.mem_map] at hx
    rcases hx with h | ⟨z, hz, hzx⟩
    · exact hbase x h
    · have hzJ : z ∈ exMainEg2A ⊔ exMainEg2B := by
        rw [exMainEg2_mem_sup_iff]
        simp only [ncASixBase, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> decide
      have heq : x = ⟨z, hzJ⟩ * a2 := Subtype.ext hzx.symm
      exact heq ▸ mul_mem (hbase ⟨z, hzJ⟩ hz) ha2

private theorem exMainEg2NormalClosureBSet_one :
    (1 : Perm (Fin 6)) ∈ exMainEg2NormalClosureBSet := by
  decide

private theorem exMainEg2NormalClosureBSet_mul :
    ∀ x ∈ exMainEg2NormalClosureBSet, ∀ y ∈ exMainEg2NormalClosureBSet,
      x * y ∈ exMainEg2NormalClosureBSet := by
  decide

private theorem exMainEg2NormalClosureBSet_inv :
    ∀ x ∈ exMainEg2NormalClosureBSet, x⁻¹ ∈ exMainEg2NormalClosureBSet := by
  decide

private theorem exMainEg2NormalClosureBSet_conj :
    ∀ x ∈ exMainEg2NormalClosureBSet, ∀ g ∈ exMainEg2JoinSet,
      g * x * g⁻¹ ∈ exMainEg2NormalClosureBSet := by
  decide

/-- Characterization of `⟨Conj(B)⟩` in `exMainEg2A ⊔ exMainEg2B`: its elements are precisely
`exMainEg2NormalClosureBSet`. -/
theorem exMainEg2_mem_normalClosure_B_iff (x : ↥(exMainEg2A ⊔ exMainEg2B)) :
    x ∈ normalClosureOfIn exMainEg2B (exMainEg2A ⊔ exMainEg2B) ↔
      (x : Perm (Fin 6)) ∈ exMainEg2NormalClosureBSet := by
  let N : Subgroup ↥(exMainEg2A ⊔ exMainEg2B) :=
    { carrier := {y | (y : Perm (Fin 6)) ∈ exMainEg2NormalClosureBSet}
      one_mem' := exMainEg2NormalClosureBSet_one
      mul_mem' := fun hx hy ↦ exMainEg2NormalClosureBSet_mul _ hx _ hy
      inv_mem' := fun hx ↦ exMainEg2NormalClosureBSet_inv _ hx }
  have hN : N.Normal :=
    ⟨fun y hy g ↦ exMainEg2NormalClosureBSet_conj _ hy _ ((exMainEg2_mem_sup_iff g.1).mp g.2)⟩
  have hle : normalClosureOfIn exMainEg2B (exMainEg2A ⊔ exMainEg2B) ≤ N := by
    rw [normalClosureOfIn_le_iff]
    intro y hy
    change (y : Perm (Fin 6)) ∈ exMainEg2NormalClosureBSet
    rcases (exMainEg2B_mem_iff y.1).mp hy with h | h <;> (rw [h]; decide)
  constructor
  · exact fun h ↦ hle h
  · intro hx
    let a1 : ↥(exMainEg2A ⊔ exMainEg2B) :=
      ⟨swap 0 1, mem_sup_left ((exMainEg2A_mem_iff _).mpr (Or.inr (Or.inl rfl)))⟩
    let b0 : ↥(exMainEg2A ⊔ exMainEg2B) :=
      ⟨swap 0 2 * swap 1 3, mem_sup_right ((exMainEg2B_mem_iff _).mpr (Or.inr rfl))⟩
    have hb0 : b0 ∈ normalClosureOfIn exMainEg2B (exMainEg2A ⊔ exMainEg2B) :=
      subset_normalClosureOfIn ((exMainEg2B_mem_iff _).mpr (Or.inr rfl))
    have hbconj : a1 * b0 * a1⁻¹ ∈ normalClosureOfIn exMainEg2B (exMainEg2A ⊔ exMainEg2B) :=
      Subgroup.Normal.conj_mem (self := instNormalNormalClosureOfIn _ _) _ hb0 a1
    have hbconj_eq : ((a1 * b0 * a1⁻¹ : ↥(exMainEg2A ⊔ exMainEg2B)) : Perm (Fin 6)) =
        swap 0 3 * swap 1 2 := by
      decide
    have hbprod_eq : ((b0 * (a1 * b0 * a1⁻¹) : ↥(exMainEg2A ⊔ exMainEg2B)) : Perm (Fin 6)) =
        swap 0 1 * swap 2 3 := by
      decide
    rw [exMainEg2NormalClosureBSet_def] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h1 | hb | h0123 | h0312
    · exact (Subtype.ext h1 : x = 1) ▸ one_mem _
    · exact (Subtype.ext hb : x = b0) ▸ hb0
    · exact (Subtype.ext (h0123.trans hbprod_eq.symm) : x = b0 * (a1 * b0 * a1⁻¹)) ▸
        mul_mem hb0 hbconj
    · exact (Subtype.ext (h0312.trans hbconj_eq.symm) : x = a1 * b0 * a1⁻¹) ▸ hbconj

/-- The subgroups `exMainEg2A` and `exMainEg2B` are mutually separated inside their join. -/
theorem exMainEg2_separated :
    IsSeparatedFrom exMainEg2A exMainEg2B ∧ IsSeparatedFrom exMainEg2B exMainEg2A := by
  constructor
  · rw [isSeparatedFrom_iff, eq_bot_iff]
    intro x ⟨hxA, hxNB⟩
    have hxBset : (x : Perm (Fin 6)) ∈ exMainEg2NormalClosureBSet :=
      (exMainEg2_mem_normalClosure_B_iff x).mp hxNB
    rcases (exMainEg2A_mem_iff x.1).mp hxA with h1 | h2 | h3 | h4
    · exact mem_bot.mpr (Subtype.ext h1)
    · exfalso; rw [h2, exMainEg2NormalClosureBSet_def] at hxBset; revert hxBset; decide
    · exfalso; rw [h3, exMainEg2NormalClosureBSet_def] at hxBset; revert hxBset; decide
    · exfalso; rw [h4, exMainEg2NormalClosureBSet_def] at hxBset; revert hxBset; decide
  · rw [← inf_normalClosureOfIn_left_eq_bot_iff, eq_bot_iff]
    intro x ⟨hxB, hxNA⟩
    have hxAset : (x : Perm (Fin 6)) ∈ exMainEg2NormalClosureASet :=
      (exMainEg2_mem_normalClosure_A_iff x).mp hxNA
    rcases (exMainEg2B_mem_iff x.1).mp hxB with h1 | h2
    · exact mem_bot.mpr (Subtype.ext h1)
    · exfalso; rw [h2] at hxAset; revert hxAset; decide

/-- The endomorphism of `exMainEg2A` swapping `(1 2)` and `(5 6)` and fixing `(1 2)(5 6)`. -/
def exMainEg2SwapEnd : exMainEg2A →* exMainEg2A where
  toFun a :=
    ⟨if a.1 = swap 0 1 then swap 4 5
      else if a.1 = swap 4 5 then swap 0 1
      else a.1, by
      rcases (exMainEg2A_mem_iff a.1).mp a.2 with h | h | h | h <;>
        (rw [h]; split_ifs <;>
          exact (exMainEg2A_mem_iff _).mpr (by decide))⟩
  map_one' := by
    apply Subtype.ext
    change (if (1 : Perm (Fin 6)) = swap 0 1 then swap 4 5
      else if (1 : Perm (Fin 6)) = swap 4 5 then swap 0 1 else 1) = 1
    decide
  map_mul' a b := by
    apply Subtype.ext
    rcases (exMainEg2A_mem_iff a.1).mp a.2 with ha | ha | ha | ha <;>
    rcases (exMainEg2A_mem_iff b.1).mp b.2 with hb | hb | hb | hb <;>
    · change (if a.1 * b.1 = swap 0 1 then swap 4 5
        else if a.1 * b.1 = swap 4 5 then swap 0 1 else a.1 * b.1) =
        (if a.1 = swap 0 1 then swap 4 5
          else if a.1 = swap 4 5 then swap 0 1 else a.1) *
        (if b.1 = swap 0 1 then swap 4 5
          else if b.1 = swap 4 5 then swap 0 1 else b.1)
      rw [ha, hb]
      decide

/-- Explicit unfolding formula for `exMainEg2SwapEnd`. -/
theorem exMainEg2SwapEnd_def (a : exMainEg2A) :
    (exMainEg2SwapEnd a : Perm (Fin 6)) =
      if (a : Perm (Fin 6)) = swap 0 1 then swap 4 5
      else if (a : Perm (Fin 6)) = swap 4 5 then swap 0 1
      else (a : Perm (Fin 6)) := by
  rfl

/-- Evaluation of `exMainEg2SwapEnd` on the generator `(1 2)`. -/
@[simp]
theorem exMainEg2SwapEnd_apply_left (h : swap (0 : Fin 6) 1 ∈ exMainEg2A) :
    (exMainEg2SwapEnd ⟨swap (0 : Fin 6) 1, h⟩ : Perm (Fin 6)) = swap 4 5 := by
  simp [exMainEg2SwapEnd_def]

/-- Evaluation of `exMainEg2SwapEnd` on the generator `(5 6)`. -/
@[simp]
theorem exMainEg2SwapEnd_apply_right (h : swap (4 : Fin 6) 5 ∈ exMainEg2A) :
    (exMainEg2SwapEnd ⟨swap (4 : Fin 6) 5, h⟩ : Perm (Fin 6)) = swap 0 1 := by
  have h1 : swap (4 : Fin 6) 5 ≠ swap 0 1 := by clear h; decide
  simp [exMainEg2SwapEnd_def, h1]

/-- Evaluation of `exMainEg2SwapEnd` on `(1 2)(5 6)`. -/
@[simp]
theorem exMainEg2SwapEnd_apply_mul (h : swap (0 : Fin 6) 1 * swap 4 5 ∈ exMainEg2A) :
    (exMainEg2SwapEnd ⟨swap (0 : Fin 6) 1 * swap 4 5, h⟩ : Perm (Fin 6)) =
      swap 0 1 * swap 4 5 := by
  have h1 : swap (0 : Fin 6) 1 * swap 4 5 ≠ swap 0 1 := by clear h; decide
  have h2 : swap (0 : Fin 6) 1 * swap 4 5 ≠ swap 4 5 := by clear h; decide
  simp [exMainEg2SwapEnd_def, h1, h2]

/-- The mutually separated subgroups `exMainEg2A` and `exMainEg2B` of `Perm (Fin 6)` are not
independent (Example `\label{mainEg2}`). -/
theorem exMainEg2_not_isIndependent : ¬ IsIndependent exMainEg2A exMainEg2B := by
  intro hind
  have hcomp := (isIndependent_iff exMainEg2A exMainEg2B).mp hind
    exMainEg2SwapEnd (MonoidHom.id exMainEg2B)
  obtain ⟨γ, hA, hB⟩ := (isJoinCompatible_iff _ _ _ _).mp hcomp
  let a2 : exMainEg2A := ⟨swap 4 5, (exMainEg2A_mem_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let b0 : exMainEg2B := ⟨swap 0 2 * swap 1 3, (exMainEg2B_mem_iff _).mpr (Or.inr rfl)⟩
  let a2J : ↥(exMainEg2A ⊔ exMainEg2B) := inclusion le_sup_left a2
  let b0J : ↥(exMainEg2A ⊔ exMainEg2B) := inclusion le_sup_right b0
  have hcomm : a2J * b0J = b0J * a2J := by
    apply Subtype.ext
    decide
  have hγcomm := congrArg (fun z : ↥(exMainEg2A ⊔ exMainEg2B) ↦ (γ z : Perm (Fin 6))) hcomm
  have hγa2 : (γ a2J : Perm (Fin 6)) = swap 0 1 := by
    have h1 := DFunLike.congr_fun hA a2
    have h2 : (γ a2J : Perm (Fin 6)) = (exMainEg2SwapEnd a2 : Perm (Fin 6)) :=
      congrArg Subtype.val h1
    rw [h2]
    exact exMainEg2SwapEnd_apply_right _
  have hγb0 : (γ b0J : Perm (Fin 6)) = swap 0 2 * swap 1 3 := by
    have h1 := DFunLike.congr_fun hB b0
    exact congrArg Subtype.val h1
  simp only [map_mul, Subgroup.coe_mul, hγa2, hγb0] at hγcomm
  revert hγcomm
  decide

end ExampleMainEg2

section RemarkThree

/-- Subgroup `A = ⟨(1 2)⟩` in `Perm (Fin 4)` from Remark 3. -/
def remark3A : Subgroup (Perm (Fin 4)) :=
  zpowers (swap (0 : Fin 4) 1)

/-- Explicit unfolding formula for `remark3A`. -/
theorem remark3A_def : remark3A = zpowers (swap (0 : Fin 4) 1) := by
  rfl

/-- Subgroup `A' = ⟨(1 3)⟩` in `Perm (Fin 4)` from Remark 3. -/
def remark3A' : Subgroup (Perm (Fin 4)) :=
  zpowers (swap (0 : Fin 4) 2)

/-- Explicit unfolding formula for `remark3A'`. -/
theorem remark3A'_def : remark3A' = zpowers (swap (0 : Fin 4) 2) := by
  rfl

/-- Subgroup `B = B' = ⟨(3 4)⟩` in `Perm (Fin 4)` from Remark 3. -/
def remark3B : Subgroup (Perm (Fin 4)) :=
  zpowers (swap (2 : Fin 4) 3)

/-- Explicit unfolding formula for `remark3B`. -/
theorem remark3B_def : remark3B = zpowers (swap (2 : Fin 4) 3) := by
  rfl

private theorem mem_zpowers_swap4 (i j : Fin 4) (σ : Perm (Fin 4)) :
    σ ∈ zpowers (swap i j) ↔ σ = 1 ∨ σ = swap i j := by
  have hsq : swap i j * swap i j = 1 := by simp [swap_mul_self]
  have hinv : (swap i j)⁻¹ = swap i j := inv_eq_of_mul_eq_one_right hsq
  have hnat : ∀ n : ℕ, swap i j ^ n = 1 ∨ swap i j ^ n = swap i j := by
    intro n
    induction n with
    | zero => exact Or.inl (pow_zero _)
    | succ n ih =>
      rw [pow_succ]
      rcases ih with h | h
      · exact Or.inr (by rw [h, one_mul])
      · exact Or.inl (by rw [h, hsq])
  rw [mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | ofNat n => exact hnat n
    | negSucc n =>
      have h : swap i j ^ Int.negSucc n = swap i j ^ (n + 1) := by
        rw [zpow_negSucc, ← inv_pow, hinv]
      exact h ▸ hnat (n + 1)
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

private theorem mem_remark3A_iff (σ : Perm (Fin 4)) :
    σ ∈ remark3A ↔ σ = 1 ∨ σ = swap 0 1 := by
  rw [remark3A_def, mem_zpowers_swap4]

private theorem mem_remark3A'_iff (σ : Perm (Fin 4)) :
    σ ∈ remark3A' ↔ σ = 1 ∨ σ = swap 0 2 := by
  rw [remark3A'_def, mem_zpowers_swap4]

private theorem mem_remark3B_iff (σ : Perm (Fin 4)) :
    σ ∈ remark3B ↔ σ = 1 ∨ σ = swap 2 3 := by
  rw [remark3B_def, mem_zpowers_swap4]

/-- Remark 3 (line 728): subgroup independence is not invariant under abstract group isomorphism
of the two factors. In `Perm (Fin 4)`, `remark3A ≃* remark3A'` and `remark3B ≃* remark3B`,
`IsIndependent remark3A remark3B`, yet `¬ IsIndependent remark3A' remark3B`. -/
theorem remark3_not_iso_invariant :
    Nonempty (remark3A ≃* remark3A') ∧
      Nonempty (remark3B ≃* remark3B) ∧
      IsIndependent remark3A remark3B ∧
      ¬ IsIndependent remark3A' remark3B := by
  have hiso : Nonempty (remark3A ≃* remark3A') := by
    refine ⟨{ toFun := fun x ↦
                ⟨if x.1 = 1 then 1 else swap 0 2, by
                  rw [mem_remark3A'_iff]
                  split_ifs <;> simp⟩
              invFun := fun y ↦
                ⟨if y.1 = 1 then 1 else swap 0 1, by
                  rw [mem_remark3A_iff]
                  split_ifs <;> simp⟩
              left_inv := fun x ↦ by
                apply Subtype.ext
                have hx := (mem_remark3A_iff x.1).mp x.2
                change (if (if x.1 = 1 then (1 : Perm (Fin 4)) else swap 0 2) = 1
                  then 1 else swap 0 1) = x.1
                rcases hx with h | h <;> (rw [h]; decide)
              right_inv := fun y ↦ by
                apply Subtype.ext
                have hy := (mem_remark3A'_iff y.1).mp y.2
                change (if (if y.1 = 1 then (1 : Perm (Fin 4)) else swap 0 1) = 1
                  then 1 else swap 0 2) = y.1
                rcases hy with h | h <;> (rw [h]; decide)
              map_mul' := fun x y ↦ by
                apply Subtype.ext
                have hx := (mem_remark3A_iff x.1).mp x.2
                have hy := (mem_remark3A_iff y.1).mp y.2
                change (if x.1 * y.1 = 1 then (1 : Perm (Fin 4)) else swap 0 2) =
                  (if x.1 = 1 then 1 else swap 0 2) * (if y.1 = 1 then 1 else swap 0 2)
                rcases hx with hx | hx <;> rcases hy with hy | hy <;> (rw [hx, hy]; decide) }⟩
  have hind : IsIndependent remark3A remark3B := by
    refine isIndependent_of_disjoint_commute ?_ ?_
    · rw [eq_bot_iff]
      rintro x ⟨hxA, hxB⟩
      have hxA' := (mem_remark3A_iff x).mp hxA
      have hxB' := (mem_remark3B_iff x).mp hxB
      rcases hxA' with rfl | rfl
      · rfl
      · rcases hxB' with h | h <;> exact absurd h (by decide)
    · intro a ha b hb
      have ha' := (mem_remark3A_iff a).mp ha
      have hb' := (mem_remark3B_iff b).mp hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide
  have hnotind : ¬ IsIndependent remark3A' remark3B := by
    have ha : swap (0 : Fin 4) 2 ∈ remark3A' := by
      rw [remark3A'_def]; exact mem_zpowers _
    have hb : swap (2 : Fin 4) 3 ∈ remark3B := by
      rw [remark3B_def]; exact mem_zpowers _
    have hfin : IsOfFinOrder (swap (0 : Fin 4) 2 * swap 2 3) := isOfFinOrder_of_finite _
    have hordA : orderOf (swap (0 : Fin 4) 2) = 2 := by
      refine orderOf_eq_prime ?_ (by decide)
      decide
    have hordAB : orderOf (swap (0 : Fin 4) 2 * swap 2 3) = 3 := by
      refine orderOf_eq_prime ?_ (by decide)
      decide
    exact not_isIndependent_of_orderOf_not_dvd ha hb hfin (Or.inl (by rw [hordA, hordAB]; decide))
  exact ⟨hiso, ⟨MulEquiv.refl _⟩, hind, hnotind⟩

end RemarkThree

section TightnessAnalysis

variable {G : Type*} [Group G]

/-- Section 4 tightness analysis (line 730): if the normal closures of `A` and `B` inside
`A ⊔ B` intersect trivially, then every `a ∈ A` and `b ∈ B` commute (via the commutator
`a * b * a⁻¹ * b⁻¹ ∈ ⟨Conj(A)⟩ ∩ ⟨Conj(B)⟩`). -/
theorem commute_of_normalClosures_disjoint {A B : Subgroup G}
    (h : normalClosureOfIn A (A ⊔ B) ⊓ normalClosureOfIn B (A ⊔ B) = ⊥) :
    ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
  intro a ha b hb
  let aJ : ↥(A ⊔ B) := ⟨a, mem_sup_left ha⟩
  let bJ : ↥(A ⊔ B) := ⟨b, mem_sup_right hb⟩
  have hcommA : aJ * bJ * aJ⁻¹ * bJ⁻¹ ∈ normalClosureOfIn A (A ⊔ B) := by
    have h1 : aJ ∈ normalClosureOfIn A (A ⊔ B) := subset_normalClosureOfIn ha
    have h2 : bJ * aJ⁻¹ * bJ⁻¹ ∈ normalClosureOfIn A (A ⊔ B) :=
      Subgroup.Normal.conj_mem (self := instNormalNormalClosureOfIn A (A ⊔ B)) aJ⁻¹ (inv_mem h1) bJ
    have heq : aJ * (bJ * aJ⁻¹ * bJ⁻¹) = aJ * bJ * aJ⁻¹ * bJ⁻¹ := by
      simp [mul_assoc]
    exact heq ▸ mul_mem h1 h2
  have hcommB : aJ * bJ * aJ⁻¹ * bJ⁻¹ ∈ normalClosureOfIn B (A ⊔ B) := by
    have h1 : bJ ∈ normalClosureOfIn B (A ⊔ B) := subset_normalClosureOfIn hb
    have h2 : aJ * bJ * aJ⁻¹ ∈ normalClosureOfIn B (A ⊔ B) :=
      Subgroup.Normal.conj_mem (self := instNormalNormalClosureOfIn B (A ⊔ B)) bJ h1 aJ
    exact mul_mem h2 (inv_mem h1)
  have hbot : aJ * bJ * aJ⁻¹ * bJ⁻¹ = 1 := by
    have hmem : aJ * bJ * aJ⁻¹ * bJ⁻¹ ∈
        normalClosureOfIn A (A ⊔ B) ⊓ normalClosureOfIn B (A ⊔ B) := ⟨hcommA, hcommB⟩
    rw [h] at hmem
    exact mem_bot.mp hmem
  have hval : a * b * a⁻¹ * b⁻¹ = 1 := congrArg Subtype.val hbot
  calc
    a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by simp [mul_assoc]
    _ = 1 * (b * a) := by rw [hval]
    _ = b * a := one_mul _

/-- Section 4 tightness analysis (lines 730–736): if `⟨Conj(A)⟩ ∩ ⟨Conj(B)⟩ = {e}` inside
`A ⊔ B`, then `A` and `B` are normal in `A ⊔ B` and independent (showing that disjoint normal
closures is a sufficient, though by `exMainEg_normalClosures_nontrivial_inf` not necessary,
condition for independence). -/
theorem isIndependent_of_normalClosures_disjoint {A B : Subgroup G}
    (h : normalClosureOfIn A (A ⊔ B) ⊓ normalClosureOfIn B (A ⊔ B) = ⊥) :
    (A.subgroupOf (A ⊔ B)).Normal ∧ (B.subgroupOf (A ⊔ B)).Normal ∧ IsIndependent A B := by
  have hcomm := commute_of_normalClosures_disjoint h
  have hdisj : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxA, hxB⟩
    let xJ : ↥(A ⊔ B) := ⟨x, mem_sup_left hxA⟩
    have hxmem : xJ ∈ normalClosureOfIn A (A ⊔ B) ⊓ normalClosureOfIn B (A ⊔ B) :=
      ⟨subset_normalClosureOfIn hxA, subset_normalClosureOfIn hxB⟩
    rw [h] at hxmem
    exact congrArg Subtype.val (mem_bot.mp hxmem)
  have hnorm := normal_in_join_of_commute hcomm
  exact ⟨hnorm.1, hnorm.2, isIndependent_of_disjoint_commute hdisj hcomm⟩

end TightnessAnalysis

end Papers.arxiv_2603_11309
