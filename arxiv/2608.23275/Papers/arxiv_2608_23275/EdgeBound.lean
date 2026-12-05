module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Wu, Stefan Grünewald, "On the maximum
   size of 2-weakly compatible split systems", arXiv:2608.23275,
   https://arxiv.org/abs/2608.23275. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23275.SecondCharge
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Edge Bound for Split Digraphs (Theorem 2)

This module formalizes the 3-split and 4-split counting bounds (`\mathcal{A}_3`, `\mathcal{A}_4`,
and the auxiliary pair graphs `G_{x_1, x_2}`) together with Theorem 2
from Section 3 of Wu and Grünewald (`arXiv:2608.23275v1`) under standard Lean axioms:

* `Papers.arxiv_2608_23275.splitSizeThreeFamily`,
  `Papers.arxiv_2608_23275.splitSizeFourFamily`: the collections `\mathcal{A}_3` and
  `\mathcal{A}_4` of 3-subsets and 4-subsets of `X` arising as parts of splits in `S`.
* `Papers.arxiv_2608_23275.card_splitSizeThreeFamily_le`: `#\mathcal{A}_3 ≤ Nat.choose (#X) 2`.
* `Papers.arxiv_2608_23275.card_splitSizeFourFamily_le`:
  `6 * #\mathcal{A}_4 ≤ 7 * Nat.choose (#X) 2`.
* `Papers.arxiv_2608_23275.arcCount_splitDigraph_le_five_halves_add`,
  `exists_const_arcCount_splitDigraph_le`: Theorem 2, `#E ≤ (5 / 2) * #V + (25 / 24) * (#X)^2`
  for `6 ≤ #X`.

## Source correspondence

`2-wc_0726.tex`:

* Section 3, Theorem 2 (, L125–130, L304–357):
  `splitSizeThreeFamily`, `splitSizeFourFamily`, `card_splitSizeThreeFamily_le`,
  `card_splitSizeFourFamily_le`, `arcCount_splitDigraph_le_five_halves_add`,
  `exists_const_arcCount_splitDigraph_le`.

## Formalization Notes

* Section 3, proof of Theorem 2 (L327): the paper writes `C_1(A) ≥ min{0, 5 - d(A)}` for all
  `A ∈ V`, yielding `-(n + 1)(n - 6)` on `#A ∈ {0, 1, n - 1}`. A vertex with `#A ∈ {0, 1, n - 1}`
  and `d(A) = n - 1` can still have `d^+(A) = 1` or `d^-(A) = 1` and lose 1 unit of charge in
  Step 1, giving the sharp lower bound `C_1(A) ≥ min{0, 4 - d(A)} ≥ -(n - 5)` (from
  `min_four_sub_deg_le_charge₁`). Summing `-(n + 1)(n - 5) - (13/6) * C(n, 2)` equals
  `-(25/12) n^2 + (61/12) n + 5 > -(25/12) n^2`, so the same constant `c = 25 / 24` still holds.
-/

open Finset Function

namespace Papers.arxiv_2608_23275

public section

section SmallSplitFamilies

variable {α : Type*} [DecidableEq α]

/-- The family `\mathcal{A}_3` of all 3-subsets `A ⊆ X` such that `A | (X \ A) ∈ S`. -/
def splitSizeThreeFamily {X : Finset α} (S : SplitSystem X) : Finset (Finset α) :=
  (X.powersetCard 3).filter fun A ↦ ∃ h : A ⊆ X, Split.ofSubset X A h ∈ S

/-- Definitional unfolding of `splitSizeThreeFamily`. -/
lemma splitSizeThreeFamily_def {X : Finset α} (S : SplitSystem X) :
    splitSizeThreeFamily S =
      (X.powersetCard 3).filter fun A ↦ ∃ h : A ⊆ X, Split.ofSubset X A h ∈ S := by
  rfl

/-- Membership characterization of `splitSizeThreeFamily`. -/
@[simp]
theorem mem_splitSizeThreeFamily {X : Finset α} {S : SplitSystem X} {A : Finset α} :
    A ∈ splitSizeThreeFamily S ↔ ∃ h : A ⊆ X, #A = 3 ∧ Split.ofSubset X A h ∈ S := by
  rw [splitSizeThreeFamily_def, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨hA, hcard⟩, _, hs⟩ ↦ ⟨hA, hcard, hs⟩,
    fun ⟨hA, hcard, hs⟩ ↦ ⟨⟨hA, hcard⟩, hA, hs⟩⟩

/-- The family `\mathcal{A}_4` of all 4-subsets `A ⊆ X` such that `A | (X \ A) ∈ S`. -/
def splitSizeFourFamily {X : Finset α} (S : SplitSystem X) : Finset (Finset α) :=
  (X.powersetCard 4).filter fun A ↦ ∃ h : A ⊆ X, Split.ofSubset X A h ∈ S

/-- Definitional unfolding of `splitSizeFourFamily`. -/
lemma splitSizeFourFamily_def {X : Finset α} (S : SplitSystem X) :
    splitSizeFourFamily S =
      (X.powersetCard 4).filter fun A ↦ ∃ h : A ⊆ X, Split.ofSubset X A h ∈ S := by
  rfl

/-- Membership characterization of `splitSizeFourFamily`. -/
@[simp]
theorem mem_splitSizeFourFamily {X : Finset α} {S : SplitSystem X} {A : Finset α} :
    A ∈ splitSizeFourFamily S ↔ ∃ h : A ⊆ X, #A = 4 ∧ Split.ofSubset X A h ∈ S := by
  rw [splitSizeFourFamily_def, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨hA, hcard⟩, _, hs⟩ ↦ ⟨hA, hcard, hs⟩,
    fun ⟨hA, hcard, hs⟩ ↦ ⟨⟨hA, hcard⟩, hA, hs⟩⟩

private lemma mem_restrict_six_of_ofSubset {X Y Z A : Finset α} {S : SplitSystem X}
    (hA : A ⊆ X) (hs : Split.ofSubset X A hA ∈ S) (hY : Y ⊆ X) (hZ : Z ⊆ Y)
    (hmatch : ∀ w ∈ Y, w ∈ A ↔ w ∈ Z) :
    Split.ofSubset Y Z hZ ∈ S.restrict hY := by
  rw [SplitSystem.mem_restrict]
  refine ⟨Split.ofSubset X A hA, hs, ?_⟩
  rw [Split.restrict_ofSubset]
  congr 1
  ext w
  simp only [mem_inter]
  exact ⟨fun ⟨hwA, hwY⟩ ↦ (hmatch w hwY).mp hwA,
    fun hwZ ↦ ⟨(hmatch w (hZ hwZ)).mpr hwZ, hZ hwZ⟩⟩

private lemma not_four_ofSubset_of_mem_iff {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible)
    {A₁ A₂ A₃ A₄ : Finset α}
    (hA₁ : A₁ ⊆ X) (hA₂ : A₂ ⊆ X) (hA₃ : A₃ ⊆ X) (hA₄ : A₄ ⊆ X)
    (hs₁ : Split.ofSubset X A₁ hA₁ ∈ S) (hs₂ : Split.ofSubset X A₂ hA₂ ∈ S)
    (hs₃ : Split.ofSubset X A₃ hA₃ ∈ S) (hs₄ : Split.ofSubset X A₄ hA₄ ∈ S)
    {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∈ X) (hv : v ∈ X)
    (hz₁ : z₁ ∈ X) (hz₂ : z₂ ∈ X) (hz₃ : z₃ ∈ X) (hz₄ : z₄ ∈ X)
    (hnd : [u, v, z₁, z₂, z₃, z₄].Nodup)
    (hm₁ : ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
      w ∈ A₁ ↔ w ∈ ({u, v, z₁} : Finset α))
    (hm₂ : ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
      w ∈ A₂ ↔ w ∈ ({u, v, z₂} : Finset α))
    (hm₃ : ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
      w ∈ A₃ ↔ w ∈ ({u, v, z₃} : Finset α))
    (hm₄ : ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
      w ∈ A₄ ↔ w ∈ ({u, v, z₄} : Finset α)) :
    False := by
  rw [SplitSystem.isTwoWeaklyCompatible_iff_not_exists_six] at hS
  apply hS
  let Y : Finset α := {u, v, z₁, z₂, z₃, z₄}
  have hY : Y ⊆ X := by
    intro w hw
    simp only [Y, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨u, v, z₁, z₂, z₃, z₄, hu, hv, hz₁, hz₂, hz₃, hz₄, hnd, ?_, ?_, ?_, ?_⟩
  · exact mem_restrict_six_of_ofSubset hA₁ hs₁ hY (by simp [Y]) hm₁
  · exact mem_restrict_six_of_ofSubset hA₂ hs₂ hY (by simp [Y]) hm₂
  · exact mem_restrict_six_of_ofSubset hA₃ hs₃ hY (by simp [Y]) hm₃
  · exact mem_restrict_six_of_ofSubset hA₄ hs₄ hY (by simp [Y]) hm₄

private lemma exists_other_of_card_two {e : Finset α} {v : α} (he : #e = 2) (hv : v ∈ e) :
    ∃ y : α, y ∈ e ∧ y ≠ v ∧ e = {v, y} := by
  have hcard : #(e.erase v) = 1 := by
    rw [card_erase_of_mem hv, he]
  obtain ⟨y, hy⟩ := card_eq_one.mp hcard
  have hym : y ∈ e.erase v := hy ▸ mem_singleton_self y
  rcases mem_erase.mp hym with ⟨hyv, hye⟩
  refine ⟨y, hye, hyv, ?_⟩
  rw [← insert_erase hv, hy]

private lemma exists_third_of_subset_card_three {p A : Finset α} (hp : #p = 2) (hA : #A = 3)
    (hpA : p ⊆ A) :
    ∃ y : α, y ∈ A \ p ∧ A = insert y p := by
  have hcard : #(A \ p) = 1 := by
    rw [card_sdiff_of_subset hpA, hA, hp]
  obtain ⟨y, hy⟩ := card_eq_one.mp hcard
  have hym : y ∈ A \ p := hy ▸ mem_singleton_self y
  refine ⟨y, hym, ?_⟩
  have hu : (A \ p) ∪ p = A := sdiff_union_of_subset hpA
  rw [hy, singleton_union] at hu
  exact hu.symm

private lemma nodup_four_of_pair_eq {y₁ y₂ y₃ y₄ : α} {p : Finset α}
    (hnd : [insert y₁ p, insert y₂ p, insert y₃ p, insert y₄ p].Nodup) :
    [y₁, y₂, y₃, y₄].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd ⊢
  rcases hnd with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  exact ⟨⟨fun h ↦ h12 (h ▸ rfl), fun h ↦ h13 (h ▸ rfl), fun h ↦ h14 (h ▸ rfl)⟩,
    ⟨fun h ↦ h23 (h ▸ rfl), fun h ↦ h24 (h ▸ rfl)⟩, fun h ↦ h34 (h ▸ rfl)⟩

private lemma card_splitSizeThreeFamily_filter_le_three {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) {p : Finset α} (hp : p ∈ X.powersetCard 2) :
    #((splitSizeThreeFamily S).filter (fun A ↦ p ⊆ A)) ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ #((splitSizeThreeFamily S).filter (fun A ↦ p ⊆ A)) := by omega
  obtain ⟨A₁, A₂, A₃, A₄, h1, h2, h3, h4m, hndA⟩ := exists_four_of_four_le_card h4
  rcases mem_powersetCard.mp hp with ⟨hpX, hpcard⟩
  obtain ⟨x₁, x₂, hx₁, hx₂, hx12⟩ := exists_two_of_two_le_card (by omega : 2 ≤ #p)
  rcases mem_filter.mp h1 with ⟨h1fam, hpA₁⟩
  rcases mem_filter.mp h2 with ⟨h2fam, hpA₂⟩
  rcases mem_filter.mp h3 with ⟨h3fam, hpA₃⟩
  rcases mem_filter.mp h4m with ⟨h4fam, hpA₄⟩
  rcases mem_splitSizeThreeFamily.mp h1fam with ⟨hA₁X, hA₁c, hs₁⟩
  rcases mem_splitSizeThreeFamily.mp h2fam with ⟨hA₂X, hA₂c, hs₂⟩
  rcases mem_splitSizeThreeFamily.mp h3fam with ⟨hA₃X, hA₃c, hs₃⟩
  rcases mem_splitSizeThreeFamily.mp h4fam with ⟨hA₄X, hA₄c, hs₄⟩
  obtain ⟨y₁, hy₁, hA₁eq⟩ := exists_third_of_subset_card_three hpcard hA₁c hpA₁
  obtain ⟨y₂, hy₂, hA₂eq⟩ := exists_third_of_subset_card_three hpcard hA₂c hpA₂
  obtain ⟨y₃, hy₃, hA₃eq⟩ := exists_third_of_subset_card_three hpcard hA₃c hpA₃
  obtain ⟨y₄, hy₄, hA₄eq⟩ := exists_third_of_subset_card_three hpcard hA₄c hpA₄
  rw [hA₁eq, hA₂eq, hA₃eq, hA₄eq] at hndA
  have hndy : [y₁, y₂, y₃, y₄].Nodup := nodup_four_of_pair_eq hndA
  have hys₁ : y₁ ∈ X \ p := mem_sdiff.mpr ⟨hA₁X (mem_sdiff.mp hy₁).1, (mem_sdiff.mp hy₁).2⟩
  have hys₂ : y₂ ∈ X \ p := mem_sdiff.mpr ⟨hA₂X (mem_sdiff.mp hy₂).1, (mem_sdiff.mp hy₂).2⟩
  have hys₃ : y₃ ∈ X \ p := mem_sdiff.mpr ⟨hA₃X (mem_sdiff.mp hy₃).1, (mem_sdiff.mp hy₃).2⟩
  have hys₄ : y₄ ∈ X \ p := mem_sdiff.mpr ⟨hA₄X (mem_sdiff.mp hy₄).1, (mem_sdiff.mp hy₄).2⟩
  have hnd : [x₁, x₂, y₁, y₂, y₃, y₄].Nodup :=
    nodup_two_four_disjoint hx₁ hx₂ hx12 hys₁ hys₂ hys₃ hys₄ hndy
      (disjoint_sdiff_self_right : Disjoint p (X \ p))
  have hndy' := hndy
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hndy'
  rcases hndy' with ⟨⟨hy12, hy13, hy14⟩, ⟨hy23, hy24⟩, hy34⟩
  refine not_four_ofSubset_of_mem_iff hS hA₁X hA₂X hA₃X hA₄X hs₁ hs₂ hs₃ hs₄
    (hpX hx₁) (hpX hx₂)
    (mem_sdiff.mp hys₁).1 (mem_sdiff.mp hys₂).1 (mem_sdiff.mp hys₃).1 (mem_sdiff.mp hys₄).1 hnd
    (mem_six_pos₁ (hpA₁ hx₁) (hpA₁ hx₂) (hA₁eq ▸ mem_insert_self y₁ p)
      (fun h ↦ (mem_sdiff.mp hys₂).2 ((mem_insert.mp (hA₁eq ▸ h)).resolve_left (Ne.symm hy12)))
      (fun h ↦ (mem_sdiff.mp hys₃).2 ((mem_insert.mp (hA₁eq ▸ h)).resolve_left (Ne.symm hy13)))
      (fun h ↦ (mem_sdiff.mp hys₄).2 ((mem_insert.mp (hA₁eq ▸ h)).resolve_left (Ne.symm hy14))))
    (mem_six_pos₂ (hpA₂ hx₁) (hpA₂ hx₂)
      (fun h ↦ (mem_sdiff.mp hys₁).2 ((mem_insert.mp (hA₂eq ▸ h)).resolve_left hy12))
      (hA₂eq ▸ mem_insert_self y₂ p)
      (fun h ↦ (mem_sdiff.mp hys₃).2 ((mem_insert.mp (hA₂eq ▸ h)).resolve_left (Ne.symm hy23)))
      (fun h ↦ (mem_sdiff.mp hys₄).2 ((mem_insert.mp (hA₂eq ▸ h)).resolve_left (Ne.symm hy24))))
    (mem_six_pos₃ (hpA₃ hx₁) (hpA₃ hx₂)
      (fun h ↦ (mem_sdiff.mp hys₁).2 ((mem_insert.mp (hA₃eq ▸ h)).resolve_left hy13))
      (fun h ↦ (mem_sdiff.mp hys₂).2 ((mem_insert.mp (hA₃eq ▸ h)).resolve_left hy23))
      (hA₃eq ▸ mem_insert_self y₃ p)
      (fun h ↦ (mem_sdiff.mp hys₄).2 ((mem_insert.mp (hA₃eq ▸ h)).resolve_left (Ne.symm hy34))))
    (mem_six_pos₄ (hpA₄ hx₁) (hpA₄ hx₂)
      (fun h ↦ (mem_sdiff.mp hys₁).2 ((mem_insert.mp (hA₄eq ▸ h)).resolve_left hy14))
      (fun h ↦ (mem_sdiff.mp hys₂).2 ((mem_insert.mp (hA₄eq ▸ h)).resolve_left hy24))
      (fun h ↦ (mem_sdiff.mp hys₃).2 ((mem_insert.mp (hA₄eq ▸ h)).resolve_left hy34))
      (hA₄eq ▸ mem_insert_self y₄ p))

/-- Upper bound on the number of 3-sets in a 2-weakly compatible split system:
`#(splitSizeThreeFamily S) ≤ Nat.choose (#X) 2`. -/
theorem card_splitSizeThreeFamily_le {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) :
    #(splitSizeThreeFamily S) ≤ Nat.choose (#X) 2 := by
  have hdc :
      ∑ A ∈ splitSizeThreeFamily S, #(A.powersetCard 2) =
        ∑ p ∈ X.powersetCard 2, #((splitSizeThreeFamily S).filter (fun A ↦ p ⊆ A)) := by
    calc ∑ A ∈ splitSizeThreeFamily S, #(A.powersetCard 2)
        = ∑ A ∈ splitSizeThreeFamily S, ∑ p ∈ X.powersetCard 2, if p ⊆ A then 1 else 0 := by
          refine sum_congr rfl fun A hA ↦ ?_
          rw [← card_filter]
          congr 1
          ext p
          simp only [mem_powersetCard, mem_filter]
          exact ⟨fun ⟨hpA, hc⟩ ↦ ⟨⟨hpA.trans (mem_splitSizeThreeFamily.mp hA).choose, hc⟩, hpA⟩,
            fun ⟨⟨_, hc⟩, hpA⟩ ↦ ⟨hpA, hc⟩⟩
      _ = ∑ p ∈ X.powersetCard 2, ∑ A ∈ splitSizeThreeFamily S, if p ⊆ A then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ X.powersetCard 2, #((splitSizeThreeFamily S).filter (fun A ↦ p ⊆ A)) := by
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← card_filter]
  have hlhs : ∑ A ∈ splitSizeThreeFamily S, #(A.powersetCard 2) =
      3 * #(splitSizeThreeFamily S) := by
    have hconst : ∀ A ∈ splitSizeThreeFamily S, #(A.powersetCard 2) = 3 := fun A hA ↦ by
      rw [card_powersetCard, (mem_splitSizeThreeFamily.mp hA).choose_spec.1]
      decide
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_comm]
  have hrhs :
      ∑ p ∈ X.powersetCard 2, #((splitSizeThreeFamily S).filter (fun A ↦ p ⊆ A)) ≤
        3 * Nat.choose (#X) 2 := by
    calc ∑ p ∈ X.powersetCard 2, #((splitSizeThreeFamily S).filter (fun A ↦ p ⊆ A))
        ≤ ∑ _p ∈ X.powersetCard 2, 3 :=
          sum_le_sum fun p hp ↦ card_splitSizeThreeFamily_filter_le_three hS hp
      _ = 3 * Nat.choose (#X) 2 := by
          rw [sum_const, smul_eq_mul, card_powersetCard, mul_comm]
  omega

/-- Edge set of the auxiliary pair graph `G_{x_1, x_2}` on `X \ p` for `p = {x_1, x_2}`. -/
private def pairGraphEdges {X : Finset α} (S : SplitSystem X) (p : Finset α) :
    Finset (Finset α) :=
  ((X \ p).powersetCard 2).filter fun e ↦ p ∪ e ∈ splitSizeFourFamily S

/-- Vertex degree of `v` in an edge-set `E'` of 2-element subsets. -/
private def edgeDeg (E' : Finset (Finset α)) (v : α) : ℕ :=
  #(E'.filter fun e ↦ v ∈ e)

private lemma no_four_edges_private_verts {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) {p : Finset α} (hp : p ∈ X.powersetCard 2)
    {e₁ e₂ e₃ e₄ : Finset α}
    (he₁ : e₁ ∈ pairGraphEdges S p) (he₂ : e₂ ∈ pairGraphEdges S p)
    (he₃ : e₃ ∈ pairGraphEdges S p) (he₄ : e₄ ∈ pairGraphEdges S p)
    {y₁ y₂ y₃ y₄ : α}
    (hy₁ : y₁ ∈ X \ p) (hy₂ : y₂ ∈ X \ p) (hy₃ : y₃ ∈ X \ p) (hy₄ : y₄ ∈ X \ p)
    (hndy : [y₁, y₂, y₃, y₄].Nodup)
    (hm₁ : y₁ ∈ e₁ ∧ y₂ ∉ e₁ ∧ y₃ ∉ e₁ ∧ y₄ ∉ e₁)
    (hm₂ : y₁ ∉ e₂ ∧ y₂ ∈ e₂ ∧ y₃ ∉ e₂ ∧ y₄ ∉ e₂)
    (hm₃ : y₁ ∉ e₃ ∧ y₂ ∉ e₃ ∧ y₃ ∈ e₃ ∧ y₄ ∉ e₃)
    (hm₄ : y₁ ∉ e₄ ∧ y₂ ∉ e₄ ∧ y₃ ∉ e₄ ∧ y₄ ∈ e₄) :
    False := by
  rcases mem_powersetCard.mp hp with ⟨hpX, hpcard⟩
  obtain ⟨x₁, x₂, hx₁, hx₂, hx12⟩ := exists_two_of_two_le_card (by omega : 2 ≤ #p)
  rcases mem_splitSizeFourFamily.mp (mem_filter.mp he₁).2 with ⟨hA₁X, _, hs₁⟩
  rcases mem_splitSizeFourFamily.mp (mem_filter.mp he₂).2 with ⟨hA₂X, _, hs₂⟩
  rcases mem_splitSizeFourFamily.mp (mem_filter.mp he₃).2 with ⟨hA₃X, _, hs₃⟩
  rcases mem_splitSizeFourFamily.mp (mem_filter.mp he₄).2 with ⟨hA₄X, _, hs₄⟩
  have hnd : [x₁, x₂, y₁, y₂, y₃, y₄].Nodup :=
    nodup_two_four_disjoint hx₁ hx₂ hx12 hy₁ hy₂ hy₃ hy₄ hndy
      (disjoint_sdiff_self_right : Disjoint p (X \ p))
  have hnotp₁ : y₁ ∉ p := (mem_sdiff.mp hy₁).2
  have hnotp₂ : y₂ ∉ p := (mem_sdiff.mp hy₂).2
  have hnotp₃ : y₃ ∉ p := (mem_sdiff.mp hy₃).2
  have hnotp₄ : y₄ ∉ p := (mem_sdiff.mp hy₄).2
  refine not_four_ofSubset_of_mem_iff hS hA₁X hA₂X hA₃X hA₄X hs₁ hs₂ hs₃ hs₄
    (hpX hx₁) (hpX hx₂)
    (mem_sdiff.mp hy₁).1 (mem_sdiff.mp hy₂).1 (mem_sdiff.mp hy₃).1 (mem_sdiff.mp hy₄).1 hnd
    (mem_six_pos₁ (mem_union_left e₁ hx₁) (mem_union_left e₁ hx₂)
      (mem_union_right p hm₁.1)
      (fun h ↦ (mem_union.mp h).elim hnotp₂ hm₁.2.1)
      (fun h ↦ (mem_union.mp h).elim hnotp₃ hm₁.2.2.1)
      (fun h ↦ (mem_union.mp h).elim hnotp₄ hm₁.2.2.2))
    (mem_six_pos₂ (mem_union_left e₂ hx₁) (mem_union_left e₂ hx₂)
      (fun h ↦ (mem_union.mp h).elim hnotp₁ hm₂.1)
      (mem_union_right p hm₂.2.1)
      (fun h ↦ (mem_union.mp h).elim hnotp₃ hm₂.2.2.1)
      (fun h ↦ (mem_union.mp h).elim hnotp₄ hm₂.2.2.2))
    (mem_six_pos₃ (mem_union_left e₃ hx₁) (mem_union_left e₃ hx₂)
      (fun h ↦ (mem_union.mp h).elim hnotp₁ hm₃.1)
      (fun h ↦ (mem_union.mp h).elim hnotp₂ hm₃.2.1)
      (mem_union_right p hm₃.2.2.1)
      (fun h ↦ (mem_union.mp h).elim hnotp₄ hm₃.2.2.2))
    (mem_six_pos₄ (mem_union_left e₄ hx₁) (mem_union_left e₄ hx₂)
      (fun h ↦ (mem_union.mp h).elim hnotp₁ hm₄.1)
      (fun h ↦ (mem_union.mp h).elim hnotp₂ hm₄.2.1)
      (fun h ↦ (mem_union.mp h).elim hnotp₃ hm₄.2.2.1)
      (mem_union_right p hm₄.2.2.2))

private lemma edgeDeg_le_three {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) {p : Finset α} (hp : p ∈ X.powersetCard 2)
    {E' : Finset (Finset α)} (hE' : E' ⊆ pairGraphEdges S p) (v : α) :
    edgeDeg E' v ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ #(E'.filter fun e ↦ v ∈ e) := by rw [← edgeDeg]; omega
  obtain ⟨e₁, e₂, e₃, e₄, he₁, he₂, he₃, he₄, hnde⟩ := exists_four_of_four_le_card h4
  rcases mem_filter.mp he₁ with ⟨he₁E, hv₁⟩
  rcases mem_filter.mp he₂ with ⟨he₂E, hv₂⟩
  rcases mem_filter.mp he₃ with ⟨he₃E, hv₃⟩
  rcases mem_filter.mp he₄ with ⟨he₄E, hv₄⟩
  have h1p := hE' he₁E; have h2p := hE' he₂E; have h3p := hE' he₃E; have h4p := hE' he₄E
  rcases mem_powersetCard.mp (mem_filter.mp h1p).1 with ⟨hsub₁, hcard₁⟩
  rcases mem_powersetCard.mp (mem_filter.mp h2p).1 with ⟨hsub₂, hcard₂⟩
  rcases mem_powersetCard.mp (mem_filter.mp h3p).1 with ⟨hsub₃, hcard₃⟩
  rcases mem_powersetCard.mp (mem_filter.mp h4p).1 with ⟨hsub₄, hcard₄⟩
  obtain ⟨y₁, hy₁e, hy₁v, he₁eq⟩ := exists_other_of_card_two hcard₁ hv₁
  obtain ⟨y₂, hy₂e, hy₂v, he₂eq⟩ := exists_other_of_card_two hcard₂ hv₂
  obtain ⟨y₃, hy₃e, hy₃v, he₃eq⟩ := exists_other_of_card_two hcard₃ hv₃
  obtain ⟨y₄, hy₄e, hy₄v, he₄eq⟩ := exists_other_of_card_two hcard₄ hv₄
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnde
  rcases hnde with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  have hy12 : y₁ ≠ y₂ := fun h ↦ h12 (by rw [he₁eq, he₂eq, h])
  have hy13 : y₁ ≠ y₃ := fun h ↦ h13 (by rw [he₁eq, he₃eq, h])
  have hy14 : y₁ ≠ y₄ := fun h ↦ h14 (by rw [he₁eq, he₄eq, h])
  have hy23 : y₂ ≠ y₃ := fun h ↦ h23 (by rw [he₂eq, he₃eq, h])
  have hy24 : y₂ ≠ y₄ := fun h ↦ h24 (by rw [he₂eq, he₄eq, h])
  have hy34 : y₃ ≠ y₄ := fun h ↦ h34 (by rw [he₃eq, he₄eq, h])
  have hndy : [y₁, y₂, y₃, y₄].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hy12, hy13, hy14⟩, ⟨hy23, hy24⟩, hy34⟩
  refine no_four_edges_private_verts hS hp h1p h2p h3p h4p
    (hsub₁ hy₁e) (hsub₂ hy₂e) (hsub₃ hy₃e) (hsub₄ hy₄e) hndy ?_ ?_ ?_ ?_
  · rw [he₁eq]; simp [hy12.symm, hy13.symm, hy14.symm, hy₂v, hy₃v, hy₄v]
  · rw [he₂eq]; simp [hy12, hy23.symm, hy24.symm, hy₁v, hy₃v, hy₄v]
  · rw [he₃eq]; simp [hy13, hy23, hy34.symm, hy₁v, hy₂v, hy₄v]
  · rw [he₄eq]; simp [hy14, hy24, hy34, hy₁v, hy₂v, hy₃v]

private lemma exists_three_of_card_three {β : Type*} {s : Finset β} (hs : #s = 3) :
    ∃ a b c : β, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #s)
  have h2 : 2 ≤ #(s.erase a) := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b, c, hb, hc, hbc⟩ := exists_two_of_two_le_card h2
  rcases mem_erase.mp hb with ⟨hba, hbs⟩
  rcases mem_erase.mp hc with ⟨hca, hcs⟩
  exact ⟨a, b, c, ha, hbs, hcs, Ne.symm hba, Ne.symm hca, hbc⟩

private lemma pairGraph_deg_two_absurd {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) {p : Finset α} (hp : p ∈ X.powersetCard 2)
    {E' : Finset (Finset α)} (hE' : E' ⊆ pairGraphEdges S p) (hE'card : #E' = 8)
    {y : α} (hdegy : edgeDeg E' y = 2) :
    False := by
  obtain ⟨e₁, e₂, he₁f, he₂f, he12⟩ :=
    exists_two_of_two_le_card (by rw [← edgeDeg]; omega : 2 ≤ #(E'.filter fun e ↦ y ∈ e))
  rcases mem_filter.mp he₁f with ⟨he₁E, hy₁⟩
  rcases mem_filter.mp he₂f with ⟨he₂E, hy₂⟩
  have h1p := hE' he₁E; have h2p := hE' he₂E
  rcases mem_powersetCard.mp (mem_filter.mp h1p).1 with ⟨hsub₁, hcard₁⟩
  rcases mem_powersetCard.mp (mem_filter.mp h2p).1 with ⟨hsub₂, hcard₂⟩
  obtain ⟨y₁, hy₁e, hy₁y, he₁eq⟩ := exists_other_of_card_two hcard₁ hy₁
  obtain ⟨y₂, hy₂e, hy₂y, he₂eq⟩ := exists_other_of_card_two hcard₂ hy₂
  have hy12 : y₁ ≠ y₂ := fun h ↦ he12 (by rw [he₁eq, he₂eq, h])
  let Bad := E'.filter fun e ↦ y ∈ e ∨ y₁ ∈ e ∨ y₂ ∈ e
  have hBad_sub : Bad ⊆
      (E'.filter fun e ↦ y ∈ e) ∪
        (((E'.filter fun e ↦ y₁ ∈ e).erase e₁) ∪ ((E'.filter fun e ↦ y₂ ∈ e).erase e₂)) := by
    intro e he
    rcases mem_filter.mp he with ⟨heE, hy | h1 | h2⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨heE, hy⟩)
    · by_cases hye : y ∈ e
      · exact mem_union_left _ (mem_filter.mpr ⟨heE, hye⟩)
      · refine mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨?_, mem_filter.mpr ⟨heE, h1⟩⟩))
        rintro rfl; exact hye hy₁
    · by_cases hye : y ∈ e
      · exact mem_union_left _ (mem_filter.mpr ⟨heE, hye⟩)
      · refine mem_union_right _ (mem_union_right _
          (mem_erase.mpr ⟨?_, mem_filter.mpr ⟨heE, h2⟩⟩))
        rintro rfl; exact hye hy₂
  have hcard_er1 : #((E'.filter fun e ↦ y₁ ∈ e).erase e₁) ≤ 2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨he₁E, hy₁e⟩)]
    have := edgeDeg_le_three hS hp hE' y₁
    rw [edgeDeg] at this; omega
  have hcard_er2 : #((E'.filter fun e ↦ y₂ ∈ e).erase e₂) ≤ 2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨he₂E, hy₂e⟩)]
    have := edgeDeg_le_three hS hp hE' y₂
    rw [edgeDeg] at this; omega
  have hBad_le : #Bad ≤ 6 := by
    have h1 := card_le_card hBad_sub
    have h2 := card_union_le (E'.filter fun e ↦ y ∈ e)
      (((E'.filter fun e ↦ y₁ ∈ e).erase e₁) ∪ ((E'.filter fun e ↦ y₂ ∈ e).erase e₂))
    have h3 := card_union_le ((E'.filter fun e ↦ y₁ ∈ e).erase e₁)
      ((E'.filter fun e ↦ y₂ ∈ e).erase e₂)
    rw [edgeDeg] at hdegy
    omega
  have hBad_sub_E' : Bad ⊆ E' := filter_subset _ _
  have hrem : 2 ≤ #(E' \ Bad) := by
    rw [card_sdiff_of_subset hBad_sub_E']
    omega
  obtain ⟨e₃, e₄, he₃r, he₄r, he34⟩ := exists_two_of_two_le_card hrem
  rcases mem_sdiff.mp he₃r with ⟨he₃E, he₃nb⟩
  rcases mem_sdiff.mp he₄r with ⟨he₄E, he₄nb⟩
  have h3p := hE' he₃E; have h4p := hE' he₄E
  rcases mem_powersetCard.mp (mem_filter.mp h3p).1 with ⟨hsub₃, hcard₃⟩
  rcases mem_powersetCard.mp (mem_filter.mp h4p).1 with ⟨hsub₄, hcard₄⟩
  have hnot34 : ¬ e₃ ⊆ e₄ := fun h ↦ he34 (eq_of_subset_of_card_le h (by omega))
  have hnot43 : ¬ e₄ ⊆ e₃ := fun h ↦ he34 (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨y₃, hy₃e₃, hy₃ne₄⟩ := not_subset.mp hnot34
  obtain ⟨y₄, hy₄e₄, hy₄ne₃⟩ := not_subset.mp hnot43
  have hnb3 : y ∉ e₃ ∧ y₁ ∉ e₃ ∧ y₂ ∉ e₃ := by
    have : ¬ (y ∈ e₃ ∨ y₁ ∈ e₃ ∨ y₂ ∈ e₃) := fun h ↦ he₃nb (mem_filter.mpr ⟨he₃E, h⟩)
    tauto
  have hnb4 : y ∉ e₄ ∧ y₁ ∉ e₄ ∧ y₂ ∉ e₄ := by
    have : ¬ (y ∈ e₄ ∨ y₁ ∈ e₄ ∨ y₂ ∈ e₄) := fun h ↦ he₄nb (mem_filter.mpr ⟨he₄E, h⟩)
    tauto
  have hy3y : y₃ ≠ y := fun h ↦ hnb3.1 (h ▸ hy₃e₃)
  have hy31 : y₃ ≠ y₁ := fun h ↦ hnb3.2.1 (h ▸ hy₃e₃)
  have hy32 : y₃ ≠ y₂ := fun h ↦ hnb3.2.2 (h ▸ hy₃e₃)
  have hy4y : y₄ ≠ y := fun h ↦ hnb4.1 (h ▸ hy₄e₄)
  have hy41 : y₄ ≠ y₁ := fun h ↦ hnb4.2.1 (h ▸ hy₄e₄)
  have hy42 : y₄ ≠ y₂ := fun h ↦ hnb4.2.2 (h ▸ hy₄e₄)
  have hy34 : y₃ ≠ y₄ := fun h ↦ hy₄ne₃ (h ▸ hy₃e₃)
  have hndy : [y₁, y₂, y₃, y₄].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hy12, hy31.symm, hy41.symm⟩, ⟨hy32.symm, hy42.symm⟩, hy34⟩
  refine no_four_edges_private_verts hS hp h1p h2p h3p h4p
    (hsub₁ hy₁e) (hsub₂ hy₂e) (hsub₃ hy₃e₃) (hsub₄ hy₄e₄) hndy ?_ ?_ ?_ ?_
  · rw [he₁eq]; simp [hy12.symm, hy31, hy41, hy₂y, hy3y, hy4y]
  · rw [he₂eq]; simp [hy12, hy32, hy42, hy₁y, hy3y, hy4y]
  · exact ⟨hnb3.2.1, hnb3.2.2, hy₃e₃, hy₄ne₃⟩
  · exact ⟨hnb4.2.1, hnb4.2.2, hy₃ne₄, hy₄e₄⟩

private lemma pairGraph_deg_one_three_absurd {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) {p : Finset α} (hp : p ∈ X.powersetCard 2)
    {E' : Finset (Finset α)} (hE' : E' ⊆ pairGraphEdges S p) (hE'card : #E' = 8)
    {y₁ y : α} {e₁ : Finset α} (he₁E : e₁ ∈ E') (he₁eq : e₁ = {y, y₁}) (hy₁y : y₁ ≠ y)
    (hdeg1 : edgeDeg E' y₁ = 1) (hdeg3 : edgeDeg E' y = 3) :
    False := by
  have hy₁e₁ : y₁ ∈ e₁ := he₁eq ▸ mem_insert_of_mem (mem_singleton_self y₁)
  have hye₁ : y ∈ e₁ := he₁eq ▸ mem_insert_self y {y₁}
  have hrem_y : 2 ≤ #((E'.filter fun e ↦ y ∈ e).erase e₁) := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨he₁E, hye₁⟩)]
    rw [edgeDeg] at hdeg3; omega
  obtain ⟨e₂, e₃, he₂er, he₃er, he23⟩ := exists_two_of_two_le_card hrem_y
  rcases mem_erase.mp he₂er with ⟨he21, he₂f⟩
  rcases mem_erase.mp he₃er with ⟨he31, he₃f⟩
  rcases mem_filter.mp he₂f with ⟨he₂E, hy₂⟩
  rcases mem_filter.mp he₃f with ⟨he₃E, hy₃⟩
  have h1p := hE' he₁E; have h2p := hE' he₂E; have h3p := hE' he₃E
  rcases mem_powersetCard.mp (mem_filter.mp h1p).1 with ⟨hsub₁, _⟩
  rcases mem_powersetCard.mp (mem_filter.mp h2p).1 with ⟨hsub₂, hcard₂⟩
  rcases mem_powersetCard.mp (mem_filter.mp h3p).1 with ⟨hsub₃, hcard₃⟩
  obtain ⟨y₂, hy₂e, hy₂y, he₂eq⟩ := exists_other_of_card_two hcard₂ hy₂
  obtain ⟨y₃, hy₃e, hy₃y, he₃eq⟩ := exists_other_of_card_two hcard₃ hy₃
  have hy12 : y₁ ≠ y₂ := fun h ↦ he21 (by rw [he₁eq, he₂eq, h])
  have hy13 : y₁ ≠ y₃ := fun h ↦ he31 (by rw [he₁eq, he₃eq, h])
  have hy23 : y₂ ≠ y₃ := fun h ↦ he23 (by rw [he₂eq, he₃eq, h])
  have hle_y₁ : #(E'.filter fun e ↦ y₁ ∈ e) ≤ 1 := hdeg1.le
  let Bad := E'.filter fun e ↦ y ∈ e ∨ y₁ ∈ e ∨ y₂ ∈ e ∨ y₃ ∈ e
  have hBad_sub : Bad ⊆
      (E'.filter fun e ↦ y ∈ e) ∪
        (((E'.filter fun e ↦ y₂ ∈ e).erase e₂) ∪ ((E'.filter fun e ↦ y₃ ∈ e).erase e₃)) := by
    intro e he
    rcases mem_filter.mp he with ⟨heE, hy | h1 | h2 | h3⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨heE, hy⟩)
    · have heq : e = e₁ := card_le_one.mp hle_y₁
        e (mem_filter.mpr ⟨heE, h1⟩) e₁ (mem_filter.mpr ⟨he₁E, hy₁e₁⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨heE, heq ▸ hye₁⟩)
    · by_cases hye : y ∈ e
      · exact mem_union_left _ (mem_filter.mpr ⟨heE, hye⟩)
      · refine mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨?_, mem_filter.mpr ⟨heE, h2⟩⟩))
        rintro rfl; exact hye hy₂
    · by_cases hye : y ∈ e
      · exact mem_union_left _ (mem_filter.mpr ⟨heE, hye⟩)
      · refine mem_union_right _ (mem_union_right _
          (mem_erase.mpr ⟨?_, mem_filter.mpr ⟨heE, h3⟩⟩))
        rintro rfl; exact hye hy₃
  have hcard_er2 : #((E'.filter fun e ↦ y₂ ∈ e).erase e₂) ≤ 2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨he₂E, hy₂e⟩)]
    have := edgeDeg_le_three hS hp hE' y₂
    rw [edgeDeg] at this; omega
  have hcard_er3 : #((E'.filter fun e ↦ y₃ ∈ e).erase e₃) ≤ 2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨he₃E, hy₃e⟩)]
    have := edgeDeg_le_three hS hp hE' y₃
    rw [edgeDeg] at this; omega
  have hBad_le : #Bad ≤ 7 := by
    have h1 := card_le_card hBad_sub
    have h2 := card_union_le (E'.filter fun e ↦ y ∈ e)
      (((E'.filter fun e ↦ y₂ ∈ e).erase e₂) ∪ ((E'.filter fun e ↦ y₃ ∈ e).erase e₃))
    have h3 := card_union_le ((E'.filter fun e ↦ y₂ ∈ e).erase e₂)
      ((E'.filter fun e ↦ y₃ ∈ e).erase e₃)
    rw [edgeDeg] at hdeg3
    omega
  have hBad_sub_E' : Bad ⊆ E' := filter_subset _ _
  have hrem : 0 < #(E' \ Bad) := by
    rw [card_sdiff_of_subset hBad_sub_E']
    omega
  obtain ⟨e₄, he₄r⟩ := card_pos.mp hrem
  rcases mem_sdiff.mp he₄r with ⟨he₄E, he₄nb⟩
  have h4p := hE' he₄E
  rcases mem_powersetCard.mp (mem_filter.mp h4p).1 with ⟨hsub₄, hcard₄⟩
  obtain ⟨y₄, hy₄e₄⟩ := card_pos.mp (by omega : 0 < #e₄)
  have hnb4 : y ∉ e₄ ∧ y₁ ∉ e₄ ∧ y₂ ∉ e₄ ∧ y₃ ∉ e₄ := by
    have : ¬ (y ∈ e₄ ∨ y₁ ∈ e₄ ∨ y₂ ∈ e₄ ∨ y₃ ∈ e₄) := fun h ↦ he₄nb (mem_filter.mpr ⟨he₄E, h⟩)
    tauto
  have hy4y : y₄ ≠ y := fun h ↦ hnb4.1 (h ▸ hy₄e₄)
  have hy41 : y₄ ≠ y₁ := fun h ↦ hnb4.2.1 (h ▸ hy₄e₄)
  have hy42 : y₄ ≠ y₂ := fun h ↦ hnb4.2.2.1 (h ▸ hy₄e₄)
  have hy43 : y₄ ≠ y₃ := fun h ↦ hnb4.2.2.2 (h ▸ hy₄e₄)
  have hndy : [y₁, y₂, y₃, y₄].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hy12, hy13, hy41.symm⟩, ⟨hy23, hy42.symm⟩, hy43.symm⟩
  refine no_four_edges_private_verts hS hp h1p h2p h3p h4p
    (hsub₁ hy₁e₁) (hsub₂ hy₂e) (hsub₃ hy₃e) (hsub₄ hy₄e₄) hndy ?_ ?_ ?_ ?_
  · rw [he₁eq]; simp [hy12.symm, hy13.symm, hy41, hy₂y, hy₃y, hy4y]
  · rw [he₂eq]; simp [hy12, hy23.symm, hy42, hy₁y, hy₃y, hy4y]
  · rw [he₃eq]; simp [hy13, hy23, hy43, hy₁y, hy₂y, hy4y]
  · exact ⟨hnb4.2.1, hnb4.2.2.1, hnb4.2.2.2, hy₄e₄⟩

private lemma pairGraph_isolated_edge_absurd {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) {p : Finset α} (hp : p ∈ X.powersetCard 2)
    {E' : Finset (Finset α)} (hE' : E' ⊆ pairGraphEdges S p) (hE'card : #E' = 8)
    (hno2 : ∀ v ∈ X \ p, edgeDeg E' v ≠ 2)
    {y₁ y : α} {e₁ : Finset α} (he₁E : e₁ ∈ E') (he₁eq : e₁ = {y, y₁})
    (hdeg1 : edgeDeg E' y₁ = 1) (hdegy1 : edgeDeg E' y = 1) :
    False := by
  have hy₁e₁ : y₁ ∈ e₁ := he₁eq ▸ mem_insert_of_mem (mem_singleton_self y₁)
  have hye₁ : y ∈ e₁ := he₁eq ▸ mem_insert_self y {y₁}
  have h1p := hE' he₁E
  rcases mem_powersetCard.mp (mem_filter.mp h1p).1 with ⟨hsub₁, _⟩
  by_cases hex3 : ∃ z ∈ X \ p, edgeDeg E' z = 3
  · obtain ⟨z, _, hdegz⟩ := hex3
    have hcardz : #(E'.filter fun e ↦ z ∈ e) = 3 := hdegz
    obtain ⟨e₂, e₃, e₄, he₂f, he₃f, he₄f, he23, he24, he34⟩ :=
      exists_three_of_card_three hcardz
    rcases mem_filter.mp he₂f with ⟨he₂E, hz₂⟩
    rcases mem_filter.mp he₃f with ⟨he₃E, hz₃⟩
    rcases mem_filter.mp he₄f with ⟨he₄E, hz₄⟩
    have h2p := hE' he₂E; have h3p := hE' he₃E; have h4p := hE' he₄E
    rcases mem_powersetCard.mp (mem_filter.mp h2p).1 with ⟨hsub₂, hcard₂⟩
    rcases mem_powersetCard.mp (mem_filter.mp h3p).1 with ⟨hsub₃, hcard₃⟩
    rcases mem_powersetCard.mp (mem_filter.mp h4p).1 with ⟨hsub₄, hcard₄⟩
    obtain ⟨y₂, hy₂e, hy₂z, he₂eq⟩ := exists_other_of_card_two hcard₂ hz₂
    obtain ⟨y₃, hy₃e, hy₃z, he₃eq⟩ := exists_other_of_card_two hcard₃ hz₃
    obtain ⟨y₄, hy₄e, hy₄z, he₄eq⟩ := exists_other_of_card_two hcard₄ hz₄
    have hzy₁ : z ≠ y₁ := fun h ↦ by rw [h] at hdegz; omega
    have hzy : z ≠ y := fun h ↦ by rw [h] at hdegz; omega
    have hle_y₁ : #(E'.filter fun e ↦ y₁ ∈ e) ≤ 1 := hdeg1.le
    have hle_y : #(E'.filter fun e ↦ y ∈ e) ≤ 1 := hdegy1.le
    have hdisj : ∀ e ∈ E', z ∈ e → y₁ ∉ e ∧ y ∉ e := fun e heE hze ↦ by
      have hne : e ≠ e₁ := by
        rintro rfl
        have : z ∈ ({y, y₁} : Finset α) := he₁eq ▸ hze
        simp only [mem_insert, mem_singleton] at this
        exact this.elim hzy hzy₁
      refine ⟨fun h1 ↦ hne ?_, fun hy ↦ hne ?_⟩
      · exact card_le_one.mp hle_y₁
          e (mem_filter.mpr ⟨heE, h1⟩) e₁ (mem_filter.mpr ⟨he₁E, hy₁e₁⟩)
      · exact card_le_one.mp hle_y
          e (mem_filter.mpr ⟨heE, hy⟩) e₁ (mem_filter.mpr ⟨he₁E, hye₁⟩)
    have hd2 := hdisj e₂ he₂E hz₂
    have hd3 := hdisj e₃ he₃E hz₃
    have hd4 := hdisj e₄ he₄E hz₄
    have hy12 : y₁ ≠ y₂ := fun h ↦ hd2.1 (h ▸ hy₂e)
    have hy13 : y₁ ≠ y₃ := fun h ↦ hd3.1 (h ▸ hy₃e)
    have hy14 : y₁ ≠ y₄ := fun h ↦ hd4.1 (h ▸ hy₄e)
    have hy23 : y₂ ≠ y₃ := fun h ↦ he23 (by rw [he₂eq, he₃eq, h])
    have hy24 : y₂ ≠ y₄ := fun h ↦ he24 (by rw [he₂eq, he₄eq, h])
    have hy34 : y₃ ≠ y₄ := fun h ↦ he34 (by rw [he₃eq, he₄eq, h])
    have hy2y : y₂ ≠ y := fun h ↦ hd2.2 (h ▸ hy₂e)
    have hy3y : y₃ ≠ y := fun h ↦ hd3.2 (h ▸ hy₃e)
    have hy4y : y₄ ≠ y := fun h ↦ hd4.2 (h ▸ hy₄e)
    have hndy : [y₁, y₂, y₃, y₄].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hy12, hy13, hy14⟩, ⟨hy23, hy24⟩, hy34⟩
    refine no_four_edges_private_verts hS hp h1p h2p h3p h4p
      (hsub₁ hy₁e₁) (hsub₂ hy₂e) (hsub₃ hy₃e) (hsub₄ hy₄e) hndy ?_ ?_ ?_ ?_
    · rw [he₁eq]; simp [hy12.symm, hy13.symm, hy14.symm, hy2y, hy3y, hy4y]
    · rw [he₂eq]; simp [hy12, hy23.symm, hy24.symm, hzy₁.symm, hy₃z, hy₄z]
    · rw [he₃eq]; simp [hy13, hy23, hy34.symm, hzy₁.symm, hy₂z, hy₄z]
    · rw [he₄eq]; simp [hy14, hy24, hy34, hzy₁.symm, hy₂z, hy₃z]
  · push Not at hex3
    have hdeg_le1 : ∀ v ∈ X \ p, edgeDeg E' v ≤ 1 := fun v hv ↦ by
      have h3 := edgeDeg_le_three hS hp hE' v
      have hne2 := hno2 v hv
      have hne3 := hex3 v hv
      omega
    obtain ⟨f₁, f₂, f₃, f₄, hf₁, hf₂, hf₃, hf₄, hndf⟩ :=
      exists_four_of_four_le_card (by omega : 4 ≤ #E')
    have hf1p := hE' hf₁; have hf2p := hE' hf₂; have hf3p := hE' hf₃; have hf4p := hE' hf₄
    rcases mem_powersetCard.mp (mem_filter.mp hf1p).1 with ⟨hs1, hc1⟩
    rcases mem_powersetCard.mp (mem_filter.mp hf2p).1 with ⟨hs2, hc2⟩
    rcases mem_powersetCard.mp (mem_filter.mp hf3p).1 with ⟨hs3, hc3⟩
    rcases mem_powersetCard.mp (mem_filter.mp hf4p).1 with ⟨hs4, hc4⟩
    obtain ⟨z₁, hz₁⟩ := card_pos.mp (by omega : 0 < #f₁)
    obtain ⟨z₂, hz₂⟩ := card_pos.mp (by omega : 0 < #f₂)
    obtain ⟨z₃, hz₃⟩ := card_pos.mp (by omega : 0 < #f₃)
    obtain ⟨z₄, hz₄⟩ := card_pos.mp (by omega : 0 < #f₄)
    have hdisj : ∀ {a b : Finset α}, a ∈ E' → b ∈ E' → a ≠ b → ∀ v ∈ a, v ∉ b := by
      intro a b ha hb hab v hva hvb
      have hvX : v ∈ X \ p := (mem_powersetCard.mp (mem_filter.mp (hE' ha)).1).1 hva
      have hle := hdeg_le1 v hvX
      rw [edgeDeg] at hle
      exact hab (card_le_one.mp hle a (mem_filter.mpr ⟨ha, hva⟩) b (mem_filter.mpr ⟨hb, hvb⟩))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hndf
    rcases hndf with ⟨⟨hf12, hf13, hf14⟩, ⟨hf23, hf24⟩, hf34⟩
    have hz12 : z₁ ≠ z₂ := fun h ↦ hdisj hf₁ hf₂ hf12 z₁ hz₁ (h ▸ hz₂)
    have hz13 : z₁ ≠ z₃ := fun h ↦ hdisj hf₁ hf₃ hf13 z₁ hz₁ (h ▸ hz₃)
    have hz14 : z₁ ≠ z₄ := fun h ↦ hdisj hf₁ hf₄ hf14 z₁ hz₁ (h ▸ hz₄)
    have hz23 : z₂ ≠ z₃ := fun h ↦ hdisj hf₂ hf₃ hf23 z₂ hz₂ (h ▸ hz₃)
    have hz24 : z₂ ≠ z₄ := fun h ↦ hdisj hf₂ hf₄ hf24 z₂ hz₂ (h ▸ hz₄)
    have hz34 : z₃ ≠ z₄ := fun h ↦ hdisj hf₃ hf₄ hf34 z₃ hz₃ (h ▸ hz₄)
    have hndz : [z₁, z₂, z₃, z₄].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hz12, hz13, hz14⟩, ⟨hz23, hz24⟩, hz34⟩
    exact no_four_edges_private_verts hS hp hf1p hf2p hf3p hf4p
      (hs1 hz₁) (hs2 hz₂) (hs3 hz₃) (hs4 hz₄) hndz
      ⟨hz₁, hdisj hf₂ hf₁ (Ne.symm hf12) z₂ hz₂, hdisj hf₃ hf₁ (Ne.symm hf13) z₃ hz₃,
        hdisj hf₄ hf₁ (Ne.symm hf14) z₄ hz₄⟩
      ⟨hdisj hf₁ hf₂ hf12 z₁ hz₁, hz₂, hdisj hf₃ hf₂ (Ne.symm hf23) z₃ hz₃,
        hdisj hf₄ hf₂ (Ne.symm hf24) z₄ hz₄⟩
      ⟨hdisj hf₁ hf₃ hf13 z₁ hz₁, hdisj hf₂ hf₃ hf23 z₂ hz₂, hz₃,
        hdisj hf₄ hf₃ (Ne.symm hf34) z₄ hz₄⟩
      ⟨hdisj hf₁ hf₄ hf14 z₁ hz₁, hdisj hf₂ hf₄ hf24 z₂ hz₂,
        hdisj hf₃ hf₄ hf34 z₃ hz₃, hz₄⟩

private lemma card_pairGraphEdges_le_seven {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) {p : Finset α} (hp : p ∈ X.powersetCard 2) :
    #(pairGraphEdges S p) ≤ 7 := by
  by_contra hgt
  obtain ⟨E', hE', hE'card⟩ := exists_subset_card_eq (by omega : 8 ≤ #(pairGraphEdges S p))
  have hsum_deg : ∑ v ∈ X \ p, edgeDeg E' v = 16 := by
    calc ∑ v ∈ X \ p, edgeDeg E' v
        = ∑ v ∈ X \ p, ∑ e ∈ E', if v ∈ e then 1 else 0 :=
          sum_congr rfl fun v _ ↦ by rw [edgeDeg, ← card_filter]
      _ = ∑ e ∈ E', ∑ v ∈ X \ p, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E', #e := by
          refine sum_congr rfl fun e he ↦ ?_
          rw [← card_filter]
          congr 1
          ext v
          have hsub : e ⊆ X \ p := (mem_powersetCard.mp (mem_filter.mp (hE' he)).1).1
          simp only [mem_filter, and_iff_right_iff_imp]
          exact fun hv ↦ hsub hv
      _ = ∑ _e ∈ E', 2 :=
          sum_congr rfl fun e he ↦ (mem_powersetCard.mp (mem_filter.mp (hE' he)).1).2
      _ = 16 := by rw [sum_const, smul_eq_mul, hE'card]
  by_cases hex2 : ∃ y ∈ X \ p, edgeDeg E' y = 2
  · obtain ⟨y, _, hdegy⟩ := hex2
    exact pairGraph_deg_two_absurd hS hp hE' hE'card hdegy
  · push Not at hex2
    have hex1 : ∃ y₁ ∈ X \ p, edgeDeg E' y₁ = 1 := by
      by_contra hno1
      push Not at hno1
      have hdvd : 3 ∣ ∑ v ∈ X \ p, edgeDeg E' v := by
        refine Finset.dvd_sum fun v hv ↦ ?_
        have h3 := edgeDeg_le_three hS hp hE' v
        have hne1 := hno1 v hv
        have hne2 := hex2 v hv
        have h03 : edgeDeg E' v = 0 ∨ edgeDeg E' v = 3 := by omega
        rcases h03 with h0 | h3'
        · simp [h0]
        · simp [h3']
      rw [hsum_deg] at hdvd
      omega
    obtain ⟨y₁, _, hdeg1⟩ := hex1
    obtain ⟨e₁, he₁f⟩ := card_pos.mp (by rw [← edgeDeg]; omega : 0 < #(E'.filter fun e ↦ y₁ ∈ e))
    rcases mem_filter.mp he₁f with ⟨he₁E, hy₁e₁⟩
    rcases mem_powersetCard.mp (mem_filter.mp (hE' he₁E)).1 with ⟨hsub₁, hcard₁⟩
    obtain ⟨y, hye₁, hyy₁, he₁eq⟩ := exists_other_of_card_two hcard₁ hy₁e₁
    have he₁eq' : e₁ = {y, y₁} := by
      rw [he₁eq]
      exact pair_comm y₁ y
    have hyX : y ∈ X \ p := hsub₁ hye₁
    have hdegy_pos : 1 ≤ edgeDeg E' y :=
      card_pos.mpr ⟨e₁, mem_filter.mpr ⟨he₁E, hye₁⟩⟩
    have hdegy_le := edgeDeg_le_three hS hp hE' y
    have hdegy_ne2 := hex2 y hyX
    have hdegy_cases : edgeDeg E' y = 1 ∨ edgeDeg E' y = 3 := by omega
    rcases hdegy_cases with h1 | h3
    · exact pairGraph_isolated_edge_absurd hS hp hE' hE'card hex2 he₁E he₁eq' hdeg1 h1
    · exact pairGraph_deg_one_three_absurd hS hp hE' hE'card he₁E he₁eq' hyy₁.symm hdeg1 h3

private lemma card_splitSizeFourFamily_filter_le_seven {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) {p : Finset α} (hp : p ∈ X.powersetCard 2) :
    #((splitSizeFourFamily S).filter (fun A ↦ p ⊆ A)) ≤ 7 := by
  have hbij : #((splitSizeFourFamily S).filter (fun A ↦ p ⊆ A)) = #(pairGraphEdges S p) := by
    rcases mem_powersetCard.mp hp with ⟨_, hpcard⟩
    refine card_bij (fun A _ ↦ A \ p) (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
      (fun e he ↦ ?_)
    · rcases mem_filter.mp hA with ⟨hAfam, hpA⟩
      rcases mem_splitSizeFourFamily.mp hAfam with ⟨hAX, hAcard, _⟩
      rw [pairGraphEdges, mem_filter, mem_powersetCard]
      refine ⟨⟨sdiff_subset_sdiff hAX Subset.rfl, ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset hpA, hAcard, hpcard]
      · rwa [union_sdiff_of_subset hpA]
    · have hpA₁ := (mem_filter.mp hA₁).2
      have hpA₂ := (mem_filter.mp hA₂).2
      rw [← union_sdiff_of_subset hpA₁, ← union_sdiff_of_subset hpA₂, heq]
    · rw [pairGraphEdges, mem_filter, mem_powersetCard] at he
      rcases he with ⟨⟨heX, _⟩, hpe⟩
      refine ⟨p ∪ e, mem_filter.mpr ⟨hpe, subset_union_left⟩, ?_⟩
      have hdisj : Disjoint p e := disjoint_sdiff_self_right.mono_right heX
      rw [union_sdiff_cancel_left hdisj]
  rw [hbij]
  exact card_pairGraphEdges_le_seven hS hp

/-- Upper bound on the number of 4-sets in a 2-weakly compatible split system:
`6 * #(splitSizeFourFamily S) ≤ 7 * Nat.choose (#X) 2`. -/
theorem card_splitSizeFourFamily_le {X : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) :
    6 * #(splitSizeFourFamily S) ≤ 7 * Nat.choose (#X) 2 := by
  have hdc :
      ∑ A ∈ splitSizeFourFamily S, #(A.powersetCard 2) =
        ∑ p ∈ X.powersetCard 2, #((splitSizeFourFamily S).filter (fun A ↦ p ⊆ A)) := by
    calc ∑ A ∈ splitSizeFourFamily S, #(A.powersetCard 2)
        = ∑ A ∈ splitSizeFourFamily S, ∑ p ∈ X.powersetCard 2, if p ⊆ A then 1 else 0 := by
          refine sum_congr rfl fun A hA ↦ ?_
          rw [← card_filter]
          congr 1
          ext p
          simp only [mem_powersetCard, mem_filter]
          exact ⟨fun ⟨hpA, hc⟩ ↦ ⟨⟨hpA.trans (mem_splitSizeFourFamily.mp hA).choose, hc⟩, hpA⟩,
            fun ⟨⟨_, hc⟩, hpA⟩ ↦ ⟨hpA, hc⟩⟩
      _ = ∑ p ∈ X.powersetCard 2, ∑ A ∈ splitSizeFourFamily S, if p ⊆ A then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ X.powersetCard 2, #((splitSizeFourFamily S).filter (fun A ↦ p ⊆ A)) := by
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← card_filter]
  have hlhs : ∑ A ∈ splitSizeFourFamily S, #(A.powersetCard 2) =
      6 * #(splitSizeFourFamily S) := by
    have hconst : ∀ A ∈ splitSizeFourFamily S, #(A.powersetCard 2) = 6 := fun A hA ↦ by
      rw [card_powersetCard, (mem_splitSizeFourFamily.mp hA).choose_spec.1]
      decide
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_comm]
  have hrhs :
      ∑ p ∈ X.powersetCard 2, #((splitSizeFourFamily S).filter (fun A ↦ p ⊆ A)) ≤
        7 * Nat.choose (#X) 2 := by
    calc ∑ p ∈ X.powersetCard 2, #((splitSizeFourFamily S).filter (fun A ↦ p ⊆ A))
        ≤ ∑ _p ∈ X.powersetCard 2, 7 :=
          sum_le_sum fun p hp ↦ card_splitSizeFourFamily_filter_le_seven hS hp
      _ = 7 * Nat.choose (#X) 2 := by
          rw [sum_const, smul_eq_mul, card_powersetCard, mul_comm]
  omega

end SmallSplitFamilies

section EdgeBoundTheorem

variable {α : Type*} [DecidableEq α]

private lemma sum_split_five {β : Type*} (s : Finset β) (f : β → ℤ) (g : β → ℕ) :
    ∑ a ∈ s, f a =
      ∑ a ∈ s.filter (fun a ↦ g a ≤ 1), f a +
      ∑ a ∈ s.filter (fun a ↦ g a = 2), f a +
      ∑ a ∈ s.filter (fun a ↦ g a = 3), f a +
      ∑ a ∈ s.filter (fun a ↦ g a = 4), f a +
      ∑ a ∈ s.filter (fun a ↦ 5 ≤ g a), f a := by
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> omega

private lemma card_layer01_le {X : Finset α} {r : α} (hr : r ∈ X) (S : SplitSystem X) :
    #((splitVertexSet r S).filter fun A ↦ min #A (#X - #A) ≤ 1) ≤ #X + 1 := by
  have hsub :
      ((splitVertexSet r S).filter fun A ↦ min #A (#X - #A) ≤ 1) ⊆
        insert ∅ (insert (X.erase r) ((X.erase r).image singleton)) := by
    intro A hA
    rcases mem_filter.mp hA with ⟨hAV, hmin⟩
    have hAer : A ⊆ X.erase r := subset_erase_of_mem_splitVertexSet hr hAV
    have hcard_er : #(X.erase r) = #X - 1 := card_erase_of_mem hr
    have hle : #A ≤ #X - 1 := hcard_er ▸ card_le_card hAer
    have hcases : #A = 0 ∨ #A = 1 ∨ #A = #X - 1 := by omega
    rcases hcases with h0 | h1 | hn1
    · rw [card_eq_zero.mp h0]
      exact mem_insert_self _ _
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      have hx : x ∈ X.erase r := hAer (mem_singleton_self x)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨x, hx, rfl⟩))
    · have hAeq : A = X.erase r := eq_of_subset_of_card_le hAer (by omega)
      rw [hAeq]
      exact mem_insert_of_mem (mem_insert_self _ _)
  have h1 := card_le_card hsub
  have h2 := card_insert_le (∅ : Finset α) (insert (X.erase r) ((X.erase r).image singleton))
  have h3 := card_insert_le (X.erase r) ((X.erase r).image singleton)
  have h4 := card_image_le (s := X.erase r) (f := (singleton : α → Finset α))
  have h5 : #(X.erase r) = #X - 1 := card_erase_of_mem hr
  have h6 : 1 ≤ #X := card_pos.mpr ⟨r, hr⟩
  omega

private lemma card_layer_eq_le_sizeFamily {X : Finset α} {r : α} (hr : r ∈ X)
    (S : SplitSystem X) (k : ℕ) :
    #((splitVertexSet r S).filter fun A ↦ min #A (#X - #A) = k) ≤
      #((X.powersetCard k).filter fun A ↦ ∃ h : A ⊆ X, Split.ofSubset X A h ∈ S) := by
  refine card_le_card_of_injOn (fun A ↦ if #A = k then A else X \ A) ?_ ?_
  · intro A hA
    rcases mem_filter.mp hA with ⟨hAV, hmin⟩
    have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hAV
    have hsA : Split.ofSubset X A hAX ∈ S := ofSubset_mem_of_mem_splitVertexSet hr hAV
    simp only [mem_coe, mem_filter, mem_powersetCard]
    split_ifs with hk
    · exact ⟨⟨hAX, hk⟩, hAX, hsA⟩
    · have hcard : #(X \ A) = k := by
        rw [card_sdiff_of_subset hAX]
        omega
      refine ⟨⟨sdiff_subset, hcard⟩, sdiff_subset, ?_⟩
      rwa [Split.ofSubset_sdiff X A hAX]
  · intro A hA B hB heq
    have hAV : A ∈ splitVertexSet r S := (mem_filter.mp hA).1
    have hBV : B ∈ splitVertexSet r S := (mem_filter.mp hB).1
    have hrA : r ∉ A := notMem_of_mem_splitVertexSet hr hAV
    have hrB : r ∉ B := notMem_of_mem_splitVertexSet hr hBV
    have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hAV
    have hBX : B ⊆ X := subset_of_mem_splitVertexSet hr hBV
    dsimp only at heq
    split_ifs at heq with hkA hkB
    · exact heq
    · exfalso
      have : r ∈ A := heq ▸ mem_sdiff.mpr ⟨hr, hrB⟩
      exact hrA this
    · exfalso
      have : r ∈ B := heq.symm ▸ mem_sdiff.mpr ⟨hr, hrA⟩
      exact hrB this
    · rw [← Finset.sdiff_sdiff_eq_self hAX, ← Finset.sdiff_sdiff_eq_self hBX, heq]

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  obtain ⟨m, hm⟩ := heven
  omega

private lemma twenty_four_mul_arcCount_le {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible) (h6 : 6 ≤ #X) :
    24 * (splitDigraph r S).arcCount ≤ 60 * #(splitVertexSet r S) + 25 * (#X) ^ 2 := by
  let V := splitVertexSet r S
  let g : Finset α → ℕ := fun A ↦ min #A (#X - #A)
  have hsum_eq :
      ∑ A ∈ V, charge₁ r S A =
        (5 : ℤ) * (#V : ℤ) - 2 * ((splitDigraph r S).arcCount : ℤ) := by
    rw [sum_charge₁_eq_sum_charge₀]
    simp_rw [charge₀_def, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hdeg : ∑ A ∈ V, (deg r S A : ℤ) = 2 * ((splitDigraph r S).arcCount : ℤ) := by
      exact_mod_cast sum_deg_eq_two_mul_arcCount hr S
    rw [hdeg]
    ring
  have hpart := sum_split_five V (charge₁ r S) g
  have hL01 : -(((#X : ℤ) + 1) * ((#X : ℤ) - 5)) ≤
      ∑ A ∈ V.filter (fun A ↦ g A ≤ 1), charge₁ r S A := by
    have hpt : ∀ A ∈ V.filter (fun A ↦ g A ≤ 1),
        -((#X : ℤ) - 5) ≤ charge₁ r S A := fun A hA ↦ by
      have hAV : A ∈ splitVertexSet r S := (mem_filter.mp hA).1
      have hc := min_four_sub_deg_le_charge₁ r S A
      have hd := deg_le_card_sub_one hr S hAV
      omega
    have hsum_le :
        ∑ _A ∈ V.filter (fun A ↦ g A ≤ 1), -((#X : ℤ) - 5) ≤
          ∑ A ∈ V.filter (fun A ↦ g A ≤ 1), charge₁ r S A := sum_le_sum hpt
    rw [sum_const, nsmul_eq_mul] at hsum_le
    have hcard : (#(V.filter (fun A ↦ g A ≤ 1)) : ℤ) ≤ (#X : ℤ) + 1 := by
      exact_mod_cast card_layer01_le hr S
    nlinarith
  have hL2 : (0 : ℤ) ≤ ∑ A ∈ V.filter (fun A ↦ g A = 2), charge₁ r S A := by
    refine sum_nonneg fun A hA ↦ ?_
    rcases mem_filter.mp hA with ⟨hAV, hmin⟩
    have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hAV
    have hsz : (Split.ofSubset X A hAX).size = 2 := by
      rw [Split.size_ofSubset, card_sdiff_of_subset hAX]
      exact hmin
    have hd5 := deg_le_five_of_size_eq_two hr hS hAV hsz
    have hc := min_five_sub_deg_le_charge₁ hr hS hAV (by simp only [g] at hmin; omega)
      (by simp only [g] at hmin; omega)
    omega
  have hL3 : -((Nat.choose (#X) 2 : ℤ)) ≤
      ∑ A ∈ V.filter (fun A ↦ g A = 3), charge₁ r S A := by
    have hpt : ∀ A ∈ V.filter (fun A ↦ g A = 3), (-1 : ℤ) ≤ charge₁ r S A := fun A hA ↦ by
      rcases mem_filter.mp hA with ⟨hAV, hmin⟩
      simp only [g] at hmin
      have hd6 := deg_le_six_of_not_empty_or_trivial hr hS hAV (by omega) (by omega) (by omega)
      have hc := min_five_sub_deg_le_charge₁ hr hS hAV (by omega) (by omega)
      omega
    have hsum_le :
        ∑ _A ∈ V.filter (fun A ↦ g A = 3), (-1 : ℤ) ≤
          ∑ A ∈ V.filter (fun A ↦ g A = 3), charge₁ r S A := sum_le_sum hpt
    rw [sum_const, nsmul_eq_mul] at hsum_le
    have hcard1 : #(V.filter (fun A ↦ g A = 3)) ≤ #(splitSizeThreeFamily S) := by
      rw [splitSizeThreeFamily_def]
      exact card_layer_eq_le_sizeFamily hr S 3
    have hcard2 := card_splitSizeThreeFamily_le hS
    have hcard : (#(V.filter (fun A ↦ g A = 3)) : ℤ) ≤ (Nat.choose (#X) 2 : ℤ) := by
      exact_mod_cast hcard1.trans hcard2
    linarith
  have hL4 : -(7 : ℤ) * (Nat.choose (#X) 2 : ℤ) ≤
      6 * ∑ A ∈ V.filter (fun A ↦ g A = 4), charge₁ r S A := by
    have hpt : ∀ A ∈ V.filter (fun A ↦ g A = 4), (-1 : ℤ) ≤ charge₁ r S A := fun A hA ↦ by
      rcases mem_filter.mp hA with ⟨hAV, hmin⟩
      simp only [g] at hmin
      have hd6 := deg_le_six_of_not_empty_or_trivial hr hS hAV (by omega) (by omega) (by omega)
      have hc := min_five_sub_deg_le_charge₁ hr hS hAV (by omega) (by omega)
      omega
    have hsum_le :
        ∑ _A ∈ V.filter (fun A ↦ g A = 4), (-1 : ℤ) ≤
          ∑ A ∈ V.filter (fun A ↦ g A = 4), charge₁ r S A := sum_le_sum hpt
    rw [sum_const, nsmul_eq_mul] at hsum_le
    have hcard1 : #(V.filter (fun A ↦ g A = 4)) ≤ #(splitSizeFourFamily S) := by
      rw [splitSizeFourFamily_def]
      exact card_layer_eq_le_sizeFamily hr S 4
    have hcard2 := card_splitSizeFourFamily_le hS
    have hcard : 6 * (#(V.filter (fun A ↦ g A = 4)) : ℤ) ≤ 7 * (Nat.choose (#X) 2 : ℤ) := by
      exact_mod_cast (Nat.mul_le_mul_left 6 hcard1).trans hcard2
    linarith
  have hL5 : (0 : ℤ) ≤ ∑ A ∈ V.filter (fun A ↦ 5 ≤ g A), charge₁ r S A := by
    rw [← sum_charge₂_filter_card_eq r S (fun m ↦ 5 ≤ min m (#X - m))]
    refine sum_nonneg fun A hA ↦ ?_
    rcases mem_filter.mp hA with ⟨hAV, hmin⟩
    exact nonneg_charge₂_of_five_le_card hr hS hAV (by omega) (by omega)
  have hchoose : 2 * (Nat.choose (#X) 2 : ℤ) = (#X : ℤ) * ((#X : ℤ) - 1) := by
    have h := two_mul_choose_two (#X)
    have h1 : 1 ≤ #X := by omega
    zify [h1] at h
    exact h
  have hcomb : -25 * ((#X : ℤ) ^ 2) ≤ 12 * ∑ A ∈ V, charge₁ r S A := by
    nlinarith
  rw [hsum_eq] at hcomb
  have hfinal : (24 * (splitDigraph r S).arcCount : ℤ) ≤
      (60 * #V + 25 * (#X) ^ 2 : ℤ) := by
    linarith
  exact_mod_cast hfinal

/-- **Theorem 2**, explicit constant form: for every `2`-weakly
compatible split system `S` on a finite set `X` with `6 ≤ #X` and root `r ∈ X`, the digraph
`splitDigraph r S` satisfies `#E ≤ (5 / 2) * #V + (25 / 24) * (#X)^2`. -/
theorem arcCount_splitDigraph_le_five_halves_add {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible) (h6 : 6 ≤ #X) :
    ((splitDigraph r S).arcCount : ℝ) ≤
      (5 / 2 : ℝ) * (#(splitVertexSet r S) : ℝ) + (25 / 24 : ℝ) * (#X : ℝ) ^ 2 := by
  have hnat : (24 * (splitDigraph r S).arcCount : ℝ) ≤
      (60 * #(splitVertexSet r S) + 25 * (#X) ^ 2 : ℝ) := by
    exact_mod_cast twenty_four_mul_arcCount_le hr hS h6
  linarith

end EdgeBoundTheorem

section ExistentialEdgeBound

universe u

/-- **Theorem 2**, existential form: there exists a positive constant
`c` such that every digraph representing a `2`-weakly compatible split system on a set `X` with
`6 ≤ #X` satisfies `#E ≤ (5 / 2) * #V + c * (#X)^2`. -/
theorem exists_const_arcCount_splitDigraph_le :
    ∃ c : ℝ, 0 < c ∧
      ∀ {α : Type u} [DecidableEq α] {X : Finset α} {r : α},
        r ∈ X → ∀ {S : SplitSystem X}, S.IsTwoWeaklyCompatible → 6 ≤ #X →
          ((splitDigraph r S).arcCount : ℝ) ≤
            (5 / 2 : ℝ) * (#(splitVertexSet r S) : ℝ) + c * (#X : ℝ) ^ 2 :=
  ⟨25 / 24, by positivity,
    fun {α} _ {X} {r} hr {S} hS h6 ↦ arcCount_splitDigraph_le_five_halves_add hr hS h6⟩

end ExistentialEdgeBound

end

end Papers.arxiv_2608_23275
