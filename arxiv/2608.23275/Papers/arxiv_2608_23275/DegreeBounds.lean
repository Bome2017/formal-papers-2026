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

public import Papers.arxiv_2608_23275.Preliminaries

/-!
# Degree Bounds on Split Digraphs

This module formalizes the set-level degree functions and Lemma 1
from Section 3 of Wu and Grünewald (`arXiv:2608.23275v1`) under standard Lean axioms:

* `Papers.arxiv_2608_23275.outDeg`, `Papers.arxiv_2608_23275.inDeg`,
  `Papers.arxiv_2608_23275.deg`: set-level degree functions on `Finset α` and their `@[simp]`
  bridge to `splitDigraph`.
* `Papers.arxiv_2608_23275.outDeg_le_three_of_one_lt_card`,
  `Papers.arxiv_2608_23275.inDeg_le_three_of_card_lt_sub_one`,
  `Papers.arxiv_2608_23275.deg_le_six_of_not_empty_or_trivial`,
  `Papers.arxiv_2608_23275.deg_le_five_of_size_eq_two`,
  `Papers.arxiv_2608_23275.deg_le_card_sub_one`: Lemma 1.

## Source correspondence

`2-wc_0726.tex`:

* Section 3, Lemma 1 (, L134–147): `outDeg_le_three_of_one_lt_card`,
  `inDeg_le_three_of_card_lt_sub_one`, `deg_le_six_of_not_empty_or_trivial`,
  `deg_le_five_of_size_eq_two`, `deg_le_card_sub_one`.
-/

open Finset Function

namespace Papers.arxiv_2608_23275

public section

section SetDegrees

variable {α : Type*} [DecidableEq α]

/-- Out-degree of a set `A` in `splitDigraph r S`: number of elements `b ∈ X.erase r \ A` such
that `insert b A ∈ splitVertexSet r S`. -/
def outDeg {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) : ℕ :=
  #((X.erase r \ A).filter fun b ↦ insert b A ∈ splitVertexSet r S)

/-- Definitional unfolding of `outDeg`. -/
lemma outDeg_def {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    outDeg r S A = #((X.erase r \ A).filter fun b ↦ insert b A ∈ splitVertexSet r S) := by
  rfl

/-- In-degree of a set `A` in `splitDigraph r S`: number of elements `a ∈ A` such that
`A.erase a ∈ splitVertexSet r S`. -/
def inDeg {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) : ℕ :=
  #(A.filter fun a ↦ A.erase a ∈ splitVertexSet r S)

/-- Definitional unfolding of `inDeg`. -/
lemma inDeg_def {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    inDeg r S A = #(A.filter fun a ↦ A.erase a ∈ splitVertexSet r S) := by
  rfl

/-- Total degree of a set `A` in `splitDigraph r S`: `outDeg r S A + inDeg r S A`. -/
def deg {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) : ℕ :=
  outDeg r S A + inDeg r S A

/-- Definitional unfolding of `deg`. -/
lemma deg_def {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    deg r S A = outDeg r S A + inDeg r S A := by
  rfl

/-- For any vertex `u` of `splitDigraph r S`, `outDeg r S u.1` equals
`(splitDigraph r S).outDegree u`. -/
@[simp]
theorem outDeg_eq_outDegree {X : Finset α} {r : α} (S : SplitSystem X)
    (u : ↥(splitVertexSet r S)) :
    outDeg r S u.1 = (splitDigraph r S).outDegree u :=
  (outDegree_splitDigraph_eq_card_filter S u).symm

/-- When `r ∈ X`, `inDeg r S u.1` equals `(splitDigraph r S).inDegree u` for every vertex `u`. -/
@[simp]
theorem inDeg_eq_inDegree {X : Finset α} {r : α} (hr : r ∈ X) (S : SplitSystem X)
    (u : ↥(splitVertexSet r S)) :
    inDeg r S u.1 = (splitDigraph r S).inDegree u :=
  (inDegree_splitDigraph_eq_card_filter hr S u).symm

/-- When `r ∈ X`, `deg r S u.1` equals `totalDegree (splitDigraph r S) u` for every vertex `u`. -/
@[simp]
theorem deg_eq_totalDegree {X : Finset α} {r : α} (hr : r ∈ X) (S : SplitSystem X)
    (u : ↥(splitVertexSet r S)) :
    deg r S u.1 = totalDegree (splitDigraph r S) u := by
  rw [deg_def, totalDegree_def, outDeg_eq_outDegree S u, inDeg_eq_inDegree hr S u]

/-- Directed handshaking for `deg` over `splitVertexSet r S`. -/
@[simp]
theorem sum_deg_eq_two_mul_arcCount {X : Finset α} {r : α} (hr : r ∈ X) (S : SplitSystem X) :
    ∑ A ∈ splitVertexSet r S, deg r S A = 2 * (splitDigraph r S).arcCount := by
  rw [← Finset.sum_coe_sort (splitVertexSet r S) (fun A ↦ deg r S A)]
  simp_rw [deg_eq_totalDegree hr S]
  exact sum_totalDegree_eq_two_mul_arcCount (splitDigraph r S)

/-- Elementary upper bound `outDeg r S A ≤ #X - 1 - #A` for `A ∈ splitVertexSet r S`. -/
theorem outDeg_le_card_sdiff {X : Finset α} {r : α} (hr : r ∈ X) (S : SplitSystem X)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) :
    outDeg r S A ≤ #X - 1 - #A := by
  rw [outDeg_eq_outDegree S ⟨A, hA⟩]
  exact outDegree_splitDigraph_le_card_sdiff hr S ⟨A, hA⟩

/-- Elementary upper bound `inDeg r S A ≤ #A`. -/
theorem inDeg_le_card {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    inDeg r S A ≤ #A := by
  rw [inDeg_def]
  exact card_filter_le _ _

end SetDegrees

section SixHelpers

/-- Extract two distinct elements from a `Finset` of cardinality at least `2`. -/
lemma exists_two_of_two_le_card {α : Type*} {s : Finset α} (hs : 2 ≤ #s) :
    ∃ x₁ x₂ : α, x₁ ∈ s ∧ x₂ ∈ s ∧ x₁ ≠ x₂ := by
  classical
  have h1 : s.Nonempty := card_pos.mp (by omega)
  rcases h1 with ⟨x₁, hx₁⟩
  have h2 : (s.erase x₁).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx₁]; omega)
  rcases h2 with ⟨x₂, hx₂⟩
  rcases mem_erase.mp hx₂ with ⟨h21, hx₂s⟩
  exact ⟨x₁, x₂, hx₁, hx₂s, Ne.symm h21⟩

/-- Extract four pairwise distinct elements from a `Finset` of cardinality at least `4`. -/
lemma exists_four_of_four_le_card {α : Type*} {s : Finset α} (hs : 4 ≤ #s) :
    ∃ z₁ z₂ z₃ z₄ : α,
      z₁ ∈ s ∧ z₂ ∈ s ∧ z₃ ∈ s ∧ z₄ ∈ s ∧ [z₁, z₂, z₃, z₄].Nodup := by
  classical
  rcases card_pos.mp (by omega : 0 < #s) with ⟨z₁, hz₁⟩
  have hc₁ : 3 ≤ #(s.erase z₁) := by rw [card_erase_of_mem hz₁]; omega
  rcases card_pos.mp (by omega : 0 < #(s.erase z₁)) with ⟨z₂, hz₂⟩
  rcases mem_erase.mp hz₂ with ⟨h21, hz₂s⟩
  have hc₂ : 2 ≤ #((s.erase z₁).erase z₂) := by rw [card_erase_of_mem hz₂]; omega
  rcases card_pos.mp (by omega : 0 < #((s.erase z₁).erase z₂)) with ⟨z₃, hz₃⟩
  rcases mem_erase.mp hz₃ with ⟨h32, hz₃'⟩
  rcases mem_erase.mp hz₃' with ⟨h31, hz₃s⟩
  have hc₃ : 1 ≤ #(((s.erase z₁).erase z₂).erase z₃) := by rw [card_erase_of_mem hz₃]; omega
  rcases card_pos.mp (by omega : 0 < #(((s.erase z₁).erase z₂).erase z₃)) with ⟨z₄, hz₄⟩
  rcases mem_erase.mp hz₄ with ⟨h43, hz₄'⟩
  rcases mem_erase.mp hz₄' with ⟨h42, hz₄''⟩
  rcases mem_erase.mp hz₄'' with ⟨h41, hz₄s⟩
  refine ⟨z₁, z₂, z₃, z₄, hz₁, hz₂s, hz₃s, hz₄s, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨Ne.symm h21, Ne.symm h31, Ne.symm h41⟩, ⟨Ne.symm h32, Ne.symm h42⟩, Ne.symm h43⟩

/-- Combine two distinct elements of `A` and four distinct elements of a disjoint set `B` into a
6-element `Nodup` list. -/
lemma nodup_two_four_disjoint {α : Type*} {A B : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (hz₁ : z₁ ∈ B) (hz₂ : z₂ ∈ B) (hz₃ : z₃ ∈ B) (hz₄ : z₄ ∈ B)
    (hnd : [z₁, z₂, z₃, z₄].Nodup) (hdisj : Disjoint A B) :
    [u, v, z₁, z₂, z₃, z₄].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd ⊢
  have huB : ∀ z ∈ B, u ≠ z := fun z hz h ↦ disjoint_left.mp hdisj hu (h ▸ hz)
  have hvB : ∀ z ∈ B, v ≠ z := fun z hz h ↦ disjoint_left.mp hdisj hv (h ▸ hz)
  exact ⟨⟨huv, huB z₁ hz₁, huB z₂ hz₂, huB z₃ hz₃, huB z₄ hz₄⟩,
    ⟨hvB z₁ hz₁, hvB z₂ hz₂, hvB z₃ hz₃, hvB z₄ hz₄⟩, hnd⟩

private lemma mem_six_pos {α : Type*} [DecidableEq α] {B : Finset α}
    {u v z a b c : α} (hu : u ∈ B) (hv : v ∈ B) (hz : z ∈ B)
    (ha : a ∉ B) (hb : b ∉ B) (hc : c ∉ B)
    {Y : Finset α} (hY : ∀ w ∈ Y, w = u ∨ w = v ∨ w = z ∨ w = a ∨ w = b ∨ w = c) :
    ∀ w ∈ Y, w ∈ B ↔ w ∈ ({u, v, z} : Finset α) := by
  intro w hw
  rcases hY w hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true hu (by simp)
  · exact iff_of_true hv (by simp)
  · exact iff_of_true hz (by simp)
  · refine iff_of_false ha ?_
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl) <;> first | exact ha hu | exact ha hv | exact ha hz
  · refine iff_of_false hb ?_
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl) <;> first | exact hb hu | exact hb hv | exact hb hz
  · refine iff_of_false hc ?_
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl) <;> first | exact hc hu | exact hc hv | exact hc hz

private lemma mem_six_neg {α : Type*} [DecidableEq α] {B : Finset α}
    {u v z a b c : α} (hu : u ∉ B) (hv : v ∉ B) (hz : z ∉ B)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    {Y : Finset α} (hY : ∀ w ∈ Y, w = u ∨ w = v ∨ w = z ∨ w = a ∨ w = b ∨ w = c) :
    ∀ w ∈ Y, w ∈ B ↔ w ∉ ({u, v, z} : Finset α) := by
  intro w hw
  rcases hY w hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false hu (by simp)
  · exact iff_of_false hv (by simp)
  · exact iff_of_false hz (by simp)
  · refine iff_of_true ha ?_
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hu (h ▸ ha), fun h ↦ hv (h ▸ ha), fun h ↦ hz (h ▸ ha)⟩
  · refine iff_of_true hb ?_
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hu (h ▸ hb), fun h ↦ hv (h ▸ hb), fun h ↦ hz (h ▸ hb)⟩
  · refine iff_of_true hc ?_
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hu (h ▸ hc), fun h ↦ hv (h ▸ hc), fun h ↦ hz (h ▸ hc)⟩

/-- Positive membership criterion on `{u, v, z₁, z₂, z₃, z₄}` matching `{u, v, z₁}`. -/
lemma mem_six_pos₁ {α : Type*} [DecidableEq α] {B : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∈ B) (hv : v ∈ B) (hz₁ : z₁ ∈ B) (hz₂ : z₂ ∉ B) (hz₃ : z₃ ∉ B) (hz₄ : z₄ ∉ B) :
    ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α), w ∈ B ↔ w ∈ ({u, v, z₁} : Finset α) :=
  mem_six_pos hu hv hz₁ hz₂ hz₃ hz₄ fun _ hw ↦ by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Positive membership criterion on `{u, v, z₁, z₂, z₃, z₄}` matching `{u, v, z₂}`. -/
lemma mem_six_pos₂ {α : Type*} [DecidableEq α] {B : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∈ B) (hv : v ∈ B) (hz₁ : z₁ ∉ B) (hz₂ : z₂ ∈ B) (hz₃ : z₃ ∉ B) (hz₄ : z₄ ∉ B) :
    ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α), w ∈ B ↔ w ∈ ({u, v, z₂} : Finset α) :=
  mem_six_pos hu hv hz₂ hz₁ hz₃ hz₄ fun _ hw ↦ by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Positive membership criterion on `{u, v, z₁, z₂, z₃, z₄}` matching `{u, v, z₃}`. -/
lemma mem_six_pos₃ {α : Type*} [DecidableEq α] {B : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∈ B) (hv : v ∈ B) (hz₁ : z₁ ∉ B) (hz₂ : z₂ ∉ B) (hz₃ : z₃ ∈ B) (hz₄ : z₄ ∉ B) :
    ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α), w ∈ B ↔ w ∈ ({u, v, z₃} : Finset α) :=
  mem_six_pos hu hv hz₃ hz₁ hz₂ hz₄ fun _ hw ↦ by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Positive membership criterion on `{u, v, z₁, z₂, z₃, z₄}` matching `{u, v, z₄}`. -/
lemma mem_six_pos₄ {α : Type*} [DecidableEq α] {B : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∈ B) (hv : v ∈ B) (hz₁ : z₁ ∉ B) (hz₂ : z₂ ∉ B) (hz₃ : z₃ ∉ B) (hz₄ : z₄ ∈ B) :
    ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α), w ∈ B ↔ w ∈ ({u, v, z₄} : Finset α) :=
  mem_six_pos hu hv hz₄ hz₁ hz₂ hz₃ fun _ hw ↦ by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Negative membership criterion on `{u, v, z₁, z₂, z₃, z₄}` matching `{u, v, z₁}ᶜ`. -/
lemma mem_six_neg₁ {α : Type*} [DecidableEq α] {B : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∉ B) (hv : v ∉ B) (hz₁ : z₁ ∉ B) (hz₂ : z₂ ∈ B) (hz₃ : z₃ ∈ B) (hz₄ : z₄ ∈ B) :
    ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α), w ∈ B ↔ w ∉ ({u, v, z₁} : Finset α) :=
  mem_six_neg hu hv hz₁ hz₂ hz₃ hz₄ fun _ hw ↦ by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Negative membership criterion on `{u, v, z₁, z₂, z₃, z₄}` matching `{u, v, z₂}ᶜ`. -/
lemma mem_six_neg₂ {α : Type*} [DecidableEq α] {B : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∉ B) (hv : v ∉ B) (hz₁ : z₁ ∈ B) (hz₂ : z₂ ∉ B) (hz₃ : z₃ ∈ B) (hz₄ : z₄ ∈ B) :
    ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α), w ∈ B ↔ w ∉ ({u, v, z₂} : Finset α) :=
  mem_six_neg hu hv hz₂ hz₁ hz₃ hz₄ fun _ hw ↦ by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Negative membership criterion on `{u, v, z₁, z₂, z₃, z₄}` matching `{u, v, z₃}ᶜ`. -/
lemma mem_six_neg₃ {α : Type*} [DecidableEq α] {B : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∉ B) (hv : v ∉ B) (hz₁ : z₁ ∈ B) (hz₂ : z₂ ∈ B) (hz₃ : z₃ ∉ B) (hz₄ : z₄ ∈ B) :
    ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α), w ∈ B ↔ w ∉ ({u, v, z₃} : Finset α) :=
  mem_six_neg hu hv hz₃ hz₁ hz₂ hz₄ fun _ hw ↦ by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Negative membership criterion on `{u, v, z₁, z₂, z₃, z₄}` matching `{u, v, z₄}ᶜ`. -/
lemma mem_six_neg₄ {α : Type*} [DecidableEq α] {B : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∉ B) (hv : v ∉ B) (hz₁ : z₁ ∈ B) (hz₂ : z₂ ∈ B) (hz₃ : z₃ ∈ B) (hz₄ : z₄ ∉ B) :
    ∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α), w ∈ B ↔ w ∉ ({u, v, z₄} : Finset α) :=
  mem_six_neg hu hv hz₄ hz₁ hz₂ hz₃ fun _ hw ↦ by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

end SixHelpers

section DegreeBounds

variable {α : Type*} [DecidableEq α]

/-- **Lemma 1(i), out-degree bound**: if `#A > 1`, then
`outDeg r S A ≤ 3`. -/
theorem outDeg_le_three_of_one_lt_card {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h1 : 1 < #A) :
    outDeg r S A ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ #((X.erase r \ A).filter fun b ↦ insert b A ∈ splitVertexSet r S) := by
    rw [← outDeg_def]; omega
  obtain ⟨b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, hndb⟩ := exists_four_of_four_le_card h4
  obtain ⟨a₁, a₂, ha₁, ha₂, ha12⟩ := exists_two_of_two_le_card (by omega : 2 ≤ #A)
  have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hA
  have hb₁f := (mem_filter.mp hb₁).1
  have hb₂f := (mem_filter.mp hb₂).1
  have hb₃f := (mem_filter.mp hb₃).1
  have hb₄f := (mem_filter.mp hb₄).1
  have hb₁' := mem_sdiff.mp hb₁f
  have hb₂' := mem_sdiff.mp hb₂f
  have hb₃' := mem_sdiff.mp hb₃f
  have hb₄' := mem_sdiff.mp hb₄f
  have hnd : [a₁, a₂, b₁, b₂, b₃, b₄].Nodup :=
    nodup_two_four_disjoint ha₁ ha₂ ha12 hb₁f hb₂f hb₃f hb₄f hndb
      (disjoint_sdiff_self_right : Disjoint A (X.erase r \ A))
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd'
  rcases hnd' with ⟨_, _, ⟨hb12, hb13, hb14⟩, ⟨hb23, hb24⟩, hb34⟩
  refine not_four_vertices_of_mem_iff hr hS
    (mem_filter.mp hb₁).2 (mem_filter.mp hb₂).2 (mem_filter.mp hb₃).2 (mem_filter.mp hb₄).2
    (hAX ha₁) (hAX ha₂)
    (erase_subset r X hb₁'.1) (erase_subset r X hb₂'.1)
    (erase_subset r X hb₃'.1) (erase_subset r X hb₄'.1) hnd
    (Or.inl (mem_six_pos₁ (mem_insert_of_mem ha₁) (mem_insert_of_mem ha₂)
      (mem_insert_self b₁ A)
      (fun h ↦ hb₂'.2 ((mem_insert.mp h).resolve_left (Ne.symm hb12)))
      (fun h ↦ hb₃'.2 ((mem_insert.mp h).resolve_left (Ne.symm hb13)))
      (fun h ↦ hb₄'.2 ((mem_insert.mp h).resolve_left (Ne.symm hb14)))))
    (Or.inl (mem_six_pos₂ (mem_insert_of_mem ha₁) (mem_insert_of_mem ha₂)
      (fun h ↦ hb₁'.2 ((mem_insert.mp h).resolve_left hb12))
      (mem_insert_self b₂ A)
      (fun h ↦ hb₃'.2 ((mem_insert.mp h).resolve_left (Ne.symm hb23)))
      (fun h ↦ hb₄'.2 ((mem_insert.mp h).resolve_left (Ne.symm hb24)))))
    (Or.inl (mem_six_pos₃ (mem_insert_of_mem ha₁) (mem_insert_of_mem ha₂)
      (fun h ↦ hb₁'.2 ((mem_insert.mp h).resolve_left hb13))
      (fun h ↦ hb₂'.2 ((mem_insert.mp h).resolve_left hb23))
      (mem_insert_self b₃ A)
      (fun h ↦ hb₄'.2 ((mem_insert.mp h).resolve_left (Ne.symm hb34)))))
    (Or.inl (mem_six_pos₄ (mem_insert_of_mem ha₁) (mem_insert_of_mem ha₂)
      (fun h ↦ hb₁'.2 ((mem_insert.mp h).resolve_left hb14))
      (fun h ↦ hb₂'.2 ((mem_insert.mp h).resolve_left hb24))
      (fun h ↦ hb₃'.2 ((mem_insert.mp h).resolve_left hb34))
      (mem_insert_self b₄ A)))

/-- **Lemma 1(i), in-degree bound**: if `#A < #X - 1`, then
`inDeg r S A ≤ 3`. -/
theorem inDeg_le_three_of_card_lt_sub_one {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (hn : #A < #X - 1) :
    inDeg r S A ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ #(A.filter fun a ↦ A.erase a ∈ splitVertexSet r S) := by
    rw [← inDeg_def]; omega
  obtain ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, hnda⟩ := exists_four_of_four_le_card h4
  have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hA
  have hcard_sdiff : 2 ≤ #(X \ A) := by
    rw [card_sdiff_of_subset hAX]; omega
  obtain ⟨x₁, x₂, hx₁, hx₂, hx12⟩ := exists_two_of_two_le_card hcard_sdiff
  have ha₁A := (mem_filter.mp ha₁).1
  have ha₂A := (mem_filter.mp ha₂).1
  have ha₃A := (mem_filter.mp ha₃).1
  have ha₄A := (mem_filter.mp ha₄).1
  have hx₁' := mem_sdiff.mp hx₁
  have hx₂' := mem_sdiff.mp hx₂
  have hnd : [x₁, x₂, a₁, a₂, a₃, a₄].Nodup :=
    nodup_two_four_disjoint hx₁ hx₂ hx12 ha₁A ha₂A ha₃A ha₄A hnda
      (disjoint_sdiff_self_left : Disjoint (X \ A) A)
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd'
  rcases hnd' with ⟨_, _, ⟨ha12, ha13, ha14⟩, ⟨ha23, ha24⟩, ha34⟩
  refine not_four_vertices_of_mem_iff hr hS
    (mem_filter.mp ha₁).2 (mem_filter.mp ha₂).2 (mem_filter.mp ha₃).2 (mem_filter.mp ha₄).2
    hx₁'.1 hx₂'.1 (hAX ha₁A) (hAX ha₂A) (hAX ha₃A) (hAX ha₄A) hnd
    (Or.inr (mem_six_neg₁ (fun h ↦ hx₁'.2 (mem_of_mem_erase h))
      (fun h ↦ hx₂'.2 (mem_of_mem_erase h)) (notMem_erase a₁ A)
      (mem_erase.mpr ⟨Ne.symm ha12, ha₂A⟩) (mem_erase.mpr ⟨Ne.symm ha13, ha₃A⟩)
      (mem_erase.mpr ⟨Ne.symm ha14, ha₄A⟩)))
    (Or.inr (mem_six_neg₂ (fun h ↦ hx₁'.2 (mem_of_mem_erase h))
      (fun h ↦ hx₂'.2 (mem_of_mem_erase h)) (mem_erase.mpr ⟨ha12, ha₁A⟩)
      (notMem_erase a₂ A) (mem_erase.mpr ⟨Ne.symm ha23, ha₃A⟩)
      (mem_erase.mpr ⟨Ne.symm ha24, ha₄A⟩)))
    (Or.inr (mem_six_neg₃ (fun h ↦ hx₁'.2 (mem_of_mem_erase h))
      (fun h ↦ hx₂'.2 (mem_of_mem_erase h)) (mem_erase.mpr ⟨ha13, ha₁A⟩)
      (mem_erase.mpr ⟨ha23, ha₂A⟩) (notMem_erase a₃ A)
      (mem_erase.mpr ⟨Ne.symm ha34, ha₄A⟩)))
    (Or.inr (mem_six_neg₄ (fun h ↦ hx₁'.2 (mem_of_mem_erase h))
      (fun h ↦ hx₂'.2 (mem_of_mem_erase h)) (mem_erase.mpr ⟨ha14, ha₁A⟩)
      (mem_erase.mpr ⟨ha24, ha₂A⟩) (mem_erase.mpr ⟨ha34, ha₃A⟩)
      (notMem_erase a₄ A)))

/-- **Lemma 1(i), total degree bound**: if `A` does not correspond to
the empty split or a trivial split, then `deg r S A ≤ 6`. -/
theorem deg_le_six_of_not_empty_or_trivial {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    (h0 : #A ≠ 0) (h1 : #A ≠ 1) (hn1 : #A ≠ #X - 1) :
    deg r S A ≤ 6 := by
  have hsub : A ⊆ X.erase r := subset_erase_of_mem_splitVertexSet hr hA
  have hle : #A ≤ #X - 1 := by
    have := card_le_card hsub
    rwa [card_erase_of_mem hr] at this
  have hout := outDeg_le_three_of_one_lt_card hr hS hA (by omega)
  have hin := inDeg_le_three_of_card_lt_sub_one hr hS hA (by omega)
  rw [deg_def]
  omega

/-- **Lemma 1(ii)**: if `A` corresponds to a 2-split, then
`deg r S A ≤ 5`. -/
theorem deg_le_five_of_size_eq_two {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    (hsz : (Split.ofSubset X A (subset_of_mem_splitVertexSet hr hA)).size = 2) :
    deg r S A ≤ 5 := by
  have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hA
  rw [Split.size_ofSubset, card_sdiff_of_subset hAX] at hsz
  have hleX : #A ≤ #X := card_le_card hAX
  have hout_sdiff := outDeg_le_card_sdiff hr S hA
  have hin_card := inDeg_le_card r S A
  have hout3 : outDeg r S A ≤ 3 := outDeg_le_three_of_one_lt_card hr hS hA (by omega)
  have hin3 : inDeg r S A ≤ 3 := inDeg_le_three_of_card_lt_sub_one hr hS hA (by omega)
  rw [deg_def]
  omega

/-- **Lemma 1(iii)**: every vertex `A ∈ splitVertexSet r S`
satisfies `deg r S A ≤ #X - 1` (covering in particular `#A ∈ {0, 1, #X - 1}`). -/
theorem deg_le_card_sub_one {X : Finset α} {r : α} (hr : r ∈ X) (S : SplitSystem X)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) :
    deg r S A ≤ #X - 1 := by
  have hsub : A ⊆ X.erase r := subset_erase_of_mem_splitVertexSet hr hA
  have hle : #A ≤ #X - 1 := by
    have := card_le_card hsub
    rwa [card_erase_of_mem hr] at this
  have hout := outDeg_le_card_sdiff hr S hA
  have hin := inDeg_le_card r S A
  rw [deg_def]
  omega

end DegreeBounds

end

end Papers.arxiv_2608_23275
