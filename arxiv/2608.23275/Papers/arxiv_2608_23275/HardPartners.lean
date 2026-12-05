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

public import Papers.arxiv_2608_23275.DegreeBounds

import Mathlib.Tactic.FinCases

/-!
# Hard 6-Vertices and Partners

This module formalizes 6-vertices, hard 6-vertices, partners, and Lemma 2(i)–(ii) from Section 3
of Wu and Grünewald (`arXiv:2608.23275v1`) under
standard Lean axioms:

* `Papers.arxiv_2608_23275.IsSixVertex`, `Papers.arxiv_2608_23275.IsHardSixVertex`,
  `Papers.arxiv_2608_23275.IsPartner`: 6-vertices, hard 6-vertices, and partners.
* `Papers.arxiv_2608_23275.exists_partner_of_isHardSixVertex`: Lemma 2(i), every hard 6-vertex
  has at least one partner.
* `Papers.arxiv_2608_23275.outDeg_erase_eq_two_of_isPartner`,
  `Papers.arxiv_2608_23275.inDeg_insert_eq_two_of_isPartner`,
  `Papers.arxiv_2608_23275.IsPartner.exists_pair_deg_eq_two`: Lemma 2(ii), `d^+(A - a) = 2`
  and `d^-(A + b) = 2` for a partner `A - a + b` of a hard 6-vertex `A`.

## Source correspondence

`2-wc_0726.tex`:

* Section 3, L149: `IsSixVertex`, `IsHardSixVertex`, `IsPartner`.
* Section 3, Lemma 2(i)–(ii) (, L151–172):
  `exists_partner_of_isHardSixVertex`, `outDeg_erase_eq_two_of_isPartner`,
  `inDeg_insert_eq_two_of_isPartner`, `IsPartner.exists_pair_deg_eq_two`.
-/

open Finset Function

namespace Papers.arxiv_2608_23275

public section

section HardSixAndPartners

variable {α : Type*} [DecidableEq α]

/-- A vertex `A ∈ splitVertexSet r S` is a *6-vertex* if `deg r S A = 6`. -/
def IsSixVertex {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) : Prop :=
  A ∈ splitVertexSet r S ∧ deg r S A = 6

/-- Definitional unfolding of `IsSixVertex`. -/
lemma isSixVertex_def {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    IsSixVertex r S A = (A ∈ splitVertexSet r S ∧ deg r S A = 6) := by
  rfl

/-- Characterization of `IsSixVertex`. -/
@[simp]
theorem isSixVertex_iff {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    IsSixVertex r S A ↔ A ∈ splitVertexSet r S ∧ deg r S A = 6 :=
  Iff.rfl

/-- Every 6-vertex lies in `splitVertexSet r S`. -/
theorem IsSixVertex.mem_splitVertexSet {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : IsSixVertex r S A) : A ∈ splitVertexSet r S :=
  hA.1

/-- Every 6-vertex has total degree `6`. -/
theorem IsSixVertex.deg_eq {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : IsSixVertex r S A) : deg r S A = 6 :=
  hA.2

/-- A vertex `A ∈ splitVertexSet r S` is a *hard 6-vertex* if it has three in-neighbours
`A.erase aᵢ` and three out-neighbours `insert bᵢ A` (`i ∈ {1,2,3}`) such that each
`insert bᵢ (A.erase aᵢ)` also belongs to `splitVertexSet r S`. -/
def IsHardSixVertex {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) : Prop :=
  A ∈ splitVertexSet r S ∧ ∃ (a₁ a₂ a₃ b₁ b₂ b₃ : α),
    [a₁, a₂, a₃].Nodup ∧ [b₁, b₂, b₃].Nodup ∧
    A.filter (fun a ↦ A.erase a ∈ splitVertexSet r S) = {a₁, a₂, a₃} ∧
    (X.erase r \ A).filter (fun b ↦ insert b A ∈ splitVertexSet r S) = {b₁, b₂, b₃} ∧
    insert b₁ (A.erase a₁) ∈ splitVertexSet r S ∧
    insert b₂ (A.erase a₂) ∈ splitVertexSet r S ∧
    insert b₃ (A.erase a₃) ∈ splitVertexSet r S

/-- Definitional unfolding of `IsHardSixVertex`. -/
lemma isHardSixVertex_def {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    IsHardSixVertex r S A =
      (A ∈ splitVertexSet r S ∧ ∃ (a₁ a₂ a₃ b₁ b₂ b₃ : α),
        [a₁, a₂, a₃].Nodup ∧ [b₁, b₂, b₃].Nodup ∧
        A.filter (fun a ↦ A.erase a ∈ splitVertexSet r S) = {a₁, a₂, a₃} ∧
        (X.erase r \ A).filter (fun b ↦ insert b A ∈ splitVertexSet r S) = {b₁, b₂, b₃} ∧
        insert b₁ (A.erase a₁) ∈ splitVertexSet r S ∧
        insert b₂ (A.erase a₂) ∈ splitVertexSet r S ∧
        insert b₃ (A.erase a₃) ∈ splitVertexSet r S) := by
  rfl

/-- Every hard 6-vertex lies in `splitVertexSet r S`. -/
theorem IsHardSixVertex.mem_splitVertexSet {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : IsHardSixVertex r S A) : A ∈ splitVertexSet r S :=
  hA.1

/-- Unpack the witness triple of a hard 6-vertex. -/
theorem IsHardSixVertex.exists_witness {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : IsHardSixVertex r S A) :
    ∃ (a₁ a₂ a₃ b₁ b₂ b₃ : α),
      [a₁, a₂, a₃].Nodup ∧ [b₁, b₂, b₃].Nodup ∧
      A.filter (fun a ↦ A.erase a ∈ splitVertexSet r S) = {a₁, a₂, a₃} ∧
      (X.erase r \ A).filter (fun b ↦ insert b A ∈ splitVertexSet r S) = {b₁, b₂, b₃} ∧
      insert b₁ (A.erase a₁) ∈ splitVertexSet r S ∧
      insert b₂ (A.erase a₂) ∈ splitVertexSet r S ∧
      insert b₃ (A.erase a₃) ∈ splitVertexSet r S :=
  hA.2

private lemma card_triple_of_nodup {x₁ x₂ x₃ : α} (hnd : [x₁, x₂, x₃].Nodup) :
    #({x₁, x₂, x₃} : Finset α) = 3 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [hnd.2]
  · simp [hnd.1.1, hnd.1.2]

/-- Every hard 6-vertex has out-degree `3`. -/
theorem IsHardSixVertex.outDeg_eq_three {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : IsHardSixVertex r S A) : outDeg r S A = 3 := by
  rcases hA.2 with ⟨_, _, _, _, _, _, _, hnb, _, hout, _⟩
  rw [outDeg_def, hout, card_triple_of_nodup hnb]

/-- Every hard 6-vertex has in-degree `3`. -/
theorem IsHardSixVertex.inDeg_eq_three {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : IsHardSixVertex r S A) : inDeg r S A = 3 := by
  rcases hA.2 with ⟨_, _, _, _, _, _, hna, _, hin, _⟩
  rw [inDeg_def, hin, card_triple_of_nodup hna]

/-- Every hard 6-vertex is a 6-vertex. -/
theorem IsHardSixVertex.isSixVertex {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : IsHardSixVertex r S A) : IsSixVertex r S A :=
  ⟨hA.mem_splitVertexSet, by rw [deg_def, hA.outDeg_eq_three, hA.inDeg_eq_three]⟩

/-- Every hard 6-vertex has cardinality at least `3`. -/
theorem IsHardSixVertex.three_le_card {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : IsHardSixVertex r S A) : 3 ≤ #A := by
  have := hA.inDeg_eq_three
  have := inDeg_le_card r S A
  omega

/-- When `r ∈ X`, every hard 6-vertex satisfies `#A ≤ #X - 4`. -/
theorem IsHardSixVertex.card_le_sub_four {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} {A : Finset α} (hA : IsHardSixVertex r S A) :
    #A ≤ #X - 4 := by
  have hout := hA.outDeg_eq_three
  have hle := outDeg_le_card_sdiff hr S hA.mem_splitVertexSet
  have hge := hA.three_le_card
  omega

/-- A vertex `A'` is a *partner* of a hard 6-vertex `A` if `A' = insert b₁ (A.erase a₁)` for a
hard-6-vertex witness `(a₁, a₂, a₃, b₁, b₂, b₃)` of `A` such that none of the cross-pairs
`insert b₂ (A.erase a₁)`, `insert b₃ (A.erase a₁)`, `insert b₁ (A.erase a₂)`,
`insert b₁ (A.erase a₃)` lies in `splitVertexSet r S`. -/
def IsPartner {X : Finset α} (r : α) (S : SplitSystem X) (A A' : Finset α) : Prop :=
  A ∈ splitVertexSet r S ∧ A' ∈ splitVertexSet r S ∧ ∃ (a₁ a₂ a₃ b₁ b₂ b₃ : α),
    [a₁, a₂, a₃].Nodup ∧ [b₁, b₂, b₃].Nodup ∧
    A.filter (fun a ↦ A.erase a ∈ splitVertexSet r S) = {a₁, a₂, a₃} ∧
    (X.erase r \ A).filter (fun b ↦ insert b A ∈ splitVertexSet r S) = {b₁, b₂, b₃} ∧
    A' = insert b₁ (A.erase a₁) ∧
    insert b₂ (A.erase a₂) ∈ splitVertexSet r S ∧
    insert b₃ (A.erase a₃) ∈ splitVertexSet r S ∧
    insert b₂ (A.erase a₁) ∉ splitVertexSet r S ∧
    insert b₃ (A.erase a₁) ∉ splitVertexSet r S ∧
    insert b₁ (A.erase a₂) ∉ splitVertexSet r S ∧
    insert b₁ (A.erase a₃) ∉ splitVertexSet r S

/-- Definitional unfolding of `IsPartner`. -/
lemma isPartner_def {X : Finset α} (r : α) (S : SplitSystem X) (A A' : Finset α) :
    IsPartner r S A A' =
      (A ∈ splitVertexSet r S ∧ A' ∈ splitVertexSet r S ∧ ∃ (a₁ a₂ a₃ b₁ b₂ b₃ : α),
        [a₁, a₂, a₃].Nodup ∧ [b₁, b₂, b₃].Nodup ∧
        A.filter (fun a ↦ A.erase a ∈ splitVertexSet r S) = {a₁, a₂, a₃} ∧
        (X.erase r \ A).filter (fun b ↦ insert b A ∈ splitVertexSet r S) = {b₁, b₂, b₃} ∧
        A' = insert b₁ (A.erase a₁) ∧
        insert b₂ (A.erase a₂) ∈ splitVertexSet r S ∧
        insert b₃ (A.erase a₃) ∈ splitVertexSet r S ∧
        insert b₂ (A.erase a₁) ∉ splitVertexSet r S ∧
        insert b₃ (A.erase a₁) ∉ splitVertexSet r S ∧
        insert b₁ (A.erase a₂) ∉ splitVertexSet r S ∧
        insert b₁ (A.erase a₃) ∉ splitVertexSet r S) := by
  rfl

/-- If `IsPartner r S A A'`, then `A' ∈ splitVertexSet r S`. -/
theorem IsPartner.mem_splitVertexSet {X : Finset α} {r : α} {S : SplitSystem X}
    {A A' : Finset α} (hp : IsPartner r S A A') : A' ∈ splitVertexSet r S :=
  hp.2.1

/-- If `IsPartner r S A A'`, then `A` is a hard 6-vertex. -/
theorem IsPartner.isHardSixVertex {X : Finset α} {r : α} {S : SplitSystem X}
    {A A' : Finset α} (hp : IsPartner r S A A') : IsHardSixVertex r S A := by
  rcases hp with ⟨hA, hA', a₁, a₂, a₃, b₁, b₂, b₃, ha, hb, hin, hout, hEq, h2, h3, _⟩
  exact ⟨hA, a₁, a₂, a₃, b₁, b₂, b₃, ha, hb, hin, hout, hEq ▸ hA', h2, h3⟩

/-- Unpack the witness tuple of `IsPartner r S A A'`. -/
theorem IsPartner.exists_witness {X : Finset α} {r : α} {S : SplitSystem X}
    {A A' : Finset α} (hp : IsPartner r S A A') :
    ∃ (a₁ a₂ a₃ b₁ b₂ b₃ : α),
      [a₁, a₂, a₃].Nodup ∧ [b₁, b₂, b₃].Nodup ∧
      A.filter (fun a ↦ A.erase a ∈ splitVertexSet r S) = {a₁, a₂, a₃} ∧
      (X.erase r \ A).filter (fun b ↦ insert b A ∈ splitVertexSet r S) = {b₁, b₂, b₃} ∧
      A' = insert b₁ (A.erase a₁) ∧
      insert b₁ (A.erase a₁) ∈ splitVertexSet r S ∧
      insert b₂ (A.erase a₂) ∈ splitVertexSet r S ∧
      insert b₃ (A.erase a₃) ∈ splitVertexSet r S ∧
      insert b₂ (A.erase a₁) ∉ splitVertexSet r S ∧
      insert b₃ (A.erase a₁) ∉ splitVertexSet r S ∧
      insert b₁ (A.erase a₂) ∉ splitVertexSet r S ∧
      insert b₁ (A.erase a₃) ∉ splitVertexSet r S := by
  rcases hp with ⟨_, hA', a₁, a₂, a₃, b₁, b₂, b₃, ha, hb, hin, hout, hEq,
    h2, h3, h12, h13, h21, h31⟩
  exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, ha, hb, hin, hout, hEq, hEq ▸ hA', h2, h3, h12, h13, h21, h31⟩

/-- A partner of `A` has the same cardinality as `A`. -/
theorem IsPartner.card_eq {X : Finset α} {r : α} {S : SplitSystem X}
    {A A' : Finset α} (hp : IsPartner r S A A') : #A' = #A := by
  rcases hp.exists_witness with ⟨a₁, _, _, b₁, _, _, _, _, hin, hout, hEq, _⟩
  have ha₁ : a₁ ∈ A := by
    have : a₁ ∈ A.filter (fun a ↦ A.erase a ∈ splitVertexSet r S) := by rw [hin]; simp
    exact (mem_filter.mp this).1
  have hb₁ : b₁ ∉ A := by
    have : b₁ ∈ (X.erase r \ A).filter (fun b ↦ insert b A ∈ splitVertexSet r S) := by
      rw [hout]; simp
    exact (mem_sdiff.mp (mem_filter.mp this).1).2
  rw [hEq, card_insert_of_notMem (fun h ↦ hb₁ (mem_of_mem_erase h)), card_erase_of_mem ha₁]
  have := card_pos.mpr ⟨a₁, ha₁⟩
  omega

/-- A partner of `A` is distinct from `A`. -/
theorem IsPartner.ne_self {X : Finset α} {r : α} {S : SplitSystem X}
    {A A' : Finset α} (hp : IsPartner r S A A') : A' ≠ A := by
  rcases hp.exists_witness with ⟨a₁, _, _, b₁, _, _, _, _, _, hout, hEq, _⟩
  have hb₁ : b₁ ∉ A := by
    have : b₁ ∈ (X.erase r \ A).filter (fun b ↦ insert b A ∈ splitVertexSet r S) := by
      rw [hout]; simp
    exact (mem_sdiff.mp (mem_filter.mp this).1).2
  intro h
  have : b₁ ∈ A := h ▸ hEq ▸ mem_insert_self b₁ (A.erase a₁)
  exact hb₁ this

/-- Construct `IsPartner r S A (insert b₁ (A.erase a₁))` directly from a hard-6-vertex witness
with no cross-edges out of `(a₁, b₁)`. -/
theorem IsPartner.of_witness {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : A ∈ splitVertexSet r S) {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (ha : [a₁, a₂, a₃].Nodup) (hb : [b₁, b₂, b₃].Nodup)
    (hin : A.filter (fun a ↦ A.erase a ∈ splitVertexSet r S) = {a₁, a₂, a₃})
    (hout : (X.erase r \ A).filter (fun b ↦ insert b A ∈ splitVertexSet r S) = {b₁, b₂, b₃})
    (h1 : insert b₁ (A.erase a₁) ∈ splitVertexSet r S)
    (h2 : insert b₂ (A.erase a₂) ∈ splitVertexSet r S)
    (h3 : insert b₃ (A.erase a₃) ∈ splitVertexSet r S)
    (h12 : insert b₂ (A.erase a₁) ∉ splitVertexSet r S)
    (h13 : insert b₃ (A.erase a₁) ∉ splitVertexSet r S)
    (h21 : insert b₁ (A.erase a₂) ∉ splitVertexSet r S)
    (h31 : insert b₁ (A.erase a₃) ∉ splitVertexSet r S) :
    IsPartner r S A (insert b₁ (A.erase a₁)) :=
  ⟨hA, h1, a₁, a₂, a₃, b₁, b₂, b₃, ha, hb, hin, hout, rfl, h2, h3, h12, h13, h21, h31⟩

/-- Given a hard 6-vertex witness `(a, b)` indexed by `Fin 3` whose slot `i` has no cross-edges
to the other two slots, `insert (b i) (A.erase (a i))` is a partner of `A`. -/
theorem IsPartner.exists_witness_with_pair {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : A ∈ splitVertexSet r S) {a b : Fin 3 → α}
    (ha : [a 0, a 1, a 2].Nodup) (hb : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    (i : Fin 3)
    (hrow : ∀ j : Fin 3, j ≠ i → insert (b j) (A.erase (a i)) ∉ splitVertexSet r S)
    (hcol : ∀ j : Fin 3, j ≠ i → insert (b i) (A.erase (a j)) ∉ splitVertexSet r S) :
    IsPartner r S A (insert (b i) (A.erase (a i))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at ha hb
  rcases ha with ⟨⟨ha01, ha02⟩, ha12⟩
  rcases hb with ⟨⟨hb01, hb02⟩, hb12⟩
  have htriple_swap : ∀ {x y z : α}, ({x, y, z} : Finset α) = {y, x, z} := by
    intro x y z; ext w; simp only [mem_insert, mem_singleton]; exact or_left_comm
  have htriple_rot : ∀ {x y z : α}, ({x, y, z} : Finset α) = {z, x, y} := by
    intro x y z; ext w; simp only [mem_insert, mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  fin_cases i
  · exact IsPartner.of_witness hA
      (by simp [ha01, ha02, ha12]) (by simp [hb01, hb02, hb12])
      hin hout (hdiag 0) (hdiag 1) (hdiag 2)
      (hrow 1 (by decide)) (hrow 2 (by decide)) (hcol 1 (by decide)) (hcol 2 (by decide))
  · exact IsPartner.of_witness hA
      (by simp [Ne.symm ha01, ha02, ha12]) (by simp [Ne.symm hb01, hb02, hb12])
      (hin.trans htriple_swap) (hout.trans htriple_swap)
      (hdiag 1) (hdiag 0) (hdiag 2)
      (hrow 0 (by decide)) (hrow 2 (by decide)) (hcol 0 (by decide)) (hcol 2 (by decide))
  · exact IsPartner.of_witness hA
      (by simp [ha01, Ne.symm ha02, Ne.symm ha12])
      (by simp [hb01, Ne.symm hb02, Ne.symm hb12])
      (hin.trans htriple_rot) (hout.trans htriple_rot)
      (hdiag 2) (hdiag 0) (hdiag 1)
      (hrow 0 (by decide)) (hrow 1 (by decide)) (hcol 0 (by decide)) (hcol 1 (by decide))

end HardSixAndPartners

section HardPartnersLemma

/-- Pairwise disequalities characterizing `[x₁, x₂, x₃].Nodup`. -/
lemma nodup_triple_iff {α : Type*} {x₁ x₂ x₃ : α} :
    [x₁, x₂, x₃].Nodup ↔ (x₁ ≠ x₂ ∧ x₁ ≠ x₃) ∧ x₂ ≠ x₃ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]

private lemma nodup_perm_three {α : Type*} {f : Fin 3 → α} (hf : [f 0, f 1, f 2].Nodup)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    [f i, f j, f k].Nodup := by
  rcases nodup_triple_iff.mp hf with ⟨⟨h01, h02⟩, h12⟩
  rw [nodup_triple_iff]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | contradiction
    | exact ⟨⟨h01, h02⟩, h12⟩
    | exact ⟨⟨h02, h01⟩, h12.symm⟩
    | exact ⟨⟨h01.symm, h12⟩, h02⟩
    | exact ⟨⟨h12, h01.symm⟩, h02.symm⟩
    | exact ⟨⟨h02.symm, h12.symm⟩, h01⟩
    | exact ⟨⟨h12.symm, h02.symm⟩, h01.symm⟩

variable {α : Type*} [DecidableEq α]

private lemma refute_hard_row_three {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (hb₁ : b₁ ∈ X.erase r \ A) (hb₂ : b₂ ∈ X.erase r \ A) (hb₃ : b₃ ∈ X.erase r \ A)
    (hnda : [a₁, a₂, a₃].Nodup) (hndb : [b₁, b₂, b₃].Nodup)
    (h11 : insert b₁ (A.erase a₁) ∈ splitVertexSet r S)
    (h12 : insert b₂ (A.erase a₁) ∈ splitVertexSet r S)
    (h13 : insert b₃ (A.erase a₁) ∈ splitVertexSet r S) :
    False := by
  have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hA
  have hdisj : ∀ a ∈ A, ∀ b ∈ X.erase r \ A, a ≠ b :=
    fun a ha b hb h ↦ (mem_sdiff.mp hb).2 (h ▸ ha)
  rcases nodup_triple_iff.mp hnda with ⟨⟨ha12, ha13⟩, ha23⟩
  rcases nodup_triple_iff.mp hndb with ⟨⟨hb12, hb13⟩, hb23⟩
  have hnd : [a₂, a₃, a₁, b₁, b₂, b₃].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha23, Ne.symm ha12, hdisj a₂ ha₂ b₁ hb₁, hdisj a₂ ha₂ b₂ hb₂, hdisj a₂ ha₂ b₃ hb₃⟩,
      ⟨Ne.symm ha13, hdisj a₃ ha₃ b₁ hb₁, hdisj a₃ ha₃ b₂ hb₂, hdisj a₃ ha₃ b₃ hb₃⟩,
      ⟨hdisj a₁ ha₁ b₁ hb₁, hdisj a₁ ha₁ b₂ hb₂, hdisj a₁ ha₁ b₃ hb₃⟩,
      ⟨hb12, hb13⟩, hb23⟩
  have hb₁A := (mem_sdiff.mp hb₁).2
  have hb₂A := (mem_sdiff.mp hb₂).2
  have hb₃A := (mem_sdiff.mp hb₃).2
  refine not_four_vertices_of_mem_iff hr hS hA h11 h12 h13
    (hAX ha₂) (hAX ha₃) (hAX ha₁)
    (erase_subset r X (mem_sdiff.mp hb₁).1)
    (erase_subset r X (mem_sdiff.mp hb₂).1)
    (erase_subset r X (mem_sdiff.mp hb₃).1) hnd
    (Or.inl (mem_six_pos₁ ha₂ ha₃ ha₁ hb₁A hb₂A hb₃A))
    (Or.inl (mem_six_pos₂
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha12, ha₂⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha13, ha₃⟩))
      (fun h ↦ hdisj a₁ ha₁ b₁ hb₁ ((mem_insert.mp h).resolve_right (notMem_erase a₁ A)))
      (mem_insert_self b₁ (A.erase a₁))
      (fun h ↦ hb₂A (mem_of_mem_erase ((mem_insert.mp h).resolve_left (Ne.symm hb12))))
      (fun h ↦ hb₃A (mem_of_mem_erase ((mem_insert.mp h).resolve_left (Ne.symm hb13))))))
    (Or.inl (mem_six_pos₃
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha12, ha₂⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha13, ha₃⟩))
      (fun h ↦ hdisj a₁ ha₁ b₂ hb₂ ((mem_insert.mp h).resolve_right (notMem_erase a₁ A)))
      (fun h ↦ hb₁A (mem_of_mem_erase ((mem_insert.mp h).resolve_left hb12)))
      (mem_insert_self b₂ (A.erase a₁))
      (fun h ↦ hb₃A (mem_of_mem_erase ((mem_insert.mp h).resolve_left (Ne.symm hb23))))))
    (Or.inl (mem_six_pos₄
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha12, ha₂⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha13, ha₃⟩))
      (fun h ↦ hdisj a₁ ha₁ b₃ hb₃ ((mem_insert.mp h).resolve_right (notMem_erase a₁ A)))
      (fun h ↦ hb₁A (mem_of_mem_erase ((mem_insert.mp h).resolve_left hb13)))
      (fun h ↦ hb₂A (mem_of_mem_erase ((mem_insert.mp h).resolve_left hb23)))
      (mem_insert_self b₃ (A.erase a₁))))

private lemma refute_hard_col_three {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (hb₁ : b₁ ∈ X.erase r \ A) (hb₂ : b₂ ∈ X.erase r \ A) (hb₃ : b₃ ∈ X.erase r \ A)
    (hnda : [a₁, a₂, a₃].Nodup) (hndb : [b₁, b₂, b₃].Nodup)
    (h11 : insert b₁ (A.erase a₁) ∈ splitVertexSet r S)
    (h21 : insert b₁ (A.erase a₂) ∈ splitVertexSet r S)
    (h31 : insert b₁ (A.erase a₃) ∈ splitVertexSet r S) :
    False := by
  have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hA
  have hdisj : ∀ a ∈ A, ∀ b ∈ X.erase r \ A, b ≠ a :=
    fun a ha b hb h ↦ (mem_sdiff.mp hb).2 (h ▸ ha)
  rcases nodup_triple_iff.mp hnda with ⟨⟨ha12, ha13⟩, ha23⟩
  rcases nodup_triple_iff.mp hndb with ⟨⟨hb12, hb13⟩, hb23⟩
  have hnd : [b₂, b₃, b₁, a₁, a₂, a₃].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hb23, Ne.symm hb12, hdisj a₁ ha₁ b₂ hb₂, hdisj a₂ ha₂ b₂ hb₂, hdisj a₃ ha₃ b₂ hb₂⟩,
      ⟨Ne.symm hb13, hdisj a₁ ha₁ b₃ hb₃, hdisj a₂ ha₂ b₃ hb₃, hdisj a₃ ha₃ b₃ hb₃⟩,
      ⟨hdisj a₁ ha₁ b₁ hb₁, hdisj a₂ ha₂ b₁ hb₁, hdisj a₃ ha₃ b₁ hb₁⟩,
      ⟨ha12, ha13⟩, ha23⟩
  have hb₁A := (mem_sdiff.mp hb₁).2
  have hb₂A := (mem_sdiff.mp hb₂).2
  have hb₃A := (mem_sdiff.mp hb₃).2
  refine not_four_vertices_of_mem_iff hr hS hA h11 h21 h31
    (erase_subset r X (mem_sdiff.mp hb₂).1)
    (erase_subset r X (mem_sdiff.mp hb₃).1)
    (erase_subset r X (mem_sdiff.mp hb₁).1)
    (hAX ha₁) (hAX ha₂) (hAX ha₃) hnd
    (Or.inr (mem_six_neg₁ hb₂A hb₃A hb₁A ha₁ ha₂ ha₃))
    (Or.inr (mem_six_neg₂
      (fun h ↦ hb₂A ((mem_insert.mp h).resolve_left (Ne.symm hb12) |> mem_of_mem_erase))
      (fun h ↦ hb₃A ((mem_insert.mp h).resolve_left (Ne.symm hb13) |> mem_of_mem_erase))
      (mem_insert_self b₁ (A.erase a₁))
      (fun h ↦ hdisj a₁ ha₁ b₁ hb₁ ((mem_insert.mp h).resolve_right (notMem_erase a₁ A)).symm)
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha12, ha₂⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha13, ha₃⟩))))
    (Or.inr (mem_six_neg₃
      (fun h ↦ hb₂A ((mem_insert.mp h).resolve_left (Ne.symm hb12) |> mem_of_mem_erase))
      (fun h ↦ hb₃A ((mem_insert.mp h).resolve_left (Ne.symm hb13) |> mem_of_mem_erase))
      (mem_insert_self b₁ (A.erase a₂))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha12, ha₁⟩))
      (fun h ↦ hdisj a₂ ha₂ b₁ hb₁ ((mem_insert.mp h).resolve_right (notMem_erase a₂ A)).symm)
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha23, ha₃⟩))))
    (Or.inr (mem_six_neg₄
      (fun h ↦ hb₂A ((mem_insert.mp h).resolve_left (Ne.symm hb12) |> mem_of_mem_erase))
      (fun h ↦ hb₃A ((mem_insert.mp h).resolve_left (Ne.symm hb13) |> mem_of_mem_erase))
      (mem_insert_self b₁ (A.erase a₃))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha13, ha₁⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha23, ha₂⟩))
      (fun h ↦ hdisj a₃ ha₃ b₁ hb₁ ((mem_insert.mp h).resolve_right (notMem_erase a₃ A)).symm)))

private lemma refute_hard_path2 {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (hb₁ : b₁ ∈ X.erase r \ A) (hb₂ : b₂ ∈ X.erase r \ A) (hb₃ : b₃ ∈ X.erase r \ A)
    (hnda : [a₁, a₂, a₃].Nodup) (hndb : [b₁, b₂, b₃].Nodup)
    (h33 : insert b₃ (A.erase a₃) ∈ splitVertexSet r S)
    (h31 : insert b₁ (A.erase a₃) ∈ splitVertexSet r S)
    (h12 : insert b₂ (A.erase a₁) ∈ splitVertexSet r S)
    (h22 : insert b₂ (A.erase a₂) ∈ splitVertexSet r S) :
    False := by
  have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hA
  have hdisj : ∀ a ∈ A, ∀ b ∈ X.erase r \ A, a ≠ b :=
    fun a ha b hb h ↦ (mem_sdiff.mp hb).2 (h ▸ ha)
  rcases nodup_triple_iff.mp hnda with ⟨⟨ha12, ha13⟩, ha23⟩
  rcases nodup_triple_iff.mp hndb with ⟨⟨hb12, hb13⟩, hb23⟩
  have hnd : [a₃, b₂, b₁, b₃, a₁, a₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hdisj a₃ ha₃ b₂ hb₂, hdisj a₃ ha₃ b₁ hb₁, hdisj a₃ ha₃ b₃ hb₃,
        Ne.symm ha13, Ne.symm ha23⟩,
      ⟨Ne.symm hb12, hb23, Ne.symm (hdisj a₁ ha₁ b₂ hb₂), Ne.symm (hdisj a₂ ha₂ b₂ hb₂)⟩,
      ⟨hb13, Ne.symm (hdisj a₁ ha₁ b₁ hb₁), Ne.symm (hdisj a₂ ha₂ b₁ hb₁)⟩,
      ⟨Ne.symm (hdisj a₁ ha₁ b₃ hb₃), Ne.symm (hdisj a₂ ha₂ b₃ hb₃)⟩, ha12⟩
  have hb₁A := (mem_sdiff.mp hb₁).2
  have hb₂A := (mem_sdiff.mp hb₂).2
  have hb₃A := (mem_sdiff.mp hb₃).2
  refine not_four_vertices_of_mem_iff hr hS h33 h31 h22 h12
    (hAX ha₃) (erase_subset r X (mem_sdiff.mp hb₂).1)
    (erase_subset r X (mem_sdiff.mp hb₁).1) (erase_subset r X (mem_sdiff.mp hb₃).1)
    (hAX ha₁) (hAX ha₂) hnd
    (Or.inr (mem_six_neg₁
      (fun h ↦ (hdisj a₃ ha₃ b₃ hb₃) ((mem_insert.mp h).resolve_right (notMem_erase a₃ A)))
      (fun h ↦ hb₂A (mem_of_mem_erase ((mem_insert.mp h).resolve_left hb23)))
      (fun h ↦ hb₁A (mem_of_mem_erase ((mem_insert.mp h).resolve_left hb13)))
      (mem_insert_self b₃ (A.erase a₃))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha13, ha₁⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha23, ha₂⟩))))
    (Or.inr (mem_six_neg₂
      (fun h ↦ (hdisj a₃ ha₃ b₁ hb₁) ((mem_insert.mp h).resolve_right (notMem_erase a₃ A)))
      (fun h ↦ hb₂A (mem_of_mem_erase ((mem_insert.mp h).resolve_left (Ne.symm hb12))))
      (mem_insert_self b₁ (A.erase a₃))
      (fun h ↦ hb₃A (mem_of_mem_erase ((mem_insert.mp h).resolve_left (Ne.symm hb13))))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha13, ha₁⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha23, ha₂⟩))))
    (Or.inl (mem_six_pos₃
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha23, ha₃⟩))
      (mem_insert_self b₂ (A.erase a₂))
      (fun h ↦ hb₁A (mem_of_mem_erase ((mem_insert.mp h).resolve_left hb12)))
      (fun h ↦ hb₃A (mem_of_mem_erase ((mem_insert.mp h).resolve_left (Ne.symm hb23))))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha12, ha₁⟩))
      (fun h ↦ hdisj a₂ ha₂ b₂ hb₂ ((mem_insert.mp h).resolve_right (notMem_erase a₂ A)))))
    (Or.inl (mem_six_pos₄
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha13, ha₃⟩))
      (mem_insert_self b₂ (A.erase a₁))
      (fun h ↦ hb₁A (mem_of_mem_erase ((mem_insert.mp h).resolve_left hb12)))
      (fun h ↦ hb₃A (mem_of_mem_erase ((mem_insert.mp h).resolve_left (Ne.symm hb23))))
      (fun h ↦ hdisj a₁ ha₁ b₂ hb₂ ((mem_insert.mp h).resolve_right (notMem_erase a₁ A)))
      (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha12, ha₂⟩))))

/-- **Lemma 2(i)**: every hard 6-vertex has at least one partner. -/
theorem exists_partner_of_isHardSixVertex {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : IsHardSixVertex r S A) :
    ∃ A', IsPartner r S A A' := by
  rcases hA with ⟨hAmem, a₁, a₂, a₃, b₁, b₂, b₃, ha, hb, hin, hout, hd₁, hd₂, hd₃⟩
  have ha₁ : a₁ ∈ A := (mem_filter.mp (hin ▸ (by simp : a₁ ∈ ({a₁, a₂, a₃} : Finset α)))).1
  have ha₂ : a₂ ∈ A := (mem_filter.mp (hin ▸ (by simp : a₂ ∈ ({a₁, a₂, a₃} : Finset α)))).1
  have ha₃ : a₃ ∈ A := (mem_filter.mp (hin ▸ (by simp : a₃ ∈ ({a₁, a₂, a₃} : Finset α)))).1
  have hb₁ : b₁ ∈ X.erase r \ A :=
    (mem_filter.mp (hout ▸ (by simp : b₁ ∈ ({b₁, b₂, b₃} : Finset α)))).1
  have hb₂ : b₂ ∈ X.erase r \ A :=
    (mem_filter.mp (hout ▸ (by simp : b₂ ∈ ({b₁, b₂, b₃} : Finset α)))).1
  have hb₃ : b₃ ∈ X.erase r \ A :=
    (mem_filter.mp (hout ▸ (by simp : b₃ ∈ ({b₁, b₂, b₃} : Finset α)))).1
  let a : Fin 3 → α := ![a₁, a₂, a₃]
  let b : Fin 3 → α := ![b₁, b₂, b₃]
  have ha_mem : ∀ i : Fin 3, a i ∈ A := fun i ↦ by fin_cases i <;> assumption
  have hb_mem : ∀ i : Fin 3, b i ∈ X.erase r \ A := fun i ↦ by fin_cases i <;> assumption
  have ha_nd : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → [a i, a j, a k].Nodup :=
    nodup_perm_three ha
  have hb_nd : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → [b i, b j, b k].Nodup :=
    nodup_perm_three hb
  have hdiag : ∀ i : Fin 3, insert (b i) (A.erase (a i)) ∈ splitVertexSet r S :=
    fun i ↦ by fin_cases i <;> assumption
  have hthird_fin : ∀ i j k m : Fin 3, i ≠ j → i ≠ k → j ≠ k → m ≠ k → m = i ∨ m = j := by
    decide
  have hk_fin : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
  have hno_cross : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      insert (b j) (A.erase (a i)) ∈ splitVertexSet r S →
      insert (b k) (A.erase (a k)) ∈ splitVertexSet r S →
      (∀ m : Fin 3, m ≠ k → insert (b m) (A.erase (a k)) ∉ splitVertexSet r S) ∧
      (∀ m : Fin 3, m ≠ k → insert (b k) (A.erase (a m)) ∉ splitVertexSet r S) := by
    intro i j k hij hik hjk hc _
    refine ⟨fun m hmk hm ↦ ?_, fun m hmk hm ↦ ?_⟩
    · rcases hthird_fin i j k m hij hik hjk hmk with hm_eq | hm_eq <;> subst hm_eq
      · exact refute_hard_path2 hr hS hAmem (ha_mem m) (ha_mem j) (ha_mem k)
          (hb_mem m) (hb_mem j) (hb_mem k) (ha_nd hij hik hjk) (hb_nd hij hik hjk)
          (hdiag k) hm hc (hdiag j)
      · exact refute_hard_col_three hr hS hAmem (ha_mem i) (ha_mem k) (ha_mem m)
          (hb_mem m) (hb_mem i) (hb_mem k) (ha_nd hik hij hjk.symm)
          (hb_nd hij.symm hjk hik) hc hm (hdiag m)
    · rcases hthird_fin i j k m hij hik hjk hmk with hm_eq | hm_eq <;> subst hm_eq
      · exact refute_hard_row_three hr hS hAmem (ha_mem m) (ha_mem j) (ha_mem k)
          (hb_mem m) (hb_mem j) (hb_mem k) (ha_nd hij hik hjk) (hb_nd hij hik hjk)
          (hdiag m) hc hm
      · exact refute_hard_path2 hr hS hAmem (ha_mem m) (ha_mem k) (ha_mem i)
          (hb_mem m) (hb_mem k) (hb_mem i) (ha_nd hjk hij.symm hik.symm)
          (hb_nd hjk hij.symm hik.symm) (hdiag i) hc hm (hdiag k)
  by_cases hcross : ∃ i j : Fin 3, i ≠ j ∧ insert (b j) (A.erase (a i)) ∈ splitVertexSet r S
  · rcases hcross with ⟨i, j, hij, hmem⟩
    rcases hk_fin i j hij with ⟨k, hik, hjk⟩
    obtain ⟨hrow, hcol⟩ := hno_cross hij hik hjk hmem (hdiag k)
    exact ⟨insert (b k) (A.erase (a k)),
      IsPartner.exists_witness_with_pair hAmem ha hb hin hout hdiag k hrow hcol⟩
  · push Not at hcross
    exact ⟨insert (b 0) (A.erase (a 0)),
      IsPartner.exists_witness_with_pair hAmem ha hb hin hout hdiag 0
        (fun j hj ↦ hcross 0 j hj.symm) (fun j hj ↦ hcross j 0 hj)⟩

/-- Uniqueness of the swapped pair `(a, b)` in `insert b (A.erase a)` when `a ∈ A` and
`b ∉ A`. -/
lemma eq_witness_pair_of_insert_erase_eq {A : Finset α}
    {a b a' b' : α} (ha : a ∈ A) (hb : b ∉ A)
    (heq : insert b (A.erase a) = insert b' (A.erase a')) :
    a' = a ∧ b' = b := by
  have ha_not : a ∉ insert b' (A.erase a') := by
    rw [← heq]
    intro h
    rcases mem_insert.mp h with rfl | h'
    · exact hb ha
    · exact (mem_erase.mp h').1 rfl
  have ha_eq : a = a' := by
    by_contra hne
    exact ha_not (mem_insert_of_mem (mem_erase.mpr ⟨hne, ha⟩))
  have hb_mem : b ∈ insert b' (A.erase a') := heq ▸ mem_insert_self b (A.erase a)
  have hb_eq : b = b' := by
    rcases mem_insert.mp hb_mem with h | h
    · exact h
    · exact (hb (mem_of_mem_erase h)).elim
  exact ⟨ha_eq.symm, hb_eq.symm⟩

/-- **Lemma 2(ii), out-degree part**: if `A' = insert b (A.erase a)`
is a partner of `A`, then `outDeg r S (A.erase a) = 2`. -/
theorem outDeg_erase_eq_two_of_isPartner {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A' : Finset α} (hp : IsPartner r S A A')
    {a b : α} (ha : a ∈ A) (hb : b ∉ A) (hA' : A' = insert b (A.erase a)) :
    outDeg r S (A.erase a) = 2 := by
  rcases hp with ⟨hAmem, hA'mem, a₁, a₂, a₃, b₁, b₂, b₃, hnda, hndb, hin, hout, hEq,
    _, _, h12, h13, _, _⟩
  have ha₂ : a₂ ∈ A := (mem_filter.mp (hin ▸ (by simp : a₂ ∈ ({a₁, a₂, a₃} : Finset α)))).1
  have ha₃ : a₃ ∈ A := (mem_filter.mp (hin ▸ (by simp : a₃ ∈ ({a₁, a₂, a₃} : Finset α)))).1
  have hb₁f := mem_filter.mp (hout ▸ (by simp : b₁ ∈ ({b₁, b₂, b₃} : Finset α)))
  have hb₂f := mem_filter.mp (hout ▸ (by simp : b₂ ∈ ({b₁, b₂, b₃} : Finset α)))
  have hb₃f := mem_filter.mp (hout ▸ (by simp : b₃ ∈ ({b₁, b₂, b₃} : Finset α)))
  obtain ⟨ha_eq, hb_eq⟩ := eq_witness_pair_of_insert_erase_eq ha hb (hA'.symm.trans hEq)
  subst a₁
  subst b₁
  have hb₁s := mem_sdiff.mp hb₁f.1
  have hb₂s := mem_sdiff.mp hb₂f.1
  have hb₃s := mem_sdiff.mp hb₃f.1
  have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hAmem
  have hAE : A ⊆ X.erase r := subset_erase_of_mem_splitVertexSet hr hAmem
  have hfilt : (X.erase r \ A.erase a).filter
      (fun x ↦ insert x (A.erase a) ∈ splitVertexSet r S) = {a, b} := by
    apply Subset.antisymm
    · intro b' hb'
      rcases mem_filter.mp hb' with ⟨hbs, hbins⟩
      rcases mem_sdiff.mp hbs with ⟨hb'X, hb'not⟩
      by_cases hba : b' = a
      · simp [hba]
      · by_cases hbb : b' = b
        · simp [hbb]
        · exfalso
          have hb'A : b' ∉ A := fun h ↦ hb'not (mem_erase.mpr ⟨hba, h⟩)
          have hb'ne2 : b' ≠ b₂ := fun h ↦ h12 (h ▸ hbins)
          have hb'ne3 : b' ≠ b₃ := fun h ↦ h13 (h ▸ hbins)
          rcases nodup_triple_iff.mp hnda with ⟨⟨ha12, ha13⟩, ha23⟩
          rcases nodup_triple_iff.mp hndb with ⟨⟨hb12, hb13⟩, hb23⟩
          have hdisj : ∀ x ∈ A, ∀ y ∈ X.erase r \ A, x ≠ y :=
            fun x hx y hy h ↦ (mem_sdiff.mp hy).2 (h ▸ hx)
          have hnd6 : [a₂, a₃, b, b₂, b₃, b'].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨ha23, hdisj a₂ ha₂ b hb₁f.1, hdisj a₂ ha₂ b₂ hb₂f.1,
                hdisj a₂ ha₂ b₃ hb₃f.1, hdisj a₂ ha₂ b' (mem_sdiff.mpr ⟨hb'X, hb'A⟩)⟩,
              ⟨hdisj a₃ ha₃ b hb₁f.1, hdisj a₃ ha₃ b₂ hb₂f.1, hdisj a₃ ha₃ b₃ hb₃f.1,
                hdisj a₃ ha₃ b' (mem_sdiff.mpr ⟨hb'X, hb'A⟩)⟩,
              ⟨hb12, hb13, Ne.symm hbb⟩, ⟨hb23, Ne.symm hb'ne2⟩, Ne.symm hb'ne3⟩
          refine not_four_vertices_of_mem_iff hr hS hb₁f.2 hb₂f.2 hb₃f.2 hbins
            (hAX ha₂) (hAX ha₃) (erase_subset r X hb₁s.1) (erase_subset r X hb₂s.1)
            (erase_subset r X hb₃s.1) (erase_subset r X hb'X) hnd6
            (Or.inl (mem_six_pos₁ (mem_insert_of_mem ha₂) (mem_insert_of_mem ha₃)
              (mem_insert_self b A)
              (fun h ↦ hb₂s.2 ((mem_insert.mp h).resolve_left (Ne.symm hb12)))
              (fun h ↦ hb₃s.2 ((mem_insert.mp h).resolve_left (Ne.symm hb13)))
              (fun h ↦ hb'A ((mem_insert.mp h).resolve_left hbb))))
            (Or.inl (mem_six_pos₂ (mem_insert_of_mem ha₂) (mem_insert_of_mem ha₃)
              (fun h ↦ hb₁s.2 ((mem_insert.mp h).resolve_left hb12))
              (mem_insert_self b₂ A)
              (fun h ↦ hb₃s.2 ((mem_insert.mp h).resolve_left (Ne.symm hb23)))
              (fun h ↦ hb'A ((mem_insert.mp h).resolve_left hb'ne2))))
            (Or.inl (mem_six_pos₃ (mem_insert_of_mem ha₂) (mem_insert_of_mem ha₃)
              (fun h ↦ hb₁s.2 ((mem_insert.mp h).resolve_left hb13))
              (fun h ↦ hb₂s.2 ((mem_insert.mp h).resolve_left hb23))
              (mem_insert_self b₃ A)
              (fun h ↦ hb'A ((mem_insert.mp h).resolve_left hb'ne3))))
            (Or.inl (mem_six_pos₄
              (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha12, ha₂⟩))
              (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ha13, ha₃⟩))
              (fun h ↦ hb₁s.2 (mem_of_mem_erase ((mem_insert.mp h).resolve_left (Ne.symm hbb))))
              (fun h ↦ hb₂s.2 (mem_of_mem_erase ((mem_insert.mp h).resolve_left (Ne.symm hb'ne2))))
              (fun h ↦ hb₃s.2 (mem_of_mem_erase ((mem_insert.mp h).resolve_left (Ne.symm hb'ne3))))
              (mem_insert_self b' (A.erase a))))
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx_eq | hx_eq <;> rw [hx_eq]
      · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hAE ha, notMem_erase a A⟩,
          by rw [insert_erase ha]; exact hAmem⟩
      · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb₁s.1, fun h ↦ hb (mem_of_mem_erase h)⟩,
          hEq ▸ hA'mem⟩
  rw [outDeg_def, hfilt]
  exact card_pair (fun h ↦ hb (h ▸ ha))

/-- **Lemma 2(ii), in-degree part**: if `A' = insert b (A.erase a)`
is a partner of `A`, then `inDeg r S (insert b A) = 2`. -/
theorem inDeg_insert_eq_two_of_isPartner {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A' : Finset α} (hp : IsPartner r S A A')
    {a b : α} (ha : a ∈ A) (hb : b ∉ A) (hA' : A' = insert b (A.erase a)) :
    inDeg r S (insert b A) = 2 := by
  rcases hp with ⟨hAmem, hA'mem, a₁, a₂, a₃, b₁, b₂, b₃, hnda, hndb, hin, hout, hEq,
    _, _, _, _, h21, h31⟩
  have ha₁f := mem_filter.mp (hin ▸ (by simp : a₁ ∈ ({a₁, a₂, a₃} : Finset α)))
  have ha₂f := mem_filter.mp (hin ▸ (by simp : a₂ ∈ ({a₁, a₂, a₃} : Finset α)))
  have ha₃f := mem_filter.mp (hin ▸ (by simp : a₃ ∈ ({a₁, a₂, a₃} : Finset α)))
  have hb₁s := mem_sdiff.mp (mem_filter.mp (hout ▸ (by simp : b₁ ∈ ({b₁, b₂, b₃} : Finset α)))).1
  have hb₂s := mem_sdiff.mp (mem_filter.mp (hout ▸ (by simp : b₂ ∈ ({b₁, b₂, b₃} : Finset α)))).1
  have hb₃s := mem_sdiff.mp (mem_filter.mp (hout ▸ (by simp : b₃ ∈ ({b₁, b₂, b₃} : Finset α)))).1
  obtain ⟨ha_eq, hb_eq⟩ := eq_witness_pair_of_insert_erase_eq ha hb (hA'.symm.trans hEq)
  subst a₁
  subst b₁
  have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hAmem
  have hba : b ≠ a := fun h ↦ hb (h ▸ ha)
  have hbe : ∀ x : α, x ≠ b → (insert b A).erase x = insert b (A.erase x) :=
    fun x hxb ↦ erase_insert_of_ne hxb.symm
  have hfilt : (insert b A).filter
      (fun x ↦ (insert b A).erase x ∈ splitVertexSet r S) = {b, a} := by
    apply Subset.antisymm
    · intro a' ha'
      rcases mem_filter.mp ha' with ⟨ha'ins, ha'er⟩
      by_cases hab' : a' = b
      · simp [hab']
      · by_cases haa' : a' = a
        · simp [haa']
        · exfalso
          have ha'A : a' ∈ A := (mem_insert.mp ha'ins).resolve_left hab'
          have ha'ne2 : a' ≠ a₂ := fun h ↦ by
            have hb2' : a₂ ≠ b := fun h2 ↦ hb (h2 ▸ ha₂f.1)
            rw [h, hbe a₂ hb2'] at ha'er
            exact h21 ha'er
          have ha'ne3 : a' ≠ a₃ := fun h ↦ by
            have hb3' : a₃ ≠ b := fun h3 ↦ hb (h3 ▸ ha₃f.1)
            rw [h, hbe a₃ hb3'] at ha'er
            exact h31 ha'er
          rcases nodup_triple_iff.mp hnda with ⟨⟨ha12, ha13⟩, ha23⟩
          rcases nodup_triple_iff.mp hndb with ⟨⟨hb12, hb13⟩, hb23⟩
          have hdisj : ∀ x ∈ A, ∀ y ∈ X.erase r \ A, y ≠ x :=
            fun x hx y hy h ↦ (mem_sdiff.mp hy).2 (h ▸ hx)
          have hnd6 : [b₂, b₃, a, a₂, a₃, a'].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hb23, hdisj a ha₁f.1 b₂ (mem_sdiff.mpr hb₂s),
                hdisj a₂ ha₂f.1 b₂ (mem_sdiff.mpr hb₂s), hdisj a₃ ha₃f.1 b₂ (mem_sdiff.mpr hb₂s),
                hdisj a' ha'A b₂ (mem_sdiff.mpr hb₂s)⟩,
              ⟨hdisj a ha₁f.1 b₃ (mem_sdiff.mpr hb₃s), hdisj a₂ ha₂f.1 b₃ (mem_sdiff.mpr hb₃s),
                hdisj a₃ ha₃f.1 b₃ (mem_sdiff.mpr hb₃s), hdisj a' ha'A b₃ (mem_sdiff.mpr hb₃s)⟩,
              ⟨ha12, ha13, Ne.symm haa'⟩, ⟨ha23, Ne.symm ha'ne2⟩, Ne.symm ha'ne3⟩
          refine not_four_vertices_of_mem_iff hr hS ha₁f.2 ha₂f.2 ha₃f.2 ha'er
            (erase_subset r X hb₂s.1) (erase_subset r X hb₃s.1)
            (hAX ha₁f.1) (hAX ha₂f.1) (hAX ha₃f.1) (hAX ha'A) hnd6
            (Or.inr (mem_six_neg₁ (fun h ↦ hb₂s.2 (mem_of_mem_erase h))
              (fun h ↦ hb₃s.2 (mem_of_mem_erase h)) (notMem_erase a A)
              (mem_erase.mpr ⟨Ne.symm ha12, ha₂f.1⟩)
              (mem_erase.mpr ⟨Ne.symm ha13, ha₃f.1⟩)
              (mem_erase.mpr ⟨haa', ha'A⟩)))
            (Or.inr (mem_six_neg₂ (fun h ↦ hb₂s.2 (mem_of_mem_erase h))
              (fun h ↦ hb₃s.2 (mem_of_mem_erase h))
              (mem_erase.mpr ⟨ha12, ha₁f.1⟩)
              (notMem_erase a₂ A)
              (mem_erase.mpr ⟨Ne.symm ha23, ha₃f.1⟩)
              (mem_erase.mpr ⟨ha'ne2, ha'A⟩)))
            (Or.inr (mem_six_neg₃ (fun h ↦ hb₂s.2 (mem_of_mem_erase h))
              (fun h ↦ hb₃s.2 (mem_of_mem_erase h))
              (mem_erase.mpr ⟨ha13, ha₁f.1⟩)
              (mem_erase.mpr ⟨ha23, ha₂f.1⟩)
              (notMem_erase a₃ A)
              (mem_erase.mpr ⟨ha'ne3, ha'A⟩)))
            (Or.inr (mem_six_neg₄
              (fun h ↦ by
                rcases mem_insert.mp (mem_of_mem_erase h) with h' | h'
                · exact hb12 h'.symm
                · exact hb₂s.2 h')
              (fun h ↦ by
                rcases mem_insert.mp (mem_of_mem_erase h) with h' | h'
                · exact hb13 h'.symm
                · exact hb₃s.2 h')
              (mem_erase.mpr ⟨Ne.symm haa', mem_insert_of_mem ha₁f.1⟩)
              (mem_erase.mpr ⟨Ne.symm ha'ne2, mem_insert_of_mem ha₂f.1⟩)
              (mem_erase.mpr ⟨Ne.symm ha'ne3, mem_insert_of_mem ha₃f.1⟩)
              (notMem_erase a' (insert b A))))
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx_eq | hx_eq <;> rw [hx_eq]
      · exact mem_filter.mpr ⟨mem_insert_self b A, by rw [erase_insert hb]; exact hAmem⟩
      · refine mem_filter.mpr ⟨mem_insert_of_mem ha, ?_⟩
        rw [hbe a hba.symm]
        exact hEq ▸ hA'mem
  rw [inDeg_def, hfilt]
  exact card_pair hba

/-- If `IsPartner r S A A'` and `a ∈ A \ A'`, then `outDeg r S (A.erase a) = 2`. -/
theorem IsPartner.outDeg_erase_eq_two {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A' : Finset α} (hp : IsPartner r S A A') {a : α} (ha : a ∈ A \ A') :
    outDeg r S (A.erase a) = 2 := by
  rcases hp.exists_witness with ⟨a₁, _, _, b₁, _, _, _, _, hin, hout, hEq, _⟩
  have ha₁ : a₁ ∈ A := (mem_filter.mp (hin ▸ (by simp : a₁ ∈ ({a₁, _, _} : Finset α)))).1
  have hb₁ : b₁ ∉ A :=
    (mem_sdiff.mp (mem_filter.mp (hout ▸ (by simp : b₁ ∈ ({b₁, _, _} : Finset α)))).1).2
  rcases mem_sdiff.mp ha with ⟨haA, haA'⟩
  have haeq : a = a₁ := by
    by_contra hne
    exact haA' (hEq ▸ mem_insert_of_mem (mem_erase.mpr ⟨hne, haA⟩))
  subst haeq
  exact outDeg_erase_eq_two_of_isPartner hr hS hp ha₁ hb₁ hEq

/-- If `IsPartner r S A A'` and `b ∈ A' \ A`, then `inDeg r S (insert b A) = 2`. -/
theorem IsPartner.inDeg_insert_eq_two {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A' : Finset α} (hp : IsPartner r S A A') {b : α} (hb : b ∈ A' \ A) :
    inDeg r S (insert b A) = 2 := by
  rcases hp.exists_witness with ⟨a₁, _, _, b₁, _, _, _, _, hin, hout, hEq, _⟩
  have ha₁ : a₁ ∈ A := (mem_filter.mp (hin ▸ (by simp : a₁ ∈ ({a₁, _, _} : Finset α)))).1
  have hb₁ : b₁ ∉ A :=
    (mem_sdiff.mp (mem_filter.mp (hout ▸ (by simp : b₁ ∈ ({b₁, _, _} : Finset α)))).1).2
  rcases mem_sdiff.mp hb with ⟨hbA', hbA⟩
  have hbeq : b = b₁ := by
    rw [hEq] at hbA'
    rcases mem_insert.mp hbA' with rfl | h
    · rfl
    · exact (hbA (mem_of_mem_erase h)).elim
  subst hbeq
  exact inDeg_insert_eq_two_of_isPartner hr hS hp ha₁ hb₁ hEq

/-- Convenient witness bundle for Lemma 2(ii): `A' = insert b (A.erase a)` with `a ∈ A`,
`b ∈ X.erase r \ A`, `outDeg r S (A.erase a) = 2`, and `inDeg r S (insert b A) = 2`. -/
theorem IsPartner.exists_pair_deg_eq_two {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A' : Finset α} (hp : IsPartner r S A A') :
    ∃ a ∈ A, ∃ b ∈ X.erase r \ A,
      A' = insert b (A.erase a) ∧
      A.erase a ∈ splitVertexSet r S ∧
      insert b A ∈ splitVertexSet r S ∧
      outDeg r S (A.erase a) = 2 ∧
      inDeg r S (insert b A) = 2 := by
  rcases hp.exists_witness with ⟨a₁, _, _, b₁, _, _, _, _, hin, hout, hEq, _⟩
  have ha₁f := mem_filter.mp (hin ▸ (by simp : a₁ ∈ ({a₁, _, _} : Finset α)))
  have hb₁f := mem_filter.mp (hout ▸ (by simp : b₁ ∈ ({b₁, _, _} : Finset α)))
  have hb₁s := mem_sdiff.mp hb₁f.1
  refine ⟨a₁, ha₁f.1, b₁, hb₁f.1, hEq, ha₁f.2, hb₁f.2,
    outDeg_erase_eq_two_of_isPartner hr hS hp ha₁f.1 hb₁s.2 hEq,
    inDeg_insert_eq_two_of_isPartner hr hS hp ha₁f.1 hb₁s.2 hEq⟩

end HardPartnersLemma

end

end Papers.arxiv_2608_23275
