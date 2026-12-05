module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.Defs

import Mathlib.Tactic.Linarith

/-!
# Edge Counting, Degree Partitioning, and Surplus Indices on Antipath Blow-ups

Helper API for relative neighborhoods (`outNeighborsIn`, `inNeighborsIn`), bipartite arc counts
(reusing canonical `Digraph.arcCountBetween` from
`PaperLib.Combinatorics.Digraph.RobustExpander`), oriented degree counting bounds, blow-up
midpoint pair decompositions, and left/right surplus indices (`IsLeftSurplus`, `IsRightSurplus`).

## Main declarations

- `Papers.arxiv_2607_24738.outNeighborsIn`, `Papers.arxiv_2607_24738.inNeighborsIn`,
  `Papers.arxiv_2607_24738.inDegree_add_card_outNeighborsIn_le`
- `Papers.arxiv_2607_24738.arcCountBetween_blowupMidFinset`,
  `Papers.arxiv_2607_24738.arcCountBetween_blowupMidFinset_last`
- `Papers.arxiv_2607_24738.IsLeftSurplus`, `Papers.arxiv_2607_24738.IsRightSurplus`,
  `Papers.arxiv_2607_24738.isRightSurplus_iff_isLeftSurplus_reverse`

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 1.1 (`lines 197–199`): `outNeighborsIn`, `inNeighborsIn`, and `Digraph.arcCountBetween`.
  - Section 2 (`lines 250–251`): `IsLeftSurplus`, `IsRightSurplus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### Section 1: Relative Neighborhoods and Oriented Degree Bounds -/

section RelativeNeighborhoods

variable {V : Type*}

/-- Out-neighbors of `u` inside a finite vertex set `W`. -/
noncomputable def outNeighborsIn (D : Digraph V) (u : V) (W : Finset V) : Finset V := by
  classical exact W.filter fun w ↦ D.Adj u w

/-- Definitional unfolding of `outNeighborsIn`. -/
lemma outNeighborsIn_def (D : Digraph V) (u : V) (W : Finset V) :
    outNeighborsIn D u W = by classical exact W.filter fun w ↦ D.Adj u w := (rfl)

@[simp, grind =] theorem mem_outNeighborsIn {D : Digraph V} {u w : V} {W : Finset V} :
    w ∈ outNeighborsIn D u W ↔ w ∈ W ∧ D.Adj u w := by
  classical simp [outNeighborsIn_def]

theorem outNeighborsIn_subset {D : Digraph V} {u : V} {W : Finset V} :
    outNeighborsIn D u W ⊆ W := fun _ hw ↦ (mem_outNeighborsIn.mp hw).1

theorem card_outNeighborsIn_le {D : Digraph V} {u : V} {W : Finset V} :
    #(outNeighborsIn D u W) ≤ #W := Finset.card_le_card outNeighborsIn_subset

/-- In-neighbors of `v` inside a finite vertex set `U`. -/
noncomputable def inNeighborsIn (D : Digraph V) (v : V) (U : Finset V) : Finset V := by
  classical exact U.filter fun u ↦ D.Adj u v

/-- Definitional unfolding of `inNeighborsIn`. -/
lemma inNeighborsIn_def (D : Digraph V) (v : V) (U : Finset V) :
    inNeighborsIn D v U = by classical exact U.filter fun u ↦ D.Adj u v := (rfl)

@[simp, grind =] theorem mem_inNeighborsIn {D : Digraph V} {u v : V} {U : Finset V} :
    u ∈ inNeighborsIn D v U ↔ u ∈ U ∧ D.Adj u v := by
  classical simp [inNeighborsIn_def]

theorem inNeighborsIn_subset {D : Digraph V} {v : V} {U : Finset V} :
    inNeighborsIn D v U ⊆ U := fun _ hu ↦ (mem_inNeighborsIn.mp hu).1

theorem card_inNeighborsIn_le {D : Digraph V} {v : V} {U : Finset V} :
    #(inNeighborsIn D v U) ≤ #U := Finset.card_le_card inNeighborsIn_subset

@[simp] theorem outNeighborsIn_reverse (D : Digraph V) (u : V) (W : Finset V) :
    outNeighborsIn D.reverse u W = inNeighborsIn D u W := by
  ext w; simp [reverse_adj]

@[simp] theorem inNeighborsIn_reverse (D : Digraph V) (v : V) (U : Finset V) :
    inNeighborsIn D.reverse v U = outNeighborsIn D v U := by
  ext u; simp [reverse_adj]

theorem outNeighborsIn_sdiff [DecidableEq V] {D : Digraph V} {u : V} {W A : Finset V} :
    outNeighborsIn D u (W \ A) = outNeighborsIn D u W \ A := by
  ext w; simp only [mem_outNeighborsIn, mem_sdiff]; tauto

theorem inNeighborsIn_sdiff [DecidableEq V] {D : Digraph V} {v : V} {U A : Finset V} :
    inNeighborsIn D v (U \ A) = inNeighborsIn D v U \ A := by
  ext u; simp only [mem_inNeighborsIn, mem_sdiff]; tauto

theorem disjoint_outNeighborsIn_inNeighborsIn {D : Digraph V} (hD : D.IsOriented)
    (u : V) (S : Finset V) : Disjoint (outNeighborsIn D u S) (inNeighborsIn D u S) :=
  Finset.disjoint_left.mpr fun _ hw1 hw2 ↦
    hD (mem_outNeighborsIn.mp hw1).2 (mem_inNeighborsIn.mp hw2).2

theorem card_outNeighborsIn_add_inNeighborsIn_le {D : Digraph V} (hD : D.IsOriented)
    (u : V) (S : Finset V) :
    #(outNeighborsIn D u S) + #(inNeighborsIn D u S) ≤ #S := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_outNeighborsIn_inNeighborsIn hD u S)]
  exact Finset.card_le_card (Finset.union_subset outNeighborsIn_subset inNeighborsIn_subset)

theorem card_inNeighborsIn_univ [Fintype V] (D : Digraph V) (u : V) :
    #(inNeighborsIn D u Finset.univ) = D.inDegree u := by
  classical
  rw [D.inDegree_eq_card_filter u]
  congr 1

theorem card_outNeighborsIn_univ [Fintype V] (D : Digraph V) (u : V) :
    #(outNeighborsIn D u Finset.univ) = D.outDegree u := by
  classical
  rw [D.outDegree_eq_card_filter u]
  congr 1

theorem card_outNeighborsIn_eq_outDegree_of_subset [Fintype V] {D : Digraph V} {u : V}
    {S : Finset V} (hsub : ∀ w, D.Adj u w → w ∈ S) :
    #(outNeighborsIn D u S) = D.outDegree u := by
  rw [← card_outNeighborsIn_univ]
  congr 1; ext w; simp only [mem_outNeighborsIn, mem_univ, true_and]
  exact ⟨And.right, fun h ↦ ⟨hsub w h, h⟩⟩

theorem card_inNeighborsIn_eq_inDegree_of_subset [Fintype V] {D : Digraph V} {v : V}
    {S : Finset V} (hsub : ∀ u, D.Adj u v → u ∈ S) :
    #(inNeighborsIn D v S) = D.inDegree v := by
  rw [← card_inNeighborsIn_univ]
  congr 1; ext u; simp only [mem_inNeighborsIn, mem_univ, true_and]
  exact ⟨And.right, fun h ↦ ⟨hsub u h, h⟩⟩

/-- Master oriented degree-counting inequality: for any finite oriented digraph `D`, vertex `u`,
and sets `S, A`, `D.inDegree u + #(outNeighborsIn D u (S \ A))` is bounded by
`#(S \ A) + #(inNeighborsIn D u A) + #(inNeighborsIn D u univ \ S)`. -/
theorem inDegree_add_card_outNeighborsIn_le [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (u : V) (S A : Finset V) :
    D.inDegree u + #(outNeighborsIn D u (S \ A)) ≤
      #(S \ A) + #(inNeighborsIn D u A) + #(inNeighborsIn D u Finset.univ \ S) := by
  classical
  have h1 : D.inDegree u ≤ #(inNeighborsIn D u S) + #(inNeighborsIn D u Finset.univ \ S) := by
    rw [← card_inNeighborsIn_univ]
    calc #(inNeighborsIn D u Finset.univ)
        ≤ #(inNeighborsIn D u S ∪ (inNeighborsIn D u Finset.univ \ S)) := by
          refine Finset.card_le_card fun w hw ↦ ?_
          by_cases hwS : w ∈ S
          · exact Finset.mem_union_left _ (mem_inNeighborsIn.mpr ⟨hwS, (mem_inNeighborsIn.mp hw).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwS⟩)
      _ ≤ #(inNeighborsIn D u S) + #(inNeighborsIn D u Finset.univ \ S) :=
          Finset.card_union_le _ _
  have h2 : #(inNeighborsIn D u S) ≤ #(inNeighborsIn D u (S \ A)) + #(inNeighborsIn D u A) := by
    calc #(inNeighborsIn D u S)
        ≤ #(inNeighborsIn D u (S \ A) ∪ inNeighborsIn D u A) := by
          refine Finset.card_le_card fun w hw ↦ ?_
          obtain ⟨hwS, hwu⟩ := mem_inNeighborsIn.mp hw
          by_cases hwA : w ∈ A
          · exact Finset.mem_union_right _ (mem_inNeighborsIn.mpr ⟨hwA, hwu⟩)
          · exact Finset.mem_union_left _
              (mem_inNeighborsIn.mpr ⟨Finset.mem_sdiff.mpr ⟨hwS, hwA⟩, hwu⟩)
      _ ≤ #(inNeighborsIn D u (S \ A)) + #(inNeighborsIn D u A) := Finset.card_union_le _ _
  have h3 := card_outNeighborsIn_add_inNeighborsIn_le hD u (S \ A)
  omega

end RelativeNeighborhoods

/-! ### Section 2: Bipartite Arc Counts and Surplus Indices -/

section ArcCountBetween

variable {V : Type*}

theorem arcCountBetween_eq_sum_outNeighborsIn (D : Digraph V) (U W : Finset V) :
    D.arcCountBetween U W = ∑ u ∈ U, #(outNeighborsIn D u W) := by
  classical
  rw [Digraph.arcCountBetween_eq_card_filter]
  have hfilter : (U ×ˢ W).filter (fun p ↦ D.Adj p.1 p.2) =
      U.biUnion fun u ↦ (outNeighborsIn D u W).map
        ⟨fun w ↦ (u, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨u, w⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_map, mem_outNeighborsIn, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hu, hw⟩, hadj⟩
      exact ⟨u, hu, w, ⟨hw, hadj⟩, rfl, rfl⟩
    · rintro ⟨u', hu', w', ⟨hw', hadj⟩, rfl, rfl⟩
      exact ⟨⟨hu', hw'⟩, hadj⟩
  rw [hfilter, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.card_map _
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rcases Finset.mem_map.mp hp1 with ⟨w₁, _, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨w₂, _, hEq⟩
    exact hne (Prod.ext_iff.mp hEq).1.symm

theorem arcCountBetween_eq_sum_inNeighborsIn (D : Digraph V) (U W : Finset V) :
    D.arcCountBetween U W = ∑ w ∈ W, #(inNeighborsIn D w U) := by
  classical
  rw [Digraph.arcCountBetween_eq_card_filter]
  have hfilter : (U ×ˢ W).filter (fun p ↦ D.Adj p.1 p.2) =
      W.biUnion fun w ↦ (inNeighborsIn D w U).map
        ⟨fun u ↦ (u, w), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
    ext ⟨u, w⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_map, mem_inNeighborsIn, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hu, hw⟩, hadj⟩
      exact ⟨w, hw, u, ⟨hu, hadj⟩, rfl, rfl⟩
    · rintro ⟨w', hw', u', ⟨hu', hadj⟩, rfl, rfl⟩
      exact ⟨⟨hu', hw'⟩, hadj⟩
  rw [hfilter, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ Finset.card_map _
  · intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rcases Finset.mem_map.mp hp1 with ⟨u₁, _, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨u₂, _, hEq⟩
    exact hne (Prod.ext_iff.mp hEq).2.symm

theorem arcCountBetween_singleton_left (D : Digraph V) (u : V) (W : Finset V) :
    D.arcCountBetween {u} W = #(outNeighborsIn D u W) := by
  rw [arcCountBetween_eq_sum_outNeighborsIn, Finset.sum_singleton]

theorem arcCountBetween_singleton_right (D : Digraph V) (U : Finset V) (w : V) :
    D.arcCountBetween U {w} = #(inNeighborsIn D w U) := by
  rw [arcCountBetween_eq_sum_inNeighborsIn, Finset.sum_singleton]

theorem arcCountBetween_singleton_singleton (D : Digraph V) (u w : V) :
    arcCountBetween D {u} {w} = by classical exact if D.Adj u w then 1 else 0 := by
  rw [arcCountBetween_singleton_left]
  split_ifs with hadj
  · rw [show outNeighborsIn D u {w} = {w} by
      ext z; simp only [mem_outNeighborsIn, mem_singleton]
      exact ⟨And.left, fun hz ↦ ⟨hz, hz ▸ hadj⟩⟩, Finset.card_singleton]
  · rw [show outNeighborsIn D u {w} = ∅ by
      ext z; simp only [mem_outNeighborsIn, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl; exact hadj, Finset.card_empty]

theorem arcCountBetween_singleton_self_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) (u : V) :
    arcCountBetween D {u} {u} = 0 := by
  rw [arcCountBetween_singleton_singleton]
  split_ifs with hadj
  · exact absurd hadj (hD.not_adj_self u)
  · rfl

theorem arcCountBetween_union_left [DecidableEq V] (D : Digraph V) {U₁ U₂ : Finset V}
    (hdisj : Disjoint U₁ U₂) (W : Finset V) :
    arcCountBetween D (U₁ ∪ U₂) W = arcCountBetween D U₁ W + arcCountBetween D U₂ W := by
  simp only [arcCountBetween_eq_sum_outNeighborsIn, Finset.sum_union hdisj]

theorem arcCountBetween_union_right [DecidableEq V] (D : Digraph V) (U : Finset V)
    {W₁ W₂ : Finset V} (hdisj : Disjoint W₁ W₂) :
    arcCountBetween D U (W₁ ∪ W₂) = arcCountBetween D U W₁ + arcCountBetween D U W₂ := by
  simp only [arcCountBetween_eq_sum_inNeighborsIn, Finset.sum_union hdisj]

theorem arcCountBetween_pair_right [DecidableEq V] (D : Digraph V) (U : Finset V) {w₁ w₂ : V}
    (hne : w₁ ≠ w₂) :
    arcCountBetween D U {w₁, w₂} = #(inNeighborsIn D w₁ U) + #(inNeighborsIn D w₂ U) := by
  rw [show ({w₁, w₂} : Finset V) = {w₁} ∪ {w₂} by ext; simp,
    arcCountBetween_union_right _ _ (Finset.disjoint_singleton.mpr hne),
    arcCountBetween_singleton_right, arcCountBetween_singleton_right]

theorem arcCountBetween_pair_left [DecidableEq V] (D : Digraph V) {u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (W : Finset V) :
    arcCountBetween D {u₁, u₂} W = #(outNeighborsIn D u₁ W) + #(outNeighborsIn D u₂ W) := by
  rw [← arcCountBetween_reverse, arcCountBetween_pair_right _ _ hne]
  simp only [inNeighborsIn_reverse]

theorem arcCountBetween_le_mul (D : Digraph V) (U W : Finset V) :
    arcCountBetween D U W ≤ #U * #W := by
  calc arcCountBetween D U W = ∑ _ ∈ U, #(outNeighborsIn D _ W) :=
        arcCountBetween_eq_sum_outNeighborsIn D U W
    _ ≤ ∑ _ ∈ U, #W := Finset.sum_le_sum fun _ _ ↦ card_outNeighborsIn_le
    _ = #U * #W := by simp

theorem arcCountBetween_le_card_left (D : Digraph V) (U : Finset V) (w : V) :
    arcCountBetween D U {w} ≤ #U := by
  rw [arcCountBetween_singleton_right]; exact card_inNeighborsIn_le

theorem arcCountBetween_le_card_right (D : Digraph V) (u : V) (W : Finset V) :
    arcCountBetween D {u} W ≤ #W := by
  rw [arcCountBetween_singleton_left]; exact card_outNeighborsIn_le

theorem arcCountBetween_oriented_singleton_add_le {D : Digraph V} (hD : D.IsOriented)
    (U : Finset V) (w : V) :
    arcCountBetween D U {w} + arcCountBetween D {w} U ≤ #U := by
  rw [arcCountBetween_singleton_right, arcCountBetween_singleton_left, add_comm]
  exact card_outNeighborsIn_add_inNeighborsIn_le hD w U

theorem arcCountBetween_eq_sum_outDegree_of_subset [Fintype V] {D : Digraph V} {U W : Finset V}
    (hsub : ∀ u ∈ U, ∀ w, D.Adj u w → w ∈ W) :
    arcCountBetween D U W = ∑ u ∈ U, D.outDegree u := by
  rw [arcCountBetween_eq_sum_outNeighborsIn]
  exact Finset.sum_congr rfl fun u hu ↦ card_outNeighborsIn_eq_outDegree_of_subset (hsub u hu)

theorem arcCountBetween_eq_sum_inDegree_of_subset [Fintype V] {D : Digraph V} {U W : Finset V}
    (hsub : ∀ w ∈ W, ∀ u, D.Adj u w → u ∈ U) :
    arcCountBetween D U W = ∑ w ∈ W, D.inDegree w := by
  rw [arcCountBetween_eq_sum_inNeighborsIn]
  exact Finset.sum_congr rfl fun w hw ↦ card_inNeighborsIn_eq_inDegree_of_subset (hsub w hw)

theorem arcCountBetween_biUnion_right [DecidableEq V] {ι : Type*} (D : Digraph V) (U : Finset V)
    (s : Finset ι) (f : ι → Finset V) (hdisj : Set.PairwiseDisjoint (s : Set ι) f) :
    arcCountBetween D U (s.biUnion f) = ∑ i ∈ s, arcCountBetween D U (f i) := by
  rw [arcCountBetween_eq_sum_inNeighborsIn, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ (arcCountBetween_eq_sum_inNeighborsIn D U (f i)).symm

theorem arcCountBetween_biUnion_left [DecidableEq V] {ι : Type*} (D : Digraph V) (s : Finset ι)
    (f : ι → Finset V) (hdisj : Set.PairwiseDisjoint (s : Set ι) f) (W : Finset V) :
    arcCountBetween D (s.biUnion f) W = ∑ i ∈ s, arcCountBetween D (f i) W := by
  rw [← arcCountBetween_reverse, arcCountBetween_biUnion_right D.reverse W s f hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ arcCountBetween_reverse D W (f i)

private lemma blowupMidFinset_partition_left [DecidableEq V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (v : Fin (2 * ℓ) → V) :
    blowupMidFinset v =
      ({v ⟨0, by omega⟩, v ⟨2 * ℓ - 1, by omega⟩} : Finset V) ∪
        (Finset.Icc 1 (ℓ - 1)).biUnion
          (fun i ↦ if hi : 1 ≤ i ∧ i + 1 ≤ ℓ
            then ({v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} : Finset V)
            else ∅) := by
  ext x
  simp only [mem_blowupMidFinset, mem_union, mem_insert, mem_singleton, mem_biUnion, mem_Icc]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj0 : j.val = 0
    · exact .inl (.inl (congrArg v (Fin.ext hj0)))
    · by_cases hjL : j.val = 2 * ℓ - 1
      · exact .inl (.inr (congrArg v (Fin.ext hjL)))
      · right
        have hpos : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
        have hlt : j.val < 2 * ℓ - 1 := lt_of_le_of_ne (by omega) hjL
        let i := (j.val + 1) / 2
        have hi_bnd : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
        refine ⟨i, ⟨hi_bnd.1, by omega⟩, ?_⟩
        split_ifs
        rw [mem_insert, mem_singleton]
        by_cases hp : j.val % 2 = 1
        · left; congr 1; apply Fin.ext; dsimp [i]; omega
        · right; congr 1; apply Fin.ext; dsimp [i]; omega
  · rintro ((rfl | rfl) | ⟨i, _, hi⟩)
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨2 * ℓ - 1, by omega⟩, rfl⟩
    · split_ifs at hi with hb
      · rw [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact ⟨_, rfl⟩
      · simp at hi

/-- Decompose `arcCountBetween D U (blowupMidFinset v)` into the two end-adjacent internal
vertices `{v 1, v (2ℓ)}` and the `ℓ - 1` middle pairs `{v (2i), v (2i+1)}`. -/
theorem arcCountBetween_blowupMidFinset [DecidableEq V] {D : Digraph V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (U : Finset V) {v : Fin (2 * ℓ) → V} (hv : Injective v) :
    arcCountBetween D U (blowupMidFinset v) =
      arcCountBetween D U {v ⟨0, by omega⟩} +
        arcCountBetween D U {v ⟨2 * ℓ - 1, by omega⟩} +
        ∑ i ∈ Finset.Icc 1 (ℓ - 1),
          if hi : 1 ≤ i ∧ i + 1 ≤ ℓ
          then arcCountBetween D U {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩}
          else 0 := by
  let pairFn : ℕ → Finset V := fun i ↦
    if hi : 1 ≤ i ∧ i + 1 ≤ ℓ then {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} else ∅
  have hpair_disj : Set.PairwiseDisjoint (Finset.Icc 1 (ℓ - 1) : Set ℕ) pairFn := by
    intro i hi j hj hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    have hbi : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨hi.1, by omega⟩
    have hbj : 1 ≤ j ∧ j + 1 ≤ ℓ := ⟨hj.1, by omega⟩
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    dsimp [pairFn] at hx1 hx2
    split_ifs at hx1 hx2
    simp only [mem_insert, mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
      have hval := congrArg Fin.val (hv h) <;> dsimp at hval <;> omega
  have hdisj_ends : Disjoint ({v ⟨0, by omega⟩} : Finset V) {v ⟨2 * ℓ - 1, by omega⟩} := by
    refine Finset.disjoint_singleton.mpr fun h ↦ ?_
    have hval := congrArg Fin.val (hv h); dsimp at hval; omega
  have hdisj_top : Disjoint ({v ⟨0, by omega⟩, v ⟨2 * ℓ - 1, by omega⟩} : Finset V)
      ((Finset.Icc 1 (ℓ - 1)).biUnion pairFn) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rw [Finset.mem_biUnion] at hx2
    obtain ⟨i, hi, hxi⟩ := hx2
    rw [Finset.mem_Icc] at hi
    have hbi : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨hi.1, by omega⟩
    dsimp [pairFn] at hxi
    split_ifs at hxi
    simp only [mem_insert, mem_singleton] at hx1 hxi
    rcases hx1 with rfl | rfl <;> rcases hxi with h | h <;>
      have hval := congrArg Fin.val (hv h) <;> dsimp at hval <;> omega
  rw [blowupMidFinset_partition_left hℓ v, arcCountBetween_union_right D U hdisj_top,
    show ({v ⟨0, by omega⟩, v ⟨2 * ℓ - 1, by omega⟩} : Finset V) =
      {v ⟨0, by omega⟩} ∪ {v ⟨2 * ℓ - 1, by omega⟩} by ext; simp,
    arcCountBetween_union_right D U hdisj_ends,
    arcCountBetween_biUnion_right D U (Finset.Icc 1 (ℓ - 1)) pairFn hpair_disj]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hbi : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨hi.1, by omega⟩
  dsimp [pairFn]
  split_ifs; rfl

private lemma blowupMidFinset_partition_right [DecidableEq V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (v : Fin (2 * ℓ) → V) :
    blowupMidFinset v =
      ({v ⟨2 * ℓ - 2, by omega⟩, v ⟨2 * ℓ - 1, by omega⟩} : Finset V) ∪
        (Finset.Icc 1 (ℓ - 1)).biUnion
          (fun i ↦ if hi : 1 ≤ i ∧ i + 1 ≤ ℓ
            then ({v ⟨2 * i - 2, by omega⟩, v ⟨2 * i - 1, by omega⟩} : Finset V)
            else ∅) := by
  ext x
  simp only [mem_blowupMidFinset, mem_union, mem_insert, mem_singleton, mem_biUnion, mem_Icc]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj1 : j.val = 2 * ℓ - 2
    · exact .inl (.inl (congrArg v (Fin.ext hj1)))
    · by_cases hj2 : j.val = 2 * ℓ - 1
      · exact .inl (.inr (congrArg v (Fin.ext hj2)))
      · right
        have hlt : j.val < 2 * ℓ - 2 := by omega
        let i := j.val / 2 + 1
        have hi_bnd : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
        refine ⟨i, ⟨hi_bnd.1, by omega⟩, ?_⟩
        split_ifs
        rw [mem_insert, mem_singleton]
        by_cases hp : j.val % 2 = 0
        · left; congr 1; apply Fin.ext; dsimp [i]; omega
        · right; congr 1; apply Fin.ext; dsimp [i]; omega
  · rintro ((rfl | rfl) | ⟨i, _, hi⟩)
    · exact ⟨⟨2 * ℓ - 2, by omega⟩, rfl⟩
    · exact ⟨⟨2 * ℓ - 1, by omega⟩, rfl⟩
    · split_ifs at hi with hb
      · rw [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact ⟨_, rfl⟩
      · simp at hi

/-- Decompose `arcCountBetween D {u} (blowupMidFinset v)` when `u = v (2ℓ - 1)` (with `D`
loopless) into `{v (2ℓ - 2)}` and the `ℓ - 1` shifted pairs `{v (2i - 2), v (2i - 1)}`. -/
theorem arcCountBetween_blowupMidFinset_last [DecidableEq V] {D : Digraph V} (hD : D.IsLoopless)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {v : Fin (2 * ℓ) → V} (hv : Injective v) :
    arcCountBetween D {v ⟨2 * ℓ - 1, by omega⟩} (blowupMidFinset v) =
      arcCountBetween D {v ⟨2 * ℓ - 1, by omega⟩} {v ⟨2 * ℓ - 2, by omega⟩} +
        ∑ i ∈ Finset.Icc 1 (ℓ - 1),
          if hi : 1 ≤ i ∧ i + 1 ≤ ℓ
          then arcCountBetween D {v ⟨2 * ℓ - 1, by omega⟩}
            {v ⟨2 * i - 2, by omega⟩, v ⟨2 * i - 1, by omega⟩}
          else 0 := by
  let u := v ⟨2 * ℓ - 1, by omega⟩
  let pairFn : ℕ → Finset V := fun i ↦
    if hi : 1 ≤ i ∧ i + 1 ≤ ℓ then {v ⟨2 * i - 2, by omega⟩, v ⟨2 * i - 1, by omega⟩} else ∅
  have hpair_disj : Set.PairwiseDisjoint (Finset.Icc 1 (ℓ - 1) : Set ℕ) pairFn := by
    intro i hi j hj hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    have hbi : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨hi.1, by omega⟩
    have hbj : 1 ≤ j ∧ j + 1 ≤ ℓ := ⟨hj.1, by omega⟩
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    dsimp [pairFn] at hx1 hx2
    split_ifs at hx1 hx2
    simp only [mem_insert, mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
      have hval := congrArg Fin.val (hv h) <;> dsimp at hval <;> omega
  have hdisj_ends : Disjoint ({v ⟨2 * ℓ - 2, by omega⟩} : Finset V) {u} := by
    refine Finset.disjoint_singleton.mpr fun h ↦ ?_
    have hval := congrArg Fin.val (hv h); dsimp at hval; omega
  have hdisj_top : Disjoint ({v ⟨2 * ℓ - 2, by omega⟩, u} : Finset V)
      ((Finset.Icc 1 (ℓ - 1)).biUnion pairFn) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rw [Finset.mem_biUnion] at hx2
    obtain ⟨i, hi, hxi⟩ := hx2
    rw [Finset.mem_Icc] at hi
    have hbi : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨hi.1, by omega⟩
    dsimp [pairFn] at hxi
    split_ifs at hxi
    simp only [mem_insert, mem_singleton] at hx1 hxi
    rcases hx1 with rfl | rfl <;> rcases hxi with h | h <;>
      have hval := congrArg Fin.val (hv h) <;> dsimp at hval <;> omega
  rw [blowupMidFinset_partition_right hℓ v, arcCountBetween_union_right D {u} hdisj_top,
    show ({v ⟨2 * ℓ - 2, by omega⟩, u} : Finset V) =
      {v ⟨2 * ℓ - 2, by omega⟩} ∪ {u} by ext; simp,
    arcCountBetween_union_right D {u} hdisj_ends,
    arcCountBetween_singleton_self_of_isLoopless hD u, add_zero,
    arcCountBetween_biUnion_right D {u} (Finset.Icc 1 (ℓ - 1)) pairFn hpair_disj]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hbi : 1 ≤ i ∧ i + 1 ≤ ℓ := ⟨hi.1, by omega⟩
  dsimp [pairFn]
  split_ifs; rfl

/-! ### Section 3: Surplus Indices for Two-End Antipath Blow-ups -/

/-- `IsLeftSurplus D V₀ v i` holds when `1 ≤ i ≤ ℓ - 1` and
`e(V₀, {v_{2i}, v_{2i+1}}) ≥ |V₀| + 1`. -/
def IsLeftSurplus (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (i : ℕ) : Prop := by
  classical
  exact ∃ hi : 1 ≤ i ∧ i + 1 ≤ ℓ,
    #V₀ + 1 ≤ arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩}

/-- Definitional unfolding of `IsLeftSurplus`. -/
lemma isLeftSurplus_def (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (i : ℕ) :
    IsLeftSurplus D V₀ v i = by
      classical
      exact ∃ hi : 1 ≤ i ∧ i + 1 ≤ ℓ,
        #V₀ + 1 ≤ arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} :=
  (rfl)

@[simp] theorem isLeftSurplus_iff [DecidableEq V] {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {i : ℕ} :
    IsLeftSurplus D V₀ v i ↔
      ∃ hi : 1 ≤ i ∧ i + 1 ≤ ℓ,
        #V₀ + 1 ≤ arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} := by
  rw [isLeftSurplus_def]
  congr!

/-- `IsRightSurplus D v V_last i` holds when `1 ≤ i ≤ ℓ - 1` and
`e({v_{2i}, v_{2i+1}}, V_last) ≥ |V_last| + 1`. -/
def IsRightSurplus (D : Digraph V) {ℓ : ℕ} (v : Fin (2 * ℓ) → V) (V_last : Finset V)
    (i : ℕ) : Prop := by
  classical
  exact ∃ hi : 1 ≤ i ∧ i + 1 ≤ ℓ,
    #V_last + 1 ≤ arcCountBetween D {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} V_last

/-- Definitional unfolding of `IsRightSurplus`. -/
lemma isRightSurplus_def (D : Digraph V) {ℓ : ℕ} (v : Fin (2 * ℓ) → V) (V_last : Finset V)
    (i : ℕ) :
    IsRightSurplus D v V_last i = by
      classical
      exact ∃ hi : 1 ≤ i ∧ i + 1 ≤ ℓ,
        #V_last + 1 ≤ arcCountBetween D {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} V_last :=
  (rfl)

@[simp] theorem isRightSurplus_iff [DecidableEq V] {D : Digraph V} {ℓ : ℕ} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} {i : ℕ} :
    IsRightSurplus D v V_last i ↔
      ∃ hi : 1 ≤ i ∧ i + 1 ≤ ℓ,
        #V_last + 1 ≤ arcCountBetween D {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} V_last := by
  rw [isRightSurplus_def]
  congr!

private lemma rev_pair_eq {ℓ i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ ℓ)
    [DecidableEq V] (v : Fin (2 * ℓ) → V) :
    ({(v ∘ Fin.rev) ⟨2 * (ℓ - i) - 1, by omega⟩,
        (v ∘ Fin.rev) ⟨2 * (ℓ - i), by omega⟩} : Finset V) =
      {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} := by
  simp only [comp_apply, Fin.rev]
  rw [Finset.pair_comm]
  congr 1
  · congr 1; exact Fin.ext (by dsimp; omega)
  · congr 2; exact Fin.ext (by dsimp; omega)

/-- Reversal duality for surplus indices: `i` is `V_last`-surplus in `D` iff `ℓ - i` is
`V_last`-surplus (left surplus) in `D.reverse` for `(V_last, v ∘ Fin.rev, V₀)`. -/
theorem isRightSurplus_iff_isLeftSurplus_reverse {D : Digraph V} {ℓ : ℕ}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ ℓ) :
    IsRightSurplus D v V_last i ↔ IsLeftSurplus D.reverse V_last (v ∘ Fin.rev) (ℓ - i) := by
  classical
  have hr1 : 1 ≤ ℓ - i := by omega
  have hr2 : (ℓ - i) + 1 ≤ ℓ := by omega
  rw [isRightSurplus_iff, isLeftSurplus_iff]
  constructor
  · rintro ⟨_, hle⟩
    exact ⟨⟨hr1, hr2⟩, by rwa [rev_pair_eq hi1 hi2 v, arcCountBetween_reverse]⟩
  · rintro ⟨_, hle⟩
    refine ⟨⟨hi1, hi2⟩, ?_⟩
    rwa [rev_pair_eq hi1 hi2 v, arcCountBetween_reverse] at hle

end ArcCountBetween

end Papers.arxiv_2607_24738
