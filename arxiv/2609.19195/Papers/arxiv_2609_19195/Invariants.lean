module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Beeley, "Lean-Certified Infinite
   Counterexamples to Written on the Wall II Conjecture 194", arXiv:2609.19195,
   https://arxiv.org/abs/2609.19195. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19195.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Connectivity, Independence Number, and Neighborhood Averages of `F^(s)_{m,r,t}`

This module computes the graph-theoretic invariants of the four-parameter counterexample family
$F^{(s)}_{m,r,t}$ (`familyGraph`) and its principal two-parameter equality subfamily $G_{s,t}$
(`equalityGraph`) under standard Lean axioms.

Specifically, we prove that `familyGraph m r t s` is connected for `1 ≤ m` and `t ≤ r`, determine
its independence number across the entire regime `1 ≤ m`, `1 ≤ s`, `t ≤ r` as `max r (t + 1)`
(and `r` whenever `t < r`), evaluate the open-neighborhood independence numbers `neighborIndepNum`
on each of the four vertex types, sum them to establish the exact total and average neighborhood
independence formulas, and characterize the conjectured inequality
`α(G) ≤ 1 + ℓ_avg(G)` (along with equality and strict inequality) in terms of the clique-size
threshold `thresholdM s r t`. We also specialize these invariants to `equalityGraph s t`.

## Main declarations

* `Papers.arxiv_2609_19195.connected_familyGraph`: connectivity of `familyGraph m r t s` for
  `1 ≤ m` and `t ≤ r`.
* `Papers.arxiv_2609_19195.indepNum_familyGraph_eq_max`,
  `Papers.arxiv_2609_19195.indepNum_familyGraph`: exact independence number of
  `familyGraph m r t s` (`max r (t + 1)` for `1 ≤ m`, `1 ≤ s`, `t ≤ r`, and `r` for `t < r`).
* `Papers.arxiv_2609_19195.neighborIndepNum_familyGraph_clique`,
  `Papers.arxiv_2609_19195.neighborIndepNum_familyGraph_indep_lt`,
  `Papers.arxiv_2609_19195.neighborIndepNum_familyGraph_indep_ge`,
  `Papers.arxiv_2609_19195.neighborIndepNum_familyGraph_block`: open-neighborhood independence
  numbers on every vertex class of `familyGraph m r t s`.
* `Papers.arxiv_2609_19195.sum_neighborIndepNum_familyGraph`,
  `Papers.arxiv_2609_19195.avgNeighborIndepNum_familyGraph`: exact sum and average of
  open-neighborhood independence numbers of `familyGraph m r t s`.
* `Papers.arxiv_2609_19195.indepNum_le_one_add_avgNeighborIndepNum_familyGraph_iff`,
  `Papers.arxiv_2609_19195.indepNum_eq_one_add_avgNeighborIndepNum_familyGraph_iff`,
  `Papers.arxiv_2609_19195.indepNum_lt_one_add_avgNeighborIndepNum_familyGraph_iff`: exact
  threshold characterization `m ≥ M_s(r, t)` (with equality iff `m = M_s(r, t)` and strict
  inequality iff `m > M_s(r, t)`).
* `Papers.arxiv_2609_19195.card_equalityVertex`,
  `Papers.arxiv_2609_19195.connected_equalityGraph`,
  `Papers.arxiv_2609_19195.indepNum_equalityGraph`,
  `Papers.arxiv_2609_19195.sum_neighborIndepNum_equalityGraph`,
  `Papers.arxiv_2609_19195.avgNeighborIndepNum_equalityGraph`,
  `Papers.arxiv_2609_19195.indepNum_eq_one_add_avgNeighborIndepNum_equalityGraph`,
  `Papers.arxiv_2609_19195.minDegree_equalityGraph`: exact invariants of the two-parameter
  equality subfamily `G_{s,t}`.

## Source correspondence

Source file: `wowii194-counterexamples-v1.2.tex`
(`arXiv:2609.19195`, manuscript version 1.2):

* Section 2: `connected_familyGraph`, `indepNum_familyGraph`,
  `neighborIndepNum_familyGraph_clique`, `neighborIndepNum_familyGraph_indep_lt`,
  `neighborIndepNum_familyGraph_indep_ge`, `neighborIndepNum_familyGraph_block`,
  `sum_neighborIndepNum_familyGraph`,
  `avgNeighborIndepNum_familyGraph`,
  `indepNum_le_one_add_avgNeighborIndepNum_familyGraph_iff`,
  `indepNum_eq_one_add_avgNeighborIndepNum_familyGraph_iff`,
  `indepNum_le_one_add_avgNeighborIndepNum_familyGraph`,
  `indepNum_eq_one_add_avgNeighborIndepNum_familyGraph`.
* Section 2: `card_equalityVertex`, `connected_equalityGraph`,
  `indepNum_equalityGraph`, `sum_neighborIndepNum_equalityGraph`,
  `avgNeighborIndepNum_equalityGraph`, `indepNum_eq_one_add_avgNeighborIndepNum_equalityGraph`,
  `minDegree_equalityGraph`.
* Section 4 (Concluding remarks): `indepNum_lt_one_add_avgNeighborIndepNum_familyGraph_iff`,
  `indepNum_lt_one_add_avgNeighborIndepNum_familyGraph`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2609_19195

/-! ### Connectivity of `familyGraph` -/

section Connectivity

/-- For `1 ≤ m` and `t ≤ r`, the four-parameter graph `familyGraph m r t s` is connected, because
`.clique ⟨0, hm⟩` is adjacent to every other clique vertex and every independent vertex `h_j`, while
each end-block vertex `.block b k` is adjacent to `h_b`. -/
theorem connected_familyGraph {m r t s : ℕ} (hm : 1 ≤ m) (htr : t ≤ r) :
    (familyGraph m r t s).Connected := by
  have hreach : ∀ w : FamilyVertex m r t s,
      (familyGraph m r t s).Reachable (.clique ⟨0, hm⟩) w := by
    intro w
    cases w with
    | clique i =>
      by_cases hi : ⟨0, hm⟩ = i
      · rw [hi]
      · exact ((familyGraph_adj_clique_clique (r := r) (t := t) (s := s) ⟨0, hm⟩ i).mpr
          hi).reachable
    | indep j =>
      exact (familyGraph_adj_clique_indep (s := s) (t := t) ⟨0, hm⟩ j).reachable
    | block b k =>
      have h1 : (familyGraph m r t s).Reachable (.clique ⟨0, hm⟩) (.indep (Fin.castLE htr b)) :=
        (familyGraph_adj_clique_indep ⟨0, hm⟩ (Fin.castLE htr b)).reachable
      have h2 : (familyGraph m r t s).Reachable (.indep (Fin.castLE htr b)) (.block b k) :=
        ((familyGraph_adj_indep_block (m := m) (s := s) (Fin.castLE htr b) b k).mpr
          (Fin.val_castLE htr b)).reachable
      exact h1.trans h2
  have : Nonempty (FamilyVertex m r t s) := ⟨.clique ⟨0, hm⟩⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- When `1 ≤ s`, `3 ≤ t < r`, and `thresholdM s r t ≤ m`, the graph `familyGraph m r t s` is
connected. -/
theorem connected_familyGraph_of_thresholdM_le {m r t s : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t)
    (htr : t < r) (hm : thresholdM s r t ≤ m) :
    (familyGraph m r t s).Connected := by
  have h11 : 11 ≤ thresholdM s r t := eleven_le_thresholdM hs ht htr
  exact connected_familyGraph (by omega) htr.le

end Connectivity

/-! ### Independence Number of `familyGraph` -/

section IndependenceNumber

private def interCliqueTag {m r t s : ℕ} : FamilyVertex m r t s → Option (Fin t)
  | .clique _ => none
  | .indep _ => none
  | .block b _ => some b

/-- Any independent set in `familyGraph m r t s` meeting `cliquePart` contains at most one vertex
of `cliquePart`, zero vertices of `indepPart`, and at most one vertex from each end block
`endBlockPart b`, and hence has size at most `t + 1`. -/
theorem card_isIndepSet_le_of_inter_cliquePart_nonempty {m r t s : ℕ}
    {S : Finset (FamilyVertex m r t s)}
    (hS : (familyGraph m r t s).IsIndepSet (S : Set (FamilyVertex m r t s)))
    (hC : (S ∩ cliquePart).Nonempty) :
    #S ≤ t + 1 := by
  rcases hC with ⟨c₀, hc₀⟩
  rw [Finset.mem_inter, mem_cliquePart] at hc₀
  rcases hc₀ with ⟨hc₀S, ⟨i₀, rfl⟩⟩
  have hinj : Set.InjOn (interCliqueTag (m := m) (r := r) (t := t) (s := s)) (S : Set _) := by
    intro u hu v hv huv
    cases u with
    | clique i₁ =>
      cases v with
      | clique i₂ =>
        by_contra hne
        have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg FamilyVertex.clique h)
        exact hS hu hv hne ((familyGraph_adj_clique_clique i₁ i₂).mpr hi)
      | indep j =>
        exact (hS hc₀S hv (fun h ↦ by cases h) (familyGraph_adj_clique_indep i₀ j)).elim
      | block b k => simp [interCliqueTag] at huv
    | indep j =>
      exact (hS hc₀S hu (fun h ↦ by cases h) (familyGraph_adj_clique_indep i₀ j)).elim
    | block b₁ k₁ =>
      cases v with
      | clique i₂ => simp [interCliqueTag] at huv
      | indep j =>
        exact (hS hc₀S hv (fun h ↦ by cases h) (familyGraph_adj_clique_indep i₀ j)).elim
      | block b₂ k₂ =>
        have hb : b₁ = b₂ := by simpa [interCliqueTag] using huv
        subst hb
        by_contra hne
        have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg (FamilyVertex.block b₁) h)
        exact hS hu hv hne ((familyGraph_adj_block_block b₁ b₁ k₁ k₂).mpr ⟨rfl, hk⟩)
  calc
    #S = #(S.image (interCliqueTag (m := m) (r := r) (t := t) (s := s))) :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.univ : Finset (Option (Fin t))) := Finset.card_le_univ _
    _ = t + 1 := by simp

private def disjointCliqueTag {m r t s : ℕ} (htr : t ≤ r) (hr : 0 < r) :
    FamilyVertex m r t s → Fin r
  | .clique _ => ⟨0, hr⟩
  | .indep j => j
  | .block b _ => Fin.castLE htr b

/-- For `t ≤ r`, any independent set in `familyGraph m r t s` disjoint from `cliquePart` contains
at most one vertex from each clique `{h_b} ∪ B_b` (`b < t`) and at most one vertex at each
remaining `h_j` (`t ≤ j < r`), and hence has size at most `r`. -/
theorem card_isIndepSet_le_of_disjoint_cliquePart {m r t s : ℕ} (htr : t ≤ r)
    {S : Finset (FamilyVertex m r t s)}
    (hS : (familyGraph m r t s).IsIndepSet (S : Set (FamilyVertex m r t s)))
    (hC : Disjoint S cliquePart) :
    #S ≤ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have ht0 : t = 0 := Nat.le_zero.mp htr
    subst ht0
    have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      cases v with
      | clique i =>
        exact Finset.disjoint_left.mp hC hv (mem_cliquePart.mpr ⟨i, rfl⟩)
      | indep j => exact Fin.elim0 j
      | block b _ => exact Fin.elim0 b
    simp [hS_empty]
  · have hinj : Set.InjOn (disjointCliqueTag (m := m) (s := s) htr hr) (S : Set _) := by
      intro u hu v hv huv
      cases u with
      | clique i =>
        exact (Finset.disjoint_left.mp hC hu (mem_cliquePart.mpr ⟨i, rfl⟩)).elim
      | indep j₁ =>
        cases v with
        | clique i =>
          exact (Finset.disjoint_left.mp hC hv (mem_cliquePart.mpr ⟨i, rfl⟩)).elim
        | indep j₂ =>
          have hj : j₁ = j₂ := by simpa [disjointCliqueTag] using huv
          subst hj
          rfl
        | block b k =>
          have hjval : j₁.val = b.val := by
            have h := congrArg Fin.val (by simpa [disjointCliqueTag] using huv)
            simpa using h
          exact (hS hu hv (fun h ↦ by cases h)
            ((familyGraph_adj_indep_block j₁ b k).mpr hjval)).elim
      | block b₁ k₁ =>
        cases v with
        | clique i =>
          exact (Finset.disjoint_left.mp hC hv (mem_cliquePart.mpr ⟨i, rfl⟩)).elim
        | indep j₂ =>
          have hval : b₁.val = j₂.val := by
            have h := congrArg Fin.val (by simpa [disjointCliqueTag] using huv)
            simpa using h
          exact (hS hu hv (fun h ↦ by cases h)
            ((familyGraph_adj_block_indep b₁ k₁ j₂).mpr hval)).elim
        | block b₂ k₂ =>
          have hb : b₁ = b₂ := by
            have h := congrArg Fin.val (by simpa [disjointCliqueTag] using huv)
            exact Fin.ext (by simpa using h)
          subst hb
          by_contra hne
          have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg (FamilyVertex.block b₁) h)
          exact hS hu hv hne ((familyGraph_adj_block_block b₁ b₁ k₁ k₂).mpr ⟨rfl, hk⟩)
    calc
      #S = #(S.image (disjointCliqueTag (m := m) (s := s) htr hr)) :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.univ : Finset (Fin r)) := Finset.card_le_univ _
      _ = r := Fintype.card_fin r

/-- For `1 ≤ m`, `1 ≤ s`, and `t ≤ r`, the independence number of `familyGraph m r t s` equals
`max r (t + 1)`, attained by `indepPart` of size `r` and by choosing one vertex from `cliquePart`
together with one vertex from each end block `endBlockPart b` of total size `t + 1`. -/
theorem indepNum_familyGraph_eq_max {m r t s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (htr : t ≤ r) :
    (familyGraph m r t s).indepNum = max r (t + 1) := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (familyGraph m r t s).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    by_cases hC : (S ∩ cliquePart).Nonempty
    · exact (card_isIndepSet_le_of_inter_cliquePart_nonempty hS.isIndepSet hC).trans
        (le_max_right r (t + 1))
    · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hC
      exact (card_isIndepSet_le_of_disjoint_cliquePart htr hS.isIndepSet hC).trans
        (le_max_left r (t + 1))
  · refine max_le ?_ ?_
    · calc
        r = #(indepPart (m := m) (r := r) (t := t) (s := s)) := card_indepPart.symm
        _ ≤ (familyGraph m r t s).indepNum := isIndepSet_indepPart.card_le_indepNum
    · let blockChoice : Fin t ↪ FamilyVertex m r t s :=
        ⟨fun b ↦ .block b ⟨0, hs⟩, fun _ _ h ↦ by cases h; rfl⟩
      let T : Finset (FamilyVertex m r t s) :=
        insert (.clique ⟨0, hm⟩) (Finset.univ.map blockChoice)
      have hnotMem : FamilyVertex.clique ⟨0, hm⟩ ∉ Finset.univ.map blockChoice := by
        simp [blockChoice]
      have hTcard : #T = t + 1 := by
        simp [T, hnotMem]
      have hTindep : (familyGraph m r t s).IsIndepSet (T : Set (FamilyVertex m r t s)) := by
        intro u hu v hv hne
        simp only [T, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe, Finset.mem_univ, true_and, blockChoice] at hu hv
        rcases hu with rfl | ⟨b₁, rfl⟩ <;> rcases hv with rfl | ⟨b₂, rfl⟩
        · exact (hne rfl).elim
        · exact familyGraph_adj_clique_block ⟨0, hm⟩ b₂ ⟨0, hs⟩
        · exact familyGraph_adj_block_clique b₁ ⟨0, hs⟩ ⟨0, hm⟩
        · have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (fun b ↦ FamilyVertex.block b ⟨0, hs⟩) h)
          exact fun hadj ↦ hb ((familyGraph_adj_block_block b₁ b₂ ⟨0, hs⟩ ⟨0, hs⟩).mp hadj).1
      calc
        t + 1 = #T := hTcard.symm
        _ ≤ (familyGraph m r t s).indepNum := hTindep.card_le_indepNum

/-- For `t < r`, the independence number of `familyGraph m r t s` is `r`, attained by
`indepPart`. -/
theorem indepNum_familyGraph {m r t s : ℕ} (htr : t < r) :
    (familyGraph m r t s).indepNum = r := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (familyGraph m r t s).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    by_cases hC : (S ∩ cliquePart).Nonempty
    · exact (card_isIndepSet_le_of_inter_cliquePart_nonempty hS.isIndepSet hC).trans htr
    · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hC
      exact card_isIndepSet_le_of_disjoint_cliquePart htr.le hS.isIndepSet hC
  · calc
      r = #(indepPart (m := m) (r := r) (t := t) (s := s)) := card_indepPart.symm
      _ ≤ (familyGraph m r t s).indepNum := isIndepSet_indepPart.card_le_indepNum

end IndependenceNumber

/-! ### Local Neighborhood Independence Numbers and Sum Formula -/

section LocalIndep

/-- For `1 ≤ r`, the open-neighborhood independence number of every clique vertex `.clique i` in
`familyGraph m r t s` is `r`. -/
theorem neighborIndepNum_familyGraph_clique {m r t s : ℕ} (hr : 1 ≤ r) (i : Fin m) :
    neighborIndepNum (familyGraph m r t s) (.clique i) = r := by
  have hN : (familyGraph m r t s).neighborSet (.clique i) =
      (((cliquePart (m := m) (r := r) (t := t) (s := s)).erase (.clique i) :
        Finset (FamilyVertex m r t s)) : Set (FamilyVertex m r t s)) ∪
      ((indepPart (m := m) (r := r) (t := t) (s := s) :
        Finset (FamilyVertex m r t s)) : Set (FamilyVertex m r t s)) := by
    rw [← SimpleGraph.coe_neighborFinset, neighborFinset_familyGraph_clique i, Finset.coe_union]
  have hcA : (familyGraph m r t s).IsClique
      (↑((cliquePart (m := m) (r := r) (t := t) (s := s)).erase (.clique i))) :=
    isClique_cliquePart.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))
  have hadj : ∀ a ∈ (↑((cliquePart (m := m) (r := r) (t := t) (s := s)).erase (.clique i)) :
      Set (FamilyVertex m r t s)),
      ∀ b ∈ indepPart, (familyGraph m r t s).Adj a b := by
    intro a ha b hb
    rcases mem_cliquePart.mp (Finset.mem_of_mem_erase ha) with ⟨i', rfl⟩
    rcases mem_indepPart.mp hb with ⟨j, rfl⟩
    exact familyGraph_adj_clique_indep i' j
  rw [neighborIndepNum_eq_of_clique_join_indep hN (indepPart_nonempty hr) hcA isIndepSet_indepPart
    hadj, card_indepPart]

/-- For `1 ≤ m`, `1 ≤ s`, and `j < t`, the open-neighborhood independence number of `.indep j` in
`familyGraph m r t s` is `2`. -/
theorem neighborIndepNum_familyGraph_indep_lt {m r t s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {j : Fin r} (hj : j.val < t) :
    neighborIndepNum (familyGraph m r t s) (.indep j) = 2 := by
  have hN : (familyGraph m r t s).neighborSet (.indep j) =
      ((cliquePart (m := m) (r := r) (t := t) (s := s) :
        Finset (FamilyVertex m r t s)) : Set (FamilyVertex m r t s)) ∪
      ((endBlockPart (m := m) (r := r) (s := s) ⟨j.val, hj⟩ :
        Finset (FamilyVertex m r t s)) : Set (FamilyVertex m r t s)) := by
    rw [← SimpleGraph.coe_neighborFinset, neighborFinset_familyGraph_indep_lt hj, Finset.coe_union]
  have hno : ∀ a ∈ (cliquePart (m := m) (r := r) (t := t) (s := s) :
      Set (FamilyVertex m r t s)),
      ∀ b ∈ ((endBlockPart (m := m) (r := r) (s := s) ⟨j.val, hj⟩ :
        Finset (FamilyVertex m r t s)) : Set (FamilyVertex m r t s)),
        ¬ (familyGraph m r t s).Adj a b := by
    intro a ha b hb
    rcases mem_cliquePart.mp (Finset.mem_coe.mp ha) with ⟨i, rfl⟩
    rcases mem_endBlockPart.mp (Finset.mem_coe.mp hb) with ⟨k, rfl⟩
    exact familyGraph_adj_clique_block i ⟨j.val, hj⟩ k
  exact neighborIndepNum_eq_two_of_clique_union hN
    (Finset.coe_nonempty.mpr (cliquePart_nonempty hm))
    (Finset.coe_nonempty.mpr (endBlockPart_nonempty hs ⟨j.val, hj⟩))
    (Finset.disjoint_coe.mpr (disjoint_cliquePart_endBlockPart ⟨j.val, hj⟩))
    isClique_cliquePart (isClique_endBlockPart ⟨j.val, hj⟩) hno

/-- For `1 ≤ m` and `t ≤ j`, the open-neighborhood independence number of `.indep j` in
`familyGraph m r t s` is `1`. -/
theorem neighborIndepNum_familyGraph_indep_ge {m r t s : ℕ} (hm : 1 ≤ m)
    {j : Fin r} (hj : t ≤ j.val) :
    neighborIndepNum (familyGraph m r t s) (.indep j) = 1 := by
  have hN : (familyGraph m r t s).neighborSet (.indep j) =
      ((cliquePart (m := m) (r := r) (t := t) (s := s) :
        Finset (FamilyVertex m r t s)) : Set (FamilyVertex m r t s)) := by
    rw [← SimpleGraph.coe_neighborFinset, neighborFinset_familyGraph_indep_ge hj]
  refine neighborIndepNum_eq_one_of_isClique ?_ ?_
  · rw [hN]
    exact Finset.coe_nonempty.mpr (cliquePart_nonempty hm)
  · rw [hN]
    exact isClique_cliquePart

/-- For `t ≤ r`, the open-neighborhood independence number of every end-block vertex `.block b k`
in `familyGraph m r t s` is `1`. -/
theorem neighborIndepNum_familyGraph_block {m r t s : ℕ} (htr : t ≤ r) {b : Fin t} (k : Fin s) :
    neighborIndepNum (familyGraph m r t s) (.block b k) = 1 := by
  have hN : (familyGraph m r t s).neighborSet (.block b k) =
      insert (.indep (Fin.castLE htr b))
        (((endBlockPart (m := m) (r := r) (s := s) b).erase (.block b k) :
          Finset (FamilyVertex m r t s)) : Set (FamilyVertex m r t s)) := by
    rw [← SimpleGraph.coe_neighborFinset, neighborFinset_familyGraph_block htr k, Finset.coe_insert]
  refine neighborIndepNum_eq_one_of_isClique ?_ ?_
  · rw [hN]
    exact Set.insert_nonempty _ _
  · rw [hN]
    refine (isClique_insert_indep_endBlockPart htr b).subset ?_
    exact Set.insert_subset_insert (Finset.coe_subset.mpr (Finset.erase_subset _ _))

/-- Expanded sum of open-neighborhood independence numbers over `familyGraph m r t s` for
`1 ≤ m`, `1 ≤ r`, `1 ≤ s`, and `t ≤ r`: `m * r + 2 * t + (r - t) + s * t`. -/
theorem sum_neighborIndepNum_familyGraph_eq_expanded {m r t s : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s) (htr : t ≤ r) :
    (∑ v : FamilyVertex m r t s, neighborIndepNum (familyGraph m r t s) v) =
      m * r + 2 * t + (r - t) + s * t := by
  rw [sum_familyVertex]
  have hclique : (∑ i : Fin m, neighborIndepNum (familyGraph m r t s) (.clique i)) = m * r := by
    simp_rw [neighborIndepNum_familyGraph_clique hr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hfilter : Finset.univ.filter (fun j : Fin r ↦ j.val < t) =
      Finset.univ.map (Fin.castLEEmb htr) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨b, rfl⟩
      exact b.isLt
  have hcard_lt : #(Finset.univ.filter (fun j : Fin r ↦ j.val < t)) = t := by
    rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_ge : #(Finset.univ.filter (fun j : Fin r ↦ ¬ j.val < t)) = r - t := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
      (p := fun j : Fin r ↦ j.val < t)
    rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hindep :
      (∑ j : Fin r, neighborIndepNum (familyGraph m r t s) (.indep j)) = 2 * t + (r - t) := by
    have hval : ∀ j : Fin r, neighborIndepNum (familyGraph m r t s) (.indep j) =
        if j.val < t then 2 else 1 := by
      intro j
      split_ifs with hj
      · exact neighborIndepNum_familyGraph_indep_lt hm hs hj
      · exact neighborIndepNum_familyGraph_indep_ge hm (Nat.le_of_not_lt hj)
    simp_rw [hval, Finset.sum_ite, Finset.sum_const, smul_eq_mul, hcard_lt, hcard_ge]
    ring
  have hblock :
      (∑ b : Fin t, ∑ k : Fin s, neighborIndepNum (familyGraph m r t s) (.block b k)) = s * t := by
    simp_rw [neighborIndepNum_familyGraph_block htr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    exact Nat.mul_comm t s
  rw [hclique, hindep, hblock]
  ring

/-- Simplified sum of open-neighborhood independence numbers over `familyGraph m r t s` for
`1 ≤ m`, `1 ≤ r`, `1 ≤ s`, and `t ≤ r`: `m * r + r + (s + 1) * t`. -/
theorem sum_neighborIndepNum_familyGraph {m r t s : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s) (htr : t ≤ r) :
    (∑ v : FamilyVertex m r t s, neighborIndepNum (familyGraph m r t s) v) =
      m * r + r + (s + 1) * t := by
  rw [sum_neighborIndepNum_familyGraph_eq_expanded hm hr hs htr]
  zify [htr]
  ring

/-- Average open-neighborhood independence number of `familyGraph m r t s` for `1 ≤ m`, `1 ≤ r`,
`1 ≤ s`, and `t ≤ r`. -/
theorem avgNeighborIndepNum_familyGraph {m r t s : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s) (htr : t ≤ r) :
    avgNeighborIndepNum (familyGraph m r t s) =
      ((m * r + r + (s + 1) * t : ℕ) : ℝ) / ((m + r + s * t : ℕ) : ℝ) := by
  rw [avgNeighborIndepNum_def, card_familyVertex, ← Nat.cast_sum,
    sum_neighborIndepNum_familyGraph hm hr hs htr]

end LocalIndep

/-! ### Threshold Characterization for `α ≤ 1 + ℓ_avg` -/

section ThresholdEquivalence

/-- Exact difference between `1 + ℓ_avg(F^(s)_{m,r,t})` and `α(F^(s)_{m,r,t})`, expressed in terms
of `m - M_s(r, t)` over the total vertex count `m + r + s * t`. -/
theorem one_add_avgNeighborIndepNum_sub_indepNum_familyGraph {m r t s : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r) :
    1 + avgNeighborIndepNum (familyGraph m r t s) - ((familyGraph m r t s).indepNum : ℝ) =
      ((m : ℝ) - (thresholdM s r t : ℝ)) / ((m + r + s * t : ℕ) : ℝ) := by
  have hr : 1 ≤ r := by omega
  have hden : ((m + r + s * t : ℕ) : ℝ) ≠ 0 := by
    positivity
  rw [indepNum_familyGraph htr, avgNeighborIndepNum_familyGraph hm hr hs htr.le,
    coe_thresholdM_real hs ht htr]
  field_simp [hden]
  push_cast
  ring

/-- For `1 ≤ m`, `1 ≤ s`, and `3 ≤ t < r`, the graph `familyGraph m r t s` satisfies
`α(G) ≤ 1 + ℓ_avg(G)` if and only if `thresholdM s r t ≤ m`. -/
theorem indepNum_le_one_add_avgNeighborIndepNum_familyGraph_iff {m r t s : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r) :
    ((familyGraph m r t s).indepNum : ℝ) ≤ 1 + avgNeighborIndepNum (familyGraph m r t s) ↔
      thresholdM s r t ≤ m := by
  have hden : (0 : ℝ) < ((m + r + s * t : ℕ) : ℝ) := by
    have hpos : 0 < m + r + s * t := by omega
    exact Nat.cast_pos.mpr hpos
  have hdiff := one_add_avgNeighborIndepNum_sub_indepNum_familyGraph hm hs ht htr
  constructor
  · intro h
    have hnonneg : (0 : ℝ) ≤ ((m : ℝ) - (thresholdM s r t : ℝ)) / ((m + r + s * t : ℕ) : ℝ) := by
      linarith
    have hnum : (0 : ℝ) ≤ (m : ℝ) - (thresholdM s r t : ℝ) :=
      (div_nonneg_iff.mp hnonneg).elim (fun h1 ↦ h1.1) (fun h2 ↦ (not_lt_of_ge h2.2 hden).elim)
    exact_mod_cast (sub_nonneg.mp hnum)
  · intro h
    have hle : (thresholdM s r t : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
    have hdiv : (0 : ℝ) ≤ ((m : ℝ) - (thresholdM s r t : ℝ)) / ((m + r + s * t : ℕ) : ℝ) :=
      div_nonneg (sub_nonneg.mpr hle) hden.le
    linarith

/-- For `1 ≤ m`, `1 ≤ s`, and `3 ≤ t < r`, equality `α(G) = 1 + ℓ_avg(G)` holds in
`familyGraph m r t s` if and only if `m = thresholdM s r t`. -/
theorem indepNum_eq_one_add_avgNeighborIndepNum_familyGraph_iff {m r t s : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r) :
    ((familyGraph m r t s).indepNum : ℝ) = 1 + avgNeighborIndepNum (familyGraph m r t s) ↔
      m = thresholdM s r t := by
  have hden : ((m + r + s * t : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < m + r + s * t := by omega
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hdiff := one_add_avgNeighborIndepNum_sub_indepNum_familyGraph hm hs ht htr
  constructor
  · intro h
    have hzero : ((m : ℝ) - (thresholdM s r t : ℝ)) / ((m + r + s * t : ℕ) : ℝ) = 0 := by
      linarith
    rcases div_eq_zero_iff.mp hzero with hnum | hzero_den
    · exact Nat.cast_injective (sub_eq_zero.mp hnum)
    · exact (hden hzero_den).elim
  · intro h
    subst h
    simp only [sub_self, zero_div] at hdiff
    linarith

/-- For `1 ≤ m`, `1 ≤ s`, and `3 ≤ t < r`, strict inequality `α(G) < 1 + ℓ_avg(G)` holds in
`familyGraph m r t s` if and only if `thresholdM s r t < m`. -/
theorem indepNum_lt_one_add_avgNeighborIndepNum_familyGraph_iff {m r t s : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r) :
    ((familyGraph m r t s).indepNum : ℝ) < 1 + avgNeighborIndepNum (familyGraph m r t s) ↔
      thresholdM s r t < m := by
  have hden : (0 : ℝ) < ((m + r + s * t : ℕ) : ℝ) := by
    have hpos : 0 < m + r + s * t := by omega
    exact Nat.cast_pos.mpr hpos
  have hdiff := one_add_avgNeighborIndepNum_sub_indepNum_familyGraph hm hs ht htr
  constructor
  · intro h
    have hpos : (0 : ℝ) < ((m : ℝ) - (thresholdM s r t : ℝ)) / ((m + r + s * t : ℕ) : ℝ) := by
      linarith
    have hnum : (0 : ℝ) < (m : ℝ) - (thresholdM s r t : ℝ) :=
      (div_pos_iff.mp hpos).elim (fun h1 ↦ h1.1) (fun h2 ↦ (not_lt_of_gt hden h2.2).elim)
    exact_mod_cast (sub_pos.mp hnum)
  · intro h
    have hlt : (thresholdM s r t : ℝ) < (m : ℝ) := Nat.cast_lt.mpr h
    have hdiv : (0 : ℝ) < ((m : ℝ) - (thresholdM s r t : ℝ)) / ((m + r + s * t : ℕ) : ℝ) :=
      div_pos (sub_pos.mpr hlt) hden
    linarith

/-- For `1 ≤ s`, `3 ≤ t < r`, and `thresholdM s r t ≤ m`, the graph `familyGraph m r t s` satisfies
`α(G) ≤ 1 + ℓ_avg(G)`. -/
theorem indepNum_le_one_add_avgNeighborIndepNum_familyGraph {m r t s : ℕ}
    (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r) (hm : thresholdM s r t ≤ m) :
    ((familyGraph m r t s).indepNum : ℝ) ≤ 1 + avgNeighborIndepNum (familyGraph m r t s) := by
  have h11 : 11 ≤ thresholdM s r t := eleven_le_thresholdM hs ht htr
  exact (indepNum_le_one_add_avgNeighborIndepNum_familyGraph_iff (by omega) hs ht htr).mpr hm

/-- For `1 ≤ s`, `3 ≤ t < r`, and `m = thresholdM s r t`, the graph `familyGraph m r t s` satisfies
`α(G) = 1 + ℓ_avg(G)`. -/
theorem indepNum_eq_one_add_avgNeighborIndepNum_familyGraph {m r t s : ℕ}
    (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r) (hm : m = thresholdM s r t) :
    ((familyGraph m r t s).indepNum : ℝ) = 1 + avgNeighborIndepNum (familyGraph m r t s) := by
  have h11 : 11 ≤ thresholdM s r t := eleven_le_thresholdM hs ht htr
  exact (indepNum_eq_one_add_avgNeighborIndepNum_familyGraph_iff (by omega) hs ht htr).mpr hm

/-- For `1 ≤ s`, `3 ≤ t < r`, and `thresholdM s r t < m`, the graph `familyGraph m r t s` satisfies
the strict inequality `α(G) < 1 + ℓ_avg(G)`. -/
theorem indepNum_lt_one_add_avgNeighborIndepNum_familyGraph {m r t s : ℕ}
    (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r) (hm : thresholdM s r t < m) :
    ((familyGraph m r t s).indepNum : ℝ) < 1 + avgNeighborIndepNum (familyGraph m r t s) := by
  have h11 : 11 ≤ thresholdM s r t := eleven_le_thresholdM hs ht htr
  exact (indepNum_lt_one_add_avgNeighborIndepNum_familyGraph_iff (by omega) hs ht htr).mpr hm

end ThresholdEquivalence

/-! ### Invariants of the Principal Equality Subfamily `G_{s,t}` -/

section EqualitySubfamilyInvariants

/-- For `2 ≤ t`, the central clique of `equalityGraph s t` has size at least `1`. -/
theorem one_le_equalityCliqueSize {s t : ℕ} (ht : 2 ≤ t) :
    1 ≤ equalityCliqueSize s t := by
  have ht1 : 1 ≤ t - 1 := by omega
  have htt : 2 ≤ t * (t - 1) := by nlinarith
  have hprod : 2 ≤ (s + 1) * t * (t - 1) := by nlinarith
  rw [equalityCliqueSize_def]
  omega

/-- For `2 ≤ t`, the vertex count of `equalityGraph s t` is `(s + 1) * t ^ 2`. -/
theorem card_equalityVertex {s t : ℕ} (ht : 2 ≤ t) :
    Fintype.card (EqualityVertex s t) = (s + 1) * t ^ 2 := by
  have ht1 : 1 ≤ t := by omega
  have hsub : 1 ≤ t - 1 := by omega
  have htt : 2 ≤ t * (t - 1) := by nlinarith
  have hprod : 1 ≤ (s + 1) * t * (t - 1) := by nlinarith
  rw [card_familyVertex, equalityCliqueSize_def]
  zify [ht1, hprod]
  ring

/-- For `2 ≤ t`, the two-parameter equality graph `equalityGraph s t` is connected. -/
theorem connected_equalityGraph {s t : ℕ} (ht : 2 ≤ t) :
    (equalityGraph s t).Connected := by
  rw [connected_equalityGraph_iff]
  exact connected_familyGraph (one_le_equalityCliqueSize ht) (Nat.le_succ t)

/-- The independence number of `equalityGraph s t` is `t + 1`. -/
theorem indepNum_equalityGraph (s t : ℕ) :
    (equalityGraph s t).indepNum = t + 1 := by
  rw [equalityGraph_indepNum]
  exact indepNum_familyGraph (Nat.lt_succ_self t)

/-- For `1 ≤ s` and `2 ≤ t`, the sum of open-neighborhood independence numbers of
`equalityGraph s t` is `(s + 1) * t ^ 3`. -/
theorem sum_neighborIndepNum_equalityGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) :
    (∑ v : EqualityVertex s t, neighborIndepNum (equalityGraph s t) v) = (s + 1) * t ^ 3 := by
  simp_rw [neighborIndepNum_equalityGraph_eq]
  rw [sum_neighborIndepNum_familyGraph (one_le_equalityCliqueSize ht) (by omega) hs
    (Nat.le_succ t), equalityCliqueSize_def]
  have ht1 : 1 ≤ t := by omega
  have hsub : 1 ≤ t - 1 := by omega
  have htt : 2 ≤ t * (t - 1) := by nlinarith
  have hprod : 1 ≤ (s + 1) * t * (t - 1) := by nlinarith
  zify [ht1, hprod]
  ring

/-- For `1 ≤ s` and `2 ≤ t`, the average open-neighborhood independence number of
`equalityGraph s t` is `t`. -/
theorem avgNeighborIndepNum_equalityGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) :
    avgNeighborIndepNum (equalityGraph s t) = (t : ℝ) := by
  rw [avgNeighborIndepNum_def, card_equalityVertex ht, ← Nat.cast_sum,
    sum_neighborIndepNum_equalityGraph hs ht]
  push_cast
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  field_simp [ht0]

/-- For `1 ≤ s` and `2 ≤ t`, the equality `α(G_{s,t}) = 1 + ℓ_avg(G_{s,t})` holds. -/
theorem indepNum_eq_one_add_avgNeighborIndepNum_equalityGraph {s t : ℕ}
    (hs : 1 ≤ s) (ht : 2 ≤ t) :
    ((equalityGraph s t).indepNum : ℝ) = 1 + avgNeighborIndepNum (equalityGraph s t) := by
  rw [indepNum_equalityGraph, avgNeighborIndepNum_equalityGraph hs ht]
  push_cast
  ring

/-- For `1 ≤ s` and `2 ≤ t`, the minimum degree of `equalityGraph s t` is `s`. -/
theorem minDegree_equalityGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) :
    (equalityGraph s t).minDegree = s := by
  have ht1 : 1 ≤ t - 1 := by omega
  have htt : 2 ≤ t * (t - 1) := by nlinarith
  have hprod : 2 * s + 2 ≤ (s + 1) * t * (t - 1) := by nlinarith
  have hlt : s < equalityCliqueSize s t := by
    rw [equalityCliqueSize_def]
    omega
  rw [minDegree_equalityGraph_eq,
    minDegree_familyGraph (one_le_equalityCliqueSize ht) hs (by omega) (Nat.lt_succ_self t)]
  exact Nat.min_eq_left hlt.le

end EqualitySubfamilyInvariants

end Papers.arxiv_2609_19195
