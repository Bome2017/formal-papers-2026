module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik, Xian'an Jin, "Two
   conjectures on graphs and their edge-path matrices", arXiv:2608.15992,
   https://arxiv.org/abs/2608.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Papers.arxiv_2608_15992.Eulerian
public import Papers.arxiv_2608_15992.SuperWheels

/-!
# Source Discrepancies and Sharp Repairs for `arXiv:2608.15992`

This module formalizes under standard Lean axioms four mathematical discrepancies identified in
Metrose Metsidik and Xian'an Jin, "Two conjectures on graphs and their edge-path matrices"
(`arXiv:2608.15992`), together with explicit counterexamples and sharp repaired theorems:

1. **Isoperimetric cut claim and matching-deletion lemma (`ML-1001`)**:
   - The shift-compression claim `cl:stronger` in Section 2 asserts an interval lower bound for
     circulant edge cuts `|\partial X|` that fails for `Cir(8, {2, 3, 5, 6})`
     (`claim_stronger_counterexample_eight`, cut `8 < 10`) and `Cir(9, {1, 4, 5, 8})`
     (`claim_stronger_counterexample_nine`, cut `8 < 10`).
   - Lemma `ML-1001` asserts `q`-edge-reachability between uncovered vertices after deleting a
     matching `F` with `|F| < \lfloor n / 2 \rfloor` whenever `q ≥ 4` and `l ∈ S`. This fails on
     `Cir(8, {2, 3, 5, 6})` (`ml_1001_counterexample_eight`) and `Cir(9, {1, 4, 5, 8})`
     (`ml_1001_counterexample_nine`). Adding the sharp threshold `n / 2 + 1 ≤ S.card` yields the
     repaired theorem `circulantGraphFin_deleteEdges_matching_isEdgeReachable`.
2. **Degree-two subgraph deletion lemma (`ML-1002`)**:
   - Lemma `ML-1002` asserts `t`-edge-reachability (`t ∈ {q - 1, q}`) between vertices of degree
     at least `t` in `G - E(H)` when `|E(H)| < n`, `\Delta(H) ≤ 2`, `H` is not `2`-regular,
     `n ≠ 6`, `l ∈ S`, and (for even `n`) `r ∈ S`. This fails on `Cir(7, {1, 3, 4, 6})`
     (`ml_1002_counterexample_seven`) and `Cir(10, {2, 3, 4, 6, 7, 8})`
     (`ml_1002_counterexample_ten`, for both `t = 6` and `t = 5`). Adding the sharp threshold
     `n / 2 + 2 ≤ S.card` yields `circulantGraphFin_deleteEdges_sub_maxDegree_two_isEdgeReachable`.
3. **Nonexistence of `Q_9^3` and `Q_9^4` and `cl:Edge-maximalq-Cactus` Case B**:
   - No super `3`-wheel or super `4`-wheel exists on `9` vertices (`not_isSuperWheel_nine_three`,
     `not_isSuperWheel_nine_four`), since `m = 8` forces `{2, 3, 5, 6} ⊆ S` (`q ≥ 5`).
   - Any connection set for `Q_9^6` equals `{2, 3, 4, 5, 6}` and is edge-disjoint from
     `Cir(8, {1, 7})` (`superWheel_nine_six_disjoint_cir_one`).
   - Single-block extremal `3`- and `4`-cacti on `9` vertices exist via `{1, 7}` and `{1, 4, 7}`
     (`witness_nine_three_cactus_extremal`, `witness_nine_four_cactus_extremal`).
4. **Odd-degree neighbor parity lemma (`ML-2222`)**:
   - Lemma `ML-2222` in Section 3 asserts that an odd-degree vertex `v` has an odd number of
     edge-disjoint paths to some neighbor of `v`, which fails on `K_{2,3}`
     (`completeBipartiteGraph_two_three_counterexample` in `Eulerian.lean`). The repaired statement
     (`exists_ne_odd_edgePathMatrix_of_odd_degree` in `Eulerian.lean`) relaxes the target to
     `u ≠ v`, and `ml_2222_pair_family_three_neighbors` exhibits the inclusion–exclusion parity gap
     on three neighbors.

## Main declarations

- `claim_stronger_counterexample_eight`, `claim_stronger_counterexample_nine`
- `ml_1001_counterexample_eight`, `ml_1001_counterexample_nine`,
  `circulantGraphFin_deleteEdges_matching_isEdgeReachable`
- `ml_1002_counterexample_seven`, `ml_1002_counterexample_ten`,
  `circulantGraphFin_deleteEdges_sub_maxDegree_two_isEdgeReachable`
- `not_isSuperWheel_nine_three`, `not_isSuperWheel_nine_four`,
  `superWheel_nine_six_disjoint_cir_one`, `witness_nine_three_cactus_extremal`,
  `witness_nine_four_cactus_extremal`
- `ml_2222_pair_family_three_neighbors`

## Source correspondence

Addresses discrepancies and sharp repairs for `arXiv:2608.15992` (Sections 2 and 3).

## Formalization Notes

All four items above document compiled-source discrepancies in `arXiv:2608.15992` together with
explicit finite counterexamples and sharp repaired theorems proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2608_15992

open Finset SimpleGraph

section CutAndFiniteSeparationHelpers

variable {V : Type*}

private noncomputable def cutEdgeCount (G : SimpleGraph V) (X : Finset V) : ℕ :=
  (G.between (X : Set V) (X : Set V)ᶜ).edgeSet.ncard

private lemma cutEdgeCount_def (G : SimpleGraph V) (X : Finset V) :
    cutEdgeCount G X = (G.between (X : Set V) (X : Set V)ᶜ).edgeSet.ncard := rfl

private lemma cutEdgeCount_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V) :
    cutEdgeCount G Xᶜ = cutEdgeCount G X := by
  rw [cutEdgeCount_def, cutEdgeCount_def]
  congr 2
  ext u v
  simp only [between_adj, Finset.mem_coe, Finset.mem_compl, Set.mem_compl_iff]
  tauto

private lemma cutEdgeCount_eq_card_filter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    cutEdgeCount G X = ((X ×ˢ Xᶜ).filter fun p ↦ G.Adj p.1 p.2).card := by
  rw [cutEdgeCount_def, ncard_between_compl_edgeSet_eq_card_interedges, G.interedges_def]

private lemma not_reachable_deleteEdges_cut [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) {u v : V} (hu : u ∈ S)
    (hv : v ∉ S) :
    let P := (S ×ˢ Sᶜ).filter fun p ↦ H.Adj p.1 p.2
    let K := P.image fun p ↦ s(p.1, p.2)
    ¬ (H.deleteEdges (K : Set (Sym2 V))).Reachable u v := by
  intro P K ⟨w⟩
  suffices h : ∀ {a b : V}, (H.deleteEdges (K : Set (Sym2 V))).Walk a b → a ∈ S → b ∈ S from
    hv (h w hu)
  intro a b hab ha
  induction hab with
  | nil => exact ha
  | @cons x y z hxy _ ih =>
    refine ih (by_contra fun hy ↦ ?_)
    obtain ⟨hxyH, hnotK⟩ := deleteEdges_adj.mp hxy
    exact hnotK (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_compl.mpr hy⟩, hxyH⟩, rfl⟩))

private lemma not_isEdgeReachable_of_cut_pred [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) {k : ℕ} {u v : V} (hu : u ∈ S) (hv : v ∉ S)
    (p : V × V → Prop) [DecidablePred p] (hp : ∀ x y, H.Adj x y → p (x, y))
    (hcard : ((S ×ˢ Sᶜ).filter p).card < k) :
    ¬ H.IsEdgeReachable k u v := by
  classical
  intro hreach
  let P_H := (S ×ˢ Sᶜ).filter fun q ↦ H.Adj q.1 q.2
  let K_H := P_H.image fun q ↦ s(q.1, q.2)
  have hsub : P_H ⊆ (S ×ˢ Sᶜ).filter p := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hp q.1 q.2 hq.2⟩
  have hK : (K_H : Set (Sym2 V)).encard < (k : ℕ∞) := by
    calc
      (K_H : Set (Sym2 V)).encard = (K_H.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard K_H
      _ ≤ (P_H.card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
      _ ≤ (((S ×ˢ Sᶜ).filter p).card : ℕ∞) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ < (k : ℕ∞) := Nat.cast_lt.mpr hcard
  exact not_reachable_deleteEdges_cut H S hu hv (hreach hK)

private lemma exists_cut_of_not_isEdgeReachable [Finite V]
    {G' : SimpleGraph V} {t : ℕ} {u v : V} (hnot : ¬ G'.IsEdgeReachable t u v) :
    ∃ X : Finset V, u ∈ X ∧ v ∉ X ∧ cutEdgeCount G' X < t := by
  have := Fintype.ofFinite V
  classical
  simp only [SimpleGraph.IsEdgeReachable] at hnot
  push Not at hnot
  obtain ⟨K, hK_lt, hK_not⟩ := hnot
  let X : Finset V := Finset.univ.filter fun z ↦ (G'.deleteEdges K).Reachable u z
  have huX : u ∈ X := by simp [X]
  have hvX : v ∉ X := by simpa [X] using hK_not
  have hsub : (G'.between (X : Set V) (X : Set V)ᶜ).edgeSet ⊆ K := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, between_adj, Finset.mem_coe, Set.mem_compl_iff, Finset.mem_coe] at he
      obtain ⟨hadj, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := he
      · by_contra hnotK
        have ha_reach : (G'.deleteEdges K).Reachable u a := (Finset.mem_filter.mp ha).2
        have hstep : (G'.deleteEdges K).Adj a b := deleteEdges_adj.mpr ⟨hadj, hnotK⟩
        exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, ha_reach.trans hstep.reachable⟩)
      · by_contra hnotK
        have hb_reach : (G'.deleteEdges K).Reachable u b := (Finset.mem_filter.mp hb).2
        have hstep : (G'.deleteEdges K).Adj b a :=
          deleteEdges_adj.mpr ⟨hadj.symm, by simpa [Sym2.eq_swap] using hnotK⟩
        exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hb_reach.trans hstep.reachable⟩)
  have hcut_lt : ((cutEdgeCount G' X : ℕ) : ℕ∞) < (t : ℕ∞) := by
    calc
      ((cutEdgeCount G' X : ℕ) : ℕ∞) = (G'.between (X : Set V) (X : Set V)ᶜ).edgeSet.encard :=
        (Set.toFinite _).cast_ncard_eq
      _ ≤ K.encard := Set.encard_le_encard hsub
      _ < (t : ℕ∞) := hK_lt
  exact ⟨X, huX, hvX, Nat.cast_lt.mp hcut_lt⟩

private lemma exists_small_cut_of_not_isEdgeReachable [Fintype V]
    {G' : SimpleGraph V} {t : ℕ} {u v : V} (hnot : ¬ G'.IsEdgeReachable t u v) :
    ∃ (Y : Finset V) (w : V), w ∈ Y ∧ (w = u ∨ w = v) ∧
      1 ≤ Y.card ∧ Y.card ≤ Fintype.card V / 2 ∧ cutEdgeCount G' Y < t := by
  classical
  obtain ⟨X, huX, hvX, hcut⟩ := exists_cut_of_not_isEdgeReachable hnot
  have hsum : X.card + Xᶜ.card = Fintype.card V := Finset.card_add_card_compl X
  by_cases hle : X.card ≤ Fintype.card V / 2
  · exact ⟨X, u, huX, Or.inl rfl, Finset.card_pos.mpr ⟨u, huX⟩, hle, hcut⟩
  · refine ⟨Xᶜ, v, Finset.mem_compl.mpr hvX, Or.inr rfl, ?_, by omega, ?_⟩
    · exact Finset.card_pos.mpr ⟨v, Finset.mem_compl.mpr hvX⟩
    · rwa [cutEdgeCount_compl]

private lemma mul_sub_le_cutEdgeCount_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (hreg : G.IsRegularOfDegree q)
    (Y : Finset V) :
    Y.card * (q + 1 - Y.card) ≤ cutEdgeCount G Y := by
  classical
  rw [cutEdgeCount_eq_card_filter, Finset.card_filter, Finset.sum_product]
  have hterm : ∀ y ∈ Y, q + 1 - Y.card ≤ ∑ z ∈ Yᶜ, if G.Adj y z then 1 else 0 := by
    intro y hy
    have hsum_sdiff :
        (∑ z ∈ Yᶜ, if G.Adj y z then 1 else 0) = (G.neighborFinset y \ Y).card := by
      rw [← Finset.card_filter]
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, mem_neighborFinset]
      tauto
    have hinter_le : (G.neighborFinset y ∩ Y).card ≤ Y.card - 1 := by
      rw [← Finset.card_erase_of_mem hy]
      refine Finset.card_le_card fun z hz ↦ ?_
      rw [Finset.mem_inter, mem_neighborFinset] at hz
      exact Finset.mem_erase.mpr ⟨(hz.1.ne).symm, hz.2⟩
    have hsplit : (G.neighborFinset y \ Y).card + (G.neighborFinset y ∩ Y).card = q := by
      rw [Finset.card_sdiff_add_card_inter, G.card_neighborFinset_eq_degree, hreg y]
    have hpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨y, hy⟩
    rw [hsum_sdiff]
    omega
  calc
    Y.card * (q + 1 - Y.card) = ∑ _y ∈ Y, (q + 1 - Y.card) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ Y, ∑ z ∈ Yᶜ, if G.Adj y z then 1 else 0 := Finset.sum_le_sum hterm

end CutAndFiniteSeparationHelpers

section ErratumOne

/-- **Counterexample to the shift-compression cut bound (`n = 8`)**: in `Cir(8, {2, 3, 5, 6})`,
the set `X = {0, 1, 3, 5}` of size `4` has cut cardinality `8 < 10 = 2 * (min 4 2 + min 4 3)`. -/
theorem claim_stronger_counterexample_eight :
    let S : Finset (ZMod 8) := {2, 3, 5, 6}
    let X : Finset (ZMod 8) := {0, 1, 3, 5}
    IsValidConnectionSet 8 S ∧ (circulantParamL 8 : ZMod 8) ∈ S ∧
      S.card = 4 ∧ (4 : ZMod 8) ∉ S ∧ X.card = 4 ∧
      ((circulantGraphFin 8 S).between (X : Set (ZMod 8)) (X : Set (ZMod 8))ᶜ).edgeSet.ncard =
        8 ∧
      ((circulantGraphFin 8 S).between (X : Set (ZMod 8)) (X : Set (ZMod 8))ᶜ).edgeSet.ncard <
        2 * (min 4 2 + min 4 3) := by
  intro S X
  have hvalid : IsValidConnectionSet 8 S := by
    rw [isValidConnectionSet_iff]
    decide
  have hl : (circulantParamL 8 : ZMod 8) ∈ S := by
    rw [circulantParamL_def]
    decide
  have hcut :
      ((circulantGraphFin 8 S).between (X : Set (ZMod 8)) (X : Set (ZMod 8))ᶜ).edgeSet.ncard =
        8 := by
    rw [← cutEdgeCount_def, cutEdgeCount_eq_card_filter]
    have hfilt :
        ((X ×ˢ Xᶜ).filter fun p ↦ (circulantGraphFin 8 S).Adj p.1 p.2) =
          (X ×ˢ Xᶜ).filter fun p ↦ p.1 ≠ p.2 ∧ (p.1 - p.2 ∈ S ∨ p.2 - p.1 ∈ S) := by
      ext p
      simp only [Finset.mem_filter, circulantGraphFin_adj]
    rw [hfilt]
    decide
  refine ⟨hvalid, hl, by decide, by decide, by decide, hcut, ?_⟩
  omega

/-- **Counterexample to the shift-compression cut bound (`n = 9`)**: in `Cir(9, {1, 4, 5, 8})`,
the set `X = {0, 1, 2, 5}` of size `4` has cut cardinality `8 < 10 = 2 * (min 4 1 + min 4 4)`. -/
theorem claim_stronger_counterexample_nine :
    let S : Finset (ZMod 9) := {1, 4, 5, 8}
    let X : Finset (ZMod 9) := {0, 1, 2, 5}
    IsValidConnectionSet 9 S ∧ (circulantParamL 9 : ZMod 9) ∈ S ∧
      S.card = 4 ∧ X.card = 4 ∧
      ((circulantGraphFin 9 S).between (X : Set (ZMod 9)) (X : Set (ZMod 9))ᶜ).edgeSet.ncard =
        8 ∧
      ((circulantGraphFin 9 S).between (X : Set (ZMod 9)) (X : Set (ZMod 9))ᶜ).edgeSet.ncard <
        2 * (min 4 1 + min 4 4) := by
  intro S X
  have hvalid : IsValidConnectionSet 9 S := by
    rw [isValidConnectionSet_iff]
    decide
  have hl : (circulantParamL 9 : ZMod 9) ∈ S := by
    rw [circulantParamL_def]
    decide
  have hcut :
      ((circulantGraphFin 9 S).between (X : Set (ZMod 9)) (X : Set (ZMod 9))ᶜ).edgeSet.ncard =
        8 := by
    rw [← cutEdgeCount_def, cutEdgeCount_eq_card_filter]
    have hfilt :
        ((X ×ˢ Xᶜ).filter fun p ↦ (circulantGraphFin 9 S).Adj p.1 p.2) =
          (X ×ˢ Xᶜ).filter fun p ↦ p.1 ≠ p.2 ∧ (p.1 - p.2 ∈ S ∨ p.2 - p.1 ∈ S) := by
      ext p
      simp only [Finset.mem_filter, circulantGraphFin_adj]
    rw [hfilt]
    decide
  refine ⟨hvalid, hl, by decide, by decide, hcut, ?_⟩
  omega

/-- **Matching-deletion counterexample (`n = 8`)**: in `Cir(8, {2, 3, 5, 6})`, deleting the
3-edge matching `{s(0, 2), s(1, 3), s(4, 6)}` leaves uncovered vertices `5` and `7` separated by
the 3-edge cut `{0, 3, 5, 6}`, refuting `4`-edge-reachability. -/
theorem ml_1001_counterexample_eight :
    let S : Finset (ZMod 8) := {2, 3, 5, 6}
    let G := circulantGraphFin 8 S
    let F : Finset (Sym2 (ZMod 8)) := {s(0, 2), s(1, 3), s(4, 6)}
    IsValidConnectionSet 8 S ∧ S.card = 4 ∧ (circulantParamL 8 : ZMod 8) ∈ S ∧
      G.IsMatchingSet (F : Set (Sym2 (ZMod 8))) ∧ F.card < 8 / 2 ∧
      (∀ e ∈ F, (5 : ZMod 8) ∉ e ∧ (7 : ZMod 8) ∉ e) ∧
      ¬ (G.deleteEdges (F : Set (Sym2 (ZMod 8)))).IsEdgeReachable 4 5 7 := by
  intro S G F
  have hvalid : IsValidConnectionSet 8 S := by rw [isValidConnectionSet_iff]; decide
  have hl : (circulantParamL 8 : ZMod 8) ∈ S := by rw [circulantParamL_def]; decide
  have hF : G.IsMatchingSet (F : Set (Sym2 (ZMod 8))) := by
    rw [isMatchingSet_iff]
    constructor
    · intro e he
      rw [Finset.mem_coe] at he
      induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeSet, circulantGraphFin_adj]
        revert a b he
        decide
    · intro e₁ he₁ e₂ he₂ hne
      rw [Finset.mem_coe] at he₁ he₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hdisj :
          ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ z : ZMod 8, z ∈ a → z ∉ b := by decide
      exact hdisj e₁ he₁ e₂ he₂ hne x hx₁ hx₂
  have hnot : ¬ (G.deleteEdges (F : Set (Sym2 (ZMod 8)))).IsEdgeReachable 4 5 7 := by
    let T : Finset (ZMod 8) := {0, 3, 5, 6}
    refine not_isEdgeReachable_of_cut_pred (G.deleteEdges (F : Set (Sym2 (ZMod 8)))) T
      (by decide) (by decide)
      (fun q ↦ (q.1 ≠ q.2 ∧ (q.1 - q.2 ∈ S ∨ q.2 - q.1 ∈ S)) ∧ s(q.1, q.2) ∉ F) ?_ (by decide)
    intro x y hxy
    rw [deleteEdges_adj, circulantGraphFin_adj, Finset.mem_coe] at hxy
    exact hxy
  exact ⟨hvalid, by decide, hl, hF, by decide, by decide, hnot⟩

/-- **Matching-deletion counterexample (`n = 9`)**: in `Cir(9, {1, 4, 5, 8})`, deleting the
3-edge matching `{s(0, 8), s(1, 2), s(3, 4)}` leaves uncovered vertices `5` and `6` separated by
the 3-edge cut `{0, 1, 4, 5}`, refuting `4`-edge-reachability. -/
theorem ml_1001_counterexample_nine :
    let S : Finset (ZMod 9) := {1, 4, 5, 8}
    let G := circulantGraphFin 9 S
    let F : Finset (Sym2 (ZMod 9)) := {s(0, 8), s(1, 2), s(3, 4)}
    IsValidConnectionSet 9 S ∧ S.card = 4 ∧ (circulantParamL 9 : ZMod 9) ∈ S ∧
      G.IsMatchingSet (F : Set (Sym2 (ZMod 9))) ∧ F.card < 9 / 2 ∧
      (∀ e ∈ F, (5 : ZMod 9) ∉ e ∧ (6 : ZMod 9) ∉ e) ∧
      ¬ (G.deleteEdges (F : Set (Sym2 (ZMod 9)))).IsEdgeReachable 4 5 6 := by
  intro S G F
  have hvalid : IsValidConnectionSet 9 S := by rw [isValidConnectionSet_iff]; decide
  have hl : (circulantParamL 9 : ZMod 9) ∈ S := by rw [circulantParamL_def]; decide
  have hF : G.IsMatchingSet (F : Set (Sym2 (ZMod 9))) := by
    rw [isMatchingSet_iff]
    constructor
    · intro e he
      rw [Finset.mem_coe] at he
      induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeSet, circulantGraphFin_adj]
        revert a b he
        decide
    · intro e₁ he₁ e₂ he₂ hne
      rw [Finset.mem_coe] at he₁ he₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hdisj :
          ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ z : ZMod 9, z ∈ a → z ∉ b := by decide
      exact hdisj e₁ he₁ e₂ he₂ hne x hx₁ hx₂
  have hnot : ¬ (G.deleteEdges (F : Set (Sym2 (ZMod 9)))).IsEdgeReachable 4 5 6 := by
    let T : Finset (ZMod 9) := {0, 1, 4, 5}
    refine not_isEdgeReachable_of_cut_pred (G.deleteEdges (F : Set (Sym2 (ZMod 9)))) T
      (by decide) (by decide)
      (fun q ↦ (q.1 ≠ q.2 ∧ (q.1 - q.2 ∈ S ∨ q.2 - q.1 ∈ S)) ∧ s(q.1, q.2) ∉ F) ?_ (by decide)
    intro x y hxy
    rw [deleteEdges_adj, circulantGraphFin_adj, Finset.mem_coe] at hxy
    exact hxy
  exact ⟨hvalid, by decide, hl, hF, by decide, by decide, hnot⟩

/-- **Sharp repaired matching-deletion reachability theorem**: in a circulant graph
`circulantGraphFin n S` with `4 ≤ S.card` and `n / 2 + 1 ≤ S.card`, deleting any matching `F`
leaves every pair of uncovered vertices `S.card`-edge-reachable. -/
theorem circulantGraphFin_deleteEdges_matching_isEdgeReachable
    {n : ℕ} [NeZero n] {S : Finset (ZMod n)} (hS : IsValidConnectionSet n S)
    (h4 : 4 ≤ S.card) (hsharp : n / 2 + 1 ≤ S.card) {F : Finset (Sym2 (ZMod n))}
    (hF : (circulantGraphFin n S).IsMatchingSet (F : Set (Sym2 (ZMod n)))) {u v : ZMod n}
    (hu : ∀ e ∈ F, u ∉ e) (hv : ∀ e ∈ F, v ∉ e) :
    ((circulantGraphFin n S).deleteEdges (F : Set (Sym2 (ZMod n)))).IsEdgeReachable
      S.card u v := by
  classical
  let G := circulantGraphFin n S
  let G' := G.deleteEdges (F : Set (Sym2 (ZMod n)))
  by_contra hnot
  obtain ⟨Y, w, hwY, hwuv, hY1, hYhalf, hcut⟩ := exists_small_cut_of_not_isEdgeReachable hnot
  change cutEdgeCount G' Y < S.card at hcut
  rw [ZMod.card] at hYhalf
  have hwF : ∀ e ∈ F, w ∉ e := by
    rcases hwuv with rfl | rfl
    exacts [hu, hv]
  have hG_bound : Y.card * (S.card + 1 - Y.card) ≤ cutEdgeCount G Y :=
    mul_sub_le_cutEdgeCount_of_isRegularOfDegree (isRegularOfDegree_circulantGraphFin n hS) Y
  let P_F := (Y ×ˢ Yᶜ).filter fun p ↦ G.Adj p.1 p.2 ∧ s(p.1, p.2) ∈ F
  have hsplit : cutEdgeCount G Y ≤ cutEdgeCount G' Y + P_F.card := by
    rw [cutEdgeCount_eq_card_filter, cutEdgeCount_eq_card_filter]
    have hsub :
        (Y ×ˢ Yᶜ).filter (fun p ↦ G.Adj p.1 p.2) ⊆
          (Y ×ˢ Yᶜ).filter (fun p ↦ G'.Adj p.1 p.2) ∪ P_F := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hpF : s(p.1, p.2) ∈ F
      · exact Or.inr ⟨hp.1, hp.2, hpF⟩
      · exact Or.inl ⟨hp.1, deleteEdges_adj.mpr ⟨hp.2, hpF⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hPF_le : P_F.card ≤ Y.card - 1 := by
    rw [← Finset.card_erase_of_mem hwY]
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp
      dsimp only [P_F] at hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      refine Finset.mem_erase.mpr ⟨fun hpw ↦ hwF s(p.1, p.2) hp.2.2 ?_, hp.1.1⟩
      rw [← hpw]
      exact Sym2.mem_mk_left p.1 p.2
    · intro p₁ hp₁ p₂ hp₂ hfst
      rw [Finset.mem_coe] at hp₁ hp₂
      dsimp only [P_F] at hp₁ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      have heq_e : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := by
        by_contra hne
        exact Set.disjoint_left.mp
          (((isMatchingSet_iff G (F : Set (Sym2 (ZMod n)))).mp hF).2
            (Finset.mem_coe.mpr hp₁.2.2) (Finset.mem_coe.mpr hp₂.2.2) hne)
          (Sym2.mem_mk_left _ _) (hfst ▸ Sym2.mem_mk_left _ _)
      have hsnd : p₁.2 = p₂.2 := by
        rcases Sym2.eq_iff.mp heq_e with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd (h1 ▸ (Finset.mem_product.mp hp₁.1).1)
            (Finset.mem_compl.mp (Finset.mem_product.mp hp₂.1).2)
      exact Prod.ext hfst hsnd
  set k := Y.card
  change k * (S.card + 1 - k) ≤ cutEdgeCount G Y at hG_bound
  rcases Nat.lt_or_ge k 4 with hklt | hkge
  · clear hsharp
    have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk123 with hk | hk | hk <;>
      · rw [hk] at hG_bound hPF_le
        omega
  · set d := S.card - (k + 1)
    have hmul : d ≤ k * d := Nat.le_mul_of_pos_left d hY1
    have hq_eq : S.card = k + 1 + d := by omega
    have hsub_eq : S.card + 1 - k = d + 2 := by omega
    have hprod : k * (S.card + 1 - k) = k * d + 2 * k := by
      rw [hsub_eq, Nat.mul_add, Nat.mul_comm k 2]
    rw [hprod] at hG_bound
    omega

end ErratumOne

section ErratumTwo

private lemma edgeSet_fromEdgeSet_eq {V : Type*} {E_set : Set (Sym2 V)} (E : Finset (Sym2 V))
    (hE : E_set = (E : Set (Sym2 V))) (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    (SimpleGraph.fromEdgeSet E_set).edgeSet = (E : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, fromEdgeSet_adj, hE, Finset.mem_coe]
    constructor
    · rintro ⟨he, _⟩; exact he
    · intro he; exact ⟨he, fun hab ↦ hnd s(a, b) he (by simp [hab])⟩

private lemma fromEdgeSet_le_circulantGraphFin {n : ℕ} {S : Finset (ZMod n)}
    {E_set : Set (Sym2 (ZMod n))} (E : Finset (Sym2 (ZMod n)))
    (hE : E_set = (E : Set (Sym2 (ZMod n))))
    (hsub : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ x y, e = s(x, y) → x - y ∈ S ∨ y - x ∈ S) :
    SimpleGraph.fromEdgeSet E_set ≤ circulantGraphFin n S := by
  intro x y hxy
  rw [fromEdgeSet_adj, hE, Finset.mem_coe] at hxy
  rw [circulantGraphFin_adj]
  exact ⟨hxy.2, (hsub s(x, y) hxy.1).2 x y rfl⟩

private lemma degree_fromEdgeSet_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (E : Finset (Sym2 V))
    (hH : ∀ x y, H.Adj x y ↔ s(x, y) ∈ E ∧ x ≠ y) (x : V) :
    H.degree x = (Finset.univ.filter fun y ↦ s(x, y) ∈ E ∧ x ≠ y).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_neighborFinset, hH, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma degree_circulant_deleteEdges_eq {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    {H : SimpleGraph (ZMod n)} (E : Finset (Sym2 (ZMod n)))
    (hH_edge : H.edgeSet = (E : Set (Sym2 (ZMod n)))) (u : ZMod n)
    [Fintype (((circulantGraphFin n S).deleteEdges H.edgeSet).neighborSet u)] :
    ((circulantGraphFin n S).deleteEdges H.edgeSet).degree u =
      (Finset.univ.filter fun y ↦
        (u ≠ y ∧ (u - y ∈ S ∨ y - u ∈ S)) ∧ s(u, y) ∉ E).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_neighborFinset, deleteEdges_adj, circulantGraphFin_adj, hH_edge, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Degree-two deletion counterexample (`n = 7`)**: in `Cir(7, {1, 3, 4, 6})`, deleting the
3-edge path `s(0, 1), s(0, 4), s(1, 2)` leaves vertices `3` and `5` of degree `4` separated by
the 3-edge cut `{0, 2, 3, 6}`, refuting `4`-edge-reachability. -/
theorem ml_1002_counterexample_seven :
    let S : Finset (ZMod 7) := {1, 3, 4, 6}
    let G := circulantGraphFin 7 S
    let H : SimpleGraph (ZMod 7) :=
      SimpleGraph.fromEdgeSet ({s(0, 1), s(0, 4), s(1, 2)} : Set (Sym2 (ZMod 7)))
    IsValidConnectionSet 7 S ∧ (circulantParamL 7 : ZMod 7) ∈ S ∧ S.card = 4 ∧
      H ≤ G ∧ H.edgeSet.ncard < 7 ∧
      (by classical exact H.maxDegree ≤ 2) ∧
      (by classical exact ¬ H.IsRegularOfDegree 2) ∧
      (by classical exact 4 ≤ (G.deleteEdges H.edgeSet).degree 3) ∧
      (by classical exact 4 ≤ (G.deleteEdges H.edgeSet).degree 5) ∧
      ¬ (G.deleteEdges H.edgeSet).IsEdgeReachable 4 3 5 := by
  intro S G H
  let E : Finset (Sym2 (ZMod 7)) := {s(0, 1), s(0, 4), s(1, 2)}
  have hE : ({s(0, 1), s(0, 4), s(1, 2)} : Set (Sym2 (ZMod 7))) = (E : Set (Sym2 (ZMod 7))) := by
    simp [E]
  have hvalid : IsValidConnectionSet 7 S := by rw [isValidConnectionSet_iff]; decide
  have hl : (circulantParamL 7 : ZMod 7) ∈ S := by rw [circulantParamL_def]; decide
  have hE_nd : ∀ e ∈ E, ¬ e.IsDiag := by decide
  have hE_sub : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ x y, e = s(x, y) → x - y ∈ S ∨ y - x ∈ S := by
    intro e he
    refine ⟨hE_nd e he, fun x y hxy ↦ ?_⟩
    subst hxy
    revert x y he
    decide
  have hHG : H ≤ G := fromEdgeSet_le_circulantGraphFin E hE hE_sub
  have hedge : H.edgeSet = (E : Set (Sym2 (ZMod 7))) := edgeSet_fromEdgeSet_eq E hE hE_nd
  have hadj_H : ∀ x y : ZMod 7, H.Adj x y ↔ s(x, y) ∈ E ∧ x ≠ y := fun x y ↦ by
    dsimp only [H]
    rw [fromEdgeSet_adj, hE, Finset.mem_coe]
  have hncard : H.edgeSet.ncard < 7 := by rw [hedge, Set.ncard_coe_finset]; decide
  have hmax : by classical exact H.maxDegree ≤ 2 := by
    classical
    refine SimpleGraph.maxDegree_le_of_forall_degree_le H 2 fun v ↦ ?_
    rw [degree_fromEdgeSet_eq E hadj_H v]
    revert v
    decide
  have hnotreg : by classical exact ¬ H.IsRegularOfDegree 2 := by
    classical
    intro hreg
    have h3 := hreg 3
    rw [degree_fromEdgeSet_eq E hadj_H 3] at h3
    revert h3
    decide
  have hdeg3 : by classical exact 4 ≤ (G.deleteEdges H.edgeSet).degree 3 := by
    classical
    dsimp only [G]
    rw [degree_circulant_deleteEdges_eq S E hedge 3]
    decide
  have hdeg5 : by classical exact 4 ≤ (G.deleteEdges H.edgeSet).degree 5 := by
    classical
    dsimp only [G]
    rw [degree_circulant_deleteEdges_eq S E hedge 5]
    decide
  have hnot : ¬ (G.deleteEdges H.edgeSet).IsEdgeReachable 4 3 5 := by
    let X : Finset (ZMod 7) := {0, 2, 3, 6}
    refine not_isEdgeReachable_of_cut_pred (G.deleteEdges H.edgeSet) X (by decide) (by decide)
      (fun q ↦ (q.1 ≠ q.2 ∧ (q.1 - q.2 ∈ S ∨ q.2 - q.1 ∈ S)) ∧ s(q.1, q.2) ∉ E) ?_ (by decide)
    intro x y hxy
    rw [deleteEdges_adj, circulantGraphFin_adj, hedge, Finset.mem_coe] at hxy
    exact hxy
  exact ⟨hvalid, hl, by decide, hHG, hncard, hmax, hnotreg, hdeg3, hdeg5, hnot⟩

/-- **Degree-two deletion counterexample (`n = 10`)**: in `Cir(10, {2, 3, 4, 6, 7, 8})`, deleting
a 6-edge subgraph `H` of maximum degree `2` (non-2-regular) leaves vertices `0` and `5` of degree
`6` separated by the 4-edge cut `{0, 2, 4, 6, 8}`, refuting both `6`- and `5`-edge-reachability. -/
theorem ml_1002_counterexample_ten :
    let S : Finset (ZMod 10) := {2, 3, 4, 6, 7, 8}
    let G := circulantGraphFin 10 S
    let H : SimpleGraph (ZMod 10) :=
      SimpleGraph.fromEdgeSet
        ({s(1, 4), s(4, 7), s(6, 9), s(9, 2), s(6, 3), s(8, 1)} : Set (Sym2 (ZMod 10)))
    IsValidConnectionSet 10 S ∧ (circulantParamL 10 : ZMod 10) ∈ S ∧
      (circulantParamR 10 : ZMod 10) ∈ S ∧ S.card = 6 ∧
      H ≤ G ∧ H.edgeSet.ncard < 10 ∧
      (by classical exact H.maxDegree ≤ 2) ∧
      (by classical exact ¬ H.IsRegularOfDegree 2) ∧
      (by classical exact 6 ≤ (G.deleteEdges H.edgeSet).degree 0) ∧
      (by classical exact 6 ≤ (G.deleteEdges H.edgeSet).degree 5) ∧
      ¬ (G.deleteEdges H.edgeSet).IsEdgeReachable 6 0 5 ∧
      ¬ (G.deleteEdges H.edgeSet).IsEdgeReachable 5 0 5 := by
  intro S G H
  let E : Finset (Sym2 (ZMod 10)) := {s(1, 4), s(4, 7), s(6, 9), s(9, 2), s(6, 3), s(8, 1)}
  have hE :
      ({s(1, 4), s(4, 7), s(6, 9), s(9, 2), s(6, 3), s(8, 1)} : Set (Sym2 (ZMod 10))) =
        (E : Set (Sym2 (ZMod 10))) := by
    simp [E]
  have hvalid : IsValidConnectionSet 10 S := by rw [isValidConnectionSet_iff]; decide
  have hl : (circulantParamL 10 : ZMod 10) ∈ S := by rw [circulantParamL_def]; decide
  have hr : (circulantParamR 10 : ZMod 10) ∈ S := by rw [circulantParamR_def]; decide
  have hE_nd : ∀ e ∈ E, ¬ e.IsDiag := by decide
  have hE_sub : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ x y, e = s(x, y) → x - y ∈ S ∨ y - x ∈ S := by
    intro e he
    refine ⟨hE_nd e he, fun x y hxy ↦ ?_⟩
    subst hxy
    revert x y he
    decide
  have hHG : H ≤ G := fromEdgeSet_le_circulantGraphFin E hE hE_sub
  have hedge : H.edgeSet = (E : Set (Sym2 (ZMod 10))) := edgeSet_fromEdgeSet_eq E hE hE_nd
  have hadj_H : ∀ x y : ZMod 10, H.Adj x y ↔ s(x, y) ∈ E ∧ x ≠ y := fun x y ↦ by
    dsimp only [H]
    rw [fromEdgeSet_adj, hE, Finset.mem_coe]
  have hncard : H.edgeSet.ncard < 10 := by rw [hedge, Set.ncard_coe_finset]; decide
  have hmax : by classical exact H.maxDegree ≤ 2 := by
    classical
    refine SimpleGraph.maxDegree_le_of_forall_degree_le H 2 fun v ↦ ?_
    rw [degree_fromEdgeSet_eq E hadj_H v]
    revert v
    decide
  have hnotreg : by classical exact ¬ H.IsRegularOfDegree 2 := by
    classical
    intro hreg
    have h0 := hreg 0
    rw [degree_fromEdgeSet_eq E hadj_H 0] at h0
    revert h0
    decide
  have hdeg0 : by classical exact 6 ≤ (G.deleteEdges H.edgeSet).degree 0 := by
    classical
    dsimp only [G]
    rw [degree_circulant_deleteEdges_eq S E hedge 0]
    decide
  have hdeg5 : by classical exact 6 ≤ (G.deleteEdges H.edgeSet).degree 5 := by
    classical
    dsimp only [G]
    rw [degree_circulant_deleteEdges_eq S E hedge 5]
    decide
  let X : Finset (ZMod 10) := {0, 2, 4, 6, 8}
  have hcut_fn : ∀ k : ℕ, 4 < k → ¬ (G.deleteEdges H.edgeSet).IsEdgeReachable k 0 5 := by
    intro k hk
    refine not_isEdgeReachable_of_cut_pred (G.deleteEdges H.edgeSet) X (by decide) (by decide)
      (fun q ↦ (q.1 ≠ q.2 ∧ (q.1 - q.2 ∈ S ∨ q.2 - q.1 ∈ S)) ∧ s(q.1, q.2) ∉ E) ?_ ?_
    · intro x y hxy
      rw [deleteEdges_adj, circulantGraphFin_adj, hedge, Finset.mem_coe] at hxy
      exact hxy
    · have h4 :
          ((X ×ˢ Xᶜ).filter fun q ↦
            (q.1 ≠ q.2 ∧ (q.1 - q.2 ∈ S ∨ q.2 - q.1 ∈ S)) ∧ s(q.1, q.2) ∉ E).card = 4 := by
        decide
      omega
  exact ⟨hvalid, hl, hr, by decide, hHG, hncard, hmax, hnotreg, hdeg0, hdeg5,
    hcut_fn 6 (by omega), hcut_fn 5 (by omega)⟩

/-- **Sharp repaired degree-two deletion reachability theorem**: in a circulant graph
`circulantGraphFin n S` with `n / 2 + 2 ≤ S.card`, deleting the edges of any subgraph `H ≤ G`
with `∀ x, H.degree x ≤ 2` leaves every pair of vertices `u, v` of remaining degree at least
`t ∈ {S.card - 1, S.card}` `t`-edge-reachable. -/
theorem circulantGraphFin_deleteEdges_sub_maxDegree_two_isEdgeReachable
    {n : ℕ} [NeZero n] {S : Finset (ZMod n)} (hS : IsValidConnectionSet n S)
    (hsharp : n / 2 + 2 ≤ S.card) {H : SimpleGraph (ZMod n)} [DecidableRel H.Adj]
    (hH : H ≤ circulantGraphFin n S) (hmax : ∀ x, H.degree x ≤ 2)
    {t : ℕ} (ht : t = S.card - 1 ∨ t = S.card) {u v : ZMod n}
    (hu : t ≤ ((circulantGraphFin n S).deleteEdges H.edgeSet).degree u)
    (hv : t ≤ ((circulantGraphFin n S).deleteEdges H.edgeSet).degree v) :
    ((circulantGraphFin n S).deleteEdges H.edgeSet).IsEdgeReachable t u v := by
  classical
  let G := circulantGraphFin n S
  let G' := G.deleteEdges H.edgeSet
  by_contra hnot
  obtain ⟨Y, w, hwY, hwuv, hY1, hYhalf, hcut⟩ := exists_small_cut_of_not_isEdgeReachable hnot
  change cutEdgeCount G' Y < t at hcut
  rw [ZMod.card] at hYhalf
  have hw_deg : t ≤ G'.degree w := by
    rcases hwuv with rfl | rfl
    · exact hu
    · exact hv
  have hG_bound : Y.card * (S.card + 1 - Y.card) ≤ cutEdgeCount G Y :=
    mul_sub_le_cutEdgeCount_of_isRegularOfDegree (isRegularOfDegree_circulantGraphFin n hS) Y
  have hsplit : cutEdgeCount G Y ≤ cutEdgeCount G' Y + cutEdgeCount H Y := by
    rw [cutEdgeCount_eq_card_filter, cutEdgeCount_eq_card_filter, cutEdgeCount_eq_card_filter]
    have hsub :
        (Y ×ˢ Yᶜ).filter (fun p ↦ G.Adj p.1 p.2) ⊆
          (Y ×ˢ Yᶜ).filter (fun p ↦ G'.Adj p.1 p.2) ∪
            (Y ×ˢ Yᶜ).filter (fun p ↦ H.Adj p.1 p.2) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hpH : H.Adj p.1 p.2
      · exact Or.inr ⟨hp.1, hpH⟩
      · refine Or.inl ⟨hp.1, deleteEdges_adj.mpr ⟨hp.2, fun hmem ↦ hpH ?_⟩⟩
        rwa [← H.mem_edgeSet]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hH_w : H.degree w ≤ S.card - t := by
    have hsum_w : G'.degree w + H.degree w = G.degree w := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
        ← card_neighborFinset_eq_degree]
      have hdisj : G'.neighborFinset w = G.neighborFinset w \ H.neighborFinset w := by
        ext z
        simp only [mem_neighborFinset, Finset.mem_sdiff, deleteEdges_adj, mem_edgeSet, G']
      have hsub_w : H.neighborFinset w ⊆ G.neighborFinset w := fun z hz ↦
        (mem_neighborFinset _ _ _).mpr (hH ((mem_neighborFinset _ _ _).mp hz))
      rw [hdisj, Finset.card_sdiff_add_card_eq_card hsub_w]
    have hGw : G.degree w = S.card := isRegularOfDegree_circulantGraphFin n hS w
    omega
  have hH_cut : cutEdgeCount H Y ≤ (S.card - t) + 2 * (Y.card - 1) := by
    rw [cutEdgeCount_eq_card_filter, Finset.card_filter, Finset.sum_product]
    dsimp only
    have hle_sum :
        (∑ x ∈ Y, ∑ y ∈ Yᶜ, if H.Adj x y then 1 else 0) ≤ ∑ x ∈ Y, H.degree x := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun y hy ↦ ?_
      rw [Finset.mem_filter] at hy
      exact (mem_neighborFinset H x y).mpr hy.2
    have hsplit_sum : H.degree w + ∑ x ∈ Y.erase w, H.degree x = ∑ x ∈ Y, H.degree x :=
      Finset.add_sum_erase Y (fun x ↦ H.degree x) hwY
    have herase_le : ∑ x ∈ Y.erase w, H.degree x ≤ 2 * (Y.card - 1) := by
      calc
        ∑ x ∈ Y.erase w, H.degree x ≤ ∑ _x ∈ Y.erase w, 2 :=
          Finset.sum_le_sum fun x _ ↦ hmax x
        _ = 2 * (Y.card - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hwY, smul_eq_mul, Nat.mul_comm]
    omega
  set k := Y.card
  set d := S.card - (k + 2)
  have hts : t ≤ S.card := by rcases ht with rfl | rfl <;> omega
  have hmul : d ≤ k * d := Nat.le_mul_of_pos_left d hY1
  have hq_eq : S.card = k + 2 + d := by omega
  have hsub_eq : S.card + 1 - k = d + 3 := by omega
  have hprod : k * (S.card + 1 - k) = k * d + 3 * k := by
    rw [hsub_eq, Nat.mul_add, Nat.mul_comm k 3]
  change k * (S.card + 1 - k) ≤ cutEdgeCount G Y at hG_bound
  rw [hprod] at hG_bound
  omega

end ErratumTwo

section ErratumThree

private lemma five_le_of_isSuperWheel_fin_nine {G : SimpleGraph (Fin 9)} {q : ℕ}
    (h : IsSuperWheel G q) : 5 ≤ q := by
  obtain ⟨m, S, hm3, hS, hcard, hl, hr, ⟨e⟩⟩ := h
  have : NeZero m := ⟨by omega⟩
  have hm8 : m = 8 := by
    have hcard_eq : Fintype.card (Fin 9) = Fintype.card (Option (ZMod m)) :=
      Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin, Fintype.card_option, ZMod.card] at hcard_eq
    omega
  subst hm8
  have h3 : (3 : ZMod 8) ∈ S := by
    have hl' : (circulantParamL 8 : ZMod 8) = 3 := by rw [circulantParamL_def]; decide
    rwa [hl'] at hl
  have h2 : (2 : ZMod 8) ∈ S := by
    have hr' : (circulantParamR 8 : ZMod 8) = 2 := by rw [circulantParamR_def]; decide
    have h2' := hr ⟨4, rfl⟩
    rwa [hr'] at h2'
  have hneg := (isValidConnectionSet_iff 8 S).mp hS |>.2
  have h5 : (5 : ZMod 8) ∈ S := by
    rw [show (5 : ZMod 8) = -3 by decide]
    exact hneg 3 h3
  have h6 : (6 : ZMod 8) ∈ S := by
    rw [show (6 : ZMod 8) = -2 by decide]
    exact hneg 2 h2
  have hsub : ({2, 3, 5, 6} : Finset (ZMod 8)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4 : 4 ≤ S.card := by
    have hc := Finset.card_le_card hsub
    rwa [show ({2, 3, 5, 6} : Finset (ZMod 8)).card = 4 by decide] at hc
  omega

/-- No graph on `9` vertices is a super `3`-wheel. -/
theorem not_isSuperWheel_nine_three : ∀ G : SimpleGraph (Fin 9), ¬ IsSuperWheel G 3 :=
  fun _ h ↦ by have := five_le_of_isSuperWheel_fin_nine h; omega

/-- No graph on `9` vertices is a super `4`-wheel. -/
theorem not_isSuperWheel_nine_four : ∀ G : SimpleGraph (Fin 9), ¬ IsSuperWheel G 4 :=
  fun _ h ↦ by have := five_le_of_isSuperWheel_fin_nine h; omega

/-- Every symmetric connection set `S` witnessing `Q_9^6` equals `{2, 3, 4, 5, 6}`, is
edge-disjoint from `Cir(8, {1, 7})`, and hence `superWheel 8 S` does not contain `Cir(8, {1, 7})`
on the base vertices. -/
theorem superWheel_nine_six_disjoint_cir_one {S : Finset (ZMod 8)}
    (hS : IsValidConnectionSet 8 S) (hcard : S.card = 5)
    (hl : (circulantParamL 8 : ZMod 8) ∈ S) (hr : (circulantParamR 8 : ZMod 8) ∈ S) :
    S = {2, 3, 4, 5, 6} ∧
      Disjoint (circulantGraphFin 8 S).edgeSet (circulantGraphFin 8 {1, 7}).edgeSet ∧
      ¬ (circulantGraphFin 8 {1, 7} ≤ (superWheel 8 S).comap Option.some) := by
  have h0 : (0 : ZMod 8) ∉ S := (isValidConnectionSet_iff 8 S).mp hS |>.1
  have hneg := (isValidConnectionSet_iff 8 S).mp hS |>.2
  have h3 : (3 : ZMod 8) ∈ S := by
    have hl' : (circulantParamL 8 : ZMod 8) = 3 := by rw [circulantParamL_def]; decide
    rwa [hl'] at hl
  have h2 : (2 : ZMod 8) ∈ S := by
    have hr' : (circulantParamR 8 : ZMod 8) = 2 := by rw [circulantParamR_def]; decide
    rwa [hr'] at hr
  have h5 : (5 : ZMod 8) ∈ S := by
    rw [show (5 : ZMod 8) = -3 by decide]
    exact hneg 3 h3
  have h6 : (6 : ZMod 8) ∈ S := by
    rw [show (6 : ZMod 8) = -2 by decide]
    exact hneg 2 h2
  have h1_not : (1 : ZMod 8) ∉ S := by
    intro h1
    have h7 : (7 : ZMod 8) ∈ S := by
      rw [show (7 : ZMod 8) = -1 by decide]
      exact hneg 1 h1
    have hsub : ({1, 2, 3, 5, 6, 7} : Finset (ZMod 8)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [show ({1, 2, 3, 5, 6, 7} : Finset (ZMod 8)).card = 6 by decide] at hc
    omega
  have h7_not : (7 : ZMod 8) ∉ S := by
    intro h7
    have h1 : (1 : ZMod 8) ∈ S := by
      rw [show (1 : ZMod 8) = -7 by decide]
      exact hneg 7 h7
    exact h1_not h1
  have hall : ∀ a : ZMod 8, a ≠ 0 → a ≠ 1 → a ≠ 7 →
      a ∈ ({2, 3, 4, 5, 6} : Finset (ZMod 8)) := by decide
  have hS_eq : S = {2, 3, 4, 5, 6} := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ hall x ?_ ?_ ?_) (by rw [hcard]; decide)
    · exact fun h ↦ h0 (h ▸ hx)
    · exact fun h ↦ h1_not (h ▸ hx)
    · exact fun h ↦ h7_not (h ▸ hx)
  have hdisj : Disjoint (circulantGraphFin 8 S).edgeSet (circulantGraphFin 8 {1, 7}).edgeSet := by
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet, circulantGraphFin_adj, hS_eq] at he1
      rw [mem_edgeSet, circulantGraphFin_adj] at he2
      have hbad : ∀ a b : ZMod 8,
          (a - b ∈ ({2, 3, 4, 5, 6} : Finset (ZMod 8)) ∨
            b - a ∈ ({2, 3, 4, 5, 6} : Finset (ZMod 8))) →
          (a - b ∈ ({1, 7} : Finset (ZMod 8)) ∨ b - a ∈ ({1, 7} : Finset (ZMod 8))) → False := by
        decide
      exact hbad x y he1.2 he2.2
  have hnot_sub : ¬ (circulantGraphFin 8 {1, 7} ≤ (superWheel 8 S).comap Option.some) := by
    intro hle
    have hadj01 : (circulantGraphFin 8 {1, 7}).Adj 0 1 := by
      rw [circulantGraphFin_adj]
      decide
    have hsw := hle hadj01
    rw [comap_adj, superWheel_adj] at hsw
    exact Set.disjoint_left.mp hdisj ((circulantGraphFin 8 S).mem_edgeSet.mpr hsw)
      ((circulantGraphFin 8 {1, 7}).mem_edgeSet.mpr hadj01)
  exact ⟨hS_eq, hdisj, hnot_sub⟩

/-- Positive extremal witness on `9` vertices: `superWheel 8 {1, 7}` is a single-block
`3`-cactus attaining `2 * |E| = 32 = (3 + 1) * 8`. -/
theorem witness_nine_three_cactus_extremal :
    IsKCactus (superWheel 8 {1, 7}) 3 ∧ (superWheel 8 {1, 7}).blockCount = 1 ∧
      2 * (superWheel 8 {1, 7}).edgeSet.ncard = 32 ∧
      2 * (superWheel 8 {1, 7}).edgeSet.ncard = (3 + 1) * (Nat.card (Option (ZMod 8)) - 1) := by
  have hS : IsValidConnectionSet 8 {1, 7} := by rw [isValidConnectionSet_iff]; decide
  have hmain := isKCactus_and_blockCount_eq_one_of_superWheel_of_coprime
    (by decide : 2 ≤ 8) (by decide : Nat.Coprime 1 8) hS (by decide : (1 : ZMod 8) ∈ _)
  rw [show ({1, 7} : Finset (ZMod 8)).card + 1 = 3 by decide] at hmain
  have hedge := two_mul_ncard_edgeSet_superWheel 8 hS
  rw [show ({1, 7} : Finset (ZMod 8)).card = 2 by decide] at hedge
  have hcard : Nat.card (Option (ZMod 8)) = 9 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
  exact ⟨hmain.1, hmain.2, by omega, by rw [hcard]; omega⟩

/-- Positive extremal witness on `9` vertices: `superWheel 8 {1, 4, 7}` is a single-block
`4`-cactus attaining `2 * |E| = 40 = (4 + 1) * 8`. -/
theorem witness_nine_four_cactus_extremal :
    IsKCactus (superWheel 8 {1, 4, 7}) 4 ∧ (superWheel 8 {1, 4, 7}).blockCount = 1 ∧
      2 * (superWheel 8 {1, 4, 7}).edgeSet.ncard = 40 ∧
      2 * (superWheel 8 {1, 4, 7}).edgeSet.ncard = (4 + 1) * (Nat.card (Option (ZMod 8)) - 1) := by
  have hS : IsValidConnectionSet 8 {1, 4, 7} := by rw [isValidConnectionSet_iff]; decide
  have hmain := isKCactus_and_blockCount_eq_one_of_superWheel_of_coprime
    (by decide : 2 ≤ 8) (by decide : Nat.Coprime 1 8) hS (by decide : (1 : ZMod 8) ∈ _)
  rw [show ({1, 4, 7} : Finset (ZMod 8)).card + 1 = 4 by decide] at hmain
  have hedge := two_mul_ncard_edgeSet_superWheel 8 hS
  rw [show ({1, 4, 7} : Finset (ZMod 8)).card = 3 by decide] at hedge
  have hcard : Nat.card (Option (ZMod 8)) = 9 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
  exact ⟨hmain.1, hmain.2, by omega, by rw [hcard]; omega⟩

end ErratumThree

section ErratumFour

/-- Finite inclusion–exclusion parity gap on three neighbors: the three pair sets
`{0, 1}, {1, 2}, {0, 2} ⊆ Fin 3` have union of odd cardinality `3`, while every neighbor `i : Fin 3`
belongs to `2` (even) of those pairs. -/
theorem ml_2222_pair_family_three_neighbors :
    let A : Fin 3 → Finset (Fin 3) := fun
      | 0 => {0, 1}
      | 1 => {1, 2}
      | 2 => {0, 2}
    (∀ j : Fin 3, (A j).card = 2) ∧
      (Finset.univ.biUnion A).card = 3 ∧
      Odd (Finset.univ.biUnion A).card ∧
      ∀ i : Fin 3, (Finset.univ.filter fun j ↦ i ∈ A j).card = 2 ∧
        Even (Finset.univ.filter fun j ↦ i ∈ A j).card := by
  decide

end ErratumFour

end Papers.arxiv_2608_15992
