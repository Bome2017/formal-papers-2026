module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2606_09785.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_09785.ComparabilityDecomp
import Papers.arxiv_2606_09785.ContiguityDecomp

/-!
# Biclique Decompositions of Interval Graphs and Circle Graphs (`lem:intervalCircle`)

This module proves Lemma `lem:intervalCircle` (`main.tex:822-841`) unconditionally under standard
Lean axioms:
- Every `n`-vertex **interval graph** has a biclique decomposition of size `O(n * (log n) ^ 2)`.
- Every `n`-vertex **circle graph** (overlap graph of intervals) has a biclique decomposition of
  size `O(n * (log n) ^ 3)`.

The proof implements the exact divide-and-conquer architecture of `main.tex:826-841` and `[CY25]`:
1. Exact 1D bipartite comparability decomposition (`O(m * log m)`), handling equal keys cleanly.
2. Exact 2D bipartite comparability decomposition (`O(m * (log m) ^ 2)`).
3. Exact clique (`O(m * log m)`) and 2D comparability / permutation graph (`O(m * (log m) ^ 2)`)
   decompositions.
4. Median-endpoint divide-and-conquer on `(x, kind, idx)` (which separates all `2 * n` endpoints
   strictly without perturbing interval coordinates), proving exact `Nat.clog 2` and `Real.log`
   bounds for both `intervalGraph` and `circleGraph`.
-/

namespace Papers.arxiv_2606_09785

public section

/-! ### 1. Interval Graphs and Circle (Overlap) Graphs -/

section IntervalCircleDefs

/-- A closed nonempty real interval `[lo, hi]` with `lo ≤ hi`. -/
@[ext]
structure RealInterval where
  /-- Left endpoint. -/
  lo : ℝ
  /-- Right endpoint. -/
  hi : ℝ
  /-- Validity condition `lo ≤ hi`. -/
  lo_le_hi : lo ≤ hi

/-- The underlying closed subset `Set.Icc I.lo I.hi ⊆ ℝ` of a `RealInterval`. -/
def RealInterval.toSet (I : RealInterval) : Set ℝ :=
  Set.Icc I.lo I.hi

/-- The **interval graph** `G(I)` of a finite family `I : Fin n → RealInterval`: distinct vertices
`u ≠ v` are adjacent iff their closed intervals intersect (`main.tex:820`). -/
def intervalGraph {n : ℕ} (I : Fin n → RealInterval) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((I u).toSet ∩ (I v).toSet).Nonempty
  symm := ⟨fun _ _ ⟨hne, x, hxu, hxv⟩ ↦ ⟨hne.symm, x, hxv, hxu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Explicit endpoint characterization of adjacency in `intervalGraph I`. -/
theorem intervalGraph_adj_iff {n : ℕ} (I : Fin n → RealInterval) (u v : Fin n) :
    (intervalGraph I).Adj u v ↔ u ≠ v ∧ (I u).lo ≤ (I v).hi ∧ (I v).lo ≤ (I u).hi := by
  constructor
  · rintro ⟨hne, x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨hne, h1.trans h4, h3.trans h2⟩
  · rintro ⟨hne, h1, h2⟩
    refine ⟨hne, max (I u).lo (I v).lo, ⟨le_max_left _ _, ?_⟩, ⟨le_max_right _ _, ?_⟩⟩
    · exact max_le (I u).lo_le_hi h2
    · exact max_le h1 (I v).lo_le_hi

/-- The **circle graph** (overlap graph) `C(I)` of a finite family `I : Fin n → RealInterval`:
distinct vertices `u ≠ v` are adjacent iff their intervals intersect and neither is contained in
the other (`main.tex:820`). -/
def circleGraph {n : ℕ} (I : Fin n → RealInterval) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ ((I u).toSet ∩ (I v).toSet).Nonempty ∧
      ¬ ((I u).toSet ⊆ (I v).toSet) ∧ ¬ ((I v).toSet ⊆ (I u).toSet)
  symm := ⟨fun _ _ ⟨hne, ⟨x, hxu, hxv⟩, h1, h2⟩ ↦ ⟨hne.symm, ⟨x, hxv, hxu⟩, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Explicit endpoint characterization of adjacency in `circleGraph I`: intervals `u` and `v`
overlap iff `lo u < lo v ≤ hi u < hi v` or symmetrically `lo v < lo u ≤ hi v < hi u`. -/
theorem circleGraph_adj_iff {n : ℕ} (I : Fin n → RealInterval) (u v : Fin n) :
    (circleGraph I).Adj u v ↔
      ((I u).lo < (I v).lo ∧ (I v).lo ≤ (I u).hi ∧ (I u).hi < (I v).hi) ∨
      ((I v).lo < (I u).lo ∧ (I u).lo ≤ (I v).hi ∧ (I v).hi < (I u).hi) := by
  have hsub_iff : ∀ a b : Fin n,
      (I a).toSet ⊆ (I b).toSet ↔ (I b).lo ≤ (I a).lo ∧ (I a).hi ≤ (I b).hi := fun a b ↦ by
    constructor
    · intro h
      have h1 := h (show (I a).lo ∈ (I a).toSet from ⟨le_rfl, (I a).lo_le_hi⟩)
      have h2 := h (show (I a).hi ∈ (I a).toSet from ⟨(I a).lo_le_hi, le_rfl⟩)
      exact ⟨h1.1, h2.2⟩
    · rintro ⟨h1, h2⟩ x ⟨hx1, hx2⟩
      exact ⟨h1.trans hx1, hx2.trans h2⟩
  constructor
  · rintro ⟨_, ⟨x, ⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩, hns1, hns2⟩
    rw [hsub_iff] at hns1 hns2
    rcases lt_trichotomy (I u).lo (I v).lo with hlt | heq | hgt
    · left
      refine ⟨hlt, hx3.trans hx2, ?_⟩
      by_contra hle; push Not at hle
      exact hns2 ⟨hlt.le, hle⟩
    · exfalso
      rcases le_total (I u).hi (I v).hi with hle | hle
      · exact hns1 ⟨heq.ge, hle⟩
      · exact hns2 ⟨heq.le, hle⟩
    · right
      refine ⟨hgt, hx1.trans hx4, ?_⟩
      by_contra hle; push Not at hle
      exact hns1 ⟨hgt.le, hle⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨fun h ↦ by subst h; exact lt_irrefl _ h1,
        ⟨(I v).lo, ⟨h1.le, h2⟩, ⟨le_rfl, (I v).lo_le_hi⟩⟩, ?_, ?_⟩
      · rw [hsub_iff]; intro h; linarith
      · rw [hsub_iff]; intro h; linarith
    · refine ⟨fun h ↦ by subst h; exact lt_irrefl _ h1,
        ⟨(I u).lo, ⟨le_rfl, (I u).lo_le_hi⟩, ⟨h1.le, h2⟩⟩, ?_, ?_⟩
      · rw [hsub_iff]; intro h; linarith
      · rw [hsub_iff]; intro h; linarith

end IntervalCircleDefs


/-! ### 3. Median-Endpoint Divide-and-Conquer for Interval and Circle Graphs -/

section MedianDivideAndConquer

/-- Strict endpoint event `(coord, isRight, idx)` separating all `2 * n` endpoints strictly
without perturbing coordinates: left endpoints `(lo u, false, u)` precede right endpoints
`(hi v, true, v)` whenever `lo u ≤ hi v`. -/
private structure Endpt (n : ℕ) where
  coord : ℝ
  isRight : Bool
  idx : Fin n

private def endptLe {n : ℕ} (a b : Endpt n) : Prop :=
  a.coord < b.coord ∨
  (a.coord = b.coord ∧
    ((a.isRight = false ∧ b.isRight = true) ∨
     (a.isRight = b.isRight ∧ a.idx.1 ≤ b.idx.1)))

private def endptLt {n : ℕ} (a b : Endpt n) : Prop :=
  endptLe a b ∧ a ≠ b

private lemma endptLe_trans {n : ℕ} :
    IsTrans (Endpt n) (endptLe (n := n)) := ⟨fun a b c hab hbc ↦ by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (h1.trans h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · right; refine ⟨h1.trans h3, ?_⟩
    rcases h2 with ⟨ha, hb⟩ | ⟨hab', hai⟩ <;> rcases h4 with ⟨hb', hc⟩ | ⟨hbc', hbi⟩
    · rw [hb] at hb'; cases hb'
    · exact Or.inl ⟨ha, hbc' ▸ hb⟩
    · exact Or.inl ⟨hab'.trans hb', hc⟩
    · exact Or.inr ⟨hab'.trans hbc', hai.trans hbi⟩⟩

private lemma endptLe_antisymm {n : ℕ} : Std.Antisymm (endptLe (n := n)) := ⟨fun {a b} hab hba ↦ by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
  · exact absurd (h1.trans h3) (lt_irrefl _)
  · exact absurd (h3 ▸ h1) (lt_irrefl _)
  · exact absurd (h1 ▸ h3) (lt_irrefl _)
  · rcases h2 with ⟨ha, hb⟩ | ⟨hab', hai⟩ <;> rcases h4 with ⟨hb', ha'⟩ | ⟨hba', hbi⟩
    · rw [hb] at hb'; cases hb'
    · rw [hba', ha] at hb; cases hb
    · rw [hab', hb'] at ha'; cases ha'
    · cases a; cases b; dsimp only at h1 hab' hai hbi
      have hi : _ := Fin.ext (le_antisymm hai hbi)
      subst h1; subst hab'; subst hi; rfl⟩

private lemma endptLe_total {n : ℕ} : Std.Total (endptLe (n := n)) := ⟨fun a b ↦ by
  rcases lt_trichotomy a.coord b.coord with h | h | h
  · exact Or.inl (Or.inl h)
  · cases ha : a.isRight <;> cases hb : b.isRight
    · rcases le_total a.idx.1 b.idx.1 with h' | h'
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨ha.trans hb.symm, h'⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨hb.trans ha.symm, h'⟩⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inl ⟨ha, hb⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl ⟨hb, ha⟩⟩)
    · rcases le_total a.idx.1 b.idx.1 with h' | h'
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨ha.trans hb.symm, h'⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨hb.trans ha.symm, h'⟩⟩)
  · exact Or.inr (Or.inl h)⟩

private def leftEndpt {n : ℕ} (I : Fin n → RealInterval) (u : Fin n) : Endpt n :=
  ⟨(I u).lo, false, u⟩

private def rightEndpt {n : ℕ} (I : Fin n → RealInterval) (u : Fin n) : Endpt n :=
  ⟨(I u).hi, true, u⟩

private lemma leftEndpt_lt_rightEndpt_iff {n : ℕ} (I : Fin n → RealInterval) (u v : Fin n) :
    endptLt (leftEndpt I u) (rightEndpt I v) ↔ (I u).lo ≤ (I v).hi := by
  constructor
  · rintro ⟨h | ⟨h, _⟩, _⟩
    · exact h.le
    · exact h.le
  · intro hle
    refine ⟨?_, fun h ↦ Bool.noConfusion (congrArg Endpt.isRight h)⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Or.inl ⟨rfl, rfl⟩⟩

private lemma endptLt_trans_le {n : ℕ} {a b c : Endpt n} (h1 : endptLt a b) (h2 : endptLe b c) :
    endptLt a c :=
  ⟨endptLe_trans.trans a b c h1.1 h2,
    fun heq ↦ h1.2 (endptLe_antisymm.antisymm a b h1.1 (heq ▸ h2))⟩

private lemma endptLe_trans_lt {n : ℕ} {a b c : Endpt n} (h1 : endptLe a b) (h2 : endptLt b c) :
    endptLt a c :=
  ⟨endptLe_trans.trans a b c h1 h2.1,
    fun heq ↦ h2.2 (endptLe_antisymm.antisymm b c h2.1 (heq ▸ h1))⟩

private lemma not_endptLt_of_le {n : ℕ} {a b : Endpt n} (h : endptLe b a) : ¬ endptLt a b :=
  fun ⟨h1, hne⟩ ↦ hne (endptLe_antisymm.antisymm a b h1 h)

private lemma endptLe_coord {n : ℕ} {a b : Endpt n} (h : endptLe a b) : a.coord ≤ b.coord := by
  rcases h with h1 | ⟨h1, _⟩ <;> linarith

/-- Existence of a median endpoint `p` partitioning any nonempty subset `S ⊆ Fin n` into
`ℒ = {u ∈ S | R u < p}`, `𝒫 = {u ∈ S | L u ≤ p ≤ R u}`, `ℛ = {u ∈ S | p < L u}` with
`|ℒ| ≤ |S| / 2` and `|ℛ| ≤ |S| / 2` (`main.tex:827`). -/
private lemma exists_median_endpt_split {n : ℕ} (I : Fin n → RealInterval) (S : Finset (Fin n))
    (hS : S.Nonempty) :
    ∃ (p : Endpt n) (Lset Pset Rset : Finset (Fin n)),
      (∀ u, u ∈ Lset ↔ u ∈ S ∧ endptLt (rightEndpt I u) p) ∧
      (∀ u, u ∈ Pset ↔ u ∈ S ∧ endptLe (leftEndpt I u) p ∧ endptLe p (rightEndpt I u)) ∧
      (∀ u, u ∈ Rset ↔ u ∈ S ∧ endptLt p (leftEndpt I u)) ∧
      Lset.card ≤ S.card / 2 ∧ Rset.card ≤ S.card / 2 := by
  classical
  have : IsTrans (Endpt n) (endptLe (n := n)) := endptLe_trans
  have : Std.Antisymm (endptLe (n := n)) := endptLe_antisymm
  have : Std.Total (endptLe (n := n)) := endptLe_total
  let E : Finset (Endpt n) := S.image (leftEndpt I) ∪ S.image (rightEndpt I)
  have hE_disj : Disjoint (S.image (leftEndpt I)) (S.image (rightEndpt I)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp h2
    exact Bool.noConfusion (congrArg Endpt.isRight hEq)
  have hE_card : E.card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hE_disj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Endpt.idx h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Endpt.idx h)]
    omega
  let sorted : List (Endpt n) := E.sort endptLe
  have hlen : sorted.length = 2 * S.card := by rw [E.length_sort endptLe, hE_card]
  have hnd : sorted.Nodup := E.sort_nodup endptLe
  have hpw : sorted.Pairwise endptLe := E.pairwise_sort endptLe
  have hmem : ∀ e, e ∈ sorted ↔ e ∈ E := fun e ↦ E.mem_sort endptLe
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hk_lt : S.card < sorted.length := by omega
  let p : Endpt n := sorted[S.card]'hk_lt
  let Lset := S.filter fun u ↦ endptLt (rightEndpt I u) p
  let Pset := S.filter fun u ↦ endptLe (leftEndpt I u) p ∧ endptLe p (rightEndpt I u)
  let Rset := S.filter fun u ↦ endptLt p (leftEndpt I u)
  -- Every `u ∈ Lset` puts BOTH `leftEndpt I u` and `rightEndpt I u` in `sorted.take S.card`.
  have hlt_in_take : ∀ e ∈ E, endptLt e p → e ∈ sorted.take S.card := by
    intro e he hlt
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem e).mpr he)
    have hilt : i < S.card := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
      · exact hlt.2 rfl
      · exact not_endptLt_of_le (List.pairwise_iff_getElem.mp hpw S.card i hk_lt hi hgt) hlt
    have htake : (sorted.take S.card)[i]'(by rw [List.length_take]; omega) = sorted[i]'hi :=
      List.getElem_take
    rw [← htake]
    exact List.getElem_mem _
  have hgt_in_drop : ∀ e ∈ E, endptLt p e → e ∈ sorted.drop (S.card + 1) := by
    intro e he hgt
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem e).mpr he)
    have higt : S.card + 1 ≤ i := by
      by_contra hlt
      have hle : i ≤ S.card := by omega
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact hgt.2 rfl
      · exact not_endptLt_of_le (List.pairwise_iff_getElem.mp hpw i S.card hi hk_lt hlt') hgt
    have hdrop : (sorted.drop (S.card + 1))[i - (S.card + 1)]'(by rw [List.length_drop]; omega) =
        sorted[S.card + 1 + (i - (S.card + 1))]'(by omega) := List.getElem_drop
    have hidx : S.card + 1 + (i - (S.card + 1)) = i := by omega
    have hmem_drop := List.getElem_mem (l := sorted.drop (S.card + 1))
      (n := i - (S.card + 1)) (by rw [List.length_drop]; omega)
    simpa only [hdrop, hidx] using hmem_drop
  have hL_card : 2 * Lset.card ≤ S.card := by
    have hsub : Lset.image (leftEndpt I) ∪ Lset.image (rightEndpt I) ⊆
        (sorted.take S.card).toFinset := by
      intro e he
      rw [List.mem_toFinset]
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨huS, hru⟩ := Finset.mem_filter.mp hu
        have hlu_lt : endptLt (leftEndpt I u) p :=
          endptLt_trans_le ((leftEndpt_lt_rightEndpt_iff I u u).mpr (I u).lo_le_hi) hru.1
        exact hlt_in_take _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ huS)) hlu_lt
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨huS, hru⟩ := Finset.mem_filter.mp hu
        exact hlt_in_take _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ huS)) hru
    have hcard_lhs : (Lset.image (leftEndpt I) ∪ Lset.image (rightEndpt I)).card =
      2 * Lset.card := by
      have hd : Disjoint (Lset.image (leftEndpt I)) (Lset.image (rightEndpt I)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp h2
        exact Bool.noConfusion (congrArg Endpt.isRight hEq)
      rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Endpt.idx h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Endpt.idx h)]
      omega
    have hcard_rhs : (sorted.take S.card).toFinset.card ≤ S.card :=
      (List.toFinset_card_le _).trans (by rw [List.length_take, hlen]; omega)
    exact hcard_lhs ▸ (Finset.card_le_card hsub).trans hcard_rhs
  have hR_card : 2 * Rset.card ≤ S.card := by
    have hsub : Rset.image (leftEndpt I) ∪ Rset.image (rightEndpt I) ⊆
        (sorted.drop (S.card + 1)).toFinset := by
      intro e he
      rw [List.mem_toFinset]
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨huS, hlu⟩ := Finset.mem_filter.mp hu
        exact hgt_in_drop _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ huS)) hlu
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨huS, hlu⟩ := Finset.mem_filter.mp hu
        have hru_gt : endptLt p (rightEndpt I u) :=
          endptLe_trans_lt hlu.1 ((leftEndpt_lt_rightEndpt_iff I u u).mpr (I u).lo_le_hi)
        exact hgt_in_drop _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ huS)) hru_gt
    have hcard_lhs : (Rset.image (leftEndpt I) ∪ Rset.image (rightEndpt I)).card =
      2 * Rset.card := by
      have hd : Disjoint (Rset.image (leftEndpt I)) (Rset.image (rightEndpt I)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp h2
        exact Bool.noConfusion (congrArg Endpt.isRight hEq)
      rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Endpt.idx h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Endpt.idx h)]
      omega
    have hcard_rhs : (sorted.drop (S.card + 1)).toFinset.card ≤ S.card :=
      (List.toFinset_card_le _).trans (by rw [List.length_drop, hlen]; omega)
    exact hcard_lhs ▸ (Finset.card_le_card hsub).trans hcard_rhs
  exact ⟨p, Lset, Pset, Rset,
    fun u ↦ Finset.mem_filter, fun u ↦ Finset.mem_filter, fun u ↦ Finset.mem_filter,
    by omega, by omega⟩

/-- Induced subgraph of `G : SimpleGraph (Fin n)` on a subset `S ⊆ Fin n` (with all outside edges
deleted). -/
private def restrictGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G.loopless.irrefl _ h⟩

/-- Exact `Nat.clog 2` biclique decomposition bound for `intervalGraph I` restricted to any subset
`S ⊆ Fin n`: size `≤ 3 * |S| * (⌈log₂ |S|⌉ + 1) ^ 2`. -/
private lemma exists_bicliqueDecomp_intervalGraph_on {n : ℕ} (I : Fin n → RealInterval) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m →
      ∃ ℬ : List (Biclique (restrictGraph (intervalGraph I) S)),
        IsBicliqueDecomposition ℬ ∧
          bicliqueCoverSize ℬ ≤ 3 * S.card * (Nat.clog 2 S.card + 1) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm
    by_cases hS2 : S.card < 2
    · refine ⟨[], (isBicliqueDecomposition_iff _).mpr fun u v ⟨hu, hv, huv⟩ ↦ ?_, by simp⟩
      have hcard2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv.ne⟩
      omega
    · have hge2 : 2 ≤ S.card := by omega
      obtain ⟨p, Lset, Pset, Rset, hLmem, hPmem, hRmem, hLc, hRc⟩ :=
        exists_median_endpt_split I S (Finset.card_pos.mp (by omega))
      have hLsub : Lset ⊆ S := fun u hu ↦ ((hLmem u).mp hu).1
      have hPsub : Pset ⊆ S := fun u hu ↦ ((hPmem u).mp hu).1
      have hRsub : Rset ⊆ S := fun u hu ↦ ((hRmem u).mp hu).1
      have hdisj_LP : Disjoint Lset Pset := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact not_endptLt_of_le ((hPmem u).mp h2).2.2 ((hLmem u).mp h1).2
      have hdisj_PR : Disjoint Pset Rset := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact not_endptLt_of_le ((hPmem u).mp h1).2.1 ((hRmem u).mp h2).2
      have hdisj_LR : Disjoint Lset Rset := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have hlt := endptLt_trans_le ((hLmem u).mp h1).2 ((hRmem u).mp h2).2.1
        exact not_endptLt_of_le ((leftEndpt_lt_rightEndpt_iff I u u).mpr (I u).lo_le_hi).1 hlt
      have hsum_card : Lset.card + Pset.card + Rset.card = S.card := by
        have h1 : Disjoint (Lset ∪ Pset) Rset :=
          Finset.disjoint_union_left.mpr ⟨hdisj_LR, hdisj_PR⟩
        rw [← Finset.card_union_of_disjoint hdisj_LP, ← Finset.card_union_of_disjoint h1]
        congr 1; ext u
        simp only [Finset.mem_union, hLmem, hPmem, hRmem]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro huS
          by_cases hr : endptLt (rightEndpt I u) p
          · exact Or.inl (Or.inl ⟨huS, hr⟩)
          · by_cases hl : endptLt p (leftEndpt I u)
            · exact Or.inr ⟨huS, hl⟩
            · have hp1 : endptLe (leftEndpt I u) p := by
                rcases endptLe_total.total (leftEndpt I u) p with h | h
                · exact h
                · by_cases heq : p = leftEndpt I u
                  · rw [heq]; exact (endptLe_total.total _ _).elim id id
                  · exact absurd ⟨h, heq⟩ hl
              have hp2 : endptLe p (rightEndpt I u) := by
                rcases endptLe_total.total p (rightEndpt I u) with h | h
                · exact h
                · by_cases heq : rightEndpt I u = p
                  · rw [heq]; exact (endptLe_total.total p p).elim id id
                  · exact absurd ⟨h, heq⟩ hr
              exact Or.inl (Or.inr ⟨huS, hp1, hp2⟩)
      -- Partition edges of `restrictGraph (intervalGraph I) S` into 5 edge-disjoint pieces:
      -- `H_P` (clique on `Pset`), `H_PL` (1D bip), `H_PR` (1D bip), `H_L` (rec), `H_R` (rec).
      let G := restrictGraph (intervalGraph I) S
      let H_P := cliqueOn Pset
      let H_PL := disjBipGraph Pset Lset hdisj_LP.symm
        fun u v ↦ cmp1D false (I u).lo (I v).hi
      let H_PR := disjBipGraph Pset Rset hdisj_PR
        fun u v ↦ cmp1D false (I v).lo (I u).hi
      let H_L := restrictGraph (intervalGraph I) Lset
      let H_R := restrictGraph (intervalGraph I) Rset
      have hP_le : H_P ≤ G := fun u v ⟨hu, hv, hne⟩ ↦
        ⟨hPsub hu, hPsub hv, (intervalGraph_adj_iff I u v).mpr
          ⟨hne,
            (endptLe_coord ((hPmem u).mp hu).2.1).trans (endptLe_coord ((hPmem v).mp hv).2.2),
            (endptLe_coord ((hPmem v).mp hv).2.1).trans (endptLe_coord ((hPmem u).mp hu).2.2)⟩⟩
      have hPL_le : H_PL ≤ G := fun u v h ↦ by
        rcases h with ⟨hu, hv, hle⟩ | ⟨hu, hv, hle⟩
        · have hne : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj_LP (heq ▸ hv) hu
          have h2 : (I v).lo ≤ (I u).hi :=
            ((I v).lo_le_hi.trans (endptLe_coord ((hLmem v).mp hv).2.1)).trans
              (endptLe_coord ((hPmem u).mp hu).2.2)
          exact ⟨hPsub hu, hLsub hv, (intervalGraph_adj_iff I u v).mpr ⟨hne, hle, h2⟩⟩
        · have hne : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj_LP hu (heq ▸ hv)
          have h2 : (I u).lo ≤ (I v).hi :=
            ((I u).lo_le_hi.trans (endptLe_coord ((hLmem u).mp hu).2.1)).trans
              (endptLe_coord ((hPmem v).mp hv).2.2)
          exact ⟨hLsub hu, hPsub hv, (intervalGraph_adj_iff I u v).mpr ⟨hne, h2, hle⟩⟩
      have hPR_le : H_PR ≤ G := fun u v h ↦ by
        rcases h with ⟨hu, hv, hle⟩ | ⟨hu, hv, hle⟩
        · have hne : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj_PR hu (heq ▸ hv)
          have h1 : (I u).lo ≤ (I v).hi :=
            ((endptLe_coord ((hPmem u).mp hu).2.1).trans
              (endptLe_coord ((hRmem v).mp hv).2.1)).trans (I v).lo_le_hi
          exact ⟨hPsub hu, hRsub hv, (intervalGraph_adj_iff I u v).mpr ⟨hne, h1, hle⟩⟩
        · have hne : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj_PR hv (heq ▸ hu)
          have h1 : (I v).lo ≤ (I u).hi :=
            ((endptLe_coord ((hPmem v).mp hv).2.1).trans
              (endptLe_coord ((hRmem u).mp hu).2.1)).trans (I u).lo_le_hi
          exact ⟨hRsub hu, hPsub hv, (intervalGraph_adj_iff I u v).mpr ⟨hne, hle, h1⟩⟩
      have hL_le : H_L ≤ G := fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨hLsub h1, hLsub h2, h3⟩
      have hR_le : H_R ≤ G := fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨hRsub h1, hRsub h2, h3⟩
      -- Note: no edges exist between `Lset` and `Rset`.
      have hno_LR : ∀ u ∈ Lset, ∀ v ∈ Rset, ¬ (intervalGraph I).Adj u v := fun u hu v hv hadj ↦ by
        have hle := ((intervalGraph_adj_iff I u v).mp hadj).2.2
        have hlt := (leftEndpt_lt_rightEndpt_iff I v u).mpr hle
        have hcontra := endptLt_trans_le ((hLmem u).mp hu).2 ((hRmem v).mp hv).2.1
        exact not_endptLt_of_le hcontra.1 hlt
      let Hcross := H_PL ⊔ H_PR
      let Htop := H_P ⊔ Hcross
      let Hrec := H_L ⊔ H_R
      have hPL_PR_disj : ∀ u v, ¬ (H_PL.Adj u v ∧ H_PR.Adj u v) := fun _ _ ⟨h1, h2⟩ ↦ by
        rcases h1 with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rcases h2 with ⟨c, d, _⟩ | ⟨c, d, _⟩
        · exact Finset.disjoint_left.mp hdisj_LR b d
        · exact Finset.disjoint_left.mp hdisj_PR a c
        · exact Finset.disjoint_left.mp hdisj_LP a c
        · exact Finset.disjoint_left.mp hdisj_LR a c
      have hP_cr_disj : ∀ u v, ¬ (H_P.Adj u v ∧ Hcross.Adj u v) := fun _ _ ⟨hp, hc⟩ ↦ by
        rcases hc with h1 | h2
        · rcases h1 with ⟨_, b, _⟩ | ⟨a, _, _⟩
          · exact Finset.disjoint_left.mp hdisj_LP b hp.2.1
          · exact Finset.disjoint_left.mp hdisj_LP a hp.1
        · rcases h2 with ⟨_, b, _⟩ | ⟨a, _, _⟩
          · exact Finset.disjoint_left.mp hdisj_PR hp.2.1 b
          · exact Finset.disjoint_left.mp hdisj_PR hp.1 a
      have hLR_disj : ∀ u v, ¬ (H_L.Adj u v ∧ H_R.Adj u v) := fun _ _ ⟨h1, h2⟩ ↦
        Finset.disjoint_left.mp hdisj_LR h1.1 h2.1
      have htop_rec_disj : ∀ u v, ¬ (Htop.Adj u v ∧ Hrec.Adj u v) := fun _ _ ⟨ht, hr⟩ ↦ by
        rcases hr with hl | hr'
        · rcases ht with hp | (hpl | hpr)
          · exact Finset.disjoint_left.mp hdisj_LP hl.1 hp.1
          · rcases hpl with ⟨a, _, _⟩ | ⟨_, b, _⟩
            · exact Finset.disjoint_left.mp hdisj_LP hl.1 a
            · exact Finset.disjoint_left.mp hdisj_LP hl.2.1 b
          · rcases hpr with ⟨a, _, _⟩ | ⟨_, b, _⟩
            · exact Finset.disjoint_left.mp hdisj_LP hl.1 a
            · exact Finset.disjoint_left.mp hdisj_LP hl.2.1 b
        · rcases ht with hp | (hpl | hpr)
          · exact Finset.disjoint_left.mp hdisj_PR hp.1 hr'.1
          · rcases hpl with ⟨a, _, _⟩ | ⟨_, b, _⟩
            · exact Finset.disjoint_left.mp hdisj_PR a hr'.1
            · exact Finset.disjoint_left.mp hdisj_PR b hr'.2.1
          · rcases hpr with ⟨a, _, _⟩ | ⟨_, b, _⟩
            · exact Finset.disjoint_left.mp hdisj_PR a hr'.1
            · exact Finset.disjoint_left.mp hdisj_PR b hr'.2.1
      have hmem_trich : ∀ u ∈ S, u ∈ Lset ∨ u ∈ Pset ∨ u ∈ Rset := fun u huS ↦ by
        by_cases hr : endptLt (rightEndpt I u) p
        · exact Or.inl ((hLmem u).mpr ⟨huS, hr⟩)
        · by_cases hl : endptLt p (leftEndpt I u)
          · exact Or.inr (Or.inr ((hRmem u).mpr ⟨huS, hl⟩))
          · refine Or.inr (Or.inl ((hPmem u).mpr ⟨huS, ?_, ?_⟩))
            · rcases endptLe_total.total (leftEndpt I u) p with h | h
              · exact h
              · by_cases heq : p = leftEndpt I u
                · rw [heq]; exact (endptLe_total.total _ _).elim id id
                · exact absurd ⟨h, heq⟩ hl
            · rcases endptLe_total.total p (rightEndpt I u) with h | h
              · exact h
              · by_cases heq : rightEndpt I u = p
                · rw [heq]; exact (endptLe_total.total _ _).elim id id
                · exact absurd ⟨h, heq⟩ hr
      have hcov : ∀ u v, G.Adj u v → Htop.Adj u v ∨ Hrec.Adj u v := fun u v ⟨hu, hv, huv⟩ ↦ by
        have h12 := (intervalGraph_adj_iff I u v).mp huv
        rcases hmem_trich u hu with huL | huP | huR <;>
        rcases hmem_trich v hv with hvL | hvP | hvR
        · exact Or.inr (Or.inl ⟨huL, hvL, huv⟩)
        · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨huL, hvP, h12.2.2⟩)))
        · exact absurd huv (hno_LR u huL v hvR)
        · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨huP, hvL, h12.2.1⟩)))
        · exact Or.inl (Or.inl ⟨huP, hvP, h12.1⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨huP, hvR, h12.2.2⟩)))
        · exact absurd huv.symm (hno_LR v hvL u huR)
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨huR, hvP, h12.2.1⟩)))
        · exact Or.inr (Or.inr ⟨huR, hvR, huv⟩)
      -- Assemble bounds.
      have hDP := exists_bicliqueDecomp_clique Pset.card Pset le_rfl
      have hDPL := exists_bicliqueDecomp_bip1D false (fun u ↦ (I u).lo) (fun v ↦ (I v).hi)
        Pset.card Pset Lset hdisj_LP.symm le_rfl
      have hDPR := exists_bicliqueDecomp_bip1D false (fun u ↦ -(I u).hi) (fun v ↦ -(I v).lo)
        Pset.card Pset Rset hdisj_PR le_rfl
      -- Wait: `H_PR` has `(I v).lo ≤ (I u).hi`, which is `-(I u).hi ≤ -(I v).lo`!
      have hDPR' : ∃ ℬ : List (Biclique H_PR),
          IsBicliqueDecomposition ℬ ∧
            bicliqueCoverSize ℬ ≤ (Pset.card + Rset.card) * (Nat.clog 2 Pset.card + 1) := by
        have hEq : disjBipGraph Pset Rset hdisj_PR (fun u v ↦ cmp1D false (-(I u).hi) (-(I v).lo)) =
            H_PR := by
          ext u v
          rw [disjBipGraph_adj_iff, disjBipGraph_adj_iff]
          simp only [cmp1D_false_iff, neg_le_neg_iff]
        rw [← hEq]
        exact hDPR
      have hDcross := exists_bicliqueDecomp_union_disjoint (G := Hcross) le_sup_left le_sup_right
        (fun _ _ h ↦ h) hPL_PR_disj hDPL hDPR'
      have hDtop := exists_bicliqueDecomp_union_disjoint (G := Htop) le_sup_left le_sup_right
        (fun _ _ h ↦ h) hP_cr_disj hDP hDcross
      have hDL := ih Lset.card (by omega) Lset le_rfl
      have hDR := ih Rset.card (by omega) Rset le_rfl
      have hDrec := exists_bicliqueDecomp_union_disjoint (G := Hrec) le_sup_left le_sup_right
        (fun _ _ h ↦ h) hLR_disj hDL hDR
      obtain ⟨ℬ, hdec, hsize⟩ := exists_bicliqueDecomp_union_disjoint (G := G)
        (sup_le hP_le (sup_le hPL_le hPR_le)) (sup_le hL_le hR_le) hcov htop_rec_disj hDtop hDrec
      refine ⟨ℬ, hdec, hsize.trans ?_⟩
      have hcL : Nat.clog 2 Lset.card + 1 ≤ Nat.clog 2 S.card :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 hLc) 1).trans (clog_div_two_add_one_le hge2)
      have hcR : Nat.clog 2 Rset.card + 1 ≤ Nat.clog 2 S.card :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 hRc) 1).trans (clog_div_two_add_one_le hge2)
      have hcP : Nat.clog 2 Pset.card ≤ Nat.clog 2 S.card :=
        Nat.clog_mono_right 2 (Finset.card_le_card hPsub)
      have htop_bd :
          Pset.card * Nat.clog 2 Pset.card +
          ((Pset.card + Lset.card) * (Nat.clog 2 Pset.card + 1) +
           (Pset.card + Rset.card) * (Nat.clog 2 Pset.card + 1)) ≤
          3 * S.card * (Nat.clog 2 S.card + 1) := by
        have h1 : Pset.card * Nat.clog 2 Pset.card ≤ S.card * (Nat.clog 2 S.card + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (Pset.card + Lset.card) * (Nat.clog 2 Pset.card + 1) ≤
            S.card * (Nat.clog 2 S.card + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3 : (Pset.card + Rset.card) * (Nat.clog 2 Pset.card + 1) ≤
            S.card * (Nat.clog 2 S.card + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3m : S.card * (Nat.clog 2 S.card + 1) +
            (S.card * (Nat.clog 2 S.card + 1) + S.card * (Nat.clog 2 S.card + 1)) =
            3 * S.card * (Nat.clog 2 S.card + 1) := by ring
        omega
      have hrec_bd :
          3 * Lset.card * (Nat.clog 2 Lset.card + 1) ^ 2 +
          3 * Rset.card * (Nat.clog 2 Rset.card + 1) ^ 2 ≤
          3 * S.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) := by
        have hsqL : (Nat.clog 2 Lset.card + 1) ^ 2 ≤ Nat.clog 2 S.card * (Nat.clog 2 S.card + 1) :=
          by nlinarith
        have hsqR : (Nat.clog 2 Rset.card + 1) ^ 2 ≤ Nat.clog 2 S.card * (Nat.clog 2 S.card + 1) :=
          by nlinarith
        have h1 := Nat.mul_le_mul_left (3 * Lset.card) hsqL
        have h2 := Nat.mul_le_mul_left (3 * Rset.card) hsqR
        calc 3 * Lset.card * (Nat.clog 2 Lset.card + 1) ^ 2 +
              3 * Rset.card * (Nat.clog 2 Rset.card + 1) ^ 2
            ≤ 3 * Lset.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) +
              3 * Rset.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) := by omega
          _ = 3 * (Lset.card + Rset.card) * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) := by ring
          _ ≤ 3 * S.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by omega))
      calc _ ≤ 3 * S.card * (Nat.clog 2 S.card + 1) +
            3 * S.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) := by omega
        _ = 3 * S.card * (Nat.clog 2 S.card + 1) ^ 2 := by ring

/-- Exact `Nat.clog 2` biclique decomposition bound for `circleGraph I` restricted to any subset
`S ⊆ Fin n`: size `≤ 6 * |S| * (⌈log₂ |S|⌉ + 1) ^ 3`. -/
private lemma exists_bicliqueDecomp_circleGraph_on {n : ℕ} (I : Fin n → RealInterval) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m →
      ∃ ℬ : List (Biclique (restrictGraph (circleGraph I) S)),
        IsBicliqueDecomposition ℬ ∧
          bicliqueCoverSize ℬ ≤ 6 * S.card * (Nat.clog 2 S.card + 1) ^ 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    classical
    intro S hSm
    by_cases hS2 : S.card < 2
    · refine ⟨[], (isBicliqueDecomposition_iff _).mpr fun u v ⟨hu, hv, huv⟩ ↦ ?_, by simp⟩
      have hcard2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv.ne⟩
      omega
    · have hge2 : 2 ≤ S.card := by omega
      obtain ⟨p, Lset, Pset, Rset, hLmem, hPmem, hRmem, hLc, hRc⟩ :=
        exists_median_endpt_split I S (Finset.card_pos.mp (by omega))
      have hLsub : Lset ⊆ S := fun u hu ↦ ((hLmem u).mp hu).1
      have hPsub : Pset ⊆ S := fun u hu ↦ ((hPmem u).mp hu).1
      have hRsub : Rset ⊆ S := fun u hu ↦ ((hRmem u).mp hu).1
      have hdisj_LP : Disjoint Lset Pset := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact not_endptLt_of_le ((hPmem u).mp h2).2.2 ((hLmem u).mp h1).2
      have hdisj_PR : Disjoint Pset Rset := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact not_endptLt_of_le ((hPmem u).mp h1).2.1 ((hRmem u).mp h2).2
      have hdisj_LR : Disjoint Lset Rset := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have hlt := endptLt_trans_le ((hLmem u).mp h1).2 ((hRmem u).mp h2).2.1
        exact not_endptLt_of_le ((leftEndpt_lt_rightEndpt_iff I u u).mpr (I u).lo_le_hi).1 hlt
      have hmem_trich : ∀ u ∈ S, u ∈ Lset ∨ u ∈ Pset ∨ u ∈ Rset := fun u huS ↦ by
        by_cases hr : endptLt (rightEndpt I u) p
        · exact Or.inl ((hLmem u).mpr ⟨huS, hr⟩)
        · by_cases hl : endptLt p (leftEndpt I u)
          · exact Or.inr (Or.inr ((hRmem u).mpr ⟨huS, hl⟩))
          · refine Or.inr (Or.inl ((hPmem u).mpr ⟨huS, ?_, ?_⟩))
            · rcases endptLe_total.total (leftEndpt I u) p with h | h
              · exact h
              · by_cases heq : p = leftEndpt I u
                · rw [heq]; exact (endptLe_total.total _ _).elim id id
                · exact absurd ⟨h, heq⟩ hl
            · rcases endptLe_total.total p (rightEndpt I u) with h | h
              · exact h
              · by_cases heq : rightEndpt I u = p
                · rw [heq]; exact (endptLe_total.total _ _).elim id id
                · exact absurd ⟨h, heq⟩ hr
      have hsum_card : Lset.card + Pset.card + Rset.card = S.card := by
        have h1 : Disjoint (Lset ∪ Pset) Rset :=
          Finset.disjoint_union_left.mpr ⟨hdisj_LR, hdisj_PR⟩
        rw [← Finset.card_union_of_disjoint hdisj_LP, ← Finset.card_union_of_disjoint h1]
        congr 1; ext u
        simp only [Finset.mem_union]
        constructor
        · rintro ((h | h) | h)
          · exact hLsub h
          · exact hPsub h
          · exact hRsub h
        · intro hu
          rcases hmem_trich u hu with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      -- Refine `Lset` and `Rset` by equality with `p.coord` so every crossing is pure 2D!
      let L_lt := Lset.filter fun v ↦ (I v).hi < p.coord
      let L_eq := Lset.filter fun v ↦ (I v).hi = p.coord
      let P_hiGt := Pset.filter fun u ↦ p.coord < (I u).hi
      let R_gt := Rset.filter fun v ↦ p.coord < (I v).lo
      let R_eq := Rset.filter fun v ↦ (I v).lo = p.coord
      let P_loLt := Pset.filter fun u ↦ (I u).lo < p.coord
      have hLlt_sub : L_lt ⊆ Lset := Finset.filter_subset _ _
      have hLeq_sub : L_eq ⊆ Lset := Finset.filter_subset _ _
      have hPhi_sub : P_hiGt ⊆ Pset := Finset.filter_subset _ _
      have hRgt_sub : R_gt ⊆ Rset := Finset.filter_subset _ _
      have hReq_sub : R_eq ⊆ Rset := Finset.filter_subset _ _
      have hPlo_sub : P_loLt ⊆ Pset := Finset.filter_subset _ _
      have hD_PL1 : Disjoint Pset L_lt := hdisj_LP.symm.mono_right hLlt_sub
      have hD_PL2 : Disjoint P_hiGt L_eq := hdisj_LP.symm.mono hPhi_sub hLeq_sub
      have hD_PR1 : Disjoint Pset R_gt := hdisj_PR.mono_right hRgt_sub
      have hD_PR2 : Disjoint P_loLt R_eq := hdisj_PR.mono hPlo_sub hReq_sub
      -- Define the 7 edge-disjoint subgraphs covering `G := restrictGraph (circleGraph I) S`.
      let G := restrictGraph (circleGraph I) S
      let H_P := perm2DGraph Pset (fun u ↦ (I u).lo) (fun u ↦ (I u).hi)
      -- Between `u ∈ Pset` and `v ∈ Lset`: `v` overlaps `u` iff
      -- `(I v).lo < (I u).lo ∧ (I u).lo ≤ (I v).hi ∧ (I v).hi < (I u).hi`.
      -- Rewrite as `-(I u).lo < -(I v).lo ∧ (I u).lo ≤ (I v).hi` (pure 2D!).
      let H_PL1 := disjBipGraph Pset L_lt hD_PL1
        fun u v ↦ cmp1D true (-(I u).lo) (-(I v).lo) ∧ cmp1D false (I u).lo (I v).hi
      let H_PL2 := disjBipGraph P_hiGt L_eq hD_PL2
        fun u v ↦ cmp1D true (-(I u).lo) (-(I v).lo) ∧ cmp1D false (I u).lo (I v).hi
      -- Between `u ∈ Pset` and `v ∈ Rset`: `u` overlaps `v` iff
      -- `(I u).lo < (I v).lo ∧ (I v).lo ≤ (I u).hi ∧ (I u).hi < (I v).hi`.
      -- Rewrite as `-(I u).hi ≤ -(I v).lo ∧ (I u).hi < (I v).hi` (pure 2D!).
      let H_PR1 := disjBipGraph Pset R_gt hD_PR1
        fun u v ↦ cmp1D false (-(I u).hi) (-(I v).lo) ∧ cmp1D true (I u).hi (I v).hi
      let H_PR2 := disjBipGraph P_loLt R_eq hD_PR2
        fun u v ↦ cmp1D false (-(I u).hi) (-(I v).lo) ∧ cmp1D true (I u).hi (I v).hi
      let H_L := restrictGraph (circleGraph I) Lset
      let H_R := restrictGraph (circleGraph I) Rset
      have hP_le : H_P ≤ G := fun u v ⟨hu, hv, hxy⟩ ↦ by
        refine ⟨hPsub hu, hPsub hv, (circleGraph_adj_iff I u v).mpr ?_⟩
        have hu1 := endptLe_coord ((hPmem u).mp hu).2.1
        have hu2 := endptLe_coord ((hPmem u).mp hu).2.2
        have hv1 := endptLe_coord ((hPmem v).mp hv).2.1
        have hv2 := endptLe_coord ((hPmem v).mp hv).2.2
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, hv1.trans hu2, h2⟩
        · exact Or.inr ⟨h1, hu1.trans hv2, h2⟩
      have hPL1_le : H_PL1 ≤ G := fun u v h ↦ by
        rcases h with ⟨hu, hv, h1, h2⟩ | ⟨hu, hv, h1, h2⟩
        · have hvL := hLlt_sub hv
          have hhi : (I v).hi < (I u).hi :=
            lt_of_lt_of_le (Finset.mem_filter.mp hv).2 (endptLe_coord ((hPmem u).mp hu).2.2)
          simp only [cmp1D_true_iff, cmp1D_false_iff, neg_lt_neg_iff] at h1 h2
          exact ⟨hPsub hu, hLsub hvL, (circleGraph_adj_iff I u v).mpr (Or.inr ⟨h1, h2, hhi⟩)⟩
        · have huL := hLlt_sub hu
          have hhi : (I u).hi < (I v).hi :=
            lt_of_lt_of_le (Finset.mem_filter.mp hu).2 (endptLe_coord ((hPmem v).mp hv).2.2)
          simp only [cmp1D_true_iff, cmp1D_false_iff, neg_lt_neg_iff] at h1 h2
          exact ⟨hLsub huL, hPsub hv, (circleGraph_adj_iff I u v).mpr (Or.inl ⟨h1, h2, hhi⟩)⟩
      have hPL2_le : H_PL2 ≤ G := fun u v h ↦ by
        rcases h with ⟨hu, hv, h1, h2⟩ | ⟨hu, hv, h1, h2⟩
        · have hhi : (I v).hi < (I u).hi := by
            linarith [(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hu).2]
          simp only [cmp1D_true_iff, cmp1D_false_iff, neg_lt_neg_iff] at h1 h2
          exact ⟨hPsub (hPhi_sub hu), hLsub (hLeq_sub hv),
            (circleGraph_adj_iff I u v).mpr (Or.inr ⟨h1, h2, hhi⟩)⟩
        · have hhi : (I u).hi < (I v).hi := by
            linarith [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
          simp only [cmp1D_true_iff, cmp1D_false_iff, neg_lt_neg_iff] at h1 h2
          exact ⟨hLsub (hLeq_sub hu), hPsub (hPhi_sub hv),
            (circleGraph_adj_iff I u v).mpr (Or.inl ⟨h1, h2, hhi⟩)⟩
      have hPR1_le : H_PR1 ≤ G := fun u v h ↦ by
        rcases h with ⟨hu, hv, h1, h2⟩ | ⟨hu, hv, h1, h2⟩
        · have hlo : (I u).lo < (I v).lo :=
            lt_of_le_of_lt (endptLe_coord ((hPmem u).mp hu).2.1) (Finset.mem_filter.mp hv).2
          simp only [cmp1D_true_iff, cmp1D_false_iff, neg_le_neg_iff] at h1 h2
          exact ⟨hPsub hu, hRsub (hRgt_sub hv),
            (circleGraph_adj_iff I u v).mpr (Or.inl ⟨hlo, h1, h2⟩)⟩
        · have hlo : (I v).lo < (I u).lo :=
            lt_of_le_of_lt (endptLe_coord ((hPmem v).mp hv).2.1) (Finset.mem_filter.mp hu).2
          simp only [cmp1D_true_iff, cmp1D_false_iff, neg_le_neg_iff] at h1 h2
          exact ⟨hRsub (hRgt_sub hu), hPsub hv,
            (circleGraph_adj_iff I u v).mpr (Or.inr ⟨hlo, h1, h2⟩)⟩
      have hPR2_le : H_PR2 ≤ G := fun u v h ↦ by
        rcases h with ⟨hu, hv, h1, h2⟩ | ⟨hu, hv, h1, h2⟩
        · have hlo : (I u).lo < (I v).lo := by
            linarith [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
          simp only [cmp1D_true_iff, cmp1D_false_iff, neg_le_neg_iff] at h1 h2
          exact ⟨hPsub (hPlo_sub hu), hRsub (hReq_sub hv),
            (circleGraph_adj_iff I u v).mpr (Or.inl ⟨hlo, h1, h2⟩)⟩
        · have hlo : (I v).lo < (I u).lo := by
            linarith [(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hu).2]
          simp only [cmp1D_true_iff, cmp1D_false_iff, neg_le_neg_iff] at h1 h2
          exact ⟨hRsub (hReq_sub hu), hPsub (hPlo_sub hv),
            (circleGraph_adj_iff I u v).mpr (Or.inr ⟨hlo, h1, h2⟩)⟩
      have hL_le : H_L ≤ G := fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨hLsub h1, hLsub h2, h3⟩
      have hR_le : H_R ≤ G := fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨hRsub h1, hRsub h2, h3⟩
      -- No circle-graph edges between `Lset` and `Rset`.
      have hno_LR : ∀ u ∈ Lset, ∀ v ∈ Rset, ¬ (circleGraph I).Adj u v := fun u hu v hv hadj ↦ by
        have hlt_lr : endptLt (rightEndpt I u) (leftEndpt I v) :=
          endptLt_trans_le ((hLmem u).mp hu).2 ((hRmem v).mp hv).2.1
        have hbu_lt_av : (I u).hi < (I v).lo := by
          rcases hlt_lr.1 with h | ⟨_, h2⟩
          · exact h
          · rcases h2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        rcases (circleGraph_adj_iff I u v).mp hadj with ⟨_, h2, _⟩ | ⟨h1, h2, _⟩
        · linarith
        · linarith [(I u).lo_le_hi, (I v).lo_le_hi]
      -- Edge-disjointness of the 7 subgraphs.
      let H_PL := H_PL1 ⊔ H_PL2
      let H_PR := H_PR1 ⊔ H_PR2
      let Hcross := H_PL ⊔ H_PR
      let Htop := H_P ⊔ Hcross
      let Hrec := H_L ⊔ H_R
      have hPL12_disj : ∀ u v, ¬ (H_PL1.Adj u v ∧ H_PL2.Adj u v) := fun _ _ ⟨h1, h2⟩ ↦ by
        have hdl : Disjoint L_lt L_eq := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          linarith [(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2]
        rcases h1 with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rcases h2 with ⟨c, d, _⟩ | ⟨c, d, _⟩
        · exact Finset.disjoint_left.mp hdl b d
        · exact Finset.disjoint_left.mp hdisj_LP (hLeq_sub c) a
        · exact Finset.disjoint_left.mp hdisj_LP (hLlt_sub a) (hPhi_sub c)
        · exact Finset.disjoint_left.mp hdl a c
      have hPR12_disj : ∀ u v, ¬ (H_PR1.Adj u v ∧ H_PR2.Adj u v) := fun _ _ ⟨h1, h2⟩ ↦ by
        have hdr : Disjoint R_gt R_eq := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          linarith [(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2]
        rcases h1 with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rcases h2 with ⟨c, d, _⟩ | ⟨c, d, _⟩
        · exact Finset.disjoint_left.mp hdr b d
        · exact Finset.disjoint_left.mp hdisj_PR a (hReq_sub c)
        · exact Finset.disjoint_left.mp hdisj_PR (hPlo_sub c) (hRgt_sub a)
        · exact Finset.disjoint_left.mp hdr a c
      have hPL_mem : ∀ u v, H_PL.Adj u v → (u ∈ Pset ∧ v ∈ Lset) ∨ (u ∈ Lset ∧ v ∈ Pset) := by
        intro u v h
        rcases h with (⟨a, b, _⟩ | ⟨a, b, _⟩) | (⟨a, b, _⟩ | ⟨a, b, _⟩)
        · exact Or.inl ⟨a, hLlt_sub b⟩
        · exact Or.inr ⟨hLlt_sub a, b⟩
        · exact Or.inl ⟨hPhi_sub a, hLeq_sub b⟩
        · exact Or.inr ⟨hLeq_sub a, hPhi_sub b⟩
      have hPR_mem : ∀ u v, H_PR.Adj u v → (u ∈ Pset ∧ v ∈ Rset) ∨ (u ∈ Rset ∧ v ∈ Pset) := by
        intro u v h
        rcases h with (⟨a, b, _⟩ | ⟨a, b, _⟩) | (⟨a, b, _⟩ | ⟨a, b, _⟩)
        · exact Or.inl ⟨a, hRgt_sub b⟩
        · exact Or.inr ⟨hRgt_sub a, b⟩
        · exact Or.inl ⟨hPlo_sub a, hReq_sub b⟩
        · exact Or.inr ⟨hReq_sub a, hPlo_sub b⟩
      have hPL_PR_disj : ∀ u v, ¬ (H_PL.Adj u v ∧ H_PR.Adj u v) := fun u v ⟨h1, h2⟩ ↦ by
        rcases hPL_mem u v h1 with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases hPR_mem u v h2 with ⟨c, d⟩ | ⟨c, d⟩
        · exact Finset.disjoint_left.mp hdisj_LR b d
        · exact Finset.disjoint_left.mp hdisj_PR a c
        · exact Finset.disjoint_left.mp hdisj_LP a c
        · exact Finset.disjoint_left.mp hdisj_LR a c
      have hP_cr_disj : ∀ u v, ¬ (H_P.Adj u v ∧ Hcross.Adj u v) := fun u v ⟨hp, hc⟩ ↦ by
        rcases hc with h1 | h2
        · rcases hPL_mem u v h1 with ⟨_, b⟩ | ⟨a, _⟩
          · exact Finset.disjoint_left.mp hdisj_LP b hp.2.1
          · exact Finset.disjoint_left.mp hdisj_LP a hp.1
        · rcases hPR_mem u v h2 with ⟨_, b⟩ | ⟨a, _⟩
          · exact Finset.disjoint_left.mp hdisj_PR hp.2.1 b
          · exact Finset.disjoint_left.mp hdisj_PR hp.1 a
      have hLR_disj : ∀ u v, ¬ (H_L.Adj u v ∧ H_R.Adj u v) := fun _ _ ⟨h1, h2⟩ ↦
        Finset.disjoint_left.mp hdisj_LR h1.1 h2.1
      have htop_rec_disj : ∀ u v, ¬ (Htop.Adj u v ∧ Hrec.Adj u v) := fun u v ⟨ht, hr⟩ ↦ by
        rcases hr with hl | hr'
        · rcases ht with hp | (hpl | hpr)
          · exact Finset.disjoint_left.mp hdisj_LP hl.1 hp.1
          · rcases hPL_mem u v hpl with ⟨a, _⟩ | ⟨_, b⟩
            · exact Finset.disjoint_left.mp hdisj_LP hl.1 a
            · exact Finset.disjoint_left.mp hdisj_LP hl.2.1 b
          · rcases hPR_mem u v hpr with ⟨a, _⟩ | ⟨_, b⟩
            · exact Finset.disjoint_left.mp hdisj_LP hl.1 a
            · exact Finset.disjoint_left.mp hdisj_LP hl.2.1 b
        · rcases ht with hp | (hpl | hpr)
          · exact Finset.disjoint_left.mp hdisj_PR hp.1 hr'.1
          · rcases hPL_mem u v hpl with ⟨a, _⟩ | ⟨_, b⟩
            · exact Finset.disjoint_left.mp hdisj_PR a hr'.1
            · exact Finset.disjoint_left.mp hdisj_PR b hr'.2.1
          · rcases hPR_mem u v hpr with ⟨a, _⟩ | ⟨_, b⟩
            · exact Finset.disjoint_left.mp hdisj_PR a hr'.1
            · exact Finset.disjoint_left.mp hdisj_PR b hr'.2.1
      -- Helper for covering `Pset × Lset` and `Pset × Rset` edges.
      have hcov_PL : ∀ u ∈ Pset, ∀ v ∈ Lset, (circleGraph I).Adj u v → H_PL.Adj u v := by
        intro u hu v hv huv
        have hv_le : (I v).hi ≤ p.coord := endptLe_coord ((hLmem v).mp hv).2.1
        have hu_ge : p.coord ≤ (I u).hi := endptLe_coord ((hPmem u).mp hu).2.2
        have hcases := (circleGraph_adj_iff I u v).mp huv
        have ⟨h1, h2, h3⟩ : (I v).lo < (I u).lo ∧ (I u).lo ≤ (I v).hi ∧ (I v).hi < (I u).hi := by
          rcases hcases with ⟨_, _, hlt⟩ | h
          · linarith
          · exact h
        rcases lt_or_eq_of_le hv_le with hvlt | hveq
        · exact Or.inl (Or.inl ⟨hu, Finset.mem_filter.mpr ⟨hv, hvlt⟩,
            by simp [cmp1D_true_iff, h1], by simp [cmp1D_false_iff, h2]⟩)
        · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨hu, by linarith⟩,
            Finset.mem_filter.mpr ⟨hv, hveq⟩,
            by simp [cmp1D_true_iff, h1], by simp [cmp1D_false_iff, h2]⟩)
      have hcov_PR : ∀ u ∈ Pset, ∀ v ∈ Rset, (circleGraph I).Adj u v → H_PR.Adj u v := by
        intro u hu v hv huv
        have hv_ge : p.coord ≤ (I v).lo := endptLe_coord ((hRmem v).mp hv).2.1
        have hu_le : (I u).lo ≤ p.coord := endptLe_coord ((hPmem u).mp hu).2.1
        have hcases := (circleGraph_adj_iff I u v).mp huv
        have ⟨h1, h2, h3⟩ : (I u).lo < (I v).lo ∧ (I v).lo ≤ (I u).hi ∧ (I u).hi < (I v).hi := by
          rcases hcases with h | ⟨hlt, _, _⟩
          · exact h
          · linarith
        rcases lt_or_eq_of_le hv_ge with hvgt | hveq
        · exact Or.inl (Or.inl ⟨hu, Finset.mem_filter.mpr ⟨hv, hvgt⟩,
            by simp [cmp1D_false_iff, h2], by simp [cmp1D_true_iff, h3]⟩)
        · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨hu, by linarith⟩,
            Finset.mem_filter.mpr ⟨hv, hveq.symm⟩,
            by simp [cmp1D_false_iff, h2], by simp [cmp1D_true_iff, h3]⟩)
      have hcov : ∀ u v, G.Adj u v → Htop.Adj u v ∨ Hrec.Adj u v := fun u v ⟨hu, hv, huv⟩ ↦ by
        rcases hmem_trich u hu with huL | huP | huR <;>
        rcases hmem_trich v hv with hvL | hvP | hvR
        · exact Or.inr (Or.inl ⟨huL, hvL, huv⟩)
        · exact Or.inl (Or.inr (Or.inl (hcov_PL v hvP u huL huv.symm).symm))
        · exact absurd huv (hno_LR u huL v hvR)
        · exact Or.inl (Or.inr (Or.inl (hcov_PL u huP v hvL huv)))
        · refine Or.inl (Or.inl ⟨huP, hvP, ?_⟩)
          rcases (circleGraph_adj_iff I u v).mp huv with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
          · exact Or.inl ⟨h1, h3⟩
          · exact Or.inr ⟨h1, h3⟩
        · exact Or.inl (Or.inr (Or.inr (hcov_PR u huP v hvR huv)))
        · exact absurd huv.symm (hno_LR v hvL u huR)
        · exact Or.inl (Or.inr (Or.inr (hcov_PR v hvP u huR huv.symm).symm))
        · exact Or.inr (Or.inr ⟨huR, hvR, huv⟩)
      -- Assemble all 7 decompositions!
      have hDP := exists_bicliqueDecomp_perm2D (fun u ↦ (I u).lo) (fun u ↦ (I u).hi)
        Pset.card Pset le_rfl
      have hDPL1 := exists_bicliqueDecomp_bip2D true false
        (fun u ↦ -(I u).lo) (fun v ↦ -(I v).lo) (fun u ↦ (I u).lo) (fun v ↦ (I v).hi)
        Pset.card Pset L_lt hD_PL1 le_rfl
      have hDPL2 := exists_bicliqueDecomp_bip2D true false
        (fun u ↦ -(I u).lo) (fun v ↦ -(I v).lo) (fun u ↦ (I u).lo) (fun v ↦ (I v).hi)
        P_hiGt.card P_hiGt L_eq hD_PL2 le_rfl
      have hDPR1 := exists_bicliqueDecomp_bip2D false true
        (fun u ↦ -(I u).hi) (fun v ↦ -(I v).lo) (fun u ↦ (I u).hi) (fun v ↦ (I v).hi)
        Pset.card Pset R_gt hD_PR1 le_rfl
      have hDPR2 := exists_bicliqueDecomp_bip2D false true
        (fun u ↦ -(I u).hi) (fun v ↦ -(I v).lo) (fun u ↦ (I u).hi) (fun v ↦ (I v).hi)
        P_loLt.card P_loLt R_eq hD_PR2 le_rfl
      have hDPL := exists_bicliqueDecomp_union_disjoint (G := H_PL) le_sup_left le_sup_right
        (fun _ _ h ↦ h) hPL12_disj hDPL1 hDPL2
      have hDPR := exists_bicliqueDecomp_union_disjoint (G := H_PR) le_sup_left le_sup_right
        (fun _ _ h ↦ h) hPR12_disj hDPR1 hDPR2
      have hDcross := exists_bicliqueDecomp_union_disjoint (G := Hcross) le_sup_left le_sup_right
        (fun _ _ h ↦ h) hPL_PR_disj hDPL hDPR
      have hDtop := exists_bicliqueDecomp_union_disjoint (G := Htop) le_sup_left le_sup_right
        (fun _ _ h ↦ h) hP_cr_disj hDP hDcross
      have hDL := ih Lset.card (by omega) Lset le_rfl
      have hDR := ih Rset.card (by omega) Rset le_rfl
      have hDrec := exists_bicliqueDecomp_union_disjoint (G := Hrec) le_sup_left le_sup_right
        (fun _ _ h ↦ h) hLR_disj hDL hDR
      obtain ⟨ℬ, hdec, hsize⟩ := exists_bicliqueDecomp_union_disjoint (G := G)
        (sup_le hP_le (sup_le (sup_le hPL1_le hPL2_le) (sup_le hPR1_le hPR2_le)))
        (sup_le hL_le hR_le) hcov htop_rec_disj hDtop hDrec
      refine ⟨ℬ, hdec, hsize.trans ?_⟩
      have hcL : Nat.clog 2 Lset.card + 1 ≤ Nat.clog 2 S.card :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 hLc) 1).trans (clog_div_two_add_one_le hge2)
      have hcR : Nat.clog 2 Rset.card + 1 ≤ Nat.clog 2 S.card :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 hRc) 1).trans (clog_div_two_add_one_le hge2)
      have hcP : Nat.clog 2 Pset.card ≤ Nat.clog 2 S.card :=
        Nat.clog_mono_right 2 (Finset.card_le_card hPsub)
      have hcPhi : Nat.clog 2 P_hiGt.card ≤ Nat.clog 2 S.card :=
        Nat.clog_mono_right 2 (Finset.card_le_card (hPhi_sub.trans hPsub))
      have hcPlo : Nat.clog 2 P_loLt.card ≤ Nat.clog 2 S.card :=
        Nat.clog_mono_right 2 (Finset.card_le_card (hPlo_sub.trans hPsub))
      have hLlt_c : L_lt.card ≤ Lset.card := Finset.card_le_card hLlt_sub
      have hLeq_c : L_eq.card ≤ Lset.card := Finset.card_le_card hLeq_sub
      have hPhi_c : P_hiGt.card ≤ Pset.card := Finset.card_le_card hPhi_sub
      have hRgt_c : R_gt.card ≤ Rset.card := Finset.card_le_card hRgt_sub
      have hReq_c : R_eq.card ≤ Rset.card := Finset.card_le_card hReq_sub
      have hPlo_c : P_loLt.card ≤ Pset.card := Finset.card_le_card hPlo_sub
      let q := Nat.clog 2 S.card + 1
      have hP_bd : 2 * Pset.card * (Nat.clog 2 Pset.card + 1) ^ 2 ≤ 2 * S.card * q ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      have hPL1_bd : (Pset.card + L_lt.card) * (Nat.clog 2 Pset.card + 1) ^ 2 ≤ S.card * q ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      have hPL2_bd : (P_hiGt.card + L_eq.card) * (Nat.clog 2 P_hiGt.card + 1) ^ 2 ≤
          S.card * q ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      have hPR1_bd : (Pset.card + R_gt.card) * (Nat.clog 2 Pset.card + 1) ^ 2 ≤ S.card * q ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      have hPR2_bd : (P_loLt.card + R_eq.card) * (Nat.clog 2 P_loLt.card + 1) ^ 2 ≤
          S.card * q ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      have hcubeL : (Nat.clog 2 Lset.card + 1) ^ 3 ≤ Nat.clog 2 S.card * q ^ 2 := by
        have h1 : (Nat.clog 2 Lset.card + 1) ^ 3 ≤ (Nat.clog 2 S.card) ^ 3 :=
          Nat.pow_le_pow_left hcL 3
        have h2 : (Nat.clog 2 S.card) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
        calc (Nat.clog 2 Lset.card + 1) ^ 3 ≤ (Nat.clog 2 S.card) ^ 3 := h1
          _ = Nat.clog 2 S.card * (Nat.clog 2 S.card) ^ 2 := by ring
          _ ≤ Nat.clog 2 S.card * q ^ 2 := Nat.mul_le_mul_left _ h2
      have hcubeR : (Nat.clog 2 Rset.card + 1) ^ 3 ≤ Nat.clog 2 S.card * q ^ 2 := by
        have h1 : (Nat.clog 2 Rset.card + 1) ^ 3 ≤ (Nat.clog 2 S.card) ^ 3 :=
          Nat.pow_le_pow_left hcR 3
        have h2 : (Nat.clog 2 S.card) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
        calc (Nat.clog 2 Rset.card + 1) ^ 3 ≤ (Nat.clog 2 S.card) ^ 3 := h1
          _ = Nat.clog 2 S.card * (Nat.clog 2 S.card) ^ 2 := by ring
          _ ≤ Nat.clog 2 S.card * q ^ 2 := Nat.mul_le_mul_left _ h2
      have hrec_bd :
          6 * Lset.card * (Nat.clog 2 Lset.card + 1) ^ 3 +
          6 * Rset.card * (Nat.clog 2 Rset.card + 1) ^ 3 ≤
          6 * S.card * (Nat.clog 2 S.card * q ^ 2) := by
        have hm1 := Nat.mul_le_mul_left (6 * Lset.card) hcubeL
        have hm2 := Nat.mul_le_mul_left (6 * Rset.card) hcubeR
        calc 6 * Lset.card * (Nat.clog 2 Lset.card + 1) ^ 3 +
              6 * Rset.card * (Nat.clog 2 Rset.card + 1) ^ 3
            ≤ 6 * Lset.card * (Nat.clog 2 S.card * q ^ 2) +
              6 * Rset.card * (Nat.clog 2 S.card * q ^ 2) := by omega
          _ = 6 * (Lset.card + Rset.card) * (Nat.clog 2 S.card * q ^ 2) := by ring
          _ ≤ 6 * S.card * (Nat.clog 2 S.card * q ^ 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (by omega))
      have htop_sum :
          2 * S.card * q ^ 2 + (S.card * q ^ 2 + S.card * q ^ 2 + (S.card * q ^ 2 +
            S.card * q ^ 2)) =
          6 * S.card * q ^ 2 := by ring
      have hfinal : 6 * S.card * q ^ 2 + 6 * S.card * (Nat.clog 2 S.card * q ^ 2) =
          6 * S.card * q ^ 3 := by
        dsimp only [q]; ring
      change _ ≤ 6 * S.card * q ^ 3
      omega

end MedianDivideAndConquer

/-! ### 4. Headline Lemma `lem:intervalCircle` (`main.tex:822-841`) -/

section IntervalCircleTheorems

private lemma restrictGraph_univ_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    restrictGraph G Finset.univ = G := by
  ext u v; simp [restrictGraph]

/-- **Lemma `lem:intervalCircle` — interval graphs** (`main.tex:822-825`):
every `n`-vertex interval graph (`n ≥ 2`) has a biclique decomposition of size
`O(n * (log n) ^ 2)`. -/
theorem exists_bicliqueDecomp_intervalGraph :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (I : Fin n → RealInterval),
      ∃ ℬ : List (Biclique (intervalGraph I)),
        IsBicliqueDecomposition ℬ ∧
        (bicliqueCoverSize ℬ : ℝ) ≤ C * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  refine ⟨108, by norm_num, fun {n} hn I ↦ ?_⟩
  have hraw := exists_bicliqueDecomp_intervalGraph_on I n Finset.univ (by simp)
  rw [restrictGraph_univ_eq] at hraw
  obtain ⟨ℬ, hdec, hsize⟩ := hraw
  refine ⟨ℬ, hdec, ?_⟩
  have hcl : (Nat.clog 2 n : ℝ) ≤ 4 * Real.log (n : ℝ) := nat_clog_two_le_four_mul_log hn
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have h1 : (Nat.clog 2 n : ℝ) + 1 ≤ 6 * Real.log (n : ℝ) := by linarith
  have hsize' : (bicliqueCoverSize ℬ : ℝ) ≤ 3 * (n : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ^ 2 := by
    have hfin : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hfin] at hsize
    exact_mod_cast hsize
  calc (bicliqueCoverSize ℬ : ℝ)
      ≤ 3 * (n : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ^ 2 := hsize'
    _ ≤ 3 * (n : ℝ) * (6 * Real.log (n : ℝ)) ^ 2 := by
        have hsq : ((Nat.clog 2 n : ℝ) + 1) ^ 2 ≤ (6 * Real.log (n : ℝ)) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 108 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring

/-- **Lemma `lem:intervalCircle` — circle graphs** (`main.tex:822-825`):
every `n`-vertex circle graph (`n ≥ 2`) has a biclique decomposition of size
`O(n * (log n) ^ 3)`. -/
theorem exists_bicliqueDecomp_circleGraph :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (I : Fin n → RealInterval),
      ∃ ℬ : List (Biclique (circleGraph I)),
        IsBicliqueDecomposition ℬ ∧
        (bicliqueCoverSize ℬ : ℝ) ≤ C * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
  refine ⟨1296, by norm_num, fun {n} hn I ↦ ?_⟩
  have hraw := exists_bicliqueDecomp_circleGraph_on I n Finset.univ (by simp)
  rw [restrictGraph_univ_eq] at hraw
  obtain ⟨ℬ, hdec, hsize⟩ := hraw
  refine ⟨ℬ, hdec, ?_⟩
  have hcl : (Nat.clog 2 n : ℝ) ≤ 4 * Real.log (n : ℝ) := nat_clog_two_le_four_mul_log hn
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have h1 : (Nat.clog 2 n : ℝ) + 1 ≤ 6 * Real.log (n : ℝ) := by linarith
  have hsize' : (bicliqueCoverSize ℬ : ℝ) ≤ 6 * (n : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ^ 3 := by
    have hfin : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hfin] at hsize
    exact_mod_cast hsize
  calc (bicliqueCoverSize ℬ : ℝ)
      ≤ 6 * (n : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ^ 3 := hsize'
    _ ≤ 6 * (n : ℝ) * (6 * Real.log (n : ℝ)) ^ 3 := by
        have hcb : ((Nat.clog 2 n : ℝ) + 1) ^ 3 ≤ (6 * Real.log (n : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
        exact mul_le_mul_of_nonneg_left hcb (by positivity)
    _ = 1296 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by ring

end IntervalCircleTheorems

end

end Papers.arxiv_2606_09785
