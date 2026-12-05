module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Papers.arxiv_2605_14499.GridPlanar
import Papers.arxiv_2605_14499.PlanarSeparator
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exchange Graph for `k`-Restricted Axis-Parallel Instances (Section 5, Lemma `lem:exchange`)

Formalizes Definition `IsKRestricted` (`main.tex:852-857`) and Lemma `lem:exchange`
(`main.tex:887-927`) of Rajiv Raman, Siddhartha Sarkar, and Jatin Yadav, "Hitting Axis-Parallel
Segments with Weighted Points" (`arXiv:2605.14499`), entirely under standard Lean axioms.

## Main definitions

- `HorSeg.intersectsVert`: geometric intersection predicate between a horizontal and vertical
  segment.
- `IsKRestricted`: `k`-restrictedness of an `AxisParallelInstance` (`main.tex:852-857`).
- `exchangeGraph`: consecutive-pair axis-parallel bipartite exchange graph on two disjoint hitting
  sets `R` and `B`.

## Main results

- `exchangeGraph_local_exchange`: local-exchange property (`main.tex:903-907`).
- `exchangeGraph_hereditary_separator`: hereditary `3/4`-balanced separator of size
  `≤ 1512 * √(k + 1) * √|W|` via axis-parallel crossing planarization, grid-minor Wagner planarity
  (`gridGraph_isWagnerPlanar`), and the weighted Lipton–Tarjan planar separator theorem
  (`exists_weighted_planar_separator`) (`main.tex:909-927`).
- `exchange_graph_exists` (Lemma `lem:exchange`): combined local-exchange and hereditary sublinear
  separator theorem.
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators
open SimpleGraph Set

/-! ### 1. `k`-Restricted Axis-Parallel Instances (`main.tex:852-857`) -/

/-- **Definition (`main.tex:852-857`)**: an `AxisParallelInstance` is `k`-restricted if every
horizontal segment intersects vertical segments lying on at most `k` distinct vertical lines, and
every vertical segment intersects horizontal segments lying on at most `k` distinct horizontal
lines. -/
def IsKRestricted (inst : AxisParallelInstance) (k : ℕ) : Prop :=
  (∀ h ∈ inst.horSegs,
    ∃ X : Finset ℝ, X.card ≤ k ∧ ∀ v ∈ inst.vertSegs, h.intersectsVert v → v.x ∈ X) ∧
  (∀ v ∈ inst.vertSegs,
    ∃ Y : Finset ℝ, Y.card ≤ k ∧ ∀ h ∈ inst.horSegs, h.intersectsVert v → h.y ∈ Y)

/-- Characterization of `IsKRestricted`. -/
theorem isKRestricted_iff (inst : AxisParallelInstance) (k : ℕ) :
    IsKRestricted inst k ↔
      (∀ h ∈ inst.horSegs,
        ∃ X : Finset ℝ, X.card ≤ k ∧ ∀ v ∈ inst.vertSegs, h.intersectsVert v → v.x ∈ X) ∧
      (∀ v ∈ inst.vertSegs,
        ∃ Y : Finset ℝ, Y.card ≤ k ∧ ∀ h ∈ inst.horSegs, h.intersectsVert v → h.y ∈ Y) :=
  Iff.rfl

/-! ### 2. Consecutive-Pair Axis-Parallel Exchange Graph (`main.tex:887-908`) -/

/-- Directed horizontal exchange edge `(p, q)` (`p.2 = q.2`, `p.1 < q.1`) between consecutive
opposite-color points of `R ∪ B` contained in some input horizontal segment. -/
def HorExEdge (inst : AxisParallelInstance) (R B : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  ((p ∈ R ∧ q ∈ B) ∨ (p ∈ B ∧ q ∈ R)) ∧
  p.2 = q.2 ∧ p.1 < q.1 ∧
  (∀ w ∈ R ∪ B, w.2 = p.2 → ¬ (p.1 < w.1 ∧ w.1 < q.1)) ∧
  ∃ s ∈ inst.horSegs, s.contains p ∧ s.contains q

/-- Directed vertical exchange edge `(p, q)` (`p.1 = q.1`, `p.2 < q.2`) between consecutive
opposite-color points of `R ∪ B` contained in some input vertical segment. -/
def VertExEdge (inst : AxisParallelInstance) (R B : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  ((p ∈ R ∧ q ∈ B) ∨ (p ∈ B ∧ q ∈ R)) ∧
  p.1 = q.1 ∧ p.2 < q.2 ∧
  (∀ w ∈ R ∪ B, w.1 = p.1 → ¬ (p.2 < w.2 ∧ w.2 < q.2)) ∧
  ∃ s ∈ inst.vertSegs, s.contains p ∧ s.contains q

/-- The undirected bipartite exchange graph `G = (R ∪ B, E)` (`main.tex:894-901`). -/
def exchangeGraph (inst : AxisParallelInstance) (R B : Finset (ℝ × ℝ)) :
    SimpleGraph ↥(R ∪ B) where
  Adj u v :=
    HorExEdge inst R B u.1 v.1 ∨ HorExEdge inst R B v.1 u.1 ∨
    VertExEdge inst R B u.1 v.1 ∨ VertExEdge inst R B v.1 u.1
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h | h | h <;> exact lt_irrefl _ h.2.2.1⟩

/-- `exchangeGraph` is bipartite between `R` and `B`: every edge joins `R` to `B`. -/
theorem exchangeGraph_bipartite (inst : AxisParallelInstance) {R B : Finset (ℝ × ℝ)}
    {u v : ↥(R ∪ B)} (h : (exchangeGraph inst R B).Adj u v) :
    (u.1 ∈ R ∧ v.1 ∈ B) ∨ (u.1 ∈ B ∧ v.1 ∈ R) := by
  rcases h with h | h | h | h
  · exact h.1
  · exact h.1.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
  · exact h.1
  · exact h.1.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)

/-- Helper: in a list colored by `P`, if some element satisfies `P` and another fails `P`,
then two adjacent elements have opposite values of `P`. -/
private lemma exists_adj_opposite_list {α : Type*} (l : List α) (P : α → Prop)
    (h1 : ∃ x ∈ l, P x) (h2 : ∃ x ∈ l, ¬ P x) :
    ∃ i : ℕ, ∃ hi : i + 1 < l.length,
      (P l[i] ∧ ¬ P l[i + 1]) ∨ (¬ P l[i] ∧ P l[i + 1]) := by
  classical
  induction l with
  | nil => obtain ⟨_, hx, _⟩ := h1; simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      obtain ⟨x, hx, hPx⟩ := h1
      obtain ⟨y, hy, hPy⟩ := h2
      simp only [List.mem_singleton] at hx hy
      subst hx; subst hy; exact absurd hPx hPy
    | cons b t' =>
      by_cases hab : (P a ∧ ¬ P b) ∨ (¬ P a ∧ P b)
      · exact ⟨0, by simp, hab⟩
      · have hsame : P a ↔ P b := by tauto
        have h1' : ∃ x ∈ b :: t', P x := by
          obtain ⟨x, hx, hPx⟩ := h1
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨b, List.mem_cons_self, hsame.mp hPx⟩
          · exact ⟨x, hx', hPx⟩
        have h2' : ∃ x ∈ b :: t', ¬ P x := by
          obtain ⟨x, hx, hPx⟩ := h2
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨b, List.mem_cons_self, mt hsame.mpr hPx⟩
          · exact ⟨x, hx', hPx⟩
        obtain ⟨i, hi, hopp⟩ := ih h1' h2'
        exact ⟨i + 1, Nat.succ_lt_succ hi, hopp⟩

/-- Every horizontal segment contains an adjacent `(R, B)` pair in `exchangeGraph`. -/
theorem exchangeGraph_hits_horSeg (inst : AxisParallelInstance) {R B : Finset (ℝ × ℝ)}
    (hdisj : Disjoint R B) (hR : inst.IsHittingSet R) (hB : inst.IsHittingSet B)
    {s : HorSeg} (hs : s ∈ inst.horSegs) :
    ∃ r ∈ R, ∃ b ∈ B, s.contains r ∧ s.contains b ∧
      ∃ (hr : r ∈ R ∪ B) (hb : b ∈ R ∪ B), (exchangeGraph inst R B).Adj ⟨r, hr⟩ ⟨b, hb⟩ := by
  classical
  let U := R ∪ B
  let Xs : Finset ℝ := (U.filter fun p => s.contains p).image Prod.fst
  let L : List ℝ := Xs.sort (· ≤ ·)
  have hmem_L (x : ℝ) : x ∈ L ↔ (x, s.y) ∈ U ∧ s.contains (x, s.y) := by
    simp only [L, Finset.mem_sort, Xs, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hpU, hps⟩, rfl⟩
      have hpeq : (p.1, s.y) = p := Prod.ext rfl hps.1.symm
      rw [hpeq]; exact ⟨hpU, hps⟩
    · rintro ⟨hU, hs'⟩; exact ⟨(x, s.y), ⟨hU, hs'⟩, rfl⟩
  obtain ⟨r₀, hr₀R, hr₀s⟩ := ((AxisParallelInstance.isHittingSet_iff _ _).mp hR).2.1 s hs
  obtain ⟨b₀, hb₀B, hb₀s⟩ := ((AxisParallelInstance.isHittingSet_iff _ _).mp hB).2.1 s hs
  have hr₀_eq : (r₀.1, s.y) = r₀ := Prod.ext rfl hr₀s.1.symm
  have hb₀_eq : (b₀.1, s.y) = b₀ := Prod.ext rfl hb₀s.1.symm
  have h1 : ∃ x ∈ L, (x, s.y) ∈ R :=
    ⟨r₀.1, (hmem_L _).mpr ⟨by rw [hr₀_eq]; exact Finset.mem_union_left B hr₀R,
      by rw [hr₀_eq]; exact hr₀s⟩, by rw [hr₀_eq]; exact hr₀R⟩
  have h2 : ∃ x ∈ L, (x, s.y) ∉ R :=
    ⟨b₀.1, (hmem_L _).mpr ⟨by rw [hb₀_eq]; exact Finset.mem_union_right R hb₀B,
      by rw [hb₀_eq]; exact hb₀s⟩,
      fun h => Finset.disjoint_left.mp hdisj (by rw [← hb₀_eq]; exact h) hb₀B⟩
  obtain ⟨i, hi, hopp⟩ := exists_adj_opposite_list L (fun x => (x, s.y) ∈ R) h1 h2
  let p : ℝ × ℝ := (L[i], s.y)
  let q : ℝ × ℝ := (L[i + 1], s.y)
  have hp_mem := (hmem_L L[i]).mp (List.getElem_mem (Nat.lt_of_succ_lt hi))
  have hq_mem := (hmem_L L[i + 1]).mp (List.getElem_mem hi)
  have hlt : p.1 < q.1 := by
    have hle : L[i] ≤ L[i + 1] := List.pairwise_iff_getElem.mp
      (Finset.pairwise_sort Xs (· ≤ ·)) i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
    have hne : L[i] ≠ L[i + 1] := fun h =>
      Nat.ne_of_lt (Nat.lt_succ_self i)
        ((List.Nodup.getElem_inj_iff (Finset.sort_nodup Xs (· ≤ ·))).mp h)
    exact lt_of_le_of_ne hle hne
  have hconsec : ∀ w ∈ U, w.2 = p.2 → ¬ (p.1 < w.1 ∧ w.1 < q.1) := by
    intro w hwU hwy ⟨h1w, h2w⟩
    have hws : s.contains w := ⟨hwy, le_trans hp_mem.2.2.1 h1w.le, le_trans h2w.le hq_mem.2.2.2⟩
    have hwL : w.1 ∈ L := (hmem_L w.1).mpr
      ⟨by rwa [(Prod.ext rfl hwy.symm : (w.1, s.y) = w)],
       by rwa [(Prod.ext rfl hwy.symm : (w.1, s.y) = w)]⟩
    obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwL
    have hj_gt : i < j := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact lt_irrefl _ (hjw ▸ h1w)
      · have := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Xs (· ≤ ·))
          j i hj (Nat.lt_of_succ_lt hi) hlt'
        linarith [hjw, h1w]
    have hj_lt : j < i + 1 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact lt_irrefl _ (hjw ▸ h2w)
      · have := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Xs (· ≤ ·))
          (i + 1) j hi hj hlt'
        linarith [hjw, h2w]
    omega
  rcases hopp with ⟨hpR, hqnotR⟩ | ⟨hpnotR, hqR⟩
  · have hqB : q ∈ B := (Finset.mem_union.mp hq_mem.1).resolve_left hqnotR
    have hedge : HorExEdge inst R B p q :=
      ⟨Or.inl ⟨hpR, hqB⟩, rfl, hlt, hconsec, s, hs, hp_mem.2, hq_mem.2⟩
    exact ⟨p, hpR, q, hqB, hp_mem.2, hq_mem.2, hp_mem.1, hq_mem.1, Or.inl hedge⟩
  · have hpB : p ∈ B := (Finset.mem_union.mp hp_mem.1).resolve_left hpnotR
    have hedge : HorExEdge inst R B p q :=
      ⟨Or.inr ⟨hpB, hqR⟩, rfl, hlt, hconsec, s, hs, hp_mem.2, hq_mem.2⟩
    exact ⟨q, hqR, p, hpB, hq_mem.2, hp_mem.2, hq_mem.1, hp_mem.1, Or.inr (Or.inl hedge)⟩

/-- Every vertical segment contains an adjacent `(R, B)` pair in `exchangeGraph`. -/
theorem exchangeGraph_hits_vertSeg (inst : AxisParallelInstance) {R B : Finset (ℝ × ℝ)}
    (hdisj : Disjoint R B) (hR : inst.IsHittingSet R) (hB : inst.IsHittingSet B)
    {s : VertSeg} (hs : s ∈ inst.vertSegs) :
    ∃ r ∈ R, ∃ b ∈ B, s.contains r ∧ s.contains b ∧
      ∃ (hr : r ∈ R ∪ B) (hb : b ∈ R ∪ B), (exchangeGraph inst R B).Adj ⟨r, hr⟩ ⟨b, hb⟩ := by
  classical
  let U := R ∪ B
  let Ys : Finset ℝ := (U.filter fun p => s.contains p).image Prod.snd
  let L : List ℝ := Ys.sort (· ≤ ·)
  have hmem_L (y : ℝ) : y ∈ L ↔ (s.x, y) ∈ U ∧ s.contains (s.x, y) := by
    simp only [L, Finset.mem_sort, Ys, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hpU, hps⟩, rfl⟩
      have hpeq : (s.x, p.2) = p := Prod.ext hps.1.symm rfl
      rw [hpeq]; exact ⟨hpU, hps⟩
    · rintro ⟨hU, hs'⟩; exact ⟨(s.x, y), ⟨hU, hs'⟩, rfl⟩
  obtain ⟨r₀, hr₀R, hr₀s⟩ := ((AxisParallelInstance.isHittingSet_iff _ _).mp hR).2.2 s hs
  obtain ⟨b₀, hb₀B, hb₀s⟩ := ((AxisParallelInstance.isHittingSet_iff _ _).mp hB).2.2 s hs
  have hr₀_eq : (s.x, r₀.2) = r₀ := Prod.ext hr₀s.1.symm rfl
  have hb₀_eq : (s.x, b₀.2) = b₀ := Prod.ext hb₀s.1.symm rfl
  have h1 : ∃ y ∈ L, (s.x, y) ∈ R :=
    ⟨r₀.2, (hmem_L _).mpr ⟨by rw [hr₀_eq]; exact Finset.mem_union_left B hr₀R,
      by rw [hr₀_eq]; exact hr₀s⟩, by rw [hr₀_eq]; exact hr₀R⟩
  have h2 : ∃ y ∈ L, (s.x, y) ∉ R :=
    ⟨b₀.2, (hmem_L _).mpr ⟨by rw [hb₀_eq]; exact Finset.mem_union_right R hb₀B,
      by rw [hb₀_eq]; exact hb₀s⟩,
      fun h => Finset.disjoint_left.mp hdisj (by rw [← hb₀_eq]; exact h) hb₀B⟩
  obtain ⟨i, hi, hopp⟩ := exists_adj_opposite_list L (fun y => (s.x, y) ∈ R) h1 h2
  let p : ℝ × ℝ := (s.x, L[i])
  let q : ℝ × ℝ := (s.x, L[i + 1])
  have hp_mem := (hmem_L L[i]).mp (List.getElem_mem (Nat.lt_of_succ_lt hi))
  have hq_mem := (hmem_L L[i + 1]).mp (List.getElem_mem hi)
  have hlt : p.2 < q.2 := by
    have hle : L[i] ≤ L[i + 1] := List.pairwise_iff_getElem.mp
      (Finset.pairwise_sort Ys (· ≤ ·)) i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
    have hne : L[i] ≠ L[i + 1] := fun h =>
      Nat.ne_of_lt (Nat.lt_succ_self i)
        ((List.Nodup.getElem_inj_iff (Finset.sort_nodup Ys (· ≤ ·))).mp h)
    exact lt_of_le_of_ne hle hne
  have hconsec : ∀ w ∈ U, w.1 = p.1 → ¬ (p.2 < w.2 ∧ w.2 < q.2) := by
    intro w hwU hwx ⟨h1w, h2w⟩
    have hws : s.contains w := ⟨hwx, le_trans hp_mem.2.2.1 h1w.le, le_trans h2w.le hq_mem.2.2.2⟩
    have hwL : w.2 ∈ L := (hmem_L w.2).mpr
      ⟨by rwa [(Prod.ext hwx.symm rfl : (s.x, w.2) = w)],
       by rwa [(Prod.ext hwx.symm rfl : (s.x, w.2) = w)]⟩
    obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwL
    have hj_gt : i < j := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact lt_irrefl _ (hjw ▸ h1w)
      · have := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Ys (· ≤ ·))
          j i hj (Nat.lt_of_succ_lt hi) hlt'
        linarith [hjw, h1w]
    have hj_lt : j < i + 1 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact lt_irrefl _ (hjw ▸ h2w)
      · have := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Ys (· ≤ ·))
          (i + 1) j hi hj hlt'
        linarith [hjw, h2w]
    omega
  rcases hopp with ⟨hpR, hqnotR⟩ | ⟨hpnotR, hqR⟩
  · have hqB : q ∈ B := (Finset.mem_union.mp hq_mem.1).resolve_left hqnotR
    have hedge : VertExEdge inst R B p q :=
      ⟨Or.inl ⟨hpR, hqB⟩, rfl, hlt, hconsec, s, hs, hp_mem.2, hq_mem.2⟩
    exact ⟨p, hpR, q, hqB, hp_mem.2, hq_mem.2, hp_mem.1, hq_mem.1, Or.inr (Or.inr (Or.inl hedge))⟩
  · have hpB : p ∈ B := (Finset.mem_union.mp hp_mem.1).resolve_left hpnotR
    have hedge : VertExEdge inst R B p q :=
      ⟨Or.inr ⟨hpB, hqR⟩, rfl, hlt, hconsec, s, hs, hp_mem.2, hq_mem.2⟩
    exact ⟨q, hqR, p, hpB, hq_mem.2, hp_mem.2, hq_mem.1, hp_mem.1,
      Or.inr (Or.inr (Or.inr hedge))⟩

/-- **Local-Exchange Property (`main.tex:903-907`)**: for any `R' ⊆ R`, replacing `R'` by its
neighborhood `N_G(R')` in `exchangeGraph` yields a valid hitting set for `inst`. -/
theorem exchangeGraph_local_exchange (inst : AxisParallelInstance) {R B : Finset (ℝ × ℝ)}
    (hdisj : Disjoint R B) (hR : inst.IsHittingSet R) (hB : inst.IsHittingSet B)
    (R' : Finset (ℝ × ℝ)) :
    let nbrs : Finset (ℝ × ℝ) := by
      classical
      exact B.filter fun b => ∃ r ∈ R',
        ∃ (hr : r ∈ R ∪ B) (hb : b ∈ R ∪ B), (exchangeGraph inst R B).Adj ⟨r, hr⟩ ⟨b, hb⟩
    inst.IsHittingSet ((R \ R') ∪ nbrs) := by
  classical
  intro nbrs
  rw [AxisParallelInstance.isHittingSet_iff]
  refine ⟨Finset.union_subset
    (Finset.sdiff_subset.trans ((AxisParallelInstance.isHittingSet_iff _ _).mp hR).1)
    ((Finset.filter_subset _ _).trans
      ((AxisParallelInstance.isHittingSet_iff _ _).mp hB).1), ?_, ?_⟩
  · intro s hs
    obtain ⟨r, hrR, b, hbB, hrs, hbs, hrU, hbU, hadj⟩ :=
      exchangeGraph_hits_horSeg inst hdisj hR hB hs
    by_cases hr' : r ∈ R'
    · exact ⟨b, Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hbB, r, hr', hrU, hbU, hadj⟩), hbs⟩
    · exact ⟨r, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hrR, hr'⟩), hrs⟩
  · intro s hs
    obtain ⟨r, hrR, b, hbB, hrs, hbs, hrU, hbU, hadj⟩ :=
      exchangeGraph_hits_vertSeg inst hdisj hR hB hs
    by_cases hr' : r ∈ R'
    · exact ⟨b, Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hbB, r, hr', hrU, hbU, hadj⟩), hbs⟩
    · exact ⟨r, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hrR, hr'⟩), hrs⟩

/-! ### 3. Grid-Minor Axis-Parallel Planarization & Hereditary Separator (`main.tex:909-927`) -/

private lemma horExEdge_disj_open {inst : AxisParallelInstance} {R B : Finset (ℝ × ℝ)}
    {p₁ q₁ p₂ q₂ : ℝ × ℝ} (h₁ : HorExEdge inst R B p₁ q₁) (h₂ : HorExEdge inst R B p₂ q₂)
    (hp₁ : p₁ ∈ R ∪ B) (hq₁ : q₁ ∈ R ∪ B) (hp₂ : p₂ ∈ R ∪ B) (hq₂ : q₂ ∈ R ∪ B)
    (hy : p₁.2 = p₂.2) (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    Disjoint (Set.Ioo p₁.1 q₁.1) (Set.Ioo p₂.1 q₂.1) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hq₁y : q₁.2 = p₁.2 := h₁.2.1.symm
  have hq₂y : q₂.2 = p₁.2 := h₂.2.1.symm.trans hy.symm
  have hnp₂ : ¬ (p₁.1 < p₂.1 ∧ p₂.1 < q₁.1) := h₁.2.2.2.1 p₂ hp₂ hy.symm
  have hnq₂ : ¬ (p₁.1 < q₂.1 ∧ q₂.1 < q₁.1) := h₁.2.2.2.1 q₂ hq₂ hq₂y
  have hnp₁ : ¬ (p₂.1 < p₁.1 ∧ p₁.1 < q₂.1) := h₂.2.2.2.1 p₁ hp₁ hy
  have hnq₁ : ¬ (p₂.1 < q₁.1 ∧ q₁.1 < q₂.1) := h₂.2.2.2.1 q₁ hq₁ (hq₁y.trans hy)
  have hp_eq : p₁.1 = p₂.1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hnp₂ ⟨hlt, lt_trans hx₂.1 hx₁.2⟩
    · exact hnp₁ ⟨hgt, lt_trans hx₁.1 hx₂.2⟩
  have hq_eq : q₁.1 = q₂.1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hnq₁ ⟨lt_trans hx₂.1 hx₁.2, hlt⟩
    · exact hnq₂ ⟨lt_trans hx₁.1 hx₂.2, hgt⟩
  exact hne (Prod.ext (Prod.ext hp_eq hy) (Prod.ext hq_eq (h₁.2.1.symm.trans (hy.trans h₂.2.1))))

private lemma vertExEdge_disj_open {inst : AxisParallelInstance} {R B : Finset (ℝ × ℝ)}
    {p₁ q₁ p₂ q₂ : ℝ × ℝ} (h₁ : VertExEdge inst R B p₁ q₁) (h₂ : VertExEdge inst R B p₂ q₂)
    (hp₁ : p₁ ∈ R ∪ B) (hq₁ : q₁ ∈ R ∪ B) (hp₂ : p₂ ∈ R ∪ B) (hq₂ : q₂ ∈ R ∪ B)
    (hx : p₁.1 = p₂.1) (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    Disjoint (Set.Ioo p₁.2 q₁.2) (Set.Ioo p₂.2 q₂.2) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hq₁x : q₁.1 = p₁.1 := h₁.2.1.symm
  have hq₂x : q₂.1 = p₁.1 := h₂.2.1.symm.trans hx.symm
  have hnp₂ : ¬ (p₁.2 < p₂.2 ∧ p₂.2 < q₁.2) := h₁.2.2.2.1 p₂ hp₂ hx.symm
  have hnq₂ : ¬ (p₁.2 < q₂.2 ∧ q₂.2 < q₁.2) := h₁.2.2.2.1 q₂ hq₂ hq₂x
  have hnp₁ : ¬ (p₂.2 < p₁.2 ∧ p₁.2 < q₂.2) := h₂.2.2.2.1 p₁ hp₁ hx
  have hnq₁ : ¬ (p₂.2 < q₁.2 ∧ q₁.2 < q₂.2) := h₂.2.2.2.1 q₁ hq₁ (hq₁x.trans hx)
  have hp_eq : p₁.2 = p₂.2 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hnp₂ ⟨hlt, lt_trans hy₂.1 hy₁.2⟩
    · exact hnp₁ ⟨hgt, lt_trans hy₁.1 hy₂.2⟩
  have hq_eq : q₁.2 = q₂.2 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hnq₁ ⟨lt_trans hy₂.1 hy₁.2, hlt⟩
    · exact hnq₂ ⟨lt_trans hy₁.1 hy₂.2, hgt⟩
  exact hne (Prod.ext (Prod.ext hx hp_eq) (Prod.ext (h₁.2.1.symm.trans (hx.trans h₂.2.1)) hq_eq))

private def horSubRel (VH : Finset (ℝ × ℝ)) (Eh : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (p q : ℝ × ℝ) : Prop :=
  ∃ eh ∈ Eh, p.2 = eh.1.2 ∧ q.2 = eh.1.2 ∧
    eh.1.1 ≤ p.1 ∧ p.1 < q.1 ∧ q.1 ≤ eh.2.1 ∧
    ∀ w ∈ VH, w.2 = eh.1.2 → ¬ (p.1 < w.1 ∧ w.1 < q.1)

private def vertSubRel (VH : Finset (ℝ × ℝ)) (Ev : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (p q : ℝ × ℝ) : Prop :=
  ∃ ev ∈ Ev, p.1 = ev.1.1 ∧ q.1 = ev.1.1 ∧
    ev.1.2 ≤ p.2 ∧ p.2 < q.2 ∧ q.2 ≤ ev.2.2 ∧
    ∀ w ∈ VH, w.1 = ev.1.1 → ¬ (p.2 < w.2 ∧ w.2 < q.2)

private def axisSubdivGraph (VH : Finset (ℝ × ℝ))
    (Eh Ev : Finset ((ℝ × ℝ) × (ℝ × ℝ))) : SimpleGraph ↥VH where
  Adj u v :=
    horSubRel VH Eh u.1 v.1 ∨ horSubRel VH Eh v.1 u.1 ∨
    vertSubRel VH Ev u.1 v.1 ∨ vertSubRel VH Ev v.1 u.1
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, _, _, _, _, hlt, _, _⟩ | ⟨_, _, _, _, _, hlt, _, _⟩ |
      ⟨_, _, _, _, _, hlt, _, _⟩ | ⟨_, _, _, _, _, hlt, _, _⟩ <;> exact lt_irrefl _ hlt⟩

private theorem axisSubdivGraph_isWagnerPlanar (VH : Finset (ℝ × ℝ))
    (Eh Ev : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (hcross : ∀ eh ∈ Eh, ∀ ev ∈ Ev,
      eh.1.1 < ev.1.1 → ev.1.1 < eh.2.1 → ev.1.2 < eh.1.2 → eh.1.2 < ev.2.2 →
      (ev.1.1, eh.1.2) ∈ VH) :
    (axisSubdivGraph VH Eh Ev).IsWagnerPlanar := by
  classical
  let H := axisSubdivGraph VH Eh Ev
  let Xs : List ℝ := (VH.image Prod.fst).sort (· ≤ ·)
  let Ys : List ℝ := (VH.image Prod.snd).sort (· ≤ ·)
  have hXs_mono : ∀ {i₁ i₂ : Fin Xs.length}, i₁.val < i₂.val ↔ Xs[i₁.val] < Xs[i₂.val] := by
    intro i₁ i₂
    constructor
    · intro hlt
      have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ (· ≤ ·))
        i₁.val i₂.val i₁.isLt i₂.isLt hlt
      have hne : Xs[i₁.val] ≠ Xs[i₂.val] := fun h =>
        Nat.ne_of_lt hlt ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ (· ≤ ·))).mp h)
      exact lt_of_le_of_ne hle hne
    · intro hlt
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · simp [heq] at hlt
      · have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ (· ≤ ·))
          i₂.val i₁.val i₂.isLt i₁.isLt hgt
        linarith
  have hYs_mono : ∀ {j₁ j₂ : Fin Ys.length}, j₁.val < j₂.val ↔ Ys[j₁.val] < Ys[j₂.val] := by
    intro j₁ j₂
    constructor
    · intro hlt
      have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ (· ≤ ·))
        j₁.val j₂.val j₁.isLt j₂.isLt hlt
      have hne : Ys[j₁.val] ≠ Ys[j₂.val] := fun h =>
        Nat.ne_of_lt hlt ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ (· ≤ ·))).mp h)
      exact lt_of_le_of_ne hle hne
    · intro hlt
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · simp [heq] at hlt
      · have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ (· ≤ ·))
          j₂.val j₁.val j₂.isLt j₁.isLt hgt
        linarith
  have hex_ix (v : ↥VH) : ∃ i : Fin Xs.length, Xs[i.val] = v.1.1 := by
    have hm : v.1.1 ∈ Xs := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ v.2)
    obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i, hi⟩, hval⟩
  have hex_iy (v : ↥VH) : ∃ j : Fin Ys.length, Ys[j.val] = v.1.2 := by
    have hm : v.1.2 ∈ Ys := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ v.2)
    obtain ⟨j, hj, hval⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j, hj⟩, hval⟩
  let ix (v : ↥VH) : Fin Xs.length := (hex_ix v).choose
  let iy (v : ↥VH) : Fin Ys.length := (hex_iy v).choose
  have hix (v : ↥VH) : Xs[(ix v).val] = v.1.1 := (hex_ix v).choose_spec
  have hiy (v : ↥VH) : Ys[(iy v).val] = v.1.2 := (hex_iy v).choose_spec
  have hix_val {u v : ↥VH} (h : ix u = ix v) : u.1.1 = v.1.1 :=
    (hix u).symm.trans ((congrArg (fun k : Fin Xs.length => Xs[k.val]) h).trans (hix v))
  have hiy_val {u v : ↥VH} (h : iy u = iy v) : u.1.2 = v.1.2 :=
    (hiy u).symm.trans ((congrArg (fun k : Fin Ys.length => Ys[k.val]) h).trans (hiy v))
  have hix_eq {u v : ↥VH} (h : u.1.1 = v.1.1) : ix u = ix v :=
    Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ (· ≤ ·))).mp
      ((hix u).trans (h.trans (hix v).symm)))
  have hiy_eq {u v : ↥VH} (h : u.1.2 = v.1.2) : iy u = iy v :=
    Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ (· ≤ ·))).mp
      ((hiy u).trans (h.trans (hiy v).symm)))
  have hH_minor : IsMinor H (gridGraph Xs.length Ys.length) := by
    rw [isMinor_iff]
    let B (v : ↥VH) : Set (Fin Xs.length × Fin Ys.length) :=
      { g | g = (ix v, iy v) ∨
            (g.2 = iy v ∧ ∃ u : ↥VH, horSubRel VH Eh v.1 u.1 ∧
              (ix v).val < g.1.val ∧ g.1.val < (ix u).val) ∨
            (g.1 = ix v ∧ ∃ u : ↥VH, vertSubRel VH Ev v.1 u.1 ∧
              (iy v).val < g.2.val ∧ g.2.val < (iy u).val) }
    refine ⟨B, (isMinorModel_iff H (gridGraph Xs.length Ys.length) B).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro v; exact ⟨(ix v, iy v), Or.inl rfl⟩
    · intro v
      have : Nonempty ↥(B v) := ⟨⟨(ix v, iy v), Or.inl rfl⟩⟩
      have hreach_root : ∀ g : ↥(B v),
          ((gridGraph Xs.length Ys.length).induce (B v)).Reachable ⟨(ix v, iy v),
            Or.inl rfl⟩ g := by
        intro ⟨g, hg⟩
        rcases hg with rfl | ⟨hgy, u, hhu, hlo, hhi⟩ | ⟨hgx, u, hvu, hlo, hhi⟩
        · exact Reachable.refl _
        · have hstep : ∀ (t : ℕ) (i : Fin Xs.length),
              i.val = (ix v).val + t → i.val < (ix u).val →
              ∃ hiB : (i, iy v) ∈ B v,
                ((gridGraph Xs.length Ys.length).induce (B v)).Reachable
                  ⟨(ix v, iy v), Or.inl rfl⟩ ⟨(i, iy v), hiB⟩ := by
            intro t
            induction t with
            | zero =>
              intro i hi _
              have hieq : i = ix v := Fin.ext (by omega)
              subst hieq; exact ⟨Or.inl rfl, Reachable.refl _⟩
            | succ t ih =>
              intro i hi hlt
              let i' : Fin Xs.length := ⟨(ix v).val + t, by omega⟩
              obtain ⟨hi'B, hreach'⟩ := ih i' rfl (by dsimp [i']; omega)
              have hiB : (i, iy v) ∈ B v :=
                Or.inr (Or.inl ⟨rfl, u, hhu, by dsimp only; omega, hlt⟩)
              have hadj : ((gridGraph Xs.length Ys.length).induce (B v)).Adj
                  ⟨(i', iy v), hi'B⟩ ⟨(i, iy v), hiB⟩ :=
                Or.inr ⟨rfl, Or.inl (by dsimp [i']; omega)⟩
              exact ⟨hiB, hreach'.trans hadj.reachable⟩
          obtain ⟨hiB, hr⟩ := hstep (g.1.val - (ix v).val) g.1 (by omega) hhi
          have hgeq : (⟨(g.1, iy v), hiB⟩ : ↥(B v)) =
            ⟨g, Or.inr (Or.inl ⟨hgy, u, hhu, hlo, hhi⟩)⟩ :=
            Subtype.ext (Prod.ext rfl hgy.symm)
          rwa [hgeq] at hr
        · have hstep : ∀ (t : ℕ) (j : Fin Ys.length),
              j.val = (iy v).val + t → j.val < (iy u).val →
              ∃ hjB : (ix v, j) ∈ B v,
                ((gridGraph Xs.length Ys.length).induce (B v)).Reachable
                  ⟨(ix v, iy v), Or.inl rfl⟩ ⟨(ix v, j), hjB⟩ := by
            intro t
            induction t with
            | zero =>
              intro j hj _
              have hjeq : j = iy v := Fin.ext (by omega)
              subst hjeq; exact ⟨Or.inl rfl, Reachable.refl _⟩
            | succ t ih =>
              intro j hj hlt
              let j' : Fin Ys.length := ⟨(iy v).val + t, by omega⟩
              obtain ⟨hj'B, hreach'⟩ := ih j' rfl (by dsimp [j']; omega)
              have hjB : (ix v, j) ∈ B v :=
                Or.inr (Or.inr ⟨rfl, u, hvu, by dsimp only; omega, hlt⟩)
              have hadj : ((gridGraph Xs.length Ys.length).induce (B v)).Adj
                  ⟨(ix v, j'), hj'B⟩ ⟨(ix v, j), hjB⟩ :=
                Or.inl ⟨rfl, Or.inl (by dsimp [j']; omega)⟩
              exact ⟨hjB, hreach'.trans hadj.reachable⟩
          obtain ⟨hjB, hr⟩ := hstep (g.2.val - (iy v).val) g.2 (by omega) hhi
          have hgeq : (⟨(ix v, g.2), hjB⟩ : ↥(B v)) =
            ⟨g, Or.inr (Or.inr ⟨hgx, u, hvu, hlo, hhi⟩)⟩ :=
            Subtype.ext (Prod.ext hgx.symm rfl)
          rwa [hgeq] at hr
      exact ⟨fun g₁ g₂ => (hreach_root g₁).symm.trans (hreach_root g₂)⟩
    · intro v₁ v₂ hne
      rw [Set.disjoint_left]
      intro g hg₁ hg₂
      apply hne
      have hhor_no_pt : ∀ (a u w : ↥VH), horSubRel VH Eh a.1 u.1 →
          iy w = iy a → (ix a).val < (ix w).val → (ix w).val < (ix u).val → False := by
        intro a u w hhu hwy h1 h2
        obtain ⟨eh, _, hay, _, _, _, _, hvoid⟩ := hhu
        have hw_y : w.1.2 = eh.1.2 := (hiy_val hwy).trans hay
        have hx1 : a.1.1 < w.1.1 := by rw [← hix a, ← hix w]; exact hXs_mono.mp h1
        have hx2 : w.1.1 < u.1.1 := by rw [← hix w, ← hix u]; exact hXs_mono.mp h2
        exact hvoid w.1 w.2 hw_y ⟨hx1, hx2⟩
      have hvert_no_pt : ∀ (a u w : ↥VH), vertSubRel VH Ev a.1 u.1 →
          ix w = ix a → (iy a).val < (iy w).val → (iy w).val < (iy u).val → False := by
        intro a u w hvu hwx h1 h2
        obtain ⟨ev, _, hax, _, _, _, _, hvoid⟩ := hvu
        have hw_x : w.1.1 = ev.1.1 := (hix_val hwx).trans hax
        have hy1 : a.1.2 < w.1.2 := by rw [← hiy a, ← hiy w]; exact hYs_mono.mp h1
        have hy2 : w.1.2 < u.1.2 := by rw [← hiy w, ← hiy u]; exact hYs_mono.mp h2
        exact hvoid w.1 w.2 hw_x ⟨hy1, hy2⟩
      have hhv_absurd : ∀ (a₁ u₁ a₂ u₂ : ↥VH),
          horSubRel VH Eh a₁.1 u₁.1 → vertSubRel VH Ev a₂.1 u₂.1 →
          g.2 = iy a₁ → (ix a₁).val < g.1.val → g.1.val < (ix u₁).val →
          g.1 = ix a₂ → (iy a₂).val < g.2.val → g.2.val < (iy u₂).val → False := by
        intro a₁ u₁ a₂ u₂ hhu hvu hgy h1lo h1hi hgx h2lo h2hi
        obtain ⟨eh, heh, ha1y, _, h1a, _, h1u, hvoid⟩ := hhu
        obtain ⟨ev, hev, ha2x, _, h2a, _, h2u, _⟩ := hvu
        rw [hgx] at h1lo h1hi
        rw [hgy] at h2lo h2hi
        have hx1 : a₁.1.1 < a₂.1.1 := by rw [← hix a₁, ← hix a₂]; exact hXs_mono.mp h1lo
        have hx2 : a₂.1.1 < u₁.1.1 := by rw [← hix a₂, ← hix u₁]; exact hXs_mono.mp h1hi
        have hy1 : a₂.1.2 < a₁.1.2 := by rw [← hiy a₂, ← hiy a₁]; exact hYs_mono.mp h2lo
        have hy2 : a₁.1.2 < u₂.1.2 := by rw [← hiy a₁, ← hiy u₂]; exact hYs_mono.mp h2hi
        have hmemC : (ev.1.1, eh.1.2) ∈ VH :=
          hcross eh heh ev hev (by linarith [h1a, hx1, ha2x]) (by linarith [h1u, hx2, ha2x])
            (by linarith [h2a, hy1, ha1y]) (by linarith [h2u, hy2, ha1y])
        exact hvoid (ev.1.1, eh.1.2) hmemC rfl
          ⟨by linarith [hx1, ha2x], by linarith [hx2, ha2x]⟩
      rcases hg₁ with rfl | ⟨hy₁, u₁, hh₁, hlo₁, hhi₁⟩ | ⟨hx₁, u₁, hv₁, hlo₁, hhi₁⟩
      · rcases hg₂ with h2 | ⟨hy₂, u₂, hh₂, hlo₂, hhi₂⟩ | ⟨hx₂, u₂, hv₂, hlo₂, hhi₂⟩
        · have hx : ix v₁ = ix v₂ := congrArg Prod.fst h2
          have hy : iy v₁ = iy v₂ := congrArg Prod.snd h2
          exact Subtype.ext (Prod.ext (hix_val hx) (hiy_val hy))
        · exact (hhor_no_pt v₂ u₂ v₁ hh₂ hy₂ hlo₂ hhi₂).elim
        · exact (hvert_no_pt v₂ u₂ v₁ hv₂ hx₂ hlo₂ hhi₂).elim
      · rcases hg₂ with rfl | ⟨hy₂, u₂, hh₂, hlo₂, hhi₂⟩ | ⟨hx₂, u₂, hv₂, hlo₂, hhi₂⟩
        · exact (hhor_no_pt v₁ u₁ v₂ hh₁ hy₁ hlo₁ hhi₁).elim
        · have hy : iy v₁ = iy v₂ := hy₁.symm.trans hy₂
          have hx : ix v₁ = ix v₂ := by
            rcases lt_trichotomy (ix v₁).val (ix v₂).val with hlt | heq | hgt
            · exact (hhor_no_pt v₁ u₁ v₂ hh₁ hy.symm hlt (lt_trans hlo₂ hhi₁)).elim
            · exact Fin.ext heq
            · exact (hhor_no_pt v₂ u₂ v₁ hh₂ hy hgt (lt_trans hlo₁ hhi₂)).elim
          exact Subtype.ext (Prod.ext (hix_val hx) (hiy_val hy))
        · exact (hhv_absurd v₁ u₁ v₂ u₂ hh₁ hv₂ hy₁ hlo₁ hhi₁ hx₂ hlo₂ hhi₂).elim
      · rcases hg₂ with rfl | ⟨hy₂, u₂, hh₂, hlo₂, hhi₂⟩ | ⟨hx₂, u₂, hv₂, hlo₂, hhi₂⟩
        · exact (hvert_no_pt v₁ u₁ v₂ hv₁ hx₁ hlo₁ hhi₁).elim
        · exact (hhv_absurd v₂ u₂ v₁ u₁ hh₂ hv₁ hy₂ hlo₂ hhi₂ hx₁ hlo₁ hhi₁).elim
        · have hx : ix v₁ = ix v₂ := hx₁.symm.trans hx₂
          have hy : iy v₁ = iy v₂ := by
            rcases lt_trichotomy (iy v₁).val (iy v₂).val with hlt | heq | hgt
            · exact (hvert_no_pt v₁ u₁ v₂ hv₁ hx.symm hlt (lt_trans hlo₂ hhi₁)).elim
            · exact Fin.ext heq
            · exact (hvert_no_pt v₂ u₂ v₁ hv₂ hx hgt (lt_trans hlo₁ hhi₂)).elim
          exact Subtype.ext (Prod.ext (hix_val hx) (hiy_val hy))
    · intro v₁ v₂ hadj
      have hhor_adj : ∀ a b : ↥VH, horSubRel VH Eh a.1 b.1 →
          ∃ g₁ ∈ B a, ∃ g₂ ∈ B b, (gridGraph Xs.length Ys.length).Adj g₁ g₂ := by
        intro a b hab
        have ⟨eh, _, hay, hby, _, hlt, _, _⟩ := hab
        have hy : iy a = iy b := hiy_eq (hay.trans hby.symm)
        have hix_lt : (ix a).val < (ix b).val := hXs_mono.mpr (by rwa [hix a, hix b])
        let i_prev : Fin Xs.length := ⟨(ix b).val - 1, by omega⟩
        have hg₁ : (i_prev, iy a) ∈ B a := by
          by_cases h1 : (ix a).val = (ix b).val - 1
          · exact Or.inl (Prod.ext (Fin.ext (by dsimp [i_prev]; omega)) rfl)
          · exact Or.inr (Or.inl ⟨rfl, b, hab, by dsimp [i_prev]; omega, by dsimp [i_prev]; omega⟩)
        exact ⟨(i_prev, iy a), hg₁, (ix b, iy b), Or.inl rfl,
          Or.inr ⟨hy, Or.inl (by dsimp [i_prev]; omega)⟩⟩
      have hvert_adj : ∀ a b : ↥VH, vertSubRel VH Ev a.1 b.1 →
          ∃ g₁ ∈ B a, ∃ g₂ ∈ B b, (gridGraph Xs.length Ys.length).Adj g₁ g₂ := by
        intro a b hab
        have ⟨ev, _, hax, hbx, _, hlt, _, _⟩ := hab
        have hx : ix a = ix b := hix_eq (hax.trans hbx.symm)
        have hiy_lt : (iy a).val < (iy b).val := hYs_mono.mpr (by rwa [hiy a, hiy b])
        let j_prev : Fin Ys.length := ⟨(iy b).val - 1, by omega⟩
        have hg₁ : (ix a, j_prev) ∈ B a := by
          by_cases h1 : (iy a).val = (iy b).val - 1
          · exact Or.inl (Prod.ext rfl (Fin.ext (by dsimp [j_prev]; omega)))
          · exact Or.inr (Or.inr ⟨rfl, b, hab, by dsimp [j_prev]; omega, by dsimp [j_prev]; omega⟩)
        exact ⟨(ix a, j_prev), hg₁, (ix b, iy b), Or.inl rfl,
          Or.inl ⟨hx, Or.inl (by dsimp [j_prev]; omega)⟩⟩
      rcases hadj with hh | hh | hv | hv
      · exact hhor_adj v₁ v₂ hh
      · obtain ⟨g₂, hg₂, g₁, hg₁, h⟩ := hhor_adj v₂ v₁ hh; exact ⟨g₁, hg₁, g₂, hg₂, h.symm⟩
      · exact hvert_adj v₁ v₂ hv
      · obtain ⟨g₂, hg₂, g₁, hg₁, h⟩ := hvert_adj v₂ v₁ hv; exact ⟨g₁, hg₁, g₂, hg₂, h.symm⟩
  have hgrid_W := gridGraph_isWagnerPlanar Xs.length Ys.length
  exact ⟨fun h5 => hgrid_W.1 (h5.trans hH_minor), fun h33 => hgrid_W.2 (h33.trans hH_minor)⟩

private theorem axisSubdivGraph_reach_hor {VH : Finset (ℝ × ℝ)}
    {Eh Ev : Finset ((ℝ × ℝ) × (ℝ × ℝ))} {SH : Set ↥VH}
    {eh : (ℝ × ℝ) × (ℝ × ℝ)} (heh : eh ∈ Eh)
    (hy : eh.1.2 = eh.2.2) (hlt : eh.1.1 < eh.2.1)
    (hu : eh.1 ∈ VH) (hv : eh.2 ∈ VH)
    (hnotSH : ∀ w : ↥VH, w.1.2 = eh.1.2 → eh.1.1 ≤ w.1.1 → w.1.1 ≤ eh.2.1 → w ∉ SH) :
    ∃ (hu0 : (⟨eh.1, hu⟩ : ↥VH) ∈ SHᶜ) (hv0 : (⟨eh.2, hv⟩ : ↥VH) ∈ SHᶜ),
      ((axisSubdivGraph VH Eh Ev).induce SHᶜ).Reachable ⟨⟨eh.1, hu⟩, hu0⟩ ⟨⟨eh.2, hv⟩, hv0⟩ := by
  classical
  let u0 : ↥VH := ⟨eh.1, hu⟩
  let v0 : ↥VH := ⟨eh.2, hv⟩
  have hu0 : u0 ∈ SHᶜ := hnotSH u0 rfl le_rfl hlt.le
  have hv0 : v0 ∈ SHᶜ := hnotSH v0 hy.symm hlt.le le_rfl
  refine ⟨hu0, hv0, ?_⟩
  let Xs : Finset ℝ :=
    (VH.filter fun w => w.2 = eh.1.2 ∧ eh.1.1 ≤ w.1 ∧ w.1 ≤ eh.2.1).image Prod.fst
  let L : List ℝ := Xs.sort (· ≤ ·)
  have hmem_L (x : ℝ) : x ∈ L ↔ (x, eh.1.2) ∈ VH ∧ eh.1.1 ≤ x ∧ x ≤ eh.2.1 := by
    simp only [L, Finset.mem_sort, Xs, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨hwV, hwy, h1, h2⟩, rfl⟩
      have heq : (w.1, eh.1.2) = w := Prod.ext rfl hwy.symm
      rw [heq]; exact ⟨hwV, h1, h2⟩
    · rintro ⟨hV, h1, h2⟩; exact ⟨(x, eh.1.2), ⟨hV, rfl, h1, h2⟩, rfl⟩
  have hL_pt (i : ℕ) (hi : i < L.length) : (L[i], eh.1.2) ∈ VH :=
    ((hmem_L L[i]).mp (List.getElem_mem hi)).1
  have hL_notSH (i : ℕ) (hi : i < L.length) : (⟨(L[i], eh.1.2), hL_pt i hi⟩ : ↥VH) ∈ SHᶜ := by
    have hm := (hmem_L L[i]).mp (List.getElem_mem hi)
    exact hnotSH ⟨(L[i], eh.1.2), hm.1⟩ rfl hm.2.1 hm.2.2
  have hL_step (i : ℕ) (hi : i + 1 < L.length) :
      ((axisSubdivGraph VH Eh Ev).induce SHᶜ).Adj
        ⟨⟨(L[i], eh.1.2), hL_pt i (Nat.lt_of_succ_lt hi)⟩,
          hL_notSH i (Nat.lt_of_succ_lt hi)⟩
        ⟨⟨(L[i + 1], eh.1.2), hL_pt (i + 1) hi⟩, hL_notSH (i + 1) hi⟩ := by
    have hi0 := Nat.lt_of_succ_lt hi
    refine Or.inl ⟨eh, heh, rfl, rfl, ((hmem_L L[i]).mp (List.getElem_mem hi0)).2.1, ?_,
      ((hmem_L L[i + 1]).mp (List.getElem_mem hi)).2.2, ?_⟩
    · have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Xs (· ≤ ·))
        i (i + 1) hi0 hi (Nat.lt_succ_self i)
      have hne : L[i] ≠ L[i + 1] := fun h =>
        Nat.ne_of_lt (Nat.lt_succ_self i)
          ((List.Nodup.getElem_inj_iff (Finset.sort_nodup Xs (· ≤ ·))).mp h)
      exact lt_of_le_of_ne hle hne
    · intro w hwV hwy ⟨h1w, h2w⟩
      dsimp only [Function.Embedding.subtype_apply] at h1w h2w
      have hlo_w : eh.1.1 ≤ w.1 :=
        le_trans ((hmem_L L[i]).mp (List.getElem_mem hi0)).2.1 h1w.le
      have hhi_w : w.1 ≤ eh.2.1 :=
        le_trans h2w.le ((hmem_L L[i + 1]).mp (List.getElem_mem hi)).2.2
      have hweq : (w.1, eh.1.2) = w := Prod.ext rfl hwy.symm
      have hwL : w.1 ∈ L := (hmem_L w.1).mpr ⟨hweq.symm ▸ hwV, hlo_w, hhi_w⟩
      obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwL
      have hj1 : i < j := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · linarith [hjw, h1w]
        · have hle' : L[j] ≤ L[i] := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Xs (· ≤ ·))
            j i hj hi0 hlt'
          linarith [hjw, h1w]
      have hj2 : j < i + 1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · linarith [hjw, h2w]
        · have hle' : L[i + 1] ≤ L[j] :=
            List.pairwise_iff_getElem.mp (Finset.pairwise_sort Xs (· ≤ ·)) (i + 1) j hi hj hlt'
          linarith [hjw, h2w]
      omega
  have hL_reach (i j : ℕ) (hij : i ≤ j) (hj : j < L.length) :
      ((axisSubdivGraph VH Eh Ev).induce SHᶜ).Reachable
        ⟨⟨(L[i], eh.1.2), hL_pt i (lt_of_le_of_lt hij hj)⟩, hL_notSH i (lt_of_le_of_lt hij hj)⟩
        ⟨⟨(L[j], eh.1.2), hL_pt j hj⟩, hL_notSH j hj⟩ := by
    induction j with
    | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi0; exact Reachable.refl _
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt'
      · exact Reachable.refl _
      · exact (ih (Nat.le_of_lt_succ hlt') (Nat.lt_of_succ_lt hj)).trans
          (Adj.reachable (hL_step j hj))
  obtain ⟨i₁, hi₁, hli₁⟩ := List.mem_iff_getElem.mp ((hmem_L eh.1.1).mpr ⟨hu, le_rfl, hlt.le⟩)
  obtain ⟨i₂, hi₂, hli₂⟩ := List.mem_iff_getElem.mp ((hmem_L eh.2.1).mpr
    ⟨(Prod.ext rfl hy : (eh.2.1, eh.1.2) = eh.2).symm ▸ hv, hlt.le, le_rfl⟩)
  have hi_le : i₁ ≤ i₂ := by
    by_contra hgt; push Not at hgt
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Xs (· ≤ ·)) i₂ i₁ hi₂ hi₁ hgt
    linarith [hlt, hli₁, hli₂]
  have hR := hL_reach i₁ i₂ hi_le hi₂
  have heq1 : (⟨⟨(L[i₁], eh.1.2), hL_pt i₁ hi₁⟩, hL_notSH i₁ hi₁⟩ : ↥SHᶜ) = ⟨u0, hu0⟩ :=
    Subtype.ext (Subtype.ext (Prod.ext hli₁ rfl))
  have heq2 : (⟨⟨(L[i₂], eh.1.2), hL_pt i₂ hi₂⟩, hL_notSH i₂ hi₂⟩ : ↥SHᶜ) = ⟨v0, hv0⟩ :=
    Subtype.ext (Subtype.ext (Prod.ext hli₂ hy))
  rwa [heq1, heq2] at hR

private theorem axisSubdivGraph_reach_vert {VH : Finset (ℝ × ℝ)}
    {Eh Ev : Finset ((ℝ × ℝ) × (ℝ × ℝ))} {SH : Set ↥VH}
    {ev : (ℝ × ℝ) × (ℝ × ℝ)} (hev : ev ∈ Ev)
    (hx : ev.1.1 = ev.2.1) (hlt : ev.1.2 < ev.2.2)
    (hu : ev.1 ∈ VH) (hv : ev.2 ∈ VH)
    (hnotSH : ∀ w : ↥VH, w.1.1 = ev.1.1 → ev.1.2 ≤ w.1.2 → w.1.2 ≤ ev.2.2 → w ∉ SH) :
    ∃ (hu0 : (⟨ev.1, hu⟩ : ↥VH) ∈ SHᶜ) (hv0 : (⟨ev.2, hv⟩ : ↥VH) ∈ SHᶜ),
      ((axisSubdivGraph VH Eh Ev).induce SHᶜ).Reachable ⟨⟨ev.1, hu⟩, hu0⟩ ⟨⟨ev.2, hv⟩, hv0⟩ := by
  classical
  let u0 : ↥VH := ⟨ev.1, hu⟩
  let v0 : ↥VH := ⟨ev.2, hv⟩
  have hu0 : u0 ∈ SHᶜ := hnotSH u0 rfl le_rfl hlt.le
  have hv0 : v0 ∈ SHᶜ := hnotSH v0 hx.symm hlt.le le_rfl
  refine ⟨hu0, hv0, ?_⟩
  let Ys : Finset ℝ :=
    (VH.filter fun w => w.1 = ev.1.1 ∧ ev.1.2 ≤ w.2 ∧ w.2 ≤ ev.2.2).image Prod.snd
  let L : List ℝ := Ys.sort (· ≤ ·)
  have hmem_L (y : ℝ) : y ∈ L ↔ (ev.1.1, y) ∈ VH ∧ ev.1.2 ≤ y ∧ y ≤ ev.2.2 := by
    simp only [L, Finset.mem_sort, Ys, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨hwV, hwx, h1, h2⟩, rfl⟩
      have heq : (ev.1.1, w.2) = w := Prod.ext hwx.symm rfl
      rw [heq]; exact ⟨hwV, h1, h2⟩
    · rintro ⟨hV, h1, h2⟩; exact ⟨(ev.1.1, y), ⟨hV, rfl, h1, h2⟩, rfl⟩
  have hL_pt (i : ℕ) (hi : i < L.length) : (ev.1.1, L[i]) ∈ VH :=
    ((hmem_L L[i]).mp (List.getElem_mem hi)).1
  have hL_notSH (i : ℕ) (hi : i < L.length) : (⟨(ev.1.1, L[i]), hL_pt i hi⟩ : ↥VH) ∈ SHᶜ := by
    have hm := (hmem_L L[i]).mp (List.getElem_mem hi)
    exact hnotSH ⟨(ev.1.1, L[i]), hm.1⟩ rfl hm.2.1 hm.2.2
  have hL_step (i : ℕ) (hi : i + 1 < L.length) :
      ((axisSubdivGraph VH Eh Ev).induce SHᶜ).Adj
        ⟨⟨(ev.1.1, L[i]), hL_pt i (Nat.lt_of_succ_lt hi)⟩,
          hL_notSH i (Nat.lt_of_succ_lt hi)⟩
        ⟨⟨(ev.1.1, L[i + 1]), hL_pt (i + 1) hi⟩, hL_notSH (i + 1) hi⟩ := by
    have hi0 := Nat.lt_of_succ_lt hi
    refine Or.inr (Or.inr (Or.inl ⟨ev, hev, rfl, rfl,
      ((hmem_L L[i]).mp (List.getElem_mem hi0)).2.1, ?_,
      ((hmem_L L[i + 1]).mp (List.getElem_mem hi)).2.2, ?_⟩))
    · have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Ys (· ≤ ·))
        i (i + 1) hi0 hi (Nat.lt_succ_self i)
      have hne : L[i] ≠ L[i + 1] := fun h =>
        Nat.ne_of_lt (Nat.lt_succ_self i)
          ((List.Nodup.getElem_inj_iff (Finset.sort_nodup Ys (· ≤ ·))).mp h)
      exact lt_of_le_of_ne hle hne
    · intro w hwV hwx ⟨h1w, h2w⟩
      dsimp only [Function.Embedding.subtype_apply] at h1w h2w
      have hlo_w : ev.1.2 ≤ w.2 :=
        le_trans ((hmem_L L[i]).mp (List.getElem_mem hi0)).2.1 h1w.le
      have hhi_w : w.2 ≤ ev.2.2 :=
        le_trans h2w.le ((hmem_L L[i + 1]).mp (List.getElem_mem hi)).2.2
      have hweq : (ev.1.1, w.2) = w := Prod.ext hwx.symm rfl
      have hwL : w.2 ∈ L := (hmem_L w.2).mpr ⟨hweq.symm ▸ hwV, hlo_w, hhi_w⟩
      obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwL
      have hj1 : i < j := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · linarith [hjw, h1w]
        · have hle' : L[j] ≤ L[i] := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Ys (· ≤ ·))
            j i hj hi0 hlt'
          linarith [hjw, h1w]
      have hj2 : j < i + 1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · linarith [hjw, h2w]
        · have hle' : L[i + 1] ≤ L[j] :=
            List.pairwise_iff_getElem.mp (Finset.pairwise_sort Ys (· ≤ ·)) (i + 1) j hi hj hlt'
          linarith [hjw, h2w]
      omega
  have hL_reach (i j : ℕ) (hij : i ≤ j) (hj : j < L.length) :
      ((axisSubdivGraph VH Eh Ev).induce SHᶜ).Reachable
        ⟨⟨(ev.1.1, L[i]), hL_pt i (lt_of_le_of_lt hij hj)⟩, hL_notSH i (lt_of_le_of_lt hij hj)⟩
        ⟨⟨(ev.1.1, L[j]), hL_pt j hj⟩, hL_notSH j hj⟩ := by
    induction j with
    | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi0; exact Reachable.refl _
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt'
      · exact Reachable.refl _
      · exact (ih (Nat.le_of_lt_succ hlt') (Nat.lt_of_succ_lt hj)).trans
          (Adj.reachable (hL_step j hj))
  obtain ⟨i₁, hi₁, hli₁⟩ := List.mem_iff_getElem.mp ((hmem_L ev.1.2).mpr ⟨hu, le_rfl, hlt.le⟩)
  obtain ⟨i₂, hi₂, hli₂⟩ := List.mem_iff_getElem.mp ((hmem_L ev.2.2).mpr
    ⟨(Prod.ext hx rfl : (ev.1.1, ev.2.2) = ev.2).symm ▸ hv, hlt.le, le_rfl⟩)
  have hi_le : i₁ ≤ i₂ := by
    by_contra hgt; push Not at hgt
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Ys (· ≤ ·)) i₂ i₁ hi₂ hi₁ hgt
    linarith [hlt, hli₁, hli₂]
  have hR := hL_reach i₁ i₂ hi_le hi₂
  have heq1 : (⟨⟨(ev.1.1, L[i₁]), hL_pt i₁ hi₁⟩, hL_notSH i₁ hi₁⟩ : ↥SHᶜ) = ⟨u0, hu0⟩ :=
    Subtype.ext (Subtype.ext (Prod.ext rfl hli₁))
  have heq2 : (⟨⟨(ev.1.1, L[i₂]), hL_pt i₂ hi₂⟩, hL_notSH i₂ hi₂⟩ : ↥SHᶜ) = ⟨v0, hv0⟩ :=
    Subtype.ext (Subtype.ext (Prod.ext hx hli₂))
  rwa [heq1, heq2] at hR

/-- **Hereditary Balanced Separator for `exchangeGraph` (`main.tex:909-927`)**:
on any `k`-restricted instance and any subset `W` of vertices of `exchangeGraph inst R B`, the
induced subgraph on `W` admits a `3/4`-balanced separator `S ⊆ W` of size at most
`1512 * √(k + 1) * √|W|`. -/
theorem exchangeGraph_hereditary_separator (inst : AxisParallelInstance) {k : ℕ}
    (hk : IsKRestricted inst k) {R B : Finset (ℝ × ℝ)}
    (W : Finset ↥(R ∪ B)) :
    ∃ S : Finset ↥(R ∪ B), S ⊆ W ∧
      (S.card : ℝ) ≤ 1512 * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (W.card : ℝ) ∧
      ∀ C : ((exchangeGraph inst R B).induce {v : ↥(R ∪ B) | v ∈ W ∧ v ∉ S}).ConnectedComponent,
        ((Set.toFinite C.supp).toFinset.card : ℝ) ≤ (3 / 4 : ℝ) * (W.card : ℝ) := by
  classical
  by_cases hWempty : W = ∅
  · subst hWempty
    refine ⟨∅, Finset.Subset.refl _, by simp, fun C => ?_⟩
    obtain ⟨⟨v, hv, -⟩, _⟩ := C.nonempty_supp
    simp at hv
  have hWpos : 1 ≤ W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hWempty)
  let Wpts : Finset (ℝ × ℝ) := W.image Subtype.val
  have hWpts_card : Wpts.card = W.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hWpts_sub : Wpts ⊆ R ∪ B := by
    intro p hp
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
    exact v.2
  let Eh : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Wpts ×ˢ Wpts).filter fun e => HorExEdge inst R B e.1 e.2
  let Ev : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Wpts ×ˢ Wpts).filter fun e => VertExEdge inst R B e.1 e.2
  have hEh_card : Eh.card ≤ W.card := by
    rw [← hWpts_card]
    refine Finset.card_le_card_of_injOn Prod.fst
      (fun e he => (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1) ?_
    intro e₁ he₁ e₂ he₂ hfst
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    have hq₁U := hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).2
    have hq₂U := hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).2
    by_contra hne
    have hdisj := horExEdge_disj_open h1 h2
      (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1) hq₁U
      (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1) hq₂U
      (congrArg Prod.snd hfst) hne
    have hmin_gt : e₁.1.1 < min e₁.2.1 e₂.2.1 := lt_min h1.2.2.1 (hfst ▸ h2.2.2.1)
    let xmid := (e₁.1.1 + min e₁.2.1 e₂.2.1) / 2
    exact Set.disjoint_left.mp hdisj
      (show xmid ∈ Set.Ioo e₁.1.1 e₁.2.1 from
        ⟨by dsimp [xmid]; linarith, by dsimp [xmid]; linarith [min_le_left e₁.2.1 e₂.2.1]⟩)
      (show xmid ∈ Set.Ioo e₂.1.1 e₂.2.1 from
        ⟨by dsimp [xmid]; rw [← hfst]; linarith,
         by dsimp [xmid]; linarith [min_le_right e₁.2.1 e₂.2.1]⟩)
  let crosses (eh ev : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
    eh.1.1 < ev.1.1 ∧ ev.1.1 < eh.2.1 ∧ ev.1.2 < eh.1.2 ∧ eh.1.2 < ev.2.2
  let CrossPairs : Finset (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    (Eh ×ˢ Ev).filter fun pair => crosses pair.1 pair.2
  have hCross_per_eh (eh : (ℝ × ℝ) × (ℝ × ℝ)) (heh : eh ∈ Eh) :
      (Ev.filter fun ev => crosses eh ev).card ≤ k := by
    have hh := (Finset.mem_filter.mp heh).2
    obtain ⟨sh, hsh, hshp, hshq⟩ := hh.2.2.2.2
    obtain ⟨X, hXcard, hXcov⟩ := hk.1 sh hsh
    refine (Finset.card_le_card_of_injOn (fun ev => ev.1.1) ?_ ?_).trans hXcard
    · intro ev hev
      obtain ⟨hevEv, hcr⟩ := Finset.mem_filter.mp hev
      have hv := (Finset.mem_filter.mp hevEv).2
      obtain ⟨sv, hsv, hsvp, hsvq⟩ := hv.2.2.2.2
      have hxv : sv.x = ev.1.1 := hsvp.1.symm
      have hint : sh.intersectsVert sv :=
        ⟨by linarith [hshp.2.1, hcr.1, hxv],
         by linarith [hshq.2.2, hcr.2.1, hxv],
         by linarith [hsvp.2.1, hcr.2.2.1, hshp.1],
         by linarith [hsvq.2.2, hcr.2.2.2, hshp.1]⟩
      change ev.1.1 ∈ X
      rw [← hxv]; exact hXcov sv hsv hint
    · intro ev₁ hev₁ ev₂ hev₂ hxEq
      obtain ⟨hev₁Ev, hcr₁⟩ := Finset.mem_filter.mp hev₁
      obtain ⟨hev₂Ev, hcr₂⟩ := Finset.mem_filter.mp hev₂
      by_contra hne
      have hdisj := vertExEdge_disj_open
        (Finset.mem_filter.mp hev₁Ev).2 (Finset.mem_filter.mp hev₂Ev).2
        (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp hev₁Ev).1).1)
        (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp hev₁Ev).1).2)
        (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp hev₂Ev).1).1)
        (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp hev₂Ev).1).2)
        hxEq hne
      exact Set.disjoint_left.mp hdisj ⟨hcr₁.2.2.1, hcr₁.2.2.2⟩ ⟨hcr₂.2.2.1, hcr₂.2.2.2⟩
  have hCross_card : CrossPairs.card ≤ k * W.card := by
    have hsplit : CrossPairs.card = ∑ eh ∈ Eh, (Ev.filter fun ev => crosses eh ev).card := by
      simp only [CrossPairs, Finset.card_filter, Finset.sum_product]
    rw [hsplit]
    calc ∑ eh ∈ Eh, (Ev.filter fun ev => crosses eh ev).card
        ≤ ∑ _eh ∈ Eh, k := Finset.sum_le_sum hCross_per_eh
      _ = Eh.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ W.card * k := Nat.mul_le_mul_right k hEh_card
      _ = k * W.card := Nat.mul_comm _ _
  let CrossPts : Finset (ℝ × ℝ) := CrossPairs.image fun pair => (pair.2.1.1, pair.1.1.2)
  have hCrossPts_disj : Disjoint Wpts CrossPts := by
    rw [Finset.disjoint_left]
    intro p hpW hpC
    obtain ⟨⟨eh, ev⟩, hpair, hpeq⟩ := Finset.mem_image.mp hpC
    obtain ⟨hmem, hcr⟩ := Finset.mem_filter.mp hpair
    have heh := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
    have hp1 : p.1 = ev.1.1 := by rw [← hpeq]
    have hp2 : p.2 = eh.1.2 := by rw [← hpeq]
    exact heh.2.2.2.1 p (hWpts_sub hpW) hp2 ⟨hp1 ▸ hcr.1, hp1 ▸ hcr.2.1⟩
  let VH : Finset (ℝ × ℝ) := Wpts ∪ CrossPts
  have hVH_card : VH.card ≤ (k + 1) * W.card := by
    calc VH.card ≤ Wpts.card + CrossPts.card := Finset.card_union_le _ _
      _ ≤ W.card + CrossPairs.card := add_le_add hWpts_card.le Finset.card_image_le
      _ ≤ W.card + k * W.card := add_le_add le_rfl hCross_card
      _ = (k + 1) * W.card := by ring
  let H : SimpleGraph ↥VH := axisSubdivGraph VH Eh Ev
  have hH_W : H.IsWagnerPlanar :=
    axisSubdivGraph_isWagnerPlanar VH Eh Ev fun eh heh ev hev h1 h2 h3 h4 =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(eh, ev),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heh, hev⟩, ⟨h1, h2, h3, h4⟩⟩, rfl⟩)
  -- Apply the weighted Lipton–Tarjan planar separator theorem to `H` with unit weights on `Wpts`.
  let wH : ↥VH → ℕ := fun v => if v.1 ∈ Wpts then 1 else 0
  have hwH_sum : ∑ v : ↥VH, wH v = W.card := by
    rw [← hWpts_card]
    dsimp only [wH]
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro p hp; exact ⟨⟨p, Finset.mem_union_left _ hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hp⟩, rfl⟩
  obtain ⟨SHfin, hSHfin_card, hSH_bal⟩ := exists_weighted_planar_separator H hH_W wH
  let SH : Set ↥VH := (SHfin : Set ↥VH)
  let liftPt (z : ↥VH) : Finset ↥(R ∪ B) :=
    if h : z.1 ∈ Wpts then {⟨z.1, hWpts_sub h⟩}
    else
      if hC : ∃ pair ∈ CrossPairs, (pair.2.1.1, pair.1.1.2) = z.1 then
        let pair := hC.choose
        let hm := Finset.mem_product.mp (Finset.mem_filter.mp hC.choose_spec.1).1
        let hm1 := Finset.mem_product.mp (Finset.mem_filter.mp hm.1).1
        let hm2 := Finset.mem_product.mp (Finset.mem_filter.mp hm.2).1
        {⟨pair.1.1, hWpts_sub hm1.1⟩, ⟨pair.1.2, hWpts_sub hm1.2⟩,
         ⟨pair.2.1, hWpts_sub hm2.1⟩, ⟨pair.2.2, hWpts_sub hm2.2⟩}
      else ∅
  have hlift_sub (z : ↥VH) : liftPt z ⊆ W := by
    intro v hv
    dsimp only [liftPt] at hv
    split_ifs at hv with hw hC
    · simp only [Finset.mem_singleton] at hv
      obtain ⟨w, hwW, hwv⟩ := Finset.mem_image.mp hw
      have : v = w := Subtype.ext (by rw [hv, hwv])
      rwa [this]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      let hm := Finset.mem_product.mp (Finset.mem_filter.mp hC.choose_spec.1).1
      let hm1 := Finset.mem_product.mp (Finset.mem_filter.mp hm.1).1
      let hm2 := Finset.mem_product.mp (Finset.mem_filter.mp hm.2).1
      have hmemW {p : ℝ × ℝ} (hp : p ∈ Wpts) (hveq : v = ⟨p, hWpts_sub hp⟩) : v ∈ W := by
        obtain ⟨w, hwW, hwp⟩ := Finset.mem_image.mp hp
        have : v = w := Subtype.ext (by rw [hveq, hwp])
        rwa [this]
      rcases hv with h | h | h | h
      · exact hmemW hm1.1 h
      · exact hmemW hm1.2 h
      · exact hmemW hm2.1 h
      · exact hmemW hm2.2 h
    · simp at hv
  have hlift_card (z : ↥VH) : (liftPt z).card ≤ 4 := by
    dsimp only [liftPt]
    split_ifs
    · simp
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    · simp
  let SG : Finset ↥(R ∪ B) := SHfin.biUnion liftPt
  have hSG_sub : SG ⊆ W := Finset.biUnion_subset.mpr fun z _ => hlift_sub z
  have hSG_card : (SG.card : ℝ) ≤ 1512 * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (W.card : ℝ) := by
    have h1 : SG.card ≤ 4 * SHfin.card := by
      calc SG.card ≤ ∑ z ∈ SHfin, (liftPt z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ SHfin, 4 := Finset.sum_le_sum fun z _ => hlift_card z
        _ = 4 * SHfin.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hVH_r : (Fintype.card ↥VH : ℝ) ≤ ((k : ℝ) + 1) * (W.card : ℝ) := by
      rw [Fintype.card_coe]; exact_mod_cast hVH_card
    have hsqrt_le : Real.sqrt (Fintype.card ↥VH : ℝ) ≤
        Real.sqrt ((k : ℝ) + 1) * Real.sqrt (W.card : ℝ) := by
      calc Real.sqrt (Fintype.card ↥VH : ℝ)
          ≤ Real.sqrt (((k : ℝ) + 1) * (W.card : ℝ)) := Real.sqrt_le_sqrt hVH_r
        _ = Real.sqrt ((k : ℝ) + 1) * Real.sqrt (W.card : ℝ) := Real.sqrt_mul (by positivity) _
    have h1r : (SG.card : ℝ) ≤ 4 * (SHfin.card : ℝ) := by exact_mod_cast h1
    have hnn : 0 ≤ Real.sqrt ((k : ℝ) + 1) * Real.sqrt (W.card : ℝ) := by positivity
    nlinarith
  have hreach_hor {eh : (ℝ × ℝ) × (ℝ × ℝ)} (heh : eh ∈ Eh)
      (hp_not : ⟨eh.1, hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp heh).1).1⟩ ∉ SG)
      (hq_not : ⟨eh.2, hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp heh).1).2⟩ ∉ SG) :
      let u0 : ↥VH := ⟨eh.1, Finset.mem_union_left _
        (Finset.mem_product.mp (Finset.mem_filter.mp heh).1).1⟩
      let v0 : ↥VH := ⟨eh.2, Finset.mem_union_left _
        (Finset.mem_product.mp (Finset.mem_filter.mp heh).1).2⟩
      ∃ (hu0 : u0 ∈ SHᶜ) (hv0 : v0 ∈ SHᶜ),
        (H.induce SHᶜ).Reachable ⟨u0, hu0⟩ ⟨v0, hv0⟩ := by
    have hhe := (Finset.mem_filter.mp heh).2
    refine axisSubdivGraph_reach_hor heh hhe.2.1 hhe.2.2.1
      (Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp heh).1).1)
      (Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp heh).1).2)
      fun w hwy hlo hhi hwSH => ?_
    have hwfin : w ∈ SHfin := hwSH
    by_cases hwW : w.1 ∈ Wpts
    · have hweq : w.1 = eh.1 ∨ w.1 = eh.2 := by
        rcases eq_or_lt_of_le hlo with h1 | h1
        · exact Or.inl (Prod.ext h1.symm hwy)
        · rcases eq_or_lt_of_le hhi with h2 | h2
          · exact Or.inr (Prod.ext h2 (hwy.trans hhe.2.1))
          · exact absurd ⟨h1, h2⟩ (hhe.2.2.2.1 w.1 (hWpts_sub hwW) hwy)
      rcases hweq with h1 | h2
      · apply hp_not
        refine Finset.mem_biUnion.mpr ⟨w, hwfin, ?_⟩
        dsimp only [liftPt]; rw [dite_eq_left hwW, Finset.mem_singleton]
        exact Subtype.ext h1.symm
      · apply hq_not
        refine Finset.mem_biUnion.mpr ⟨w, hwfin, ?_⟩
        dsimp only [liftPt]; rw [dite_eq_left hwW, Finset.mem_singleton]
        exact Subtype.ext h2.symm
    · have hwC : w.1 ∈ CrossPts := (Finset.mem_union.mp w.2).resolve_left hwW
      have hC : ∃ pair ∈ CrossPairs, (pair.2.1.1, pair.1.1.2) = w.1 := Finset.mem_image.mp hwC
      have hpair_eq : hC.choose.1 = eh := by
        obtain ⟨hmem_p, hcr_p⟩ := Finset.mem_filter.mp hC.choose_spec.1
        have heh' := (Finset.mem_product.mp hmem_p).1
        have hxy := Prod.ext_iff.mp hC.choose_spec.2
        have hx' : hC.choose.2.1.1 = w.1.1 := hxy.1
        have hy' : hC.choose.1.1.2 = eh.1.2 := hxy.2.trans hwy
        by_contra hne
        have hdisj := horExEdge_disj_open
          (Finset.mem_filter.mp heh').2 hhe
          (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp heh').1).1)
          (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp heh').1).2)
          (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp heh).1).1)
          (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp heh).1).2) hy' hne
        have hw_gt : eh.1.1 < w.1.1 := lt_of_le_of_ne hlo fun h =>
          hwW (Prod.ext h.symm hwy ▸ (Finset.mem_product.mp (Finset.mem_filter.mp heh).1).1)
        have hw_lt : w.1.1 < eh.2.1 := lt_of_le_of_ne hhi fun h =>
          hwW (Prod.ext h (hwy.trans hhe.2.1) ▸
            (Finset.mem_product.mp (Finset.mem_filter.mp heh).1).2)
        exact Set.disjoint_left.mp hdisj ⟨hx' ▸ hcr_p.1, hx' ▸ hcr_p.2.1⟩ ⟨hw_gt, hw_lt⟩
      apply hp_not
      refine Finset.mem_biUnion.mpr ⟨w, hwfin, ?_⟩
      dsimp only [liftPt]; rw [dite_eq_right hwW, dite_eq_left hC]
      simp [hpair_eq]
  have hreach_vert {ev : (ℝ × ℝ) × (ℝ × ℝ)} (hev : ev ∈ Ev)
      (hp_not : ⟨ev.1, hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp hev).1).1⟩ ∉ SG)
      (hq_not : ⟨ev.2, hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp hev).1).2⟩ ∉ SG) :
      let u0 : ↥VH := ⟨ev.1, Finset.mem_union_left _
        (Finset.mem_product.mp (Finset.mem_filter.mp hev).1).1⟩
      let v0 : ↥VH := ⟨ev.2, Finset.mem_union_left _
        (Finset.mem_product.mp (Finset.mem_filter.mp hev).1).2⟩
      ∃ (hu0 : u0 ∈ SHᶜ) (hv0 : v0 ∈ SHᶜ),
        (H.induce SHᶜ).Reachable ⟨u0, hu0⟩ ⟨v0, hv0⟩ := by
    have hve := (Finset.mem_filter.mp hev).2
    refine axisSubdivGraph_reach_vert hev hve.2.1 hve.2.2.1
      (Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp hev).1).1)
      (Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp hev).1).2)
      fun w hwx hlo hhi hwSH => ?_
    have hwfin : w ∈ SHfin := hwSH
    by_cases hwW : w.1 ∈ Wpts
    · have hweq : w.1 = ev.1 ∨ w.1 = ev.2 := by
        rcases eq_or_lt_of_le hlo with h1 | h1
        · exact Or.inl (Prod.ext hwx h1.symm)
        · rcases eq_or_lt_of_le hhi with h2 | h2
          · exact Or.inr (Prod.ext (hwx.trans hve.2.1) h2)
          · exact absurd ⟨h1, h2⟩ (hve.2.2.2.1 w.1 (hWpts_sub hwW) hwx)
      rcases hweq with h1 | h2
      · apply hp_not
        refine Finset.mem_biUnion.mpr ⟨w, hwfin, ?_⟩
        dsimp only [liftPt]; rw [dite_eq_left hwW, Finset.mem_singleton]
        exact Subtype.ext h1.symm
      · apply hq_not
        refine Finset.mem_biUnion.mpr ⟨w, hwfin, ?_⟩
        dsimp only [liftPt]; rw [dite_eq_left hwW, Finset.mem_singleton]
        exact Subtype.ext h2.symm
    · have hwC : w.1 ∈ CrossPts := (Finset.mem_union.mp w.2).resolve_left hwW
      have hC : ∃ pair ∈ CrossPairs, (pair.2.1.1, pair.1.1.2) = w.1 := Finset.mem_image.mp hwC
      have hpair_eq : hC.choose.2 = ev := by
        obtain ⟨hmem_p, hcr_p⟩ := Finset.mem_filter.mp hC.choose_spec.1
        have hev' := (Finset.mem_product.mp hmem_p).2
        have hxy := Prod.ext_iff.mp hC.choose_spec.2
        have hx' : hC.choose.2.1.1 = ev.1.1 := hxy.1.trans hwx
        have hy' : hC.choose.1.1.2 = w.1.2 := hxy.2
        by_contra hne
        have hdisj := vertExEdge_disj_open
          (Finset.mem_filter.mp hev').2 hve
          (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp hev').1).1)
          (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp hev').1).2)
          (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp hev).1).1)
          (hWpts_sub (Finset.mem_product.mp (Finset.mem_filter.mp hev).1).2) hx' hne
        have hw_gt : ev.1.2 < w.1.2 := lt_of_le_of_ne hlo fun h =>
          hwW (Prod.ext hwx h.symm ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hev).1).1)
        have hw_lt : w.1.2 < ev.2.2 := lt_of_le_of_ne hhi fun h =>
          hwW (Prod.ext (hwx.trans hve.2.1) h ▸
            (Finset.mem_product.mp (Finset.mem_filter.mp hev).1).2)
        exact Set.disjoint_left.mp hdisj ⟨hy' ▸ hcr_p.2.2.1, hy' ▸ hcr_p.2.2.2⟩ ⟨hw_gt, hw_lt⟩
      apply hp_not
      refine Finset.mem_biUnion.mpr ⟨w, hwfin, ?_⟩
      dsimp only [liftPt]; rw [dite_eq_right hwW, dite_eq_left hC]
      simp [hpair_eq]
  refine ⟨SG, hSG_sub, hSG_card, fun C => ?_⟩
  let emb (v : {v : ↥(R ∪ B) // v ∈ W ∧ v ∉ SG}) : ↥SHᶜ :=
    ⟨⟨v.1.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ v.2.1)⟩, fun hSH => by
      have hw : v.1.1 ∈ Wpts := Finset.mem_image_of_mem _ v.2.1
      apply v.2.2
      refine Finset.mem_biUnion.mpr ⟨⟨v.1.1, Finset.mem_union_left _ hw⟩, hSH, ?_⟩
      dsimp only [liftPt]; rw [dite_eq_left hw, Finset.mem_singleton]⟩
  have hemb_adj : ∀ u v : {v : ↥(R ∪ B) // v ∈ W ∧ v ∉ SG},
      ((exchangeGraph inst R B).induce {v | v ∈ W ∧ v ∉ SG}).Adj u v →
      (H.induce SHᶜ).Reachable (emb u) (emb v) := by
    intro u v hadj
    rcases hadj with hh | hh | hv | hv
    · have heh : (u.1.1, v.1.1) ∈ Eh := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ u.2.1,
          Finset.mem_image_of_mem _ v.2.1⟩, hh⟩
      obtain ⟨_, _, hr⟩ := hreach_hor heh u.2.2 v.2.2
      exact hr
    · have heh : (v.1.1, u.1.1) ∈ Eh := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ v.2.1,
          Finset.mem_image_of_mem _ u.2.1⟩, hh⟩
      obtain ⟨_, _, hr⟩ := hreach_hor heh v.2.2 u.2.2
      exact hr.symm
    · have hev : (u.1.1, v.1.1) ∈ Ev := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ u.2.1,
          Finset.mem_image_of_mem _ v.2.1⟩, hv⟩
      obtain ⟨_, _, hr⟩ := hreach_vert hev u.2.2 v.2.2
      exact hr
    · have hev : (v.1.1, u.1.1) ∈ Ev := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mp (Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ v.2.1, Finset.mem_image_of_mem _ u.2.1⟩) |>
          fun h => Finset.mem_product.mpr h, hv⟩
      obtain ⟨_, _, hr⟩ := hreach_vert hev v.2.2 u.2.2
      exact hr.symm
  have hemb_reach : ∀ u v : {v : ↥(R ∪ B) // v ∈ W ∧ v ∉ SG},
      ((exchangeGraph inst R B).induce {v | v ∈ W ∧ v ∉ SG}).Reachable u v →
      (H.induce SHᶜ).Reachable (emb u) (emb v) := by
    intro u v ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | cons hadj _ ih => exact (hemb_adj _ _ hadj).trans ih
  obtain ⟨u₀, hu₀C⟩ := C.nonempty_supp
  let CH : (H.induce SHᶜ).ConnectedComponent := (H.induce SHᶜ).connectedComponentMk (emb u₀)
  have hemb_inj : Function.Injective emb := fun v₁ v₂ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥SHᶜ => z.1.1) h))
  have hC_le_w : (Set.toFinite C.supp).toFinset.card ≤
      ∑ u ∈ (Set.toFinite CH.supp).toFinset, wH u.1 := by
    have himg_sub : (Set.toFinite C.supp).toFinset.image emb ⊆ (Set.toFinite CH.supp).toFinset := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      have hvC : ((exchangeGraph inst R B).induce {v | v ∈ W ∧
        v ∉ SG}).connectedComponentMk v = C :=
        (Set.Finite.mem_toFinset _).mp hv
      have hreach : ((exchangeGraph inst R B).induce {v | v ∈ W ∧ v ∉ SG}).Reachable u₀ v :=
        ConnectedComponent.exact (hu₀C.trans hvC.symm)
      exact (Set.Finite.mem_toFinset _).mpr (ConnectedComponent.sound (hemb_reach u₀ v hreach).symm)
    calc (Set.toFinite C.supp).toFinset.card
        = ((Set.toFinite C.supp).toFinset.image emb).card :=
            (Finset.card_image_of_injective _ hemb_inj).symm
      _ = ∑ u ∈ (Set.toFinite C.supp).toFinset.image emb, wH u.1 := by
            rw [Finset.card_eq_sum_ones]
            refine Finset.sum_congr rfl fun u hu => ?_
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
            dsimp only [wH, emb]
            rw [ite_eq_left (Finset.mem_image_of_mem _ v.2.1)]
      _ ≤ ∑ u ∈ (Set.toFinite CH.supp).toFinset, wH u.1 := Finset.sum_le_sum_of_subset himg_sub
  have hbal_CH := hSH_bal CH
  rw [hwH_sum] at hbal_CH
  change 3 * ∑ u ∈ (Set.toFinite CH.supp).toFinset, wH u.1 ≤ 2 * W.card at hbal_CH
  have hnat : 3 * (Set.toFinite C.supp).toFinset.card ≤ 2 * W.card := by omega
  have hr : 3 * ((Set.toFinite C.supp).toFinset.card : ℝ) ≤ 2 * (W.card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Lemma `lem:exchange` (`main.tex:887-927`)**: for any `k`-restricted instance and two disjoint
hitting sets `R` and `B`, there exists a bipartite local-exchange graph `G` on `R ∪ B` satisfying
both the local-exchange property and the hereditary `O(√(k+1) √n)` balanced-separator property. -/
theorem exchange_graph_exists (inst : AxisParallelInstance) {k : ℕ}
    (hk : IsKRestricted inst k) {R B : Finset (ℝ × ℝ)}
    (hdisj : Disjoint R B) (hR : inst.IsHittingSet R) (hB : inst.IsHittingSet B) :
    ∃ G : SimpleGraph ↥(R ∪ B),
      (∀ u v, G.Adj u v → (u.1 ∈ R ∧ v.1 ∈ B) ∨ (u.1 ∈ B ∧ v.1 ∈ R)) ∧
      (∀ R' : Finset (ℝ × ℝ),
        let nbrs : Finset (ℝ × ℝ) := by
          classical
          exact B.filter fun b => ∃ r ∈ R',
            ∃ (hr : r ∈ R ∪ B) (hb : b ∈ R ∪ B), G.Adj ⟨r, hr⟩ ⟨b, hb⟩
        inst.IsHittingSet ((R \ R') ∪ nbrs)) ∧
      (∀ W : Finset ↥(R ∪ B), ∃ S : Finset ↥(R ∪ B), S ⊆ W ∧
        (S.card : ℝ) ≤ 1512 * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (W.card : ℝ) ∧
        ∀ C : (G.induce {v : ↥(R ∪ B) | v ∈ W ∧ v ∉ S}).ConnectedComponent,
          ((Set.toFinite C.supp).toFinset.card : ℝ) ≤ (3 / 4 : ℝ) * (W.card : ℝ)) :=
  ⟨exchangeGraph inst R B,
   fun _ _ h => exchangeGraph_bipartite inst h,
   fun R' => exchangeGraph_local_exchange inst hdisj hR hB R',
   fun W => exchangeGraph_hereditary_separator inst hk W⟩

end Papers.arxiv_2605_14499
