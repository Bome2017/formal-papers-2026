module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Chiu, David Eppstein, Michael T.
   Goodrich, Songyu Liu, "Layer-Respecting Linear Graph Layouts", arXiv:2607.06968,
   https://arxiv.org/abs/2607.06968. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2607_06968.BFSAlgorithm
public import Papers.arxiv_2607_06968.DPFramework
public import Papers.arxiv_2607_06968.Drawings
public import Papers.arxiv_2607_06968.Layering

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Timed Edge-Pair Counters and Layer/Edge Extraction

This module provides the `Cslib.Algorithms.Lean.TimeM`-instrumented edge-pair crossing counters,
rank-table writers, and `O(w * n)` per-layer vertex/edge bucketing routines used to connect
`DPFramework` to the geometric crossing counts of Chiu, Eppstein, Goodrich, and Liu,
*Layer-Respecting Linear Graph Layouts* (`arXiv:2607.06968`,
`main.tex`).

## Main definitions

- `countAgainstM`, `withinCrossCountM`, `betweenCrossCountM`: timed crossing pair counters.
- `writeRanksM`: `O(w)` local rank-table writer.
- `bucketVertsM`, `bucketEdgesM`: `O(n)` and `O(w * n)` per-layer vertex and edge extractors.
- `permListToLayerEquiv`: conversion between layer permutation lists and `LayerOrdering` bijections.

## Main results

- `withinCrossCountM_layerEdges_eq`, `betweenCrossCountM_layerEdges_eq`: exact agreement between
  timed edge-pair loops and `withinPairCount` / `betweenPairCount` on `L.layerEdgeFinset`.
- `bucketVertsM_spec`, `bucketEdgesM_spec`, `bucketEdgesM_time_le`: exact specification and
  `O(w * n)` runtime bound for layer/edge extraction.
-/

public section

namespace Papers.arxiv_2607_06968

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### Timed edge-pair crossing counters -/

section PairCounters

/-- Count elements `b ∈ xs` with `pred a b = true`, ticking `1` per element. -/
def countAgainstM {α : Type*} (pred : α → α → Bool) (a : α) : List α → TimeM ℕ ℕ
  | [] => do ✓ (pure 0)
  | b :: bs => do
      ✓ (do
        let rest ← countAgainstM pred a bs
        pure ((if pred a b then 1 else 0) + rest))

theorem countAgainstM_ret {α : Type*} (pred : α → α → Bool) (a : α) (xs : List α) :
    (countAgainstM pred a xs).ret = (xs.filter (fun b ↦ pred a b)).length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp only [countAgainstM, ret_bind, ret_pure, List.filter_cons, ih]
      cases pred a b <;> simp [add_comm]

theorem countAgainstM_time {α : Type*} (pred : α → α → Bool) (a : α) (xs : List α) :
    (countAgainstM pred a xs).time = xs.length + 1 := by
  induction xs with
  | nil => simp [countAgainstM]
  | cons b bs ih =>
      simp only [countAgainstM, List.length_cons, time_bind, time_tick, time_pure, add_zero, ih]
      omega

/-- Count unordered pairs `{a, b}` in `xs` satisfying `pred a b = true`, ticking `O(|xs|^2)`. -/
def withinCrossCountM {α : Type*} (pred : α → α → Bool) : List α → TimeM ℕ ℕ
  | [] => do ✓ (pure 0)
  | a :: xs => do
      ✓ (do
        let c₁ ← countAgainstM pred a xs
        let c₂ ← withinCrossCountM pred xs
        pure (c₁ + c₂))

theorem withinCrossCountM_time_le {α : Type*} (pred : α → α → Bool) (xs : List α) :
    (withinCrossCountM pred xs).time ≤ xs.length ^ 2 + 2 * xs.length + 1 := by
  induction xs with
  | nil => simp [withinCrossCountM]
  | cons a xs ih =>
      simp only [withinCrossCountM, List.length_cons, time_bind, time_tick, time_pure, add_zero,
        countAgainstM_time]
      nlinarith

theorem withinCrossCountM_ret_eq_withinPairCount {α : Type*} [Fintype α] [DecidableEq α]
    (pred : α → α → Bool) (R : α → α → Prop) (hsymm : Std.Symm R) (hirr : Std.Irrefl R)
    (hpred : ∀ a b, pred a b = true ↔ R a b) (xs : List α) (hnodup : xs.Nodup) :
    (withinCrossCountM pred xs).ret = withinPairCount xs.toFinset R hsymm := by
  classical
  induction xs with
  | nil =>
      simp only [withinCrossCountM, ret_bind, ret_pure, List.toFinset_nil]
      exact (withinPairCount_empty R hsymm).symm
  | cons a xs ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨ha_not, hxs_nodup⟩
      simp only [withinCrossCountM, ret_bind, ret_pure, countAgainstM_ret, List.toFinset_cons]
      rw [ih hxs_nodup, withinPairCount_insert (by simpa using ha_not) R hsymm hirr, add_comm]
      congr 1
      have hfilt_nodup : (xs.filter (fun b ↦ pred a b)).Nodup := hxs_nodup.filter _
      rw [← List.toFinset_card_of_nodup hfilt_nodup]
      congr 1
      ext b
      simp [List.mem_toFinset, hpred]

/-- Count ordered cross-pairs `(a, b) ∈ xs × ys` with `pred a b = true`,
ticking `O(|xs| * |ys|)`. -/
def betweenCrossCountM {α : Type*} (pred : α → α → Bool) : List α → List α → TimeM ℕ ℕ
  | [], _ => do ✓ (pure 0)
  | a :: xs, ys => do
      ✓ (do
        let c₁ ← countAgainstM pred a ys
        let c₂ ← betweenCrossCountM pred xs ys
        pure (c₁ + c₂))

theorem betweenCrossCountM_time_le {α : Type*} (pred : α → α → Bool) (xs ys : List α) :
    (betweenCrossCountM pred xs ys).time ≤ 1 + xs.length * (ys.length + 2) := by
  induction xs with
  | nil => simp [betweenCrossCountM]
  | cons a xs ih =>
      simp only [betweenCrossCountM, List.length_cons, time_bind, time_tick, time_pure, add_zero,
        countAgainstM_time]
      nlinarith

theorem betweenCrossCountM_ret_eq_betweenPairCount {α : Type*} [DecidableEq α]
    (pred : α → α → Bool) (R : α → α → Prop)
    (hpred : ∀ a b, pred a b = true ↔ R a b)
    (xs ys : List α) (hxs : xs.Nodup) (hys : ys.Nodup) :
    (betweenCrossCountM pred xs ys).ret = betweenPairCount xs.toFinset ys.toFinset R := by
  classical
  rw [betweenPairCount_eq_sum_card_filter]
  induction xs with
  | nil =>
      simp [betweenCrossCountM]
  | cons a xs ih =>
      rw [List.nodup_cons] at hxs
      rcases hxs with ⟨ha_not, hxs'⟩
      simp only [betweenCrossCountM, ret_bind, ret_pure, countAgainstM_ret, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using ha_not), ih hxs']
      congr 1
      have hfilt_nodup : (ys.filter (fun b ↦ pred a b)).Nodup := hys.filter _
      rw [← List.toFinset_card_of_nodup hfilt_nodup]
      congr 1
      ext b
      simp [List.mem_toFinset, hpred]

end PairCounters

/-! ### Timed layer/edge bucketing and rank-table construction -/

section LayerExtraction

/-- Write `offset + idx` for each vertex in `vs` into a rank table, ticking `1` per vertex. -/
def writeRanksM {n : ℕ} (offset : ℕ) :
    List (Fin n) → (Fin n → ℕ) → TimeM ℕ (Fin n → ℕ)
  | [], tbl => do ✓ (pure tbl)
  | v :: vs, tbl => do
      ✓ (writeRanksM (offset + 1) vs (fun x ↦ if x = v then offset else tbl x))

theorem writeRanksM_time {n : ℕ} (offset : ℕ) (vs : List (Fin n)) (tbl : Fin n → ℕ) :
    (writeRanksM offset vs tbl).time = vs.length + 1 := by
  induction vs generalizing offset tbl with
  | nil => simp [writeRanksM]
  | cons v vs ih =>
      simp only [writeRanksM, List.length_cons, time_bind, time_tick, ih]
      omega

theorem writeRanksM_ret_mem {n : ℕ} (offset : ℕ) (vs : List (Fin n)) (tbl : Fin n → ℕ)
    (hnodup : vs.Nodup) {x : Fin n} (hx : x ∈ vs) :
    (writeRanksM offset vs tbl).ret x = offset + vs.idxOf x := by
  induction vs generalizing offset tbl with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons v vs ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hv_not, hvs⟩
      simp only [writeRanksM, ret_bind]
      by_cases hxv : x = v
      · subst hxv
        have hpres : ∀ (o : ℕ) (ws : List (Fin n)) (t : Fin n → ℕ),
            x ∉ ws → (writeRanksM o ws t).ret x = t x := by
          intro o ws
          induction ws generalizing o with
          | nil => intro t _; rfl
          | cons w ws' ihw =>
              intro t hnot
              have hxw : x ≠ w := fun h ↦ hnot (h ▸ List.mem_cons_self)
              have hnot' : x ∉ ws' := fun h ↦ hnot (List.mem_cons_of_mem w h)
              simp only [writeRanksM, ret_bind]
              rw [ihw (o + 1) _ hnot']
              simp [hxw]
        rw [hpres (offset + 1) vs _ hv_not]
        simp
      · have hx' : x ∈ vs := (List.mem_cons.mp hx).resolve_left hxv
        rw [ih (offset + 1) _ hvs hx', List.idxOf_cons_ne _ (Ne.symm hxv)]
        omega

theorem writeRanksM_ret_not_mem {n : ℕ} (offset : ℕ) (vs : List (Fin n)) (tbl : Fin n → ℕ)
    {x : Fin n} (hx : x ∉ vs) :
    (writeRanksM offset vs tbl).ret x = tbl x := by
  induction vs generalizing offset tbl with
  | nil => rfl
  | cons v vs ih =>
      have hxv : x ≠ v := fun h ↦ hx (h ▸ List.mem_cons_self)
      have hx' : x ∉ vs := fun h ↦ hx (List.mem_cons_of_mem v h)
      simp only [writeRanksM, ret_bind]
      rw [ih (offset + 1) _ hx']
      simp [hxv]

/-- Bucket vertices of `vs` into layer lists in `TimeM ℕ`. -/
def bucketVertsAuxM {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G) :
    List (Fin n) → (Fin L.height → List (Fin n)) → TimeM ℕ (Fin L.height → List (Fin n))
  | [], acc => do ✓ (pure acc)
  | v :: vs, acc => do
      ✓ (bucketVertsAuxM L vs (fun i ↦ if i = L.layer v then v :: acc i else acc i))

/-- Partition `Fin n` into per-layer vertex lists in `O(n)` time. -/
def bucketVertsM {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G) :
    TimeM ℕ (Fin L.height → List (Fin n)) :=
  bucketVertsAuxM L (List.finRange n) (fun _ ↦ [])

private lemma bucketVertsAuxM_time {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (vs : List (Fin n)) (acc : Fin L.height → List (Fin n)) :
    (bucketVertsAuxM L vs acc).time = vs.length + 1 := by
  induction vs generalizing acc with
  | nil => simp [bucketVertsAuxM]
  | cons v vs ih =>
      simp only [bucketVertsAuxM, List.length_cons, time_bind, time_tick, ih]
      omega

theorem bucketVertsM_time {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G) :
    (bucketVertsM L).time = n + 1 := by
  simp [bucketVertsM, bucketVertsAuxM_time]

private lemma bucketVertsAuxM_spec {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (vs : List (Fin n)) (acc : Fin L.height → List (Fin n))
    (hvs : vs.Nodup)
    (hacc_nodup : ∀ i, (acc i).Nodup)
    (hdisj : ∀ i, ∀ v ∈ vs, v ∉ acc i) :
    let res := (bucketVertsAuxM L vs acc).ret
    (∀ i, (res i).Nodup) ∧
    (∀ i v, v ∈ res i ↔ v ∈ acc i ∨ (v ∈ vs ∧ L.layer v = i)) := by
  induction vs generalizing acc with
  | nil =>
      refine ⟨hacc_nodup, fun i v ↦ by simp [bucketVertsAuxM]⟩
  | cons v vs ih =>
      rw [List.nodup_cons] at hvs
      rcases hvs with ⟨hv_not, hvs'⟩
      simp only [bucketVertsAuxM, ret_bind]
      let acc' : Fin L.height → List (Fin n) :=
        fun i ↦ if i = L.layer v then v :: acc i else acc i
      have hacc'_nodup : ∀ i, (acc' i).Nodup := by
        intro i
        dsimp only [acc']
        split_ifs
        · exact List.nodup_cons.mpr ⟨hdisj i v List.mem_cons_self, hacc_nodup i⟩
        · exact hacc_nodup i
      have hdisj' : ∀ i, ∀ w ∈ vs, w ∉ acc' i := by
        intro i w hw
        have hne : w ≠ v := fun h ↦ hv_not (h ▸ hw)
        dsimp only [acc']
        split_ifs
        · simp [hne, hdisj i w (List.mem_cons_of_mem v hw)]
        · exact hdisj i w (List.mem_cons_of_mem v hw)
      obtain ⟨hn, hm⟩ := ih acc' hvs' hacc'_nodup hdisj'
      refine ⟨hn, fun i w ↦ ?_⟩
      rw [hm i w]
      dsimp only [acc']
      by_cases hi : i = L.layer v
      · subst hi
        simp only [↓reduceIte, List.mem_cons]
        constructor
        · rintro ((rfl | hw) | ⟨hws, hl⟩)
          · exact Or.inr ⟨Or.inl rfl, rfl⟩
          · exact Or.inl hw
          · exact Or.inr ⟨Or.inr hws, hl⟩
        · rintro (hw | ⟨hws, hl⟩)
          · exact Or.inl (Or.inr hw)
          · rcases hws with rfl | hws'
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hws', hl⟩
      · simp only [hi, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (hw | ⟨hws, hl⟩)
          · exact Or.inl hw
          · exact Or.inr ⟨Or.inr hws, hl⟩
        · rintro (hw | ⟨rfl | hws', hl⟩)
          · exact Or.inl hw
          · exact False.elim (hi hl.symm)
          · exact Or.inr ⟨hws', hl⟩

/-- Exact specification of `bucketVertsM`: duplicate-free per-layer vertex lists matching
`L.layerFinset i`. -/
theorem bucketVertsM_spec {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G) (i : Fin L.height) :
    ((bucketVertsM L).ret i).Nodup ∧
    (∀ v : Fin n, v ∈ (bucketVertsM L).ret i ↔ L.layer v = i) ∧
    ((bucketVertsM L).ret i).length = (L.layerFinset i).card := by
  obtain ⟨hn, hm⟩ := bucketVertsAuxM_spec L (List.finRange n) (fun _ ↦ [])
    (List.nodup_finRange n) (fun _ ↦ List.nodup_nil) (fun _ _ _ ↦ List.not_mem_nil)
  have hmem : ∀ v : Fin n, v ∈ (bucketVertsM L).ret i ↔ L.layer v = i := by
    intro v
    have h := hm i v
    simpa [bucketVertsM] using h
  have hnodup_i : ((bucketVertsM L).ret i).Nodup := hn i
  refine ⟨hnodup_i, hmem, ?_⟩
  have hfin : ((bucketVertsM L).ret i).toFinset = L.layerFinset i := by
    ext v
    rw [List.mem_toFinset, L.mem_layerFinset_iff]
    exact hmem v
  rw [← hfin, List.toFinset_card_of_nodup hnodup_i]

/-- Bucket incident canonical edges `(u, v)` (`u < v`) from `nbrs` into per-layer edge lists. -/
def bucketAdjEdgesM {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G) (u : Fin n) :
    List (Fin n) → (Fin L.height → List (Fin n × Fin n)) →
      TimeM ℕ (Fin L.height → List (Fin n × Fin n))
  | [], acc => do ✓ (pure acc)
  | v :: vs, acc => do
      ✓ (if u.val < v.val then
          let idx := max (L.layer u) (L.layer v)
          bucketAdjEdgesM L u vs (fun i ↦ if i = idx then (u, v) :: acc i else acc i)
        else
          bucketAdjEdgesM L u vs acc)

/-- Bucket all canonical oriented edges `(u, v)` (`u < v`) across a list of source vertices `us`. -/
def bucketEdgesAuxM {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (adj : Fin n → List (Fin n)) :
    List (Fin n) → (Fin L.height → List (Fin n × Fin n)) →
      TimeM ℕ (Fin L.height → List (Fin n × Fin n))
  | [], acc => do ✓ (pure acc)
  | u :: us, acc => do
      ✓ (do
        let acc₁ ← bucketAdjEdgesM L u (adj u) acc
        bucketEdgesAuxM L adj us acc₁)

/-- Extract per-layer duplicate-free lists of canonical edges `(u, v)` (`u < v`, `G.Adj u v`,
`max (L.layer u) (L.layer v) = i`) in `O(w * n)` time. -/
def bucketEdgesM {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (adj : Fin n → List (Fin n)) : TimeM ℕ (Fin L.height → List (Fin n × Fin n)) :=
  bucketEdgesAuxM L adj (List.finRange n) (fun _ ↦ [])

private lemma bucketAdjEdgesM_time {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (u : Fin n) (vs : List (Fin n)) (acc : Fin L.height → List (Fin n × Fin n)) :
    (bucketAdjEdgesM L u vs acc).time = vs.length + 1 := by
  induction vs generalizing acc with
  | nil => simp [bucketAdjEdgesM]
  | cons v vs ih =>
      simp only [bucketAdjEdgesM, List.length_cons, time_bind, time_tick]
      split_ifs <;> simp [ih] <;> omega

private lemma bucketEdgesAuxM_time {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (adj : Fin n → List (Fin n)) (us : List (Fin n))
    (acc : Fin L.height → List (Fin n × Fin n)) :
    (bucketEdgesAuxM L adj us acc).time =
      1 + 2 * us.length + (us.map (fun u ↦ (adj u).length)).sum := by
  induction us generalizing acc with
  | nil => simp [bucketEdgesAuxM]
  | cons u us ih =>
      simp only [bucketEdgesAuxM, List.length_cons, List.map_cons, List.sum_cons,
        time_bind, time_tick, bucketAdjEdgesM_time, ih]
      omega

/-- Exact `O(w * n)` runtime bound for `bucketEdgesM` (for `n ≥ 1`). -/
theorem bucketEdgesM_time_le {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (L : Layering G) {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) :
    (bucketEdgesM L adj).time ≤ 6 * L.width * n := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hw : 1 ≤ L.width := L.one_le_width
  simp only [bucketEdgesM, bucketEdgesAuxM_time, List.length_finRange]
  have hsum : ((List.finRange n).map (fun u ↦ (adj u).length)).sum = 2 * G.edgeFinset.card := by
    have h1 : ∑ u : Fin n, (adj u).length = 2 * G.edgeFinset.card :=
      hadj.sum_length_eq_two_mul_card_edgeFinset
    rw [← h1]
    have hnodup := List.nodup_finRange n
    rw [← List.sum_toFinset _ hnodup]
    congr 1
    ext x; simp
  have hedge := L.two_mul_card_edgeFinset_le
  rw [Fintype.card_fin] at hedge
  have hsub : (3 * L.width - 1) * n ≤ 3 * (L.width * n) := by
    calc (3 * L.width - 1) * n ≤ (3 * L.width) * n := Nat.mul_le_mul_right n (Nat.sub_le _ _)
      _ = 3 * (L.width * n) := mul_assoc 3 L.width n
  have hwn : n ≤ L.width * n := Nat.le_mul_of_pos_left n (by omega)
  have h1wn : 1 ≤ L.width * n := by nlinarith
  have h6 : 6 * L.width * n = 6 * (L.width * n) := mul_assoc 6 L.width n
  omega

private lemma bucketAdjEdgesM_spec {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (u : Fin n) (vs : List (Fin n)) (acc : Fin L.height → List (Fin n × Fin n))
    (hvs : vs.Nodup) (hacc_nodup : ∀ i, (acc i).Nodup)
    (hdisj : ∀ i, ∀ v ∈ vs, (u, v) ∉ acc i) :
    let res := (bucketAdjEdgesM L u vs acc).ret
    (∀ i, (res i).Nodup) ∧
    (∀ i p, p ∈ res i ↔ p ∈ acc i ∨
      (p.1 = u ∧ p.2 ∈ vs ∧ u.val < p.2.val ∧ max (L.layer u) (L.layer p.2) = i)) := by
  induction vs generalizing acc with
  | nil =>
      refine ⟨hacc_nodup, fun i p ↦ by simp [bucketAdjEdgesM]⟩
  | cons v vs ih =>
      rw [List.nodup_cons] at hvs
      rcases hvs with ⟨hv_not, hvs'⟩
      simp only [bucketAdjEdgesM, ret_bind]
      by_cases hlt : u.val < v.val
      · simp only [hlt, ↓reduceIte]
        let idx := max (L.layer u) (L.layer v)
        let acc' : Fin L.height → List (Fin n × Fin n) :=
          fun i ↦ if i = idx then (u, v) :: acc i else acc i
        have hacc'_nodup : ∀ i, (acc' i).Nodup := by
          intro i; dsimp only [acc']
          split_ifs
          · exact List.nodup_cons.mpr ⟨hdisj i v List.mem_cons_self, hacc_nodup i⟩
          · exact hacc_nodup i
        have hdisj' : ∀ i, ∀ w ∈ vs, (u, w) ∉ acc' i := by
          intro i w hw
          have hne : w ≠ v := fun h ↦ hv_not (h ▸ hw)
          dsimp only [acc']
          split_ifs
          · simp [hne, hdisj i w (List.mem_cons_of_mem v hw)]
          · exact hdisj i w (List.mem_cons_of_mem v hw)
        obtain ⟨hn, hm⟩ := ih acc' hvs' hacc'_nodup hdisj'
        refine ⟨hn, fun i ⟨a, b⟩ ↦ ?_⟩
        rw [hm i (a, b)]
        dsimp only [acc', idx]
        by_cases hi : i = max (L.layer u) (L.layer v)
        · subst hi
          simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq]
          constructor
          · rintro ((⟨rfl, rfl⟩ | hab) | ⟨rfl, hmem, hlt', hmax⟩)
            · exact Or.inr ⟨rfl, Or.inl rfl, hlt, rfl⟩
            · exact Or.inl hab
            · exact Or.inr ⟨rfl, Or.inr hmem, hlt', hmax⟩
          · rintro (hab | ⟨rfl, rfl | hmem, hlt', hmax⟩)
            · exact Or.inl (Or.inr hab)
            · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr ⟨rfl, hmem, hlt', hmax⟩
        · simp only [hi, ↓reduceIte, List.mem_cons]
          constructor
          · rintro (hab | ⟨rfl, hmem, hlt', hmax⟩)
            · exact Or.inl hab
            · exact Or.inr ⟨rfl, Or.inr hmem, hlt', hmax⟩
          · rintro (hab | ⟨rfl, rfl | hmem, hlt', hmax⟩)
            · exact Or.inl hab
            · exact False.elim (hi hmax.symm)
            · exact Or.inr ⟨rfl, hmem, hlt', hmax⟩
      · simp only [hlt, ↓reduceIte]
        obtain ⟨hn, hm⟩ := ih acc hvs' hacc_nodup
          (fun i w hw ↦ hdisj i w (List.mem_cons_of_mem v hw))
        refine ⟨hn, fun i ⟨a, b⟩ ↦ ?_⟩
        rw [hm i (a, b)]
        simp only [List.mem_cons]
        constructor
        · rintro (hab | ⟨rfl, hmem, hlt', hmax⟩)
          · exact Or.inl hab
          · exact Or.inr ⟨rfl, Or.inr hmem, hlt', hmax⟩
        · rintro (hab | ⟨rfl, rfl | hmem, hlt', hmax⟩)
          · exact Or.inl hab
          · exact False.elim (hlt hlt')
          · exact Or.inr ⟨rfl, hmem, hlt', hmax⟩

private lemma bucketEdgesAuxM_spec {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (adj : Fin n → List (Fin n)) (hadj : AdjListSpec G adj)
    (us : List (Fin n)) (acc : Fin L.height → List (Fin n × Fin n))
    (hus : us.Nodup) (hacc_nodup : ∀ i, (acc i).Nodup)
    (hdisj : ∀ i, ∀ p ∈ acc i, p.1 ∉ us) :
    let res := (bucketEdgesAuxM L adj us acc).ret
    (∀ i, (res i).Nodup) ∧
    (∀ i p, p ∈ res i ↔ p ∈ acc i ∨
      (p.1 ∈ us ∧ G.Adj p.1 p.2 ∧ p.1.val < p.2.val ∧ max (L.layer p.1) (L.layer p.2) = i)) := by
  induction us generalizing acc with
  | nil =>
      refine ⟨hacc_nodup, fun i p ↦ by simp [bucketEdgesAuxM]⟩
  | cons u us ih =>
      rw [List.nodup_cons] at hus
      rcases hus with ⟨hu_not, hus'⟩
      simp only [bucketEdgesAuxM, ret_bind]
      have hdisj_u : ∀ i, ∀ v ∈ adj u, (u, v) ∉ acc i := fun i v _ hm ↦
        hdisj i (u, v) hm List.mem_cons_self
      obtain ⟨hn₁, hm₁⟩ := bucketAdjEdgesM_spec L u (adj u) acc (hadj.nodup u) hacc_nodup hdisj_u
      set acc₁ := (bucketAdjEdgesM L u (adj u) acc).ret
      have hdisj₁ : ∀ i, ∀ p ∈ acc₁ i, p.1 ∉ us := by
        intro i p hp
        rcases (hm₁ i p).mp hp with hp₀ | ⟨hp1, _, _, _⟩
        · exact fun h ↦ hdisj i p hp₀ (List.mem_cons_of_mem u h)
        · rw [hp1]; exact hu_not
      obtain ⟨hn₂, hm₂⟩ := ih acc₁ hus' hn₁ hdisj₁
      refine ⟨hn₂, fun i ⟨a, b⟩ ↦ ?_⟩
      rw [hm₂ i (a, b), hm₁ i (a, b)]
      simp only [List.mem_cons, hadj.mem_iff]
      constructor
      · rintro ((hab | ⟨rfl, hadj_ab, hlt, hmax⟩) | ⟨hm, hadj_ab, hlt, hmax⟩)
        · exact Or.inl hab
        · exact Or.inr ⟨Or.inl rfl, hadj_ab, hlt, hmax⟩
        · exact Or.inr ⟨Or.inr hm, hadj_ab, hlt, hmax⟩
      · rintro (hab | ⟨rfl | hm, hadj_ab, hlt, hmax⟩)
        · exact Or.inl (Or.inl hab)
        · exact Or.inl (Or.inr ⟨rfl, hadj_ab, hlt, hmax⟩)
        · exact Or.inr ⟨hm, hadj_ab, hlt, hmax⟩

/-- Exact specification of `bucketEdgesM`: duplicate-free per-layer lists of canonical edges
`(u, v)` (`u < v`) in exact bijection with `L.layerEdgeFinset i`. -/
theorem bucketEdgesM_spec {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) (i : Fin L.height) :
    ((bucketEdgesM L adj).ret i).Nodup ∧
    (∀ p : Fin n × Fin n, p ∈ (bucketEdgesM L adj).ret i ↔
      G.Adj p.1 p.2 ∧ p.1.val < p.2.val ∧ max (L.layer p.1) (L.layer p.2) = i) ∧
    ((bucketEdgesM L adj).ret i).length = (L.layerEdgeFinset i).card := by
  obtain ⟨hn, hm⟩ := bucketEdgesAuxM_spec L adj hadj (List.finRange n) (fun _ ↦ [])
    (List.nodup_finRange n) (fun _ ↦ List.nodup_nil) (fun _ _ h ↦ False.elim (List.not_mem_nil h))
  have hmem : ∀ p : Fin n × Fin n, p ∈ (bucketEdgesM L adj).ret i ↔
      G.Adj p.1 p.2 ∧ p.1.val < p.2.val ∧ max (L.layer p.1) (L.layer p.2) = i := by
    intro p
    have h := hm i p
    simpa [bucketEdgesM] using h
  have hnodup_i : ((bucketEdgesM L adj).ret i).Nodup := hn i
  refine ⟨hnodup_i, hmem, ?_⟩
  rw [← List.toFinset_card_of_nodup hnodup_i]
  classical
  refine Finset.card_bij
    (fun p hp ↦ (⟨s(p.1, p.2), ((hmem p).mp (List.mem_toFinset.mp hp)).1⟩ : G.edgeSet))
    ?_ ?_ ?_
  · intro p hp
    have hp' := (hmem p).mp (List.mem_toFinset.mp hp)
    rw [L.mem_layerEdgeFinset_iff, L.edgeMaxLayer_mk hp'.1]
    exact hp'.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (hmem p₁).mp (List.mem_toFinset.mp hp₁)
    have h2 := (hmem p₂).mp (List.mem_toFinset.mp hp₂)
    have hsym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exfalso; rw [ha, hb] at h1; omega
  · intro ⟨e, he⟩ hm
    rw [L.mem_layerEdgeFinset_iff] at hm
    induction e using Sym2.ind with
    | _ u v =>
      have hadj_uv : G.Adj u v := he
      have hne : u ≠ v := G.ne_of_adj hadj_uv
      have hmax : max (L.layer u) (L.layer v) = i := by
        simpa [Layering.edgeMaxLayer_mk] using hm
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · refine ⟨(u, v), List.mem_toFinset.mpr ((hmem (u, v)).mpr ⟨hadj_uv, hlt, hmax⟩), rfl⟩
      · refine ⟨(v, u), List.mem_toFinset.mpr ((hmem (v, u)).mpr
          ⟨hadj_uv.symm, hgt, by rw [max_comm]; exact hmax⟩), Subtype.ext Sym2.eq_swap⟩

private lemma nodup_idxOf_getElem {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (k : ℕ) (hk : k < l.length) : l.idxOf (l[k]'hk) = k := by
  have hidx_lt : l.idxOf (l[k]'hk) < l.length :=
    List.idxOf_lt_length_iff.mpr (List.getElem_mem hk)
  exact (List.Nodup.getElem_inj_iff hl).mp (List.getElem_idxOf hidx_lt)

/-- Convert a permutation list `p` of layer `i` into a bijection
`{v : Fin n // L.layer v = i} ≃ Fin (L.layerFinset i).card` agreeing with `p.idxOf`. -/
noncomputable def permListToLayerEquiv {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (i : Fin L.height) (p : List (Fin n)) (hp : p.Perm ((bucketVertsM L).ret i)) :
    {v : Fin n // L.layer v = i} ≃ Fin (L.layerFinset i).card := by
  have hspec := bucketVertsM_spec L i
  have hnodup : p.Nodup := (hp.nodup_iff).mpr hspec.1
  have hlen : p.length = (L.layerFinset i).card := hp.length_eq.trans hspec.2.2
  have hmem : ∀ v : Fin n, v ∈ p ↔ L.layer v = i := fun v ↦ hp.mem_iff.trans (hspec.2.1 v)
  refine Equiv.ofBijective
    (fun v ↦ ⟨p.idxOf v.1, hlen ▸ List.idxOf_lt_length_iff.mpr ((hmem v.1).mpr v.2)⟩)
    ⟨?_, ?_⟩
  · intro a b hab
    have hidx : p.idxOf a.1 = p.idxOf b.1 := congrArg Fin.val hab
    have ha : p.idxOf a.1 < p.length := List.idxOf_lt_length_iff.mpr ((hmem a.1).mpr a.2)
    have hb : p.idxOf b.1 < p.length := List.idxOf_lt_length_iff.mpr ((hmem b.1).mpr b.2)
    apply Subtype.ext
    have hget := List.getElem_idxOf ha
    have hget' := List.getElem_idxOf hb
    rw [← hget, ← hget']
    simp [hidx]
  · intro k
    have hk : k.val < p.length := hlen.symm ▸ k.isLt
    let v := p[k.val]'hk
    have hv : L.layer v = i := (hmem v).mp (List.getElem_mem hk)
    refine ⟨⟨v, hv⟩, Fin.ext ?_⟩
    exact nodup_idxOf_getElem hnodup k.val hk

theorem permListToLayerEquiv_val {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (i : Fin L.height) (p : List (Fin n)) (hp : p.Perm ((bucketVertsM L).ret i))
    (v : Fin n) (hv : L.layer v = i) :
    (permListToLayerEquiv L i p hp ⟨v, hv⟩).val = p.idxOf v := by
  rfl

/-- Every bijection `e : {v : Fin n // L.layer v = i} ≃ Fin (L.layerFinset i).card` is realized
by a permutation list `p ∈ (permsM ((bucketVertsM L).ret i)).ret`. -/
theorem exists_permList_of_layerEquiv {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    (i : Fin L.height) (e : {v : Fin n // L.layer v = i} ≃ Fin (L.layerFinset i).card) :
    ∃ p ∈ (permsM ((bucketVertsM L).ret i)).ret,
      ∀ (v : Fin n) (hv : L.layer v = i), p.idxOf v = (e ⟨v, hv⟩).val := by
  have hspec := bucketVertsM_spec L i
  let p : List (Fin n) := (List.finRange (L.layerFinset i).card).map (fun k ↦ (e.symm k).1)
  have hp_nodup : p.Nodup := by
    refine (List.nodup_finRange _).map (fun a b hab ↦ ?_)
    exact e.symm.injective (Subtype.ext hab)
  have hp_mem : ∀ v : Fin n, v ∈ p ↔ v ∈ (bucketVertsM L).ret i := by
    intro v
    rw [hspec.2.1 v]
    simp only [p, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact (e.symm k).2
    · intro hv; exact ⟨e ⟨v, hv⟩, by simp⟩
  have hp_perm : p.Perm ((bucketVertsM L).ret i) :=
    (List.perm_ext_iff_of_nodup hp_nodup hspec.1).mpr hp_mem
  refine ⟨p, (permsM_mem_iff _ _).mpr hp_perm, fun v hv ↦ ?_⟩
  have hlen : p.length = (L.layerFinset i).card := by simp [p]
  have hk : (e ⟨v, hv⟩).val < p.length := by rw [hlen]; exact (e ⟨v, hv⟩).isLt
  have hget : p[(e ⟨v, hv⟩).val]'hk = v := by
    simp [p]
  exact (congrArg (fun x ↦ p.idxOf x) hget.symm).trans (nodup_idxOf_getElem hp_nodup _ hk)

/-- Connect `withinCrossCountM` over `(bucketEdgesM L adj).ret i` directly to `withinPairCount`
over `L.layerEdgeFinset i`. -/
theorem withinCrossCountM_layerEdges_eq {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) (i : Fin L.height)
    (pred : (Fin n × Fin n) → (Fin n × Fin n) → Bool)
    (R : G.edgeSet → G.edgeSet → Prop) (hRs : Std.Symm R) (hRi : Std.Irrefl R)
    (hpred : ∀ (p₁ p₂ : Fin n × Fin n),
      p₁ ∈ (bucketEdgesM L adj).ret i → p₂ ∈ (bucketEdgesM L adj).ret i →
      (h₁ : G.Adj p₁.1 p₁.2) → (h₂ : G.Adj p₂.1 p₂.2) →
      max (L.layer p₁.1) (L.layer p₁.2) = i → max (L.layer p₂.1) (L.layer p₂.2) = i →
      (pred p₁ p₂ = true ↔ R ⟨s(p₁.1, p₁.2), h₁⟩ ⟨s(p₂.1, p₂.2), h₂⟩)) :
    (withinCrossCountM pred ((bucketEdgesM L adj).ret i)).ret =
      by
        classical
        exact withinPairCount (L.layerEdgeFinset i) R hRs := by
  classical
  have hspec := bucketEdgesM_spec L hadj i
  set es := (bucketEdgesM L adj).ret i
  cases hes : es with
  | nil =>
      simp only [withinCrossCountM, ret_bind, ret_pure]
      have hcard : (L.layerEdgeFinset i).card = 0 := by
        rw [← hspec.2.2, hes, List.length_nil]
      rw [Finset.card_eq_zero.mp hcard, withinPairCount_empty]
  | cons p₀ ps =>
      have hp₀ : G.Adj p₀.1 p₀.2 := (hspec.2.1 p₀).mp (hes ▸ List.mem_cons_self) |>.1
      let e₀ : G.edgeSet := ⟨s(p₀.1, p₀.2), hp₀⟩
      let f : Fin n × Fin n → G.edgeSet := fun p ↦
        if h : G.Adj p.1 p.2 then ⟨s(p.1, p.2), h⟩ else e₀
      let Q : (Fin n × Fin n) → (Fin n × Fin n) → Prop := fun a b ↦ R (f a) (f b)
      have hQs : Std.Symm Q := ⟨fun _ _ h ↦ hRs.symm _ _ h⟩
      have hQi : Std.Irrefl Q := ⟨fun _ h ↦ hRi.irrefl _ h⟩
      have hpred_on : ∀ a ∈ es.toFinset, ∀ b ∈ es.toFinset, pred a b = true ↔ Q a b := by
        intro a ha b hb
        have ha' := (hspec.2.1 a).mp (List.mem_toFinset.mp ha)
        have hb' := (hspec.2.1 b).mp (List.mem_toFinset.mp hb)
        simp only [Q, f, ha'.1, hb'.1, ↓reduceDIte]
        exact hpred a b (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
          ha'.1 hb'.1 ha'.2.2 hb'.2.2
      have hinj : Set.InjOn f es.toFinset := by
        intro a ha b hb heq
        have ha' := (hspec.2.1 a).mp (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
        have hb' := (hspec.2.1 b).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hb))
        simp only [f, ha'.1, hb'.1, ↓reduceDIte] at heq
        have hsym : s(a.1, a.2) = s(b.1, b.2) := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; rw [h1, h2] at ha'; omega
      have himg : es.toFinset.image f = L.layerEdgeFinset i := by
        ext ⟨e, he⟩
        simp only [Finset.mem_image, List.mem_toFinset, L.mem_layerEdgeFinset_iff]
        constructor
        · rintro ⟨p, hp, hfp⟩
          have hp' := (hspec.2.1 p).mp hp
          simp only [f, hp'.1, ↓reduceDIte] at hfp
          rw [← hfp, L.edgeMaxLayer_mk hp'.1]
          exact hp'.2.2
        · intro hmax
          induction e using Sym2.ind with
          | _ u v =>
            have hadj_uv : G.Adj u v := he
            have hne : u ≠ v := G.ne_of_adj hadj_uv
            have hmax' : max (L.layer u) (L.layer v) = i := by
              simpa [Layering.edgeMaxLayer_mk] using hmax
            rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
            · refine ⟨(u, v), (hspec.2.1 (u, v)).mpr ⟨hadj_uv, hlt, hmax'⟩, ?_⟩
              simp [f, hadj_uv]
            · refine ⟨(v, u), (hspec.2.1 (v, u)).mpr
                ⟨hadj_uv.symm, hgt, by rw [max_comm]; exact hmax'⟩, ?_⟩
              simp [f, hadj_uv.symm, Sym2.eq_swap]
      have hpred_eq : (withinCrossCountM pred es).ret =
          withinPairCount es.toFinset Q hQs := by
        let pred' : (Fin n × Fin n) → (Fin n × Fin n) → Bool := fun a b ↦ decide (Q a b)
        have hagree : ∀ (l : List (Fin n × Fin n)), (∀ a ∈ l, a ∈ es.toFinset) →
            (withinCrossCountM pred l).ret = (withinCrossCountM pred' l).ret := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a l ih =>
              simp only [withinCrossCountM, ret_bind, ret_pure]
              have ha := hl a List.mem_cons_self
              have hl' : ∀ b ∈ l, b ∈ es.toFinset := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
              have hc1 : (countAgainstM pred a l).ret = (countAgainstM pred' a l).ret := by
                rw [countAgainstM_ret, countAgainstM_ret]
                congr 1
                refine List.filter_congr (fun b hb ↦ ?_)
                simp only [pred']
                exact Bool.eq_iff_iff.mpr
                  ((hpred_on a ha b (hl' b hb)).trans decide_eq_true_iff.symm)
              rw [hc1, ih hl']
        rw [hagree es (fun a ha ↦ List.mem_toFinset.mpr ha)]
        exact withinCrossCountM_ret_eq_withinPairCount pred' Q hQs hQi
          (fun a b ↦ decide_eq_true_iff) es hspec.1
      rw [← hes, hpred_eq, withinPairCount_image es.toFinset f hinj Q hQs hQi R hRs hRi
        (fun _ _ _ _ ↦ Iff.rfl), himg]

/-- Connect `betweenCrossCountM` over `(bucketEdgesM L adj).ret i` and `(bucketEdgesM L adj).ret j`
directly to `betweenPairCount` over `L.layerEdgeFinset i` and `L.layerEdgeFinset j`. -/
theorem betweenCrossCountM_layerEdges_eq {n : ℕ} {G : SimpleGraph (Fin n)} (L : Layering G)
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) (i j : Fin L.height)
    (pred : (Fin n × Fin n) → (Fin n × Fin n) → Bool)
    (R : G.edgeSet → G.edgeSet → Prop)
    (hpred : ∀ (p₁ p₂ : Fin n × Fin n),
      p₁ ∈ (bucketEdgesM L adj).ret i → p₂ ∈ (bucketEdgesM L adj).ret j →
      (h₁ : G.Adj p₁.1 p₁.2) → (h₂ : G.Adj p₂.1 p₂.2) →
      max (L.layer p₁.1) (L.layer p₁.2) = i → max (L.layer p₂.1) (L.layer p₂.2) = j →
      (pred p₁ p₂ = true ↔ R ⟨s(p₁.1, p₁.2), h₁⟩ ⟨s(p₂.1, p₂.2), h₂⟩)) :
    (betweenCrossCountM pred ((bucketEdgesM L adj).ret i) ((bucketEdgesM L adj).ret j)).ret =
      betweenPairCount (L.layerEdgeFinset i) (L.layerEdgeFinset j) R := by
  classical
  have hspec₁ := bucketEdgesM_spec L hadj i
  have hspec₂ := bucketEdgesM_spec L hadj j
  set es₁ := (bucketEdgesM L adj).ret i
  set es₂ := (bucketEdgesM L adj).ret j
  cases hes₁ : es₁ with
  | nil =>
      simp only [betweenCrossCountM, ret_bind, ret_pure]
      have hcard : (L.layerEdgeFinset i).card = 0 := by
        rw [← hspec₁.2.2, hes₁, List.length_nil]
      rw [Finset.card_eq_zero.mp hcard, betweenPairCount_eq_sum_card_filter, Finset.sum_empty]
  | cons p₀ ps =>
      have hp₀ : G.Adj p₀.1 p₀.2 := (hspec₁.2.1 p₀).mp (hes₁ ▸ List.mem_cons_self) |>.1
      let e₀ : G.edgeSet := ⟨s(p₀.1, p₀.2), hp₀⟩
      let f : Fin n × Fin n → G.edgeSet := fun p ↦
        if h : G.Adj p.1 p.2 then ⟨s(p.1, p.2), h⟩ else e₀
      let Q : (Fin n × Fin n) → (Fin n × Fin n) → Prop := fun a b ↦ R (f a) (f b)
      have hpred_on : ∀ a ∈ es₁.toFinset, ∀ b ∈ es₂.toFinset, pred a b = true ↔ Q a b := by
        intro a ha b hb
        have ha' := (hspec₁.2.1 a).mp (List.mem_toFinset.mp ha)
        have hb' := (hspec₂.2.1 b).mp (List.mem_toFinset.mp hb)
        simp only [Q, f, ha'.1, hb'.1, ↓reduceDIte]
        exact hpred a b (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
          ha'.1 hb'.1 ha'.2.2 hb'.2.2
      have hinj_any : ∀ (k : Fin L.height),
          Set.InjOn f ((bucketEdgesM L adj).ret k).toFinset := by
        intro k a ha b hb heq
        have hk := bucketEdgesM_spec L hadj k
        have ha' := (hk.2.1 a).mp (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
        have hb' := (hk.2.1 b).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hb))
        simp only [f, ha'.1, hb'.1, ↓reduceDIte] at heq
        have hsym : s(a.1, a.2) = s(b.1, b.2) := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; rw [h1, h2] at ha'; omega
      have himg_any : ∀ (k : Fin L.height),
          ((bucketEdgesM L adj).ret k).toFinset.image f = L.layerEdgeFinset k := by
        intro k
        have hk := bucketEdgesM_spec L hadj k
        ext ⟨e, he⟩
        simp only [Finset.mem_image, List.mem_toFinset, L.mem_layerEdgeFinset_iff]
        constructor
        · rintro ⟨p, hp, hfp⟩
          have hp' := (hk.2.1 p).mp hp
          simp only [f, hp'.1, ↓reduceDIte] at hfp
          rw [← hfp, L.edgeMaxLayer_mk hp'.1]
          exact hp'.2.2
        · intro hmax
          induction e using Sym2.ind with
          | _ u v =>
            have hadj_uv : G.Adj u v := he
            have hne : u ≠ v := G.ne_of_adj hadj_uv
            have hmax' : max (L.layer u) (L.layer v) = k := by
              simpa [Layering.edgeMaxLayer_mk] using hmax
            rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
            · refine ⟨(u, v), (hk.2.1 (u, v)).mpr ⟨hadj_uv, hlt, hmax'⟩, ?_⟩
              simp [f, hadj_uv]
            · refine ⟨(v, u), (hk.2.1 (v, u)).mpr
                ⟨hadj_uv.symm, hgt, by rw [max_comm]; exact hmax'⟩, ?_⟩
              simp [f, hadj_uv.symm, Sym2.eq_swap]
      have hpred_eq : (betweenCrossCountM pred es₁ es₂).ret =
          betweenPairCount es₁.toFinset es₂.toFinset Q := by
        let pred' : (Fin n × Fin n) → (Fin n × Fin n) → Bool := fun a b ↦ decide (Q a b)
        have hagree : ∀ (l : List (Fin n × Fin n)), (∀ a ∈ l, a ∈ es₁.toFinset) →
            (betweenCrossCountM pred l es₂).ret = (betweenCrossCountM pred' l es₂).ret := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a l ih =>
              simp only [betweenCrossCountM, ret_bind, ret_pure]
              have ha := hl a List.mem_cons_self
              have hl' : ∀ b ∈ l, b ∈ es₁.toFinset := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
              have hc1 : (countAgainstM pred a es₂).ret = (countAgainstM pred' a es₂).ret := by
                rw [countAgainstM_ret, countAgainstM_ret]
                congr 1
                refine List.filter_congr (fun b hb ↦ ?_)
                simp only [pred']
                exact Bool.eq_iff_iff.mpr
                  ((hpred_on a ha b (List.mem_toFinset.mpr hb)).trans decide_eq_true_iff.symm)
              rw [hc1, ih hl']
        rw [hagree es₁ (fun a ha ↦ List.mem_toFinset.mpr ha)]
        exact betweenCrossCountM_ret_eq_betweenPairCount pred' Q
          (fun a b ↦ decide_eq_true_iff) es₁ es₂ hspec₁.1 hspec₂.1
      rw [← hes₁, hpred_eq,
        betweenPairCount_image es₁.toFinset es₂.toFinset f (hinj_any i) (hinj_any j) Q R
          (fun _ _ _ _ ↦ Iff.rfl), himg_any i, himg_any j]

end LayerExtraction

end Papers.arxiv_2607_06968
