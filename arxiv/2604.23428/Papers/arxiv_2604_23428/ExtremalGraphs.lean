module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu, "Associated
   primes of powers of closed neighborhood ideals and diameters of graphs", arXiv:2604.23428,
   https://arxiv.org/abs/2604.23428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23428.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Extremal Graphs `G_t` and `H_m` (`arXiv:2604.23428`)

This module defines the extremal bridge-chained graph families `G_t` and `H_m` for the
formalization of *Associated primes of powers of closed neighborhood ideals and diameters of
graphs* (`arXiv:2604.23428`, Ha Thi Thu Hien and Thanh Vu), together with their connectivity
and exact diameter formulas:

- `extremeUnitGraph` and `extremeGraph`: the 12-vertex building block `G_1` and its `t`-copy
  bridge chain `G_t` achieving `diam(G_t) = 7 * t - 1`.
- `edgeIdealExtremeUnitGraph` and `edgeIdealExtremeGraph`: the 5-vertex triangle-with-two-leaves
  building block `H_1` and its `m`-copy bridge chain `H_m` achieving `diam(H_m) = 4 * m - 1`.

## Main declarations

- `Papers.arxiv_2604_23428.extremeUnitGraph`, `Papers.arxiv_2604_23428.extremeGraph`,
  `Papers.arxiv_2604_23428.extremeGraph_connected`, `Papers.arxiv_2604_23428.extremeGraph_diam`.
- `Papers.arxiv_2604_23428.edgeIdealExtremeUnitGraph`,
  `Papers.arxiv_2604_23428.edgeIdealExtremeGraph`,
  `Papers.arxiv_2604_23428.edgeIdealExtremeGraph_connected`,
  `Papers.arxiv_2604_23428.edgeIdealExtremeGraph_diam`.

## Source correspondence

- `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`), Section 2 (Construction of `G_t` at
  L309--321, Figure `\ref{fig:graph_max_diameter}` at L325--405, and extremal graph `H_{t-1}`
  at L562--567).

## Formalization notes

None in this module. See `Papers/arxiv_2604_23428/README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2604_23428

open SimpleGraph

/-! ### 1. Extremal Graphs `G_t` and `H_m` -/

section ExtremalGraphs

/-- The 16 edges of the 12-vertex building-block graph `G_1`. -/
@[expose] def extremeUnitEdges : Finset (Sym2 (Fin 12)) :=
  {s(0, 1), s(1, 2), s(1, 4), s(2, 3), s(2, 7), s(3, 5), s(3, 9), s(4, 5),
   s(4, 8), s(5, 6), s(6, 7), s(6, 10), s(7, 8), s(8, 9), s(9, 10), s(10, 11)}

/-- The 12-vertex building-block graph `G_1` (vertices `0..11` corresponding to `1..12` in the
paper) attaining `diam(G_1) = 6` and `m ∈ Ass(S / NI(G_1)^2)`. -/
@[expose] def extremeUnitGraph : SimpleGraph (Fin 12) where
  Adj u v := s(u, v) ∈ extremeUnitEdges
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization for `extremeUnitGraph`. -/
@[simp, grind =]
theorem extremeUnitGraph_adj_iff (u v : Fin 12) :
    extremeUnitGraph.Adj u v ↔ s(u, v) ∈ extremeUnitEdges := Iff.rfl

instance instDecidableRelExtremeUnitGraphAdj : DecidableRel extremeUnitGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ extremeUnitEdges))

/-- `extremeUnitGraph` is connected. -/
theorem extremeUnitGraph_connected : extremeUnitGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 12, extremeUnitGraph.Reachable 0 w := fun w ↦ by
    have h01 : extremeUnitGraph.Adj 0 1 := by decide
    have h12 : extremeUnitGraph.Adj 1 2 := by decide
    have h14 : extremeUnitGraph.Adj 1 4 := by decide
    have h23 : extremeUnitGraph.Adj 2 3 := by decide
    have h27 : extremeUnitGraph.Adj 2 7 := by decide
    have h35 : extremeUnitGraph.Adj 3 5 := by decide
    have h39 : extremeUnitGraph.Adj 3 9 := by decide
    have h56 : extremeUnitGraph.Adj 5 6 := by decide
    have h78 : extremeUnitGraph.Adj 7 8 := by decide
    have h910 : extremeUnitGraph.Adj 9 10 := by decide
    have h1011 : extremeUnitGraph.Adj 10 11 := by decide
    rcases w with ⟨w, hw⟩
    interval_cases w
    · exact .rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    · exact h01.reachable.trans h14.reachable
    · exact h01.reachable.trans (h12.reachable.trans (h23.reachable.trans h35.reachable))
    · exact h01.reachable.trans
        (h12.reachable.trans (h23.reachable.trans (h35.reachable.trans h56.reachable)))
    · exact h01.reachable.trans (h12.reachable.trans h27.reachable)
    · exact h01.reachable.trans (h12.reachable.trans (h27.reachable.trans h78.reachable))
    · exact h01.reachable.trans (h12.reachable.trans (h23.reachable.trans h39.reachable))
    · exact h01.reachable.trans
        (h12.reachable.trans (h23.reachable.trans (h39.reachable.trans h910.reachable)))
    · exact h01.reachable.trans (h12.reachable.trans
        (h23.reachable.trans (h39.reachable.trans (h910.reachable.trans h1011.reachable))))
  exact (h0 u).symm.trans (h0 v)

private def extremeUnitLevel (v : Fin 12) : ℕ :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 3
  | 8 => 3
  | 9 => 4
  | 10 => 5
  | 11 => 6
  | _ => 0

private lemma extremeUnitLevel_adj_le {u v : Fin 12} (h : extremeUnitGraph.Adj u v) :
    extremeUnitLevel v ≤ extremeUnitLevel u + 1 := by
  rw [extremeUnitGraph_adj_iff, extremeUnitEdges] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private lemma extremeUnitLevel_le_walk_length {v : Fin 12} (p : extremeUnitGraph.Walk 0 v) :
    extremeUnitLevel v ≤ p.length := by
  have haux : ∀ {u v : Fin 12} (q : extremeUnitGraph.Walk u v),
      extremeUnitLevel v ≤ extremeUnitLevel u + q.length := by
    intro u v q
    induction q with
    | nil => simp
    | cons hadj rest ih =>
      have h1 := extremeUnitLevel_adj_le hadj
      simp only [Walk.length_cons]
      omega
  simpa [extremeUnitLevel] using haux p

private lemma extremeUnit_dist_three_le (v : Fin 12) : extremeUnitGraph.dist 3 v ≤ 3 := by
  have h10 : extremeUnitGraph.Adj 1 0 := by decide
  have h21 : extremeUnitGraph.Adj 2 1 := by decide
  have h27 : extremeUnitGraph.Adj 2 7 := by decide
  have h32 : extremeUnitGraph.Adj 3 2 := by decide
  have h35 : extremeUnitGraph.Adj 3 5 := by decide
  have h39 : extremeUnitGraph.Adj 3 9 := by decide
  have h54 : extremeUnitGraph.Adj 5 4 := by decide
  have h56 : extremeUnitGraph.Adj 5 6 := by decide
  have h98 : extremeUnitGraph.Adj 9 8 := by decide
  have h910 : extremeUnitGraph.Adj 9 10 := by decide
  have h1011 : extremeUnitGraph.Adj 10 11 := by decide
  have go : ∀ {w : Fin 12} (p : extremeUnitGraph.Walk 3 w),
      p.length ≤ 3 → extremeUnitGraph.dist 3 w ≤ 3 :=
    fun p hp ↦ (SimpleGraph.dist_le p).trans hp
  rcases v with ⟨v, hv⟩
  interval_cases v
  · exact go ((h32.toWalk.concat h21).concat h10) (by simp)
  · simpa using go (h32.toWalk.concat h21) (by simp)
  · simpa using go h32.toWalk (by simp)
  · simp
  · simpa using go (h35.toWalk.concat h54) (by simp)
  · simpa using go h35.toWalk (by simp)
  · simpa using go (h35.toWalk.concat h56) (by simp)
  · simpa using go (h32.toWalk.concat h27) (by simp)
  · simpa using go (h39.toWalk.concat h98) (by simp)
  · simpa using go h39.toWalk (by simp)
  · simpa using go (h39.toWalk.concat h910) (by simp)
  · exact go ((h39.toWalk.concat h910).concat h1011) (by simp)

private lemma extremeUnit_dist_le_six_all (u v : Fin 12) : extremeUnitGraph.dist u v ≤ 6 := by
  have h1 : extremeUnitGraph.dist u 3 ≤ 3 := by
    rw [SimpleGraph.dist_comm]; exact extremeUnit_dist_three_le u
  have h2 : extremeUnitGraph.dist 3 v ≤ 3 := extremeUnit_dist_three_le v
  exact extremeUnitGraph_connected.dist_triangle.trans (Nat.add_le_add h1 h2)

/-- `extremeUnitGraph.dist 0 11 = 6`. -/
theorem extremeUnitGraph_dist_zero_eleven : extremeUnitGraph.dist 0 11 = 6 := by
  refine le_antisymm (extremeUnit_dist_le_six_all 0 11) ?_
  obtain ⟨p, hp⟩ := (extremeUnitGraph_connected 0 11).exists_walk_length_eq_dist
  rw [← hp]
  exact extremeUnitLevel_le_walk_length p

/-- `extremeUnitGraph` has diameter `6`. -/
theorem extremeUnitGraph_diam : extremeUnitGraph.diam = 6 := by
  have hediam : extremeUnitGraph.ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp extremeUnitGraph_connected
  refine le_antisymm ?_ ?_
  · suffices h : (extremeUnitGraph.diam : ℕ∞) ≤ 6 by exact_mod_cast h
    rw [natCast_diam_eq_ediam_iff.mpr hediam, ediam_le_iff]
    intro u v
    rw [← (extremeUnitGraph_connected u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (extremeUnit_dist_le_six_all u v)
  · rw [← extremeUnitGraph_dist_zero_eleven]
    exact dist_le_diam hediam

/-- The extremal graph `G_t` formed by chaining `t` copies of `extremeUnitGraph` (`G_1`) along
bridge edges `((i, 11), (i + 1, 0))`. -/
@[expose] def extremeGraph (t : ℕ) : SimpleGraph (Fin t × Fin 12) :=
  chainGraph extremeUnitGraph 0 11 t

/-- Definitional unfolding of `extremeGraph`. -/
theorem extremeGraph_def (t : ℕ) :
    extremeGraph t = chainGraph extremeUnitGraph 0 11 t := rfl

/-- Adjacency characterization of `extremeGraph`. -/
@[simp, grind =]
theorem extremeGraph_adj_iff (t : ℕ) (u v : Fin t × Fin 12) :
    (extremeGraph t).Adj u v ↔
      (u.1 = v.1 ∧ extremeUnitGraph.Adj u.2 v.2) ∨
      (u.1.val + 1 = v.1.val ∧ u.2 = 11 ∧ v.2 = 0) ∨
      (v.1.val + 1 = u.1.val ∧ v.2 = 11 ∧ u.2 = 0) := Iff.rfl

instance instDecidableRelExtremeGraphAdj (t : ℕ) :
    DecidableRel (extremeGraph t).Adj := fun u v ↦
  inferInstanceAs (Decidable ((chainGraph extremeUnitGraph 0 11 t).Adj u v))

/-- For every `t ≥ 1`, `extremeGraph t` is connected. -/
theorem extremeGraph_connected {t : ℕ} (ht : 1 ≤ t) : (extremeGraph t).Connected :=
  chainGraph_connected extremeUnitGraph_connected 0 11 ht

/-- For every `t ≥ 1`, `(extremeGraph t).diam = 7 * t - 1`. -/
theorem extremeGraph_diam {t : ℕ} (ht : 1 ≤ t) : (extremeGraph t).diam = 7 * t - 1 := by
  have h := chainGraph_diam_eq extremeUnitGraph_connected 0 11 ht
    (extremeUnitGraph_dist_zero_eleven.trans extremeUnitGraph_diam.symm)
  rw [extremeGraph_def, h, extremeUnitGraph_diam]
  ring_nf

/-- The 5 edges of the 5-vertex triangle-with-two-leaves building block `H_1`. -/
@[expose] def edgeIdealExtremeUnitEdges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(1, 3), s(3, 4)}

/-- The 5-vertex building-block graph `H_1` (a triangle on `{1, 2, 3}` with leaves `0-1` and
`3-4`, matching 1-based vertices `1..5` in the paper) attaining `diam(H_1) = 3`. -/
@[expose] def edgeIdealExtremeUnitGraph : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) ∈ edgeIdealExtremeUnitEdges
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization of `edgeIdealExtremeUnitGraph`. -/
@[simp, grind =]
theorem edgeIdealExtremeUnitGraph_adj_iff (u v : Fin 5) :
    edgeIdealExtremeUnitGraph.Adj u v ↔ s(u, v) ∈ edgeIdealExtremeUnitEdges := Iff.rfl

instance instDecidableRelEdgeIdealExtremeUnitGraphAdj :
    DecidableRel edgeIdealExtremeUnitGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) ∈ edgeIdealExtremeUnitEdges))

/-- `edgeIdealExtremeUnitGraph` is connected. -/
theorem edgeIdealExtremeUnitGraph_connected : edgeIdealExtremeUnitGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 5, edgeIdealExtremeUnitGraph.Reachable 0 w := fun w ↦ by
    have h01 : edgeIdealExtremeUnitGraph.Adj 0 1 := by decide
    have h12 : edgeIdealExtremeUnitGraph.Adj 1 2 := by decide
    have h13 : edgeIdealExtremeUnitGraph.Adj 1 3 := by decide
    have h34 : edgeIdealExtremeUnitGraph.Adj 3 4 := by decide
    rcases w with ⟨w, hw⟩
    interval_cases w
    · exact .rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans h13.reachable
    · exact h01.reachable.trans (h13.reachable.trans h34.reachable)
  exact (h0 u).symm.trans (h0 v)

private def edgeIdealUnitLevel (v : Fin 5) : ℕ :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | _ => 0

private lemma edgeIdealUnitLevel_adj_le {u v : Fin 5} (h : edgeIdealExtremeUnitGraph.Adj u v) :
    edgeIdealUnitLevel v ≤ edgeIdealUnitLevel u + 1 := by
  have hall : ∀ p : Fin 5 × Fin 5,
      edgeIdealExtremeUnitGraph.Adj p.1 p.2 →
        edgeIdealUnitLevel p.2 ≤ edgeIdealUnitLevel p.1 + 1 := by decide
  exact hall (u, v) h

private lemma edgeIdealUnitLevel_le_walk {v : Fin 5} (p : edgeIdealExtremeUnitGraph.Walk 0 v) :
    edgeIdealUnitLevel v ≤ p.length := by
  have haux : ∀ {u v : Fin 5} (q : edgeIdealExtremeUnitGraph.Walk u v),
      edgeIdealUnitLevel v ≤ edgeIdealUnitLevel u + q.length := by
    intro u v q
    induction q with
    | nil => simp
    | cons hadj rest ih =>
      have h1 := edgeIdealUnitLevel_adj_le hadj
      simp only [Walk.length_cons]
      omega
  simpa [edgeIdealUnitLevel] using haux p

private lemma edgeIdealExtremeUnitGraph_dist_le_three (u v : Fin 5) :
    edgeIdealExtremeUnitGraph.dist u v ≤ 3 := by
  have h01 : edgeIdealExtremeUnitGraph.Adj 0 1 := by decide
  have h12 : edgeIdealExtremeUnitGraph.Adj 1 2 := by decide
  have h13 : edgeIdealExtremeUnitGraph.Adj 1 3 := by decide
  have h23 : edgeIdealExtremeUnitGraph.Adj 2 3 := by decide
  have h34 : edgeIdealExtremeUnitGraph.Adj 3 4 := by decide
  have go : ∀ {x y : Fin 5} (p : edgeIdealExtremeUnitGraph.Walk x y),
      p.length ≤ 3 → edgeIdealExtremeUnitGraph.dist x y ≤ 3 :=
    fun p hp ↦ (SimpleGraph.dist_le p).trans hp
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  interval_cases u <;> interval_cases v
  · simp
  · simpa using go h01.toWalk (by simp)
  · simpa using go (h01.toWalk.concat h12) (by simp)
  · simpa using go (h01.toWalk.concat h13) (by simp)
  · exact go ((h01.toWalk.concat h13).concat h34) (by simp)
  · simpa using go h01.symm.toWalk (by simp)
  · simp
  · simpa using go h12.toWalk (by simp)
  · simpa using go h13.toWalk (by simp)
  · simpa using go (h13.toWalk.concat h34) (by simp)
  · simpa using go (h12.symm.toWalk.concat h01.symm) (by simp)
  · simpa using go h12.symm.toWalk (by simp)
  · simp
  · simpa using go h23.toWalk (by simp)
  · simpa using go (h23.toWalk.concat h34) (by simp)
  · simpa using go (h13.symm.toWalk.concat h01.symm) (by simp)
  · simpa using go h13.symm.toWalk (by simp)
  · simpa using go h23.symm.toWalk (by simp)
  · simp
  · simpa using go h34.toWalk (by simp)
  · exact go ((h34.symm.toWalk.concat h13.symm).concat h01.symm) (by simp)
  · simpa using go (h34.symm.toWalk.concat h13.symm) (by simp)
  · simpa using go (h34.symm.toWalk.concat h23.symm) (by simp)
  · simpa using go h34.symm.toWalk (by simp)
  · simp

/-- `edgeIdealExtremeUnitGraph.dist 0 4 = 3`. -/
theorem edgeIdealExtremeUnitGraph_dist_zero_four : edgeIdealExtremeUnitGraph.dist 0 4 = 3 := by
  refine le_antisymm (edgeIdealExtremeUnitGraph_dist_le_three 0 4) ?_
  obtain ⟨p, hp⟩ := (edgeIdealExtremeUnitGraph_connected 0 4).exists_walk_length_eq_dist
  rw [← hp]
  exact edgeIdealUnitLevel_le_walk p

/-- `edgeIdealExtremeUnitGraph` has diameter `3`. -/
theorem edgeIdealExtremeUnitGraph_diam : edgeIdealExtremeUnitGraph.diam = 3 := by
  have hediam : edgeIdealExtremeUnitGraph.ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp edgeIdealExtremeUnitGraph_connected
  refine le_antisymm ?_ ?_
  · suffices h : (edgeIdealExtremeUnitGraph.diam : ℕ∞) ≤ 3 by exact_mod_cast h
    rw [natCast_diam_eq_ediam_iff.mpr hediam, ediam_le_iff]
    intro u v
    rw [← (edgeIdealExtremeUnitGraph_connected u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (edgeIdealExtremeUnitGraph_dist_le_three u v)
  · rw [← edgeIdealExtremeUnitGraph_dist_zero_four]
    exact dist_le_diam hediam

/-- The extremal graph `H_m` formed by chaining `m` copies of `edgeIdealExtremeUnitGraph` along
bridge edges `((i, 4), (i + 1, 0))`. For `t ≥ 2`, `edgeIdealExtremeGraph (t - 1)` achieves
`diam = 4 * t - 5` and `m ∈ Ass(S / I(H)^t)`. -/
@[expose] def edgeIdealExtremeGraph (m : ℕ) : SimpleGraph (Fin m × Fin 5) :=
  chainGraph edgeIdealExtremeUnitGraph 0 4 m

/-- Definitional unfolding of `edgeIdealExtremeGraph`. -/
theorem edgeIdealExtremeGraph_def (m : ℕ) :
    edgeIdealExtremeGraph m = chainGraph edgeIdealExtremeUnitGraph 0 4 m := rfl

/-- Adjacency characterization of `edgeIdealExtremeGraph`. -/
@[simp, grind =]
theorem edgeIdealExtremeGraph_adj_iff (m : ℕ) (u v : Fin m × Fin 5) :
    (edgeIdealExtremeGraph m).Adj u v ↔
      (u.1 = v.1 ∧ edgeIdealExtremeUnitGraph.Adj u.2 v.2) ∨
      (u.1.val + 1 = v.1.val ∧ u.2 = 4 ∧ v.2 = 0) ∨
      (v.1.val + 1 = u.1.val ∧ v.2 = 4 ∧ u.2 = 0) := Iff.rfl

instance instDecidableRelEdgeIdealExtremeGraphAdj (m : ℕ) :
    DecidableRel (edgeIdealExtremeGraph m).Adj := fun u v ↦
  inferInstanceAs (Decidable ((chainGraph edgeIdealExtremeUnitGraph 0 4 m).Adj u v))

/-- For every `m ≥ 1`, `edgeIdealExtremeGraph m` is connected. -/
theorem edgeIdealExtremeGraph_connected {m : ℕ} (hm : 1 ≤ m) :
    (edgeIdealExtremeGraph m).Connected :=
  chainGraph_connected edgeIdealExtremeUnitGraph_connected 0 4 hm

/-- For every `m ≥ 1`, `(edgeIdealExtremeGraph m).diam = 4 * m - 1`. -/
theorem edgeIdealExtremeGraph_diam {m : ℕ} (hm : 1 ≤ m) :
    (edgeIdealExtremeGraph m).diam = 4 * m - 1 := by
  have h := chainGraph_diam_eq edgeIdealExtremeUnitGraph_connected 0 4 hm
    (edgeIdealExtremeUnitGraph_dist_zero_four.trans edgeIdealExtremeUnitGraph_diam.symm)
  rw [edgeIdealExtremeGraph_def, h, edgeIdealExtremeUnitGraph_diam]
  ring_nf

end ExtremalGraphs

end Papers.arxiv_2604_23428
