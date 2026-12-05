module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.Defs

/-!
# Concrete Named Graphs and Graph Families

This module defines the concrete witness graphs and graph classes studied in
Aryan Sanghi, Anubhav Dhar, and Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), under standard Lean axioms.

## Main declarations

- **Concrete witness graphs**: `eg0Graph`, `cpGraph`, `g1Graph`, `g21Graph`, `g22Graph`,
  `g3Graph`, `g4Graph`, `hsGraph`, `g4PrimeGraph`, `g4DoublePrimeGraph`, `lnGraph`.
- **Graph classes**: `IsInG1`, `IsInG2`, `IsInG3`, `IsInH4Prime`, `IsInH4`, `IsInG4`, together
  with isomorphism-invariance lemmas and small concrete graph isomorphisms.

## Source correspondence

- `Introduction.tex`, `Euler_trail.tex`, `Maximum_degree.tex`: `EG_0`, `CP_n`, `G_1`,
  `G_{2,1,n}`, `G_{2,2,n}`, `G_3`, `G_4`, `ℋ_4'`, `ℋ_4`, `𝒢_4`, `H_s`, `G_4'`, `G_4''`, `L_n`.

## Formalization Notes

- `Source_Files/Maximum_degree.tex:327-329` (`\label{def:H_4}` in `arXiv:2602.09585v1`): the
  literal definition of `ℋ_4'` omits `G ∈ 𝒢` (`IsProlific G`) and `Δ(G) ≤ 3`; `IsInH4Prime`
  includes both conditions (see `counterexample_h4_literal` in `MaxDegreeClassification.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

/-- Helper lemma for connectedness on finite graphs by reaching every vertex from `0`. -/
private lemma connected_fin_of_reachable_zero {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (h : ∀ v : Fin n, G.Reachable 0 v) : G.Connected :=
  ⟨fun u v ↦ (h u).symm.trans (h v)⟩

/-- The `6`-vertex tree `EG_0` with edges `{0,1}, {0,2}, {0,3}, {1,4}, {4,5}`. -/
def eg0Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4) ∨
    (u = 4 ∧ v = 5) ∨ (v = 4 ∧ u = 5)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency for `eg0Graph`. -/
instance instDecidableRelEg0GraphAdj : DecidableRel eg0Graph.Adj := fun u v ↦ by
  dsimp [eg0Graph]; infer_instance

/-- Adjacency characterization for `eg0Graph`. -/
@[simp, grind =]
theorem eg0Graph_adj {u v : Fin 6} :
    eg0Graph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
      (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4) ∨
      (u = 4 ∧ v = 5) ∨ (v = 4 ∧ u = 5) := Iff.rfl

/-- `eg0Graph` is connected. -/
theorem eg0Graph_connected : eg0Graph.Connected := by
  refine connected_fin_of_reachable_zero eg0Graph fun v ↦ ?_
  fin_cases v
  · exact .rfl
  · exact (by decide : eg0Graph.Adj 0 1).reachable
  · exact (by decide : eg0Graph.Adj 0 2).reachable
  · exact (by decide : eg0Graph.Adj 0 3).reachable
  · exact (by decide : eg0Graph.Adj 0 1).reachable.trans (by decide : eg0Graph.Adj 1 4).reachable
  · exact (by decide : eg0Graph.Adj 0 1).reachable.trans
      ((by decide : eg0Graph.Adj 1 4).reachable.trans (by decide : eg0Graph.Adj 4 5).reachable)

/-- `eg0Graph` is not claw-free (`{0, 1, 2, 3}` induces a claw centered at `0`). -/
theorem not_isClawFree_eg0Graph : ¬ eg0Graph.IsClawFree := by
  intro h
  rw [isClawFree_iff] at h
  refine h 0 {1, 2, 3} (by intro x hx; fin_cases x <;> simp at hx ⊢) ?_
  refine ⟨fun x hx y hy hxy hadj ↦ ?_, by decide⟩
  fin_cases x <;> fin_cases y <;> simp at hx hy hxy hadj

/-- Cycle with pendant `CP_n` on `Fin n` (for `n ≥ 4`): cycle `0 - 1 - ... - (n-2) - 0` plus
pendant `{0, n - 1}`. -/
def cpGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    4 ≤ n ∧
      ((u.1 < n - 1 ∧ v.1 < n - 1 ∧
          (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨
            (u.1 = 0 ∧ v.1 = n - 2) ∨ (v.1 = 0 ∧ u.1 = n - 2))) ∨
        (u.1 = 0 ∧ v.1 = n - 1) ∨ (v.1 = 0 ∧ u.1 = n - 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1, by rcases h.2 with ⟨_, _, _⟩ | h | h <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h2⟩; rcases h2 with ⟨_, _, _⟩ | h | h <;> omega⟩

/-- Decidable adjacency for `cpGraph n`. -/
instance instDecidableRelCpGraphAdj (n : ℕ) : DecidableRel (cpGraph n).Adj := fun u v ↦ by
  dsimp [cpGraph]; infer_instance

/-- Adjacency characterization for `cpGraph n`. -/
@[simp, grind =]
theorem cpGraph_adj {n : ℕ} {u v : Fin n} :
    (cpGraph n).Adj u v ↔
      4 ≤ n ∧
        ((u.1 < n - 1 ∧ v.1 < n - 1 ∧
            (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨
              (u.1 = 0 ∧ v.1 = n - 2) ∨ (v.1 = 0 ∧ u.1 = n - 2))) ∨
          (u.1 = 0 ∧ v.1 = n - 1) ∨ (v.1 = 0 ∧ u.1 = n - 1)) := Iff.rfl

/-- `cpGraph n` is connected for `n ≥ 4`. -/
theorem cpGraph_connected {n : ℕ} (hn : 4 ≤ n) : (cpGraph n).Connected := by
  have : NeZero n := ⟨by omega⟩
  refine connected_fin_of_reachable_zero (cpGraph n) fun v ↦ ?_
  by_cases hv : v.1 = n - 1
  · exact Adj.reachable (by simp [cpGraph_adj, hn, hv])
  · have hpath : ∀ k : ℕ, (hk : k < n - 1) → (cpGraph n).Reachable 0 ⟨k, by omega⟩ := by
      intro k hk
      induction k with
      | zero => exact .rfl
      | succ m ih =>
        refine (ih (by omega)).trans (Adj.reachable ?_)
        simp [cpGraph_adj, hn]; omega
    exact hpath v.1 (by omega)

/-- The `5`-vertex fork/chair tree `G_1` with edges `{0,1}, {0,2}, {0,3}, {1,4}`. -/
def g1Graph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency for `g1Graph`. -/
instance instDecidableRelG1GraphAdj : DecidableRel g1Graph.Adj := fun u v ↦ by
  dsimp [g1Graph]; infer_instance

/-- Adjacency characterization for `g1Graph`. -/
@[simp, grind =]
theorem g1Graph_adj {u v : Fin 5} :
    g1Graph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
      (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4) := Iff.rfl

/-- `g1Graph` is connected. -/
theorem g1Graph_connected : g1Graph.Connected := by
  refine connected_fin_of_reachable_zero g1Graph fun v ↦ ?_
  fin_cases v
  · exact .rfl
  · exact (by decide : g1Graph.Adj 0 1).reachable
  · exact (by decide : g1Graph.Adj 0 2).reachable
  · exact (by decide : g1Graph.Adj 0 3).reachable
  · exact (by decide : g1Graph.Adj 0 1).reachable.trans (by decide : g1Graph.Adj 1 4).reachable

/-- `g1Graph` is prolific. -/
theorem isProlific_g1Graph : IsProlific g1Graph :=
  ⟨g1Graph_connected, by decide, by decide⟩

/-- The graph `G_{2,1,n}` on `Fin n` (for `n ≥ 6`): path `0 - 1 - ... - (n-2)` plus pendant
`{1, n - 1}`. -/
def g21Graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    6 ≤ n ∧
      ((u.1 < n - 1 ∧ v.1 < n - 1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
        (u.1 = 1 ∧ v.1 = n - 1) ∨ (v.1 = 1 ∧ u.1 = n - 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1, by rcases h.2 with ⟨_, _, _⟩ | h | h <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h2⟩; rcases h2 with ⟨_, _, _⟩ | h | h <;> omega⟩

/-- Decidable adjacency for `g21Graph n`. -/
instance instDecidableRelG21GraphAdj (n : ℕ) : DecidableRel (g21Graph n).Adj := fun u v ↦ by
  dsimp [g21Graph]; infer_instance

/-- Adjacency characterization for `g21Graph n`. -/
@[simp, grind =]
theorem g21Graph_adj {n : ℕ} {u v : Fin n} :
    (g21Graph n).Adj u v ↔
      6 ≤ n ∧
        ((u.1 < n - 1 ∧ v.1 < n - 1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
          (u.1 = 1 ∧ v.1 = n - 1) ∨ (v.1 = 1 ∧ u.1 = n - 1)) := Iff.rfl

/-- `g21Graph n` is connected for `n ≥ 6`. -/
theorem g21Graph_connected {n : ℕ} (hn : 6 ≤ n) : (g21Graph n).Connected := by
  have : NeZero n := ⟨by omega⟩
  refine connected_fin_of_reachable_zero (g21Graph n) fun v ↦ ?_
  have hpath : ∀ k : ℕ, (hk : k < n - 1) → (g21Graph n).Reachable 0 ⟨k, by omega⟩ := by
    intro k hk
    induction k with
    | zero => exact .rfl
    | succ m ih =>
      refine (ih (by omega)).trans (Adj.reachable ?_)
      simp [g21Graph_adj, hn]; omega
  by_cases hv : v.1 = n - 1
  · refine (hpath 1 (by omega)).trans (Adj.reachable ?_)
    simp [g21Graph_adj, hn, hv]
  · exact hpath v.1 (by omega)

/-- Explicit isomorphism `eg0Graph ≃g g21Graph 6`. -/
def eg0GraphIsoG21GraphSix : eg0Graph ≃g g21Graph 6 where
  toFun
    | 0 => 1
    | 1 => 2
    | 2 => 0
    | 3 => 5
    | 4 => 3
    | 5 => 4
  invFun
    | 0 => 2
    | 1 => 0
    | 2 => 1
    | 3 => 4
    | 4 => 5
    | 5 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := by decide

/-- The graph `G_{2,2,n}` on `Fin n` (for `n ≥ 7`): path `0 - 1 - ... - (n-3)` plus pendants
`{1, n - 2}` and `{n - 4, n - 1}`. -/
def g22Graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    7 ≤ n ∧
      ((u.1 < n - 2 ∧ v.1 < n - 2 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
        (u.1 = 1 ∧ v.1 = n - 2) ∨ (v.1 = 1 ∧ u.1 = n - 2) ∨
        (u.1 = n - 4 ∧ v.1 = n - 1) ∨ (v.1 = n - 4 ∧ u.1 = n - 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1, by rcases h.2 with ⟨_, _, _⟩ | h | h | h | h <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h2⟩; rcases h2 with ⟨_, _, _⟩ | h | h | h | h <;> omega⟩

/-- Decidable adjacency for `g22Graph n`. -/
instance instDecidableRelG22GraphAdj (n : ℕ) : DecidableRel (g22Graph n).Adj := fun u v ↦ by
  dsimp [g22Graph]; infer_instance

/-- Adjacency characterization for `g22Graph n`. -/
@[simp, grind =]
theorem g22Graph_adj {n : ℕ} {u v : Fin n} :
    (g22Graph n).Adj u v ↔
      7 ≤ n ∧
        ((u.1 < n - 2 ∧ v.1 < n - 2 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
          (u.1 = 1 ∧ v.1 = n - 2) ∨ (v.1 = 1 ∧ u.1 = n - 2) ∨
          (u.1 = n - 4 ∧ v.1 = n - 1) ∨ (v.1 = n - 4 ∧ u.1 = n - 1)) := Iff.rfl

/-- `g22Graph n` is connected for `n ≥ 7`. -/
theorem g22Graph_connected {n : ℕ} (hn : 7 ≤ n) : (g22Graph n).Connected := by
  have : NeZero n := ⟨by omega⟩
  refine connected_fin_of_reachable_zero (g22Graph n) fun v ↦ ?_
  have hpath : ∀ k : ℕ, (hk : k < n - 2) → (g22Graph n).Reachable 0 ⟨k, by omega⟩ := by
    intro k hk
    induction k with
    | zero => exact .rfl
    | succ m ih =>
      refine (ih (by omega)).trans (Adj.reachable ?_)
      simp [g22Graph_adj, hn]; omega
  by_cases hv2 : v.1 = n - 2
  · refine (hpath 1 (by omega)).trans (Adj.reachable ?_)
    simp [g22Graph_adj, hn, hv2]
  · by_cases hv1 : v.1 = n - 1
    · refine (hpath (n - 4) (by omega)).trans (Adj.reachable ?_)
      simp [g22Graph_adj, hn, hv1]
    · exact hpath v.1 (by omega)

/-- The `6`-vertex graph `G_3`: path `0 - 1 - 2 - 3 - 4` plus pendant `{2, 5}`. -/
def g3Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (v = 0 ∧ u = 1) ∨
    (u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2) ∨
    (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 5)) ∨
    (u = 3 ∧ v = 4) ∨ (v = 3 ∧ u = 4)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency for `g3Graph`. -/
instance instDecidableRelG3GraphAdj : DecidableRel g3Graph.Adj := fun u v ↦ by
  dsimp [g3Graph]; infer_instance

/-- Adjacency characterization for `g3Graph`. -/
@[simp, grind =]
theorem g3Graph_adj {u v : Fin 6} :
    g3Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (v = 0 ∧ u = 1) ∨
      (u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2) ∨
      (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 5)) ∨
      (u = 3 ∧ v = 4) ∨ (v = 3 ∧ u = 4) := Iff.rfl

/-- `g3Graph` is connected. -/
theorem g3Graph_connected : g3Graph.Connected := by
  refine connected_fin_of_reachable_zero g3Graph fun v ↦ ?_
  fin_cases v
  · exact .rfl
  · exact (by decide : g3Graph.Adj 0 1).reachable
  · exact (by decide : g3Graph.Adj 0 1).reachable.trans (by decide : g3Graph.Adj 1 2).reachable
  · exact (by decide : g3Graph.Adj 0 1).reachable.trans
      ((by decide : g3Graph.Adj 1 2).reachable.trans (by decide : g3Graph.Adj 2 3).reachable)
  · exact (by decide : g3Graph.Adj 0 1).reachable.trans
      ((by decide : g3Graph.Adj 1 2).reachable.trans
        ((by decide : g3Graph.Adj 2 3).reachable.trans (by decide : g3Graph.Adj 3 4).reachable))
  · exact (by decide : g3Graph.Adj 0 1).reachable.trans
      ((by decide : g3Graph.Adj 1 2).reachable.trans (by decide : g3Graph.Adj 2 5).reachable)

/-- `g3Graph` is prolific. -/
theorem isProlific_g3Graph : IsProlific g3Graph :=
  ⟨g3Graph_connected, by decide, by decide⟩

/-- The `7`-vertex graph `G_4` with edges `{0,1}, {0,2}, {1,3}, {1,4}, {2,5}, {2,6}`. -/
def g4Graph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨
    (u = 2 ∧ (v = 5 ∨ v = 6)) ∨ (v = 2 ∧ (u = 5 ∨ u = 6))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency for `g4Graph`. -/
instance instDecidableRelG4GraphAdj : DecidableRel g4Graph.Adj := fun u v ↦ by
  dsimp [g4Graph]; infer_instance

/-- Adjacency characterization for `g4Graph`. -/
@[simp, grind =]
theorem g4Graph_adj {u v : Fin 7} :
    g4Graph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
      (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨
      (u = 2 ∧ (v = 5 ∨ v = 6)) ∨ (v = 2 ∧ (u = 5 ∨ u = 6)) := Iff.rfl

/-- `g4Graph` is connected. -/
theorem g4Graph_connected : g4Graph.Connected := by
  refine connected_fin_of_reachable_zero g4Graph fun v ↦ ?_
  fin_cases v
  · exact .rfl
  · exact (by decide : g4Graph.Adj 0 1).reachable
  · exact (by decide : g4Graph.Adj 0 2).reachable
  · exact (by decide : g4Graph.Adj 0 1).reachable.trans (by decide : g4Graph.Adj 1 3).reachable
  · exact (by decide : g4Graph.Adj 0 1).reachable.trans (by decide : g4Graph.Adj 1 4).reachable
  · exact (by decide : g4Graph.Adj 0 2).reachable.trans (by decide : g4Graph.Adj 2 5).reachable
  · exact (by decide : g4Graph.Adj 0 2).reachable.trans (by decide : g4Graph.Adj 2 6).reachable

/-- `g4Graph` is prolific. -/
theorem isProlific_g4Graph : IsProlific g4Graph :=
  ⟨g4Graph_connected, by decide, by decide⟩

/-- Explicit isomorphism `g4Graph ≃g g22Graph 7`. -/
def g4GraphIsoG22GraphSeven : g4Graph ≃g g22Graph 7 where
  toFun
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 0
    | 4 => 5
    | 5 => 4
    | 6 => 6
  invFun
    | 0 => 3
    | 1 => 1
    | 2 => 0
    | 3 => 2
    | 4 => 5
    | 5 => 4
    | 6 => 6
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := by decide

section GraphClasses

universe u v

variable {V : Type u} {W : Type v}

/-- `IsInG1 G` holds when `G` is isomorphic to `g1Graph`. -/
def IsInG1 (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g g1Graph)

/-- Definitional expansion of `IsInG1`. -/
theorem isInG1_def (G : SimpleGraph V) : IsInG1 G = Nonempty (G ≃g g1Graph) := rfl

/-- `IsInG2 G` holds when `G` is isomorphic to `g21Graph n` (`n ≥ 6`) or `g22Graph n` (`n ≥ 8`). -/
def IsInG2 (G : SimpleGraph V) : Prop :=
  (∃ n ≥ 6, Nonempty (G ≃g g21Graph n)) ∨ (∃ n ≥ 8, Nonempty (G ≃g g22Graph n))

/-- Definitional expansion of `IsInG2`. -/
theorem isInG2_def (G : SimpleGraph V) :
    IsInG2 G =
      ((∃ n ≥ 6, Nonempty (G ≃g g21Graph n)) ∨ (∃ n ≥ 8, Nonempty (G ≃g g22Graph n))) := rfl

/-- `IsInG3 G` holds when `G` is isomorphic to `g3Graph`. -/
def IsInG3 (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g g3Graph)

/-- Definitional expansion of `IsInG3`. -/
theorem isInG3_def (G : SimpleGraph V) : IsInG3 G = Nonempty (G ≃g g3Graph) := rfl

/-- Repaired class `ℋ_4'`: prolific graphs with `Δ(G) ≤ 3` consisting of a path or cycle core `S`
with only degree-`1` pendants outside `S` and pairwise distance `≥ 3` between distinct degree-`3`
vertices. -/
def IsInH4Prime (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  IsProlific G ∧ G.maxDegree ≤ 3 ∧
    (∃ S : Set V,
      (IsPathGraph (G.induce S) ∨ IsCycleGraph (G.induce S)) ∧
      (∀ w ∉ S, G.degree w = 1 ∧ ∃ u ∈ S, G.Adj w u)) ∧
    (∀ x y : V, x ≠ y → G.degree x = 3 → G.degree y = 3 → 3 ≤ G.dist x y)

/-- Definitional expansion of `IsInH4Prime`. -/
theorem isInH4Prime_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsInH4Prime G =
      (IsProlific G ∧ G.maxDegree ≤ 3 ∧
        (∃ S : Set V,
          (IsPathGraph (G.induce S) ∨ IsCycleGraph (G.induce S)) ∧
          (∀ w ∉ S, G.degree w = 1 ∧ ∃ u ∈ S, G.Adj w u)) ∧
        (∀ x y : V, x ≠ y → G.degree x = 3 → G.degree y = 3 → 3 ≤ G.dist x y)) := rfl

/-- Class `ℋ_4 = ℋ_4' \ (𝒢_1 ∪ 𝒢_2 ∪ {G_3})`. -/
def IsInH4 (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  IsInH4Prime G ∧ ¬ IsInG1 G ∧ ¬ IsInG2 G ∧ ¬ IsInG3 G

/-- Definitional expansion of `IsInH4`. -/
theorem isInH4_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsInH4 G = (IsInH4Prime G ∧ ¬ IsInG1 G ∧ ¬ IsInG2 G ∧ ¬ IsInG3 G) := rfl

/-- Class `𝒢_4 = {G_4} ∪ ℋ_4`. -/
def IsInG4 (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  Nonempty (G ≃g g4Graph) ∨ IsInH4 G

/-- Definitional expansion of `IsInG4`. -/
theorem isInG4_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsInG4 G = (Nonempty (G ≃g g4Graph) ∨ IsInH4 G) := rfl

/-- Isomorphism invariance of `IsInG1`. -/
theorem iso_isInG1_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsInG1 G ↔ IsInG1 H :=
  ⟨fun ⟨e⟩ ↦ ⟨f.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨f.trans e⟩⟩

/-- Isomorphism invariance of `IsInG2`. -/
theorem iso_isInG2_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsInG2 G ↔ IsInG2 H := by
  simp only [IsInG2]
  constructor
  · rintro (⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩)
    · exact .inl ⟨n, hn, ⟨f.symm.trans e⟩⟩
    · exact .inr ⟨n, hn, ⟨f.symm.trans e⟩⟩
  · rintro (⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩)
    · exact .inl ⟨n, hn, ⟨f.trans e⟩⟩
    · exact .inr ⟨n, hn, ⟨f.trans e⟩⟩

/-- Isomorphism invariance of `IsInG3`. -/
theorem iso_isInG3_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsInG3 G ↔ IsInG3 H :=
  ⟨fun ⟨e⟩ ↦ ⟨f.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨f.trans e⟩⟩

private lemma isInH4Prime_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) (hG : IsInH4Prime G) :
    IsInH4Prime H := by
  classical
  rcases hG with ⟨hprof, hmax, ⟨S, hcore, hpendant⟩, hdist⟩
  refine ⟨(iso_isProlific_iff f).mp hprof, f.maxDegree_eq ▸ hmax, ⟨f '' S, ?_, ?_⟩, ?_⟩
  · have hbij : Set.BijOn f S (f '' S) := f.injective.injOn.bijOn_image
    have hiso := f.induce hbij
    rcases hcore with hc | hc
    · exact .inl ((iso_isPathGraph_iff hiso).mp hc)
    · exact .inr ((iso_isCycleGraph_iff hiso).mp hc)
  · intro w hw
    have hw' : f.symm w ∉ S := fun hm ↦ hw ⟨f.symm w, hm, f.apply_symm_apply w⟩
    obtain ⟨hdeg, u, huS, hadj⟩ := hpendant (f.symm w) hw'
    refine ⟨?_, f u, ⟨u, huS, rfl⟩, ?_⟩
    · simpa [f.symm.degree_eq] using hdeg
    · simpa using f.map_adj_iff.mpr hadj
  · intro x y hxy hx hy
    have hxy' : f.symm x ≠ f.symm y := f.symm.injective.ne hxy
    have hx' : G.degree (f.symm x) = 3 := by simpa [f.symm.degree_eq] using hx
    have hy' : G.degree (f.symm y) = 3 := by simpa [f.symm.degree_eq] using hy
    have hd := hdist (f.symm x) (f.symm y) hxy' hx' hy'
    simpa [f.symm.dist_eq] using hd

/-- Isomorphism invariance of `IsInH4Prime`. -/
theorem iso_isInH4Prime_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    IsInH4Prime G ↔ IsInH4Prime H :=
  ⟨isInH4Prime_of_iso f, isInH4Prime_of_iso f.symm⟩

/-- Isomorphism invariance of `IsInH4`. -/
theorem iso_isInH4_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    IsInH4 G ↔ IsInH4 H := by
  simp only [IsInH4, iso_isInH4Prime_iff f, iso_isInG1_iff f, iso_isInG2_iff f, iso_isInG3_iff f]

/-- Isomorphism invariance of `IsInG4`. -/
theorem iso_isInG4_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    IsInG4 G ↔ IsInG4 H := by
  simp only [IsInG4, iso_isInH4_iff f]
  exact or_congr ⟨fun ⟨e⟩ ↦ ⟨f.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨f.trans e⟩⟩ Iff.rfl

end GraphClasses

/-- The `6`-vertex graph `H_s`: `4`-cycle `0 - 1 - 2 - 3 - 0` plus pendants `{0, 4}` and
`{2, 5}`. -/
def hsGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
    (u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2) ∨
    (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 5))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency for `hsGraph`. -/
instance instDecidableRelHsGraphAdj : DecidableRel hsGraph.Adj := fun u v ↦ by
  dsimp [hsGraph]; infer_instance

/-- Adjacency characterization for `hsGraph`. -/
@[simp, grind =]
theorem hsGraph_adj {u v : Fin 6} :
    hsGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
      (u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2) ∨
      (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 5)) := Iff.rfl

/-- `hsGraph` is connected. -/
theorem hsGraph_connected : hsGraph.Connected := by
  refine connected_fin_of_reachable_zero hsGraph fun v ↦ ?_
  fin_cases v
  · exact .rfl
  · exact (by decide : hsGraph.Adj 0 1).reachable
  · exact (by decide : hsGraph.Adj 0 1).reachable.trans (by decide : hsGraph.Adj 1 2).reachable
  · exact (by decide : hsGraph.Adj 0 3).reachable
  · exact (by decide : hsGraph.Adj 0 4).reachable
  · exact (by decide : hsGraph.Adj 0 1).reachable.trans
      ((by decide : hsGraph.Adj 1 2).reachable.trans (by decide : hsGraph.Adj 2 5).reachable)

/-- `hsGraph` is prolific. -/
theorem isProlific_hsGraph : IsProlific hsGraph :=
  ⟨hsGraph_connected, by decide, by decide⟩

/-- The `8`-vertex graph `G_4'`: `g4Graph` on `{0..6}` plus vertex `7` with edge `{3, 7}`. -/
def g4PrimeGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨
    (u = 2 ∧ (v = 5 ∨ v = 6)) ∨ (v = 2 ∧ (u = 5 ∨ u = 6)) ∨
    (u = 3 ∧ v = 7) ∨ (v = 3 ∧ u = 7)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency for `g4PrimeGraph`. -/
instance instDecidableRelG4PrimeGraphAdj : DecidableRel g4PrimeGraph.Adj := fun u v ↦ by
  dsimp [g4PrimeGraph]; infer_instance

/-- Adjacency characterization for `g4PrimeGraph`. -/
@[simp, grind =]
theorem g4PrimeGraph_adj {u v : Fin 8} :
    g4PrimeGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
      (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨
      (u = 2 ∧ (v = 5 ∨ v = 6)) ∨ (v = 2 ∧ (u = 5 ∨ u = 6)) ∨
      (u = 3 ∧ v = 7) ∨ (v = 3 ∧ u = 7) := Iff.rfl

/-- `g4PrimeGraph` is connected. -/
theorem g4PrimeGraph_connected : g4PrimeGraph.Connected := by
  refine connected_fin_of_reachable_zero g4PrimeGraph fun v ↦ ?_
  fin_cases v
  · exact .rfl
  · exact (by decide : g4PrimeGraph.Adj 0 1).reachable
  · exact (by decide : g4PrimeGraph.Adj 0 2).reachable
  · exact (by decide : g4PrimeGraph.Adj 0 1).reachable.trans
      (by decide : g4PrimeGraph.Adj 1 3).reachable
  · exact (by decide : g4PrimeGraph.Adj 0 1).reachable.trans
      (by decide : g4PrimeGraph.Adj 1 4).reachable
  · exact (by decide : g4PrimeGraph.Adj 0 2).reachable.trans
      (by decide : g4PrimeGraph.Adj 2 5).reachable
  · exact (by decide : g4PrimeGraph.Adj 0 2).reachable.trans
      (by decide : g4PrimeGraph.Adj 2 6).reachable
  · exact (by decide : g4PrimeGraph.Adj 0 1).reachable.trans
      ((by decide : g4PrimeGraph.Adj 1 3).reachable.trans
        (by decide : g4PrimeGraph.Adj 3 7).reachable)

/-- `g4PrimeGraph` is prolific. -/
theorem isProlific_g4PrimeGraph : IsProlific g4PrimeGraph :=
  ⟨g4PrimeGraph_connected, by decide, by decide⟩

/-- The `7`-vertex graph `G_4''`: `g4Graph` on `{0..6}` plus edge `{3, 5}`. -/
def g4DoublePrimeGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨
    (u = 2 ∧ (v = 5 ∨ v = 6)) ∨ (v = 2 ∧ (u = 5 ∨ u = 6)) ∨
    (u = 3 ∧ v = 5) ∨ (v = 3 ∧ u = 5)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency for `g4DoublePrimeGraph`. -/
instance instDecidableRelG4DoublePrimeGraphAdj : DecidableRel g4DoublePrimeGraph.Adj := fun u v ↦ by
  dsimp [g4DoublePrimeGraph]; infer_instance

/-- Adjacency characterization for `g4DoublePrimeGraph`. -/
@[simp, grind =]
theorem g4DoublePrimeGraph_adj {u v : Fin 7} :
    g4DoublePrimeGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
      (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨
      (u = 2 ∧ (v = 5 ∨ v = 6)) ∨ (v = 2 ∧ (u = 5 ∨ u = 6)) ∨
      (u = 3 ∧ v = 5) ∨ (v = 3 ∧ u = 5) := Iff.rfl

/-- `g4DoublePrimeGraph` is connected. -/
theorem g4DoublePrimeGraph_connected : g4DoublePrimeGraph.Connected := by
  refine connected_fin_of_reachable_zero g4DoublePrimeGraph fun v ↦ ?_
  fin_cases v
  · exact .rfl
  · exact (by decide : g4DoublePrimeGraph.Adj 0 1).reachable
  · exact (by decide : g4DoublePrimeGraph.Adj 0 2).reachable
  · exact (by decide : g4DoublePrimeGraph.Adj 0 1).reachable.trans
      (by decide : g4DoublePrimeGraph.Adj 1 3).reachable
  · exact (by decide : g4DoublePrimeGraph.Adj 0 1).reachable.trans
      (by decide : g4DoublePrimeGraph.Adj 1 4).reachable
  · exact (by decide : g4DoublePrimeGraph.Adj 0 2).reachable.trans
      (by decide : g4DoublePrimeGraph.Adj 2 5).reachable
  · exact (by decide : g4DoublePrimeGraph.Adj 0 2).reachable.trans
      (by decide : g4DoublePrimeGraph.Adj 2 6).reachable

/-- `g4DoublePrimeGraph` is prolific. -/
theorem isProlific_g4DoublePrimeGraph : IsProlific g4DoublePrimeGraph :=
  ⟨g4DoublePrimeGraph_connected, by decide, by decide⟩

/-- The graph `L_n` on `Fin (3 * n + 1)` (for `n ≥ 3`): path `0 - 1 - ... - (2 * n)` plus `n`
pendants `2 * n + 1 + i` (`i < n`) attached to odd path vertices `2 * i + 1`. -/
def lnGraph (n : ℕ) : SimpleGraph (Fin (3 * n + 1)) where
  Adj u v :=
    3 ≤ n ∧
      ((u.1 < 2 * n + 1 ∧ v.1 < 2 * n + 1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
        (∃ i < n, (u.1 = 2 * i + 1 ∧ v.1 = 2 * n + 1 + i) ∨
          (v.1 = 2 * i + 1 ∧ u.1 = 2 * n + 1 + i)))
  symm := ⟨fun _ _ h ↦ ⟨h.1, by
    rcases h.2 with ⟨h1, h2, h3⟩ | ⟨i, hi, h3⟩
    · exact .inl ⟨h2, h1, h3.symm⟩
    · exact .inr ⟨i, hi, h3.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hn, h2⟩
    rcases h2 with ⟨_, _, h3⟩ | ⟨i, hi, h3⟩ <;> omega⟩

/-- Decidable adjacency for `lnGraph n`. -/
instance instDecidableRelLnGraphAdj (n : ℕ) : DecidableRel (lnGraph n).Adj := fun u v ↦ by
  dsimp [lnGraph]; infer_instance

/-- Adjacency characterization for `lnGraph n`. -/
@[simp, grind =]
theorem lnGraph_adj {n : ℕ} {u v : Fin (3 * n + 1)} :
    (lnGraph n).Adj u v ↔
      3 ≤ n ∧
        ((u.1 < 2 * n + 1 ∧ v.1 < 2 * n + 1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
          (∃ i < n, (u.1 = 2 * i + 1 ∧ v.1 = 2 * n + 1 + i) ∨
            (v.1 = 2 * i + 1 ∧ u.1 = 2 * n + 1 + i))) := Iff.rfl

/-- `lnGraph n` is connected for `n ≥ 3`. -/
theorem lnGraph_connected {n : ℕ} (hn : 3 ≤ n) : (lnGraph n).Connected := by
  refine connected_fin_of_reachable_zero (lnGraph n) fun v ↦ ?_
  have hpath : ∀ k : ℕ, (hk : k < 2 * n + 1) → (lnGraph n).Reachable 0 ⟨k, by omega⟩ := by
    intro k hk
    induction k with
    | zero => exact .rfl
    | succ m ih =>
      refine (ih (by omega)).trans (Adj.reachable ?_)
      simp [lnGraph_adj, hn]; omega
  by_cases hv : v.1 < 2 * n + 1
  · exact hpath v.1 hv
  · let i := v.1 - (2 * n + 1)
    have hi : i < n := by omega
    refine (hpath (2 * i + 1) (by omega)).trans (Adj.reachable ?_)
    simp only [lnGraph_adj, hn, true_and]
    right
    exact ⟨i, hi, .inl ⟨rfl, by omega⟩⟩

end Papers.arxiv_2602_09585
