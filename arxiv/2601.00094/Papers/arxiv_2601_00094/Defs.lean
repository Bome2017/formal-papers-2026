module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Dasdan, "Bounds on Longest Simple
   Cycles in Weighted Directed Graphs via Optimum Cycle Means", arXiv:2601.00094,
   https://arxiv.org/abs/2601.00094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Quiver.PathWeight

/-!
# Core Definitions for Optimum Cycle Means and Longest Simple Cycle Bounds

This module defines the weighted directed graph objects, simple cycles, simple paths, optimum
cycle means, critical cycles and subgraphs, extremal cycle/path predicates, heuristic cycle-mean
estimators, and weight-shifting operations for `arXiv:2601.00094` (Ali Dasdan, *Bounds on Longest
Simple Cycles in Weighted Directed Graphs via Optimum Cycle Means*). All constructions build
directly on Mathlib's `Digraph` and `Quiver.Path.addWeight` and TauCeti's `ArrowWalk` /
`Digraph.AdjHom` / `Assignment` APIs, and all results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2601_00094.SimpleCycle`: a simple directed cycle in a `Digraph V`.
* `Papers.arxiv_2601_00094.SimplePath`: a simple directed path in a `Digraph V`.
* `Papers.arxiv_2601_00094.walkWeight`: additive edge-weight sum along a directed walk.
* `Papers.arxiv_2601_00094.SimpleCycle.mean`: cycle mean `w(C) / |C|` (Definition 3.1,
  `def:means`).
* `Papers.arxiv_2601_00094.minCycleMean`, `maxCycleMean`: minimum and maximum cycle means
  `λ_min` and `λ_max` (Definition 3.2, `def:opt-means`).
* `Papers.arxiv_2601_00094.IsMinCriticalCycle`, `IsMaxCriticalCycle`, `minCriticalSubgraph`,
  `maxCriticalSubgraph`: criticality notions (Section 4, `sec:criticality`).
* `Papers.arxiv_2601_00094.IsMaxWeightCycle`, `IsMaxLengthCycle`, `IsMinWeightCycle`,
  `IsMinLengthCycle`, `IsMaxWeightPath`, `IsMaxLengthPath`: extremal cycle and path predicates.
* `Papers.arxiv_2601_00094.avgCycleMean`, `geoCycleMean`, `weightDispersion`, `boundGapRatio`:
  heuristic cycle-mean estimators and gap metrics (Section 9, `sec:heuristic`).
* `Papers.arxiv_2601_00094.shiftWeight`: uniform edge-weight shift (Remark 1,
  `rem:weight-shift`).

## Main results

* `Papers.arxiv_2601_00094.instFiniteSimpleCycle`, `instFiniteSimplePath`: finiteness of simple
  cycles and simple paths in a finite directed graph.
* `Papers.arxiv_2601_00094.SimpleCycle.toSimplePath`: deleting the closing edge of a simple
  cycle yields a simple path of length `|C| - 1`.
* `Papers.arxiv_2601_00094.exists_minCriticalCycle`, `exists_maxCriticalCycle`: existence of
  min- and max-critical simple cycles.
* `Papers.arxiv_2601_00094.exists_isMaxWeightCycle`, `exists_isMaxLengthCycle`,
  `exists_isMinWeightCycle`, `exists_isMinLengthCycle`: existence of extremal simple cycles.
-/

public section

namespace Papers.arxiv_2601_00094

open TauCeti

section WalksAndCycles

variable {V : Type*} (D : Digraph V)

/-- The additive weight of a directed walk in `D` under edge-weight assignment `w`, reusing
`Quiver.Path.addWeight`. -/
def walkWeight (w : Assignment D.AdjHom ℝ) {s t : V} (p : ArrowWalk D.AdjHom s t) : ℝ :=
  @Quiver.Path.addWeight V ⟨D.AdjHom⟩ ℝ _ (fun {_ _} e ↦ w e) s t p

/-- A simple directed cycle in a digraph `D`, consisting of a base vertex `start`, a closed
`ArrowWalk` returning to `start`, and proof that it has positive length and duplicate-free tail
vertices (including length-1 self-loops). -/
structure SimpleCycle where
  /-- The base vertex where the cycle starts and ends. -/
  start : V
  /-- The underlying closed directed walk from `start` to `start`. -/
  walk : ArrowWalk D.AdjHom start start
  /-- Proof that `walk` is a simple cycle (`0 < walk.length ∧ walk.vertices.tail.Nodup`). -/
  isCycle : walk.IsCycle

/-- A simple directed path in a digraph `D`, consisting of start and end vertices and a
vertex-simple `ArrowWalk` between them. -/
structure SimplePath where
  /-- The starting vertex of the simple path. -/
  start : V
  /-- The ending vertex of the simple path. -/
  target : V
  /-- The underlying directed walk from `start` to `target`. -/
  walk : ArrowWalk D.AdjHom start target
  /-- Proof that `walk` is vertex-simple (`walk.vertices.Nodup`). -/
  isPath : walk.IsPath

variable {D}

@[simp]
theorem walkWeight_nil (w : Assignment D.AdjHom ℝ) (s : V) :
    walkWeight D w (ArrowWalk.nil s) = 0 := by
  exact @Quiver.Path.addWeight_nil V ⟨D.AdjHom⟩ ℝ _ (fun {_ _} e ↦ w e) s

@[simp]
theorem walkWeight_cons (w : Assignment D.AdjHom ℝ) {s t x : V}
    (p : ArrowWalk D.AdjHom s t) (e : D.AdjHom t x) :
    walkWeight D w (p.cons e) = walkWeight D w p + w e := by
  exact @Quiver.Path.addWeight_cons V ⟨D.AdjHom⟩ ℝ _ (fun {_ _} e ↦ w e) s t x p e

@[simp]
theorem walkWeight_comp (w : Assignment D.AdjHom ℝ) {s t x : V}
    (p : ArrowWalk D.AdjHom s t) (q : ArrowWalk D.AdjHom t x) :
    walkWeight D w (p.comp q) = walkWeight D w p + walkWeight D w q := by
  exact @Quiver.Path.addWeight_comp V ⟨D.AdjHom⟩ ℝ _ (fun {_ _} e ↦ w e) s t x p q

/-- The additive weight of a walk with constant edge weight `c` equals `p.length * c`. -/
theorem walkWeight_const (c : ℝ) {s t : V} (p : ArrowWalk D.AdjHom s t) :
    walkWeight D (fun _ _ _ ↦ c) p = (p.length : ℝ) * c := by
  have h := @Quiver.Path.addWeight_const V ⟨D.AdjHom⟩ ℝ _ c s t p
  simpa [walkWeight, nsmul_eq_mul] using h

/-- Pointwise comparison of edge weights lifts to additive walk weights. -/
theorem walkWeight_le_walkWeight {w₁ w₂ : Assignment D.AdjHom ℝ}
    (h : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), w₁ e ≤ w₂ e) {s t : V}
    (p : ArrowWalk D.AdjHom s t) :
    walkWeight D w₁ p ≤ walkWeight D w₂ p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [walkWeight_cons, walkWeight_cons]
    exact add_le_add ih (h e)

/-- Uniform edge-weight shift `w'(e) = w(e) - c` (Remark 1, `rem:weight-shift`). -/
def shiftWeight (w : Assignment D.AdjHom ℝ) (c : ℝ) : Assignment D.AdjHom ℝ :=
  w.map (· - c)

@[simp]
theorem shiftWeight_apply (w : Assignment D.AdjHom ℝ) (c : ℝ) {u v : V} (e : D.AdjHom u v) :
    shiftWeight w c e = w e - c := by
  rfl

/-- Shifting all edge weights by `-c` reduces the weight of any walk `p` by `p.length * c`. -/
theorem walkWeight_shiftWeight (w : Assignment D.AdjHom ℝ) (c : ℝ) {s t : V}
    (p : ArrowWalk D.AdjHom s t) :
    walkWeight D (shiftWeight w c) p = walkWeight D w p - (p.length : ℝ) * c := by
  induction p with
  | nil => simp [ArrowWalk.length]
  | cons p e ih =>
    have hlen : ArrowWalk.length (ArrowWalk.cons (Q := D.AdjHom) p e) =
        ArrowWalk.length (Q := D.AdjHom) p + 1 := rfl
    rw [walkWeight_cons, walkWeight_cons, shiftWeight_apply, ih, hlen, Nat.cast_add, Nat.cast_one]
    ring

/-- The length `|C|` (number of directed edges) of a simple cycle `C`. -/
def SimpleCycle.length (c : SimpleCycle D) : ℕ :=
  c.walk.length

/-- The length of a simple cycle equals the length of its underlying walk. -/
theorem SimpleCycle.length_eq_walk_length (c : SimpleCycle D) :
    c.length = c.walk.length := by
  rfl

/-- Every simple cycle has positive length `|C| ≥ 1`. -/
theorem SimpleCycle.length_pos (c : SimpleCycle D) : 0 < c.length :=
  (ArrowWalk.isCycle_def c.walk).mp c.isCycle |>.1

/-- Every simple cycle has positive real-cast length `0 < (|C| : ℝ)`. -/
theorem SimpleCycle.length_cast_pos (c : SimpleCycle D) : (0 : ℝ) < (c.length : ℝ) :=
  Nat.cast_pos.mpr c.length_pos

/-- Every simple cycle has nonzero real-cast length `(|C| : ℝ) ≠ 0`. -/
theorem SimpleCycle.length_cast_ne_zero (c : SimpleCycle D) : (c.length : ℝ) ≠ 0 :=
  ne_of_gt c.length_cast_pos

/-- The total edge weight `w(C)` of a simple cycle `C`. -/
def SimpleCycle.weight (w : Assignment D.AdjHom ℝ) (c : SimpleCycle D) : ℝ :=
  walkWeight D w c.walk

/-- The total weight of a simple cycle equals the additive weight of its underlying walk. -/
theorem SimpleCycle.weight_eq_walkWeight (w : Assignment D.AdjHom ℝ) (c : SimpleCycle D) :
    c.weight w = walkWeight D w c.walk := by
  rfl

/-- Negating all edge weights negates the weight of any walk. -/
theorem walkWeight_map_neg (w : Assignment D.AdjHom ℝ) {s t : V} (p : ArrowWalk D.AdjHom s t) :
    walkWeight D (w.map Neg.neg) p = -walkWeight D w p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [walkWeight_cons, walkWeight_cons, ih, Assignment.map_apply]
    ring

/-- The cycle mean `λ(C) = w(C) / |C|` of a simple cycle `C` (Definition 3.1, `def:means`). -/
noncomputable def SimpleCycle.mean (w : Assignment D.AdjHom ℝ) (c : SimpleCycle D) : ℝ :=
  c.weight w / (c.length : ℝ)

/-- Total weight equals length times cycle mean: `w(C) = |C| * λ(C)`. -/
theorem SimpleCycle.weight_eq_length_mul_mean (w : Assignment D.AdjHom ℝ) (c : SimpleCycle D) :
    c.weight w = (c.length : ℝ) * c.mean w := by
  rw [SimpleCycle.mean, mul_div_cancel₀ _ c.length_cast_ne_zero]

/-- Negating all edge weights negates every cycle mean. -/
theorem SimpleCycle.mean_map_neg (w : Assignment D.AdjHom ℝ) (c : SimpleCycle D) :
    c.mean (w.map Neg.neg) = -c.mean w := by
  rw [SimpleCycle.mean, SimpleCycle.mean, SimpleCycle.weight, SimpleCycle.weight,
    walkWeight_map_neg, neg_div]

/-- `λ(C) ≤ x` iff `w(C) ≤ |C| * x`. -/
theorem SimpleCycle.mean_le_iff (w : Assignment D.AdjHom ℝ) (c : SimpleCycle D) (x : ℝ) :
    c.mean w ≤ x ↔ c.weight w ≤ (c.length : ℝ) * x := by
  rw [SimpleCycle.mean, div_le_iff₀ c.length_cast_pos, mul_comm]

/-- `x ≤ λ(C)` iff `|C| * x ≤ w(C)`. -/
theorem SimpleCycle.le_mean_iff (w : Assignment D.AdjHom ℝ) (c : SimpleCycle D) (x : ℝ) :
    x ≤ c.mean w ↔ (c.length : ℝ) * x ≤ c.weight w := by
  rw [SimpleCycle.mean, le_div_iff₀ c.length_cast_pos, mul_comm]

/-- `λ(C) < x` iff `w(C) < |C| * x`. -/
theorem SimpleCycle.mean_lt_iff (w : Assignment D.AdjHom ℝ) (c : SimpleCycle D) (x : ℝ) :
    c.mean w < x ↔ c.weight w < (c.length : ℝ) * x := by
  rw [SimpleCycle.mean, div_lt_iff₀ c.length_cast_pos, mul_comm]

/-- `x < λ(C)` iff `|C| * x < w(C)`. -/
theorem SimpleCycle.lt_mean_iff (w : Assignment D.AdjHom ℝ) (c : SimpleCycle D) (x : ℝ) :
    x < c.mean w ↔ (c.length : ℝ) * x < c.weight w := by
  rw [SimpleCycle.mean, lt_div_iff₀ c.length_cast_pos, mul_comm]

/-- Shifting all edge weights by `-k` decreases a cycle's weight by `|C| * k`. -/
theorem SimpleCycle.weight_shiftWeight (w : Assignment D.AdjHom ℝ) (k : ℝ) (c : SimpleCycle D) :
    c.weight (shiftWeight w k) = c.weight w - (c.length : ℝ) * k :=
  walkWeight_shiftWeight w k c.walk

/-- Shifting all edge weights by `-k` shifts every cycle's mean by `-k`. -/
theorem SimpleCycle.mean_shiftWeight (w : Assignment D.AdjHom ℝ) (k : ℝ) (c : SimpleCycle D) :
    c.mean (shiftWeight w k) = c.mean w - k := by
  have hne := c.length_cast_ne_zero
  rw [SimpleCycle.mean, SimpleCycle.mean, SimpleCycle.weight_shiftWeight, sub_div,
    mul_div_cancel_left₀ _ hne]

/-- The length `|P|` (number of directed edges) of a simple path `P`. -/
def SimplePath.length (p : SimplePath D) : ℕ :=
  p.walk.length

/-- The length of a simple path equals the length of its underlying walk. -/
theorem SimplePath.length_eq_walk_length (p : SimplePath D) :
    p.length = p.walk.length := by
  rfl

/-- The total edge weight `w(P)` of a simple path `P`. -/
def SimplePath.weight (w : Assignment D.AdjHom ℝ) (p : SimplePath D) : ℝ :=
  walkWeight D w p.walk

/-- The total weight of a simple path equals the additive weight of its underlying walk. -/
theorem SimplePath.weight_eq_walkWeight (w : Assignment D.AdjHom ℝ) (p : SimplePath D) :
    p.weight w = walkWeight D w p.walk := by
  rfl

/-- The vertex list of a simple cycle uniquely determines the cycle. -/
theorem SimpleCycle.vertices_injective :
    Function.Injective (fun c : SimpleCycle D ↦ c.walk.vertices) := by
  intro c₁ c₂ h
  dsimp only at h
  have hs : c₁.start = c₂.start := by
    have h₁ : c₁.walk.vertices.head? = some c₁.start :=
      @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ c₁.start c₁.start c₁.walk
    have h₂ : c₂.walk.vertices.head? = some c₂.start :=
      @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ c₂.start c₂.start c₂.walk
    rw [h] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  cases c₁ with
  | mk s₁ w₁ hc₁ =>
    cases c₂ with
    | mk s₂ w₂ hc₂ =>
      dsimp only at hs h
      subst hs
      have hw : w₁ = w₂ := ArrowWalk.vertices_injective h
      subst hw
      rfl

/-- The vertex list of a simple path uniquely determines the path. -/
theorem SimplePath.vertices_injective :
    Function.Injective (fun p : SimplePath D ↦ p.walk.vertices) := by
  intro p₁ p₂ h
  dsimp only at h
  have hs : p₁.start = p₂.start := by
    have h₁ : p₁.walk.vertices.head? = some p₁.start :=
      @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ p₁.start p₁.target p₁.walk
    have h₂ : p₂.walk.vertices.head? = some p₂.start :=
      @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ p₂.start p₂.target p₂.walk
    rw [h] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  have ht : p₁.target = p₂.target := by
    have h₁ := p₁.walk.vertices_getLast?
    have h₂ := p₂.walk.vertices_getLast?
    rw [h] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  cases p₁ with
  | mk s₁ t₁ w₁ hp₁ =>
    cases p₂ with
    | mk s₂ t₂ w₂ hp₂ =>
      dsimp only at hs ht h
      subst hs
      subst ht
      have hw : w₁ = w₂ := ArrowWalk.vertices_injective h
      subst hw
      rfl

private theorem finite_list_length_le [Finite V] (N : ℕ) :
    Finite {l : List V // l.length ≤ N} := by
  let f : {l : List V // l.length ≤ N} → (Fin (N + 1) → Option V) :=
    fun l i ↦ l.1[i.1]?
  refine Finite.of_injective f ?_
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  apply Subtype.ext
  apply List.ext_getElem?
  intro k
  by_cases hk : k < N + 1
  · exact congrFun h ⟨k, hk⟩
  · dsimp only
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- A finite directed graph has only finitely many simple directed cycles. -/
instance instFiniteSimpleCycle [Finite V] : Finite (SimpleCycle D) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Finite {l : List V // l.length ≤ Fintype.card V + 1} :=
    finite_list_length_le (Fintype.card V + 1)
  refine Finite.of_injective
    (fun c : SimpleCycle D ↦
      (⟨c.walk.vertices, ?_⟩ : {l : List V // l.length ≤ Fintype.card V + 1}))
    ?_
  · have hnodup : c.walk.vertices.tail.Nodup := ((ArrowWalk.isCycle_def c.walk).mp c.isCycle).2
    have htail_le : c.walk.vertices.tail.length ≤ Fintype.card V := hnodup.length_le_card
    have hv_ne : c.walk.vertices ≠ [] :=
      @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ c.start c.start c.walk
    have hlen : c.walk.vertices.length = c.walk.vertices.tail.length + 1 := by
      cases hv : c.walk.vertices with
      | nil => exact absurd hv hv_ne
      | cons hd tl => simp
    omega
  · intro c₁ c₂ h
    exact SimpleCycle.vertices_injective (congrArg Subtype.val h)

/-- A finite directed graph has only finitely many simple directed paths. -/
instance instFiniteSimplePath [Finite V] : Finite (SimplePath D) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Finite {l : List V // l.length ≤ Fintype.card V} :=
    finite_list_length_le (Fintype.card V)
  refine Finite.of_injective
    (fun p : SimplePath D ↦ (⟨p.walk.vertices, ?_⟩ : {l : List V // l.length ≤ Fintype.card V}))
    ?_
  · have hnodup : p.walk.vertices.Nodup := (ArrowWalk.isPath_def p.walk).mp p.isPath
    exact hnodup.length_le_card
  · intro p₁ p₂ h
    exact SimplePath.vertices_injective (congrArg Subtype.val h)

/-- Every digraph with a simple cycle has at least one directed edge. -/
theorem nonempty_edge_of_nonempty_simpleCycle (hC : Nonempty (SimpleCycle D)) :
    Nonempty (Σ u v : V, D.AdjHom u v) := by
  obtain ⟨c⟩ := hC
  have hne : c.walk.arrows ≠ [] := c.isCycle.arrows_ne_nil
  cases ha : c.walk.arrows with
  | nil => exact absurd ha hne
  | cons a _ => exact ⟨a⟩

/-- Every digraph with a simple cycle has a nonempty vertex type. -/
theorem nonempty_vertex_of_nonempty_simpleCycle (hC : Nonempty (SimpleCycle D)) : Nonempty V :=
  let ⟨c⟩ := hC
  ⟨c.start⟩

/-- A simple cycle always decomposes as a simple path followed by its closing edge, with the path
having length `|C| - 1` and weight `w(C) - w(e)`. -/
theorem SimpleCycle.exists_toSimplePath (c : SimpleCycle D) :
    ∃ (p : SimplePath D) (e : D.AdjHom p.target c.start),
      p.start = c.start ∧
      p.length + 1 = c.length ∧
      ∀ w : Assignment D.AdjHom ℝ, c.weight w = p.weight w + w e := by
  cases c with
  | mk s w hc =>
    cases w with
    | nil =>
      have hpos : 0 < (ArrowWalk.nil s : ArrowWalk D.AdjHom s s).length :=
        ((ArrowWalk.isCycle_def _).mp hc).1
      simp [ArrowWalk.length] at hpos
    | @cons t _ p e =>
      have hp_isPath : ArrowWalk.IsPath (Q := D.AdjHom) p := by
        rw [ArrowWalk.isPath_def]
        have htail : (ArrowWalk.cons (Q := D.AdjHom) p e).vertices.tail.Nodup :=
          ((ArrowWalk.isCycle_def _).mp hc).2
        have hverts : (ArrowWalk.cons (Q := D.AdjHom) p e).vertices =
            ArrowWalk.vertices (Q := D.AdjHom) p ++ [s] := by
          rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        have hp_head : (ArrowWalk.vertices (Q := D.AdjHom) p).head? = some s :=
          @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ s t p
        cases hpv : ArrowWalk.vertices (Q := D.AdjHom) p with
        | nil =>
          rw [hpv] at hp_head
          simp at hp_head
        | cons hd tl =>
          rw [hpv] at hp_head
          have hhd : hd = s := Option.some.inj hp_head
          subst hhd
          rw [hverts, hpv, List.cons_append, List.tail_cons] at htail
          rw [List.nodup_append] at htail
          rw [List.nodup_cons]
          refine ⟨fun hmem ↦ ?_, htail.1⟩
          exact htail.2.2 hd hmem hd (List.mem_singleton_self hd) rfl
      refine ⟨⟨s, t, p, hp_isPath⟩, e, rfl, rfl, fun wt ↦ ?_⟩
      exact walkWeight_cons wt p e

/-- The trivial zero-length simple path at a vertex `v`. -/
def SimplePath.nil (v : V) : SimplePath D :=
  ⟨v, v, ArrowWalk.nil v, ArrowWalk.isPath_nil v⟩

@[simp]
theorem SimplePath.nil_start (v : V) : (SimplePath.nil (D := D) v).start = v := by
  rfl

@[simp]
theorem SimplePath.nil_target (v : V) : (SimplePath.nil (D := D) v).target = v := by
  rfl

@[simp]
theorem SimplePath.nil_length (v : V) : (SimplePath.nil (D := D) v).length = 0 := by
  rfl

@[simp]
theorem SimplePath.nil_weight (w : Assignment D.AdjHom ℝ) (v : V) :
    (SimplePath.nil (D := D) v).weight w = 0 :=
  walkWeight_nil w v

end WalksAndCycles

section EdgeAndCycleExtrema

variable {V : Type*} (D : Digraph V) (w : Assignment D.AdjHom ℝ)

/-- Minimum individual edge weight `w_min` over all edges of `D` (Section 2, `sec:graph`). -/
noncomputable def minEdgeWeight : ℝ :=
  sInf (Set.range fun e : Σ u v : V, D.AdjHom u v ↦ w e.2.2)

/-- Maximum individual edge weight `w_max` over all edges of `D` (Section 2, `sec:graph`). -/
noncomputable def maxEdgeWeight : ℝ :=
  sSup (Set.range fun e : Σ u v : V, D.AdjHom u v ↦ w e.2.2)

/-- Minimum cycle mean `λ_min = min_{C ∈ G} λ(C)` over all simple cycles of `D` (Definition 3.2,
`def:opt-means`). -/
noncomputable def minCycleMean : ℝ :=
  sInf (Set.range fun c : SimpleCycle D ↦ c.mean w)

/-- Maximum cycle mean `λ_max = max_{C ∈ G} λ(C)` over all simple cycles of `D` (Definition 3.2,
`def:opt-means`). -/
noncomputable def maxCycleMean : ℝ :=
  sSup (Set.range fun c : SimpleCycle D ↦ c.mean w)

/-- Predicate stating that `c` is a min-critical simple cycle (`λ(c) = λ_min`; Section 4,
`sec:criticality`). -/
def IsMinCriticalCycle (c : SimpleCycle D) : Prop :=
  c.mean w = minCycleMean D w

/-- Predicate stating that `c` is a max-critical simple cycle (`λ(c) = λ_max`; Section 4,
`sec:criticality`). -/
def IsMaxCriticalCycle (c : SimpleCycle D) : Prop :=
  c.mean w = maxCycleMean D w

/-- The set `𝒞_min` of all min-critical simple cycles in `D`. -/
def minCriticalCycles : Set (SimpleCycle D) :=
  {c | IsMinCriticalCycle D w c}

/-- The set `𝒞_max` of all max-critical simple cycles in `D`. -/
def maxCriticalCycles : Set (SimpleCycle D) :=
  {c | IsMaxCriticalCycle D w c}

/-- LP feasibility condition `d(v) - d(u) ≤ w(u, v) - λ` for a node potential `d` (Section 3,
`sec:opt-means`). -/
def IsMinMeanPotential (lam : ℝ) (d : V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄ (e : D.AdjHom u v), d v - d u ≤ w e - lam

/-- Dual LP feasibility condition `w(u, v) - λ ≤ d(v) - d(u)` for a node potential `d` (Section 3,
`sec:opt-means`). -/
def IsMaxMeanPotential (lam : ℝ) (d : V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄ (e : D.AdjHom u v), w e - lam ≤ d v - d u

/-- An edge `(u, v)` is min-critical with respect to a potential `d` when
`d(v) - d(u) = w(u, v) - λ_min` (Section 4, `sec:criticality`). -/
def IsMinCriticalEdge (d : V → ℝ) {u v : V} (e : D.AdjHom u v) : Prop :=
  d v - d u = w e - minCycleMean D w

/-- An edge `(u, v)` is max-critical with respect to a potential `d` when
`d(v) - d(u) = w(u, v) - λ_max` (Section 4, `sec:criticality`). -/
def IsMaxCriticalEdge (d : V → ℝ) {u v : V} (e : D.AdjHom u v) : Prop :=
  d v - d u = w e - maxCycleMean D w

/-- The min-critical subgraph `G_min` consisting of all min-critical edges for potential `d`
(Section 4, `sec:criticality`). -/
def minCriticalSubgraph (d : V → ℝ) : Digraph V where
  Adj u v := ∃ e : D.AdjHom u v, IsMinCriticalEdge D w d e

/-- The max-critical subgraph `G_max` consisting of all max-critical edges for potential `d`
(Section 4, `sec:criticality`). -/
def maxCriticalSubgraph (d : V → ℝ) : Digraph V where
  Adj u v := ∃ e : D.AdjHom u v, IsMaxCriticalEdge D w d e

/-- A simple cycle `c` is a max-weight cycle (`L_w`) if `w(c') ≤ w(c)` for all simple cycles `c'`.
-/
def IsMaxWeightCycle (c : SimpleCycle D) : Prop :=
  ∀ c' : SimpleCycle D, c'.weight w ≤ c.weight w

/-- A simple cycle `c` is a max-length cycle (`L_l`) if `|c'| ≤ |c|` for all simple cycles `c'`. -/
def IsMaxLengthCycle (c : SimpleCycle D) : Prop :=
  ∀ c' : SimpleCycle D, c'.length ≤ c.length

/-- A simple cycle `c` is a min-weight cycle (`S_w`) if `w(c) ≤ w(c')` for all simple cycles `c'`.
-/
def IsMinWeightCycle (c : SimpleCycle D) : Prop :=
  ∀ c' : SimpleCycle D, c.weight w ≤ c'.weight w

/-- A simple cycle `c` is a min-length cycle (`S_l`) if `|c| ≤ |c'|` for all simple cycles `c'`. -/
def IsMinLengthCycle (c : SimpleCycle D) : Prop :=
  ∀ c' : SimpleCycle D, c.length ≤ c'.length

/-- A simple path `p` is a max-weight simple path (`P_w`) if `w(p') ≤ w(p)` for all simple paths
`p'`. -/
def IsMaxWeightPath (p : SimplePath D) : Prop :=
  ∀ p' : SimplePath D, p'.weight w ≤ p.weight w

/-- A simple path `p` is a max-length simple path (`P_l`) if `|p'| ≤ |p|` for all simple paths
`p'`. -/
def IsMaxLengthPath (p : SimplePath D) : Prop :=
  ∀ p' : SimplePath D, p'.length ≤ p.length

/-- Maximum length `max_{C ∈ 𝒞_max} |C|` among all max-critical simple cycles. -/
noncomputable def maxCritMaxLength : ℕ :=
  sSup (SimpleCycle.length '' maxCriticalCycles D w)

/-- Minimum length `min_{C ∈ 𝒞_max} |C|` among all max-critical simple cycles. -/
noncomputable def maxCritMinLength : ℕ :=
  sInf (SimpleCycle.length '' maxCriticalCycles D w)

/-- Maximum length `max_{C ∈ 𝒞_min} |C|` among all min-critical simple cycles. -/
noncomputable def minCritMaxLength : ℕ :=
  sSup (SimpleCycle.length '' minCriticalCycles D w)

/-- Minimum length `min_{C ∈ 𝒞_min} |C|` among all min-critical simple cycles. -/
noncomputable def minCritMinLength : ℕ :=
  sInf (SimpleCycle.length '' minCriticalCycles D w)

/-- Maximum weight `max_{C ∈ 𝒞_min} w(C)` among all min-critical simple cycles. -/
noncomputable def minCritMaxWeight : ℝ :=
  sSup (SimpleCycle.weight w '' minCriticalCycles D w)

/-- Minimum weight `min_{C ∈ 𝒞_max} w(C)` among all max-critical simple cycles. -/
noncomputable def maxCritMinWeight : ℝ :=
  sInf (SimpleCycle.weight w '' maxCriticalCycles D w)

/-- Arithmetic mean estimator `λ_avg = (λ_min + λ_max) / 2` (Section 9, `sec:heuristic`). -/
noncomputable def avgCycleMean : ℝ :=
  (minCycleMean D w + maxCycleMean D w) / 2

/-- Geometric mean estimator `λ_geo = √(λ_min · λ_max)` (Section 9, `sec:heuristic`). -/
noncomputable def geoCycleMean : ℝ :=
  Real.sqrt (minCycleMean D w * maxCycleMean D w)

/-- Weight dispersion `δ = (λ_max - λ_min) / |λ_max + λ_min|` (Section 9, `sec:heuristic`). -/
noncomputable def weightDispersion : ℝ :=
  (maxCycleMean D w - minCycleMean D w) / |maxCycleMean D w + minCycleMean D w|

/-- Bound gap ratio `ρ = (λ_max - λ_min) / |λ_max|` (Section 9, `sec:heuristic`). -/
noncomputable def boundGapRatio : ℝ :=
  (maxCycleMean D w - minCycleMean D w) / |maxCycleMean D w|

end EdgeAndCycleExtrema

section BasicExistenceAndAPI

variable {V : Type*} {D : Digraph V} {w : Assignment D.AdjHom ℝ}

/-- Every directed edge weight is at least `w_min`. -/
theorem minEdgeWeight_le [Finite V] {u v : V} (e : D.AdjHom u v) :
    minEdgeWeight D w ≤ w e := by
  have hfin : (Set.range fun a : Σ x y : V, D.AdjHom x y ↦ w a.2.2).Finite :=
    Set.finite_range _
  exact csInf_le hfin.bddBelow ⟨⟨u, v, e⟩, rfl⟩

/-- Every directed edge weight is at most `w_max`. -/
theorem le_maxEdgeWeight [Finite V] {u v : V} (e : D.AdjHom u v) :
    w e ≤ maxEdgeWeight D w := by
  have hfin : (Set.range fun a : Σ x y : V, D.AdjHom x y ↦ w a.2.2).Finite :=
    Set.finite_range _
  exact le_csSup hfin.bddAbove ⟨⟨u, v, e⟩, rfl⟩

/-- When `D` has at least one edge, `w_min` is achieved by some edge. -/
theorem exists_minEdgeWeight [Finite V] (hE : Nonempty (Σ u v : V, D.AdjHom u v)) :
    ∃ u v : V, ∃ e : D.AdjHom u v, w e = minEdgeWeight D w := by
  obtain ⟨⟨u, v, e⟩, hmin⟩ := Finite.exists_min (fun a : Σ x y : V, D.AdjHom x y ↦ w a.2.2)
  refine ⟨u, v, e, le_antisymm ?_ (minEdgeWeight_le e)⟩
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨a, rfl⟩; exact hmin a)

/-- When `D` has at least one edge, `w_max` is achieved by some edge. -/
theorem exists_maxEdgeWeight [Finite V] (hE : Nonempty (Σ u v : V, D.AdjHom u v)) :
    ∃ u v : V, ∃ e : D.AdjHom u v, w e = maxEdgeWeight D w := by
  obtain ⟨⟨u, v, e⟩, hmax⟩ := Finite.exists_max (fun a : Σ x y : V, D.AdjHom x y ↦ w a.2.2)
  refine ⟨u, v, e, le_antisymm (le_maxEdgeWeight e) ?_⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨a, rfl⟩; exact hmax a)

/-- Every simple cycle's mean is at least `λ_min`. -/
theorem minCycleMean_le [Finite V] (c : SimpleCycle D) :
    minCycleMean D w ≤ c.mean w := by
  have hfin : (Set.range fun c' : SimpleCycle D ↦ c'.mean w).Finite := Set.finite_range _
  exact csInf_le hfin.bddBelow ⟨c, rfl⟩

/-- Every simple cycle's mean is at most `λ_max`. -/
theorem le_maxCycleMean [Finite V] (c : SimpleCycle D) :
    c.mean w ≤ maxCycleMean D w := by
  have hfin : (Set.range fun c' : SimpleCycle D ↦ c'.mean w).Finite := Set.finite_range _
  exact le_csSup hfin.bddAbove ⟨c, rfl⟩

/-- Lower bound characterization of `minCycleMean`: if `a ≤ λ(C)` for all cycles `C`, then
`a ≤ λ_min`. -/
theorem le_minCycleMean (hC : Nonempty (SimpleCycle D)) {a : ℝ}
    (ha : ∀ c : SimpleCycle D, a ≤ c.mean w) :
    a ≤ minCycleMean D w :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨c, rfl⟩; exact ha c)

/-- Upper bound characterization of `maxCycleMean`: if `λ(C) ≤ a` for all cycles `C`, then
`λ_max ≤ a`. -/
theorem maxCycleMean_le (hC : Nonempty (SimpleCycle D)) {a : ℝ}
    (ha : ∀ c : SimpleCycle D, c.mean w ≤ a) :
    maxCycleMean D w ≤ a :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨c, rfl⟩; exact ha c)

/-- Every finite digraph containing a simple cycle has at least one min-critical simple cycle
(Section 5, `main.tex:253-257`). -/
theorem exists_minCriticalCycle [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMinCriticalCycle D w c := by
  obtain ⟨c, hc⟩ := Finite.exists_min (fun c' : SimpleCycle D ↦ c'.mean w)
  exact ⟨c, le_antisymm (le_minCycleMean hC hc) (minCycleMean_le c)⟩

/-- Every finite digraph containing a simple cycle has at least one max-critical simple cycle
(Section 5, `main.tex:253-257`). -/
theorem exists_maxCriticalCycle [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMaxCriticalCycle D w c := by
  obtain ⟨c, hc⟩ := Finite.exists_max (fun c' : SimpleCycle D ↦ c'.mean w)
  exact ⟨c, le_antisymm (le_maxCycleMean c) (maxCycleMean_le hC hc)⟩

/-- The set `𝒞_min` of min-critical cycles is nonempty when `D` contains a cycle. -/
theorem minCriticalCycles_nonempty [Finite V] (hC : Nonempty (SimpleCycle D)) :
    (minCriticalCycles D w).Nonempty :=
  exists_minCriticalCycle hC

/-- The set `𝒞_max` of max-critical cycles is nonempty when `D` contains a cycle. -/
theorem maxCriticalCycles_nonempty [Finite V] (hC : Nonempty (SimpleCycle D)) :
    (maxCriticalCycles D w).Nonempty :=
  exists_maxCriticalCycle hC

/-- `λ_min ≤ λ_max` in any finite digraph with at least one simple cycle. -/
theorem minCycleMean_le_maxCycleMean [Finite V] (hC : Nonempty (SimpleCycle D)) :
    minCycleMean D w ≤ maxCycleMean D w := by
  obtain ⟨c⟩ := hC
  exact le_trans (minCycleMean_le c) (le_maxCycleMean c)

/-- Existence of a max-weight simple cycle in any finite digraph with a cycle. -/
theorem exists_isMaxWeightCycle [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMaxWeightCycle D w c :=
  Finite.exists_max (fun c : SimpleCycle D ↦ c.weight w)

/-- Existence of a max-length simple cycle in any finite digraph with a cycle. -/
theorem exists_isMaxLengthCycle [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMaxLengthCycle D c :=
  Finite.exists_max (fun c : SimpleCycle D ↦ c.length)

/-- Existence of a min-weight simple cycle in any finite digraph with a cycle. -/
theorem exists_isMinWeightCycle [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMinWeightCycle D w c :=
  Finite.exists_min (fun c : SimpleCycle D ↦ c.weight w)

/-- Existence of a min-length simple cycle in any finite digraph with a cycle. -/
theorem exists_isMinLengthCycle [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMinLengthCycle D c :=
  Finite.exists_min (fun c : SimpleCycle D ↦ c.length)

/-- Existence of a max-weight simple path in any finite digraph with a vertex. -/
theorem exists_isMaxWeightPath [Finite V] [Nonempty V] :
    ∃ p : SimplePath D, IsMaxWeightPath D w p := by
  have _ : Nonempty (SimplePath D) := ⟨SimplePath.nil (Classical.arbitrary V)⟩
  exact Finite.exists_max (fun p : SimplePath D ↦ p.weight w)

/-- Existence of a max-length simple path in any finite digraph with a vertex. -/
theorem exists_isMaxLengthPath [Finite V] [Nonempty V] :
    ∃ p : SimplePath D, IsMaxLengthPath D p := by
  have _ : Nonempty (SimplePath D) := ⟨SimplePath.nil (Classical.arbitrary V)⟩
  exact Finite.exists_max (fun p : SimplePath D ↦ p.length)

/-- Every max-critical cycle has length at most `maxCritMaxLength D w`. -/
theorem le_maxCritMaxLength [Finite V] {c : SimpleCycle D} (hc : IsMaxCriticalCycle D w c) :
    c.length ≤ maxCritMaxLength D w := by
  have hfin : (SimpleCycle.length '' maxCriticalCycles D w).Finite :=
    (Set.toFinite _).image _
  exact le_csSup hfin.bddAbove ⟨c, hc, rfl⟩

/-- `maxCritMaxLength D w` is achieved by some max-critical simple cycle. -/
theorem exists_eq_maxCritMaxLength [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMaxCriticalCycle D w c ∧ c.length = maxCritMaxLength D w := by
  have hfin : (SimpleCycle.length '' maxCriticalCycles D w).Finite :=
    (Set.toFinite _).image _
  have hne : (SimpleCycle.length '' maxCriticalCycles D w).Nonempty :=
    (maxCriticalCycles_nonempty hC).image _
  obtain ⟨c, hc, hlen⟩ := Nat.sSup_mem hne hfin.bddAbove
  exact ⟨c, hc, hlen⟩

/-- `maxCritMinLength D w` is at most the length of every max-critical cycle. -/
theorem maxCritMinLength_le {c : SimpleCycle D} (hc : IsMaxCriticalCycle D w c) :
    maxCritMinLength D w ≤ c.length :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- `maxCritMinLength D w` is achieved by some max-critical simple cycle. -/
theorem exists_eq_maxCritMinLength [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMaxCriticalCycle D w c ∧ c.length = maxCritMinLength D w := by
  have hne : (SimpleCycle.length '' maxCriticalCycles D w).Nonempty :=
    (maxCriticalCycles_nonempty hC).image _
  obtain ⟨c, hc, hlen⟩ := Nat.sInf_mem hne
  exact ⟨c, hc, hlen⟩

/-- Every min-critical cycle has length at most `minCritMaxLength D w`. -/
theorem le_minCritMaxLength [Finite V] {c : SimpleCycle D} (hc : IsMinCriticalCycle D w c) :
    c.length ≤ minCritMaxLength D w := by
  have hfin : (SimpleCycle.length '' minCriticalCycles D w).Finite :=
    (Set.toFinite _).image _
  exact le_csSup hfin.bddAbove ⟨c, hc, rfl⟩

/-- `minCritMaxLength D w` is achieved by some min-critical simple cycle. -/
theorem exists_eq_minCritMaxLength [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMinCriticalCycle D w c ∧ c.length = minCritMaxLength D w := by
  have hfin : (SimpleCycle.length '' minCriticalCycles D w).Finite :=
    (Set.toFinite _).image _
  have hne : (SimpleCycle.length '' minCriticalCycles D w).Nonempty :=
    (minCriticalCycles_nonempty hC).image _
  obtain ⟨c, hc, hlen⟩ := Nat.sSup_mem hne hfin.bddAbove
  exact ⟨c, hc, hlen⟩

/-- `minCritMinLength D w` is at most the length of every min-critical cycle. -/
theorem minCritMinLength_le {c : SimpleCycle D} (hc : IsMinCriticalCycle D w c) :
    minCritMinLength D w ≤ c.length :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- `minCritMinLength D w` is achieved by some min-critical simple cycle. -/
theorem exists_eq_minCritMinLength [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMinCriticalCycle D w c ∧ c.length = minCritMinLength D w := by
  have hne : (SimpleCycle.length '' minCriticalCycles D w).Nonempty :=
    (minCriticalCycles_nonempty hC).image _
  obtain ⟨c, hc, hlen⟩ := Nat.sInf_mem hne
  exact ⟨c, hc, hlen⟩

/-- Every min-critical cycle has weight at most `minCritMaxWeight D w`. -/
theorem le_minCritMaxWeight [Finite V] {c : SimpleCycle D} (hc : IsMinCriticalCycle D w c) :
    c.weight w ≤ minCritMaxWeight D w := by
  have hfin : (SimpleCycle.weight w '' minCriticalCycles D w).Finite :=
    (Set.toFinite _).image _
  exact le_csSup hfin.bddAbove ⟨c, hc, rfl⟩

/-- `minCritMaxWeight D w` is achieved by some min-critical simple cycle. -/
theorem exists_eq_minCritMaxWeight [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMinCriticalCycle D w c ∧ c.weight w = minCritMaxWeight D w := by
  have hne : (minCriticalCycles D w).Nonempty := minCriticalCycles_nonempty hC
  have _ : Nonempty (minCriticalCycles D w) := hne.to_subtype
  obtain ⟨⟨c, hc⟩, hmax⟩ := Finite.exists_max (fun x : minCriticalCycles D w ↦ x.1.weight w)
  refine ⟨c, hc, le_antisymm (le_minCritMaxWeight hc) ?_⟩
  exact csSup_le (hne.image _) (by rintro _ ⟨c', hc', rfl⟩; exact hmax ⟨c', hc'⟩)

/-- `maxCritMinWeight D w` is at most the weight of every max-critical cycle. -/
theorem maxCritMinWeight_le [Finite V] {c : SimpleCycle D} (hc : IsMaxCriticalCycle D w c) :
    maxCritMinWeight D w ≤ c.weight w := by
  have hfin : (SimpleCycle.weight w '' maxCriticalCycles D w).Finite :=
    (Set.toFinite _).image _
  exact csInf_le hfin.bddBelow ⟨c, hc, rfl⟩

/-- `maxCritMinWeight D w` is achieved by some max-critical simple cycle. -/
theorem exists_eq_maxCritMinWeight [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ c : SimpleCycle D, IsMaxCriticalCycle D w c ∧ c.weight w = maxCritMinWeight D w := by
  have hfin : (maxCriticalCycles D w).Finite := Set.toFinite _
  have hne : (maxCriticalCycles D w).Nonempty := maxCriticalCycles_nonempty hC
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image _ (SimpleCycle.weight w) hfin hne
  refine ⟨c, hc, le_antisymm ?_ (maxCritMinWeight_le hc)⟩
  exact le_csInf (hne.image _) (by rintro _ ⟨c', hc', rfl⟩; exact hmin c' hc')

/-- A min-critical cycle satisfies `λ(C) = λ_min`. -/
theorem isMinCriticalCycle_iff {c : SimpleCycle D} :
    IsMinCriticalCycle D w c ↔ c.mean w = minCycleMean D w := by
  rfl

/-- A max-critical cycle satisfies `λ(C) = λ_max`. -/
theorem isMaxCriticalCycle_iff {c : SimpleCycle D} :
    IsMaxCriticalCycle D w c ↔ c.mean w = maxCycleMean D w := by
  rfl

/-- Characterization of `IsMinMeanPotential`. -/
theorem isMinMeanPotential_iff {lam : ℝ} {d : V → ℝ} :
    IsMinMeanPotential D w lam d ↔ ∀ ⦃u v : V⦄ (e : D.AdjHom u v), d v - d u ≤ w e - lam := by
  rfl

/-- Characterization of `IsMaxMeanPotential`. -/
theorem isMaxMeanPotential_iff {lam : ℝ} {d : V → ℝ} :
    IsMaxMeanPotential D w lam d ↔ ∀ ⦃u v : V⦄ (e : D.AdjHom u v), w e - lam ≤ d v - d u := by
  rfl

/-- Characterization of `IsMinCriticalEdge`. -/
theorem isMinCriticalEdge_iff {d : V → ℝ} {u v : V} {e : D.AdjHom u v} :
    IsMinCriticalEdge D w d e ↔ d v - d u = w e - minCycleMean D w := by
  rfl

/-- Characterization of `IsMaxCriticalEdge`. -/
theorem isMaxCriticalEdge_iff {d : V → ℝ} {u v : V} {e : D.AdjHom u v} :
    IsMaxCriticalEdge D w d e ↔ d v - d u = w e - maxCycleMean D w := by
  rfl

/-- Characterization of `IsMaxWeightCycle`. -/
theorem isMaxWeightCycle_iff {c : SimpleCycle D} :
    IsMaxWeightCycle D w c ↔ ∀ c' : SimpleCycle D, c'.weight w ≤ c.weight w := by
  rfl

/-- Characterization of `IsMaxLengthCycle`. -/
theorem isMaxLengthCycle_iff {c : SimpleCycle D} :
    IsMaxLengthCycle D c ↔ ∀ c' : SimpleCycle D, c'.length ≤ c.length := by
  rfl

/-- Characterization of `IsMinWeightCycle`. -/
theorem isMinWeightCycle_iff {c : SimpleCycle D} :
    IsMinWeightCycle D w c ↔ ∀ c' : SimpleCycle D, c.weight w ≤ c'.weight w := by
  rfl

/-- Characterization of `IsMinLengthCycle`. -/
theorem isMinLengthCycle_iff {c : SimpleCycle D} :
    IsMinLengthCycle D c ↔ ∀ c' : SimpleCycle D, c.length ≤ c'.length := by
  rfl

/-- Characterization of `IsMaxWeightPath`. -/
theorem isMaxWeightPath_iff {p : SimplePath D} :
    IsMaxWeightPath D w p ↔ ∀ p' : SimplePath D, p'.weight w ≤ p.weight w := by
  rfl

/-- Characterization of `IsMaxLengthPath`. -/
theorem isMaxLengthPath_iff {p : SimplePath D} :
    IsMaxLengthPath D p ↔ ∀ p' : SimplePath D, p'.length ≤ p.length := by
  rfl

/-- Membership in `minCriticalCycles`. -/
theorem mem_minCriticalCycles_iff {c : SimpleCycle D} :
    c ∈ minCriticalCycles D w ↔ IsMinCriticalCycle D w c := by
  rfl

/-- Membership in `maxCriticalCycles`. -/
theorem mem_maxCriticalCycles_iff {c : SimpleCycle D} :
    c ∈ maxCriticalCycles D w ↔ IsMaxCriticalCycle D w c := by
  rfl

/-- A min-critical cycle satisfies `w(C) = |C| * λ_min`. -/
theorem IsMinCriticalCycle.weight_eq {c : SimpleCycle D} (hc : IsMinCriticalCycle D w c) :
    c.weight w = (c.length : ℝ) * minCycleMean D w := by
  rw [c.weight_eq_length_mul_mean w, hc]

/-- A max-critical cycle satisfies `w(C) = |C| * λ_max`. -/
theorem IsMaxCriticalCycle.weight_eq {c : SimpleCycle D} (hc : IsMaxCriticalCycle D w c) :
    c.weight w = (c.length : ℝ) * maxCycleMean D w := by
  rw [c.weight_eq_length_mul_mean w, hc]

/-- `2 * λ_avg = λ_min + λ_max`. -/
theorem two_mul_avgCycleMean :
    2 * avgCycleMean D w = minCycleMean D w + maxCycleMean D w := by
  unfold avgCycleMean
  ring

/-- `λ_avg` is the midpoint of `[λ_min, λ_max]`: `λ_max - λ_avg = (λ_max - λ_min) / 2`. -/
theorem maxCycleMean_sub_avgCycleMean :
    maxCycleMean D w - avgCycleMean D w = (maxCycleMean D w - minCycleMean D w) / 2 := by
  unfold avgCycleMean
  ring

/-- `λ_avg - λ_min = (λ_max - λ_min) / 2`. -/
theorem avgCycleMean_sub_minCycleMean :
    avgCycleMean D w - minCycleMean D w = (maxCycleMean D w - minCycleMean D w) / 2 := by
  unfold avgCycleMean
  ring

/-- `λ_geo ≥ 0` unconditionally. -/
theorem geoCycleMean_nonneg : 0 ≤ geoCycleMean D w :=
  Real.sqrt_nonneg _

/-- When `λ_min ≥ 0` and `λ_max ≥ 0`, `λ_geo ^ 2 = λ_min * λ_max`. -/
theorem geoCycleMean_sq (hmin : 0 ≤ minCycleMean D w) (hmax : 0 ≤ maxCycleMean D w) :
    geoCycleMean D w ^ 2 = minCycleMean D w * maxCycleMean D w :=
  Real.sq_sqrt (mul_nonneg hmin hmax)

/-- When `λ_min > 0` and `λ_max > 0`, `λ_geo > 0`. -/
theorem geoCycleMean_pos (hmin : 0 < minCycleMean D w) (hmax : 0 < maxCycleMean D w) :
    0 < geoCycleMean D w :=
  Real.sqrt_pos.mpr (mul_pos hmin hmax)

/-- Formula relating `weightDispersion` to `λ_max`, `λ_min`, and `|λ_avg|`. -/
theorem weightDispersion_eq_half_div_abs_avg :
    weightDispersion D w = ((maxCycleMean D w - minCycleMean D w) / 2) / |avgCycleMean D w| := by
  unfold weightDispersion avgCycleMean
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_div_div_cancel_right₀ (by norm_num),
    add_comm]

/-- Multiplying `boundGapRatio` by `|λ_max|` recovers `λ_max - λ_min` when `λ_max ≠ 0`. -/
theorem boundGapRatio_mul_abs (hmax : maxCycleMean D w ≠ 0) :
    boundGapRatio D w * |maxCycleMean D w| = maxCycleMean D w - minCycleMean D w := by
  unfold boundGapRatio
  exact div_mul_cancel₀ _ (abs_ne_zero.mpr hmax)

/-- Multiplying `weightDispersion` by `|λ_max + λ_min|` recovers `λ_max - λ_min` when
`λ_max + λ_min ≠ 0`. -/
theorem weightDispersion_mul_abs (hsum : maxCycleMean D w + minCycleMean D w ≠ 0) :
    weightDispersion D w * |maxCycleMean D w + minCycleMean D w| =
      maxCycleMean D w - minCycleMean D w := by
  unfold weightDispersion
  exact div_mul_cancel₀ _ (abs_ne_zero.mpr hsum)

end BasicExistenceAndAPI

end Papers.arxiv_2601_00094
