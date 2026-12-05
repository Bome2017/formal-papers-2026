module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamya Alif, Raian Tasnim Saoda, Sumaiya
   Afrin, Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, Md Manzurul Hasan, "Competitive Analysis of
   Online Facility Assignment Algorithms on Discrete Grid Graphs: Performance Bounds and
   Remediation Strategies", arXiv:2602.05953, https://arxiv.org/abs/2602.05953. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions for Online Facility Assignment on Discrete Grid Graphs

This module formalizes the foundational model from Section 2 (`Preliminaries`,
`main.tex:128-163`) and Section 4.3 (`main.tex:272-276`) of `arXiv:2602.05953`:

- The discrete `r × c` grid graph `gridGraph r c := pathGraph r □ pathGraph c` on
  `Fin r × Fin c` (using Mathlib's `SimpleGraph.pathGraph` and `SimpleGraph.boxProd`).
- Equivalence of shortest-path graph distance `(gridGraph r c).dist` with the Manhattan (`L₁`)
  distance `manhattanDist` (`main.tex:133`), and exact grid diameter `(r - 1) + (c - 1)`
  (`main.tex:275`).
- The Online Facility Assignment (OFA) instance structure `OFAInstance`, capacity-feasible
  assignments, total assignment cost, offline optimal cost `optCost`, remaining-capacity updates,
  and deterministic sequential online execution.
-/

public section

namespace Papers.arxiv_2602_05953

open SimpleGraph

/-! ### Discrete `r × c` Grid Graph and Manhattan (`L₁`) Distance -/

/-- The discrete `r × c` grid graph on vertices `Fin r × Fin c`, defined as the Cartesian (box)
product of Mathlib's `pathGraph r` and `pathGraph c` (`main.tex:131`). -/
@[expose] def gridGraph (r c : ℕ) : SimpleGraph (Fin r × Fin c) :=
  SimpleGraph.pathGraph r □ SimpleGraph.pathGraph c

/-- Manhattan (`L₁`) distance on grid coordinates `Fin r × Fin c`:
`d((x, y), (x', y')) = |x - x'| + |y - y'|` (`main.tex:133`). -/
@[expose] def manhattanDist {r c : ℕ} (u v : Fin r × Fin c) : ℕ :=
  Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val

/-- Coordinate formula for `manhattanDist` as a sum of row and column `Nat.dist` terms. -/
theorem manhattanDist_eq_natDist_add {r c : ℕ} (u v : Fin r × Fin c) :
    manhattanDist u v = Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val := by rfl

private def pathGraphWalkUp {n : ℕ} :
    ∀ (k : ℕ) (a b : Fin n), a.val + k = b.val → (SimpleGraph.pathGraph n).Walk a b
  | 0, a, b, h => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact SimpleGraph.Walk.nil
  | k + 1, a, b, h =>
    let a' : Fin n := ⟨a.val + 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph n).Adj a a' := by
      rw [SimpleGraph.pathGraph_adj]
      left
      rfl
    SimpleGraph.Walk.cons hadj (pathGraphWalkUp k a' b (by change a.val + 1 + k = b.val; omega))

private theorem pathGraphWalkUp_length {n : ℕ} :
    ∀ (k : ℕ) (a b : Fin n) (h : a.val + k = b.val), (pathGraphWalkUp k a b h).length = k
  | 0, a, b, h => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    rfl
  | k + 1, a, b, h => by
    simp only [pathGraphWalkUp, SimpleGraph.Walk.length_cons]
    rw [pathGraphWalkUp_length k ⟨a.val + 1, by omega⟩ b (by change a.val + 1 + k = b.val; omega)]

private theorem natDist_triangle (a b c : ℕ) :
    Nat.dist a c ≤ Nat.dist a b + Nat.dist b c := by
  simp only [Nat.dist]
  omega

private theorem pathGraph_natDist_le_walk_length {n : ℕ} {i j : Fin n}
    (w : (SimpleGraph.pathGraph n).Walk i j) :
    Nat.dist i.val j.val ≤ w.length := by
  induction w with
  | nil => simp [Nat.dist_self]
  | @cons u v w hadj w' ih =>
    rw [SimpleGraph.pathGraph_adj] at hadj
    rw [SimpleGraph.Walk.length_cons]
    have htri := natDist_triangle u.val v.val w.val
    have hstep : Nat.dist u.val v.val = 1 := by
      rcases hadj with h | h <;> simp only [Nat.dist] <;> omega
    omega

/-- Extended shortest-path distance on `pathGraph n` equals `Nat.dist i.val j.val`. -/
theorem pathGraph_edist_eq_natDist {n : ℕ} (i j : Fin n) :
    (SimpleGraph.pathGraph n).edist i j = (Nat.dist i.val j.val : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · by_cases hij : i.val ≤ j.val
    · let w := pathGraphWalkUp (j.val - i.val) i j (by omega)
      have hlen : w.length = j.val - i.val := pathGraphWalkUp_length (j.val - i.val) i j (by omega)
      have hed : (SimpleGraph.pathGraph n).edist i j ≤ w.length := SimpleGraph.edist_le w
      rw [hlen] at hed
      have hd : Nat.dist i.val j.val = j.val - i.val := by simp only [Nat.dist]; omega
      simpa [hd] using hed
    · let w := (pathGraphWalkUp (i.val - j.val) j i (by omega)).reverse
      have hlen : w.length = i.val - j.val := by
        simp [w, pathGraphWalkUp_length]
      have hed : (SimpleGraph.pathGraph n).edist i j ≤ w.length := SimpleGraph.edist_le w
      rw [hlen] at hed
      have hd : Nat.dist i.val j.val = i.val - j.val := by simp only [Nat.dist]; omega
      simpa [hd] using hed
  · have hne : (SimpleGraph.pathGraph n).edist i j ≠ ⊤ :=
      SimpleGraph.edist_ne_top_iff_reachable.mpr (SimpleGraph.preconnected_pathGraph n i j)
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    rw [← hw]
    exact Nat.cast_le.mpr (pathGraph_natDist_le_walk_length w)

/-- Extended shortest-path distance on the `r × c` grid graph equals Manhattan distance. -/
theorem gridGraph_edist_eq_manhattanDist {r c : ℕ} (u v : Fin r × Fin c) :
    (gridGraph r c).edist u v = (manhattanDist u v : ℕ∞) := by
  rw [gridGraph, SimpleGraph.edist_boxProd, pathGraph_edist_eq_natDist,
    pathGraph_edist_eq_natDist, manhattanDist, Nat.cast_add]

/-- Shortest-path distance on the `r × c` grid graph equals Manhattan (`L₁`) distance
(`main.tex:133`). -/
theorem gridGraph_dist_eq_manhattanDist {r c : ℕ} (u v : Fin r × Fin c) :
    (gridGraph r c).dist u v = manhattanDist u v := by
  rw [SimpleGraph.dist, gridGraph_edist_eq_manhattanDist, ENat.toNat_natCast]

/-- Manhattan distance expressed via integer absolute values `|x - x'| + |y - y'|`
(`main.tex:133`). -/
theorem gridGraph_dist_eq_intAbs {r c : ℕ} (u v : Fin r × Fin c) :
    (gridGraph r c).dist u v =
      Int.natAbs ((u.1.val : ℤ) - v.1.val) + Int.natAbs ((u.2.val : ℤ) - v.2.val) := by
  rw [gridGraph_dist_eq_manhattanDist, manhattanDist]
  have h1 : Nat.dist u.1.val v.1.val = Int.natAbs ((u.1.val : ℤ) - v.1.val) := by
    simp only [Nat.dist]
    omega
  have h2 : Nat.dist u.2.val v.2.val = Int.natAbs ((u.2.val : ℤ) - v.2.val) := by
    simp only [Nat.dist]
    omega
  omega

/-- The `r × c` grid graph is connected whenever `1 ≤ r` and `1 ≤ c`. -/
theorem gridGraph_connected {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    (gridGraph r c).Connected := by
  rw [gridGraph, SimpleGraph.connected_boxProd, SimpleGraph.connected_pathGraph,
    SimpleGraph.connected_pathGraph]
  exact ⟨by omega, by omega⟩

/-- Symmetry of grid distance. -/
theorem manhattanDist_comm {r c : ℕ} (u v : Fin r × Fin c) :
    manhattanDist u v = manhattanDist v u := by
  simp only [manhattanDist, Nat.dist_comm]

/-- Self-distance on the grid is zero. -/
@[simp] theorem manhattanDist_self {r c : ℕ} (u : Fin r × Fin c) :
    manhattanDist u u = 0 := by
  simp [manhattanDist]

/-- Manhattan distance vanishes if and only if the two grid vertices coincide. -/
theorem manhattanDist_eq_zero_iff {r c : ℕ} {u v : Fin r × Fin c} :
    manhattanDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    simp only [manhattanDist, Nat.dist] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rintro rfl
    exact manhattanDist_self u

/-- Triangle inequality for Manhattan distance on `Fin r × Fin c`. -/
theorem manhattanDist_triangle {r c : ℕ} (u v w : Fin r × Fin c) :
    manhattanDist u w ≤ manhattanDist u v + manhattanDist v w := by
  simp only [manhattanDist]
  have h1 := natDist_triangle u.1.val v.1.val w.1.val
  have h2 := natDist_triangle u.2.val v.2.val w.2.val
  omega

/-- Bipartite parity property of Manhattan distance: two adjacent grid vertices
(`manhattanDist f₀ f₁ = 1`) have strictly distinct distances (differing by `1`) to every grid
vertex `u`. -/
theorem manhattanDist_parity_diff_of_eq_one {r c : ℕ} {f₀ f₁ : Fin r × Fin c}
    (h01 : manhattanDist f₀ f₁ = 1) (u : Fin r × Fin c) :
    manhattanDist u f₀ + 1 = manhattanDist u f₁ ∨
      manhattanDist u f₁ + 1 = manhattanDist u f₀ := by
  have htri1 := manhattanDist_triangle u f₀ f₁
  have htri2 := manhattanDist_triangle u f₁ f₀
  rw [manhattanDist_comm f₁ f₀, h01] at htri2
  rw [h01] at htri1
  have hpar : ∀ a b : ℕ, Nat.dist a b % 2 = (a + b) % 2 := by
    intro a b
    simp only [Nat.dist]
    omega
  have hp01 : (f₀.1.val + f₁.1.val + f₀.2.val + f₁.2.val) % 2 = 1 := by
    have h1 := hpar f₀.1.val f₁.1.val
    have h2 := hpar f₀.2.val f₁.2.val
    simp only [manhattanDist] at h01
    omega
  have hp0 : manhattanDist u f₀ % 2 = (u.1.val + f₀.1.val + u.2.val + f₀.2.val) % 2 := by
    have h1 := hpar u.1.val f₀.1.val
    have h2 := hpar u.2.val f₀.2.val
    simp only [manhattanDist]
    omega
  have hp1 : manhattanDist u f₁ % 2 = (u.1.val + f₁.1.val + u.2.val + f₁.2.val) % 2 := by
    have h1 := hpar u.1.val f₁.1.val
    have h2 := hpar u.2.val f₁.2.val
    simp only [manhattanDist]
    omega
  omega

/-- Every pair of vertices on an `r × c` grid (`r, c ≥ 1`) has Manhattan distance at most
`(r - 1) + (c - 1)`. -/
theorem manhattanDist_le_grid_diam {r c : ℕ} (u v : Fin r × Fin c) :
    manhattanDist u v ≤ (r - 1) + (c - 1) := by
  have hr1 : u.1.val < r := u.1.isLt
  have hr2 : v.1.val < r := v.1.isLt
  have hc1 : u.2.val < c := u.2.isLt
  have hc2 : v.2.val < c := v.2.isLt
  simp only [manhattanDist, Nat.dist]
  omega

/-- Exact `L₁` diameter of the `r × c` grid graph: `D = (r - 1) + (c - 1)` for `1 ≤ r, c`
(`main.tex:275`). -/
theorem gridGraph_diam_eq {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    (gridGraph r c).diam = (r - 1) + (c - 1) := by
  have hed : (gridGraph r c).ediam = (((r - 1) + (c - 1) : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · rw [SimpleGraph.ediam_le_iff]
      intro u v
      rw [gridGraph_edist_eq_manhattanDist]
      exact Nat.cast_le.mpr (manhattanDist_le_grid_diam u v)
    · let u₀ : Fin r × Fin c := (⟨0, by omega⟩, ⟨0, by omega⟩)
      let v₀ : Fin r × Fin c := (⟨r - 1, by omega⟩, ⟨c - 1, by omega⟩)
      calc (((r - 1) + (c - 1) : ℕ) : ℕ∞)
          = (manhattanDist u₀ v₀ : ℕ∞) := by
            congr 1
            simp [manhattanDist, Nat.dist, u₀, v₀]
        _ = (gridGraph r c).edist u₀ v₀ := (gridGraph_edist_eq_manhattanDist u₀ v₀).symm
        _ ≤ (gridGraph r c).ediam := SimpleGraph.edist_le_ediam
  rw [SimpleGraph.diam, hed, ENat.toNat_natCast]

/-! ### Online Facility Assignment (OFA) Model on Grids -/

/-- An Online Facility Assignment (OFA) instance on an `r × c` grid with `k` facilities
(`main.tex:136-138`, `main.tex:289`): each facility `f : Fin k` has a fixed grid location `loc f`
and an integer capacity `cap f`. -/
@[ext]
structure OFAInstance (r c k : ℕ) where
  /-- Fixed grid location of each facility. -/
  loc : Fin k → Fin r × Fin c
  /-- Initial integer capacity of each facility. -/
  cap : Fin k → ℕ

namespace OFAInstance

variable {r c k : ℕ}

/-- Number of requests in `φ : Fin n → Fin k` assigned to facility `f`. -/
def assignCount {n : ℕ} (φ : Fin n → Fin k) (f : Fin k) : ℕ :=
  (Finset.univ.filter fun t : Fin n => φ t = f).card

/-- Card-filter formula for `assignCount`. -/
theorem assignCount_eq_card_filter {n : ℕ} (φ : Fin n → Fin k) (f : Fin k) :
    assignCount φ f = (Finset.univ.filter fun t : Fin n => φ t = f).card := by rfl

/-- `assignCount` vanishes on the empty sequence `Fin.elim0`. -/
@[simp] theorem assignCount_elim0 (f : Fin k) :
    assignCount (Fin.elim0 : Fin 0 → Fin k) f = 0 := by
  simp [assignCount]

/-- `assignCount` decomposes cleanly across `Fin.cons`. -/
theorem assignCount_cons_eq {n : ℕ} (f₀ : Fin k) (φ' : Fin n → Fin k) (f : Fin k) :
    assignCount (Fin.cons (α := fun _ => Fin k) f₀ φ') f =
      (if f₀ = f then 1 else 0) + assignCount φ' f := by
  classical
  simp only [assignCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The sum of assignment counts across all facilities equals the number of requests `n`. -/
theorem sum_assignCount {n : ℕ} (φ : Fin n → Fin k) :
    ∑ f : Fin k, assignCount φ f = n := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin k))) (g := φ)
  simpa [assignCount] using h

/-- An assignment `φ : Fin n → Fin k` is feasible for capacity profile `cap : Fin k → ℕ`
when every facility `f` receives at most `cap f` requests (`main.tex:137`, `main.tex:340`). -/
def IsFeasibleForCap {n : ℕ} (cap : Fin k → ℕ) (φ : Fin n → Fin k) : Prop :=
  ∀ f : Fin k, assignCount φ f ≤ cap f

/-- An assignment `φ : Fin n → Fin k` is feasible for OFA instance `inst`. -/
def IsFeasibleAssignment (inst : OFAInstance r c k) {n : ℕ} (φ : Fin n → Fin k) : Prop :=
  IsFeasibleForCap inst.cap φ

/-- Characterization of `IsFeasibleForCap`. -/
theorem isFeasibleForCap_iff {n : ℕ} {cap : Fin k → ℕ} {φ : Fin n → Fin k} :
    IsFeasibleForCap cap φ ↔ ∀ f : Fin k, assignCount φ f ≤ cap f :=
  Iff.rfl

/-- Equivalence between `IsFeasibleAssignment` and `IsFeasibleForCap inst.cap`. -/
theorem isFeasibleAssignment_iff_isFeasibleForCap (inst : OFAInstance r c k) {n : ℕ}
    {φ : Fin n → Fin k} :
    inst.IsFeasibleAssignment φ ↔ IsFeasibleForCap inst.cap φ :=
  Iff.rfl

/-- Characterization of `IsFeasibleAssignment`. -/
theorem isFeasibleAssignment_iff (inst : OFAInstance r c k) {n : ℕ} {φ : Fin n → Fin k} :
    inst.IsFeasibleAssignment φ ↔ ∀ f : Fin k, assignCount φ f ≤ inst.cap f :=
  Iff.rfl

/-- Total Manhattan assignment cost `∑ t, d(σ t, loc (φ t))` (`main.tex:142`). -/
def assignmentCost (inst : OFAInstance r c k) {n : ℕ}
    (σ : Fin n → Fin r × Fin c) (φ : Fin n → Fin k) : ℕ :=
  ∑ t : Fin n, manhattanDist (σ t) (inst.loc (φ t))

/-- Sum formula for `assignmentCost`. -/
theorem assignmentCost_eq_sum (inst : OFAInstance r c k) {n : ℕ}
    (σ : Fin n → Fin r × Fin c) (φ : Fin n → Fin k) :
    inst.assignmentCost σ φ = ∑ t : Fin n, manhattanDist (σ t) (inst.loc (φ t)) := by rfl

/-- Assignment cost equals the sum of shortest-path distances in `gridGraph r c`
(`main.tex:131-142`). -/
theorem assignmentCost_eq_gridDist (inst : OFAInstance r c k) {n : ℕ}
    (σ : Fin n → Fin r × Fin c) (φ : Fin n → Fin k) :
    inst.assignmentCost σ φ = ∑ t : Fin n, (gridGraph r c).dist (σ t) (inst.loc (φ t)) := by
  simp only [assignmentCost, gridGraph_dist_eq_manhattanDist]

/-- Any feasible assignment for `cap` implies `n ≤ ∑ f, cap f`. -/
theorem le_sum_cap_of_feasible {n : ℕ} {cap : Fin k → ℕ} {φ : Fin n → Fin k}
    (hφ : IsFeasibleForCap cap φ) :
    n ≤ ∑ f : Fin k, cap f := by
  calc n = ∑ f : Fin k, assignCount φ f := (sum_assignCount φ).symm
    _ ≤ ∑ f : Fin k, cap f := Finset.sum_le_sum fun f _ => hφ f

private theorem sum_update_sub_one (cap : Fin k → ℕ) {f₀ : Fin k} (hf₀ : 0 < cap f₀) :
    ∑ f : Fin k, Function.update cap f₀ (cap f₀ - 1) f = (∑ f : Fin k, cap f) - 1 := by
  have hupd := Finset.sum_update_of_mem (s := Finset.univ) (f := cap)
    (Finset.mem_univ f₀) (cap f₀ - 1)
  rw [Finset.sdiff_singleton_eq_erase] at hupd
  have hsplit := Finset.add_sum_erase Finset.univ cap (Finset.mem_univ f₀)
  omega

private theorem exists_feasible_aux :
    ∀ (n : ℕ) (cap : Fin k → ℕ), n ≤ ∑ f : Fin k, cap f →
      ∃ φ : Fin n → Fin k, IsFeasibleForCap cap φ
  | 0, _, _ => ⟨Fin.elim0, fun f => by simp [assignCount]⟩
  | n + 1, cap, hn => by
    have hpos : ∃ f₀ : Fin k, 0 < cap f₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ f : Fin k, cap f = 0 :=
        Finset.sum_eq_zero fun f _ => Nat.eq_zero_of_le_zero (hall f)
      omega
    obtain ⟨f₀, hf₀⟩ := hpos
    let cap' : Fin k → ℕ := Function.update cap f₀ (cap f₀ - 1)
    have hsum' : ∑ f : Fin k, cap' f = (∑ f : Fin k, cap f) - 1 :=
      sum_update_sub_one cap hf₀
    obtain ⟨φ', hφ'⟩ := exists_feasible_aux n cap' (by omega)
    refine ⟨Fin.cons (α := fun _ => Fin k) f₀ φ', fun f => ?_⟩
    rw [assignCount_cons_eq]
    have hbd := hφ' f
    by_cases hff : f = f₀
    · subst hff
      simp only [↓reduceIte, cap', Function.update_self] at hbd ⊢
      omega
    · simp only [Ne.symm hff, ↓reduceIte, zero_add]
      simpa [cap', Function.update_of_ne hff] using hbd

/-- Existence of a feasible assignment for capacity profile `cap` is equivalent to
`n ≤ ∑ f, cap f`. -/
theorem exists_feasibleForCap_iff {n : ℕ} (cap : Fin k → ℕ) :
    (∃ φ : Fin n → Fin k, IsFeasibleForCap cap φ) ↔ n ≤ ∑ f : Fin k, cap f :=
  ⟨fun ⟨_, hφ⟩ => le_sum_cap_of_feasible hφ, exists_feasible_aux n cap⟩

/-- A feasible assignment `φ` is optimal for capacity profile `cap` and requests `σ`
when no feasible assignment has strictly smaller total cost. -/
def IsOptimalForCap (inst : OFAInstance r c k) {n : ℕ}
    (cap : Fin k → ℕ) (σ : Fin n → Fin r × Fin c) (φ : Fin n → Fin k) : Prop :=
  IsFeasibleForCap cap φ ∧
    ∀ ψ : Fin n → Fin k, IsFeasibleForCap cap ψ →
      inst.assignmentCost σ φ ≤ inst.assignmentCost σ ψ

/-- A feasible assignment `φ` is an offline optimal solution (`OPT`) for `inst` on `σ`
(`main.tex:144`). -/
def IsOfflineOptimal (inst : OFAInstance r c k) {n : ℕ}
    (σ : Fin n → Fin r × Fin c) (φ : Fin n → Fin k) : Prop :=
  inst.IsOptimalForCap inst.cap σ φ

/-- Characterization of `IsOptimalForCap`. -/
theorem isOptimalForCap_iff (inst : OFAInstance r c k) {n : ℕ}
    {cap : Fin k → ℕ} {σ : Fin n → Fin r × Fin c} {φ : Fin n → Fin k} :
    inst.IsOptimalForCap cap σ φ ↔
      IsFeasibleForCap cap φ ∧
        ∀ ψ : Fin n → Fin k, IsFeasibleForCap cap ψ →
          inst.assignmentCost σ φ ≤ inst.assignmentCost σ ψ :=
  Iff.rfl

/-- Characterization of `IsOfflineOptimal`. -/
theorem isOfflineOptimal_iff (inst : OFAInstance r c k) {n : ℕ}
    {σ : Fin n → Fin r × Fin c} {φ : Fin n → Fin k} :
    inst.IsOfflineOptimal σ φ ↔
      inst.IsFeasibleAssignment φ ∧
        ∀ ψ : Fin n → Fin k, inst.IsFeasibleAssignment ψ →
          inst.assignmentCost σ φ ≤ inst.assignmentCost σ ψ :=
  Iff.rfl

/-- Offline optimal cost `OPT(σ)` for an OFA instance `inst` on request sequence `σ`
(`main.tex:144`). Guarded by `n ≤ ∑ f, inst.cap f` in all theorems so the feasible set is
nonempty. -/
noncomputable def optCost (inst : OFAInstance r c k) {n : ℕ}
    (σ : Fin n → Fin r × Fin c) : ℕ :=
  sInf { m : ℕ | ∃ φ : Fin n → Fin k, inst.IsFeasibleAssignment φ ∧ inst.assignmentCost σ φ = m }

/-- Any feasible assignment upper-bounds `optCost`. -/
theorem optCost_le_of_feasible (inst : OFAInstance r c k) {n : ℕ}
    (σ : Fin n → Fin r × Fin c) {φ : Fin n → Fin k}
    (hφ : inst.IsFeasibleAssignment φ) :
    inst.optCost σ ≤ inst.assignmentCost σ φ :=
  Nat.sInf_le ⟨φ, hφ, rfl⟩

/-- Whenever `n ≤ ∑ f, cap f`, an optimal feasible assignment for `cap` exists. -/
theorem exists_isOptimalForCap (inst : OFAInstance r c k) {n : ℕ}
    (cap : Fin k → ℕ) (σ : Fin n → Fin r × Fin c) (hfeas : n ≤ ∑ f : Fin k, cap f) :
    ∃ φ : Fin n → Fin k, inst.IsOptimalForCap cap σ φ := by
  classical
  let S : Set ℕ :=
    { m : ℕ | ∃ φ : Fin n → Fin k, IsFeasibleForCap cap φ ∧ inst.assignmentCost σ φ = m }
  obtain ⟨φ₀, hφ₀⟩ := (exists_feasibleForCap_iff cap).mpr hfeas
  have hne : S.Nonempty := ⟨inst.assignmentCost σ φ₀, φ₀, hφ₀, rfl⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  obtain ⟨φ, hφ, hcost⟩ := hmem
  exact ⟨φ, hφ, fun ψ hψ => hcost.symm ▸ Nat.sInf_le ⟨ψ, hψ, rfl⟩⟩

/-- Any offline optimal assignment has cost equal to `optCost`. -/
theorem assignmentCost_eq_optCost_of_isOfflineOptimal (inst : OFAInstance r c k) {n : ℕ}
    {σ : Fin n → Fin r × Fin c} {φ : Fin n → Fin k}
    (hφ : inst.IsOfflineOptimal σ φ) :
    inst.assignmentCost σ φ = inst.optCost σ := by
  refine le_antisymm ?_ (inst.optCost_le_of_feasible σ hφ.1)
  have hne : { m : ℕ | ∃ ψ : Fin n → Fin k,
      inst.IsFeasibleAssignment ψ ∧ inst.assignmentCost σ ψ = m }.Nonempty :=
    ⟨inst.assignmentCost σ φ, φ, hφ.1, rfl⟩
  obtain ⟨ψ, hψ, hcost⟩ := Nat.sInf_mem hne
  calc inst.assignmentCost σ φ ≤ inst.assignmentCost σ ψ := hφ.2 ψ hψ
    _ = inst.optCost σ := hcost

/-- Whenever `n ≤ ∑ f, inst.cap f`, an offline optimal assignment exists and achieves `optCost`. -/
theorem exists_isOfflineOptimal (inst : OFAInstance r c k) {n : ℕ}
    (σ : Fin n → Fin r × Fin c) (hfeas : n ≤ ∑ f : Fin k, inst.cap f) :
    ∃ φ : Fin n → Fin k, inst.IsOfflineOptimal σ φ ∧ inst.assignmentCost σ φ = inst.optCost σ := by
  obtain ⟨φ, hφ⟩ := inst.exists_isOptimalForCap inst.cap σ hfeas
  exact ⟨φ, hφ, inst.assignmentCost_eq_optCost_of_isOfflineOptimal hφ⟩

/-! ### Remaining Capacities and Sequential Online Execution -/

/-- Decrement the remaining capacity of facility `f` by one unit (`main.tex:140`). -/
def decCap (rem : Fin k → ℕ) (f : Fin k) : Fin k → ℕ :=
  Function.update rem f (rem f - 1)

/-- The finite set of currently available facilities (`rem f > 0`) (`main.tex:140`). -/
def availableFacilities (rem : Fin k → ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun f : Fin k => 0 < rem f

/-- Membership characterization for `availableFacilities`. -/
theorem mem_availableFacilities {rem : Fin k → ℕ} {f : Fin k} :
    f ∈ availableFacilities rem ↔ 0 < rem f := by
  simp [availableFacilities]

/-- Total remaining capacity strictly decreases by `1` when decrementing an available facility. -/
theorem sum_decCap {rem : Fin k → ℕ} {f : Fin k} (hf : 0 < rem f) :
    ∑ g : Fin k, decCap rem f g = (∑ g : Fin k, rem g) - 1 :=
  sum_update_sub_one rem hf

/-- Decrementing `f` reduces `rem f` by `1`. -/
theorem decCap_self {rem : Fin k → ℕ} (f : Fin k) :
    decCap rem f f = rem f - 1 := by
  simp [decCap]

/-- Decrementing `f` leaves all other facilities' remaining capacities unchanged. -/
theorem decCap_of_ne {rem : Fin k → ℕ} {f g : Fin k} (h : g ≠ f) :
    decCap rem f g = rem g := by
  simp [decCap, h]

/-- If the sum of remaining capacities is positive, `availableFacilities rem` is nonempty. -/
theorem availableFacilities_nonempty_of_sum_pos {rem : Fin k → ℕ}
    (hpos : 0 < ∑ f : Fin k, rem f) :
    (availableFacilities rem).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∑ f : Fin k, rem f = 0 := Finset.sum_eq_zero fun f _ => by
    have hnot : f ∉ availableFacilities rem := hemp ▸ Finset.notMem_empty f
    rw [mem_availableFacilities] at hnot
    omega
  omega

/-- A deterministic tie-breaking rule selects an element from any nonempty finite set of
facilities (`main.tex:176`, `main.tex:243`). -/
structure TieBreaker (k : ℕ) where
  /-- Chooses a single facility from a nonempty candidate set. -/
  choose : (S : Finset (Fin k)) → S.Nonempty → Fin k
  /-- The chosen facility belongs to the candidate set. -/
  choose_mem : ∀ (S : Finset (Fin k)) (hS : S.Nonempty), choose S hS ∈ S

/-- Canonical deterministic tie-breaking by smallest facility index (`main.tex:176`,
`main.tex:243`). -/
def indexTieBreaker (k : ℕ) : TieBreaker k where
  choose S hS := S.min' hS
  choose_mem S hS := Finset.min'_mem S hS

/-- Evaluation equation for `indexTieBreaker`. -/
@[simp] theorem indexTieBreaker_choose (k : ℕ) (S : Finset (Fin k)) (hS : S.Nonempty) :
    (indexTieBreaker k).choose S hS = S.min' hS := by rfl

/-- Available facilities minimizing Manhattan distance `d(u, f)` (`main.tex:241`). -/
def nearestAvailableMinimizers (inst : OFAInstance r c k)
    (u : Fin r × Fin c) (rem : Fin k → ℕ) : Finset (Fin k) :=
  (availableFacilities rem).filter fun f =>
    ∀ g ∈ availableFacilities rem,
      manhattanDist u (inst.loc f) ≤ manhattanDist u (inst.loc g)

/-- Membership characterization for `nearestAvailableMinimizers` in terms of `manhattanDist`. -/
theorem mem_nearestAvailableMinimizers (inst : OFAInstance r c k)
    {u : Fin r × Fin c} {rem : Fin k → ℕ} {f : Fin k} :
    f ∈ inst.nearestAvailableMinimizers u rem ↔
      0 < rem f ∧ ∀ g, 0 < rem g →
        manhattanDist u (inst.loc f) ≤ manhattanDist u (inst.loc g) := by
  simp [nearestAvailableMinimizers, mem_availableFacilities]

/-- Membership characterization for `nearestAvailableMinimizers` in terms of shortest-path graph
distance `(gridGraph r c).dist` (`main.tex:241`). -/
theorem mem_nearestAvailableMinimizers_gridDist (inst : OFAInstance r c k)
    {u : Fin r × Fin c} {rem : Fin k → ℕ} {f : Fin k} :
    f ∈ inst.nearestAvailableMinimizers u rem ↔
      0 < rem f ∧ ∀ g, 0 < rem g →
        (gridGraph r c).dist u (inst.loc f) ≤ (gridGraph r c).dist u (inst.loc g) := by
  simp only [mem_nearestAvailableMinimizers, gridGraph_dist_eq_manhattanDist]

/-- Whenever at least one facility is available, `nearestAvailableMinimizers` is nonempty. -/
theorem nearestAvailableMinimizers_nonempty (inst : OFAInstance r c k)
    (u : Fin r × Fin c) {rem : Fin k → ℕ} (hne : (availableFacilities rem).Nonempty) :
    (inst.nearestAvailableMinimizers u rem).Nonempty := by
  obtain ⟨f, hf, hmin⟩ :=
    Finset.exists_min_image (availableFacilities rem)
      (fun g => manhattanDist u (inst.loc g)) hne
  exact ⟨f, Finset.mem_filter.mpr ⟨hf, hmin⟩⟩

/-- State-transition runner for a deterministic online rule specified by a per-step choice
function `step u rem hne` selecting an available facility whenever `availableFacilities rem` is
nonempty. Returns both the assignment `Fin n → Fin k` and remaining-capacity history
`Fin (n + 1) → Fin k → ℕ`. -/
def runOnlineRule
    (step : (u : Fin r × Fin c) → (rem : Fin k → ℕ) →
      (availableFacilities rem).Nonempty → Fin k)
    (hstep : ∀ u rem hne, step u rem hne ∈ availableFacilities rem) :
    ∀ {n : ℕ} (rem : Fin k → ℕ), n ≤ ∑ f : Fin k, rem f →
      (Fin n → Fin r × Fin c) → (Fin n → Fin k) × (Fin (n + 1) → Fin k → ℕ)
  | 0, rem, _, _ => (Fin.elim0, fun _ => rem)
  | n + 1, rem, hfeas, σ =>
    have hpos : 0 < ∑ f : Fin k, rem f := by omega
    let hne := availableFacilities_nonempty_of_sum_pos hpos
    let f₀ := step (σ 0) rem hne
    have hf₀ : 0 < rem f₀ := (mem_availableFacilities).mp (hstep (σ 0) rem hne)
    let rem' := decCap rem f₀
    have hfeas' : n ≤ ∑ f : Fin k, rem' f := by
      have hs := sum_decCap hf₀
      change n ≤ ∑ f : Fin k, decCap rem f₀ f
      omega
    let res := runOnlineRule step hstep rem' hfeas' (fun t => σ t.succ)
    (Fin.cons (α := fun _ => Fin k) f₀ res.1,
      Fin.cons (α := fun _ => Fin k → ℕ) rem res.2)

/-- The initial remaining-capacity state of `runOnlineRule` is `rem`. -/
theorem runOnlineRule_rem_zero
    (step : (u : Fin r × Fin c) → (rem : Fin k → ℕ) →
      (availableFacilities rem).Nonempty → Fin k)
    (hstep : ∀ u rem hne, step u rem hne ∈ availableFacilities rem)
    {n : ℕ} (rem : Fin k → ℕ) (hfeas : n ≤ ∑ f : Fin k, rem f)
    (σ : Fin n → Fin r × Fin c) :
    (runOnlineRule step hstep rem hfeas σ).2 0 = rem := by
  cases n <;> rfl

/-- Remaining-capacity conservation along `runOnlineRule`: for every facility `f`,
the final remaining capacity plus the number of assigned requests equals the initial capacity. -/
theorem runOnlineRule_cap_conservation
    (step : (u : Fin r × Fin c) → (rem : Fin k → ℕ) →
      (availableFacilities rem).Nonempty → Fin k)
    (hstep : ∀ u rem hne, step u rem hne ∈ availableFacilities rem) :
    ∀ {n : ℕ} (rem : Fin k → ℕ) (hfeas : n ≤ ∑ f : Fin k, rem f)
      (σ : Fin n → Fin r × Fin c) (f : Fin k),
      (runOnlineRule step hstep rem hfeas σ).2 (Fin.last n) f +
        assignCount (runOnlineRule step hstep rem hfeas σ).1 f = rem f
  | 0, rem, _, _, f => by
    simp [runOnlineRule, assignCount]
  | n + 1, rem, hfeas, σ, f => by
    have hpos : 0 < ∑ g : Fin k, rem g := by omega
    let hne := availableFacilities_nonempty_of_sum_pos hpos
    let f₀ := step (σ 0) rem hne
    have hf₀ : 0 < rem f₀ := (mem_availableFacilities).mp (hstep (σ 0) rem hne)
    let rem' := decCap rem f₀
    have hfeas' : n ≤ ∑ g : Fin k, rem' g := by
      have hs := sum_decCap hf₀
      change n ≤ ∑ g : Fin k, decCap rem f₀ g
      omega
    have ih := runOnlineRule_cap_conservation step hstep rem' hfeas' (fun t => σ t.succ) f
    have hlast : (runOnlineRule step hstep rem hfeas σ).2 (Fin.last (n + 1)) f =
        (runOnlineRule step hstep rem' hfeas' (fun t => σ t.succ)).2 (Fin.last n) f := by
      simp only [runOnlineRule, ← Fin.succ_last, Fin.cons_succ]
      rfl
    have hcnt : assignCount (runOnlineRule step hstep rem hfeas σ).1 f =
        (if f₀ = f then 1 else 0) +
          assignCount (runOnlineRule step hstep rem' hfeas' (fun t => σ t.succ)).1 f := by
      simpa only [runOnlineRule] using
        assignCount_cons_eq f₀ (runOnlineRule step hstep rem' hfeas' (fun t => σ t.succ)).1 f
    rw [hlast, hcnt]
    by_cases hff : f = f₀
    · subst hff
      simp only [↓reduceIte, rem', decCap_self] at ih ⊢
      omega
    · simp only [Ne.symm hff, ↓reduceIte, zero_add]
      have hne' : rem' f = rem f := decCap_of_ne hff
      omega

/-- Every deterministic online execution `runOnlineRule` produces a capacity-feasible
assignment. -/
theorem runOnlineRule_feasible
    (step : (u : Fin r × Fin c) → (rem : Fin k → ℕ) →
      (availableFacilities rem).Nonempty → Fin k)
    (hstep : ∀ u rem hne, step u rem hne ∈ availableFacilities rem)
    {n : ℕ} (rem : Fin k → ℕ) (hfeas : n ≤ ∑ f : Fin k, rem f)
    (σ : Fin n → Fin r × Fin c) :
    IsFeasibleForCap rem (runOnlineRule step hstep rem hfeas σ).1 := by
  intro f
  have hcons := runOnlineRule_cap_conservation step hstep rem hfeas σ f
  omega

/-- One-step remaining-capacity transition along `runOnlineRule`. -/
theorem runOnlineRule_rem_succ
    (step : (u : Fin r × Fin c) → (rem : Fin k → ℕ) →
      (availableFacilities rem).Nonempty → Fin k)
    (hstep : ∀ u rem hne, step u rem hne ∈ availableFacilities rem) :
    ∀ {n : ℕ} (rem : Fin k → ℕ) (hfeas : n ≤ ∑ f : Fin k, rem f)
      (σ : Fin n → Fin r × Fin c) (t : Fin n),
      (runOnlineRule step hstep rem hfeas σ).2 t.succ =
        decCap ((runOnlineRule step hstep rem hfeas σ).2 t.castSucc)
          ((runOnlineRule step hstep rem hfeas σ).1 t)
  | 0, _, _, _, t => Fin.elim0 t
  | n + 1, rem, hfeas, σ, t => by
    refine Fin.cases ?_ ?_ t
    · simp only [runOnlineRule, Fin.castSucc_zero, Fin.cons_zero]
      exact runOnlineRule_rem_zero step hstep _ _ _
    · intro t'
      simp only [runOnlineRule, Fin.castSucc_succ, Fin.cons_succ]
      exact runOnlineRule_rem_succ step hstep _ _ _ t'

/-- First choice of `runOnlineRule` on a nonempty request sequence. -/
theorem runOnlineRule_fst_zero
    (step : (u : Fin r × Fin c) → (rem : Fin k → ℕ) →
      (availableFacilities rem).Nonempty → Fin k)
    (hstep : ∀ u rem hne, step u rem hne ∈ availableFacilities rem)
    {n : ℕ} (rem : Fin k → ℕ) (hfeas : n + 1 ≤ ∑ f : Fin k, rem f)
    (σ : Fin (n + 1) → Fin r × Fin c) :
    (runOnlineRule step hstep rem hfeas σ).1 0 =
      step (σ 0) rem (availableFacilities_nonempty_of_sum_pos (by omega)) := by rfl

/-- Tail choices of `runOnlineRule` on a nonempty request sequence. -/
theorem runOnlineRule_fst_succ
    (step : (u : Fin r × Fin c) → (rem : Fin k → ℕ) →
      (availableFacilities rem).Nonempty → Fin k)
    (hstep : ∀ u rem hne, step u rem hne ∈ availableFacilities rem)
    {n : ℕ} (rem : Fin k → ℕ) (hfeas : n + 1 ≤ ∑ f : Fin k, rem f)
    (σ : Fin (n + 1) → Fin r × Fin c) (t : Fin n) :
    let hne := availableFacilities_nonempty_of_sum_pos (by omega : 0 < ∑ f : Fin k, rem f)
    let f₀ := step (σ 0) rem hne
    have hf₀ : 0 < rem f₀ := (mem_availableFacilities).mp (hstep (σ 0) rem hne)
    have hfeas' : n ≤ ∑ f : Fin k, decCap rem f₀ f := by
      have hs := sum_decCap hf₀; omega
    (runOnlineRule step hstep rem hfeas σ).1 t.succ =
      (runOnlineRule step hstep (decCap rem f₀) hfeas' (fun s => σ s.succ)).1 t := by rfl

/-- Remaining capacities along `runOnlineRule` never exceed initial capacities. -/
theorem runOnlineRule_rem_le_init
    (step : (u : Fin r × Fin c) → (rem : Fin k → ℕ) →
      (availableFacilities rem).Nonempty → Fin k)
    (hstep : ∀ u rem hne, step u rem hne ∈ availableFacilities rem) :
    ∀ {n : ℕ} (rem : Fin k → ℕ) (hfeas : n ≤ ∑ f : Fin k, rem f)
      (σ : Fin n → Fin r × Fin c) (t : Fin (n + 1)) (f : Fin k),
      (runOnlineRule step hstep rem hfeas σ).2 t f ≤ rem f
  | 0, rem, _, _, _, f => le_rfl
  | n + 1, rem, hfeas, σ, t, f => by
    refine Fin.cases ?_ ?_ t
    · simp only [runOnlineRule, Fin.cons_zero]
      exact le_rfl
    · intro t'
      simp only [runOnlineRule, Fin.cons_succ]
      let hne := availableFacilities_nonempty_of_sum_pos (by omega : 0 < ∑ g : Fin k, rem g)
      let f₀ := step (σ 0) rem hne
      have hf₀ : 0 < rem f₀ := (mem_availableFacilities).mp (hstep (σ 0) rem hne)
      have hfeas' : n ≤ ∑ g : Fin k, decCap rem f₀ g := by
        have hs := sum_decCap hf₀; omega
      have hih := runOnlineRule_rem_le_init step hstep (decCap rem f₀) hfeas'
        (fun s => σ s.succ) t' f
      by_cases hff : f = f₀
      · subst hff
        exact le_trans hih (by rw [decCap_self]; omega)
      · exact le_trans hih (by rw [decCap_of_ne hff])

/-- Agreement principle for `runOnlineRule`: if two online rules `step₁` and `step₂` agree on
every `(σ t, rem₂ t)` visited along the execution of `step₂`, then their full executions
(both assignments and remaining-capacity trajectories) coincide identically. -/
theorem runOnlineRule_eq_of_step_eq
    (step₁ step₂ : (u : Fin r × Fin c) → (rem : Fin k → ℕ) →
      (availableFacilities rem).Nonempty → Fin k)
    (hstep₁ : ∀ u rem hne, step₁ u rem hne ∈ availableFacilities rem)
    (hstep₂ : ∀ u rem hne, step₂ u rem hne ∈ availableFacilities rem) :
    ∀ {n : ℕ} (rem : Fin k → ℕ) (hfeas : n ≤ ∑ f : Fin k, rem f)
      (σ : Fin n → Fin r × Fin c),
      (∀ (t : Fin n)
        (hne : (availableFacilities
          ((runOnlineRule step₂ hstep₂ rem hfeas σ).2 t.castSucc)).Nonempty),
        step₁ (σ t) ((runOnlineRule step₂ hstep₂ rem hfeas σ).2 t.castSucc) hne =
          step₂ (σ t) ((runOnlineRule step₂ hstep₂ rem hfeas σ).2 t.castSucc) hne) →
      runOnlineRule step₁ hstep₁ rem hfeas σ = runOnlineRule step₂ hstep₂ rem hfeas σ
  | 0, _, _, _, _ => rfl
  | n + 1, rem, hfeas, σ, hagree => by
    have hpos : 0 < ∑ f : Fin k, rem f := by omega
    let hne := availableFacilities_nonempty_of_sum_pos hpos
    have h0 : step₁ (σ 0) rem hne = step₂ (σ 0) rem hne := by
      have ha0 := hagree 0 hne
      simpa [runOnlineRule] using ha0
    let f₀ := step₂ (σ 0) rem hne
    have hf₀ : 0 < rem f₀ := (mem_availableFacilities).mp (hstep₂ (σ 0) rem hne)
    let rem' := decCap rem f₀
    have hfeas' : n ≤ ∑ f : Fin k, rem' f := by
      have hs := sum_decCap hf₀
      change n ≤ ∑ f : Fin k, decCap rem f₀ f
      omega
    have htail :
        ∀ (t : Fin n)
          (hne' : (availableFacilities
            ((runOnlineRule step₂ hstep₂ rem' hfeas' (fun s => σ s.succ)).2 t.castSucc)).Nonempty),
          step₁ (σ t.succ)
            ((runOnlineRule step₂ hstep₂ rem' hfeas' (fun s => σ s.succ)).2 t.castSucc) hne' =
          step₂ (σ t.succ)
            ((runOnlineRule step₂ hstep₂ rem' hfeas' (fun s => σ s.succ)).2 t.castSucc) hne' := by
      intro t hne'
      have hat := hagree t.succ
      simpa only [runOnlineRule, Fin.castSucc_succ, Fin.cons_succ] using hat hne'
    have ih := runOnlineRule_eq_of_step_eq step₁ step₂ hstep₁ hstep₂ rem' hfeas'
      (fun s => σ s.succ) htail
    simp only [runOnlineRule]
    refine Prod.ext ?_ ?_
    · simp only [h0]
      exact congrArg (Fin.cons (α := fun _ => Fin k) f₀) (congrArg Prod.fst ih)
    · simp only [h0]
      exact congrArg (Fin.cons (α := fun _ => Fin k → ℕ) rem) (congrArg Prod.snd ih)

/-- Single-step choice of Nearest-Available Greedy (`main.tex:239-243`). -/
def nearestAvailableStep (inst : OFAInstance r c k) (tb : TieBreaker k)
    (u : Fin r × Fin c) (rem : Fin k → ℕ) (hne : (availableFacilities rem).Nonempty) : Fin k :=
  tb.choose (inst.nearestAvailableMinimizers u rem)
    (inst.nearestAvailableMinimizers_nonempty u hne)

/-- Evaluation equation for `nearestAvailableStep`. -/
theorem nearestAvailableStep_eq (inst : OFAInstance r c k) (tb : TieBreaker k)
    (u : Fin r × Fin c) (rem : Fin k → ℕ) (hne : (availableFacilities rem).Nonempty) :
    inst.nearestAvailableStep tb u rem hne =
      tb.choose (inst.nearestAvailableMinimizers u rem)
        (inst.nearestAvailableMinimizers_nonempty u hne) := by rfl

/-- `nearestAvailableStep` always selects an available facility. -/
theorem nearestAvailableStep_mem_available (inst : OFAInstance r c k) (tb : TieBreaker k)
    (u : Fin r × Fin c) (rem : Fin k → ℕ) (hne : (availableFacilities rem).Nonempty) :
    inst.nearestAvailableStep tb u rem hne ∈ availableFacilities rem := by
  have hmem := tb.choose_mem (inst.nearestAvailableMinimizers u rem)
    (inst.nearestAvailableMinimizers_nonempty u hne)
  exact (Finset.mem_filter.mp hmem).1

/-- Full execution of Nearest-Available Greedy on request sequence `σ` (`main.tex:239-243`). -/
def runNearestAvailable (inst : OFAInstance r c k) (tb : TieBreaker k) {n : ℕ}
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c) :
    (Fin n → Fin k) × (Fin (n + 1) → Fin k → ℕ) :=
  runOnlineRule (inst.nearestAvailableStep tb) (inst.nearestAvailableStep_mem_available tb)
    inst.cap hfeas σ

/-- Equation relating `runNearestAvailable` to `runOnlineRule`. -/
theorem runNearestAvailable_eq (inst : OFAInstance r c k) (tb : TieBreaker k) {n : ℕ}
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c) :
    inst.runNearestAvailable tb hfeas σ =
      runOnlineRule (inst.nearestAvailableStep tb) (inst.nearestAvailableStep_mem_available tb)
        inst.cap hfeas σ := by rfl

/-- Nearest-Available Greedy produces a feasible assignment. -/
theorem runNearestAvailable_feasible (inst : OFAInstance r c k) (tb : TieBreaker k) {n : ℕ}
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c) :
    inst.IsFeasibleAssignment (inst.runNearestAvailable tb hfeas σ).1 :=
  runOnlineRule_feasible _ _ inst.cap hfeas σ

/-- Remaining capacities along `runNearestAvailable` never exceed initial capacities. -/
theorem runNearestAvailable_rem_le_cap (inst : OFAInstance r c k) (tb : TieBreaker k) {n : ℕ}
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c)
    (t : Fin (n + 1)) (f : Fin k) :
    (inst.runNearestAvailable tb hfeas σ).2 t f ≤ inst.cap f :=
  runOnlineRule_rem_le_init _ _ inst.cap hfeas σ t f

end OFAInstance

end Papers.arxiv_2602_05953
