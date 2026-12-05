module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Xu, Mingdong Yang, "An Optimal
   Algorithm for Cardinality-Constrained Diameter Partitioning", arXiv:2605.03431,
   https://arxiv.org/abs/2605.03431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2605_03431.TreeDP
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prim's `O(n²)` Algorithm and Corollary 2.1 (`cor:explicit`)

Formalizes Prim's `O(n²)` maximum spanning tree algorithm and **Corollary 2.1** (`cor:explicit`) of
`arXiv:2605.03431` (*An Optimal Algorithm for Cardinality-Constrained Diameter Partitioning* by
Chao Xu and Mingdong Yang) for both diameter partitioning and 2-MDCC unconditionally under standard
Lean axioms.

## Main definitions

* `primMaxSpanningTree`: `O(n²)` Prim's algorithm computing a rooted maximum spanning tree of the
  complete weighted graph `(Fin (m + 1), w)`.
* `treeProperColoring`, `bruteForcePartDiam`: `O(n)` proper 2-coloring of a rooted tree and `O(n²)`
  brute-force computation of `diam(χ)`.
* `diameterPartitionAllCard`, `diameterPartitionReconstruct`: **Corollary 2.1 (`cor:explicit`)**
  `O(n²)` all-cardinalities diameter partitioning algorithm and `O(n)` partition reconstruction.
* `mdccAllCard`, `mdccReconstruct`: **Corollary 2.1 (`cor:explicit`)** `O(n²)` all-cardinalities
  2-MDCC algorithm and `O(n)` partition reconstruction (via weight negation).

## Main results

* `primMaxSpanningTree_spec`, `primMaxSpanningTree_time_le`: Prim's algorithm outputs a rooted
  tree representing a maximum spanning tree of `(⊤, w)` in `O(n²)` time.
* `diameterPartitionAllCard_spec`, `diameterPartitionAllCard_time_le`,
  `diameterPartitionReconstruct_spec`, `diameterPartitionReconstruct_time_le`: **Corollary 2.1** for
  diameter partitioning.
* `mdccAllCard_spec`, `mdccAllCard_time_le`, `mdccReconstruct_spec`, `mdccReconstruct_time_le`:
  **Corollary 2.1** for 2-MDCC.
-/

public section

namespace Papers.arxiv_2605_03431

open Cslib.Algorithms.Lean (TimeM)

/-! ### Part 1: Prim's `O(n²)` Maximum Spanning Tree Algorithm -/

section PrimMST

/-- Internal state of Prim's algorithm on `Fin (m + 1)`. -/
private structure PrimState (m : ℕ) where
  inTree : Fin (m + 1) → Bool
  bestW : Fin (m + 1) → ℝ
  bestP : Fin (m + 1) → Fin (m + 1)
  rank : Fin (m + 1) → ℕ
  edges : List (Fin (m + 1) × Fin (m + 1))

/-- Undirected `SimpleGraph` formed by a list of directed edges `(u, v)`. -/
private def edgesSimpleGraph {V : Type*} (es : List (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem edgesSimpleGraph_nil {V : Type*} :
    edgesSimpleGraph ([] : List (V × V)) = ⊥ := by
  ext u v; simp [edgesSimpleGraph]

private theorem edgesSimpleGraph_cons {V : Type*} {a b : V} (hab : a ≠ b) (es : List (V × V)) :
    edgesSimpleGraph ((a, b) :: es) = edgesSimpleGraph es ⊔ SimpleGraph.edge a b := by
  ext u v
  simp only [edgesSimpleGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj, List.mem_cons,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hne, (⟨rfl, rfl⟩ | h1) | (⟨rfl, rfl⟩ | h2)⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    · exact Or.inl ⟨hne, Or.inl h1⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne⟩
    · exact Or.inl ⟨hne, Or.inr h2⟩
  · rintro (⟨hne, h1 | h2⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
    · exact ⟨hne, Or.inl (Or.inr h1)⟩
    · exact ⟨hne, Or.inr (Or.inr h2)⟩
    · exact ⟨hne, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hne, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private noncomputable def primSelectStep {m : ℕ} (inTree : Fin (m + 1) → Bool)
    (bestW : Fin (m + 1) → ℝ) (acc : Option (Fin (m + 1))) (v : Fin (m + 1)) :
    TimeM ℕ (Option (Fin (m + 1))) := do
  TimeM.tick 1
  if inTree v = true then
    return acc
  else
    match acc with
    | none => return some v
    | some u => if bestW u < bestW v then return some v else return some u

/-- Scan all vertices in `Fin (m + 1)` to pick an unvisited vertex maximizing `bestW` (`m + 1`
ticks). -/
private noncomputable def primSelect {m : ℕ} (inTree : Fin (m + 1) → Bool)
    (bestW : Fin (m + 1) → ℝ) : TimeM ℕ (Option (Fin (m + 1))) :=
  (List.finRange (m + 1)).foldlM (primSelectStep inTree bestW) none

private theorem primSelect_fold_spec {m : ℕ} (inTree : Fin (m + 1) → Bool)
    (bestW : Fin (m + 1) → ℝ) (xs seen : List (Fin (m + 1))) (acc : Option (Fin (m + 1)))
    (hacc : match acc with
      | none => ∀ x ∈ seen, inTree x = true
      | some u => u ∈ seen ∧ inTree u = false ∧
          ∀ x ∈ seen, inTree x = false → bestW x ≤ bestW u) :
    let res := xs.foldlM (primSelectStep inTree bestW) acc
    res.time = xs.length ∧
    (match res.ret with
      | none => ∀ x ∈ seen ++ xs, inTree x = true
      | some u => u ∈ seen ++ xs ∧ inTree u = false ∧
          ∀ x ∈ seen ++ xs, inTree x = false → bestW x ≤ bestW u) := by
  induction xs generalizing seen acc with
  | nil =>
    simp only [List.foldlM_nil, TimeM.time_pure, List.length_nil, TimeM.ret_pure, List.append_nil]
    exact ⟨trivial, hacc⟩
  | cons v rest ih =>
    simp only [List.foldlM_cons, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
    have hstep_time : (primSelectStep inTree bestW acc v).time = 1 := by
      simp only [primSelectStep, TimeM.time_bind, TimeM.time_tick]
      by_cases hv : inTree v = true
      · simp [hv]
      · simp only [hv]
        cases acc with
        | none => simp
        | some u => by_cases hlt : bestW u < bestW v <;> simp [hlt]
    have hstep_inv : match (primSelectStep inTree bestW acc v).ret with
        | none => ∀ x ∈ seen ++ [v], inTree x = true
        | some u => u ∈ seen ++ [v] ∧ inTree u = false ∧
            ∀ x ∈ seen ++ [v], inTree x = false → bestW x ≤ bestW u := by
      simp only [primSelectStep, TimeM.ret_bind]
      by_cases hv : inTree v = true
      · simp only [hv, ↓reduceIte, TimeM.ret_pure]
        cases acc with
        | none =>
          intro x hx
          rcases List.mem_append.mp hx with hseen | hnew
          · exact hacc x hseen
          · rw [List.mem_singleton.mp hnew]; exact hv
        | some u =>
          refine ⟨List.mem_append_left _ hacc.1, hacc.2.1, fun x hx hxf => ?_⟩
          rcases List.mem_append.mp hx with hseen | hnew
          · exact hacc.2.2 x hseen hxf
          · rw [List.mem_singleton.mp hnew] at hxf
            exact False.elim (Bool.false_ne_true (hxf.symm.trans hv))
      · have hvf : inTree v = false := Bool.eq_false_iff.mpr hv
        simp only [hv]
        cases acc with
        | none =>
          refine ⟨List.mem_append_right _ List.mem_cons_self, hvf, fun x hx hxf => ?_⟩
          rcases List.mem_append.mp hx with hseen | hnew
          · exact False.elim (Bool.false_ne_true (hxf.symm.trans (hacc x hseen)))
          · rw [List.mem_singleton.mp hnew]
        | some u =>
          by_cases hlt : bestW u < bestW v
          · simp only [hlt, ↓reduceIte]
            refine ⟨List.mem_append_right _ List.mem_cons_self, hvf, fun x hx hxf => ?_⟩
            rcases List.mem_append.mp hx with hseen | hnew
            · exact (hacc.2.2 x hseen hxf).trans (le_of_lt hlt)
            · rw [List.mem_singleton.mp hnew]
          · simp only [hlt, ↓reduceIte]
            refine ⟨List.mem_append_left _ hacc.1, hacc.2.1, fun x hx hxf => ?_⟩
            rcases List.mem_append.mp hx with hseen | hnew
            · exact hacc.2.2 x hseen hxf
            · rw [List.mem_singleton.mp hnew]
              exact not_lt.mp hlt
    have hrec := ih (seen ++ [v]) (primSelectStep inTree bestW acc v).ret hstep_inv
    have happ : seen ++ v :: rest = (seen ++ [v]) ++ rest := by simp [List.append_assoc]
    rw [happ]
    refine ⟨?_, hrec.2⟩
    rw [hstep_time, hrec.1]
    omega

private theorem primSelect_spec {m : ℕ} (inTree : Fin (m + 1) → Bool)
    (bestW : Fin (m + 1) → ℝ) :
    (primSelect inTree bestW).time = m + 1 ∧
    (match (primSelect inTree bestW).ret with
      | none => ∀ x : Fin (m + 1), inTree x = true
      | some u => inTree u = false ∧
          ∀ x : Fin (m + 1), inTree x = false → bestW x ≤ bestW u) := by
  have h := primSelect_fold_spec inTree bestW (List.finRange (m + 1)) [] none
    (fun _ hx => False.elim (List.not_mem_nil hx))
  simp only [List.length_finRange, List.nil_append] at h
  refine ⟨h.1, ?_⟩
  cases hr : (primSelect inTree bestW).ret with
  | none =>
    rw [primSelect] at hr
    rw [hr] at h
    intro x
    exact h.2 x (List.mem_finRange x)
  | some u =>
    rw [primSelect] at hr
    rw [hr] at h
    exact ⟨h.2.2.1, fun x hxf => h.2.2.2 x (List.mem_finRange x) hxf⟩

/-- Update `bestW` and `bestP` across all vertices after inserting `u` (`m + 1` ticks). -/
private noncomputable def primUpdate {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ)
    (u : Fin (m + 1)) (inTree : Fin (m + 1) → Bool)
    (bestW : Fin (m + 1) → ℝ) (bestP : Fin (m + 1) → Fin (m + 1)) :
    TimeM ℕ ((Fin (m + 1) → ℝ) × (Fin (m + 1) → Fin (m + 1))) := do
  TimeM.tick (m + 1)
  return (
    fun v => if inTree v = false ∧ bestW v < w s(u, v) then w s(u, v) else bestW v,
    fun v => if inTree v = false ∧ bestW v < w s(u, v) then u else bestP v)

/-- Run `rem` Prim iterations, with `done` vertices (beyond `0`) already inserted. -/
private noncomputable def primLoop {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    ℕ → ℕ → PrimState m → TimeM ℕ (PrimState m)
  | 0, _, st => pure st
  | rem + 1, done, st => do
    let sel ← primSelect st.inTree st.bestW
    TimeM.tick 1
    match sel with
    | none => return st
    | some u =>
      let inTree' := Function.update st.inTree u true
      let rank' := Function.update st.rank u (done + 1)
      let edges' := (st.bestP u, u) :: st.edges
      let (bestW', bestP') ← primUpdate w u inTree' st.bestW st.bestP
      primLoop w rem (done + 1) ⟨inTree', bestW', bestP', rank', edges'⟩

/-- Build child adjacency lists from Prim's edge list in `edges.length` ticks. -/
private def buildAdj {m : ℕ} (es : List (Fin (m + 1) × Fin (m + 1))) :
    TimeM ℕ (Fin (m + 1) → List (Fin (m + 1))) :=
  es.foldlM (fun adj e => do
    TimeM.tick 1
    return Function.update adj e.1 (e.2 :: adj e.1)) (fun _ => [])

private theorem buildAdj_spec {m : ℕ} (es : List (Fin (m + 1) × Fin (m + 1)))
    (hnd : es.Nodup) :
    (buildAdj es).time = es.length ∧
    (∀ u, ((buildAdj es).ret u).Nodup) ∧
    (∀ u v, v ∈ (buildAdj es).ret u ↔ (u, v) ∈ es) := by
  have haux : ∀ (xs : List (Fin (m + 1) × Fin (m + 1)))
      (adj : Fin (m + 1) → List (Fin (m + 1))) (seen : List (Fin (m + 1) × Fin (m + 1))),
      (seen ++ xs).Nodup →
      (∀ u, (adj u).Nodup) →
      (∀ u v, v ∈ adj u ↔ (u, v) ∈ seen) →
      let res := xs.foldlM (fun adj e => do
        TimeM.tick 1
        return Function.update adj e.1 (e.2 :: adj e.1)) adj
      res.time = xs.length ∧
      (∀ u, (res.ret u).Nodup) ∧
      (∀ u v, v ∈ res.ret u ↔ (u, v) ∈ seen ++ xs) := by
    intro xs
    induction xs with
    | nil =>
      intro adj seen _ hnd_a hmem
      simp only [List.foldlM_nil, TimeM.time_pure, List.length_nil, TimeM.ret_pure, List.append_nil]
      exact ⟨trivial, hnd_a, hmem⟩
    | cons e rest ih =>
      intro adj seen hnd_all hnd_a hmem
      rcases e with ⟨a, b⟩
      simp only [List.foldlM_cons, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        TimeM.ret_pure, TimeM.time_pure, add_zero, List.length_cons]
      have hnot_seen : (a, b) ∉ seen := by
        have hdisj := (List.nodup_append.mp hnd_all).2.2
        exact fun hs => hdisj (a, b) hs (a, b) List.mem_cons_self rfl
      have hnd_upd : ∀ u, (Function.update adj a (b :: adj a) u).Nodup := by
        intro u
        by_cases hu : u = a
        · subst hu
          simp only [Function.update_self, List.nodup_cons]
          exact ⟨fun hb => hnot_seen ((hmem u b).mp hb), hnd_a u⟩
        · simp [Function.update_of_ne hu, hnd_a u]
      have hmem_upd : ∀ u v, v ∈ Function.update adj a (b :: adj a) u ↔
          (u, v) ∈ seen ++ [(a, b)] := by
        intro u v
        by_cases hu : u = a
        · subst hu
          simp [Function.update_self, hmem u v, or_comm, eq_comm]
        · simp only [Function.update_of_ne hu, List.mem_append, List.mem_singleton, Prod.mk.injEq,
            hmem u v]
          exact ⟨Or.inl, fun h => h.elim id fun ⟨h1, _⟩ => absurd h1 hu⟩
      have happ : seen ++ (a, b) :: rest = (seen ++ [(a, b)]) ++ rest := by
        simp [List.append_assoc]
      have hrec := ih (Function.update adj a (b :: adj a)) (seen ++ [(a, b)])
        (happ ▸ hnd_all) hnd_upd hmem_upd
      rw [happ]
      exact ⟨by have := hrec.1; omega, hrec.2.1, hrec.2.2⟩
  exact haux es (fun _ => []) [] (by simpa using hnd) (fun _ => List.nodup_nil)
    (fun _ _ => by simp)

/-- Build a `RootedTree` from child adjacency lists with depth fuel `fuel`. -/
private def buildTreeFromAdj {m : ℕ} (adj : Fin (m + 1) → List (Fin (m + 1))) :
    ℕ → Fin (m + 1) → TimeM ℕ (RootedTree (Fin (m + 1)))
  | 0, u => ⟨.node u [], 1⟩
  | fuel + 1, u => do
    TimeM.tick 1
    let cs ← (adj u).mapM (buildTreeFromAdj adj fuel)
    return .node u cs

private theorem mapM_time_eq {α β : Type*} (f : α → TimeM ℕ β) (xs : List α) :
    (xs.mapM f).time = (xs.map fun x => (f x).time).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.mapM_cons, TimeM.time_bind, TimeM.time_pure, add_zero, List.map_cons,
      List.sum_cons, ih]

private theorem mapM_ret_eq {α β : Type*} (f : α → TimeM ℕ β) (xs : List α) :
    (xs.mapM f).ret = xs.map fun x => (f x).ret := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.mapM_cons, TimeM.ret_bind, TimeM.ret_pure, List.map_cons, ih]

/-- **Prim's `O(n²)` maximum spanning tree algorithm** on `Fin (m + 1)`: returns a `RootedTree`
rooted at `0` representing a maximum spanning tree of `(⊤, w)`. -/
noncomputable def primMaxSpanningTree {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    TimeM ℕ (RootedTree (Fin (m + 1))) := do
  TimeM.tick (m + 1)
  let st₀ : PrimState m := {
    inTree := fun v => decide (v = 0)
    bestW := fun v => w s(0, v)
    bestP := fun _ => 0
    rank := fun _ => 0
    edges := []
  }
  let st ← primLoop w m 0 st₀
  let adj ← buildAdj st.edges
  buildTreeFromAdj adj (m + 1) 0

/-- Prim loop invariant after `k` insertions (`0 ≤ k ≤ m`). -/
private def PrimInv {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) (k : ℕ) (st : PrimState m) : Prop :=
  st.inTree 0 = true ∧
  st.rank 0 = 0 ∧
  (Finset.univ.filter fun v => st.inTree v = true).card = k + 1 ∧
  (∀ v, st.inTree v = true → st.rank v ≤ k) ∧
  (∀ v, st.inTree v = false →
    st.inTree (st.bestP v) = true ∧
    st.bestW v = w s(st.bestP v, v) ∧
    ∀ x, st.inTree x = true → w s(x, v) ≤ st.bestW v) ∧
  (∀ v, st.inTree v = true → v ≠ 0 →
    st.inTree (st.bestP v) = true ∧ st.rank (st.bestP v) < st.rank v) ∧
  st.edges.Nodup ∧
  (∀ a b, (a, b) ∈ st.edges ↔ st.inTree b = true ∧ b ≠ 0 ∧ st.bestP b = a) ∧
  ∃ T : SimpleGraph (Fin (m + 1)), IsMaxSpanningTree (⊤ : SimpleGraph (Fin (m + 1))) w T ∧
    edgesSimpleGraph st.edges ≤ T

private theorem primLoop_spec {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    ∀ (rem done : ℕ) (st : PrimState m),
      done + rem ≤ m →
      PrimInv w done st →
      (primLoop w rem done st).time ≤ rem * (2 * (m + 1) + 1) ∧
      PrimInv w (done + rem) (primLoop w rem done st).ret
  | 0, done, st, _, hinv => by
    simp only [primLoop, TimeM.time_pure, zero_mul, le_refl, TimeM.ret_pure, add_zero]
    exact ⟨trivial, hinv⟩
  | rem + 1, done, st, hbound, hinv => by
    obtain ⟨h0in, h0rk, hcard, hrk_le, hbest, hpar, hnd, hedges, T, hTmst, hleT⟩ := hinv
    have hsel := primSelect_spec st.inTree st.bestW
    -- Since `card S = done + 1 < m + 1`, there exists `v` with `st.inTree v = false`.
    have hex_out : ∃ v : Fin (m + 1), st.inTree v = false := by
      by_contra hall
      push Not at hall
      have huniv : Finset.univ.filter (fun v => st.inTree v = true) = Finset.univ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases h : st.inTree v
        · exact False.elim (hall v h)
        · rfl
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    cases hsel_eq : (primSelect st.inTree st.bestW).ret with
    | none =>
      rw [hsel_eq] at hsel
      obtain ⟨v, hv⟩ := hex_out
      exact False.elim (Bool.false_ne_true (hv.symm.trans (hsel.2 v)))
    | some u =>
      rw [hsel_eq] at hsel
      obtain ⟨hu_false, hu_max⟩ := hsel.2
      obtain ⟨hpu_in, hbw_eq, hbw_max⟩ := hbest u hu_false
      have hu_ne_0 : u ≠ 0 := by
        rintro rfl; exact Bool.false_ne_true (hu_false.symm.trans h0in)
      have hpu_ne_u : st.bestP u ≠ u := by
        intro heq; rw [heq] at hpu_in; exact Bool.false_ne_true (hu_false.symm.trans hpu_in)
      set S : Finset (Fin (m + 1)) := Finset.univ.filter fun v => st.inTree v = true
      -- Show `s(st.bestP u, u)` is a minimum-weight outgoing edge of `S` for `-w`.
      have hmoe : SimpleGraph.IsMOE (⊤ : SimpleGraph (Fin (m + 1))) (fun e => -w e) S
          s(st.bestP u, u) := by
        refine ⟨?_, ?_⟩
        · rw [SimpleGraph.isOutgoingEdge_mk]
          refine ⟨hpu_ne_u, Or.inl ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu_in⟩
          · simp [S, hu_false]
        · intro e he
          obtain ⟨_, x, hxS, y, hyS, rfl⟩ := he
          have hxin : st.inTree x = true := (Finset.mem_filter.mp hxS).2
          have hyf : st.inTree y = false := by
            have hnot : st.inTree y ≠ true := fun h =>
              hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact Bool.eq_false_iff.mpr hnot
          have h1 : w s(x, y) ≤ st.bestW y := (hbest y hyf).2.2 x hxin
          have h2 : st.bestW y ≤ st.bestW u := hu_max y hyf
          rw [hbw_eq] at h2
          linarith
      -- Apply GHS Property 1 (`SimpleGraph.IsMST.exists_sup_edge_of_isMOE`) to `-w`.
      have hHS : ∀ ⦃x y : Fin (m + 1)⦄, (edgesSimpleGraph st.edges).Adj x y → x ∈ S ∧ y ∈ S := by
        rintro x y ⟨_, hxy | hyx⟩
        · obtain ⟨hyin, hyn0, hpy⟩ := (hedges x y).mp hxy
          have hxin : st.inTree x = true := hpy ▸ (hpar y hyin hyn0).1
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxin⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyin⟩⟩
        · obtain ⟨hxin, hxn0, hpx⟩ := (hedges y x).mp hyx
          have hyin : st.inTree y = true := hpx ▸ (hpar x hxin hxn0).1
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxin⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyin⟩⟩
      obtain ⟨T', hT'mst_neg, hleT'⟩ :=
        ((isMaxSpanningTree_iff_isMST_neg ⊤ w T).mp hTmst).exists_sup_edge_of_isMOE hleT hHS hmoe
      have hT'mst : IsMaxSpanningTree (⊤ : SimpleGraph (Fin (m + 1))) w T' :=
        (isMaxSpanningTree_iff_isMST_neg ⊤ w T').mpr hT'mst_neg
      let inTree' := Function.update st.inTree u true
      let rank' := Function.update st.rank u (done + 1)
      let edges' := (st.bestP u, u) :: st.edges
      let upd := (primUpdate w u inTree' st.bestW st.bestP).ret
      let st' : PrimState m := ⟨inTree', upd.1, upd.2, rank', edges'⟩
      have hinv' : PrimInv w (done + 1) st' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, T', hT'mst, ?_⟩
        · simp [st', inTree', Function.update_of_ne hu_ne_0.symm, h0in]
        · simp [st', rank', Function.update_of_ne hu_ne_0.symm, h0rk]
        · have hS' : (Finset.univ.filter fun v => inTree' v = true) = insert u S := by
            ext v
            by_cases hv : v = u
            · subst hv; simp [inTree']
            · simp [S, inTree', hv]
          have hu_not_S : u ∉ S := by simp [S, hu_false]
          change (Finset.univ.filter fun v => inTree' v = true).card = done + 1 + 1
          rw [hS', Finset.card_insert_of_notMem hu_not_S, hcard]
        · intro v hv
          by_cases hvu : v = u
          · subst hvu; simp [st', rank']
          · simp only [st', inTree', rank', Function.update_of_ne hvu] at hv ⊢
            exact (hrk_le v hv).trans (Nat.le_succ done)
        · intro v hvf
          have hvu : v ≠ u := by
            rintro rfl; simp [st', inTree'] at hvf
          have hv_old : st.inTree v = false := by
            simpa [st', inTree', Function.update_of_ne hvu] using hvf
          obtain ⟨hpv_in, hbv_eq, hbv_max⟩ := hbest v hv_old
          simp only [st', upd, primUpdate, TimeM.ret_bind, TimeM.ret_pure]
          split_ifs with hlt
          · refine ⟨?_, rfl, ?_⟩
            · simp [inTree']
            · intro x hx
              by_cases hxu : x = u
              · subst hxu; exact le_rfl
              · have hx_old : st.inTree x = true := by
                  simpa [inTree', Function.update_of_ne hxu] using hx
                exact (hbv_max x hx_old).trans (le_of_lt hlt.2)
          · refine ⟨?_, hbv_eq, ?_⟩
            · by_cases hpu : st.bestP v = u
              · rw [hpu]; simp [inTree']
              · simp [inTree', Function.update_of_ne hpu, hpv_in]
            · intro x hx
              by_cases hxu : x = u
              · subst hxu
                have hnotlt : ¬ st.bestW v < w s(x, v) := fun h => hlt ⟨hvf, h⟩
                exact not_lt.mp hnotlt
              · have hx_old : st.inTree x = true := by
                  simpa [inTree', Function.update_of_ne hxu] using hx
                exact hbv_max x hx_old
        · intro v hvin hvn0
          by_cases hvu : v = u
          · subst hvu
            have hp_eq : st'.bestP v = st.bestP v := by
              simp [st', upd, primUpdate, inTree']
            rw [hp_eq]
            have hp_in' : inTree' (st.bestP v) = true := by
              simp [inTree', Function.update_of_ne hpu_ne_u, hpu_in]
            have hrk_p : rank' (st.bestP v) = st.rank (st.bestP v) := by
              simp [rank', Function.update_of_ne hpu_ne_u]
            have hrk_v : rank' v = done + 1 := by simp [rank']
            have hle_done := hrk_le (st.bestP v) hpu_in
            exact ⟨hp_in', by change rank' (st.bestP v) < rank' v; omega⟩
          · have hv_old : st.inTree v = true := by
              simpa [st', inTree', Function.update_of_ne hvu] using hvin
            have hp_eq : st'.bestP v = st.bestP v := by
              have htrue : inTree' v = true := hvin
              simp [st', upd, primUpdate, htrue]
            rw [hp_eq]
            obtain ⟨hpv_in, hrk_lt⟩ := hpar v hv_old hvn0
            have hp_ne_u : st.bestP v ≠ u := by
              intro h; rw [h] at hpv_in; exact Bool.false_ne_true (hu_false.symm.trans hpv_in)
            exact ⟨by simp [st', inTree', Function.update_of_ne hp_ne_u, hpv_in],
              by simp [st', rank', Function.update_of_ne hp_ne_u, Function.update_of_ne hvu,
                hrk_lt]⟩
        · refine List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩
          have hu_in := ((hedges _ _).mp hmem).1
          exact Bool.false_ne_true (hu_false.symm.trans hu_in)
        · intro a b
          simp only [st', edges', List.mem_cons, Prod.mk.injEq, hedges]
          by_cases hbu : b = u
          · rw [hbu]
            have hp_eq : upd.2 u = st.bestP u := by
              simp [upd, primUpdate, inTree']
            rw [hp_eq]
            simp only [inTree', Function.update_self, true_and, hu_false, Bool.false_eq_true,
              false_and, or_false, and_true, eq_comm]
            exact ⟨fun h => ⟨hu_ne_0, h⟩, fun h => h.2⟩
          · have hbin : inTree' b = st.inTree b := Function.update_of_ne hbu _ _
            have hp_eq : inTree' b = true → upd.2 b = st.bestP b := fun ht => by
              simp [upd, primUpdate, ht]
            rw [hbin]
            constructor
            · rintro (⟨_, hcontra⟩ | ⟨h1, h2, h3⟩)
              · exact False.elim (hbu hcontra)
              · exact ⟨h1, h2, by rw [hp_eq (by rw [hbin]; exact h1)]; exact h3⟩
            · rintro ⟨h1, h2, h3⟩
              right
              exact ⟨h1, h2, by rw [← hp_eq (by rw [hbin]; exact h1)]; exact h3⟩
        · rw [edgesSimpleGraph_cons hpu_ne_u]
          exact hleT'
      have hrec := primLoop_spec w rem (done + 1) st' (by omega) hinv'
      have hstep_eq : primLoop w (rem + 1) done st = (do
          let sel ← primSelect st.inTree st.bestW
          TimeM.tick 1
          match sel with
          | none => return st
          | some u =>
            let inTree' := Function.update st.inTree u true
            let rank' := Function.update st.rank u (done + 1)
            let edges' := (st.bestP u, u) :: st.edges
            let (bestW', bestP') ← primUpdate w u inTree' st.bestW st.bestP
            primLoop w rem (done + 1) ⟨inTree', bestW', bestP', rank', edges'⟩) := rfl
      rw [hstep_eq]
      simp only [TimeM.time_bind, TimeM.ret_bind, hsel_eq, TimeM.time_tick]
      refine ⟨?_, ?_⟩
      · have hupd_time : (primUpdate w u inTree' st.bestW st.bestP).time = m + 1 := by
          simp [primUpdate]
        have h1 := hsel.1
        have h2 := hrec.1
        have hring : (rem + 1) * (2 * (m + 1) + 1) =
            (m + 1) + 1 + (m + 1) + rem * (2 * (m + 1) + 1) := by ring
        change (primSelect st.inTree st.bestW).time +
          (1 + ((primUpdate w u inTree' st.bestW st.bestP).time +
            (primLoop w rem (done + 1) st').time)) ≤ _
        omega
      · exact (show done + (rem + 1) = done + 1 + rem by omega) ▸ hrec.2

private theorem buildTreeFromAdj_spec {m : ℕ}
    (adj : Fin (m + 1) → List (Fin (m + 1))) (rank : Fin (m + 1) → ℕ)
    (parent : Fin (m + 1) → Fin (m + 1))
    (hnd_adj : ∀ u, (adj u).Nodup)
    (hmem_adj : ∀ u v, v ∈ adj u ↔ v ≠ 0 ∧ parent v = u)
    (hrk_lt : ∀ v, v ≠ 0 → rank (parent v) < rank v)
    (hrk_le : ∀ v, rank v ≤ m) :
    ∀ (fuel : ℕ) (u : Fin (m + 1)),
      rank u + fuel ≥ m + 1 →
      let res := buildTreeFromAdj adj fuel u
      res.ret.root = u ∧
      res.time = res.ret.size ∧
      res.ret.vertices.Nodup ∧
      (∀ v, v ∈ res.ret.vertices ↔
        Relation.ReflTransGen (fun a b => b ≠ 0 ∧ parent b = a) u v) ∧
      (∀ a b, (a, b) ∈ res.ret.edges ↔
        Relation.ReflTransGen (fun x y => y ≠ 0 ∧ parent y = x) u a ∧ b ≠ 0 ∧ parent b = a) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hbound
    have := hrk_le u
    omega
  | succ fuel ih =>
    intro u hbound
    have hchild : ∀ c ∈ adj u,
        let res := buildTreeFromAdj adj fuel c
        res.ret.root = c ∧
        res.time = res.ret.size ∧
        res.ret.vertices.Nodup ∧
        (∀ v, v ∈ res.ret.vertices ↔
          Relation.ReflTransGen (fun a b => b ≠ 0 ∧ parent b = a) c v) ∧
        (∀ a b, (a, b) ∈ res.ret.edges ↔
          Relation.ReflTransGen (fun x y => y ≠ 0 ∧ parent y = x) c a ∧ b ≠ 0 ∧ parent b = a) := by
      intro c hc
      obtain ⟨hcn0, hpc⟩ := (hmem_adj u c).mp hc
      have hlt := hrk_lt c hcn0
      rw [hpc] at hlt
      exact ih c (by omega)
    -- Helper: reachability from `x` to `y` implies `rank x ≤ rank y` (strict if `x ≠ y`).
    have hrk_reach : ∀ {x y : Fin (m + 1)},
        Relation.ReflTransGen (fun a b => b ≠ 0 ∧ parent b = a) x y →
        (x = y ∨ rank x < rank y) := by
      intro x y hr
      induction hr with
      | refl => exact Or.inl rfl
      | @tail b c _ hbc ih' =>
        have hlt := hrk_lt c hbc.1
        rw [hbc.2] at hlt
        rcases ih' with rfl | hlt'
        · exact Or.inr hlt
        · exact Or.inr (hlt'.trans hlt)
    -- Unique first step from `u` to any descendant `v`, proved by strong induction on `rank v`.
    have huniq_step : ∀ {c₁ c₂ v : Fin (m + 1)},
        c₁ ∈ adj u → c₂ ∈ adj u →
        Relation.ReflTransGen (fun a b => b ≠ 0 ∧ parent b = a) c₁ v →
        Relation.ReflTransGen (fun a b => b ≠ 0 ∧ parent b = a) c₂ v →
        c₁ = c₂ := by
      have hstrong : ∀ k (v c₁ c₂ : Fin (m + 1)), rank v = k →
          c₁ ∈ adj u → c₂ ∈ adj u →
          Relation.ReflTransGen (fun a b => b ≠ 0 ∧ parent b = a) c₁ v →
          Relation.ReflTransGen (fun a b => b ≠ 0 ∧ parent b = a) c₂ v →
          c₁ = c₂ := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
          intro v c₁ c₂ hrkv hc₁ hc₂ hr₁ hr₂
          have hrc₁ : rank u < rank c₁ := by
            obtain ⟨h1, h2⟩ := (hmem_adj u c₁).mp hc₁
            have := hrk_lt c₁ h1; rwa [h2] at this
          have hrc₂ : rank u < rank c₂ := by
            obtain ⟨h1, h2⟩ := (hmem_adj u c₂).mp hc₂
            have := hrk_lt c₂ h1; rwa [h2] at this
          cases hr₁ with
          | refl =>
            cases hr₂ with
            | refl => rfl
            | @tail d _ hc₂d hdv =>
              have hdu : d = u := by
                rw [← hdv.2, ((hmem_adj u _).mp hc₁).2]
              subst hdu
              rcases hrk_reach hc₂d with heq | hlt
              · rw [heq] at hrc₂; omega
              · omega
          | @tail d₁ _ hc₁d₁ hd₁v =>
            cases hr₂ with
            | refl =>
              have hdu : d₁ = u := by
                rw [← hd₁v.2, ((hmem_adj u _).mp hc₂).2]
              subst hdu
              rcases hrk_reach hc₁d₁ with heq | hlt
              · rw [heq] at hrc₁; omega
              · omega
            | @tail d₂ _ hc₂d₂ hd₂v =>
              have hd_eq : d₁ = d₂ := by rw [← hd₁v.2, ← hd₂v.2]
              subst hd_eq
              have hlt_d : rank d₁ < k := by
                rw [← hrkv, ← hd₁v.2]
                exact hrk_lt v hd₁v.1
              exact ihk (rank d₁) hlt_d d₁ c₁ c₂ rfl hc₁ hc₂ hc₁d₁ hc₂d₂
      intro c₁ c₂ v hc₁ hc₂ hr₁ hr₂
      exact hstrong (rank v) v c₁ c₂ rfl hc₁ hc₂ hr₁ hr₂
    simp only [buildTreeFromAdj, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero, mapM_ret_eq, mapM_time_eq]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · -- Time = size
      simp only [RootedTree.size_node, List.map_map]
      congr 1
      have hmap : (adj u).map (fun x => (buildTreeFromAdj adj fuel x).time) =
          (adj u).map (RootedTree.size ∘ fun x => (buildTreeFromAdj adj fuel x).ret) :=
        List.map_congr_left fun c hc => (hchild c hc).2.1
      rw [hmap]
    · -- Nodup of vertices
      simp only [RootedTree.vertices_node, List.nodup_cons, List.mem_flatMap, List.mem_map,
        not_exists, not_and]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨c, hc, rfl⟩ hu_in
        have hr := (hchild c hc).2.2.2.1 u |>.mp hu_in
        obtain ⟨hcn0, hpc⟩ := (hmem_adj u c).mp hc
        have hlt := hrk_lt c hcn0
        rw [hpc] at hlt
        rcases hrk_reach hr with rfl | hlt' <;> omega
      · rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro tc htc
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp htc
          exact (hchild c hc).2.2.1
        · rw [List.pairwise_map]
          have hpw : (adj u).Pairwise (fun c₁ c₂ => c₁ ≠ c₂ ∧ c₁ ∈ adj u ∧ c₂ ∈ adj u) :=
            (hnd_adj u).imp_of_mem fun ha hb hne => ⟨hne, ha, hb⟩
          exact hpw.imp fun {c₁ c₂} ⟨hne, hc₁, hc₂⟩ v hv₁ hv₂ =>
            hne (huniq_step hc₁ hc₂ ((hchild c₁ hc₁).2.2.2.1 v |>.mp hv₁)
              ((hchild c₂ hc₂).2.2.2.1 v |>.mp hv₂))
    · -- Vertices characterization
      intro v
      simp only [RootedTree.mem_vertices_node, List.mem_map]
      constructor
      · rintro (rfl | ⟨_, ⟨c, hc, rfl⟩, hv⟩)
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.head ((hmem_adj u c).mp hc)
            ((hchild c hc).2.2.2.1 v |>.mp hv)
      · intro hr
        rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨b, hab, hbv⟩
        · exact Or.inl rfl
        · have hb_adj : b ∈ adj u := (hmem_adj u b).mpr hab
          exact Or.inr ⟨(buildTreeFromAdj adj fuel b).ret, ⟨b, hb_adj, rfl⟩,
            (hchild b hb_adj).2.2.2.1 v |>.mpr hbv⟩
    · -- Edges characterization
      intro a b
      simp only [RootedTree.mem_edges_node, List.mem_map]
      constructor
      · rintro (⟨_, ⟨c, hc, rfl⟩, hpair⟩ | ⟨_, ⟨c, hc, rfl⟩, hce⟩)
        · rw [(hchild c hc).1] at hpair
          have ha : a = u := (Prod.mk.inj hpair).1
          have hb : b = c := (Prod.mk.inj hpair).2
          rw [ha, hb]
          exact ⟨Relation.ReflTransGen.refl, (hmem_adj u c).mp hc⟩
        · obtain ⟨hra, hbn0, hpb⟩ := (hchild c hc).2.2.2.2 a b |>.mp hce
          exact ⟨Relation.ReflTransGen.head ((hmem_adj u c).mp hc) hra, hbn0, hpb⟩
      · rintro ⟨hra, hbn0, hpb⟩
        rcases Relation.ReflTransGen.cases_head hra with rfl | ⟨y, hxy, hya⟩
        · have hb_adj : b ∈ adj u := (hmem_adj u b).mpr ⟨hbn0, hpb⟩
          refine Or.inl ⟨(buildTreeFromAdj adj fuel b).ret, ⟨b, hb_adj, rfl⟩, ?_⟩
          rw [(hchild b hb_adj).1]
        · have hy_adj : y ∈ adj u := (hmem_adj u y).mpr hxy
          exact Or.inr ⟨(buildTreeFromAdj adj fuel y).ret, ⟨y, hy_adj, rfl⟩,
            (hchild y hy_adj).2.2.2.2 a b |>.mpr ⟨hya, hbn0, hpb⟩⟩

/-- **Correctness of Prim's algorithm**: `primMaxSpanningTree w` returns a rooted tree `t`
representing a maximum spanning tree `T` of `(⊤, w)`. -/
theorem primMaxSpanningTree_spec {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    let t := (primMaxSpanningTree w).ret
    t.root = 0 ∧
    t.Represents t.toSimpleGraph ∧
    IsMaxSpanningTree (⊤ : SimpleGraph (Fin (m + 1))) w t.toSimpleGraph := by
  have hconn : (⊤ : SimpleGraph (Fin (m + 1))).Connected := SimpleGraph.connected_top
  obtain ⟨T₀, hT₀⟩ := exists_isMaxSpanningTree hconn w
  let st₀ : PrimState m := {
    inTree := fun v => decide (v = 0)
    bestW := fun v => w s(0, v)
    bestP := fun _ => 0
    rank := fun _ => 0
    edges := []
  }
  have hinv₀ : PrimInv w 0 st₀ := by
    refine ⟨by simp [st₀], rfl, ?_, ?_, ?_, ?_, List.nodup_nil, ?_, T₀, hT₀, ?_⟩
    · have h0 : (Finset.univ.filter fun v : Fin (m + 1) => st₀.inTree v = true) = {0} := by
        ext v; simp [st₀]
      rw [h0]; simp
    · intro v _; simp [st₀]
    · intro v _
      refine ⟨by simp [st₀], rfl, fun x hx => ?_⟩
      have hx0 : x = 0 := of_decide_eq_true hx
      subst hx0
      exact le_rfl
    · intro v hv hvn0
      have hv0 : v = 0 := of_decide_eq_true hv
      exact False.elim (hvn0 hv0)
    · intro a b
      simp only [st₀, List.not_mem_nil, false_iff, not_and, decide_eq_true_eq]
      intro hb0 hbn0
      exact False.elim (hbn0 hb0)
    · rw [edgesSimpleGraph_nil]
      exact bot_le
  obtain ⟨_, hinv_final⟩ := primLoop_spec w m 0 st₀ (by omega) hinv₀
  set st := (primLoop w m 0 st₀).ret
  obtain ⟨h0in, h0rk, hcard, hrk_le, _, hpar, hnd, hedges, T, hTmst, hleT⟩ := hinv_final
  have hall_in : ∀ v : Fin (m + 1), st.inTree v = true := by
    have huniv : Finset.univ.filter (fun v => st.inTree v = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    intro v
    have hv : v ∈ Finset.univ.filter (fun v => st.inTree v = true) := by rw [huniv]; simp
    exact (Finset.mem_filter.mp hv).2
  have hadj_spec := buildAdj_spec st.edges hnd
  set adj := (buildAdj st.edges).ret
  have hmem_adj : ∀ u v, v ∈ adj u ↔ v ≠ 0 ∧ st.bestP v = u := by
    intro u v
    rw [hadj_spec.2.2 u v, hedges u v]
    simp [hall_in v]
  have hrk_lt : ∀ v, v ≠ 0 → st.rank (st.bestP v) < st.rank v :=
    fun v hvn0 => (hpar v (hall_in v) hvn0).2
  have hrk_le' : ∀ v, st.rank v ≤ m := fun v => by simpa using hrk_le v (hall_in v)
  have htree_spec := buildTreeFromAdj_spec adj st.rank st.bestP hadj_spec.2.1 hmem_adj hrk_lt
    hrk_le' (m + 1) 0 (by omega)
  have hreach_all : ∀ v : Fin (m + 1),
      Relation.ReflTransGen (fun a b => b ≠ 0 ∧ st.bestP b = a) 0 v := by
    have hstrong : ∀ k (v : Fin (m + 1)), st.rank v = k →
        Relation.ReflTransGen (fun a b => b ≠ 0 ∧ st.bestP b = a) 0 v := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro v hrkv
        by_cases hv0 : v = 0
        · subst hv0; exact Relation.ReflTransGen.refl
        · have hlt : st.rank (st.bestP v) < k := by rw [← hrkv]; exact hrk_lt v hv0
          exact Relation.ReflTransGen.tail (ihk _ hlt (st.bestP v) rfl) ⟨hv0, rfl⟩
    intro v
    exact hstrong (st.rank v) v rfl
  set t := (primMaxSpanningTree w).ret
  have ht_eq : t = (buildTreeFromAdj adj (m + 1) 0).ret := by
    simp [t, primMaxSpanningTree, st, st₀, adj]
  have hgraph_eq : t.toSimpleGraph = edgesSimpleGraph st.edges := by
    ext u v
    rw [RootedTree.toSimpleGraph_adj]
    simp only [edgesSimpleGraph, ht_eq, htree_spec.2.2.2.2, hedges,
      hall_in, true_and, hreach_all]
  have ht_rep : t.Represents t.toSimpleGraph := by
    refine ⟨ht_eq ▸ htree_spec.2.2.1, ?_, rfl⟩
    intro v
    rw [ht_eq, htree_spec.2.2.2.1]
    exact hreach_all v
  -- Prove `t.toSimpleGraph = T` (connected + acyclic + `≤ T` forces equality of spanning trees).
  have ht_le_T : t.toSimpleGraph ≤ T := hgraph_eq ▸ hleT
  have ht_conn : t.toSimpleGraph.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hto0 : ∀ x : Fin (m + 1), t.toSimpleGraph.Reachable 0 x := by
      intro x
      induction hreach_all x with
      | refl => exact SimpleGraph.Reachable.refl 0
      | @tail a b _ hab ih =>
        have hne : a ≠ b := by
          rintro rfl
          have hlt := hrk_lt a hab.1
          rw [hab.2] at hlt
          omega
        have hadj : t.toSimpleGraph.Adj a b := by
          rw [hgraph_eq]
          exact ⟨hne, Or.inl ((hedges a b).mpr ⟨hall_in b, hab.1, hab.2⟩)⟩
        exact ih.trans hadj.reachable
    exact (hto0 u).symm.trans (hto0 v)
  have ht_acyc : t.toSimpleGraph.IsAcyclic := by
    intro v p hp
    exact hTmst.1.2.isAcyclic (p.mapLe ht_le_T) (hp.mapLe ht_le_T)
  have ht_tree : t.toSimpleGraph.IsTree := ⟨ht_conn, ht_acyc⟩
  have hT_eq : t.toSimpleGraph = T := by
    classical
    have hsub : t.toSimpleGraph.edgeFinset ⊆ T.edgeFinset :=
      SimpleGraph.edgeFinset_mono ht_le_T
    have hcard_eq : t.toSimpleGraph.edgeFinset.card = T.edgeFinset.card := by
      have h1 := ht_tree.card_edgeFinset
      have h2 := hTmst.1.2.card_edgeFinset
      omega
    have hfin_eq : t.toSimpleGraph.edgeFinset = T.edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    ext u v
    have := congrArg (s(u, v) ∈ ·) hfin_eq
    simpa [SimpleGraph.mem_edgeFinset] using this
  exact ⟨ht_eq ▸ htree_spec.1, ht_rep, hT_eq ▸ hTmst⟩

/-- **Time complexity of Prim's algorithm**: `primMaxSpanningTree w` runs in `O(n²)` time. -/
theorem primMaxSpanningTree_time_le {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    (primMaxSpanningTree w).time ≤ 3 * (m + 1) ^ 2 + 2 * (m + 1) := by
  have hconn : (⊤ : SimpleGraph (Fin (m + 1))).Connected := SimpleGraph.connected_top
  obtain ⟨T₀, hT₀⟩ := exists_isMaxSpanningTree hconn w
  let st₀ : PrimState m := {
    inTree := fun v => decide (v = 0)
    bestW := fun v => w s(0, v)
    bestP := fun _ => 0
    rank := fun _ => 0
    edges := []
  }
  have hinv₀ : PrimInv w 0 st₀ := by
    refine ⟨by simp [st₀], rfl, ?_, ?_, ?_, ?_, List.nodup_nil, ?_, T₀, hT₀, ?_⟩
    · have h0 : (Finset.univ.filter fun v : Fin (m + 1) => st₀.inTree v = true) = {0} := by
        ext v; simp [st₀]
      rw [h0]; simp
    · intro v _; simp [st₀]
    · intro v _
      refine ⟨by simp [st₀], rfl, fun x hx => ?_⟩
      have hx0 : x = 0 := of_decide_eq_true hx
      subst hx0; exact le_rfl
    · intro v hv hvn0; exact False.elim (hvn0 (of_decide_eq_true hv))
    · intro a b; simp only [st₀, List.not_mem_nil, false_iff, not_and, decide_eq_true_eq]
      intro hb0 hbn0; exact False.elim (hbn0 hb0)
    · rw [edgesSimpleGraph_nil]; exact bot_le
  obtain ⟨hloop_time, hinv_final⟩ := primLoop_spec w m 0 st₀ (by omega) hinv₀
  set st := (primLoop w m 0 st₀).ret
  obtain ⟨_, _, hcard, hrk_le, _, hpar, hnd, hedges, _, _, _⟩ := hinv_final
  have hall_in : ∀ v : Fin (m + 1), st.inTree v = true := by
    have huniv : Finset.univ.filter (fun v => st.inTree v = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    intro v
    have hv : v ∈ Finset.univ.filter (fun v => st.inTree v = true) := by rw [huniv]; simp
    exact (Finset.mem_filter.mp hv).2
  have hadj_spec := buildAdj_spec st.edges hnd
  have hmem_adj : ∀ u v, v ∈ (buildAdj st.edges).ret u ↔ v ≠ 0 ∧ st.bestP v = u := by
    intro u v; rw [hadj_spec.2.2 u v, hedges u v]; simp [hall_in v]
  have htree_spec := buildTreeFromAdj_spec (buildAdj st.edges).ret st.rank st.bestP
    hadj_spec.2.1 hmem_adj (fun v hv => (hpar v (hall_in v) hv).2)
    (fun v => by simpa using hrk_le v (hall_in v)) (m + 1) 0 (by omega)
  have hsz_le : (buildTreeFromAdj (buildAdj st.edges).ret (m + 1) 0).ret.size ≤ m + 1 := by
    rw [← RootedTree.length_vertices, ← List.toFinset_card_of_nodup htree_spec.2.2.1]
    exact (Finset.card_le_univ _).trans (by simp)
  have hedges_len : st.edges.length ≤ m + 1 := by
    have hinj : (st.edges.map Prod.snd).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd]
      intro e₁ he₁ e₂ he₂ hsnd
      obtain ⟨_, _, hp₁⟩ := (hedges e₁.1 e₁.2).mp he₁
      obtain ⟨_, _, hp₂⟩ := (hedges e₂.1 e₂.2).mp he₂
      rcases e₁ with ⟨a₁, b₁⟩; rcases e₂ with ⟨a₂, b₂⟩
      dsimp at hsnd hp₁ hp₂
      subst hsnd
      rw [← hp₁, ← hp₂]
    calc st.edges.length = (st.edges.map Prod.snd).length := (List.length_map _).symm
      _ = (st.edges.map Prod.snd).toFinset.card := (List.toFinset_card_of_nodup hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = m + 1 := by simp
  have htime_eq : (primMaxSpanningTree w).time =
      (m + 1) + (primLoop w m 0 st₀).time + (buildAdj st.edges).time +
        (buildTreeFromAdj (buildAdj st.edges).ret (m + 1) 0).time := by
    simp only [primMaxSpanningTree, TimeM.time_bind, TimeM.time_tick, st₀, st]
    omega
  rw [htime_eq]
  have h1 := hloop_time
  have h2 : (buildAdj st.edges).time = st.edges.length := hadj_spec.1
  have h3 : (buildTreeFromAdj (buildAdj st.edges).ret (m + 1) 0).time ≤ m + 1 :=
    htree_spec.2.1 ▸ hsz_le
  have hring : m * (2 * (m + 1) + 1) + 3 * (m + 1) ≤ 3 * (m + 1) ^ 2 + 2 * (m + 1) := by
    have hpow : 3 * (m + 1) ^ 2 + 2 * (m + 1) =
        m * (2 * (m + 1) + 1) + 3 * (m + 1) + (m ^ 2 + 2 * m + 2) := by ring
    omega
  omega

end PrimMST

/-! ### Part 2: Corollary 2.1 (`cor:explicit`) for Diameter Partitioning and 2-MDCC -/

section CorollaryExplicit

/-- Compute a proper 2-coloring `χ` of a rooted tree `t` in `t.size` ticks. -/
private def treeColorList {V : Type*} : RootedTree V → Bool → TimeM ℕ (List (V × Bool))
  | .node u [], b => ⟨[(u, b)], 1⟩
  | .node u (child :: cs), b => do
    let l₁ ← treeColorList (.node u cs) b
    let l₂ ← treeColorList child (!b)
    return l₂ ++ l₁

private theorem lookup_append_left_of_mem {V : Type*} [DecidableEq V] {l₁ l₂ : List (V × Bool)}
    {v : V} (hv : v ∈ l₁.map Prod.fst) : (l₁ ++ l₂).lookup v = l₁.lookup v := by
  induction l₁ with
  | nil => simp at hv
  | cons p rest ih =>
    rcases p with ⟨a, c⟩
    simp only [List.cons_append, List.lookup_cons]
    by_cases h : v == a
    · simp [h]
    · simp only [h]
      have hne : v ≠ a := by simpa using h
      simp only [List.map_cons, List.mem_cons] at hv
      exact ih (hv.resolve_left hne)

private theorem lookup_append_right_of_not_mem {V : Type*} [DecidableEq V]
    {l₁ l₂ : List (V × Bool)} {v : V} (hv : v ∉ l₁.map Prod.fst) :
    (l₁ ++ l₂).lookup v = l₂.lookup v := by
  induction l₁ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, c⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    have hbeq : (v == a) = false := beq_false_of_ne hv.1
    simp only [List.cons_append, List.lookup_cons, hbeq]
    exact ih hv.2

private theorem treeColorList_spec {V : Type*} [DecidableEq V] :
    ∀ (t : RootedTree V), t.vertices.Nodup → ∀ (b : Bool),
      let res := treeColorList t b
      let φ := listToColoring res.ret
      res.time = t.size ∧
      List.Perm (res.ret.map Prod.fst) t.vertices ∧
      φ t.root = b ∧
      ∀ u v, (u, v) ∈ t.edges → φ u ≠ φ v
  | .node u [], _, b => by
    refine ⟨by simp [treeColorList],
      by simp [treeColorList], ?_, ?_⟩
    · simp [treeColorList]
    · simp
  | .node u (child :: cs), hnd, b => by
    obtain ⟨hroot_not, hchild_nds, hpw⟩ := RootedTree.nodup_node_spec hnd
    have hndC : child.vertices.Nodup := hchild_nds child List.mem_cons_self
    have hndR : (RootedTree.node u cs).vertices.Nodup := by
      simp only [RootedTree.vertices_node, List.nodup_cons, List.mem_flatMap, not_exists,
        not_and] at hnd ⊢
      refine ⟨fun c' hc' => hnd.1 c' (List.mem_cons_of_mem _ hc'), ?_⟩
      rw [List.flatMap_cons, List.nodup_append] at hnd
      exact hnd.2.2.1
    have hdisj : ∀ v, v ∈ child.vertices → v ∉ (RootedTree.node u cs).vertices := by
      intro v hvC hvR
      rw [RootedTree.mem_vertices_node] at hvR
      rcases hvR with rfl | ⟨c', hc', hvc'⟩
      · exact hroot_not child List.mem_cons_self hvC
      · exact (List.pairwise_cons.mp hpw).1 c' hc' v hvC hvc'
    obtain ⟨htR, hpermR, hrootR, hcolR⟩ := treeColorList_spec (.node u cs) hndR b
    obtain ⟨htC, hpermC, hrootC, hcolC⟩ := treeColorList_spec child hndC (!b)
    set l₁ := (treeColorList (.node u cs) b).ret
    set l₂ := (treeColorList child (!b)).ret
    set φ := listToColoring (l₂ ++ l₁)
    have hmem₂ : ∀ v, v ∈ l₂.map Prod.fst ↔ v ∈ child.vertices := fun v => hpermC.mem_iff
    have hφ_on_C : ∀ v ∈ child.vertices, φ v = listToColoring l₂ v := fun v hv =>
      listToColoring_append_left ((hmem₂ v).mpr hv)
    have hφ_on_R : ∀ v ∈ (RootedTree.node u cs).vertices, φ v = listToColoring l₁ v :=
      fun v hv =>
      listToColoring_append_right (fun hv₂ => hdisj v ((hmem₂ v).mp hv₂) hv)
    have hstep_eq : treeColorList (.node u (child :: cs)) b = (do
        let l₁ ← treeColorList (.node u cs) b
        let l₂ ← treeColorList child (!b)
        return l₂ ++ l₁) := by rw [treeColorList]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hstep_eq, TimeM.time_bind, TimeM.time_pure, add_zero, htR, htC,
        RootedTree.size_node, List.map_cons, List.sum_cons]
      omega
    · simp only [hstep_eq, TimeM.ret_bind, TimeM.ret_pure, List.map_append]
      have hp1 : List.Perm (l₂.map Prod.fst ++ l₁.map Prod.fst)
          (child.vertices ++ (RootedTree.node u cs).vertices) := hpermC.append hpermR
      have hp2 : List.Perm (child.vertices ++ (RootedTree.node u cs).vertices)
          (RootedTree.node u (child :: cs)).vertices := by
        simp only [RootedTree.vertices_node, List.flatMap_cons]
        exact List.perm_middle
      exact hp1.trans hp2
    · simp only [hstep_eq, TimeM.ret_bind, TimeM.ret_pure]
      change φ u = b
      rw [hφ_on_R u (RootedTree.root_mem_vertices _)]
      exact hrootR
    · intro x y hxy
      simp only [hstep_eq, TimeM.ret_bind, TimeM.ret_pure]
      change φ x ≠ φ y
      rw [RootedTree.mem_edges_node] at hxy
      rcases hxy with ⟨c', hc', hpair⟩ | ⟨c', hc', hce⟩
      · have hx : x = u := (Prod.mk.inj hpair).1
        have hy : y = c'.root := (Prod.mk.inj hpair).2
        rw [hx, hy]
        rcases List.mem_cons.mp hc' with hc'_eq | hc'
        · rw [hc'_eq, hφ_on_R u (RootedTree.root_mem_vertices _),
            hφ_on_C child.root child.root_mem_vertices]
          have hr1 : listToColoring l₁ u = b := hrootR
          have hr2 : listToColoring l₂ child.root = !b := hrootC
          rw [hr1, hr2]
          cases b <;> simp
        · rw [hφ_on_R u (RootedTree.root_mem_vertices _),
            hφ_on_R c'.root (RootedTree.mem_vertices_node.mpr
              (.inr ⟨c', hc', c'.root_mem_vertices⟩))]
          exact hcolR u c'.root (RootedTree.mem_edges_node.mpr (.inl ⟨c', hc', rfl⟩))
      · rcases List.mem_cons.mp hc' with hc'_eq | hc'
        · rw [hc'_eq] at hce
          obtain ⟨hx, hy⟩ := RootedTree.mem_vertices_of_mem_edges hce
          rw [hφ_on_C x hx, hφ_on_C y hy]
          exact hcolC x y hce
        · obtain ⟨hx, hy⟩ := RootedTree.mem_vertices_of_mem_edges hce
          rw [hφ_on_R x (RootedTree.mem_vertices_node.mpr (.inr ⟨c', hc', hx⟩)),
            hφ_on_R y (RootedTree.mem_vertices_node.mpr (.inr ⟨c', hc', hy⟩))]
          exact hcolR x y (RootedTree.mem_edges_node.mpr (.inr ⟨c', hc', hce⟩))

/-- `O(n)` proper 2-coloring of a rooted tree on `Fin n` stored as an `Array Bool`. -/
def treeProperColoring {n : ℕ} (t : RootedTree (Fin n)) : TimeM ℕ (Fin n → Bool) := do
  let l ← treeColorList t false
  TimeM.tick n
  let arr := l.foldl (fun a p => a.setIfInBounds p.1.val p.2) (Array.replicate n false)
  return fun v => arr.getD v.val false

private theorem getD_setIfInBounds_of_lt {α : Type*} (a : Array α) (i k : ℕ) (v d : α)
    (hk : k < a.size) :
    (a.setIfInBounds i v).getD k d = if i = k then v else a.getD k d := by
  have hk' : k < (a.setIfInBounds i v).size := by simp [hk]
  simp only [Array.getD, hk', hk, ↓reduceDIte]
  change (a.setIfInBounds i v)[k]'hk' = if i = k then v else a[k]'hk
  rw [Array.getElem_setIfInBounds]

private theorem foldl_setIfInBounds_spec {n : ℕ} (l : List (Fin n × Bool))
    (hnd : (l.map Prod.fst).Nodup) :
    let arr := l.foldl (fun a p => a.setIfInBounds p.1.val p.2) (Array.replicate n false)
    arr.size = n ∧ ∀ v : Fin n, arr.getD v.val false = listToColoring l v := by
  have haux : ∀ (xs : List (Fin n × Bool)) (arr : Array Bool) (seen : List (Fin n × Bool)),
      arr.size = n →
      (seen.map Prod.fst ++ xs.map Prod.fst).Nodup →
      (∀ v : Fin n, arr.getD v.val false = listToColoring seen v) →
      let res := xs.foldl (fun a p => a.setIfInBounds p.1.val p.2) arr
      res.size = n ∧ ∀ v : Fin n, res.getD v.val false = listToColoring (seen ++ xs) v := by
    intro xs
    induction xs with
    | nil =>
      intro arr seen hsz _ hval
      simp only [List.foldl_nil, List.append_nil]
      exact ⟨hsz, hval⟩
    | cons p rest ih =>
      intro arr seen hsz hnd_all hval
      rcases p with ⟨u, b⟩
      simp only [List.foldl_cons]
      have hsz' : (arr.setIfInBounds u.val b).size = n := by simp [hsz]
      have hnot_seen : u ∉ seen.map Prod.fst := by
        have hdisj := (List.nodup_append.mp hnd_all).2.2
        exact fun hs => hdisj u hs u List.mem_cons_self rfl
      have hval' : ∀ v : Fin n,
          (arr.setIfInBounds u.val b).getD v.val false = listToColoring (seen ++ [(u, b)]) v := by
        intro v
        have hv_lt : v.val < arr.size := hsz ▸ v.isLt
        rw [getD_setIfInBounds_of_lt arr u.val v.val b false hv_lt]
        by_cases hvu : u.val = v.val
        · have heq : u = v := Fin.ext hvu
          subst heq
          simp only [↓reduceIte]
          rw [listToColoring_append_right hnot_seen, listToColoring_cons_self]
        · have hne : v ≠ u := fun h => hvu (congrArg Fin.val h).symm
          simp only [hvu, ↓reduceIte, hval v]
          by_cases hvseen : v ∈ seen.map Prod.fst
          · rw [listToColoring_append_left hvseen]
          · rw [listToColoring_append_right hvseen, listToColoring_cons_of_ne hne,
              listToColoring_nil]
            have hnil : listToColoring seen v = false := by
              rw [← List.append_nil seen, listToColoring_append_right hvseen, listToColoring_nil]
            exact hnil
      have happ : seen ++ (u, b) :: rest = (seen ++ [(u, b)]) ++ rest := by simp [List.append_assoc]
      have hnd' : ((seen ++ [(u, b)]).map Prod.fst ++ rest.map Prod.fst).Nodup := by
        simpa [List.map_append, List.append_assoc] using hnd_all
      rw [happ]
      exact ih (arr.setIfInBounds u.val b) (seen ++ [(u, b)]) hsz' hnd' hval'
  have := haux l (Array.replicate n false) [] (by simp) (by simpa using hnd)
    (fun v => by simp [Array.getD, v.isLt])
  simpa using this

/-- `treeProperColoring t` returns a proper 2-coloring of `T` in `2n` ticks. -/
theorem treeProperColoring_spec {n : ℕ} {t : RootedTree (Fin n)} {T : SimpleGraph (Fin n)}
    (ht : t.Represents T) :
    (treeProperColoring t).time = 2 * n ∧ IsProperTwoColoring T (treeProperColoring t).ret := by
  obtain ⟨htime, hperm, _, hcol⟩ := treeColorList_spec t ht.1 false
  have hnd_l : ((treeColorList t false).ret.map Prod.fst).Nodup := hperm.nodup_iff.mpr ht.1
  have hfold := foldl_setIfInBounds_spec (treeColorList t false).ret hnd_l
  have hsz : t.size = n := by simpa using ht.size_eq_card
  refine ⟨?_, ?_⟩
  · simp only [treeProperColoring, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      htime, hsz]
    omega
  · intro u v hadj
    simp only [treeProperColoring, TimeM.ret_bind, TimeM.ret_pure, hfold.2]
    rw [← ht.2.2] at hadj
    rcases hadj.2 with huv | hvu
    · exact hcol u v huv
    · exact (hcol v u hvu).symm

private noncomputable def bruteForceStep {n : ℕ} (w : Sym2 (Fin n) → ℝ) (χ : Fin n → Bool)
    (u : Fin n) (acc : WithBot ℝ) (v : Fin n) : TimeM ℕ (WithBot ℝ) := do
  TimeM.tick 1
  if u ≠ v ∧ χ u = χ v then
    return acc ⊔ (w s(u, v) : WithBot ℝ)
  else
    return acc

/-- `O(n²)` brute-force computation of `partDiam w χ` over all pairs `(u, v) ∈ Fin n × Fin n`. -/
noncomputable def bruteForcePartDiam {n : ℕ} (w : Sym2 (Fin n) → ℝ) (χ : Fin n → Bool) :
    TimeM ℕ (WithBot ℝ) :=
  (List.finRange n).foldlM (fun acc₁ u =>
    (List.finRange n).foldlM (bruteForceStep w χ u) acc₁) (⊥ : WithBot ℝ)

/-- Correctness and `n²` time bound of `bruteForcePartDiam`. -/
theorem bruteForcePartDiam_spec {n : ℕ} (w : Sym2 (Fin n) → ℝ) (χ : Fin n → Bool) :
    (bruteForcePartDiam w χ).time = n ^ 2 ∧ (bruteForcePartDiam w χ).ret = partDiam w χ := by
  have hinner : ∀ (u : Fin n) (acc₁ : WithBot ℝ),
      let r := (List.finRange n).foldlM (bruteForceStep w χ u) acc₁
      r.time = n ∧
      (∀ x : WithBot ℝ, r.ret ≤ x ↔
        acc₁ ≤ x ∧ ∀ v : Fin n, u ≠ v → χ u = χ v → (w s(u, v) : WithBot ℝ) ≤ x) := by
    intro u acc₁
    have haux : ∀ (xs : List (Fin n)) (a₀ : WithBot ℝ),
        let r := xs.foldlM (bruteForceStep w χ u) a₀
        r.time = xs.length ∧
        (∀ x : WithBot ℝ, r.ret ≤ x ↔
          a₀ ≤ x ∧ ∀ v ∈ xs, u ≠ v → χ u = χ v → (w s(u, v) : WithBot ℝ) ≤ x) := by
      intro xs
      induction xs with
      | nil =>
        intro a₀; simp
      | cons v rest ih =>
        intro a₀
        simp only [List.foldlM_cons, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
        have hst : (bruteForceStep w χ u a₀ v).time = 1 := by
          simp only [bruteForceStep, TimeM.time_bind, TimeM.time_tick]
          split_ifs <;> simp
        have hrec := ih (bruteForceStep w χ u a₀ v).ret
        refine ⟨by rw [hst, hrec.1]; omega, fun x => ?_⟩
        rw [hrec.2 x]
        simp only [bruteForceStep, TimeM.ret_bind]
        split_ifs with hcond
        · simp only [TimeM.ret_pure, sup_le_iff, List.mem_cons, forall_eq_or_imp]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun _ _ => h2, h3⟩,
            fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2 hcond.1 hcond.2⟩, h3⟩⟩
        · simp only [TimeM.ret_pure, List.mem_cons, forall_eq_or_imp]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hne hcol => False.elim (hcond ⟨hne, hcol⟩), h2⟩,
            fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    have h := haux (List.finRange n) acc₁
    refine ⟨by simpa using h.1, fun x => ?_⟩
    simpa [List.mem_finRange] using h.2 x
  have houter : ∀ (xs : List (Fin n)) (a₀ : WithBot ℝ),
      let r := xs.foldlM (fun acc₁ u =>
        (List.finRange n).foldlM (bruteForceStep w χ u) acc₁) a₀
      r.time = xs.length * n ∧
      (∀ x : WithBot ℝ, r.ret ≤ x ↔
        a₀ ≤ x ∧ ∀ u ∈ xs, ∀ v : Fin n, u ≠ v → χ u = χ v → (w s(u, v) : WithBot ℝ) ≤ x) := by
    intro xs
    induction xs with
    | nil => intro a₀; simp
    | cons u rest ih =>
      intro a₀
      simp only [List.foldlM_cons, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
      have hin := hinner u a₀
      have hrec := ih ((List.finRange n).foldlM (bruteForceStep w χ u) a₀).ret
      refine ⟨?_, fun x => ?_⟩
      · have h1 := hin.1; have h2 := hrec.1
        have hring : (rest.length + 1) * n = n + rest.length * n := by ring
        omega
      · rw [hrec.2 x, hin.2 x]
        simp only [List.mem_cons, forall_eq_or_imp, and_assoc]
  have h := houter (List.finRange n) ⊥
  refine ⟨?_, ?_⟩
  · simpa [bruteForcePartDiam, pow_two] using h.1
  · apply le_antisymm
    · dsimp only [bruteForcePartDiam]
      rw [h.2]
      refine ⟨bot_le, fun u _ v huv hcol => le_partDiam huv hcol⟩
    · rw [partDiam_le_iff]
      intro u v huv hcol
      exact ((h.2 (bruteForcePartDiam w χ).ret).mp le_rfl).2 u (List.mem_finRange u) v huv hcol

/-- Unwrap `WithTop (WithBot ℝ)` into `WithBot ℝ` (default `⊥` on `⊤`). -/
private def unwrapOptVal : WithTop (WithBot ℝ) → WithBot ℝ
  | ⊤ => ⊥
  | (x : WithBot ℝ) => x

/-- **Corollary 2.1 (`cor:explicit`) algorithm for Diameter Partitioning**: computes the exact
optimum diameter for EVERY cardinality `c ∈ {0, ..., n}` simultaneously in `O(n²)` time, together
with the DP trace enabling `O(n)` reconstruction for any chosen cardinality `c`. -/
noncomputable def diameterPartitionAllCard {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    TimeM ℕ (Array (WithBot ℝ) × DPResult (Fin (m + 1))) := do
  let t ← primMaxSpanningTree w
  let χ ← treeProperColoring t
  let dχ ← bruteForcePartDiam w χ
  let dp ← treeDP w t
  TimeM.tick (m + 2)
  let ans := Array.ofFn fun c : Fin (m + 2) =>
    dχ ⊔ unwrapOptVal (treeDPOpt dp c.val)
  return (ans, dp)

/-- **Corollary 2.1 (`cor:explicit`, correctness)**: for every cardinality `c ≤ m + 1`,
`diameterPartitionAllCard w` returns the exact optimum diameter `optDiam w c`. -/
theorem diameterPartitionAllCard_spec {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    let res := (diameterPartitionAllCard w).ret
    res.1.size = m + 2 ∧
    ∀ c ≤ m + 1,
      ((res.1.getD c ⊥ : WithBot ℝ) : WithTop (WithBot ℝ)) = optDiam w c := by
  have hprim := primMaxSpanningTree_spec w
  set t := (primMaxSpanningTree w).ret
  set T := t.toSimpleGraph
  have hcol := treeProperColoring_spec hprim.2.1
  have hdiam := bruteForcePartDiam_spec w (treeProperColoring t).ret
  simp only [diameterPartitionAllCard, TimeM.ret_bind, TimeM.ret_pure, Array.size_ofFn]
  refine ⟨trivial, fun c hc => ?_⟩
  have hlt : c < m + 2 := by omega
  have hget : (Array.ofFn fun c : Fin (m + 2) =>
      (bruteForcePartDiam w (treeProperColoring t).ret).ret ⊔
        unwrapOptVal (treeDPOpt (treeDP w t).ret c.val)).getD c ⊥ =
      (bruteForcePartDiam w (treeProperColoring t).ret).ret ⊔
        unwrapOptVal (treeDPOpt (treeDP w t).ret c) := by
    simp only [Array.getD, Array.size_ofFn, hlt, ↓reduceDIte]
    change (Array.ofFn _)[c]'_ = _
    simp
  rw [hget, hdiam.2, treeDPOpt_eq_optTreeBottleneck hprim.2.1 w c,
    optDiam_eq_max_diam_chi_optTreeBottleneck hprim.2.2 hcol.2 c]
  obtain ⟨φ, hφ, heq⟩ := exists_eq_optTreeBottleneck T w (by simpa using hc)
  rw [← heq]
  simp only [unwrapOptVal, WithTop.coe_sup]

/-- **Corollary 2.1 (`cor:explicit`, `O(n²)` time bound)**: `diameterPartitionAllCard w` runs in
at most `10 * n² + 6 * n + 1` time for `n = m + 1`. -/
theorem diameterPartitionAllCard_time_le {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    (diameterPartitionAllCard w).time ≤ 10 * (m + 1) ^ 2 + 6 * (m + 1) + 1 := by
  have hprim := primMaxSpanningTree_spec w
  have hprim_t := primMaxSpanningTree_time_le w
  set t := (primMaxSpanningTree w).ret
  have hsz : t.size = m + 1 := by simpa using hprim.2.1.size_eq_card
  have hcol_t := (treeProperColoring_spec hprim.2.1).1
  have hdiam_t := (bruteForcePartDiam_spec w (treeProperColoring t).ret).1
  have hdp_t := treeDP_time_le hprim.2.1.1 w
  rw [hsz] at hdp_t
  have hch_le : 12 * Nat.choose (m + 1) 2 ≤ 6 * (m + 1) ^ 2 := by
    rw [Nat.choose_two_right]
    have h2 : 2 ∣ (m + 1) * ((m + 1) - 1) := Nat.even_mul_pred_self (m + 1) |>.two_dvd
    obtain ⟨k, hk⟩ := h2
    have hle : (m + 1) * ((m + 1) - 1) ≤ (m + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left (m + 1) (Nat.sub_le _ _)
    omega
  have htime_eq : (diameterPartitionAllCard w).time =
      (primMaxSpanningTree w).time + (treeProperColoring t).time +
        (bruteForcePartDiam w (treeProperColoring t).ret).time +
        (treeDP w t).time + (m + 2) := by
    simp only [diameterPartitionAllCard, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero, t]
    omega
  rw [htime_eq]
  omega

/-- **Corollary 2.1 (`cor:explicit`) `O(n)` partition reconstruction**: recovers an optimal
partition labeling for any chosen cardinality `c` from the DP result of `diameterPartitionAllCard`.
-/
noncomputable def diameterPartitionReconstruct {m : ℕ} (dp : DPResult (Fin (m + 1))) (c : ℕ) :
    TimeM ℕ (List (Fin (m + 1) × Bool)) :=
  reconstructLabeling dp c

/-- **Corollary 2.1 (`cor:explicit`, reconstruction correctness)**: for any `c ≤ m + 1`,
`diameterPartitionReconstruct` outputs a labeling of cardinality `c` achieving `optDiam w c`. -/
theorem diameterPartitionReconstruct_spec {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ)
    {c : ℕ} (hc : c ≤ m + 1) :
    let dp := (diameterPartitionAllCard w).ret.2
    let l := (diameterPartitionReconstruct dp c).ret
    let φ := listToColoring l
    HasZeroCard φ c ∧ (partDiam w φ : WithTop (WithBot ℝ)) = optDiam w c := by
  have hprim := primMaxSpanningTree_spec w
  set t := (primMaxSpanningTree w).ret
  set T := t.toSimpleGraph
  have hcol := treeProperColoring_spec hprim.2.1
  have hrec := reconstructLabeling_spec hprim.2.1 w (by simpa using hc)
  simp only [diameterPartitionAllCard, diameterPartitionReconstruct, TimeM.ret_bind, TimeM.ret_pure]
  refine ⟨hrec.2.1, ?_⟩
  rw [partDiam_eq_max_diam_chi_treeMonoMax hprim.2.2 hcol.2,
    optDiam_eq_max_diam_chi_optTreeBottleneck hprim.2.2 hcol.2]
  change (partDiam w (treeProperColoring t).ret : WithTop (WithBot ℝ)) ⊔
      (treeMonoMax T w _ : WithTop (WithBot ℝ)) = _
  rw [hrec.2.2]

/-- **Corollary 2.1 (`cor:explicit`, `O(n)` reconstruction time)**: `diameterPartitionReconstruct`
runs in exactly `2 * (m + 1)` time. -/
theorem diameterPartitionReconstruct_time_le {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) (c : ℕ) :
    (diameterPartitionReconstruct (diameterPartitionAllCard w).ret.2 c).time = 2 * (m + 1) := by
  have hprim := primMaxSpanningTree_spec w
  have hsz : (primMaxSpanningTree w).ret.size = m + 1 := by simpa using hprim.2.1.size_eq_card
  simp only [diameterPartitionAllCard, diameterPartitionReconstruct, TimeM.ret_bind, TimeM.ret_pure]
  rw [reconstructLabeling_time_le hprim.2.1.1 w c, hsz]

/-- **Corollary 2.1 (`cor:explicit`) algorithm for 2-MDCC**: computes the exact maximum dispersion
optimum for EVERY cardinality `c ∈ {0, ..., n}` simultaneously in `O(n²)` time via weight negation,
together with the DP trace for `O(n)` partition reconstruction. -/
noncomputable def mdccAllCard {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    TimeM ℕ (Array (WithTop ℝ) × DPResult (Fin (m + 1))) := do
  let (ans, dp) ← diameterPartitionAllCard (fun e => -w e)
  TimeM.tick (m + 2)
  return (ans.map negWithBot, dp)

/-- **Corollary 2.1 (`cor:explicit`, 2-MDCC correctness)**: for every cardinality `c ≤ m + 1`,
`mdccAllCard w` returns the exact 2-MDCC optimum `optDisp w c`. -/
theorem mdccAllCard_spec {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    let res := (mdccAllCard w).ret
    res.1.size = m + 2 ∧
    ∀ c ≤ m + 1,
      ((res.1.getD c ⊤ : WithTop ℝ) : WithBot (WithTop ℝ)) = optDisp w c := by
  have hspec := diameterPartitionAllCard_spec (fun e => -w e)
  simp only [mdccAllCard, TimeM.ret_bind, TimeM.ret_pure, Array.size_map, hspec.1]
  refine ⟨trivial, fun c hc => ?_⟩
  have hlt : c < (diameterPartitionAllCard (fun e => -w e)).ret.1.size := by
    rw [hspec.1]; omega
  have hmap : ((diameterPartitionAllCard (fun e => -w e)).ret.1.map negWithBot).getD c ⊤ =
      negWithBot ((diameterPartitionAllCard (fun e => -w e)).ret.1.getD c ⊥) := by
    simp only [Array.getD, Array.size_map, hlt, ↓reduceDIte]
    change (((diameterPartitionAllCard (fun e => -w e)).ret.1.map negWithBot)[c]'_) =
      negWithBot ((diameterPartitionAllCard (fun e => -w e)).ret.1[c]'hlt)
    rw [Array.getElem_map]
  rw [hmap, optDisp_eq_negWithTopWithBot_optDiam_neg, ← hspec.2 c hc]
  rfl

/-- **Corollary 2.1 (`cor:explicit`, 2-MDCC `O(n²)` time bound)**: `mdccAllCard w` runs in
at most `10 * n² + 7 * n + 2` time for `n = m + 1`. -/
theorem mdccAllCard_time_le {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) :
    (mdccAllCard w).time ≤ 10 * (m + 1) ^ 2 + 7 * (m + 1) + 2 := by
  have h := diameterPartitionAllCard_time_le (fun e => -w e)
  simp only [mdccAllCard, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  omega

/-- **Corollary 2.1 (`cor:explicit`, 2-MDCC reconstruction correctness)**: reconstructing a
partition
in `2 * (m + 1)` steps from `(mdccAllCard w).ret.2` achieves exact `optDisp w c`. -/
theorem mdccReconstruct_spec {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) {c : ℕ} (hc : c ≤ m + 1) :
    let dp := (mdccAllCard w).ret.2
    let l := (diameterPartitionReconstruct dp c).ret
    let φ := listToColoring l
    HasZeroCard φ c ∧ (partDisp w φ : WithBot (WithTop ℝ)) = optDisp w c := by
  have hrec := diameterPartitionReconstruct_spec (fun e => -w e) hc
  simp only [mdccAllCard, TimeM.ret_bind, TimeM.ret_pure]
  refine ⟨hrec.1, ?_⟩
  rw [partDisp_eq_negWithBot_partDiam_neg, optDisp_eq_negWithTopWithBot_optDiam_neg, ← hrec.2]
  rfl

/-- **Corollary 2.1 (`cor:explicit`, 2-MDCC `O(n)` reconstruction time)**: reconstruction takes
exactly `2 * (m + 1)` steps. -/
theorem mdccReconstruct_time_le {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) (c : ℕ) :
    (diameterPartitionReconstruct (mdccAllCard w).ret.2 c).time = 2 * (m + 1) := by
  simpa [mdccAllCard, TimeM.ret_bind, TimeM.ret_pure] using
    diameterPartitionReconstruct_time_le (fun e => -w e) c

end CorollaryExplicit

end Papers.arxiv_2605_03431

