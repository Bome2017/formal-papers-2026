module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaito Harada, Taisuke Izumi, "A Simple
   Algorithm for the Directed Multiple Source Replacement Paths Problem", arXiv:2608.16615,
   https://arxiv.org/abs/2608.16615. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16615.DigraphPaths
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Computable Breadth-First Search, Shortest-Path Trees, and MSRP States

This module implements a computable layer-by-layer breadth-first search (`bfs`) on
`AdjDigraph n`, proves its exact distance correctness and `O(n + m)` step bound, constructs
the canonical BFS shortest-path tree `T_s` and shortest paths `π(s, t)`, and enumerates all
MSRP states `(t, e)` together with the `n × n` state lookup table described in
Harada and Izumi (`arXiv:2608.16615`, Sections 2–3).

## Main definitions

- `Papers.arxiv_2608_16615.BfsState`: state of the layer-by-layer BFS (distances, parent
  pointers, active frontier, and exact elementary step counter).
- `Papers.arxiv_2608_16615.bfs`: computable BFS from a source `s : Fin n`.
- `Papers.arxiv_2608_16615.bfsTreeWalk`: canonical shortest `s`--`t` path `π(s, t)` determined
  by the BFS parent pointers.
- `Papers.arxiv_2608_16615.treeHeads`: computable list of non-root vertices `y` along `π(s, t)`
  (each uniquely identifying the tree edge `(par y, y)` on `π(s, t)`).
- `Papers.arxiv_2608_16615.allStates`, `Papers.arxiv_2608_16615.stateTable`: computable state
  enumeration and `n × n` lookup table.

## Main results

- `Papers.arxiv_2608_16615.bfs_dist_eq_some_iff`: `(bfs G s).dist v = some k` iff
  `dist G.toDigraph s v = k`.
- `Papers.arxiv_2608_16615.bfs_steps_le`: `(bfs G s).steps ≤ 2 * n + G.numEdges`.
- `Papers.arxiv_2608_16615.mem_bfsTreeWalk_edges_iff`: characterizes arcs on `π(s, t)` via
  `treeHeads`.
- `Papers.arxiv_2608_16615.card_treeHeads_dist_interval_le`: bounds the number of states
  `(t, e)` with head-to-terminal distance in `[a, b)` by `b - a`.
-/

public section

namespace Papers.arxiv_2608_16615

section BFS

variable {n : ℕ}

/-- State of layer-by-layer breadth-first search on `Fin n`. -/
structure BfsState (n : ℕ) where
  /-- Discovered shortest-path distances (`none` if unvisited). -/
  dist : Fin n → Option ℕ
  /-- BFS tree parent pointers (`none` for root and unvisited vertices). -/
  parent : Fin n → Option (Fin n)
  /-- Active frontier of vertices at the current layer. -/
  frontier : List (Fin n)
  /-- Elementary operations performed (array init + frontier pops + outgoing arc inspections). -/
  steps : ℕ

/-- Accumulator while expanding one BFS frontier layer. -/
structure BfsLayerAcc (n : ℕ) where
  /-- Current distance map. -/
  dist : Fin n → Option ℕ
  /-- Current parent map. -/
  parent : Fin n → Option (Fin n)
  /-- Newly discovered vertices for the next frontier. -/
  nextFrontier : List (Fin n)
  /-- Running elementary operation count. -/
  steps : ℕ

/-- Scan outgoing neighbors `ns` of a frontier vertex `u` at layer `d`, discovering unvisited
neighbors at distance `d + 1` with parent `u`. -/
def bfsRelaxNeighbors (d : ℕ) (u : Fin n) : List (Fin n) → BfsLayerAcc n → BfsLayerAcc n
  | [], acc => acc
  | v :: ns, acc =>
    let acc' : BfsLayerAcc n :=
      match acc.dist v with
      | none =>
        { dist := Function.update acc.dist v (some (d + 1))
          parent := Function.update acc.parent v (some u)
          nextFrontier := v :: acc.nextFrontier
          steps := acc.steps + 1 }
      | some _ =>
        { acc with steps := acc.steps + 1 }
    bfsRelaxNeighbors d u ns acc'

/-- Expand an entire BFS frontier at layer `d`. -/
def bfsExpandFrontier (G : AdjDigraph n) (d : ℕ) :
    List (Fin n) → BfsLayerAcc n → BfsLayerAcc n
  | [], acc => acc
  | u :: us, acc =>
    let acc₁ := { acc with steps := acc.steps + 1 }
    let acc₂ := bfsRelaxNeighbors d u (G.outAdj u) acc₁
    bfsExpandFrontier G d us acc₂

/-- Main BFS loop running for `fuel` layers starting at layer `d`. -/
def bfsLoop (G : AdjDigraph n) : ℕ → ℕ → BfsState n → BfsState n
  | 0, _, st => st
  | fuel + 1, d, st =>
    if st.frontier.isEmpty then
      st
    else
      let acc := bfsExpandFrontier G d st.frontier ⟨st.dist, st.parent, [], st.steps⟩
      bfsLoop G fuel (d + 1) ⟨acc.dist, acc.parent, acc.nextFrontier, acc.steps⟩

/-- Computable breadth-first search from source `s` in `G`. -/
def bfs (G : AdjDigraph n) (s : Fin n) : BfsState n :=
  bfsLoop G n 0
    { dist := fun v => if v = s then some 0 else none
      parent := fun _ => none
      frontier := [s]
      steps := n }

/-! ### Layer-by-layer BFS invariant and correctness proofs -/

/-- Invariant maintained during the inner neighbor scan of a single BFS layer `d`. -/
private structure LayerAccInv (G : AdjDigraph n) (s : Fin n) (d : ℕ)
    (acc : BfsLayerAcc n) : Prop where
  dist_old : ∀ v k, k ≤ d → (acc.dist v = some k ↔ dist G.toDigraph s v = (k : ℕ∞))
  dist_le_succ : ∀ v k, acc.dist v = some k → k ≤ d + 1
  dist_succ_mem : ∀ v, acc.dist v = some (d + 1) ↔ v ∈ acc.nextFrontier
  next_dist : ∀ v ∈ acc.nextFrontier, dist G.toDigraph s v = ((d + 1 : ℕ) : ℕ∞)
  next_nodup : acc.nextFrontier.Nodup
  parent_root : acc.parent s = none
  parent_spec : ∀ v k, acc.dist v = some (k + 1) →
    ∃ u, acc.parent v = some u ∧ G.toDigraph.Adj u v ∧ acc.dist u = some k

private theorem LayerAccInv.inc_steps {G : AdjDigraph n} {s : Fin n} {d : ℕ}
    {acc : BfsLayerAcc n} (hinv : LayerAccInv G s d acc) :
    LayerAccInv G s d { acc with steps := acc.steps + 1 } :=
  ⟨hinv.dist_old, hinv.dist_le_succ, hinv.dist_succ_mem, hinv.next_dist,
    hinv.next_nodup, hinv.parent_root, hinv.parent_spec⟩

private theorem bfsRelaxNeighbors_steps (d : ℕ) (u : Fin n) (ns : List (Fin n))
    (acc : BfsLayerAcc n) :
    (bfsRelaxNeighbors d u ns acc).steps = acc.steps + ns.length := by
  induction ns generalizing acc with
  | nil => simp [bfsRelaxNeighbors]
  | cons v ns ih =>
    simp only [bfsRelaxNeighbors, List.length_cons]
    cases acc.dist v with
    | none => simp only [ih]; omega
    | some _ => simp only [ih]; omega

private theorem bfsRelaxNeighbors_preserves (G : AdjDigraph n) (s : Fin n) (d : ℕ)
    (u : Fin n) (hu_dist : dist G.toDigraph s u = (d : ℕ∞))
    (ns : List (Fin n)) (hns : ∀ v ∈ ns, G.toDigraph.Adj u v)
    (acc : BfsLayerAcc n) (hinv : LayerAccInv G s d acc) :
    LayerAccInv G s d (bfsRelaxNeighbors d u ns acc) ∧
    (∀ v k, acc.dist v = some k → (bfsRelaxNeighbors d u ns acc).dist v = some k) ∧
    (∀ v ∈ ns, (bfsRelaxNeighbors d u ns acc).dist v ≠ none) := by
  induction ns generalizing acc with
  | nil =>
    exact ⟨hinv, fun _ _ h => h, fun _ h => by simp at h⟩
  | cons v ns ih =>
    have huv : G.toDigraph.Adj u v := hns v List.mem_cons_self
    have hns' : ∀ w ∈ ns, G.toDigraph.Adj u w := fun w hw => hns w (List.mem_cons_of_mem _ hw)
    have hu_acc : acc.dist u = some d := (hinv.dist_old u d le_rfl).mpr hu_dist
    simp only [bfsRelaxNeighbors]
    cases hdv : acc.dist v with
    | some kv =>
      obtain ⟨hinv2, hmono, hvis⟩ := ih hns' _ hinv.inc_steps
      refine ⟨hinv2, hmono, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with hwv | hw'
      · rw [hwv, hmono v kv hdv]; simp
      · exact hvis w hw'
    | none =>
      have hv_dist : dist G.toDigraph s v = ((d + 1 : ℕ) : ℕ∞) := by
        have hle : dist G.toDigraph s v ≤ ((d + 1 : ℕ) : ℕ∞) := by
          calc
            dist G.toDigraph s v ≤ dist G.toDigraph s u + dist G.toDigraph u v :=
              dist_triangle G.toDigraph s u v
            _ ≤ (d : ℕ∞) + 1 := add_le_add hu_dist.le (dist_le_one_of_adj huv)
            _ = ((d + 1 : ℕ) : ℕ∞) := by simp
        cases hEq : dist G.toDigraph s v using ENat.recTopCoe with
        | top => rw [hEq] at hle; exact absurd (top_unique hle) (ENat.natCast_ne_top _)
        | coe dv =>
          rw [hEq] at hle
          have hdv_le : dv ≤ d + 1 := Nat.cast_le.mp hle
          by_cases hlt : dv ≤ d
          · have hsome := (hinv.dist_old v dv hlt).mpr hEq
            rw [hdv] at hsome
            exact absurd hsome (by simp)
          · have : dv = d + 1 := by omega
            subst this
            rfl
      have hv_ne_s : v ≠ s := by
        intro hEq
        subst hEq
        rw [dist_self] at hv_dist
        have : (0 : ℕ) = d + 1 := Nat.cast_injective hv_dist
        omega
      have hv_notMem : v ∉ acc.nextFrontier := by
        intro hmem
        have hsome := (hinv.dist_succ_mem v).mpr hmem
        rw [hdv] at hsome
        simp at hsome
      let acc' : BfsLayerAcc n :=
        { dist := Function.update acc.dist v (some (d + 1))
          parent := Function.update acc.parent v (some u)
          nextFrontier := v :: acc.nextFrontier
          steps := acc.steps + 1 }
      have hinv1 : LayerAccInv G s d acc' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro w k hk
          by_cases hw : w = v
          · subst hw
            simp only [acc', Function.update_self, Option.some.injEq]
            constructor
            · intro hEq; omega
            · intro hEq; rw [hv_dist, Nat.cast_inj] at hEq; omega
          · simpa [acc', Function.update_of_ne hw] using hinv.dist_old w k hk
        · intro w k hk
          by_cases hw : w = v
          · subst hw
            simp only [acc', Function.update_self, Option.some.injEq] at hk
            omega
          · simp only [acc', Function.update_of_ne hw] at hk
            exact hinv.dist_le_succ w k hk
        · intro w
          by_cases hw : w = v
          · subst hw
            simp [acc']
          · simp [acc', hw, hinv.dist_succ_mem w]
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hv_dist
          · exact hinv.next_dist w hw'
        · exact List.nodup_cons.mpr ⟨hv_notMem, hinv.next_nodup⟩
        · simp [acc', Function.update_of_ne hv_ne_s.symm, hinv.parent_root]
        · intro w k hk
          by_cases hw : w = v
          · simp only [acc', hw, Function.update_self, Option.some.injEq] at hk
            have hk_eq : k = d := by omega
            subst hk_eq
            have hu_ne_v : u ≠ v := by
              intro hEq; subst hEq; rw [hu_acc] at hdv; simp at hdv
            refine ⟨u, ?_, hw ▸ huv, ?_⟩
            · simp [acc', hw]
            · simp [acc', Function.update_of_ne hu_ne_v, hu_acc]
          · simp only [acc', Function.update_of_ne hw] at hk
            obtain ⟨p, hp, hpw, hpd⟩ := hinv.parent_spec w k hk
            have hp_ne_v : p ≠ v := by
              intro hEq; subst hEq; rw [hpd] at hdv; simp at hdv
            exact ⟨p, by simp [acc', Function.update_of_ne hw, hp], hpw,
              by simp [acc', Function.update_of_ne hp_ne_v, hpd]⟩
      obtain ⟨hinv2, hmono, hvis⟩ := ih hns' acc' hinv1
      refine ⟨hinv2, ?_, ?_⟩
      · intro w k hk
        have hw : w ≠ v := by
          intro hEq; subst hEq; rw [hk] at hdv; simp at hdv
        exact hmono w k (by simp [acc', Function.update_of_ne hw, hk])
      · intro w hw
        rcases List.mem_cons.mp hw with hwv | hw'
        · rw [hwv, hmono v (d + 1) (by simp [acc'])]; simp
        · exact hvis w hw'

private theorem bfsExpandFrontier_steps (G : AdjDigraph n) (d : ℕ) (us : List (Fin n))
    (acc : BfsLayerAcc n) :
    (bfsExpandFrontier G d us acc).steps =
      acc.steps + (us.map fun u => 1 + (G.outAdj u).length).sum := by
  induction us generalizing acc with
  | nil => simp [bfsExpandFrontier]
  | cons u us ih =>
    simp only [bfsExpandFrontier, List.map_cons, List.sum_cons]
    rw [ih, bfsRelaxNeighbors_steps]
    dsimp only
    omega

private theorem bfsExpandFrontier_preserves (G : AdjDigraph n) (s : Fin n) (d : ℕ)
    (us : List (Fin n)) (hus : ∀ u ∈ us, dist G.toDigraph s u = (d : ℕ∞))
    (acc : BfsLayerAcc n) (hinv : LayerAccInv G s d acc) :
    LayerAccInv G s d (bfsExpandFrontier G d us acc) ∧
    (∀ v k, acc.dist v = some k → (bfsExpandFrontier G d us acc).dist v = some k) ∧
    (∀ u ∈ us, ∀ v ∈ G.outAdj u, (bfsExpandFrontier G d us acc).dist v ≠ none) := by
  induction us generalizing acc with
  | nil =>
    exact ⟨hinv, fun _ _ h => h, fun _ h => by simp at h⟩
  | cons u us ih =>
    have hu : dist G.toDigraph s u = (d : ℕ∞) := hus u List.mem_cons_self
    have hus' : ∀ u' ∈ us, dist G.toDigraph s u' = (d : ℕ∞) :=
      fun u' hu' => hus u' (List.mem_cons_of_mem _ hu')
    simp only [bfsExpandFrontier]
    obtain ⟨hinv1, hmono1, hvis1⟩ :=
      bfsRelaxNeighbors_preserves G s d u hu (G.outAdj u) (fun _ hv => hv)
        { acc with steps := acc.steps + 1 } hinv.inc_steps
    obtain ⟨hinv2, hmono2, hvis2⟩ := ih hus' _ hinv1
    refine ⟨hinv2, fun v k hk => hmono2 v k (hmono1 v k hk), fun u' hu' v hv => ?_⟩
    rcases List.mem_cons.mp hu' with huu | hu''
    · subst huu
      cases h1 : (bfsRelaxNeighbors d u' (G.outAdj u')
          { acc with steps := acc.steps + 1 }).dist v with
      | none => exact absurd h1 (hvis1 v hv)
      | some kv => rw [hmono2 v kv h1]; simp
    · exact hvis2 u' hu'' v hv

/-- Outer loop invariant of `bfsLoop` at layer `d`. -/
private structure BfsInv (G : AdjDigraph n) (s : Fin n) (d : ℕ) (st : BfsState n) : Prop where
  dist_spec : ∀ v k, st.dist v = some k ↔ k ≤ d ∧ dist G.toDigraph s v = (k : ℕ∞)
  frontier_nodup : st.frontier.Nodup
  frontier_spec : ∀ v, v ∈ st.frontier ↔ dist G.toDigraph s v = (d : ℕ∞)
  parent_root : st.parent s = none
  parent_spec : ∀ v k, st.dist v = some (k + 1) →
    ∃ u, st.parent v = some u ∧ G.toDigraph.Adj u v ∧ st.dist u = some k
  steps_bound : st.steps ≤
    n + ∑ u : Fin n, if ∃ k < d, dist G.toDigraph s u = (k : ℕ∞) then
      1 + (G.outAdj u).length else 0

private theorem bfsLoop_preserves (G : AdjDigraph n) (s : Fin n) (fuel d : ℕ)
    (st : BfsState n) (hinv : BfsInv G s d st) :
    BfsInv G s (d + fuel) (bfsLoop G fuel d st) := by
  induction fuel generalizing d st with
  | zero => simpa [bfsLoop] using hinv
  | succ fuel ih =>
    simp only [bfsLoop]
    by_cases hemp : st.frontier.isEmpty
    · simp only [hemp, ↓reduceIte]
      have hnil : st.frontier = [] := List.isEmpty_iff.mp hemp
      have hno_ge : ∀ v k, d ≤ k → dist G.toDigraph s v ≠ (k : ℕ∞) := by
        intro v k hdk hdist
        obtain ⟨p, hp_len⟩ := exists_walk_of_dist_eq hdist
        obtain ⟨r, p₁, p₂, hlen, hp₂_len, _, _⟩ :=
          p.split_at_suffix_length (d := k - d) (by omega)
        obtain ⟨h1, _⟩ := dist_split_of_shortest hdist (p₁ := p₁) (p₂ := p₂) (by omega)
        have hr_dist : dist G.toDigraph s r = (d : ℕ∞) := by
          rw [h1, show p₁.length = d by omega]
        have hr_mem : r ∈ st.frontier := (hinv.frontier_spec r).mpr hr_dist
        rw [hnil] at hr_mem
        simp at hr_mem
      refine ⟨?_, hinv.frontier_nodup, ?_, hinv.parent_root, hinv.parent_spec, ?_⟩
      · intro v k
        rw [hinv.dist_spec v k]
        constructor
        · rintro ⟨hk, hd⟩; exact ⟨by omega, hd⟩
        · rintro ⟨_, hd⟩
          by_contra hnot
          have hdk : d ≤ k := by
            by_contra hlt
            exact hnot ⟨by omega, hd⟩
          exact hno_ge v k hdk hd
      · intro v
        rw [hnil]
        simp only [List.not_mem_nil, false_iff]
        exact hno_ge v (d + (fuel + 1)) (by omega)
      · refine hinv.steps_bound.trans (Nat.add_le_add_left ?_ n)
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · rcases h1 with ⟨k, hk, hdu⟩
          exact absurd ⟨k, by omega, hdu⟩ h2
        · exact Nat.zero_le _
        · exact le_rfl
    · simp only [hemp]
      let acc₀ : BfsLayerAcc n := ⟨st.dist, st.parent, [], st.steps⟩
      have hacc₀ : LayerAccInv G s d acc₀ := by
        refine ⟨?_, ?_, ?_, ?_, List.nodup_nil, hinv.parent_root, hinv.parent_spec⟩
        · intro v k hk
          rw [hinv.dist_spec v k]
          exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
        · intro v k hk
          have := ((hinv.dist_spec v k).mp hk).1
          omega
        · intro v
          simp only [acc₀, List.not_mem_nil, iff_false]
          intro hEq
          have := ((hinv.dist_spec v (d + 1)).mp hEq).1
          omega
        · intro v hv; simp [acc₀] at hv
      obtain ⟨hinv1, _, hvis1⟩ := bfsExpandFrontier_preserves G s d st.frontier
        (fun u hu => (hinv.frontier_spec u).mp hu) acc₀ hacc₀
      let acc := bfsExpandFrontier G d st.frontier acc₀
      have hsucc_dist : ∀ v, v ∈ acc.nextFrontier ↔ dist G.toDigraph s v = ((d + 1 : ℕ) : ℕ∞) := by
        intro v
        constructor
        · exact hinv1.next_dist v
        · intro hdv
          obtain ⟨p, hp_len⟩ := exists_walk_of_dist_eq hdv
          obtain ⟨u, p₁, huv, hlen, _⟩ := p.split_last (by omega)
          have hlen' : p₁.length + (Walk.cons huv .nil).length = d + 1 := by
            simp only [Walk.length_cons, Walk.length_nil]; omega
          obtain ⟨hu_dist, _⟩ := dist_split_of_shortest hdv hlen'
          have hu_d : dist G.toDigraph s u = (d : ℕ∞) := by
            rw [hu_dist, show p₁.length = d by omega]
          have hu_mem : u ∈ st.frontier := (hinv.frontier_spec u).mpr hu_d
          have hv_ne : acc.dist v ≠ none := hvis1 u hu_mem v huv
          cases hkv : acc.dist v with
          | none => exact absurd hkv hv_ne
          | some kv =>
            have hkv_le : kv ≤ d + 1 := hinv1.dist_le_succ v kv hkv
            by_cases hle : kv ≤ d
            · have hEq := (hinv1.dist_old v kv hle).mp hkv
              rw [hdv, Nat.cast_inj] at hEq
              omega
            · have hkv_eq : kv = d + 1 := by omega
              subst hkv_eq
              exact (hinv1.dist_succ_mem v).mp hkv
      have hsteps : acc.steps ≤
          n + ∑ u : Fin n, if ∃ k < d + 1, dist G.toDigraph s u = (k : ℕ∞) then
            1 + (G.outAdj u).length else 0 := by
        have hstep_eq : acc.steps =
            st.steps + (st.frontier.map fun u => 1 + (G.outAdj u).length).sum :=
          bfsExpandFrontier_steps G d st.frontier acc₀
        have hfront_sum :
            (st.frontier.map fun u => 1 + (G.outAdj u).length).sum =
              ∑ u : Fin n, if dist G.toDigraph s u = (d : ℕ∞) then
                1 + (G.outAdj u).length else 0 := by
          classical
          have htoFinset :
              (st.frontier.map fun u => 1 + (G.outAdj u).length).sum =
                ∑ u ∈ st.frontier.toFinset, (1 + (G.outAdj u).length) := by
            rw [List.sum_toFinset _ hinv.frontier_nodup]
          rw [htoFinset]
          have hfilt : st.frontier.toFinset =
              Finset.univ.filter fun u : Fin n => dist G.toDigraph s u = (d : ℕ∞) := by
            ext u
            simp [hinv.frontier_spec]
          rw [hfilt, Finset.sum_filter]
        have hsplit :
            (∑ u : Fin n, if ∃ k < d, dist G.toDigraph s u = (k : ℕ∞) then
              1 + (G.outAdj u).length else 0) +
            (∑ u : Fin n, if dist G.toDigraph s u = (d : ℕ∞) then
              1 + (G.outAdj u).length else 0) =
            ∑ u : Fin n, if ∃ k < d + 1, dist G.toDigraph s u = (k : ℕ∞) then
              1 + (G.outAdj u).length else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h1 : ∃ k < d, dist G.toDigraph s u = (k : ℕ∞)
          · have h2 : dist G.toDigraph s u ≠ (d : ℕ∞) := by
              rcases h1 with ⟨k, hk, hdu⟩
              intro hEq; rw [hEq, Nat.cast_inj] at hdu; omega
            have h3 : ∃ k < d + 1, dist G.toDigraph s u = (k : ℕ∞) := by
              rcases h1 with ⟨k, hk, hdu⟩; exact ⟨k, by omega, hdu⟩
            rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, Nat.add_zero]
          · by_cases h2 : dist G.toDigraph s u = (d : ℕ∞)
            · have h3 : ∃ k < d + 1, dist G.toDigraph s u = (k : ℕ∞) := ⟨d, Nat.lt_succ_self d, h2⟩
              rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, Nat.zero_add]
            · have h3 : ¬ ∃ k < d + 1, dist G.toDigraph s u = (k : ℕ∞) := by
                rintro ⟨k, hk, hdu⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
                · exact h1 ⟨k, hlt, hdu⟩
                · exact h2 hdu
              rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, Nat.add_zero]
        rw [hstep_eq, hfront_sum]
        have := hinv.steps_bound
        omega
      have hst' : BfsInv G s (d + 1) ⟨acc.dist, acc.parent, acc.nextFrontier, acc.steps⟩ := by
        refine ⟨?_, hinv1.next_nodup, hsucc_dist, hinv1.parent_root, hinv1.parent_spec, hsteps⟩
        intro v k
        constructor
        · intro hk
          have hkle : k ≤ d + 1 := hinv1.dist_le_succ v k hk
          rcases Nat.le_iff_lt_or_eq.mp hkle with hlt | rfl
          · exact ⟨hkle, (hinv1.dist_old v k (by omega)).mp hk⟩
          · exact ⟨le_rfl, (hsucc_dist v).mp ((hinv1.dist_succ_mem v).mp hk)⟩
        · rintro ⟨hkle, hdv⟩
          rcases Nat.le_iff_lt_or_eq.mp hkle with hlt | rfl
          · exact (hinv1.dist_old v k (by omega)).mpr hdv
          · exact (hinv1.dist_succ_mem v).mpr ((hsucc_dist v).mpr hdv)
      have hres := ih (d + 1) _ hst'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private theorem bfs_inv (G : AdjDigraph n) (s : Fin n) : BfsInv G s n (bfs G s) := by
  have hinit : BfsInv G s 0
      { dist := fun v => if v = s then some 0 else none
        parent := fun _ => none
        frontier := [s]
        steps := n } := by
    refine ⟨?_, List.nodup_singleton s, ?_, rfl, ?_, ?_⟩
    · intro v k
      by_cases hv : v = s
      · subst hv
        simp only [↓reduceIte, Option.some.injEq, dist_self]
        constructor
        · rintro rfl; exact ⟨le_rfl, rfl⟩
        · rintro ⟨hk, _⟩; omega
      · simp only [hv, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro hk hEq
        have hk0 : k = 0 := by omega
        subst hk0
        exact hv (dist_eq_zero_iff.mp hEq).symm
    · intro v
      simp only [List.mem_singleton, Nat.cast_zero, dist_eq_zero_iff]
      exact eq_comm
    · intro v k hk
      by_cases hv : v = s <;> simp [hv] at hk
    · simp
  simpa [bfs] using bfsLoop_preserves G s n 0 _ hinit

/-- **BFS distance correctness (`some`):** `(bfs G s).dist v = some k` iff the unweighted
shortest-path distance from `s` to `v` in `G` is `k`. -/
theorem bfs_dist_eq_some_iff (G : AdjDigraph n) (s v : Fin n) (k : ℕ) :
    (bfs G s).dist v = some k ↔ dist G.toDigraph s v = (k : ℕ∞) := by
  rw [(bfs_inv G s).dist_spec v k]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hlt := dist_lt_card h
  simp only [Fintype.card_fin] at hlt
  omega

/-- **BFS distance correctness (`none`):** `(bfs G s).dist v = none` iff `v` is unreachable
from `s` in `G`. -/
theorem bfs_dist_eq_none_iff (G : AdjDigraph n) (s v : Fin n) :
    (bfs G s).dist v = none ↔ dist G.toDigraph s v = ⊤ := by
  constructor
  · intro hnone
    cases hd : dist G.toDigraph s v using ENat.recTopCoe with
    | top => rfl
    | coe k =>
      have hsome := (bfs_dist_eq_some_iff G s v k).mpr hd
      rw [hnone] at hsome
      simp at hsome
  · intro htop
    cases hd : (bfs G s).dist v with
    | none => rfl
    | some k =>
      have hEq := (bfs_dist_eq_some_iff G s v k).mp hd
      rw [htop] at hEq
      exact absurd hEq.symm (ENat.natCast_ne_top k)

/-- The root has `dist = some 0` and `parent = none`. -/
@[simp]
theorem bfs_dist_self (G : AdjDigraph n) (s : Fin n) : (bfs G s).dist s = some 0 :=
  (bfs_dist_eq_some_iff G s s 0).mpr (dist_self G.toDigraph s)

/-- The BFS root has no parent. -/
@[simp]
theorem bfs_parent_self (G : AdjDigraph n) (s : Fin n) : (bfs G s).parent s = none :=
  (bfs_inv G s).parent_root

/-- Every reachable non-root vertex has a parent at distance one less along an arc of `G`. -/
theorem bfs_parent_spec (G : AdjDigraph n) (s v : Fin n) {k : ℕ}
    (hv : (bfs G s).dist v = some (k + 1)) :
    ∃ u, (bfs G s).parent v = some u ∧ G.toDigraph.Adj u v ∧ (bfs G s).dist u = some k :=
  (bfs_inv G s).parent_spec v k hv

/-- **BFS linear step bound (`O(n + m)`):** running `bfs G s` executes at most `2 * n + m`
elementary operations. -/
theorem bfs_steps_le (G : AdjDigraph n) (s : Fin n) :
    (bfs G s).steps ≤ 2 * n + G.numEdges := by
  have h1 := (bfs_inv G s).steps_bound
  have h2 :
      (∑ u : Fin n, if ∃ k < n, dist G.toDigraph s u = (k : ℕ∞) then
        1 + (G.outAdj u).length else 0) ≤
      ∑ u : Fin n, (1 + (G.outAdj u).length) := by
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs <;> omega
  have h3 : ∑ u : Fin n, (1 + (G.outAdj u).length) = n + G.numEdges := by
    rw [Finset.sum_add_distrib, G.numEdges_eq_sum]
    simp
  omega

/-- Decoding an `Option ℕ` BFS distance to `ℕ∞`. -/
@[expose] def optDistToENat : Option ℕ → ℕ∞
  | none => ⊤
  | some k => (k : ℕ∞)

/-- Decoded BFS distance equals the graph shortest-path distance. -/
theorem optDistToENat_bfs (G : AdjDigraph n) (s v : Fin n) :
    optDistToENat ((bfs G s).dist v) = dist G.toDigraph s v := by
  cases h : (bfs G s).dist v with
  | none => exact ((bfs_dist_eq_none_iff G s v).mp h).symm
  | some k => exact ((bfs_dist_eq_some_iff G s v k).mp h).symm

/-! ### Canonical BFS tree paths `π(s, t)` and MSRP states -/

/-- Canonical shortest `s`--`t` path `π(s, t)` obtained by following BFS parent pointers. -/
noncomputable def bfsTreeWalk (G : AdjDigraph n) (s : Fin n) :
    (k : ℕ) → (t : Fin n) → (bfs G s).dist t = some k → Walk G.toDigraph s t
  | 0, t, ht =>
    have hts : s = t := dist_eq_zero_iff.mp ((bfs_dist_eq_some_iff G s t 0).mp ht)
    hts ▸ Walk.nil
  | k + 1, t, ht =>
    let hpar := bfs_parent_spec G s t ht
    (bfsTreeWalk G s k hpar.choose hpar.choose_spec.2.2).append
      (.cons hpar.choose_spec.2.1 .nil)

/-- The canonical BFS tree path `π(s, t)` has exact length `k = dist(s, t)`. -/
theorem length_bfsTreeWalk (G : AdjDigraph n) (s : Fin n) (k : ℕ) (t : Fin n)
    (ht : (bfs G s).dist t = some k) :
    (bfsTreeWalk G s k t ht).length = k := by
  induction k generalizing t with
  | zero =>
    unfold bfsTreeWalk
    have hts : s = t := dist_eq_zero_iff.mp ((bfs_dist_eq_some_iff G s t 0).mp ht)
    subst hts
    rfl
  | succ k ih =>
    unfold bfsTreeWalk
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
    rw [ih]

/-- Walk up `k` parent pointers from `t`, collecting the heads of the `k` tree arcs on `π(s, t)`. -/
def treeAncestorsAux (parent : Fin n → Option (Fin n)) : ℕ → Fin n → List (Fin n)
  | 0, _ => []
  | k + 1, t =>
    match parent t with
    | none => []
    | some u => t :: treeAncestorsAux parent k u

/-- Computable list of non-root vertices `y` along `π(s, t)` (ordered from `t` back toward `s`).
Each `y ∈ treeHeads G s t` uniquely identifies the tree arc `e = (par y, y)` on `π(s, t)`. -/
def treeHeads (G : AdjDigraph n) (s t : Fin n) : List (Fin n) :=
  match (bfs G s).dist t with
  | none => []
  | some k => treeAncestorsAux (bfs G s).parent k t

/-- Helper: `treeAncestorsAux` produces `k` vertices when `(bfs G s).dist t = some k`. -/
private theorem length_treeAncestorsAux (G : AdjDigraph n) (s : Fin n) (k : ℕ) (t : Fin n)
    (ht : (bfs G s).dist t = some k) :
    (treeAncestorsAux (bfs G s).parent k t).length = k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    obtain ⟨u, hpu, _, hdu⟩ := bfs_parent_spec G s t ht
    simp [treeAncestorsAux, hpu, ih u hdu]

/-- Helper: every vertex `y ∈ treeAncestorsAux (bfs G s).parent k t` has `dist(s, y) ∈ [1, k]`
and `dist(y, t) = k - dist(s, y)`. -/
private theorem mem_treeAncestorsAux_spec (G : AdjDigraph n) (s : Fin n) (k : ℕ) (t : Fin n)
    (ht : (bfs G s).dist t = some k) {y : Fin n}
    (hy : y ∈ treeAncestorsAux (bfs G s).parent k t) :
    ∃ dy : ℕ, 1 ≤ dy ∧ dy ≤ k ∧ (bfs G s).dist y = some dy ∧
      dist G.toDigraph y t = ((k - dy : ℕ) : ℕ∞) ∧
      ∃ u, (bfs G s).parent y = some u ∧ G.toDigraph.Adj u y ∧
        (u, y) ∈ (bfsTreeWalk G s k t ht).edges := by
  induction k generalizing t with
  | zero => simp [treeAncestorsAux] at hy
  | succ k ih =>
    obtain ⟨u, hpu, hut, hdu⟩ := bfs_parent_spec G s t ht
    simp only [treeAncestorsAux, hpu, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · refine ⟨k + 1, by omega, le_rfl, ht, by simp, u, hpu, hut, ?_⟩
      unfold bfsTreeWalk
      have hch : (bfs_parent_spec G s y ht).choose = u :=
        Option.some.inj ((bfs_parent_spec G s y ht).choose_spec.1.symm.trans hpu)
      rw [Walk.edges_append, List.mem_append]
      right
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton, hch]
    · obtain ⟨dy, hdy1, hdyk, hdy, hdist_yu, w, hpw, hwy, hwy_edg⟩ := ih u hdu hy'
      have hdt : dist G.toDigraph s t = ((k + 1 : ℕ) : ℕ∞) :=
        (bfs_dist_eq_some_iff G s t (k + 1)).mp ht
      have hdy_dist : dist G.toDigraph s y = (dy : ℕ∞) :=
        (bfs_dist_eq_some_iff G s y dy).mp hdy
      have hdist_yt : dist G.toDigraph y t = ((k + 1 - dy : ℕ) : ℕ∞) := by
        have hle : dist G.toDigraph y t ≤ ((k + 1 - dy : ℕ) : ℕ∞) := by
          calc
            dist G.toDigraph y t ≤ dist G.toDigraph y u + dist G.toDigraph u t :=
              dist_triangle G.toDigraph y u t
            _ ≤ ((k - dy : ℕ) : ℕ∞) + 1 := add_le_add hdist_yu.le (dist_le_one_of_adj hut)
            _ = ((k + 1 - dy : ℕ) : ℕ∞) := by
              rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, ← Nat.cast_add]
              congr 1; omega
        have hge : ((k + 1 - dy : ℕ) : ℕ∞) ≤ dist G.toDigraph y t := by
          cases hEq : dist G.toDigraph y t using ENat.recTopCoe with
          | top => exact le_top
          | coe dyt =>
            have htri := dist_triangle G.toDigraph s y t
            rw [hdt, hdy_dist, hEq] at htri
            have : k + 1 ≤ dy + dyt := by
              exact Nat.cast_le.mp (by simpa [Nat.cast_add] using htri)
            exact Nat.cast_le.mpr (by omega)
        exact le_antisymm hle hge
      refine ⟨dy, hdy1, by omega, hdy, hdist_yt, w, hpw, hwy, ?_⟩
      unfold bfsTreeWalk
      have hch : (bfs_parent_spec G s t ht).choose = u :=
        Option.some.inj ((bfs_parent_spec G s t ht).choose_spec.1.symm.trans hpu)
      rw [Walk.edges_append, List.mem_append]
      left
      cases hch
      exact hwy_edg

/-- Conversely, every arc `(u, y)` on `π(s, t)` has `y ∈ treeAncestorsAux` and `par y = some u`. -/
private theorem mem_bfsTreeWalk_edges_to_ancestors (G : AdjDigraph n) (s : Fin n) (k : ℕ)
    (t : Fin n) (ht : (bfs G s).dist t = some k) {e : Fin n × Fin n}
    (he : e ∈ (bfsTreeWalk G s k t ht).edges) :
    e.2 ∈ treeAncestorsAux (bfs G s).parent k t ∧ (bfs G s).parent e.2 = some e.1 := by
  induction k generalizing t with
  | zero =>
    unfold bfsTreeWalk at he
    have hts : s = t := dist_eq_zero_iff.mp ((bfs_dist_eq_some_iff G s t 0).mp ht)
    subst hts
    simp at he
  | succ k ih =>
    unfold bfsTreeWalk at he
    rw [Walk.edges_append, List.mem_append] at he
    have hpu : (bfs G s).parent t = some (bfs_parent_spec G s t ht).choose :=
      (bfs_parent_spec G s t ht).choose_spec.1
    rcases he with he₁ | he₂
    · obtain ⟨hmem, hpar_e⟩ :=
        ih (bfs_parent_spec G s t ht).choose (bfs_parent_spec G s t ht).choose_spec.2.2 he₁
      refine ⟨?_, hpar_e⟩
      rw [treeAncestorsAux, hpu]
      exact List.mem_cons_of_mem _ hmem
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he₂
      subst he₂
      refine ⟨?_, hpu⟩
      dsimp only
      rw [treeAncestorsAux, hpu]
      exact List.mem_cons_self

/-- Characterization of edges on the canonical BFS tree path `π(s, t)` via `treeHeads`. -/
theorem mem_bfsTreeWalk_edges_iff (G : AdjDigraph n) (s : Fin n) {k : ℕ} {t : Fin n}
    (ht : (bfs G s).dist t = some k) (e : Fin n × Fin n) :
    e ∈ (bfsTreeWalk G s k t ht).edges ↔
      e.2 ∈ treeHeads G s t ∧ (bfs G s).parent e.2 = some e.1 := by
  simp only [treeHeads, ht]
  constructor
  · exact mem_bfsTreeWalk_edges_to_ancestors G s k t ht
  · rintro ⟨hy, hpar⟩
    obtain ⟨_, _, _, _, _, u, hpu, _, hedg⟩ := mem_treeAncestorsAux_spec G s k t ht hy
    have hu : u = e.1 := Option.some.inj (hpu.symm.trans hpar)
    subst hu
    exact hedg

/-- `treeHeads G s t` has no duplicates (strictly decreasing BFS depth along parent pointers). -/
theorem treeHeads_nodup (G : AdjDigraph n) (s t : Fin n) : (treeHeads G s t).Nodup := by
  unfold treeHeads
  cases ht : (bfs G s).dist t with
  | none => exact List.nodup_nil
  | some k =>
    induction k generalizing t with
    | zero => exact List.nodup_nil
    | succ k ih =>
      obtain ⟨u, hpu, _, hdu⟩ := bfs_parent_spec G s t ht
      simp only [treeAncestorsAux, hpu, List.nodup_cons]
      refine ⟨?_, ih u hdu⟩
      intro hmem
      obtain ⟨dy, _, hdyk, hdy, _, _, _, _, _⟩ := mem_treeAncestorsAux_spec G s k u hdu hmem
      rw [ht, Option.some.injEq] at hdy
      omega

/-- The length of `treeHeads G s t` is strictly less than `n` (at most `n - 1`). -/
theorem length_treeHeads_le (G : AdjDigraph n) (s t : Fin n) :
    (treeHeads G s t).length ≤ n - 1 := by
  unfold treeHeads
  cases ht : (bfs G s).dist t with
  | none => simp
  | some k =>
    rw [length_treeAncestorsAux G s k t ht]
    have hlt := dist_lt_card ((bfs_dist_eq_some_iff G s t k).mp ht)
    simp only [Fintype.card_fin] at hlt
    omega

/-- Every `y ∈ treeHeads G s t` has exact BFS distance `dy` (`1 ≤ dy ≤ dt`), exact distance
`dist(y, t) = dt - dy`, and a unique incoming tree edge `(u, y)` in `G`. -/
theorem mem_treeHeads_spec (G : AdjDigraph n) (s t y : Fin n) (hy : y ∈ treeHeads G s t) :
    ∃ (dt dy : ℕ) (u : Fin n),
      (bfs G s).dist t = some dt ∧
      (bfs G s).dist y = some dy ∧
      1 ≤ dy ∧ dy ≤ dt ∧
      (bfs G s).parent y = some u ∧
      G.toDigraph.Adj u y ∧
      dist G.toDigraph y t = ((dt - dy : ℕ) : ℕ∞) := by
  unfold treeHeads at hy
  cases ht : (bfs G s).dist t with
  | none => simp [ht] at hy
  | some dt =>
    simp only [ht] at hy
    obtain ⟨dy, hdy1, hdydt, hdy, hdist_yt, u, hpu, huy, _⟩ :=
      mem_treeAncestorsAux_spec G s dt t ht hy
    exact ⟨dt, dy, u, rfl, hdy, hdy1, hdydt, hpu, huy, hdist_yt⟩

/-- Predicate: `(t, e)` is an MSRP state for source `s`, meaning `t` is reachable from `s` and
`e` lies on the canonical BFS tree path `π(s, t)`. -/
def IsState (G : AdjDigraph n) (s t : Fin n) (e : Fin n × Fin n) : Prop :=
  e.2 ∈ treeHeads G s t ∧ (bfs G s).parent e.2 = some e.1

/-- Construct an `IsState` proof from head membership and parent equality. -/
theorem IsState.mk' {G : AdjDigraph n} {s t : Fin n} {e : Fin n × Fin n}
    (h1 : e.2 ∈ treeHeads G s t) (h2 : (bfs G s).parent e.2 = some e.1) :
    IsState G s t e :=
  ⟨h1, h2⟩

/-- The head of a state's failed edge belongs to `treeHeads G s t`. -/
theorem IsState.head_mem {G : AdjDigraph n} {s t : Fin n} {e : Fin n × Fin n}
    (h : IsState G s t e) : e.2 ∈ treeHeads G s t :=
  h.1

/-- The tail of a state's failed edge is the BFS parent of its head. -/
theorem IsState.parent_eq {G : AdjDigraph n} {s t : Fin n} {e : Fin n × Fin n}
    (h : IsState G s t e) : (bfs G s).parent e.2 = some e.1 :=
  h.2

/-- Equivalently, `IsState G s t e` iff `t` is reachable from `s` and `e` lies on `π(s, t)`. -/
theorem isState_iff_mem_bfsTreeWalk (G : AdjDigraph n) (s t : Fin n) (e : Fin n × Fin n) :
    IsState G s t e ↔
      ∃ (k : ℕ) (ht : (bfs G s).dist t = some k), e ∈ (bfsTreeWalk G s k t ht).edges := by
  constructor
  · rintro ⟨hy, hpar⟩
    obtain ⟨dt, _, _, ht, _, _, _, _, _, _⟩ := mem_treeHeads_spec G s t e.2 hy
    exact ⟨dt, ht, (mem_bfsTreeWalk_edges_iff G s ht e).mpr ⟨hy, hpar⟩⟩
  · rintro ⟨k, ht, he⟩
    exact (mem_bfsTreeWalk_edges_iff G s ht e).mp he

/-- If `(t, e)` is not a state for source `s`, then deleting `e` does not change `dist(s, t)`. -/
theorem dist_deleteEdge_eq_of_not_isState (G : AdjDigraph n) (s t : Fin n) (e : Fin n × Fin n)
    (hnot : ¬ IsState G s t e) :
    dist (deleteEdge G.toDigraph e) s t = dist G.toDigraph s t := by
  cases ht : (bfs G s).dist t with
  | none =>
    have htop := (bfs_dist_eq_none_iff G s t).mp ht
    rw [htop]
    exact top_unique (htop ▸ dist_le_deleteEdge G.toDigraph e s t)
  | some k =>
    have he : e ∉ (bfsTreeWalk G s k t ht).edges := fun hmem =>
      hnot ((isState_iff_mem_bfsTreeWalk G s t e).mpr ⟨k, ht, hmem⟩)
    exact dist_deleteEdge_eq_of_notMem_edges
      (p := bfsTreeWalk G s k t ht)
      (by rw [length_bfsTreeWalk, (bfs_dist_eq_some_iff G s t k).mp ht]) he

/-- For a fixed source `s` and terminal `t`, distinct heads `y₁ ≠ y₂` in `treeHeads G s t` have
distinct BFS depths (and hence distinct distances to `t`). -/
theorem treeHeads_dist_inj (G : AdjDigraph n) (s t : Fin n) :
    ∀ y₁ ∈ treeHeads G s t, ∀ y₂ ∈ treeHeads G s t,
      (bfs G s).dist y₁ = (bfs G s).dist y₂ → y₁ = y₂ := by
  unfold treeHeads
  cases ht : (bfs G s).dist t with
  | none => intro _ h; simp at h
  | some k =>
    induction k generalizing t with
    | zero => intro _ h; simp [treeAncestorsAux] at h
    | succ k ih =>
      obtain ⟨u, hpu, _, hdu⟩ := bfs_parent_spec G s t ht
      simp only [treeAncestorsAux, hpu, List.mem_cons]
      intro y₁ hy₁ y₂ hy₂ hEq
      rcases hy₁ with rfl | hy₁' <;> rcases hy₂ with rfl | hy₂'
      · rfl
      · obtain ⟨dy₂, _, hdy₂k, hdy₂, _, _, _, _, _⟩ := mem_treeAncestorsAux_spec G s k u hdu hy₂'
        rw [ht, hdy₂, Option.some.injEq] at hEq
        omega
      · obtain ⟨dy₁, _, hdy₁k, hdy₁, _, _, _, _, _⟩ := mem_treeAncestorsAux_spec G s k u hdu hy₁'
        rw [ht, hdy₁, Option.some.injEq] at hEq
        omega
      · exact ih u hdu y₁ hy₁' y₂ hy₂' hEq

/-- Computable head-to-terminal distance `dist(y, t)` for a state `(t, y)`: equals
`dist(s, t) - dist(s, y)` via the BFS distances (`arXiv:2608.16615`, Lemma 8 proof). -/
def stateDistToTarget (G : AdjDigraph n) (s t y : Fin n) : ℕ :=
  ((bfs G s).dist t).getD 0 - ((bfs G s).dist y).getD 0

/-- For every `y ∈ treeHeads G s t`, `stateDistToTarget G s t y` equals the exact graph distance
`dist G.toDigraph y t`. -/
theorem stateDistToTarget_eq_dist (G : AdjDigraph n) (s t y : Fin n)
    (hy : y ∈ treeHeads G s t) :
    (stateDistToTarget G s t y : ℕ∞) = dist G.toDigraph y t := by
  obtain ⟨dt, dy, _, ht, hdy, _, _, _, _, hdist_yt⟩ := mem_treeHeads_spec G s t y hy
  simp only [stateDistToTarget, ht, hdy, Option.getD_some]
  exact hdist_yt.symm

/-- For fixed `s, t`, the map `y ↦ stateDistToTarget G s t y` is injective on `treeHeads G s t`. -/
theorem stateDistToTarget_injOn (G : AdjDigraph n) (s t : Fin n) :
    Set.InjOn (stateDistToTarget G s t) {y | y ∈ treeHeads G s t} := by
  intro y₁ hy₁ y₂ hy₂ hEq
  obtain ⟨dt, dy₁, _, ht, hdy₁, _, hle₁, _, _, _⟩ := mem_treeHeads_spec G s t y₁ hy₁
  obtain ⟨dt', dy₂, _, ht', hdy₂, _, hle₂, _, _, _⟩ := mem_treeHeads_spec G s t y₂ hy₂
  have hdt : dt' = dt := Option.some.inj (ht'.symm.trans ht)
  subst hdt
  simp only [stateDistToTarget, ht, hdy₁, hdy₂, Option.getD_some] at hEq
  have hdy_eq : dy₁ = dy₂ := by omega
  exact treeHeads_dist_inj G s t y₁ hy₁ y₂ hy₂ (by rw [hdy₁, hdy₂, hdy_eq])

/-- The number of states `(t, y)` for a fixed terminal `t` with `a ≤ dist(y, t) < b` is at most
`b - a`. Used to prove the `Δ₀ + 1` and `Δ_k + 1` bounds in Lemma 7 (`lem:edge-count`). -/
theorem card_treeHeads_dist_interval_le (G : AdjDigraph n) (s t : Fin n) (a b : ℕ) :
    ((treeHeads G s t).filter fun y =>
      decide (a ≤ stateDistToTarget G s t y ∧ stateDistToTarget G s t y < b)).length ≤ b - a := by
  classical
  have hnodup :
      ((treeHeads G s t).filter fun y =>
        decide (a ≤ stateDistToTarget G s t y ∧ stateDistToTarget G s t y < b)).Nodup :=
    (treeHeads_nodup G s t).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  set F := ((treeHeads G s t).filter fun y =>
    decide (a ≤ stateDistToTarget G s t y ∧ stateDistToTarget G s t y < b)).toFinset
  have himg : F.image (stateDistToTarget G s t) ⊆ Finset.Ico a b := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨y, hyF, rfl⟩
    have hy' := List.mem_filter.mp (List.mem_toFinset.mp hyF)
    have hcond : a ≤ stateDistToTarget G s t y ∧ stateDistToTarget G s t y < b :=
      of_decide_eq_true hy'.2
    exact Finset.mem_Ico.mpr hcond
  have hinj : Set.InjOn (stateDistToTarget G s t) (F : Set (Fin n)) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hy₁)).1
    have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hy₂)).1
    exact stateDistToTarget_injOn G s t h1 h2 hEq
  calc
    F.card = (F.image (stateDistToTarget G s t)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico a b).card := Finset.card_le_card himg
    _ = b - a := Nat.card_Ico a b

/-! ### Computable state enumeration and `n × n` lookup table -/

/-- Computable list of all states `(t, y)` for source `s` (where `y ∈ treeHeads G s t` uniquely
identifies the failed tree edge `e = (par y, y)`). -/
def allStates (G : AdjDigraph n) (s : Fin n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun t => (treeHeads G s t).map fun y => (t, y)

/-- Membership in `allStates G s` is equivalent to `y ∈ treeHeads G s t`. -/
theorem mem_allStates_iff (G : AdjDigraph n) (s t y : Fin n) :
    (t, y) ∈ allStates G s ↔ y ∈ treeHeads G s t := by
  simp [allStates, List.mem_finRange]

/-- `allStates G s` has no duplicates. -/
theorem allStates_nodup (G : AdjDigraph n) (s : Fin n) : (allStates G s).Nodup := by
  unfold allStates
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => (treeHeads_nodup G s t).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange n).imp_of_mem fun {t₁ t₂} _ _ hne p hp₁ hp₂ => ?_
  simp only [List.mem_map] at hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := hp₁
  obtain ⟨_, _, hEq⟩ := hp₂
  exact hne (Prod.mk.inj hEq).1.symm

/-- The total number of states for a single source `s` is at most `n * (n - 1)`. -/
theorem length_allStates_le (G : AdjDigraph n) (s : Fin n) :
    (allStates G s).length ≤ n * (n - 1) := by
  unfold allStates
  rw [List.length_flatMap]
  have hmap :
      ((List.finRange n).map fun t => ((treeHeads G s t).map fun y => (t, y)).length).sum ≤
        ((List.finRange n).map fun _ => n - 1).sum := by
    refine List.sum_le_sum fun t _ => ?_
    simpa only [List.length_map] using length_treeHeads_le G s t
  refine hmap.trans_eq ?_
  simp [List.map_const', List.sum_replicate]

/-- Reindexing a sum over `Fin (allStates G s).length` as a double sum over terminals `t` and
heads `y ∈ treeHeads G s t`. -/
theorem sum_allStates_map (G : AdjDigraph n) (s : Fin n) (f : Fin n → Fin n → ℕ) :
    ((List.finRange (allStates G s).length).map fun i =>
      f (allStates G s)[i].1 (allStates G s)[i].2).sum =
    ∑ t : Fin n, ((treeHeads G s t).map fun y => f t y).sum := by
  have h1 :
      ((List.finRange (allStates G s).length).map fun i =>
        f (allStates G s)[i].1 (allStates G s)[i].2) =
      (allStates G s).map fun p => f p.1 p.2 := by
    conv_rhs => rw [← List.map_getElem_finRange (allStates G s)]
    rw [List.map_map]
    rfl
  have hsum_flatMap (l : List (Fin n)) (g : Fin n → List ℕ) :
      (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
    induction l with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]
  rw [h1]
  unfold allStates
  rw [List.map_flatMap, hsum_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n)]
  have huniv : (List.finRange n).toFinset = Finset.univ := by
    ext t; simp
  rw [huniv]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [List.map_map]
  rfl

/-- Build the `n × n` lookup table mapping `(t, y)` to its index `i : Fin (allStates G s).length`
by a single pass over the enumerated state list. -/
def buildStateTableAux {m : ℕ} (states : Fin m → Fin n × Fin n) :
    List (Fin m) → (Fin n → Fin n → Option (Fin m)) → (Fin n → Fin n → Option (Fin m))
  | [], tbl => tbl
  | i :: is, tbl =>
    let p := states i
    let tbl' := Function.update tbl p.1 (Function.update (tbl p.1) p.2 (some i))
    buildStateTableAux states is tbl'

/-- The `n × n` state lookup table for source `s`, returning `some i` iff
`(allStates G s)[i] = (t, y)` (`arXiv:2608.16615`, Lemma 8 proof). -/
def stateTable (G : AdjDigraph n) (s : Fin n) :
    Fin n → Fin n → Option (Fin (allStates G s).length) :=
  buildStateTableAux (fun i => (allStates G s)[i]) (List.finRange (allStates G s).length)
    (fun _ _ => none)

private theorem buildStateTableAux_spec {m : ℕ} (states : Fin m → Fin n × Fin n)
    (hinj : Function.Injective states) (is : List (Fin m)) (hnd : is.Nodup)
    (tbl : Fin n → Fin n → Option (Fin m))
    (htbl : ∀ t y i, tbl t y = some i → states i = (t, y) ∧ i ∉ is) :
    ∀ t y i,
      buildStateTableAux states is tbl t y = some i ↔
        (i ∈ is ∧ states i = (t, y)) ∨ tbl t y = some i := by
  induction is generalizing tbl with
  | nil =>
    intro t y i
    simp [buildStateTableAux]
  | cons j js ih =>
    rcases List.nodup_cons.mp hnd with ⟨hj_notMem, hjs_nd⟩
    let tbl' := Function.update tbl (states j).1
      (Function.update (tbl (states j).1) (states j).2 (some j))
    have htbl'_spec (t' y' : Fin n) (k : Fin m) :
        tbl' t' y' = some k ↔ (k = j ∧ states j = (t', y')) ∨ tbl t' y' = some k := by
      by_cases h1 : t' = (states j).1
      · subst h1
        simp only [tbl', Function.update_self]
        by_cases h2 : y' = (states j).2
        · subst h2
          simp only [Function.update_self, Option.some.injEq]
          constructor
          · intro hk; left; exact ⟨hk.symm, trivial⟩
          · rintro (⟨rfl, _⟩ | hsome)
            · rfl
            · obtain ⟨hsk, hnot⟩ := htbl _ _ _ hsome
              have hkj : k = j := hinj (hsk.trans (Prod.ext rfl rfl))
              exact absurd (hkj ▸ List.mem_cons_self) hnot
        · simp only [Function.update_of_ne h2]
          constructor
          · exact Or.inr
          · rintro (⟨_, hEq⟩ | hsome)
            · exact absurd (Prod.mk.inj hEq).2.symm h2
            · exact hsome
      · simp only [tbl', Function.update_of_ne h1]
        constructor
        · exact Or.inr
        · rintro (⟨_, hEq⟩ | hsome)
          · exact absurd (Prod.mk.inj hEq).1.symm h1
          · exact hsome
    have htbl' : ∀ t' y' k, tbl' t' y' = some k → states k = (t', y') ∧ k ∉ js := by
      intro t' y' k hk
      rcases (htbl'_spec t' y' k).mp hk with ⟨rfl, hEq⟩ | hsome
      · exact ⟨hEq, hj_notMem⟩
      · obtain ⟨hsk, hnot⟩ := htbl _ _ _ hsome
        exact ⟨hsk, fun h => hnot (List.mem_cons_of_mem _ h)⟩
    intro t y i
    simp only [buildStateTableAux]
    rw [ih hjs_nd tbl' htbl' t y i, htbl'_spec t y i]
    constructor
    · rintro (⟨hi, hsi⟩ | ⟨rfl, hEq⟩ | hsome)
      · exact Or.inl ⟨List.mem_cons_of_mem _ hi, hsi⟩
      · exact Or.inl ⟨List.mem_cons_self, hEq⟩
      · exact Or.inr hsome
    · rintro (⟨hi, hsi⟩ | hsome)
      · rcases List.mem_cons.mp hi with rfl | hi'
        · exact Or.inr (Or.inl ⟨rfl, hsi⟩)
        · exact Or.inl ⟨hi', hsi⟩
      · exact Or.inr (Or.inr hsome)

/-- `stateTable G s t y = some i` iff `(allStates G s)[i] = (t, y)`. -/
theorem stateTable_eq_some_iff (G : AdjDigraph n) (s t y : Fin n)
    (i : Fin (allStates G s).length) :
    stateTable G s t y = some i ↔ (allStates G s)[i] = (t, y) := by
  have hinj : Function.Injective (fun j : Fin (allStates G s).length => (allStates G s)[j]) := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff (allStates_nodup G s)).mp hab)
  have h := buildStateTableAux_spec (fun j => (allStates G s)[j]) hinj
    (List.finRange (allStates G s).length) (List.nodup_finRange _) (fun _ _ => none)
    (fun _ _ _ h => by simp at h) t y i
  simpa [stateTable, List.mem_finRange] using h

/-- `stateTable G s t y = none` iff `y ∉ treeHeads G s t` (i.e. `(t, (par y, y))` is not a state).
-/
theorem stateTable_eq_none_iff (G : AdjDigraph n) (s t y : Fin n) :
    stateTable G s t y = none ↔ y ∉ treeHeads G s t := by
  constructor
  · intro hnone hy
    have hmem : (t, y) ∈ allStates G s := (mem_allStates_iff G s t y).mpr hy
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    have hsome := (stateTable_eq_some_iff G s t y ⟨idx, hidx⟩).mpr hget
    rw [hnone] at hsome
    simp at hsome
  · intro hnot
    cases h : stateTable G s t y with
    | none => rfl
    | some i =>
      have hget := (stateTable_eq_some_iff G s t y i).mp h
      have hmem : (t, y) ∈ allStates G s := hget ▸ List.getElem_mem i.isLt
      exact absurd ((mem_allStates_iff G s t y).mp hmem) hnot

/-- Exact work for enumerating states and filling the `n × n` lookup table:
initializing the `n × n` table (`n * n`), walking up `π(s, t)` for all `t` (`(allStates G s).length`
parent steps + `n` terminals), and writing each state into the table (`(allStates G s).length`). -/
def stateTableWork (G : AdjDigraph n) (s : Fin n) : ℕ :=
  n * n + n + 2 * (allStates G s).length

/-- State enumeration and table construction take `O(n²)` work (`≤ 4 * n²`). -/
theorem stateTableWork_le (G : AdjDigraph n) (s : Fin n) :
    stateTableWork G s ≤ 4 * (n * n) := by
  have hlen : (allStates G s).length ≤ n * n :=
    (length_allStates_le G s).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have hn : n ≤ n * n := Nat.le_mul_self n
  unfold stateTableWork
  omega

end BFS

end Papers.arxiv_2608_16615
