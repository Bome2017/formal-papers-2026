module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2602_18317.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjacency-List Representation and Step-Counted BFS (`arXiv:2602.18317`)

Provides step-counted `O(|V| + |E|)` BFS shortest-path and reachability routines, together with
connected-component decomposition on arbitrary vertex-filter subsets `allow : V → Bool`, used by
Lemma 1 (`lem:find-hole`), the Gyárfás balanced separator routine, and Section 3/4 algorithms.

## Main definitions

* `Papers.arxiv_2602_18317.AdjListRep`: adjacency-list representation of a finite `SimpleGraph`.
* `Papers.arxiv_2602_18317.timedShortestPath`: `O(|V| + |E|)` BFS shortest-path finder.
* `Papers.arxiv_2602_18317.timedReachable`: `O(|V| + |E|)` BFS reachable-component finder.
* `Papers.arxiv_2602_18317.timedComponents`: connected-component decomposition of `G[allow]`.

## Main results

* `Papers.arxiv_2602_18317.timedShortestPath_spec`: correctness and `O(|V| + |E|)` time bound.
* `Papers.arxiv_2602_18317.timedReachable_spec`: correctness and `O(|V| + |E|)` time bound.
* `Papers.arxiv_2602_18317.timedComponents_spec`: component partition and polynomial time bound.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph Cslib.Algorithms.Lean

section BFS

variable {V : Type*}

/-- Adjacency-list representation of a finite simple graph `G`, enabling `O(|V| + |E|)` BFS. -/
structure AdjListRep [Fintype V] (G : SimpleGraph V) where
  /-- Ordered duplicate-free list of all vertices of `G`. -/
  verts : List V
  /-- `verts` has no duplicates. -/
  verts_nodup : verts.Nodup
  /-- `verts` contains every vertex of `V`. -/
  mem_verts : ∀ v : V, v ∈ verts
  /-- Adjacency list of each vertex. -/
  adj : V → List V
  /-- Each adjacency list has no duplicates. -/
  adj_nodup : ∀ v : V, (adj v).Nodup
  /-- Membership in `adj v` matches `G.Adj v`. -/
  mem_adj_iff : ∀ u v : V, v ∈ adj u ↔ G.Adj u v

/-- Length of `rep.verts` equals `Fintype.card V`. -/
theorem AdjListRep.verts_length [Fintype V] {G : SimpleGraph V} (rep : AdjListRep G) :
    rep.verts.length = Fintype.card V := by
  classical
  have hto : rep.verts.toFinset = Finset.univ := by
    ext v; simp [rep.mem_verts v]
  rw [← List.toFinset_card_of_nodup rep.verts_nodup, hto, Finset.card_univ]

/-- Length of `rep.adj v` equals `G.degree v`. -/
theorem AdjListRep.adj_length [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) (v : V) :
    (rep.adj v).length = G.degree v := by
  classical
  have hto : (rep.adj v).toFinset = G.neighborFinset v := by
    ext u; simp [rep.mem_adj_iff]
  rw [← List.toFinset_card_of_nodup (rep.adj_nodup v), hto, card_neighborFinset_eq_degree]

/-- Sum of adjacency-list lengths equals `2 * |E(G)|`. -/
theorem AdjListRep.sum_adj_length [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) :
    ∑ v : V, (rep.adj v).length = 2 * G.edgeFinset.card := by
  have h1 : ∑ v : V, (rep.adj v).length = ∑ v : V, G.degree v :=
    Finset.sum_congr rfl fun v _ ↦ rep.adj_length v
  rw [h1, G.sum_degrees_eq_twice_card_edges]

/-- Canonical adjacency-list representation exists for every finite simple graph. -/
noncomputable def AdjListRep.ofGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    AdjListRep G := by
  classical
  let verts := (Finset.univ : Finset V).toList
  exact
    { verts := verts
      verts_nodup := Finset.nodup_toList _
      mem_verts := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
      adj := fun v ↦ (G.neighborFinset v).toList
      adj_nodup := fun v ↦ Finset.nodup_toList _
      mem_adj_iff := fun u v ↦ by simp }

/-- Internal state of layer-by-layer BFS on `G` restricted to `allow : V → Bool`. -/
private structure BFSState (V : Type*) where
  visited : Finset V
  frontier : List V
  layer : V → Option ℕ
  parent : V → Option V

/-- Scan one adjacency list `nbrs` of vertex `u` at depth `d`, updating BFS state and charging
1 tick per neighbor inspected. -/
private def bfsScanNbrs [DecidableEq V] (allow : V → Bool) (u : V) (d : ℕ)
    (st : BFSState V) (next : List V) : List V → TimeM ℕ (BFSState V × List V)
  | [] => ⟨(st, next), 1⟩
  | w :: ws =>
    charge 1 <|
      if allow w && decide (w ∉ st.visited) then
        let st' : BFSState V :=
          { visited := insert w st.visited
            frontier := st.frontier
            layer := fun z ↦ if z = w then some (d + 1) else st.layer z
            parent := fun z ↦ if z = w then some u else st.parent z }
        bfsScanNbrs allow u d st' (w :: next) ws
      else
        bfsScanNbrs allow u d st next ws

private lemma bfsScanNbrs_time [DecidableEq V] (allow : V → Bool) (u : V) (d : ℕ)
    (st : BFSState V) (next nbrs : List V) :
    (bfsScanNbrs allow u d st next nbrs).time = nbrs.length + 1 := by
  induction nbrs generalizing st next with
  | nil => rfl
  | cons w ws ih =>
    simp only [bfsScanNbrs, charge_time, List.length_cons]
    split_ifs <;> simp only [ih] <;> omega

/-- Expand one whole BFS frontier at depth `d`. -/
private def bfsExpandFrontier [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (allow : V → Bool) (d : ℕ)
    (st : BFSState V) (next : List V) : List V → TimeM ℕ (BFSState V × List V)
  | [] => ⟨(st, next), 1⟩
  | u :: us =>
    charge 1 <|
      seqM (bfsScanNbrs allow u d st next (rep.adj u)) fun ⟨st', next'⟩ ↦
        bfsExpandFrontier rep allow d st' next' us

private lemma bfsExpandFrontier_time [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (allow : V → Bool) (d : ℕ)
    (st : BFSState V) (next fr : List V) :
    (bfsExpandFrontier rep allow d st next fr).time =
      1 + (fr.map fun u ↦ (rep.adj u).length + 2).sum := by
  induction fr generalizing st next with
  | nil => simp [bfsExpandFrontier]
  | cons u us ih =>
    simp only [bfsExpandFrontier, charge_time, seqM_time, bfsScanNbrs_time, List.map_cons,
      List.sum_cons]
    rw [ih]
    omega

/-- Run `steps` rounds of BFS starting from depth `d`. -/
private def bfsLoop [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (allow : V → Bool) :
    ℕ → ℕ → BFSState V → TimeM ℕ (BFSState V)
  | 0, _, st => ⟨st, 1⟩
  | k + 1, d, st =>
    charge 1 <|
      if st.frontier.isEmpty then ⟨st, 0⟩
      else
        seqM (bfsExpandFrontier rep allow d st [] st.frontier) fun ⟨st', next⟩ ↦
          bfsLoop rep allow k (d + 1) { st' with frontier := next }

/-- Reconstruct a path from source to `v` using parent pointers with fuel `d`. -/
private def reconstructPath (parent : V → Option V) : ℕ → V → List V → TimeM ℕ (List V)
  | 0, v, acc => ⟨v :: acc, 1⟩
  | d + 1, v, acc =>
    charge 1 <|
      match parent v with
      | none => ⟨v :: acc, 0⟩
      | some u => reconstructPath parent d u (v :: acc)

private lemma reconstructPath_time_le (parent : V → Option V) (d : ℕ) (v : V) (acc : List V) :
    (reconstructPath parent d v acc).time ≤ d + 1 := by
  induction d generalizing v acc with
  | zero => simp [reconstructPath]
  | succ d ih =>
    simp only [reconstructPath, charge_time]
    cases h : parent v with
    | none => simp
    | some u =>
      dsimp only
      have := ih u (v :: acc)
      omega

/-- Step-counted BFS shortest path from `x` to `y` in `G` restricted to `allow : V → Bool`,
running in time `O(|V| + |E|)`. -/
def timedShortestPath [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (allow : V → Bool) (x y : V) : TimeM ℕ (Option (List V)) :=
  charge 1 <|
    if allow x && allow y then
      let init : BFSState V :=
        { visited := {x}
          frontier := [x]
          layer := fun z ↦ if z = x then some 0 else none
          parent := fun _ ↦ none }
      seqM (bfsLoop rep allow (Fintype.card V) 0 init) fun st ↦
        match st.layer y with
        | none => ⟨none, 1⟩
        | some d => seqM (reconstructPath st.parent d y []) fun P ↦ ⟨some P, 1⟩
    else
      ⟨none, 0⟩

/-- Invariant maintained by `bfsLoop` at depth `d`. -/
private structure BFSInv (G : SimpleGraph V) (allow : V → Bool)
    (x : V) (hx : allow x = true) (d : ℕ) (st : BFSState V) : Prop where
  frontier_nodup : st.frontier.Nodup
  mem_visited_iff : ∀ v : V, v ∈ st.visited ↔
    ∃ hv : allow v = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ d
  mem_frontier_iff : ∀ v : V, v ∈ st.frontier ↔
    ∃ hv : allow v = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ = d
  layer_spec : ∀ v : V, ∀ k : ℕ, st.layer v = some k ↔
    k ≤ d ∧ ∃ hv : allow v = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ = k
  parent_spec : ∀ v : V, ∀ k : ℕ, st.layer v = some (k + 1) →
    ∃ u, st.parent v = some u ∧ st.layer u = some k ∧ G.Adj u v

private lemma exists_edist_of_le {W : Type*} {H : SimpleGraph W} :
    ∀ {u v : W} {m d : ℕ} (p : H.Walk u v),
      H.edist u v = m → p.length = m → d ≤ m →
      ∃ w : W, H.edist u w = d ∧ H.edist w v = ((m - d : ℕ) : ℕ∞) := by
  intro u v m d p
  induction p generalizing m d with
  | @nil a =>
    intro hm hlen hdm
    simp only [Walk.length_nil] at hlen
    have hd0 : d = 0 := by omega
    subst hd0
    exact ⟨a, by simp, by simpa using hm⟩
  | @cons a b c hab q ih =>
    intro hm hlen hdm
    cases d with
    | zero => exact ⟨a, by simp, by simpa using hm⟩
    | succ d' =>
      simp only [Walk.length_cons] at hlen
      have hbc_le : H.edist b c ≤ (q.length : ℕ∞) := SimpleGraph.edist_le q
      have hbc_ge : (q.length : ℕ∞) ≤ H.edist b c := by
        have htri : H.edist a c ≤ H.edist a b + H.edist b c := SimpleGraph.edist_triangle
        rw [hm, SimpleGraph.edist_eq_one_iff_adj.mpr hab] at htri
        cases hed : H.edist b c with
        | top => exact le_top
        | coe r =>
          rw [hed] at htri
          have h1 : (m : ℕ∞) ≤ ((1 + r : ℕ) : ℕ∞) := by simpa [Nat.cast_add] using htri
          have := ENat.natCast_le_natCast.mp h1
          exact ENat.natCast_le_natCast.mpr (by omega)
      have hbc_eq : H.edist b c = (q.length : ℕ∞) := le_antisymm hbc_le hbc_ge
      obtain ⟨w, hbw, hwc⟩ := ih (m := q.length) (d := d') hbc_eq rfl (by omega)
      have hsub_eq : q.length - d' = m - (d' + 1) := by omega
      rw [hsub_eq] at hwc
      refine ⟨w, le_antisymm ?_ ?_, hwc⟩
      · calc
          H.edist a w ≤ H.edist a b + H.edist b w := SimpleGraph.edist_triangle
          _ = 1 + (d' : ℕ∞) := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hab, hbw]
          _ = ((d' + 1 : ℕ) : ℕ∞) := by push_cast; ring
      · have htri : H.edist a c ≤ H.edist a w + H.edist w c := SimpleGraph.edist_triangle
        rw [hm, hwc] at htri
        cases hed : H.edist a w with
        | top => exact le_top
        | coe r =>
          rw [hed] at htri
          have h1 : (m : ℕ∞) ≤ ((r + (m - (d' + 1)) : ℕ) : ℕ∞) := by
            simpa [Nat.cast_add] using htri
          have := ENat.natCast_le_natCast.mp h1
          exact ENat.natCast_le_natCast.mpr (by omega)

private lemma bfsScanNbrs_inv [DecidableEq V] {G : SimpleGraph V}
    (allow : V → Bool) (x : V) (hx : allow x = true) (d : ℕ)
    {u : V} (hu_allow : allow u = true)
    (hu_dist : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu_allow⟩ = d)
    {st : BFSState V} {next : List V} {nbrs : List V}
    (hnbrs_sub : ∀ w ∈ nbrs, G.Adj u w)
    (hnext_nodup : next.Nodup)
    (hnext_vis : ∀ w ∈ next, w ∈ st.visited)
    (hvis_sub : ∀ v ∈ st.visited,
      ∃ hv : allow v = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ d + 1)
    (hvis_le_d : ∀ v : V, (∃ hv : allow v = true,
      (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ d) → v ∈ st.visited)
    (hnext_dist : ∀ w, w ∈ next ↔
      w ∈ st.visited ∧ ∃ hw : allow w = true,
        (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨w, hw⟩ = d + 1)
    (hlayer : ∀ v k, st.layer v = some k ↔
      v ∈ st.visited ∧ k ≤ d + 1 ∧ ∃ hv : allow v = true,
        (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ = k)
    (hparent : ∀ v k, st.layer v = some (k + 1) →
      ∃ p, st.parent v = some p ∧ st.layer p = some k ∧ G.Adj p v) :
    let res := (bfsScanNbrs allow u d st next nbrs).ret
    res.2.Nodup ∧
    (∀ w ∈ res.2, w ∈ res.1.visited) ∧
    (st.visited ⊆ res.1.visited) ∧
    (∀ w ∈ nbrs, allow w = true → w ∈ res.1.visited) ∧
    (∀ v ∈ res.1.visited,
      ∃ hv : allow v = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ d + 1) ∧
    (∀ w, w ∈ res.2 ↔
      w ∈ res.1.visited ∧ ∃ hw : allow w = true,
        (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨w, hw⟩ = d + 1) ∧
    (∀ v k, res.1.layer v = some k ↔
      v ∈ res.1.visited ∧ k ≤ d + 1 ∧ ∃ hv : allow v = true,
        (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ = k) ∧
    (∀ v k, res.1.layer v = some (k + 1) →
      ∃ p, res.1.parent v = some p ∧ res.1.layer p = some k ∧ G.Adj p v) := by
  induction nbrs generalizing st next with
  | nil =>
    refine ⟨hnext_nodup, hnext_vis, Finset.Subset.refl _, fun _ h ↦ absurd h List.not_mem_nil,
      hvis_sub, hnext_dist, hlayer, hparent⟩
  | cons w ws ih =>
    have huw : G.Adj u w := hnbrs_sub w List.mem_cons_self
    have hws_sub : ∀ z ∈ ws, G.Adj u z := fun z hz ↦ hnbrs_sub z (List.mem_cons_of_mem w hz)
    simp only [bfsScanNbrs, charge_ret]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hw_allow, hw_nvis⟩ := hcond
      have huw_ind : (G.induce {z | allow z = true}).Adj ⟨u, hu_allow⟩ ⟨w, hw_allow⟩ := huw
      have hw_edist_le : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨w, hw_allow⟩ ≤
          ((d + 1 : ℕ) : ℕ∞) := by
        calc
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨w, hw_allow⟩
            ≤ (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu_allow⟩ +
                (G.induce {z | allow z = true}).edist ⟨u, hu_allow⟩ ⟨w, hw_allow⟩ :=
              SimpleGraph.edist_triangle
          _ = (d : ℕ∞) + 1 := by
              rw [hu_dist, SimpleGraph.edist_eq_one_iff_adj.mpr huw_ind]
          _ = ((d + 1 : ℕ) : ℕ∞) := by simp
      have hw_edist_eq : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨w, hw_allow⟩ =
          ((d + 1 : ℕ) : ℕ∞) := by
        have hnotle : ¬ (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨w, hw_allow⟩ ≤ (d : ℕ∞) :=
          fun hle ↦ hw_nvis (hvis_le_d w ⟨hw_allow, hle⟩)
        have hlt : (d : ℕ∞) < (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨w, hw_allow⟩ :=
          lt_of_not_ge hnotle
        exact le_antisymm hw_edist_le (by simpa using Order.add_one_le_of_lt hlt)
      have hu_vis : u ∈ st.visited := hvis_le_d u ⟨hu_allow, hu_dist.le⟩
      have hu_ne_w : u ≠ w := fun heq ↦ hw_nvis (heq ▸ hu_vis)
      have hu_layer : st.layer u = some d :=
        (hlayer u d).mpr ⟨hu_vis, by omega, hu_allow, hu_dist⟩
      let st' : BFSState V :=
        { visited := insert w st.visited
          frontier := st.frontier
          layer := fun z ↦ if z = w then some (d + 1) else st.layer z
          parent := fun z ↦ if z = w then some u else st.parent z }
      have hsub_st' : st.visited ⊆ st'.visited := Finset.subset_insert w st.visited
      have hrec := ih hws_sub (st := st') (next := w :: next)
        (List.nodup_cons.mpr ⟨fun hm ↦ hw_nvis (hnext_vis w hm), hnext_nodup⟩)
        (fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Finset.mem_insert_self z _
          · exact Finset.mem_insert_of_mem (hnext_vis z hz'))
        (fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ⟨hw_allow, hw_edist_le⟩
          · exact hvis_sub z hz')
        (fun z hz ↦ Finset.mem_insert_of_mem (hvis_le_d z hz))
        (fun z ↦ by
          simp only [List.mem_cons, st', Finset.mem_insert]
          by_cases hzw : z = w
          · subst hzw
            simp [hw_allow, hw_edist_eq]
          · simp [hzw, hnext_dist z])
        (fun z k ↦ by
          simp only [st', Finset.mem_insert]
          by_cases hzw : z = w
          · subst hzw
            simp only [ite_true, Option.some.injEq, true_or, true_and]
            constructor
            · rintro rfl; exact ⟨le_rfl, hw_allow, hw_edist_eq⟩
            · rintro ⟨-, hw', heq⟩
              have : ((d + 1 : ℕ) : ℕ∞) = (k : ℕ∞) := hw_edist_eq.symm.trans heq
              exact ENat.natCast_inj.mp this
          · simp [hzw, hlayer z k])
        (fun z k hz ↦ by
          simp only [st'] at hz ⊢
          by_cases hzw : z = w
          · subst hzw
            simp only [ite_true, Option.some.injEq] at hz
            have hkd : k = d := by omega
            subst hkd
            refine ⟨u, by simp, ?_, huw⟩
            simp [hu_ne_w, hu_layer]
          · simp only [hzw, ite_false] at hz
            obtain ⟨p, hp, hpl, hpadj⟩ := hparent z k hz
            have hpw : p ≠ w := fun heq ↦ by
              subst heq
              exact hw_nvis ((hlayer p k).mp hpl).1
            exact ⟨p, by simp [hzw, hp], by simp [hpw, hpl], hpadj⟩)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrec
      refine ⟨h1, h2, hsub_st'.trans h3, fun z hz hza ↦ ?_, h5, h6, h7, h8⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h3 (Finset.mem_insert_self z _)
      · exact h4 z hz' hza
    · have hrec := ih hws_sub hnext_nodup hnext_vis hvis_sub hvis_le_d hnext_dist hlayer hparent
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrec
      refine ⟨h1, h2, h3, fun z hz hza ↦ ?_, h5, h6, h7, h8⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · have hz_vis : z ∈ st.visited := by
          by_contra hnv
          exact hcond (by simp [hza, hnv])
        exact h3 hz_vis
      · exact h4 z hz' hza

private lemma bfsExpandFrontier_inv [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (allow : V → Bool) (x : V) (hx : allow x = true) (d : ℕ)
    {st : BFSState V} (hinv : BFSInv G allow x hx d st) :
    let res := (bfsExpandFrontier rep allow d st [] st.frontier).ret
    BFSInv G allow x hx (d + 1) { res.1 with frontier := res.2 } := by
  have hgen : ∀ (fr : List V) (st0 : BFSState V) (next0 : List V),
      (∀ u ∈ fr, ∃ hu : allow u = true,
        (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ = d) →
      next0.Nodup →
      (∀ w ∈ next0, w ∈ st0.visited) →
      (∀ v ∈ st0.visited,
        ∃ hv : allow v = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ d + 1) →
      (∀ v : V, (∃ hv : allow v = true,
        (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ d) → v ∈ st0.visited) →
      (∀ w, w ∈ next0 ↔
        w ∈ st0.visited ∧ ∃ hw : allow w = true,
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨w, hw⟩ = d + 1) →
      (∀ v k, st0.layer v = some k ↔
        v ∈ st0.visited ∧ k ≤ d + 1 ∧ ∃ hv : allow v = true,
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ = k) →
      (∀ v k, st0.layer v = some (k + 1) →
        ∃ p, st0.parent v = some p ∧ st0.layer p = some k ∧ G.Adj p v) →
      let res := (bfsExpandFrontier rep allow d st0 next0 fr).ret
      res.2.Nodup ∧
      (st0.visited ⊆ res.1.visited) ∧
      (∀ u ∈ fr, ∀ w, G.Adj u w → allow w = true → w ∈ res.1.visited) ∧
      (∀ v ∈ res.1.visited,
        ∃ hv : allow v = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ d + 1) ∧
      (∀ w, w ∈ res.2 ↔
        w ∈ res.1.visited ∧ ∃ hw : allow w = true,
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨w, hw⟩ = d + 1) ∧
      (∀ v k, res.1.layer v = some k ↔
        v ∈ res.1.visited ∧ k ≤ d + 1 ∧ ∃ hv : allow v = true,
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ = k) ∧
      (∀ v k, res.1.layer v = some (k + 1) →
        ∃ p, res.1.parent v = some p ∧ res.1.layer p = some k ∧ G.Adj p v) := by
    intro fr
    induction fr with
    | nil =>
      intro st0 next0 _ hnd _ hvsub _ hndist hlay hpar
      exact ⟨hnd, Finset.Subset.refl _, fun _ h ↦ absurd h List.not_mem_nil,
        hvsub, hndist, hlay, hpar⟩
    | cons u us ih =>
      intro st0 next0 hfr hnd hnvis hvsub hvled hndist hlay hpar
      obtain ⟨hu_a, hu_d⟩ := hfr u List.mem_cons_self
      have hscan := bfsScanNbrs_inv (G := G) allow x hx d hu_a hu_d (st := st0) (next := next0)
        (nbrs := rep.adj u) (fun w hw ↦ (rep.mem_adj_iff u w).mp hw) hnd hnvis hvsub hvled
        hndist hlay hpar
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hscan
      simp only [bfsExpandFrontier, charge_ret, seqM_ret]
      have hrec := ih (bfsScanNbrs allow u d st0 next0 (rep.adj u)).ret.1
        (bfsScanNbrs allow u d st0 next0 (rep.adj u)).ret.2
        (fun z hz ↦ hfr z (List.mem_cons_of_mem u hz)) s1 s2 s5 (fun v hv ↦ s3 (hvled v hv))
        s6 s7 s8
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hrec
      refine ⟨r1, s3.trans r2, fun z hz w hzw hwa ↦ ?_, r4, r5, r6, r7⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact r2 (s4 w ((rep.mem_adj_iff z w).mpr hzw) hwa)
      · exact r3 z hz' w hzw hwa
  have hmain := hgen st.frontier st [] (fun u hu ↦ (hinv.mem_frontier_iff u).mp hu)
    List.nodup_nil (fun _ h ↦ absurd h List.not_mem_nil)
    (fun v hv ↦ by
      obtain ⟨hv', hed⟩ := (hinv.mem_visited_iff v).mp hv
      exact ⟨hv', hed.trans (by simp)⟩)
    (fun v hv ↦ (hinv.mem_visited_iff v).mpr hv)
    (fun w ↦ by
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hw ⟨hw', heq⟩
      obtain ⟨_, hle⟩ := (hinv.mem_visited_iff w).mp hw
      have h1 : (d : ℕ∞) + 1 ≤ (d : ℕ∞) := heq ▸ hle
      have h2 : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := by simpa [Nat.cast_add] using h1
      have : d + 1 ≤ d := ENat.natCast_le_natCast.mp h2
      omega)
    (fun v k ↦ by
      rw [hinv.layer_spec v k]
      constructor
      · rintro ⟨hk, hv', heq⟩
        exact ⟨(hinv.mem_visited_iff v).mpr ⟨hv', heq.le.trans (ENat.natCast_le_natCast.mpr hk)⟩,
          by omega, hv', heq⟩
      · rintro ⟨hv, -, hv', heq⟩
        obtain ⟨_, hle⟩ := (hinv.mem_visited_iff v).mp hv
        have : (k : ℕ∞) ≤ (d : ℕ∞) := heq ▸ hle
        exact ⟨ENat.natCast_le_natCast.mp this, hv', heq⟩)
    hinv.parent_spec
  obtain ⟨hnd, hsub, hnbr, hvsub, hndist, hlay, hpar⟩ := hmain
  have hvis_iff : ∀ v : V, v ∈ (bfsExpandFrontier rep allow d st [] st.frontier).ret.1.visited ↔
      ∃ hv : allow v = true,
        (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ ((d + 1 : ℕ) : ℕ∞) := by
    intro v
    refine ⟨hvsub v, ?_⟩
    rintro ⟨hv, hle⟩
    by_cases hle_d : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ (d : ℕ∞)
    · exact hsub ((hinv.mem_visited_iff v).mpr ⟨hv, hle_d⟩)
    · have heq : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ = ((d + 1 : ℕ) : ℕ∞) := by
        have hlt := lt_of_not_ge hle_d
        exact le_antisymm hle (by simpa using Order.add_one_le_of_lt hlt)
      have heq_rev :
          (G.induce {z | allow z = true}).edist ⟨v, hv⟩ ⟨x, hx⟩ = ((d + 1 : ℕ) : ℕ∞) := by
        rw [SimpleGraph.edist_comm]; exact heq
      obtain ⟨p, hp⟩ := (G.induce {z | allow z = true}).exists_walk_of_edist_eq_coe heq_rev
      cases p with
      | nil => simp at hp
      | @cons _ u _ hvu q =>
        simp only [Walk.length_cons] at hp
        have hqlen : q.length = d := by omega
        have hu_le : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ u ≤ (d : ℕ∞) := by
          rw [SimpleGraph.edist_comm]
          exact (SimpleGraph.edist_le q).trans (by simp [hqlen])
        have hu_ge : (d : ℕ∞) ≤ (G.induce {z | allow z = true}).edist ⟨x, hx⟩ u := by
          have htri : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤
              (G.induce {z | allow z = true}).edist ⟨x, hx⟩ u + 1 := by
            calc
              (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩
                ≤ (G.induce {z | allow z = true}).edist ⟨x, hx⟩ u +
                    (G.induce {z | allow z = true}).edist u ⟨v, hv⟩ := SimpleGraph.edist_triangle
              _ = _ := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hvu.symm]
          rw [heq] at htri
          cases hed : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ u with
          | top => exact le_top
          | coe m =>
            rw [hed] at htri
            have h' : ((d + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by simpa using htri
            exact ENat.natCast_le_natCast.mpr (by have := ENat.natCast_le_natCast.mp h'; omega)
        have hu_fr : u.1 ∈ st.frontier :=
          (hinv.mem_frontier_iff u.1).mpr ⟨u.2, le_antisymm hu_le hu_ge⟩
        exact hnbr u.1 hu_fr v hvu.symm hv
  refine ⟨hnd, hvis_iff, ?_, ?_, hpar⟩
  · intro v
    rw [hndist v, hvis_iff v]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.le⟩, h⟩⟩
  · intro v k
    rw [hlay v k, hvis_iff v]
    exact ⟨fun h ↦ h.2, fun ⟨hk, hv, heq⟩ ↦ ⟨⟨hv, heq.le.trans (ENat.natCast_le_natCast.mpr hk)⟩,
      hk, hv, heq⟩⟩

private lemma bfsLoop_inv_and_time [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (allow : V → Bool) (x : V) (hx : allow x = true) :
    ∀ (k d : ℕ) (st : BFSState V), BFSInv G allow x hx d st →
      let res := bfsLoop rep allow k d st
      (∀ v : V, v ∈ res.ret.visited ↔
        ∃ hv : allow v = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ d + k) ∧
      (∀ v : V, ∀ m : ℕ, res.ret.layer v = some m →
        ∃ hv : allow v = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ = m) ∧
      (∀ v : V, ∀ hv : allow v = true,
        (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ d + k →
        ∃ m : ℕ, res.ret.layer v = some m ∧
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ = m) ∧
      (∀ v m, res.ret.layer v = some (m + 1) →
        ∃ p, res.ret.parent v = some p ∧ res.ret.layer p = some m ∧ G.Adj p v) ∧
      res.time ≤ 2 * k + 1 +
        ∑ u ∈ Finset.univ.filter (fun u : V ↦
          ∃ hu : allow u = true,
            d ≤ (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ ∧
            (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ < d + k),
          ((rep.adj u).length + 2) := by
  intro k
  induction k with
  | zero =>
    intro d st hinv
    simp only [bfsLoop]
    refine ⟨fun v ↦ by simpa using hinv.mem_visited_iff v,
      fun v m hm ↦ ((hinv.layer_spec v m).mp hm).2, fun v hv hle ↦ ?_,
      hinv.parent_spec, by simp⟩
    have hne : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top d) (by simpa using hle)
    cases hm : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ with
    | top => exact (hne hm).elim
    | coe m =>
      rw [hm] at hle
      have hmd : m ≤ d := ENat.natCast_le_natCast.mp (by simpa using hle)
      exact ⟨m, (hinv.layer_spec v m).mpr ⟨hmd, hv, hm⟩, rfl⟩
  | succ k ih =>
    intro d st hinv
    simp only [bfsLoop, charge_ret, charge_time]
    split_ifs with hemp
    · have hfr_nil : st.frontier = [] := List.isEmpty_iff.mp hemp
      have hno_d : ∀ v : V, ∀ hv : allow v = true,
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≠ d := by
        intro v hv heq
        have := (hinv.mem_frontier_iff v).mpr ⟨hv, heq⟩
        rw [hfr_nil] at this
        exact List.not_mem_nil this
      have hreach_le_d : ∀ v : V, ∀ hv : allow v = true,
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≤ d + (k + 1) →
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ < d := by
        intro v hv hle
        by_contra hge
        have hge' : (d : ℕ∞) ≤ (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ :=
          le_of_not_gt hge
        have hne : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top (d + (k + 1)))
            (by simpa [Nat.cast_add] using hle)
        cases hm : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ with
        | top => exact (hne hm).elim
        | coe m =>
          rw [hm] at hge'
          have hdm : d ≤ m := ENat.natCast_le_natCast.mp hge'
          obtain ⟨p, hp⟩ := (G.induce {z | allow z = true}).exists_walk_of_edist_eq_coe hm
          obtain ⟨w, hwd, _⟩ := exists_edist_of_le p hm hp hdm
          exact hno_d w.1 w.2 hwd
      refine ⟨fun v ↦ ?_, fun v m hm ↦ ((hinv.layer_spec v m).mp hm).2, fun v hv hle ↦ ?_,
        hinv.parent_spec, by simp; omega⟩
      · rw [hinv.mem_visited_iff v]
        constructor
        · rintro ⟨hv, hle⟩
          exact ⟨hv, hle.trans (by simp)⟩
        · rintro ⟨hv, hle⟩
          exact ⟨hv, le_of_lt (hreach_le_d v hv (by simpa [Nat.cast_add] using hle))⟩
      · have hlt := hreach_le_d v hv (by simpa [Nat.cast_add] using hle)
        have hne : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ ≠ ⊤ :=
          ne_top_of_lt (hlt.trans_le le_top)
        cases hm : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ with
        | top => exact (hne hm).elim
        | coe m =>
          rw [hm] at hlt
          have hmd : m ≤ d := le_of_lt (ENat.natCast_lt_natCast.mp hlt)
          exact ⟨m, (hinv.layer_spec v m).mpr ⟨hmd, hv, hm⟩, rfl⟩
    · simp only [seqM_ret, seqM_time]
      let stNext : BFSState V :=
        { (bfsExpandFrontier rep allow d st [] st.frontier).ret.1 with
          frontier := (bfsExpandFrontier rep allow d st [] st.frontier).ret.2 }
      have hnext_inv : BFSInv G allow x hx (d + 1) stNext :=
        bfsExpandFrontier_inv rep allow x hx d hinv
      have hrec := ih (d + 1) stNext hnext_inv
      obtain ⟨r0, r1, r2, r3, r4⟩ := hrec
      have hadd_eq : ((d + 1 : ℕ) : ℕ∞) + (k : ℕ∞) = (d : ℕ∞) + ((k + 1 : ℕ) : ℕ∞) := by
        push_cast; ring
      refine ⟨fun v ↦ by simpa only [hadd_eq] using r0 v,
        r1, fun v hv hle ↦ r2 v hv (hadd_eq.symm ▸ hle), r3, ?_⟩
      change 1 + ((bfsExpandFrontier rep allow d st [] st.frontier).time +
        (bfsLoop rep allow k (d + 1) stNext).time) ≤ _
      rw [bfsExpandFrontier_time]
      have hfr_sum : (st.frontier.map fun u ↦ (rep.adj u).length + 2).sum =
          ∑ u ∈ Finset.univ.filter (fun u : V ↦
            ∃ hu : allow u = true,
              (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ = d),
            ((rep.adj u).length + 2) := by
        rw [← List.sum_toFinset _ hinv.frontier_nodup]
        congr 1
        ext u
        simp [hinv.mem_frontier_iff u]
      rw [hfr_sum]
      set S₁ := Finset.univ.filter (fun u : V ↦
        ∃ hu : allow u = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ = d)
      set S₂ := Finset.univ.filter (fun u : V ↦
        ∃ hu : allow u = true,
          ((d + 1 : ℕ) : ℕ∞) ≤ (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ ∧
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ < ((d + 1 : ℕ) : ℕ∞) + k)
      set S := Finset.univ.filter (fun u : V ↦
        ∃ hu : allow u = true,
          (d : ℕ∞) ≤ (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ ∧
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ < (d : ℕ∞) + ((k + 1 : ℕ) : ℕ∞))
      have hdisj : Disjoint S₁ S₂ := by
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
        obtain ⟨hu, h1⟩ := (Finset.mem_filter.mp hu₁).2
        obtain ⟨_, h2, -⟩ := (Finset.mem_filter.mp hu₂).2
        rw [h1] at h2
        have := ENat.natCast_le_natCast.mp h2
        omega
      have hsub : S₁ ∪ S₂ ⊆ S := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
        rcases Finset.mem_union.mp hu with hu₁ | hu₂
        · obtain ⟨ha, heq⟩ := (Finset.mem_filter.mp hu₁).2
          refine ⟨ha, heq.ge, ?_⟩
          rw [heq]
          have : (d : ℕ∞) < ((d + (k + 1) : ℕ) : ℕ∞) := ENat.natCast_lt_natCast.mpr (by omega)
          simpa [Nat.cast_add] using this
        · obtain ⟨ha, hlo, hhi⟩ := (Finset.mem_filter.mp hu₂).2
          refine ⟨ha, (ENat.natCast_le_natCast.mpr (Nat.le_succ d)).trans hlo, ?_⟩
          exact hadd_eq ▸ hhi
      have hsum_le : ∑ u ∈ S₁, ((rep.adj u).length + 2) + ∑ u ∈ S₂, ((rep.adj u).length + 2) ≤
          ∑ u ∈ S, ((rep.adj u).length + 2) := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset hsub
      have hr4' : (bfsLoop rep allow k (d + 1) stNext).time ≤
          2 * k + 1 + ∑ u ∈ S₂, ((rep.adj u).length + 2) := r4
      change 1 + (1 + ∑ u ∈ S₁, ((rep.adj u).length + 2) +
        (bfsLoop rep allow k (d + 1) stNext).time) ≤
        2 * (k + 1) + 1 + ∑ u ∈ S, ((rep.adj u).length + 2)
      omega

private lemma reconstructPath_spec {G : SimpleGraph V}
    (allow : V → Bool) (x : V) (hx : allow x = true)
    (layer : V → Option ℕ) (parent : V → Option V)
    (hlay : ∀ v m, layer v = some m →
      ∃ hv : allow v = true, (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨v, hv⟩ = m)
    (hpar : ∀ v m, layer v = some (m + 1) →
      ∃ p, parent v = some p ∧ layer p = some m ∧ G.Adj p v) :
    ∀ (d : ℕ) (v : V) (acc : List V),
      layer v = some d →
      (∀ z ∈ acc, allow z = true) →
      (∀ i : Fin acc.length, ∃ hz : allow acc[i] = true,
        (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨acc[i], hz⟩ = d + 1 + i.val) →
      (∀ (hacc : 0 < acc.length), G.Adj v (acc[0]'hacc)) →
      (∀ i (hi : i + 1 < acc.length), G.Adj (acc[i]'(by omega)) (acc[i + 1]'hi)) →
      let P := (reconstructPath parent d v acc).ret
      P.length = d + 1 + acc.length ∧
      (∀ z ∈ P, allow z = true) ∧
      (∀ i : Fin P.length, ∃ hz : allow P[i] = true,
        (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨P[i], hz⟩ = i.val) ∧
      (∀ i (hi : i + 1 < P.length), G.Adj (P[i]'(by omega)) (P[i + 1]'hi)) ∧
      (∀ (h0 : 0 < P.length), P[0]'h0 = x) ∧
      (acc = [] → ∀ (hlast : d < P.length), P[d]'hlast = v) := by
  intro d
  induction d with
  | zero =>
    intro v acc hv hacc_a hacc_d hhead hchain
    obtain ⟨hv_a, hv_d⟩ := hlay v 0 hv
    have hvx : v = x := by
      rw [Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hv_d
      exact (congrArg Subtype.val hv_d).symm
    subst hvx
    simp only [reconstructPath, List.length_cons]
    refine ⟨by omega, fun z hz ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, fun _ ↦ rfl, fun heq _ ↦ by
      simp [heq]⟩
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · exact hacc_a z hz'
    · cases i using Fin.cases with
      | zero => exact ⟨hx, by simp⟩
      | succ j =>
        obtain ⟨hz, hdz⟩ := hacc_d j
        refine ⟨hz, ?_⟩
        simpa [Nat.zero_add, add_comm] using hdz
    · cases i with
      | zero =>
        have hpos : 0 < acc.length := by omega
        exact hhead hpos
      | succ i' =>
        exact hchain i' (by omega)
  | succ d ih =>
    intro v acc hv hacc_a hacc_d hhead hchain
    obtain ⟨u, hpu, hulay, huv⟩ := hpar v d hv
    obtain ⟨hv_a, hv_d⟩ := hlay v (d + 1) hv
    have hrec := ih u (v :: acc) hulay
      (fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hv_a
        · exact hacc_a z hz')
      (fun i ↦ by
        cases i using Fin.cases with
        | zero => exact ⟨hv_a, by simpa using hv_d⟩
        | succ j =>
          obtain ⟨hz, hdz⟩ := hacc_d j
          exact ⟨hz, by simpa [add_assoc, add_comm, add_left_comm] using hdz⟩)
      (fun _ ↦ huv)
      (fun i hi ↦ by
        cases i with
        | zero =>
          have hpos : 0 < acc.length := by simp at hi; omega
          exact hhead hpos
        | succ i' =>
          exact hchain i' (by simp at hi; omega))
    simp only [reconstructPath, charge_ret, hpu]
    obtain ⟨r1, r2, r3, r4, r5, _⟩ := hrec
    refine ⟨by simp at r1; omega, r2, fun i ↦ by
      simpa [hpu] using r3 ⟨i.val, by simpa [hpu] using i.isLt⟩, r4, r5, fun hnil hlast ↦ ?_⟩
    subst hnil
    have hlast_eq : ∀ (k : ℕ) (w : V) (l : List V),
        l ≠ [] →
        ((reconstructPath parent k w l).ret).getLast? = l.getLast? := by
      intro k
      induction k with
      | zero =>
        intro w l hl
        simp only [reconstructPath]
        cases l with
        | nil => exact (hl rfl).elim
        | cons a as => simp
      | succ k' ihk =>
        intro w l hl
        simp only [reconstructPath, charge_ret]
        cases parent w with
        | none =>
          cases l with
          | nil => exact (hl rfl).elim
          | cons a as => simp
        | some p' =>
          have h1 := ihk p' (w :: l) (List.cons_ne_nil _ _)
          cases l with
          | nil => exact (hl rfl).elim
          | cons a as => simpa using h1
    have hgl := hlast_eq d u [v] (List.cons_ne_nil _ _)
    simp only [List.getLast?_singleton] at hgl
    have hlen_p : (reconstructPath parent d u [v]).ret.length = d + 2 := by
      simpa using r1
    have hgl2 : ((reconstructPath parent d u [v]).ret).getLast? =
        some ((reconstructPath parent d u [v]).ret[d + 1]'hlast) := by
      rw [List.getLast?_eq_getElem?]
      simp [hlen_p]
    rw [hgl2] at hgl
    exact Option.some.inj hgl

private lemma init_bfsInv {G : SimpleGraph V} [DecidableEq V]
    (allow : V → Bool) (x : V) (hx : allow x = true) :
    BFSInv G allow x hx 0
      { visited := {x}
        frontier := [x]
        layer := fun z ↦ if z = x then some 0 else none
        parent := fun _ ↦ none } := by
  refine ⟨List.nodup_singleton x, fun v ↦ ?_, fun v ↦ ?_, fun v k ↦ ?_, fun v k h ↦ ?_⟩
  · simp only [Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero]
    constructor
    · rintro rfl; exact ⟨hx, by simp⟩
    · rintro ⟨hv, hed⟩
      exact (congrArg Subtype.val (SimpleGraph.edist_eq_zero_iff.mp hed)).symm
  · simp only [List.mem_singleton, Nat.cast_zero]
    constructor
    · rintro rfl; exact ⟨hx, by simp⟩
    · rintro ⟨hv, hed⟩
      exact (congrArg Subtype.val (SimpleGraph.edist_eq_zero_iff.mp hed)).symm
  · simp only [Nat.le_zero]
    by_cases hvx : v = x
    · subst hvx
      simp only [ite_true, Option.some.injEq]
      exact ⟨fun h ↦ ⟨h.symm, hx, by simp [← h]⟩, fun ⟨h, _⟩ ↦ h.symm⟩
    · simp only [hvx, ite_false, reduceCtorEq, false_iff, not_and, not_exists]
      intro hk hv hed
      subst hk
      exact hvx (congrArg Subtype.val (SimpleGraph.edist_eq_zero_iff.mp hed)).symm
  · simp at h

private lemma edist_le_card_of_reachable [Fintype V] {G : SimpleGraph V}
    (allow : V → Bool) {x y : V} (hx : allow x = true) (hy : allow y = true)
    (hreach : (G.induce {z | allow z = true}).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ (Fintype.card V : ℕ∞) := by
  classical
  obtain ⟨p⟩ := hreach
  let q := p.toPath
  have hqlen : q.1.length ≤ Fintype.card V := by
    have hnd := q.2.support_nodup
    have hcard : q.1.support.toFinset.card ≤ Fintype.card V :=
      (Finset.card_le_univ _).trans (Fintype.card_subtype_le _)
    rw [List.toFinset_card_of_nodup hnd, Walk.length_support] at hcard
    omega
  exact (SimpleGraph.edist_le q.1).trans (ENat.natCast_le_natCast.mpr hqlen)

/-- Specification and `O(|V| + |E|)` time bound of `timedShortestPath`. -/
theorem timedShortestPath_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (allow : V → Bool) (x y : V) :
    (timedShortestPath rep allow x y).time ≤
      5 * Fintype.card V + 2 * G.edgeFinset.card + 6 ∧
    match (timedShortestPath rep allow x y).ret with
    | none =>
      ∀ (hx : allow x = true) (hy : allow y = true),
        ¬ (G.induce {z | allow z = true}).Reachable ⟨x, hx⟩ ⟨y, hy⟩
    | some P =>
      ∃ (hx : allow x = true) (hy : allow y = true),
        2 ≤ P.length + 1 ∧
        (∀ z ∈ P, allow z = true) ∧
        (∀ i : Fin P.length, ∃ hz : allow P[i] = true,
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨P[i], hz⟩ = i.val) ∧
        (∀ i (hi : i + 1 < P.length), G.Adj (P[i]'(by omega)) (P[i + 1]'hi)) ∧
        (∀ (h0 : 0 < P.length), P[0]'h0 = x) ∧
        (∀ (hl : P.length - 1 < P.length), P[P.length - 1]'hl = y) ∧
        ((P.length - 1 : ℕ) : ℕ∞) =
          (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp only [timedShortestPath, charge_ret, charge_time]
  split_ifs with hxy
  · simp only [Bool.and_eq_true] at hxy
    obtain ⟨hx, hy⟩ := hxy
    set init : BFSState V :=
      { visited := {x}
        frontier := [x]
        layer := fun z ↦ if z = x then some 0 else none
        parent := fun _ ↦ none }
    have hloop := bfsLoop_inv_and_time rep allow x hx (Fintype.card V) 0 init
      (init_bfsInv allow x hx)
    obtain ⟨_, hl1, hl2, hl3, hltime⟩ := hloop
    have hsum_bound : ∑ u ∈ Finset.univ.filter (fun u : V ↦
          ∃ hu : allow u = true,
            ((0 : ℕ) : ℕ∞) ≤ (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ ∧
            (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ <
              ((0 : ℕ) : ℕ∞) + (Fintype.card V : ℕ∞)),
          ((rep.adj u).length + 2) ≤
        2 * G.edgeFinset.card + 2 * Fintype.card V := by
      calc
        _ ≤ ∑ u : V, ((rep.adj u).length + 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = ∑ u : V, (rep.adj u).length + ∑ _u : V, 2 := Finset.sum_add_distrib
        _ = 2 * G.edgeFinset.card + 2 * Fintype.card V := by
          rw [rep.sum_adj_length, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
    simp only [seqM_ret, seqM_time]
    cases hly : (bfsLoop rep allow (Fintype.card V) 0 init).ret.layer y with
    | none =>
      refine ⟨by dsimp only; omega, ?_⟩
      intro hx' hy' hreach
      have hed_le : (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨y, hy⟩ ≤
          ((0 : ℕ) : ℕ∞) + (Fintype.card V : ℕ∞) := by
        simpa using edist_le_card_of_reachable allow hx hy hreach
      obtain ⟨m, hm, _⟩ := hl2 y hy hed_le
      rw [hly] at hm
      cases hm
    | some d =>
      have hd_le : d ≤ Fintype.card V := by
        obtain ⟨hy', hed⟩ := hl1 y d hly
        have hreach : (G.induce {z | allow z = true}).Reachable ⟨x, hx⟩ ⟨y, hy'⟩ :=
          SimpleGraph.reachable_of_edist_ne_top (by rw [hed]; exact ENat.natCast_ne_top d)
        have hle := edist_le_card_of_reachable allow hx hy' hreach
        rw [hed] at hle
        exact ENat.natCast_le_natCast.mp hle
      have hrt := reconstructPath_time_le
        (bfsLoop rep allow (Fintype.card V) 0 init).ret.parent d y []
      have hrec := reconstructPath_spec (G := G) allow x hx
        (bfsLoop rep allow (Fintype.card V) 0 init).ret.layer
        (bfsLoop rep allow (Fintype.card V) 0 init).ret.parent hl1 hl3 d y [] hly
        (fun _ h ↦ absurd h List.not_mem_nil) (fun i ↦ Fin.elim0 i)
        (fun h ↦ by simp at h) (fun _ h ↦ by simp at h)
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrec
      obtain ⟨_, hed_y⟩ := hl1 y d hly
      refine ⟨by simp only [seqM_time]; omega, hx, hy, by simp at r1; omega, r2, r3, r4, r5, ?_, ?_⟩
      · intro hl
        have hlen : (reconstructPath (bfsLoop rep allow (Fintype.card V) 0 init).ret.parent d y
            []).ret.length = d + 1 := by simpa using r1
        have heq_idx : (reconstructPath (bfsLoop rep allow (Fintype.card V) 0 init).ret.parent d y
            []).ret.length - 1 = d := by omega
        have := r6 rfl (by omega)
        simpa [heq_idx] using this
      · have hlen : (reconstructPath (bfsLoop rep allow (Fintype.card V) 0 init).ret.parent d y
            []).ret.length = d + 1 := by simpa using r1
        have heq_idx : (reconstructPath (bfsLoop rep allow (Fintype.card V) 0 init).ret.parent d y
            []).ret.length - 1 = d := by omega
        rw [heq_idx, hed_y]
  · refine ⟨by simp, fun hx hy _ ↦ hxy (by simp [hx, hy])⟩

/-- Step-counted BFS returning the connected component of `x` inside `G[allow]`, running in time
`O(|V| + |E|)`. -/
def timedReachable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (allow : V → Bool) (x : V) : TimeM ℕ (Finset V) :=
  charge 1 <|
    if allow x then
      let init : BFSState V :=
        { visited := {x}
          frontier := [x]
          layer := fun z ↦ if z = x then some 0 else none
          parent := fun _ ↦ none }
      seqM (bfsLoop rep allow (Fintype.card V) 0 init) fun st ↦ ⟨st.visited, 1⟩
    else
      ⟨∅, 0⟩

/-- Specification and `O(|V| + |E|)` time bound of `timedReachable`. -/
theorem timedReachable_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (allow : V → Bool) (x : V) :
    (timedReachable rep allow x).time ≤ 4 * Fintype.card V + 2 * G.edgeFinset.card + 4 ∧
    (∀ v : V, v ∈ (timedReachable rep allow x).ret ↔
      ∃ (hx : allow x = true) (hv : allow v = true),
        (G.induce {z | allow z = true}).Reachable ⟨x, hx⟩ ⟨v, hv⟩) := by
  simp only [timedReachable, charge_ret, charge_time]
  split_ifs with hx
  · simp only [seqM_ret, seqM_time]
    set init : BFSState V :=
      { visited := {x}
        frontier := [x]
        layer := fun z ↦ if z = x then some 0 else none
        parent := fun _ ↦ none }
    have hloop := bfsLoop_inv_and_time rep allow x hx (Fintype.card V) 0 init
      (init_bfsInv allow x hx)
    obtain ⟨hl0, _, _, _, hltime⟩ := hloop
    have hsum_bound : ∑ u ∈ Finset.univ.filter (fun u : V ↦
          ∃ hu : allow u = true,
            ((0 : ℕ) : ℕ∞) ≤ (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ ∧
            (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨u, hu⟩ <
              ((0 : ℕ) : ℕ∞) + (Fintype.card V : ℕ∞)),
          ((rep.adj u).length + 2) ≤
        2 * G.edgeFinset.card + 2 * Fintype.card V := by
      calc
        _ ≤ ∑ u : V, ((rep.adj u).length + 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = ∑ u : V, (rep.adj u).length + ∑ _u : V, 2 := Finset.sum_add_distrib
        _ = 2 * G.edgeFinset.card + 2 * Fintype.card V := by
          rw [rep.sum_adj_length, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
    refine ⟨by omega, fun v ↦ ?_⟩
    rw [hl0 v]
    constructor
    · rintro ⟨hv, hle⟩
      exact ⟨hx, hv, SimpleGraph.reachable_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (by simpa using hle))⟩
    · rintro ⟨_, hv, hreach⟩
      exact ⟨hv, by simpa using edist_le_card_of_reachable allow hx hv hreach⟩
  · refine ⟨by simp, fun v ↦ ?_⟩
    simp [hx]

/-- Auxiliary loop collecting connected components of `G[allow]`. -/
private def componentsLoop [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (allow : V → Bool) :
    List V → Finset V → List (Finset V) → TimeM ℕ (List (Finset V))
  | [], _, acc => ⟨acc, 1⟩
  | v :: vs, seen, acc =>
    charge 1 <|
      if allow v && decide (v ∉ seen) then
        seqM (timedReachable rep allow v) fun comp ↦
          componentsLoop rep allow vs (seen ∪ comp) (comp :: acc)
      else
        componentsLoop rep allow vs seen acc

/-- Step-counted connected-component decomposition of `G[allow]` in polynomial time
`O(|V| · (|V| + |E|))`. -/
def timedComponents [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (allow : V → Bool) : TimeM ℕ (List (Finset V)) :=
  componentsLoop rep allow rep.verts ∅ []

private def IsAllowComp (G : SimpleGraph V) (allow : V → Bool) (C : Finset V) : Prop :=
  C.Nonempty ∧
  (∀ z ∈ C, allow z = true) ∧
  ∀ u, ∀ hu : u ∈ C, ∀ w, ∀ hw : allow w = true,
    ∀ hsub : ∀ z ∈ C, allow z = true,
      ((G.induce {z | allow z = true}).Reachable ⟨u, hsub u hu⟩ ⟨w, hw⟩ ↔ w ∈ C)

private lemma component_connected_of_closed {G : SimpleGraph V} (allow : V → Bool)
    {C : Finset V} (hC : IsAllowComp G allow C) :
    (G.induce (C : Set V)).Connected := by
  obtain ⟨hne, hsub, hreach⟩ := hC
  rw [connected_iff]
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨hne.choose, hne.choose_spec⟩⟩⟩
  have huv : (G.induce {z | allow z = true}).Reachable ⟨u, hsub u hu⟩ ⟨v, hsub v hv⟩ :=
    (hreach u hu v (hsub v hv) hsub).mpr hv
  obtain ⟨p⟩ := huv
  have hlift : ∀ {a b : {z | allow z = true}} (q : (G.induce {z | allow z = true}).Walk a b),
      ∀ (ha : a.1 ∈ C), (G.induce (C : Set V)).Reachable ⟨a.1, ha⟩
        ⟨b.1, (hreach a.1 ha b.1 b.2 hsub).mp ⟨q⟩⟩ := by
    intro a b q
    induction q with
    | nil => intro ha; exact Reachable.refl _
    | @cons x y z hxy r ih =>
      intro hx
      have hy : y.1 ∈ C := (hreach x.1 hx y.1 y.2 hsub).mp hxy.reachable
      have hstep : (G.induce (C : Set V)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hxy
      exact hstep.reachable.trans (ih hy)
  exact hlift p hu

/-- Specification and polynomial time bound of `timedComponents`. -/
theorem timedComponents_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (allow : V → Bool) :
    let res := timedComponents rep allow
    res.time ≤ Fintype.card V * (4 * Fintype.card V + 2 * G.edgeFinset.card + 5) + 1 ∧
    res.ret.length ≤ Fintype.card V ∧
    res.ret.Pairwise Disjoint ∧
    (∀ C ∈ res.ret,
      C.Nonempty ∧
      (∀ z ∈ C, allow z = true) ∧
      (G.induce (C : Set V)).Connected ∧
      (∀ u ∈ C, ∀ w, allow w = true → G.Adj u w → w ∈ C)) ∧
    (∀ v : V, allow v = true → ∃ C ∈ res.ret, v ∈ C) := by
  have hloop : ∀ (vs : List V) (seen : Finset V) (acc : List (Finset V)),
      acc.Pairwise Disjoint →
      (∀ C ∈ acc, IsAllowComp G allow C) →
      (∀ z, z ∈ seen ↔ ∃ C ∈ acc, z ∈ C) →
      let res := componentsLoop rep allow vs seen acc
      res.time ≤ vs.length * (4 * Fintype.card V + 2 * G.edgeFinset.card + 5) + 1 ∧
      res.ret.length ≤ acc.length + vs.length ∧
      res.ret.Pairwise Disjoint ∧
      (∀ C ∈ res.ret, IsAllowComp G allow C) ∧
      (∀ v, (v ∈ seen ∨ (v ∈ vs ∧ allow v = true)) → ∃ C ∈ res.ret, v ∈ C) := by
    intro vs
    induction vs with
    | nil =>
      intro seen acc hpw hacc hseen
      refine ⟨by simp [componentsLoop], by simp [componentsLoop], hpw, hacc, fun v hv ↦ ?_⟩
      rcases hv with h1 | ⟨h2, _⟩
      · exact (hseen v).mp h1
      · exact absurd h2 List.not_mem_nil
    | cons v vs ih =>
      intro seen acc hpw hacc hseen
      simp only [componentsLoop, charge_ret, charge_time, List.length_cons]
      split_ifs with hcond
      · simp only [seqM_ret, seqM_time]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨hv_a, hv_ns⟩ := hcond
        have htr := timedReachable_spec rep allow v
        set comp := (timedReachable rep allow v).ret
        have hcomp_mem : ∀ w, w ∈ comp ↔ ∃ hw : allow w = true,
            (G.induce {z | allow z = true}).Reachable ⟨v, hv_a⟩ ⟨w, hw⟩ := fun w ↦ by
          rw [htr.2 w]
          exact ⟨fun ⟨_, hw, hr⟩ ↦ ⟨hw, hr⟩, fun ⟨hw, hr⟩ ↦ ⟨hv_a, hw, hr⟩⟩
        have hv_comp : v ∈ comp := (hcomp_mem v).mpr ⟨hv_a, Reachable.refl _⟩
        have hcomp_sub : ∀ z ∈ comp, allow z = true := fun z hz ↦ ((hcomp_mem z).mp hz).1
        have hcomp_iso : IsAllowComp G allow comp := by
          refine ⟨⟨v, hv_comp⟩, hcomp_sub, fun u hu w hw _ ↦ ?_⟩
          obtain ⟨_, hvu⟩ := (hcomp_mem u).mp hu
          rw [hcomp_mem w]
          exact ⟨fun huw ↦ ⟨hw, hvu.trans huw⟩, fun ⟨_, hvw⟩ ↦ hvu.symm.trans hvw⟩
        have hpw' : (comp :: acc).Pairwise Disjoint := by
          refine List.pairwise_cons.mpr ⟨fun C hC ↦ ?_, hpw⟩
          refine Finset.disjoint_left.mpr fun z hzc hzC ↦ ?_
          obtain ⟨_, hCsub, hCreach⟩ := hacc C hC
          obtain ⟨_, hvz⟩ := (hcomp_mem z).mp hzc
          have hvC : v ∈ C := (hCreach z hzC v hv_a hCsub).mp hvz.symm
          exact hv_ns ((hseen v).mpr ⟨C, hC, hvC⟩)
        have hacc' : ∀ C ∈ comp :: acc, IsAllowComp G allow C := by
          intro C hC
          rcases List.mem_cons.mp hC with rfl | hC'
          · exact hcomp_iso
          · exact hacc C hC'
        have hseen' : ∀ z, z ∈ seen ∪ comp ↔ ∃ C ∈ comp :: acc, z ∈ C := by
          intro z
          simp only [Finset.mem_union, hseen z, List.mem_cons, exists_eq_or_imp]
          exact or_comm
        have hrec := ih (seen ∪ comp) (comp :: acc) hpw' hacc' hseen'
        obtain ⟨rt, rlen, rpw, racc, rcov⟩ := hrec
        refine ⟨?_, by simp at rlen; omega, rpw, racc, fun w hw ↦ ?_⟩
        · have ht := htr.1
          change 1 + ((timedReachable rep allow v).time +
            (componentsLoop rep allow vs (seen ∪ comp) (comp :: acc)).time) ≤ _
          nlinarith
        · refine rcov w ?_
          rcases hw with hs | ⟨hm, hwa⟩
          · exact Or.inl (Finset.mem_union_left comp hs)
          · rcases List.mem_cons.mp hm with rfl | hvs
            · exact Or.inl (Finset.mem_union_right seen hv_comp)
            · exact Or.inr ⟨hvs, hwa⟩
      · have hrec := ih seen acc hpw hacc hseen
        obtain ⟨rt, rlen, rpw, racc, rcov⟩ := hrec
        refine ⟨by nlinarith, by omega, rpw, racc, fun w hw ↦ ?_⟩
        refine rcov w ?_
        rcases hw with hs | ⟨hm, hwa⟩
        · exact Or.inl hs
        · rcases List.mem_cons.mp hm with rfl | hvs
          · left
            by_contra hns
            exact hcond (by simp [hwa, hns])
          · exact Or.inr ⟨hvs, hwa⟩
  have hmain := hloop rep.verts ∅ [] List.Pairwise.nil
    (fun _ h ↦ absurd h List.not_mem_nil) (fun z ↦ by simp)
  obtain ⟨ht, hlen, hpw, hacc, hcov⟩ := hmain
  rw [rep.verts_length] at ht hlen
  dsimp only [timedComponents]
  refine ⟨ht, by simpa using hlen, hpw, fun C hC ↦ ?_,
    fun v hv ↦ hcov v (Or.inr ⟨rep.mem_verts v, hv⟩)⟩
  obtain ⟨hne, hsub, hreach⟩ := hacc C hC
  refine ⟨hne, hsub, component_connected_of_closed allow (hacc C hC), fun u hu w hw hadj ↦ ?_⟩
  exact (hreach u hu w hw hsub).mp (SimpleGraph.Adj.reachable
    (show (G.induce {z | allow z = true}).Adj ⟨u, hsub u hu⟩ ⟨w, hw⟩ from hadj))

end BFS

end Papers.arxiv_2602_18317

end
