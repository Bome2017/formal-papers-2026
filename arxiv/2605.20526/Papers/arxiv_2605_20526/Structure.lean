module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "An $O(n^5)$-Time
   Algorithm for Optimal Broadcast Domination", arXiv:2605.20526,
   https://arxiv.org/abs/2605.20526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20526.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Structural theorems for optimal broadcast domination

Unconditional proofs (under standard Lean axioms) of the classical structural results from
Section 2 of Kleitos Papadopoulos, *An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination*
(`arXiv:2605.20526`): Dunbar et al. (2006) on efficiency and Heggernes–Lokshtanov (2006) on
path/cycle domination graphs and peeling a broadcast ball.

## Main results

* `isPathGraph_or_isCycleGraph_of_connected_degree_le_two`: every finite connected graph of
  maximum degree at most two is a path graph or a cycle graph.
* `exists_efficient_optimal_broadcast` (`lem:efficient-optimum`, Dunbar et al. 2006): every
  connected graph on at least two vertices has an efficient optimal broadcast domination.
* `exists_path_or_cycle_optimal_broadcast` (`thm:HLstructure`, Heggernes–Lokshtanov 2006):
  every connected graph on at least two vertices has an efficient optimal broadcast whose
  domination graph is a path or a cycle.
* `exists_peel_optimal_broadcast` (`cor:peel`, Heggernes–Lokshtanov 2006, Corollary 3.5):
  every connected graph on at least two vertices has an efficient optimal broadcast `f` and an
  active vertex `x` such that `G[V \ B_G(x, f(x))]` is either empty, or connected with
  `γ_b(G') = γ_path(G')`.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph

section DegreeLeTwo

/-- Helper: every walk starting inside `S` and ending outside `S` crosses `S` via some edge. -/
private lemma exists_adj_across_cut {W : Type*} {H : SimpleGraph W} {S : Set W}
    {a b : W} (w : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, H.Adj x y := by
  induction w with
  | nil => exact absurd ha hb
  | @cons u v c hadj tail ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

/-- Helper: adjacent vertices along a walk `w` at indices `k` and `k + 1`. -/
private lemma walk_adj_succ {W : Type*} {H : SimpleGraph W} {a b : W} (w : H.Walk a b) :
    ∀ k < w.length, H.Adj (w.getVert k) (w.getVert (k + 1)) := by
  induction w with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | @cons u v c hadj tail ih =>
    intro k hk
    cases k with
    | zero => simpa [Walk.getVert_zero] using hadj
    | succ k' => exact ih k' (by simpa using hk)

/-- Helper: `getVert` is injective on `Fin (w.length + 1)` when `w.IsPath`. -/
private lemma walk_getVert_injective_of_isPath {W : Type*} {H : SimpleGraph W} {a b : W}
    {w : H.Walk a b} (hw : w.IsPath) :
    Function.Injective (fun i : Fin (w.length + 1) => w.getVert i.1) := by
  intro i j hij
  dsimp only at hij
  have hnodup : w.support.Nodup := hw.support_nodup
  have hlen : w.support.length = w.length + 1 := Walk.length_support w
  have hi : w.getVert i.1 = w.support[i.1]'(by omega) := by
    have h := congrFun (Walk.getVert_comp_val_eq_get_support w) (Fin.cast hlen.symm i)
    simpa using h
  have hj : w.getVert j.1 = w.support[j.1]'(by omega) := by
    have h := congrFun (Walk.getVert_comp_val_eq_get_support w) (Fin.cast hlen.symm j)
    simpa using h
  rw [hi, hj] at hij
  have heq : i.1 = j.1 := (List.Nodup.getElem_inj_iff hnodup).mp hij
  exact Fin.ext heq

/-- Helper: every element of `w.support` is `w.getVert i` for some `i : Fin (w.length + 1)`. -/
private lemma mem_support_iff_exists_getVert {W : Type*} {H : SimpleGraph W} {a b : W}
    (w : H.Walk a b) (x : W) :
    x ∈ w.support ↔ ∃ i : Fin (w.length + 1), w.getVert i.1 = x := by
  have hlen : w.support.length = w.length + 1 := Walk.length_support w
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    refine ⟨⟨i, by omega⟩, ?_⟩
    have h := congrFun (Walk.getVert_comp_val_eq_get_support w) ⟨i, hi⟩
    simpa using h
  · rintro ⟨i, rfl⟩
    exact Walk.getVert_mem_support w i.1

/-- Helper: in a graph with every vertex of degree at most 2, a vertex cannot have 3 distinct
neighbors. -/
private lemma not_three_distinct_neighbors {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hdeg : ∀ v : W, H.degree v ≤ 2) {x y₁ y₂ y₃ : W}
    (h1 : H.Adj x y₁) (h2 : H.Adj x y₂) (h3 : H.Adj x y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : False := by
  classical
  have hsub : ({y₁, y₂, y₃} : Finset W) ⊆ H.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({y₁, y₂, y₃} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hle : 3 ≤ H.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard]
    exact Finset.card_le_card hsub
  have := hdeg x
  omega

/-- Every finite connected simple graph in which every vertex has degree at most `2` is either
a path graph or a cycle graph. -/
theorem isPathGraph_or_isCycleGraph_of_connected_degree_le_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ v : W, H.degree v ≤ 2) :
    IsPathGraph H ∨ IsCycleGraph H := by
  classical
  have : Nonempty W := hconn.nonempty
  obtain ⟨v₀⟩ := hconn.nonempty
  let S_len : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter
    fun k => ∃ a b : W, ∃ w : H.Walk a b, w.IsPath ∧ w.length = k
  have h0_mem : 0 ∈ S_len := by
    simp only [S_len, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos _, v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
  let L : ℕ := S_len.max' ⟨0, h0_mem⟩
  have hL_mem : L ∈ S_len := Finset.max'_mem S_len ⟨0, h0_mem⟩
  have hL_max : ∀ (a b : W) (w : H.Walk a b), w.IsPath → w.length ≤ L := by
    intro a b w hw
    have hlt : w.length < Fintype.card W := by
      have hcard := hw.support_nodup.length_le_card
      rw [Walk.length_support] at hcard
      omega
    have hmem : w.length ∈ S_len := by
      simp only [S_len, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, a, b, w, hw, rfl⟩
    exact Finset.le_max' S_len _ hmem
  simp only [S_len, Finset.mem_filter, Finset.mem_range] at hL_mem
  obtain ⟨_, a, b, w, hw, hwlen⟩ := hL_mem
  have hinj : Function.Injective (fun i : Fin (w.length + 1) => w.getVert i.1) :=
    walk_getVert_injective_of_isPath hw
  have hinternal : ∀ (i : Fin (w.length + 1)), 0 < i.1 → i.1 < w.length →
      ∀ y : W, H.Adj (w.getVert i.1) y →
        y = w.getVert (i.1 - 1) ∨ y = w.getVert (i.1 + 1) := by
    intro i hi0 hiL y hy
    by_contra hnot
    push Not at hnot
    obtain ⟨hne1, hne2⟩ := hnot
    have hadj1 : H.Adj (w.getVert i.1) (w.getVert (i.1 - 1)) := by
      have h := walk_adj_succ w (i.1 - 1) (by omega)
      have hsub : i.1 - 1 + 1 = i.1 := by omega
      rw [hsub] at h
      exact h.symm
    have hadj2 : H.Adj (w.getVert i.1) (w.getVert (i.1 + 1)) := walk_adj_succ w i.1 hiL
    have hne12 : w.getVert (i.1 - 1) ≠ w.getVert (i.1 + 1) := by
      intro heq
      have hfi : (⟨i.1 - 1, by omega⟩ : Fin (w.length + 1)) = ⟨i.1 + 1, by omega⟩ := hinj heq
      simp only [Fin.mk.injEq] at hfi
      omega
    exact not_three_distinct_neighbors hdeg hadj1 hadj2 hy hne12 (Ne.symm hne1) (Ne.symm hne2)
  have hsurj : Function.Surjective (fun i : Fin (w.length + 1) => w.getVert i.1) := by
    intro z
    rw [← mem_support_iff_exists_getVert]
    by_contra hz
    obtain ⟨p⟩ := hconn a z
    let Ssupp : Set W := {u : W | u ∈ w.support}
    have haS : a ∈ Ssupp := Walk.start_mem_support w
    have hzS : z ∉ Ssupp := hz
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_across_cut p haS hzS
    obtain ⟨i, rfl⟩ := (mem_support_iff_exists_getVert w x).mp hx
    by_cases hi0 : i.1 = 0
    · have hxa : w.getVert i.1 = a := by rw [hi0, Walk.getVert_zero]
      rw [hxa] at hxy
      let w' : H.Walk y b := .cons hxy.symm w
      have hw' : w'.IsPath := Walk.IsPath.cons hw hy
      have hle := hL_max y b w' hw'
      have : w'.length = w.length + 1 := rfl
      omega
    · by_cases hiL : i.1 = w.length
      · have hxb : w.getVert i.1 = b := by rw [hiL, Walk.getVert_length]
        rw [hxb] at hxy
        let w' : H.Walk a y := w.concat hxy
        have hw' : w'.IsPath := hw.concat hy hxy
        have hle := hL_max a y w' hw'
        rw [Walk.length_concat] at hle
        omega
      · have hor := hinternal i (by omega) (by omega) y hxy
        rcases hor with rfl | rfl
        · exact hy ((mem_support_iff_exists_getVert w _).mpr ⟨⟨i.1 - 1, by omega⟩, rfl⟩)
        · exact hy ((mem_support_iff_exists_getVert w _).mpr ⟨⟨i.1 + 1, by omega⟩, rfl⟩)
  let e : Fin (w.length + 1) ≃ W := Equiv.ofBijective (fun i => w.getVert i.1) ⟨hinj, hsurj⟩
  have he_apply : ∀ i : Fin (w.length + 1), e i = w.getVert i.1 := fun _ => rfl
  by_cases hcycle : 2 ≤ w.length ∧ H.Adj a b
  · right
    rw [isCycleGraph_iff]
    refine ⟨w.length + 1, by omega, ⟨?_⟩⟩
    have hadj_iff : ∀ i j : Fin (w.length + 1),
        H.Adj (e i) (e j) ↔ (SimpleGraph.cycleGraph (w.length + 1)).Adj i j := by
      intro i j
      rw [SimpleGraph.cycleGraph_adj', he_apply, he_apply]
      have hdiff_iff :
          (i - j).1 = 1 ∨ (j - i).1 = 1 ↔
            (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨
              (i.1 = 0 ∧ j.1 = w.length) ∨ (i.1 = w.length ∧ j.1 = 0)) := by
        have hsub : ∀ x y : Fin (w.length + 1),
            (x - y).1 = 1 ↔ y.1 + 1 = x.1 ∨ (x.1 = 0 ∧ y.1 = w.length) := by
          intro x y
          rw [Fin.val_sub]
          by_cases hxy : y.1 ≤ x.1
          · have hmod : (w.length + 1 - y.1 + x.1) % (w.length + 1) = x.1 - y.1 := by
              have : w.length + 1 - y.1 + x.1 = (x.1 - y.1) + (w.length + 1) := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            omega
          · have hmod : (w.length + 1 - y.1 + x.1) % (w.length + 1) =
                w.length + 1 - y.1 + x.1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod]
            omega
        rw [hsub i j, hsub j i]
        tauto
      rw [hdiff_iff]
      constructor
      · intro hadj
        by_cases hi0 : i.1 = 0
        · by_cases hj0 : j.1 = 0
          · exact absurd (by rw [hi0, hj0]) hadj.ne
          · by_cases hjL : j.1 = w.length
            · right; right; left; exact ⟨hi0, hjL⟩
            · have hor := hinternal j (by omega) (by omega) (w.getVert i.1) hadj.symm
              rcases hor with heq | heq
              · have hfi : i = ⟨j.1 - 1, by omega⟩ := hinj heq
                have : i.1 = j.1 - 1 := congrArg Fin.val hfi
                left; omega
              · have hfi : i = ⟨j.1 + 1, by omega⟩ := hinj heq
                have : i.1 = j.1 + 1 := congrArg Fin.val hfi
                omega
        · by_cases hiL : i.1 = w.length
          · by_cases hj0 : j.1 = 0
            · right; right; right; exact ⟨hiL, hj0⟩
            · by_cases hjL : j.1 = w.length
              · exact absurd (by rw [hiL, hjL]) hadj.ne
              · have hor := hinternal j (by omega) (by omega) (w.getVert i.1) hadj.symm
                rcases hor with heq | heq
                · have hfi : i = ⟨j.1 - 1, by omega⟩ := hinj heq
                  have : i.1 = j.1 - 1 := congrArg Fin.val hfi
                  omega
                · have hfi : i = ⟨j.1 + 1, by omega⟩ := hinj heq
                  have : i.1 = j.1 + 1 := congrArg Fin.val hfi
                  right; left; omega
          · have hor := hinternal i (by omega) (by omega) (w.getVert j.1) hadj
            rcases hor with heq | heq
            · have hfj : j = ⟨i.1 - 1, by omega⟩ := hinj heq
              have : j.1 = i.1 - 1 := congrArg Fin.val hfj
              right; left; omega
            · have hfj : j = ⟨i.1 + 1, by omega⟩ := hinj heq
              have : j.1 = i.1 + 1 := congrArg Fin.val hfj
              left; omega
      · rintro (h1 | h2 | ⟨hi0, hjL⟩ | ⟨hiL, hj0⟩)
        · rw [← h1]; exact walk_adj_succ w i.1 (by omega)
        · rw [← h2]; exact (walk_adj_succ w j.1 (by omega)).symm
        · rw [hi0, hjL, Walk.getVert_zero, Walk.getVert_length]; exact hcycle.2
        · rw [hiL, hj0, Walk.getVert_zero, Walk.getVert_length]; exact hcycle.2.symm
    exact ({ toEquiv := e, map_rel_iff' := fun {i j} => hadj_iff i j } :
      SimpleGraph.cycleGraph (w.length + 1) ≃g H).symm
  · left
    rw [isPathGraph_iff]
    refine ⟨w.length + 1, Nat.succ_pos _, ⟨?_⟩⟩
    have hadj_iff : ∀ i j : Fin (w.length + 1),
        H.Adj (e i) (e j) ↔ (SimpleGraph.pathGraph (w.length + 1)).Adj i j := by
      intro i j
      rw [SimpleGraph.pathGraph_adj, he_apply, he_apply]
      constructor
      · intro hadj
        by_cases hi0 : i.1 = 0
        · by_cases hj0 : j.1 = 0
          · exact absurd (by rw [hi0, hj0]) hadj.ne
          · by_cases hjL : j.1 = w.length
            · by_cases hL1 : w.length = 1
              · left; omega
              · have hge2 : 2 ≤ w.length := by omega
                rw [hi0, hjL, Walk.getVert_zero, Walk.getVert_length] at hadj
                exact absurd ⟨hge2, hadj⟩ hcycle
            · have hor := hinternal j (by omega) (by omega) (w.getVert i.1) hadj.symm
              rcases hor with heq | heq
              · have hfi : i = ⟨j.1 - 1, by omega⟩ := hinj heq
                have : i.1 = j.1 - 1 := congrArg Fin.val hfi
                left; omega
              · have hfi : i = ⟨j.1 + 1, by omega⟩ := hinj heq
                have : i.1 = j.1 + 1 := congrArg Fin.val hfi
                omega
        · by_cases hiL : i.1 = w.length
          · by_cases hj0 : j.1 = 0
            · by_cases hL1 : w.length = 1
              · right; omega
              · have hge2 : 2 ≤ w.length := by omega
                rw [hiL, hj0, Walk.getVert_zero, Walk.getVert_length] at hadj
                exact absurd ⟨hge2, hadj.symm⟩ hcycle
            · by_cases hjL : j.1 = w.length
              · exact absurd (by rw [hiL, hjL]) hadj.ne
              · have hor := hinternal j (by omega) (by omega) (w.getVert i.1) hadj.symm
                rcases hor with heq | heq
                · have hfi : i = ⟨j.1 - 1, by omega⟩ := hinj heq
                  have : i.1 = j.1 - 1 := congrArg Fin.val hfi
                  omega
                · have hfi : i = ⟨j.1 + 1, by omega⟩ := hinj heq
                  have : i.1 = j.1 + 1 := congrArg Fin.val hfi
                  right; omega
          · have hor := hinternal i (by omega) (by omega) (w.getVert j.1) hadj
            rcases hor with heq | heq
            · have hfj : j = ⟨i.1 - 1, by omega⟩ := hinj heq
              have : j.1 = i.1 - 1 := congrArg Fin.val hfj
              right; omega
            · have hfj : j = ⟨i.1 + 1, by omega⟩ := hinj heq
              have : j.1 = i.1 + 1 := congrArg Fin.val hfj
              left; omega
      · rintro (h1 | h2)
        · rw [← h1]; exact walk_adj_succ w i.1 (by omega)
        · rw [← h2]; exact (walk_adj_succ w j.1 (by omega)).symm
    exact ({ toEquiv := e, map_rel_iff' := fun {i j} => hadj_iff i j } :
      SimpleGraph.pathGraph (w.length + 1) ≃g H).symm

end DegreeLeTwo

section StructureTheorems

variable {V : Type*}

/-- Helper: any function `f : V → ℕ` whose cost equals `γ_b(G)` satisfies `f v ≤ G.diam`. -/
private lemma le_diam_of_cost_eq [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {f : V → ℕ} (hcost : broadcastCost f = broadcastDominationNumber G)
    (v : V) : f v ≤ G.diam := by
  calc
    f v ≤ broadcastCost f := apply_le_broadcastCost f v
    _ = broadcastDominationNumber G := hcost
    _ ≤ graphRadius G := broadcastDominationNumber_le_radius hG
    _ ≤ G.diam := graphRadius_le_diam hG

/-- Helper: picking a vertex `w` at distance `k ≤ G.dist a b` along a shortest `a`-`b` walk
satisfies `G.dist a w ≤ k` and `G.dist w b ≤ G.dist a b - k`. -/
private lemma exists_vertex_on_shortest_walk {G : SimpleGraph V} (hG : G.Connected)
    (a b : V) (k : ℕ) (hk : k ≤ G.dist a b) :
    ∃ w : V, G.dist a w ≤ k ∧ G.dist w b ≤ G.dist a b - k := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  have hk' : k ≤ p.length := hp.symm ▸ hk
  have hsplit : ∀ {u v : V} (q : G.Walk u v) (m : ℕ), m ≤ q.length →
      G.dist u (q.getVert m) ≤ m ∧ G.dist (q.getVert m) v ≤ q.length - m := by
    intro u v q
    induction q with
    | nil =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      simp
    | @cons x y z hadj tail ih =>
      intro m hm
      cases m with
      | zero =>
        exact ⟨by simp, by simpa using SimpleGraph.dist_le (.cons hadj tail)⟩
      | succ m' =>
        have hm' : m' ≤ tail.length := by simpa using hm
        obtain ⟨h1, h2⟩ := ih m' hm'
        refine ⟨?_, ?_⟩
        · calc
            G.dist x (tail.getVert m')
                ≤ G.dist x y + G.dist y (tail.getVert m') := hG.dist_triangle
            _ = 1 + G.dist y (tail.getVert m') := by rw [dist_eq_one_iff_adj.mpr hadj]
            _ ≤ 1 + m' := Nat.add_le_add_left h1 1
            _ = m' + 1 := by omega
        · simpa [Walk.getVert_cons_succ, Walk.length_cons] using h2
  obtain ⟨h1, h2⟩ := hsplit p k hk'
  exact ⟨p.getVert k, h1, hp ▸ h2⟩

/-- Helper: count of active vertices `|V_f|`. -/
private def activeCount [Fintype V] (f : V → ℕ) : ℕ :=
  (Finset.univ.filter fun v : V => 0 < f v).card

/-- Helper: merging a finset `S` of at least 2 active vertices into a single center `w`
preserves cost, strictly decreases `activeCount`, and dominates all vertices previously dominated
by `f` provided `B(w, ∑_{u ∈ S} f(u))` covers `⋃_{u ∈ S} B(u, f(u))`. -/
private lemma merge_finset_reduces_activeCount [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {f : V → ℕ}
    (hf : IsOptimalBroadcast G f) {S : Finset V} (hS_card : 2 ≤ S.card)
    (hS_act : ∀ u ∈ S, 0 < f u) {w : V}
    (hcov : ∀ u ∈ S, closedBall G u (f u) ⊆ closedBall G w (∑ u ∈ S, f u)) :
    ∃ f' : V → ℕ, IsOptimalBroadcast G f' ∧ activeCount f' < activeCount f := by
  classical
  let P : ℕ := ∑ u ∈ S, f u
  let f' : V → ℕ := fun z =>
    if z = w then (if w ∈ S then P else f w + P)
    else if z ∈ S then 0 else f z
  have hP_pos : 0 < P := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact lt_of_lt_of_le (hS_act u hu) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu)
  have hcost : broadcastCost f' = broadcastCost f := by
    rw [broadcastCost_eq_sum, broadcastCost_eq_sum]
    by_cases hwS : w ∈ S
    · have h1 : ∑ z : V, f' z =
          (∑ z ∈ S, f' z) + ∑ z ∈ Sᶜ, f' z := (Finset.sum_add_sum_compl S f').symm
      have h2 : ∑ z : V, f z =
          (∑ z ∈ S, f z) + ∑ z ∈ Sᶜ, f z := (Finset.sum_add_sum_compl S f).symm
      rw [h1, h2]
      have hS_eq : ∑ z ∈ S, f' z = P := by
        rw [Finset.sum_eq_single w]
        · simp [f', hwS]
        · intro z hz hzw
          simp [f', hzw, hz]
        · intro hw
          exact absurd hwS hw
      have hSc_eq : ∑ z ∈ Sᶜ, f' z = ∑ z ∈ Sᶜ, f z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hznS : z ∉ S := Finset.mem_compl.mp hz
        have hzw : z ≠ w := fun h => hznS (h ▸ hwS)
        simp [f', hzw, hznS]
      rw [hS_eq, hSc_eq]
    · have h1 : ∑ z : V, f' z =
          f' w + (∑ z ∈ S, f' z) + ∑ z ∈ (insert w S)ᶜ, f' z := by
        rw [← Finset.sum_insert hwS, Finset.sum_add_sum_compl (insert w S) f']
      have h2 : ∑ z : V, f z =
          f w + (∑ z ∈ S, f z) + ∑ z ∈ (insert w S)ᶜ, f z := by
        rw [← Finset.sum_insert hwS, Finset.sum_add_sum_compl (insert w S) f]
      rw [h1, h2]
      have hfw : f' w = f w + P := by simp [f', hwS]
      have hS_zero : ∑ z ∈ S, f' z = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        have hzw : z ≠ w := fun h => hwS (h ▸ hz)
        simp [f', hzw, hz]
      have hrest : ∑ z ∈ (insert w S)ᶜ, f' z = ∑ z ∈ (insert w S)ᶜ, f z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hnot : z ∉ insert w S := Finset.mem_compl.mp hz
        simp only [Finset.mem_insert, not_or] at hnot
        simp [f', hnot.1, hnot.2]
      rw [hfw, hS_zero, hrest]
      omega
  have hdom : ∀ x : V, ∃ v : V, 0 < f' v ∧ x ∈ closedBall G v (f' v) := by
    intro x
    obtain ⟨u, hu_pos, hxu⟩ := hf.isDominating.dominates x
    by_cases huS : u ∈ S
    · refine ⟨w, ?_, ?_⟩
      · by_cases hwS : w ∈ S <;> simp [f', hwS] <;> omega
      · have hle : P ≤ f' w := by by_cases hwS : w ∈ S <;> simp [f', hwS]
        exact closedBall_mono G hle (hcov u huS hxu)
    · by_cases huw : u = w
      · subst huw
        refine ⟨u, ?_, ?_⟩
        · simp [f', huS]; omega
        · have hle : f u ≤ f' u := by simp [f', huS]
          exact closedBall_mono G hle hxu
      · refine ⟨u, ?_, ?_⟩
        · simpa [f', huw, huS] using hu_pos
        · simpa [f', huw, huS] using hxu
  have hopt : IsOptimalBroadcast G f' := by
    have hcost_opt : broadcastCost f' = broadcastDominationNumber G := hcost.trans hf.cost_eq
    exact ⟨⟨le_diam_of_cost_eq hG hcost_opt, hdom⟩, hcost_opt⟩
  have hact_lt : activeCount f' < activeCount f := by
    unfold activeCount
    set A := Finset.univ.filter fun v : V => 0 < f v
    set A' := Finset.univ.filter fun v : V => 0 < f' v
    have hSA : S ⊆ A := fun u hu => by simp [A, hS_act u hu]
    have hA'_sub : A' ⊆ insert w (A \ S) := by
      intro z hz
      simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_cases hzw : z = w
      · simp [hzw]
      · have hznS : z ∉ S := by
          intro h
          simp [f', hzw, h] at hz
        have hfz : 0 < f z := by simpa [f', hzw, hznS] using hz
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨by simp [A, hfz], hznS⟩)
    have h1 : A'.card ≤ (A \ S).card + 1 :=
      (Finset.card_le_card hA'_sub).trans (Finset.card_insert_le w (A \ S))
    have h2 : (A \ S).card + S.card = A.card := Finset.card_sdiff_add_card_eq_card hSA
    omega
  exact ⟨f', hopt, hact_lt⟩

/-- Unified proof of Dunbar et al. (2006) and Heggernes–Lokshtanov (2006): choosing an optimal
broadcast minimizing the number of active vertices yields an efficient optimal broadcast whose
domination graph has maximum degree at most 2. -/
private theorem exists_efficient_optimal_deg_le_two [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ f : V → ℕ, IsOptimalBroadcast G f ∧ IsEfficientBroadcast G f ∧
      ∀ [DecidableRel (dominationGraph G f).Adj] (v : {u : V // 0 < f u}),
        (dominationGraph G f).degree v ≤ 2 := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_optimalBroadcast hG
  let S_cnt : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    fun k => ∃ f : V → ℕ, IsOptimalBroadcast G f ∧ activeCount f = k
  have h0_mem : activeCount f₀ ∈ S_cnt := by
    simp only [S_cnt, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.card_le_univ _), f₀, hf₀, rfl⟩
  let m : ℕ := S_cnt.min' ⟨activeCount f₀, h0_mem⟩
  have hm_mem : m ∈ S_cnt := Finset.min'_mem S_cnt ⟨activeCount f₀, h0_mem⟩
  have hm_min : ∀ f : V → ℕ, IsOptimalBroadcast G f → m ≤ activeCount f := by
    intro f hf
    have hmem : activeCount f ∈ S_cnt := by
      simp only [S_cnt, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Finset.card_le_univ _), f, hf, rfl⟩
    exact Finset.min'_le S_cnt _ hmem
  simp only [S_cnt, Finset.mem_filter, Finset.mem_range] at hm_mem
  obtain ⟨_, f, hf, hfm⟩ := hm_mem
  -- Step 1: `f` is efficient.
  have heff : IsEfficientBroadcast G f := by
    refine ⟨hf.isDominating, fun u v hu hv huv => ?_⟩
    by_contra hndisj
    have hne : (closedBall G u (f u) ∩ closedBall G v (f v)).Nonempty :=
      Set.not_disjoint_iff_nonempty_inter.mp hndisj
    have hdist : G.dist u v ≤ f u + f v := (ball_intersection_iff hG u v (f u) (f v)).mp hne
    let k := min (f v) (G.dist u v)
    obtain ⟨w, hwu, hwv⟩ := exists_vertex_on_shortest_walk hG u v k (min_le_right _ _)
    let S : Finset V := {u, v}
    have hS_card : S.card = 2 := Finset.card_pair huv
    have hsum : ∑ z ∈ S, f z = f u + f v := Finset.sum_pair huv
    have hcov : ∀ z ∈ S, closedBall G z (f z) ⊆ closedBall G w (∑ z ∈ S, f z) := by
      intro z hz x hx
      rw [hsum, mem_closedBall_iff_dist hG]
      rw [mem_closedBall_iff_dist hG] at hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzu | hzv
      · rw [hzu] at hx
        calc
          G.dist w x ≤ G.dist w u + G.dist u x := hG.dist_triangle
          _ = G.dist u w + G.dist u x := by rw [dist_comm]
          _ ≤ k + f u := Nat.add_le_add hwu hx
          _ ≤ f u + f v := by dsimp only [k]; omega
      · rw [hzv] at hx
        calc
          G.dist w x ≤ G.dist w v + G.dist v x := hG.dist_triangle
          _ ≤ (G.dist u v - k) + f v := Nat.add_le_add hwv hx
          _ ≤ f u + f v := by dsimp only [k]; omega
    have hS_act : ∀ z ∈ S, 0 < f z := by
      intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    obtain ⟨f', hf', hlt⟩ := merge_finset_reduces_activeCount hG hf (by omega) hS_act hcov
    have hle := hm_min f' hf'
    omega
  -- Step 2: Every vertex of `dominationGraph G f` has degree at most 2.
  have hdeg : ∀ [DecidableRel (dominationGraph G f).Adj] (v : {u : V // 0 < f u}),
      (dominationGraph G f).degree v ≤ 2 := by
    intro _ v
    by_contra hgt
    push Not at hgt
    let N := (dominationGraph G f).neighborFinset v
    have hN_card : 3 ≤ N.card := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨a₁, ha₁, N₁, hN₁_sub, hN₁_card⟩ :
        ∃ a₁ ∈ N, ∃ N₁ ⊆ N.erase a₁, 2 ≤ N₁.card := by
      obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
      refine ⟨a₁, ha₁, N.erase a₁, Finset.Subset.rfl, ?_⟩
      rw [Finset.card_erase_of_mem ha₁]
      omega
    obtain ⟨a₂, ha₂_N₁⟩ := Finset.card_pos.mp (by omega : 0 < N₁.card)
    have ha₂ : a₂ ∈ N := (Finset.erase_subset a₁ N) (hN₁_sub ha₂_N₁)
    have h12 : a₁ ≠ a₂ := (Finset.mem_erase.mp (hN₁_sub ha₂_N₁)).1.symm
    obtain ⟨a₃, ha₃_N₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem ha₂_N₁]; omega : 0 < (N₁.erase a₂).card)
    have ha₃_N₁ : a₃ ∈ N₁ := Finset.mem_of_mem_erase ha₃_N₂
    have ha₃ : a₃ ∈ N := (Finset.erase_subset a₁ N) (hN₁_sub ha₃_N₁)
    have h13 : a₁ ≠ a₃ := (Finset.mem_erase.mp (hN₁_sub ha₃_N₁)).1.symm
    have h23 : a₂ ≠ a₃ := (Finset.mem_erase.mp ha₃_N₂).1.symm
    have hsort : ∃ u₁ u₂ u₃ : {u : V // 0 < f u},
        u₁ ∈ N ∧ u₂ ∈ N ∧ u₃ ∈ N ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        f u₃.1 ≤ f u₂.1 ∧ f u₂.1 ≤ f u₁.1 := by
      by_cases h12_le : f a₂.1 ≤ f a₁.1
      · by_cases h13_le : f a₃.1 ≤ f a₁.1
        · by_cases h23_le : f a₃.1 ≤ f a₂.1
          · exact ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23, h23_le, h12_le⟩
          · exact ⟨a₁, a₃, a₂, ha₁, ha₃, ha₂, h13, h12, h23.symm, by omega, h13_le⟩
        · exact ⟨a₃, a₁, a₂, ha₃, ha₁, ha₂, h13.symm, h23.symm, h12, h12_le, by omega⟩
      · by_cases h23_le : f a₃.1 ≤ f a₂.1
        · by_cases h13_le : f a₃.1 ≤ f a₁.1
          · exact ⟨a₂, a₁, a₃, ha₂, ha₁, ha₃, h12.symm, h23, h13, h13_le, by omega⟩
          · exact ⟨a₂, a₃, a₁, ha₂, ha₃, ha₁, h23, h12.symm, h13.symm, by omega, h23_le⟩
        · exact ⟨a₃, a₂, a₁, ha₃, ha₂, ha₁, h23.symm, h13.symm, h12.symm, by omega, by omega⟩
    obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12', h13', h23', h32, h21⟩ := hsort
    have hadj₁ : (dominationGraph G f).Adj v u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hu₁
    have hadj₂ : (dominationGraph G f).Adj v u₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hu₂
    have hadj₃ : (dominationGraph G f).Adj v u₃ := (SimpleGraph.mem_neighborFinset _ _ _).mp hu₃
    obtain ⟨hne₁, hball₁⟩ := dominationGraph_adj_iff.mp hadj₁
    obtain ⟨hne₂, hball₂⟩ := dominationGraph_adj_iff.mp hadj₂
    obtain ⟨hne₃, hball₃⟩ := dominationGraph_adj_iff.mp hadj₃
    have hvu₁ : v.1 ≠ u₁.1 := fun h => hne₁ (Subtype.ext h)
    have hvu₂ : v.1 ≠ u₂.1 := fun h => hne₂ (Subtype.ext h)
    have hvu₃ : v.1 ≠ u₃.1 := fun h => hne₃ (Subtype.ext h)
    have hu₁₂ : u₁.1 ≠ u₂.1 := fun h => h12' (Subtype.ext h)
    have hu₁₃ : u₁.1 ≠ u₃.1 := fun h => h13' (Subtype.ext h)
    have hu₂₃ : u₂.1 ≠ u₃.1 := fun h => h23' (Subtype.ext h)
    have hd₁ : G.dist v.1 u₁.1 = f v.1 + f u₁.1 + 1 :=
      (disjoint_ball_adj_iff_dist_eq hG (heff.pairwise_disjoint v.1 u₁.1 v.2 u₁.2 hvu₁)).mp hball₁
    have hd₂ : G.dist v.1 u₂.1 = f v.1 + f u₂.1 + 1 :=
      (disjoint_ball_adj_iff_dist_eq hG (heff.pairwise_disjoint v.1 u₂.1 v.2 u₂.2 hvu₂)).mp hball₂
    have hd₃ : G.dist v.1 u₃.1 = f v.1 + f u₃.1 + 1 :=
      (disjoint_ball_adj_iff_dist_eq hG (heff.pairwise_disjoint v.1 u₃.1 v.2 u₃.2 hvu₃)).mp hball₃
    have hv_pos : 0 < f v.1 := v.2
    have hu₁_pos : 0 < f u₁.1 := u₁.2
    have hu₂_pos : 0 < f u₂.1 := u₂.2
    have hu₃_pos : 0 < f u₃.1 := u₃.2
    let k : ℕ := f u₁.1 - f u₂.1 + f u₃.1 - 1
    have hk_le : k ≤ G.dist v.1 u₁.1 := by dsimp only [k]; omega
    obtain ⟨w, hwv, hwu₁⟩ := exists_vertex_on_shortest_walk hG v.1 u₁.1 k hk_le
    let S : Finset V := {v.1, u₁.1, u₂.1, u₃.1}
    have hS_card : S.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hu₂₃]
      · simp [hu₁₂, hu₁₃]
      · simp [hvu₁, hvu₂, hvu₃]
    have hS_sum : ∑ z ∈ S, f z = f v.1 + f u₁.1 + f u₂.1 + f u₃.1 := by
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · omega
      · simp [hu₂₃]
      · simp [hu₁₂, hu₁₃]
      · simp [hvu₁, hvu₂, hvu₃]
    have hS_act : ∀ z ∈ S, 0 < f z := by
      intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hcov : ∀ z ∈ S, closedBall G z (f z) ⊆ closedBall G w (∑ z ∈ S, f z) := by
      intro z hz x hx
      rw [hS_sum, mem_closedBall_iff_dist hG]
      rw [mem_closedBall_iff_dist hG] at hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · calc
          G.dist w x ≤ G.dist w v.1 + G.dist v.1 x := hG.dist_triangle
          _ = G.dist v.1 w + G.dist v.1 x := by rw [dist_comm]
          _ ≤ k + f v.1 := Nat.add_le_add hwv hx
          _ ≤ f v.1 + f u₁.1 + f u₂.1 + f u₃.1 := by dsimp only [k]; omega
      · calc
          G.dist w x ≤ G.dist w u₁.1 + G.dist u₁.1 x := hG.dist_triangle
          _ ≤ (G.dist v.1 u₁.1 - k) + f u₁.1 := Nat.add_le_add hwu₁ hx
          _ ≤ f v.1 + f u₁.1 + f u₂.1 + f u₃.1 := by dsimp only [k]; omega
      · calc
          G.dist w x ≤ G.dist w v.1 + G.dist v.1 x := hG.dist_triangle
          _ ≤ G.dist w v.1 + (G.dist v.1 u₂.1 + G.dist u₂.1 x) :=
              Nat.add_le_add_left hG.dist_triangle _
          _ = G.dist v.1 w + (G.dist v.1 u₂.1 + G.dist u₂.1 x) := by rw [dist_comm]
          _ ≤ k + (G.dist v.1 u₂.1 + f u₂.1) :=
              Nat.add_le_add hwv (Nat.add_le_add_left hx _)
          _ ≤ f v.1 + f u₁.1 + f u₂.1 + f u₃.1 := by dsimp only [k]; omega
      · calc
          G.dist w x ≤ G.dist w v.1 + G.dist v.1 x := hG.dist_triangle
          _ ≤ G.dist w v.1 + (G.dist v.1 u₃.1 + G.dist u₃.1 x) :=
              Nat.add_le_add_left hG.dist_triangle _
          _ = G.dist v.1 w + (G.dist v.1 u₃.1 + G.dist u₃.1 x) := by rw [dist_comm]
          _ ≤ k + (G.dist v.1 u₃.1 + f u₃.1) :=
              Nat.add_le_add hwv (Nat.add_le_add_left hx _)
          _ ≤ f v.1 + f u₁.1 + f u₂.1 + f u₃.1 := by dsimp only [k]; omega
    obtain ⟨f', hf', hlt⟩ := merge_finset_reduces_activeCount hG hf (by omega) hS_act hcov
    have hle := hm_min f' hf'
    omega
  exact ⟨f, hf, heff, hdeg⟩

/-- **Lemma 2.1 (`lem:efficient-optimum`, Dunbar et al. 2006)**: Every connected graph on at least
two vertices has an efficient optimal broadcast domination. -/
theorem exists_efficient_optimal_broadcast [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ f : V → ℕ, IsEfficientBroadcast G f ∧ broadcastCost f = broadcastDominationNumber G := by
  have := Fintype.ofFinite V
  obtain ⟨f, hf, heff, _⟩ := exists_efficient_optimal_deg_le_two hG
  exact ⟨f, heff, hf.cost_eq⟩

/-- For any efficient dominating broadcast `f` on a connected graph `G`, the domination graph
`dominationGraph G f` is connected. -/
theorem connected_dominationGraph {G : SimpleGraph V} (hG : G.Connected) {f : V → ℕ}
    (hf : IsEfficientBroadcast G f) : (dominationGraph G f).Connected := by
  obtain ⟨x₀⟩ := hG.nonempty
  obtain ⟨a₀, ha₀, _⟩ := hf.isDominating.dominates x₀
  have huniq : ∀ x : V, ∃! a : {v : V // 0 < f v}, x ∈ closedBall G a.1 (f a.1) := by
    intro x
    obtain ⟨a, ha, hxa⟩ := hf.isDominating.dominates x
    refine ⟨⟨a, ha⟩, hxa, ?_⟩
    rintro ⟨b, hb⟩ hxb
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hf.pairwise_disjoint b a hb ha hne) hxb hxa
  have hwalk : ∀ {x y : V} (p : G.Walk x y) (a b : {v : V // 0 < f v}),
      x ∈ closedBall G a.1 (f a.1) → y ∈ closedBall G b.1 (f b.1) →
      (dominationGraph G f).Reachable a b := by
    intro x y p
    induction p with
    | nil =>
      intro a b ha hb
      have hab : a = b := (huniq _).unique ha hb
      subst hab
      exact Reachable.rfl
    | @cons u v z hadj tail ih =>
      intro a b hu hz
      obtain ⟨c, hc, _⟩ := huniq v
      have hstep : (dominationGraph G f).Reachable a c := by
        by_cases hac : a = c
        · subst hac; exact Reachable.rfl
        · exact SimpleGraph.Adj.reachable (dominationGraph_adj_iff.mpr ⟨hac, u, hu, v, hc, hadj⟩)
      exact hstep.trans (ih c b hc hz)
  refine
    { preconnected := fun a b => by
        obtain ⟨p⟩ := hG a.1 b.1
        exact hwalk p a b (mem_closedBall_self G a.1 (f a.1)) (mem_closedBall_self G b.1 (f b.1))
      nonempty := ⟨⟨a₀, ha₀⟩⟩ }

/-- **Theorem 2.2 (`thm:HLstructure`, Heggernes–Lokshtanov 2006)**: Every connected graph on at
least two vertices has an efficient optimal broadcast domination `f` whose domination graph `G_f`
is a path or a cycle. -/
theorem exists_path_or_cycle_optimal_broadcast [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ f : V → ℕ, IsOptimalBroadcast G f ∧ IsEfficientBroadcast G f ∧
      (IsPathGraph (dominationGraph G f) ∨ IsCycleGraph (dominationGraph G f)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f, hf, heff, hdeg⟩ := exists_efficient_optimal_deg_le_two hG
  have hconn := connected_dominationGraph hG heff
  exact ⟨f, hf, heff,
    isPathGraph_or_isCycleGraph_of_connected_degree_le_two hconn (fun v => hdeg v)⟩

/-- If `S` contains the closed ball `B_G(a, p)`, then the closed ball around `a` of radius `p`
in `G.induce S` has the exact same vertices as `B_G(a, p)`. -/
theorem mem_closedBall_induce_iff {G : SimpleGraph V} {S : Set V} {a : S} {p : ℕ}
    (hsub : closedBall G a.1 p ⊆ S) (x : S) :
    x ∈ closedBall (G.induce S) a p ↔ x.1 ∈ closedBall G a.1 p := by
  constructor
  · intro hx
    obtain ⟨hr, hd⟩ := (mem_closedBall_iff_reachable_dist (G.induce S)).mp hx
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have hle : G.edist a.1 x.1 ≤ (w.map (SimpleGraph.Embedding.induce S).toHom).length :=
      SimpleGraph.edist_le (w.map (SimpleGraph.Embedding.induce S).toHom)
    rw [Walk.length_map, hw] at hle
    exact (mem_closedBall_iff G).mpr (le_trans hle (Nat.cast_le.mpr hd))
  · intro hx
    obtain ⟨hr, hd⟩ := (mem_closedBall_iff_reachable_dist G).mp hx
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have hlen : w.length ≤ p := hw.symm ▸ hd
    have hmem_S : ∀ k ≤ w.length, w.getVert k ∈ S := fun k hk => hsub (by
      rw [mem_closedBall_iff]
      have hsubw : ∀ {u v : V} (r : G.Walk u v) (m : ℕ), m ≤ r.length →
          G.edist u (r.getVert m) ≤ m := by
        intro u v r
        induction r with
        | nil =>
          intro m hm
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
          subst hm0; simp
        | @cons u' v' c' hadj' tail' ih' =>
          intro m hm
          cases m with
          | zero => simp
          | succ m' =>
            have htail := ih' m' (by simpa using hm)
            have hne : G.edist v' (tail'.getVert m') ≠ ⊤ :=
              ne_top_of_le_ne_top (ENat.natCast_ne_top m') htail
            have hrv : G.Reachable v' (tail'.getVert m') :=
              edist_ne_top_iff_reachable.mp hne
            obtain ⟨q', hq'⟩ := hrv.exists_walk_length_eq_dist
            have hq'le : q'.length ≤ m' := by
              rw [hq', ← hrv.coe_dist_eq_edist] at *
              exact Nat.cast_le.mp htail
            have hed := SimpleGraph.edist_le (Walk.cons hadj' q')
            simp only [Walk.length_cons] at hed
            exact le_trans hed (Nat.cast_le.mpr (by omega))
      exact le_trans (hsubw w k hk) (Nat.cast_le.mpr (le_trans hk hlen)))
    have hlift : ∀ k (hk : k ≤ w.length),
        ∃ q : (G.induce S).Walk a ⟨w.getVert k, hmem_S k hk⟩, q.length = k := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : (⟨w.getVert 0, hmem_S 0 hk⟩ : S) = a := Subtype.ext (Walk.getVert_zero w)
        exact ⟨Walk.nil.copy rfl h0.symm, by simp⟩
      | succ k' ih =>
        intro hk
        obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le hk)
        have hadj : (G.induce S).Adj ⟨w.getVert k', hmem_S k' (Nat.le_of_succ_le hk)⟩
            ⟨w.getVert (k' + 1), hmem_S (k' + 1) hk⟩ :=
          walk_adj_succ w k' hk
        exact ⟨q.concat hadj, by simp [hq]⟩
    obtain ⟨q, hq⟩ := hlift w.length le_rfl
    have hlast : (⟨w.getVert w.length, hmem_S w.length le_rfl⟩ : S) = x :=
      Subtype.ext (Walk.getVert_length w)
    let q' : (G.induce S).Walk a x := q.copy rfl hlast
    rw [mem_closedBall_iff]
    have hed := SimpleGraph.edist_le q'
    simp only [q', Walk.length_copy, hq] at hed
    exact le_trans hed (Nat.cast_le.mpr hlen)

/-- Helper: deleting vertex `0` from `pathGraph (m + 1)` leaves a graph isomorphic to
`pathGraph m`. -/
private def pathGraph_erase_zero_iso (m : ℕ) :
    ((SimpleGraph.pathGraph (m + 1)).induce {i : Fin (m + 1) | i ≠ 0}) ≃g
      SimpleGraph.pathGraph m where
  toFun i := ⟨i.1.1 - 1, by have h0 : i.1.1 ≠ 0 := fun h => i.2 (Fin.ext h); omega⟩
  invFun j := ⟨j.succ, Fin.succ_ne_zero j⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have h0 : i.1.1 ≠ 0 := fun h => i.2 (Fin.ext h)
    dsimp only [Fin.val_succ]
    omega
  right_inv j := by
    apply Fin.ext
    simp
  map_rel_iff' := fun {i j} => by
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
    have hi : i.1.1 ≠ 0 := fun h => i.2 (Fin.ext h)
    have hj : j.1.1 ≠ 0 := fun h => j.2 (Fin.ext h)
    omega

/-- Helper: deleting vertex `0` from `cycleGraph (m + 1)` (for `m ≥ 2`) leaves a graph isomorphic
to `pathGraph m`. -/
private def cycleGraph_erase_zero_iso (m : ℕ) (hm : 2 ≤ m) :
    ((SimpleGraph.cycleGraph (m + 1)).induce {i : Fin (m + 1) | i ≠ 0}) ≃g
      SimpleGraph.pathGraph m where
  toFun i := ⟨i.1.1 - 1, by have h0 : i.1.1 ≠ 0 := fun h => i.2 (Fin.ext h); omega⟩
  invFun j := ⟨j.succ, Fin.succ_ne_zero j⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have h0 : i.1.1 ≠ 0 := fun h => i.2 (Fin.ext h)
    dsimp only [Fin.val_succ]
    omega
  right_inv j := by
    apply Fin.ext
    simp
  map_rel_iff' := fun {i j} => by
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, SimpleGraph.cycleGraph_adj',
      SimpleGraph.pathGraph_adj]
    have hi : i.1.1 ≠ 0 := fun h => i.2 (Fin.ext h)
    have hj : j.1.1 ≠ 0 := fun h => j.2 (Fin.ext h)
    have hsub : ∀ x y : Fin (m + 1), x.1 ≠ 0 → y.1 ≠ 0 →
        ((x - y).1 = 1 ↔ y.1 + 1 = x.1) := by
      intro x y hx hy
      rw [Fin.val_sub]
      by_cases hxy : y.1 ≤ x.1
      · have hmod : (m + 1 - y.1 + x.1) % (m + 1) = x.1 - y.1 := by
          have : m + 1 - y.1 + x.1 = (x.1 - y.1) + (m + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · have hmod : (m + 1 - y.1 + x.1) % (m + 1) = m + 1 - y.1 + x.1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
    rw [hsub i.1 j.1 hi hj, hsub j.1 i.1 hj hi]
    omega

/-- **Corollary 2.3 (`cor:peel`, Heggernes–Lokshtanov 2006, Corollary 3.5)**: For every connected
graph `G` on at least two vertices, there exist an efficient optimal broadcast `f` and an active
vertex `x` (`0 < f x`) such that, letting `S = (closedBall G x (f x))ᶜ` and `G' = G.induce S`,
either `S = ∅` or `G'` is connected and satisfies
`broadcastDominationNumber G' = pathBroadcastDominationNumber G'`. -/
theorem exists_peel_optimal_broadcast [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ (f : V → ℕ) (x : V),
      IsOptimalBroadcast G f ∧ IsEfficientBroadcast G f ∧ 0 < f x ∧
      let S : Set V := (closedBall G x (f x))ᶜ
      S = ∅ ∨
        ((G.induce S).Connected ∧
          broadcastDominationNumber (G.induce S) = pathBroadcastDominationNumber (G.induce S)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f, hf, heff, hstruct⟩ := exists_path_or_cycle_optimal_broadcast hG
  have hpeel_node : ∃ (x : {v : V // 0 < f v}),
      (∀ y : {v : V // 0 < f v}, y = x) ∨
        IsPathGraph ((dominationGraph G f).induce {y | y ≠ x}) := by
    rcases hstruct with hpath | hcyc
    · obtain ⟨k, hk, ⟨e⟩⟩ := isPathGraph_iff.mp hpath
      cases k with
      | zero => omega
      | succ m =>
        let x := e.symm ⟨0, Nat.succ_pos m⟩
        cases m with
        | zero =>
          refine ⟨x, Or.inl fun y => ?_⟩
          apply e.injective
          exact Fin.ext (by omega)
        | succ m' =>
          refine ⟨x, Or.inr (isPathGraph_iff.mpr ⟨m' + 1, Nat.succ_pos m', ⟨?_⟩⟩)⟩
          let e₁ : ((dominationGraph G f).induce {y | y ≠ x}) ≃g
              ((SimpleGraph.pathGraph (m' + 2)).induce {i : Fin (m' + 2) | i ≠ 0}) :=
            { toFun := fun y =>
                ⟨e y.1, fun h => y.2 (e.injective (h.trans (e.apply_symm_apply _).symm))⟩
              invFun := fun i => ⟨e.symm i.1, fun h => i.2 (e.symm.injective h)⟩
              left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
              right_inv := fun i => Subtype.ext (e.apply_symm_apply i.1)
              map_rel_iff' := fun {a b} => by simp [e.map_rel_iff] }
          exact e₁.trans (pathGraph_erase_zero_iso (m' + 1))
    · obtain ⟨k, hk, ⟨e⟩⟩ := isCycleGraph_iff.mp hcyc
      cases k with
      | zero => omega
      | succ m =>
        have hm2 : 2 ≤ m := by omega
        let x := e.symm ⟨0, Nat.succ_pos m⟩
        refine ⟨x, Or.inr (isPathGraph_iff.mpr ⟨m, by omega, ⟨?_⟩⟩)⟩
        let e₁ : ((dominationGraph G f).induce {y | y ≠ x}) ≃g
            ((SimpleGraph.cycleGraph (m + 1)).induce {i : Fin (m + 1) | i ≠ 0}) :=
          { toFun := fun y =>
              ⟨e y.1, fun h => y.2 (e.injective (h.trans (e.apply_symm_apply _).symm))⟩
            invFun := fun i => ⟨e.symm i.1, fun h => i.2 (e.symm.injective h)⟩
            left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
            right_inv := fun i => Subtype.ext (e.apply_symm_apply i.1)
            map_rel_iff' := fun {a b} => by simp [e.map_rel_iff] }
        exact e₁.trans (cycleGraph_erase_zero_iso m hm2)
  obtain ⟨x, hx_cases⟩ := hpeel_node
  refine ⟨f, x.1, hf, heff, x.2, ?_⟩
  let S : Set V := (closedBall G x.1 (f x.1))ᶜ
  rcases hx_cases with hsingle | hrem_path
  · left
    ext z
    simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    obtain ⟨v, hv, hzv⟩ := hf.isDominating.dominates z
    have hveq : (⟨v, hv⟩ : {u : V // 0 < f u}) = x := hsingle ⟨v, hv⟩
    have hvx : v = x.1 := congrArg Subtype.val hveq
    rwa [hvx] at hzv
  · right
    obtain ⟨m, hm1, ⟨epath⟩⟩ := isPathGraph_iff.mp hrem_path
    have hball_sub : ∀ a : {v : V // 0 < f v}, a ≠ x → closedBall G a.1 (f a.1) ⊆ S := by
      intro a hax z hz
      exact Set.disjoint_left.mp
        (heff.pairwise_disjoint a.1 x.1 a.2 x.2 (fun h => hax (Subtype.ext h))) hz
    have hS_cov : ∀ z : S, ∃ a : {v : V // 0 < f v}, a ≠ x ∧ z.1 ∈ closedBall G a.1 (f a.1) := by
      intro z
      obtain ⟨a, ha, hza⟩ := hf.isDominating.dominates z.1
      have hax : (⟨a, ha⟩ : {v : V // 0 < f v}) ≠ x := by
        intro h
        have h1 : a = x.1 := congrArg Subtype.val h
        exact z.2 (h1 ▸ hza)
      exact ⟨⟨a, ha⟩, hax, hza⟩
    have hpath_conn : (SimpleGraph.pathGraph m).Connected := by
      have hreach0 : ∀ i : Fin m, (SimpleGraph.pathGraph m).Reachable ⟨0, hm1⟩ i := by
        rintro ⟨j, hj⟩
        induction j with
        | zero => exact Reachable.rfl
        | succ j' ih =>
          have hadj : (SimpleGraph.pathGraph m).Adj ⟨j', by omega⟩ ⟨j' + 1, hj⟩ := by
            simp [SimpleGraph.pathGraph_adj]
          exact (ih (by omega)).trans hadj.reachable
      exact
        { preconnected := fun i j => (hreach0 i).symm.trans (hreach0 j)
          nonempty := ⟨⟨0, hm1⟩⟩ }
    have hrem_conn : ((dominationGraph G f).induce {y | y ≠ x}).Connected :=
      (SimpleGraph.Iso.connected_iff epath).mpr hpath_conn
    have hG'_conn : (G.induce S).Connected := by
      obtain ⟨a₀⟩ := hrem_conn.nonempty
      have ha₀S : a₀.1.1 ∈ S := hball_sub a₀.1 a₀.2 (mem_closedBall_self G a₀.1.1 (f a₀.1.1))
      have hball_reach : ∀ (a : {y : {v : V // 0 < f v} // y ≠ x}) (z : S),
          z.1 ∈ closedBall G a.1.1 (f a.1.1) →
          (G.induce S).Reachable
            ⟨a.1.1, hball_sub a.1 a.2 (mem_closedBall_self G a.1.1 (f a.1.1))⟩ z := by
        intro a z hz
        have hz' : z ∈ closedBall (G.induce S)
            ⟨a.1.1, hball_sub a.1 a.2 (mem_closedBall_self G a.1.1 (f a.1.1))⟩ (f a.1.1) :=
          (mem_closedBall_induce_iff (hball_sub a.1 a.2) z).mpr hz
        exact ((mem_closedBall_iff_reachable_dist (G.induce S)).mp hz').1
      have hdom_reach : ∀ {a b : {y : {v : V // 0 < f v} // y ≠ x}},
          ((dominationGraph G f).induce {y | y ≠ x}).Reachable a b →
          (G.induce S).Reachable
            ⟨a.1.1, hball_sub a.1 a.2 (mem_closedBall_self G a.1.1 (f a.1.1))⟩
            ⟨b.1.1, hball_sub b.1 b.2 (mem_closedBall_self G b.1.1 (f b.1.1))⟩ := by
        intro a b hr
        obtain ⟨q⟩ := hr
        induction q with
        | nil => exact Reachable.rfl
        | @cons u v c hadj _ ih =>
          obtain ⟨_, p₁, hp₁, p₂, hp₂, hp₁₂⟩ := dominationGraph_adj_iff.mp hadj
          have hp₁S : p₁ ∈ S := hball_sub u.1 u.2 hp₁
          have hp₂S : p₂ ∈ S := hball_sub v.1 v.2 hp₂
          have r1 := hball_reach u ⟨p₁, hp₁S⟩ hp₁
          have r2 : (G.induce S).Reachable ⟨p₁, hp₁S⟩ ⟨p₂, hp₂S⟩ :=
            SimpleGraph.Adj.reachable hp₁₂
          have r3 := (hball_reach v ⟨p₂, hp₂S⟩ hp₂).symm
          exact (r1.trans (r2.trans r3)).trans ih
      refine
        { preconnected := fun z₁ z₂ => by
            obtain ⟨a₁, ha₁, hz₁⟩ := hS_cov z₁
            obtain ⟨a₂, ha₂, hz₂⟩ := hS_cov z₂
            exact (hball_reach ⟨a₁, ha₁⟩ z₁ hz₁).symm.trans
              ((hdom_reach (hrem_conn ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)).trans
                (hball_reach ⟨a₂, ha₂⟩ z₂ hz₂))
          nonempty := ⟨⟨a₀.1.1, ha₀S⟩⟩ }
    refine ⟨hG'_conn, ?_⟩
    by_cases hcard : Nat.card S ≤ 1
    · rw [broadcastDominationNumber_of_card_le_one _ hcard,
        pathBroadcastDominationNumber_of_card_le_one _ hcard]
    have : Nontrivial S := by
      have := Fintype.ofFinite S
      rw [Nat.card_eq_fintype_card] at hcard
      exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let G' := G.induce S
    let f' : S → ℕ := fun z => f z.1
    have hf'_legal : ∀ z : S, f' z ≤ G'.diam := by
      intro z
      by_cases hfz : f z.1 = 0
      · simp [f', hfz]
      have hz_pos : 0 < f z.1 := Nat.pos_of_ne_zero hfz
      have hz_ne_x : (⟨z.1, hz_pos⟩ : {v : V // 0 < f v}) ≠ x := fun h =>
        z.2 ((congrArg Subtype.val h) ▸ mem_closedBall_self G x.1 (f x.1))
      by_contra hgt
      push Not at hgt
      dsimp only [f'] at hgt
      have hdiam_pos : 1 ≤ G'.diam := one_le_diam hG'_conn
      have hdiam_le_G : G'.diam < G.diam := lt_of_lt_of_le hgt (hf.isDominating.le_diam z.1)
      let g : V → ℕ := fun v => if v = x.1 then f x.1 else if v = z.1 then G'.diam else 0
      have hxz : x.1 ≠ z.1 := fun h => hz_ne_x (Subtype.ext h.symm)
      have hg_dom : IsDominatingBroadcast G g := by
        refine ⟨fun v => ?_, fun u => ?_⟩
        · by_cases hvx : v = x.1
          · simp [g, hvx, hf.isDominating.le_diam x.1]
          · by_cases hvz : v = z.1
            · simp [g, hvz, hxz.symm]; omega
            · simp [g, hvx, hvz]
        · by_cases huS : u ∈ S
          · refine ⟨z.1, by simp [g, hxz.symm]; omega, ?_⟩
            have hgz : g z.1 = G'.diam := by simp [g, hxz.symm]
            rw [hgz]
            have hdist' : G'.dist z ⟨u, huS⟩ ≤ G'.diam :=
              SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG'_conn)
            have hdist_le : G.dist z.1 u ≤ G'.dist z ⟨u, huS⟩ :=
              SimpleGraph.Hom.dist_le (SimpleGraph.Embedding.induce S).toHom (hG'_conn z ⟨u, huS⟩)
            exact (mem_closedBall_iff_dist hG).mpr (hdist_le.trans hdist')
          · refine ⟨x.1, by simp [g, x.2], ?_⟩
            have hgx : g x.1 = f x.1 := by simp [g]
            rw [hgx]
            exact not_not.mp huS
      have hg_cost : broadcastCost g = f x.1 + G'.diam := by
        rw [broadcastCost_eq_sum]
        have h1 : ∑ v : V, g v = g x.1 + g z.1 + ∑ v ∈ ({x.1, z.1} : Finset V)ᶜ, g v := by
          rw [← Finset.sum_pair hxz, Finset.sum_add_sum_compl {x.1, z.1} g]
        have h0 : ∑ v ∈ ({x.1, z.1} : Finset V)ᶜ, g v = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          have hn : v ∉ ({x.1, z.1} : Finset V) := Finset.mem_compl.mp hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          simp [g, hn.1, hn.2]
        rw [h1, h0]
        simp [g, hxz.symm]
      have hpair_le : f x.1 + f z.1 ≤ broadcastCost f := by
        rw [broadcastCost_eq_sum, ← Finset.sum_pair hxz]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hmin := broadcastDominationNumber_le_cost hg_dom
      rw [← hf.cost_eq] at hmin
      omega
    have hf'_path : IsPathEfficientBroadcast G' f' := by
      have hf'_dom : IsDominatingBroadcast G' f' := by
        refine ⟨hf'_legal, fun z => ?_⟩
        obtain ⟨a, hax, hza⟩ := hS_cov z
        have haS : a.1 ∈ S := hball_sub a hax (mem_closedBall_self G a.1 (f a.1))
        exact ⟨⟨a.1, haS⟩, a.2, (mem_closedBall_induce_iff (hball_sub a hax) z).mpr hza⟩
      have hf'_eff : IsEfficientBroadcast G' f' := by
        refine ⟨hf'_dom, fun u v hu hv huv => ?_⟩
        have hux : (⟨u.1, hu⟩ : {w : V // 0 < f w}) ≠ x := fun h =>
          u.2 ((congrArg Subtype.val h) ▸ mem_closedBall_self G x.1 (f x.1))
        have hvx : (⟨v.1, hv⟩ : {w : V // 0 < f w}) ≠ x := fun h =>
          v.2 ((congrArg Subtype.val h) ▸ mem_closedBall_self G x.1 (f x.1))
        rw [Set.disjoint_left]
        intro z hzu hzv
        have hzu' := (mem_closedBall_induce_iff (hball_sub ⟨u.1, hu⟩ hux) z).mp hzu
        have hzv' := (mem_closedBall_induce_iff (hball_sub ⟨v.1, hv⟩ hvx) z).mp hzv
        exact Set.disjoint_left.mp
          (heff.pairwise_disjoint u.1 v.1 hu hv (fun h => huv (Subtype.ext h))) hzu' hzv'
      let e_dom : dominationGraph G' f' ≃g ((dominationGraph G f).induce {y | y ≠ x}) :=
        { toFun := fun u => ⟨⟨u.1.1, u.2⟩, fun h =>
            u.1.2 ((congrArg Subtype.val h) ▸ mem_closedBall_self G x.1 (f x.1))⟩
          invFun := fun y => ⟨⟨y.1.1, hball_sub y.1 y.2 (mem_closedBall_self G y.1.1 (f y.1.1))⟩,
            y.1.2⟩
          left_inv := fun u => Subtype.ext (Subtype.ext rfl)
          right_inv := fun y => Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := fun {a b} => by
            have ha_sub := hball_sub ⟨a.1.1, a.2⟩ (fun h =>
              a.1.2 ((congrArg Subtype.val h) ▸ mem_closedBall_self G x.1 (f x.1)))
            have hb_sub := hball_sub ⟨b.1.1, b.2⟩ (fun h =>
              b.1.2 ((congrArg Subtype.val h) ▸ mem_closedBall_self G x.1 (f x.1)))
            simp only [SimpleGraph.induce_adj, dominationGraph_adj_iff]
            constructor
            · rintro ⟨hne, p₁, hp₁, p₂, hp₂, hp₁₂⟩
              refine ⟨fun h => hne (Subtype.ext (congrArg (fun t => t.1.1) h)),
                ⟨p₁, ha_sub hp₁⟩, (mem_closedBall_induce_iff ha_sub _).mpr hp₁,
                ⟨p₂, hb_sub hp₂⟩, (mem_closedBall_induce_iff hb_sub _).mpr hp₂, hp₁₂⟩
            · rintro ⟨hne, p₁, hp₁, p₂, hp₂, hp₁₂⟩
              refine ⟨fun h => hne (Subtype.ext (Subtype.ext
                (congrArg (fun t : {v : V // 0 < f v} => t.1) h))),
                p₁.1, (mem_closedBall_induce_iff ha_sub p₁).mp hp₁,
                p₂.1, (mem_closedBall_induce_iff hb_sub p₂).mp hp₂, hp₁₂⟩ }
      exact ⟨hf'_eff, isPathGraph_iff.mpr ⟨m, hm1, ⟨e_dom.trans epath⟩⟩⟩
    have hf'_cost_add : f x.1 + broadcastCost f' = broadcastCost f := by
      have := Fintype.ofFinite S
      rw [broadcastCost_eq_sum, broadcastCost_eq_sum]
      let Sfin : Finset V := Finset.univ.filter (· ∈ S)
      have hsum_sub : ∑ z : S, f' z = ∑ v ∈ Sfin, f v :=
        (Finset.sum_subtype Sfin (p := (· ∈ S)) (fun v => by simp [Sfin]) f).symm
      have hcompl : ∑ v ∈ Sfinᶜ, f v = f x.1 := by
        have hx_mem : x.1 ∈ Sfinᶜ := by simp [Sfin, S]
        rw [Finset.sum_eq_single x.1]
        · intro v hv hvx
          by_contra hne
          have hv_pos : 0 < f v := Nat.pos_of_ne_zero hne
          have hv_ball : v ∈ closedBall G x.1 (f x.1) := by
            simp only [Sfin, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              S, Set.mem_compl_iff, not_not] at hv
            exact hv
          exact Set.disjoint_left.mp (heff.pairwise_disjoint v x.1 hv_pos x.2 hvx)
            (mem_closedBall_self G v (f v)) hv_ball
        · intro hx; exact absurd hx_mem hx
      rw [hsum_sub, ← hcompl, add_comm, Finset.sum_add_sum_compl Sfin f]
    have hle_opt : broadcastCost f' ≤ broadcastDominationNumber G' := by
      obtain ⟨h, hh⟩ := exists_optimalBroadcast hG'_conn
      rw [← hh.cost_eq]
      let g : V → ℕ := fun v =>
        if v = x.1 then f x.1
        else if hv : v ∈ S then min (h ⟨v, hv⟩) (graphEccent G v) else 0
      have hg_dom : IsDominatingBroadcast G g := by
        refine ⟨fun v => ?_, fun u => ?_⟩
        · by_cases hvx : v = x.1
          · simp [g, hvx, hf.isDominating.le_diam x.1]
          · by_cases hvS : v ∈ S
            · simp only [g, hvx, hvS, ↓reduceIte, ↓reduceDIte]
              exact (min_le_right _ _).trans (graphEccent_le_diam hG v)
            · simp [g, hvx, hvS]
        · by_cases huS : u ∈ S
          · obtain ⟨a, ha_pos, hua⟩ := hh.isDominating.dominates ⟨u, huS⟩
            have hax : a.1 ≠ x.1 := fun heq => a.2 (heq ▸ mem_closedBall_self G x.1 (f x.1))
            have hga : g a.1 = min (h a) (graphEccent G a.1) := by
              simp [g, hax, a.2]
            refine ⟨a.1, ?_, ?_⟩
            · rw [hga]
              have hecc_pos := one_le_graphEccent hG a.1
              omega
            · rw [hga, mem_closedBall_iff_dist hG]
              have hd1 : G.dist a.1 u ≤ G'.dist a ⟨u, huS⟩ :=
                SimpleGraph.Hom.dist_le (SimpleGraph.Embedding.induce S).toHom (hG'_conn a ⟨u, huS⟩)
              have hd2 : G'.dist a ⟨u, huS⟩ ≤ h a :=
                (mem_closedBall_iff_dist hG'_conn).mp hua
              have hd3 : G.dist a.1 u ≤ graphEccent G a.1 := dist_le_graphEccent hG a.1 u
              exact le_min (hd1.trans hd2) hd3
          · refine ⟨x.1, by simp [g, x.2], ?_⟩
            simpa [g] using not_not.mp huS
      have hg_cost : broadcastCost g ≤ f x.1 + broadcastCost h := by
        have := Fintype.ofFinite S
        rw [broadcastCost_eq_sum, broadcastCost_eq_sum]
        let Sfin : Finset V := Finset.univ.filter (· ∈ S)
        have hx_notin : x.1 ∉ Sfin := by simp [Sfin, S]
        have hsplit : ∑ v : V, g v = (∑ v ∈ Sfin, g v) + ∑ v ∈ Sfinᶜ, g v :=
          (Finset.sum_add_sum_compl Sfin g).symm
        have hS_le : ∑ v ∈ Sfin, g v ≤ ∑ a : S, h a := by
          rw [Finset.sum_subtype Sfin (p := (· ∈ S)) (fun v => by simp [Sfin]) g]
          refine Finset.sum_le_sum fun a _ => ?_
          have hax : a.1 ≠ x.1 := fun heq => a.2 (heq ▸ mem_closedBall_self G x.1 (f x.1))
          simp only [g, hax, a.2, ↓reduceIte, ↓reduceDIte]
          exact min_le_left _ _
        have hSc_eq : ∑ v ∈ Sfinᶜ, g v = f x.1 := by
          rw [Finset.sum_eq_single x.1]
          · simp [g]
          · intro v hv hvx
            have hvnS : v ∉ S := by
              simp only [Sfin, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
                true_and] at hv
              exact hv
            simp [g, hvx, hvnS]
          · intro hx; exact absurd (Finset.mem_compl.mpr hx_notin) hx
        rw [hsplit, hSc_eq]
        omega
      have hmin := broadcastDominationNumber_le_cost hg_dom
      rw [← hf.cost_eq, ← hf'_cost_add] at hmin
      omega
    exact le_antisymm (broadcastDominationNumber_le_path hG'_conn)
      ((pathBroadcastDominationNumber_le_cost hf'_path).trans hle_opt)

end StructureTheorems

end Papers.arxiv_2605_20526
