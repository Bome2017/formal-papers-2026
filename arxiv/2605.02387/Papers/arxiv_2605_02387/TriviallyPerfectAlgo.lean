module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Michel Habib, Fabien de
   Montgolfier, Renaud Torfs, "On the power of standard DFS and BFS", arXiv:2605.02387v1,
   https://arxiv.org/abs/2605.02387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02387.TriviallyPerfectForest

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Section 3 (Part 2b): Linear-Time Single-Pass `maxDFS` Certifying Recognition of TPGs

This module formalizes **Algorithms 1–3**, **Property 1**, **Property 2**, **Corollary 1**
(`\label{corrmich}`), **Theorem (L518)**, and **Theorem 4** (`\label{theorem_tp}`,
`main.tex:518-608`) of Bui-Xuan–Habib–de Montgolfier–Torfs:

- Computable single-pass `maxDFS` recognition (`tpgLoop`, `tpgCertify`) and work counter
  (`tpgLoopSteps`, `tpgCertifySteps`), running in `O(|V| + |E|)` elementary operations
  (`tpgCertifySteps_le`) and returning either a certified `maxDFS` ordering + DFS forest whose
  transitive closure equals `G`, or an explicit induced `C₄`/`P₄` embedding (`tpgCertify_correct`).
- Positive and negative non-vacuity witnesses (`witness_tpgCertify_positive_and_negative`).
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section CertifyingAlgorithm

variable {V : Type*} [DecidableEq V]

/-- Single-pass `maxDFS` recognition loop implementing **Algorithms 1–2** (`main.tex:522-568`) with
pre-order ancestor-count verification: tracks `active` (vertices with `rank ≠ 0 ∧ Visited = false`),
global counters `countin` and `countout` (**Property 1**: `countin - countout = active.card`), and
parent pointers. Stops immediately with `Sum.inr (v, u, active)` at the first discovery `(u, v)`
where `countin - countout ≠ Ancestors(v)` (**Property 2** and **Corollary 1** `\label{corrmich}`).
-/
@[expose] def tpgLoop (adj : V → List V) (roots : List V) :
    ℕ → List (V × List V) → Finset V → Finset V → ℕ → ℕ → (V → Option V) → List V →
    (List V × (V → Option V)) ⊕ (V × V × Finset V)
  | 0, _, _, _, _, _, parent, revOrder => Sum.inl (revOrder.reverse, parent)
  | fuel + 1, [], visited, active, countin, countout, parent, revOrder =>
    match roots.find? (fun v ↦ decide (v ∉ visited)) with
    | none => Sum.inl (revOrder.reverse, parent)
    | some r =>
      tpgLoop adj roots fuel [(r, adj r)] (insert r visited) (insert r active)
        (countin + 1) countout parent (r :: revOrder)
  | fuel + 1, (u, []) :: stack, visited, active, countin, countout, parent, revOrder =>
    tpgLoop adj roots fuel stack visited (active.erase u) countin (countout + 1) parent revOrder
  | fuel + 1, (u, v :: vs) :: stack, visited, active, countin, countout, parent, revOrder =>
    if v ∈ visited then
      tpgLoop adj roots fuel ((u, vs) :: stack) visited active countin countout parent revOrder
    else
      let anc := (adj v).countP (fun w ↦ decide (w ∈ active))
      if countin - countout = anc then
        tpgLoop adj roots fuel ((v, adj v) :: (u, vs) :: stack) (insert v visited)
          (insert v active) (countin + 1) countout (Function.update parent v (some u))
          (v :: revOrder)
      else
        Sum.inr (v, u, active)

/-- Work (step) counter for `tpgLoop`, charging `1` per stack/adjacency-entry operation plus
`(adj v).length` when scanning `adj v` to compute `Ancestors(v)`. -/
@[expose] def tpgLoopSteps (adj : V → List V) (roots : List V) :
    ℕ → List (V × List V) → Finset V → Finset V → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | fuel + 1, [], visited, active, countin, countout =>
    match roots.find? (fun v ↦ decide (v ∉ visited)) with
    | none => 1
    | some r =>
      1 + tpgLoopSteps adj roots fuel [(r, adj r)] (insert r visited) (insert r active)
        (countin + 1) countout
  | fuel + 1, (u, []) :: stack, visited, active, countin, countout =>
    1 + tpgLoopSteps adj roots fuel stack visited (active.erase u) countin (countout + 1)
  | fuel + 1, (u, v :: vs) :: stack, visited, active, countin, countout =>
    if v ∈ visited then
      1 + tpgLoopSteps adj roots fuel ((u, vs) :: stack) visited active countin countout
    else
      let anc := (adj v).countP (fun w ↦ decide (w ∈ active))
      if countin - countout = anc then
        1 + (adj v).length +
          tpgLoopSteps adj roots fuel ((v, adj v) :: (u, vs) :: stack) (insert v visited)
            (insert v active) (countin + 1) countout
      else
        1 + (adj v).length

/-- Remaining adjacency-list length sum on a DFS stack (for linear-time termination proof). -/
private def tpgStackRem (stack : List (V × List V)) : ℕ :=
  (stack.map (fun p ↦ p.2.length)).sum

/-- Invariant for `tpgLoop` capturing **Property 1** (`countin - countout = active.card`),
**Property 2** (`anc = |N(v) ∩ active|`), **Corollary 1** (`\label{corrmich}`), stack-priority
monotonicity, and exact lockstep with `dfsLoop`. -/
private structure TpgInv {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (stack : List (V × List V)) (visited active : Finset V)
    (countin countout : ℕ) (parent : V → Option V) (revOrder : List V) : Prop where
  active_eq : ∀ w, w ∈ active ↔ w ∈ stack.map Prod.fst
  stack_nodup : (stack.map Prod.fst).Nodup
  stack_sub_vis : ∀ p ∈ stack, p.1 ∈ visited
  count_ge : countout ≤ countin
  count_diff : countin - countout = active.card
  stack_sub : ∀ p ∈ stack, p.2.Sublist (adjList G π p.1)
  stack_rem : ∀ p ∈ stack, ∀ w, G.Adj p.1 w → w ∈ visited ∨ w ∈ p.2
  stack_clique : (stack.map Prod.fst).Pairwise G.Adj
  stack_ord : (stack.map Prod.fst).Pairwise (fun a b ↦ π.symm b ≤ π.symm a)
  stack_root_pri : ∀ (h : stack ≠ []), ∀ w, w ∉ visited →
    π.symm (stack.getLast h).1 ≤ π.symm w
  stack_child_pri : ∀ (i : ℕ) (hi : i + 1 < stack.length), ∀ w, w ∉ visited →
    G.Adj stack[i + 1].1 w → π.symm stack[i].1 ≤ π.symm w
  rev_nodup : revOrder.reverse.Nodup
  vis_eq_rev : ∀ v, v ∈ visited ↔ v ∈ revOrder.reverse
  parent_none_unvis : ∀ v, v ∉ visited → parent v = none
  parent_in_vis : ∀ v p, parent v = some p → p ∈ visited ∧ v ∈ visited ∧ G.Adj p v
  parent_idx_lt : ∀ v p, parent v = some p →
    revOrder.reverse.idxOf p < revOrder.reverse.idxOf v
  parent_last : ∀ v p, parent v = some p →
    ∀ d ∈ revOrder.reverse, revOrder.reverse.idxOf p < revOrder.reverse.idxOf d →
      revOrder.reverse.idxOf d < revOrder.reverse.idxOf v → ¬ G.Adj d v
  root_no_prev : ∀ v ∈ revOrder.reverse, parent v = none →
    ∀ d ∈ revOrder.reverse, revOrder.reverse.idxOf d < revOrder.reverse.idxOf v → ¬ G.Adj d v
  stack_parent_chain : ∀ (i : ℕ) (hi : i + 1 < stack.length),
    parent stack[i].1 = some stack[i + 1].1
  stack_root_none : ∀ (h : stack ≠ []), parent (stack.getLast h).1 = none
  vis_anc_adj : ∀ v p, parent v = some p → ∀ z,
    Relation.TransGen (fun a b ↦ parent b = some a) z p → G.Adj v z
  popped_closed : ∀ u ∈ visited, u ∉ stack.map Prod.fst → ∀ w, G.Adj u w → w ∈ visited

private lemma tpgInv_init {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (π : Fin n ≃ V) :
    TpgInv G π [] ∅ ∅ 1 1 (fun _ ↦ none) [] where
  active_eq := by simp
  stack_nodup := by simp
  stack_sub_vis := by simp
  count_ge := le_rfl
  count_diff := by simp
  stack_sub := by simp
  stack_rem := by simp
  stack_clique := by simp
  stack_ord := by simp
  stack_root_pri := by simp
  stack_child_pri := by simp
  rev_nodup := by simp
  vis_eq_rev := by simp
  parent_none_unvis := by simp
  parent_in_vis := by simp
  parent_idx_lt := by simp
  parent_last := by simp
  root_no_prev := by simp
  stack_parent_chain := by simp
  stack_root_none := by simp
  vis_anc_adj := by simp
  popped_closed := by simp

/-- **Property 2** (`main.tex:591`): the scan `(adjList G π v).countP (· ∈ active)` computes the
exact number of neighbors of `v` in `active`. -/
theorem countP_adjList_eq_card_filter {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (active : Finset V) (v : V) :
    (adjList G π v).countP (fun w ↦ decide (w ∈ active)) =
      (active.filter (fun w ↦ G.Adj v w)).card := by
  have hnd : ((adjList G π v).filter (fun w ↦ decide (w ∈ active))).Nodup :=
    ((nodup_priorityList π).filter _).filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext w
  simp [mem_adjList_iff, and_comm]

/-- **Corollary 1** (`\label{corrmich}`, `main.tex:594`): when `countin - countout = active.card`,
`countin - countout = (adjList G π v).countP (· ∈ active)` iff `v` is adjacent to every active
ancestor `w ∈ active`. -/
theorem count_eq_anc_iff_forall_active_adj {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) {active : Finset V} {countin countout : ℕ}
    (hdiff : countin - countout = active.card) (v : V) :
    countin - countout = (adjList G π v).countP (fun w ↦ decide (w ∈ active)) ↔
      ∀ w ∈ active, G.Adj v w := by
  rw [hdiff, countP_adjList_eq_card_filter]
  constructor
  · intro heq w hw
    have hfull : active.filter (fun z ↦ G.Adj v z) = active :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq heq)
    exact (Finset.mem_filter.mp (hfull.symm ▸ hw)).2
  · intro hall
    have hfull : active.filter (fun z ↦ G.Adj v z) = active :=
      Finset.filter_true_of_mem hall
    rw [hfull]

private lemma tpgLoop_spec [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) :
    ∀ fuel stack visited active countin countout parent revOrder,
      TpgInv G π stack visited active countin countout parent revOrder →
      2 * (Fintype.card V - visited.card) + stack.length + tpgStackRem stack +
        (Finset.univ \ visited).sum (fun v ↦ (adjList G π v).length) + 1 ≤ fuel →
      tpgLoopSteps (adjList G π) (priorityList π) fuel stack visited active countin countout ≤
        2 * (Fintype.card V - visited.card) + stack.length + tpgStackRem stack +
          2 * (Finset.univ \ visited).sum (fun v ↦ (adjList G π v).length) + 1 ∧
      match tpgLoop (adjList G π) (priorityList π) fuel stack visited active countin countout
          parent revOrder with
      | Sum.inl (ord, par) =>
        ord = dfsLoop (adjList G π) (priorityList π) fuel stack visited revOrder ∧
        ord.Nodup ∧ (∀ v : V, v ∈ ord) ∧ ord.length = Fintype.card V ∧
        (∀ v p, par v = some p ↔
          ord.idxOf p < ord.idxOf v ∧ G.Adj p v ∧
          ∀ d, ord.idxOf p < ord.idxOf d → ord.idxOf d < ord.idxOf v → ¬ G.Adj d v) ∧
        (∀ v p, par v = some p → ∀ z,
          Relation.TransGen (fun a b ↦ par b = some a) z p → G.Adj v z)
      | Sum.inr (v, u, act) =>
        G.Adj u v ∧ u ∈ act ∧ (∃ z ∈ act, ¬ G.Adj v z) ∧
        (∀ z ∈ act, z ≠ u → G.Adj u z) ∧
        (∀ z ∈ act, π.symm z ≤ π.symm u) ∧ v ∉ act := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hfuel; omega
  | succ fuel ih =>
    intro stack visited active countin countout parent revOrder hinv hfuel
    have hcard_le : visited.card ≤ Fintype.card V := Finset.card_le_univ visited
    cases stack with
    | nil =>
      simp only [tpgLoop, tpgLoopSteps, dfsLoop_nil]
      cases hfind : (priorityList π).find? (fun v ↦ decide (v ∉ visited)) with
      | none =>
        have hall_vis : ∀ v : V, v ∈ visited := fun v ↦ by
          by_contra hnv
          have := List.find?_eq_none.mp hfind v (mem_priorityList π v)
          simp [hnv] at this
        have hall_mem : ∀ v : V, v ∈ revOrder.reverse := fun v ↦
          (hinv.vis_eq_rev v).mp (hall_vis v)
        have hlen : revOrder.reverse.length = Fintype.card V := by
          rw [← List.toFinset_card_of_nodup hinv.rev_nodup]
          have : revOrder.reverse.toFinset = Finset.univ := by
            ext v; simpa using List.mem_reverse.mp (hall_mem v)
          rw [this, Finset.card_univ]
        refine ⟨by dsimp; omega, rfl, hinv.rev_nodup, hall_mem, hlen, ?_, hinv.vis_anc_adj⟩
        intro v p
        constructor
        · intro hp
          exact ⟨hinv.parent_idx_lt v p hp, (hinv.parent_in_vis v p hp).2.2,
            fun d h1 h2 ↦ hinv.parent_last v p hp d (hall_mem d) h1 h2⟩
        · rintro ⟨hpv, hpv_adj, hlast⟩
          cases hpar : parent v with
          | none => exact (hinv.root_no_prev v (hall_mem v) hpar p (hall_mem p) hpv hpv_adj).elim
          | some q =>
            have hqv := hinv.parent_idx_lt v q hpar
            have hqv_adj := (hinv.parent_in_vis v q hpar).2.2
            have hq_last := hinv.parent_last v q hpar
            rcases lt_trichotomy (revOrder.reverse.idxOf p) (revOrder.reverse.idxOf q) with
              hlt | heq | hgt
            · exact (hlast q hlt hqv hqv_adj).elim
            · have hp_lt := List.idxOf_lt_length_of_mem (hall_mem p)
              have hq_lt := List.idxOf_lt_length_of_mem (hall_mem q)
              have heqpq : p = q := by
                have : revOrder.reverse[revOrder.reverse.idxOf p]'hp_lt =
                    revOrder.reverse[revOrder.reverse.idxOf q]'hq_lt := by simp [heq]
                simpa using this
              rw [heqpq]
            · exact (hq_last p (hall_mem p) hgt hpv hpv_adj).elim
      | some r =>
        have hr_nvis : r ∉ visited := by simpa using List.find?_some hfind
        have hr_nrev : r ∉ revOrder.reverse := fun hm ↦ hr_nvis ((hinv.vis_eq_rev r).mpr hm)
        have hact_emp : active = ∅ := by
          ext w; simp [hinv.active_eq]
        have hrev_eq : (r :: revOrder).reverse = revOrder.reverse ++ [r] := List.reverse_cons
        have hpref : revOrder.reverse <+: revOrder.reverse ++ [r] := List.prefix_append _ _
        have hno_old : ∀ u ∈ revOrder.reverse, ¬ G.Adj u r := fun u hu hur ↦
          hr_nvis (hinv.popped_closed u ((hinv.vis_eq_rev u).mpr hu) (by simp) r hur)
        have hinv' : TpgInv G π [(r, adjList G π r)] (insert r visited) (insert r active)
            (countin + 1) countout parent (r :: revOrder) := by
          refine
            { active_eq := fun w ↦ by simp [hact_emp]
              stack_nodup := by simp
              stack_sub_vis := by simp
              count_ge := by have := hinv.count_ge; omega
              count_diff := by
                have := hinv.count_ge; have := hinv.count_diff
                simp [hact_emp] at this ⊢; omega
              stack_sub := by simp
              stack_rem := fun p hp w hw ↦ by
                simp only [List.mem_singleton] at hp; subst hp
                exact Or.inr ((mem_adjList_iff G π).mpr hw)
              stack_clique := by simp
              stack_ord := by simp
              stack_root_pri := fun _ w hw ↦ by
                have hw' : w ∉ visited := fun hm ↦ hw (Finset.mem_insert_of_mem hm)
                exact priority_le_of_find?_eq_some (List.Sublist.refl _) hfind
                  (mem_priorityList π w) (by simp [hw'])
              stack_child_pri := by simp
              rev_nodup := by
                rw [hrev_eq, List.nodup_append]
                exact ⟨hinv.rev_nodup, by simp, fun a ha b hb h ↦ by
                  subst h; exact hr_nrev (List.mem_singleton.mp hb ▸ ha)⟩
              vis_eq_rev := fun v ↦ by
                rw [hrev_eq]; simp [hinv.vis_eq_rev, or_comm]
              parent_none_unvis := fun v hv ↦
                hinv.parent_none_unvis v (fun hm ↦ hv (Finset.mem_insert_of_mem hm))
              parent_in_vis := fun v p hp ↦ by
                obtain ⟨h1, h2, h3⟩ := hinv.parent_in_vis v p hp
                exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3⟩
              parent_idx_lt := fun v p hp ↦ by
                obtain ⟨h1, h2, _⟩ := hinv.parent_in_vis v p hp
                rw [hrev_eq, idxOf_eq_of_isPrefix hpref ((hinv.vis_eq_rev p).mp h1),
                  idxOf_eq_of_isPrefix hpref ((hinv.vis_eq_rev v).mp h2)]
                exact hinv.parent_idx_lt v p hp
              parent_last := fun v p hp d hd hpd hdv ↦ by
                obtain ⟨h1, h2, _⟩ := hinv.parent_in_vis v p hp
                have hp_old := (hinv.vis_eq_rev p).mp h1
                have hv_old := (hinv.vis_eq_rev v).mp h2
                rw [hrev_eq] at hd hpd hdv
                rw [idxOf_eq_of_isPrefix hpref hp_old] at hpd
                rw [idxOf_eq_of_isPrefix hpref hv_old] at hdv
                rcases List.mem_append.mp hd with hd_old | hd_r
                · rw [idxOf_eq_of_isPrefix hpref hd_old] at hpd hdv
                  exact hinv.parent_last v p hp d hd_old hpd hdv
                · rcases List.mem_singleton.mp hd_r with rfl
                  have hlt_r := idxOf_lt_of_isPrefix_mem_notMem hpref hv_old
                    (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hr_nrev
                  rw [idxOf_eq_of_isPrefix hpref hv_old] at hlt_r
                  omega
              root_no_prev := fun v hv hpar d hd hdv ↦ by
                rw [hrev_eq] at hv hd hdv
                rcases List.mem_append.mp hv with hv_old | hv_r
                · rw [idxOf_eq_of_isPrefix hpref hv_old] at hdv
                  rcases List.mem_append.mp hd with hd_old | hd_r
                  · rw [idxOf_eq_of_isPrefix hpref hd_old] at hdv
                    exact hinv.root_no_prev v hv_old hpar d hd_old hdv
                  · rcases List.mem_singleton.mp hd_r with rfl
                    have hlt_r := idxOf_lt_of_isPrefix_mem_notMem hpref hv_old
                      (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hr_nrev
                    rw [idxOf_eq_of_isPrefix hpref hv_old] at hlt_r
                    omega
                · rw [List.mem_singleton.mp hv_r] at hdv ⊢
                  rcases List.mem_append.mp hd with hd_old | hd_r
                  · exact hno_old d hd_old
                  · rw [List.mem_singleton.mp hd_r] at hdv; omega
              stack_parent_chain := by simp
              stack_root_none := fun _ ↦ hinv.parent_none_unvis r hr_nvis
              vis_anc_adj := hinv.vis_anc_adj
              popped_closed := fun u hu hnot w hw ↦ by
                rcases Finset.mem_insert.mp hu with rfl | hu_old
                · exact (hnot (by simp)).elim
                · exact Finset.mem_insert_of_mem (hinv.popped_closed u hu_old (by simp) w hw) }
        have hlt : visited.card < Fintype.card V := by
          have : visited.card < (insert r visited).card := by
            rw [Finset.card_insert_of_notMem hr_nvis]; omega
          exact lt_of_lt_of_le this (Finset.card_le_univ _)
        have hsum_eq :
            (Finset.univ \ visited).sum (fun v ↦ (adjList G π v).length) =
            (adjList G π r).length +
              (Finset.univ \ insert r visited).sum (fun v ↦ (adjList G π v).length) := by
          have hmem : r ∈ Finset.univ \ visited := by simp [hr_nvis]
          have herase : (Finset.univ \ visited).erase r = Finset.univ \ insert r visited := by
            ext v; simp [not_or]
          rw [← Finset.add_sum_erase _ _ hmem, herase]
        have hpot :
            2 * (Fintype.card V - (insert r visited).card) +
              ([(r, adjList G π r)] : List (V × List V)).length +
              tpgStackRem [(r, adjList G π r)] +
              (Finset.univ \ insert r visited).sum (fun v ↦ (adjList G π v).length) + 1 =
            2 * (Fintype.card V - visited.card) + ([] : List (V × List V)).length +
              tpgStackRem ([] : List (V × List V)) +
              (Finset.univ \ visited).sum (fun v ↦ (adjList G π v).length) := by
          rw [Finset.card_insert_of_notMem hr_nvis, hsum_eq]
          simp only [tpgStackRem, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.length_cons, List.length_nil]
          omega
        have hrec := ih [(r, adjList G π r)] (insert r visited) (insert r active)
          (countin + 1) countout parent (r :: revOrder) hinv' (by omega)
        refine ⟨?_, hrec.2⟩
        have hst := hrec.1
        rw [Finset.card_insert_of_notMem hr_nvis] at hst
        simp only [tpgStackRem, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.length_cons, List.length_nil] at hst ⊢
        omega
    | cons frame rest =>
      rcases frame with ⟨u, us⟩
      cases us with
      | nil =>
        simp only [tpgLoop, tpgLoopSteps, dfsLoop_cons_nil]
        have hu_nrest : u ∉ rest.map Prod.fst := (List.nodup_cons.mp hinv.stack_nodup).1
        have hu_act : u ∈ active := (hinv.active_eq u).mpr (by simp)
        have hinv' : TpgInv G π rest visited (active.erase u) countin (countout + 1)
            parent revOrder := by
          refine
            { active_eq := fun w ↦ by
                simp only [Finset.mem_erase, hinv.active_eq, List.map_cons, List.mem_cons]
                constructor
                · rintro ⟨hne, rfl | hm⟩
                  · exact (hne rfl).elim
                  · exact hm
                · intro hm; exact ⟨fun h ↦ hu_nrest (h ▸ hm), Or.inr hm⟩
              stack_nodup := (List.nodup_cons.mp hinv.stack_nodup).2
              stack_sub_vis := fun p hp ↦ hinv.stack_sub_vis p (List.mem_cons_of_mem _ hp)
              count_ge := by
                have := hinv.count_diff
                have : 1 ≤ active.card := Finset.card_pos.mpr ⟨u, hu_act⟩
                omega
              count_diff := by
                have := hinv.count_ge; have := hinv.count_diff
                rw [Finset.card_erase_of_mem hu_act]
                have : 1 ≤ active.card := Finset.card_pos.mpr ⟨u, hu_act⟩
                omega
              stack_sub := fun p hp ↦ hinv.stack_sub p (List.mem_cons_of_mem _ hp)
              stack_rem := fun p hp ↦ hinv.stack_rem p (List.mem_cons_of_mem _ hp)
              stack_clique := (List.pairwise_cons.mp hinv.stack_clique).2
              stack_ord := (List.pairwise_cons.mp hinv.stack_ord).2
              stack_root_pri := fun hne w hw ↦ by
                have hne' : (u, []) :: rest ≠ [] := List.cons_ne_nil _ _
                simpa [List.getLast_cons hne] using hinv.stack_root_pri hne' w hw
              stack_child_pri := fun i hi w hw hadj ↦
                hinv.stack_child_pri (i + 1) (by simp; omega) w hw hadj
              rev_nodup := hinv.rev_nodup
              vis_eq_rev := hinv.vis_eq_rev
              parent_none_unvis := hinv.parent_none_unvis
              parent_in_vis := hinv.parent_in_vis
              parent_idx_lt := hinv.parent_idx_lt
              parent_last := hinv.parent_last
              root_no_prev := hinv.root_no_prev
              stack_parent_chain := fun i hi ↦ hinv.stack_parent_chain (i + 1) (by simp; omega)
              stack_root_none := fun hne ↦ by
                have hne' : (u, []) :: rest ≠ [] := List.cons_ne_nil _ _
                simpa [List.getLast_cons hne] using hinv.stack_root_none hne'
              vis_anc_adj := hinv.vis_anc_adj
              popped_closed := fun a ha hnot w hw ↦ by
                by_cases hau : a = u
                · subst hau
                  rcases hinv.stack_rem (a, []) (List.mem_cons_self ..) w hw with hv | hm
                  · exact hv
                  · simp at hm
                · exact hinv.popped_closed a ha (fun hm ↦ by
                    rcases List.mem_cons.mp hm with rfl | hm'
                    · exact hau rfl
                    · exact hnot hm') w hw }
        have hrem : tpgStackRem ((u, []) :: rest) = tpgStackRem rest := by simp [tpgStackRem]
        have hrec := ih rest visited (active.erase u) countin (countout + 1) parent revOrder hinv'
          (by simp only [List.length_cons, hrem] at hfuel ⊢; omega)
        refine ⟨?_, hrec.2⟩
        have hst := hrec.1
        simp only [List.length_cons, hrem] at hst ⊢
        omega
      | cons v vs =>
        simp only [tpgLoop, tpgLoopSteps, dfsLoop_cons_cons]
        by_cases hv : v ∈ visited
        · simp only [hv, ↓reduceIte]
          have hinv' : TpgInv G π ((u, vs) :: rest) visited active countin countout
              parent revOrder := by
            refine
              { active_eq := hinv.active_eq
                stack_nodup := hinv.stack_nodup
                stack_sub_vis := fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact hinv.stack_sub_vis (u, v :: vs) (List.mem_cons_self ..)
                  · exact hinv.stack_sub_vis p (List.mem_cons_of_mem _ hp')
                count_ge := hinv.count_ge
                count_diff := hinv.count_diff
                stack_sub := fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact (List.sublist_cons_self v vs).trans
                      (hinv.stack_sub (u, v :: vs) (List.mem_cons_self ..))
                  · exact hinv.stack_sub p (List.mem_cons_of_mem _ hp')
                stack_rem := fun p hp w hw ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · rcases hinv.stack_rem (u, v :: vs) (List.mem_cons_self ..) w hw with h1 | h2
                    · exact Or.inl h1
                    · rcases List.mem_cons.mp h2 with rfl | h2'
                      · exact Or.inl hv
                      · exact Or.inr h2'
                  · exact hinv.stack_rem p (List.mem_cons_of_mem _ hp') w hw
                stack_clique := hinv.stack_clique
                stack_ord := hinv.stack_ord
                stack_root_pri := fun hne w hw ↦ by
                  have hne' : (u, v :: vs) :: rest ≠ [] := List.cons_ne_nil _ _
                  cases rest with
                  | nil => simpa using hinv.stack_root_pri hne' w hw
                  | cons q qs =>
                    simpa [List.getLast_cons (List.cons_ne_nil q qs)] using
                      hinv.stack_root_pri hne' w hw
                stack_child_pri := fun i hi w hw hadj ↦ by
                  cases i with
                  | zero => simpa using hinv.stack_child_pri 0 (by simpa using hi) w hw hadj
                  | succ k => simpa using hinv.stack_child_pri (k + 1) (by simpa using hi) w hw hadj
                rev_nodup := hinv.rev_nodup
                vis_eq_rev := hinv.vis_eq_rev
                parent_none_unvis := hinv.parent_none_unvis
                parent_in_vis := hinv.parent_in_vis
                parent_idx_lt := hinv.parent_idx_lt
                parent_last := hinv.parent_last
                root_no_prev := hinv.root_no_prev
                stack_parent_chain := fun i hi ↦ by
                  cases i with
                  | zero => simpa using hinv.stack_parent_chain 0 (by simpa using hi)
                  | succ k =>
                    exact hinv.stack_parent_chain (k + 1)
                      (by simp only [List.length_cons] at hi ⊢; omega)
                stack_root_none := fun hne ↦ by
                  have hne' : (u, v :: vs) :: rest ≠ [] := List.cons_ne_nil _ _
                  cases rest with
                  | nil => simpa using hinv.stack_root_none hne'
                  | cons q qs =>
                    simpa [List.getLast_cons (List.cons_ne_nil q qs)] using
                      hinv.stack_root_none hne'
                vis_anc_adj := hinv.vis_anc_adj
                popped_closed := hinv.popped_closed }
          have hrem : tpgStackRem ((u, v :: vs) :: rest) =
              tpgStackRem ((u, vs) :: rest) + 1 := by
            simp only [tpgStackRem, List.map_cons, List.sum_cons, List.length_cons]; omega
          have hrec := ih ((u, vs) :: rest) visited active countin countout parent revOrder hinv'
            (by simp only [List.length_cons, hrem] at hfuel ⊢; omega)
          refine ⟨?_, hrec.2⟩
          have hst := hrec.1
          simp only [List.length_cons, hrem] at hst ⊢
          omega
        · simp only [hv, ↓reduceIte]
          -- `v ∉ visited`: check `countin - countout = anc`!
          have huv : G.Adj u v := (mem_adjList_iff G π).mp
            ((hinv.stack_sub (u, v :: vs) (List.mem_cons_self ..)).subset (List.mem_cons_self ..))
          have hv_nact : v ∉ active := fun hm ↦ by
            have := (hinv.active_eq v).mp hm
            rcases List.mem_map.mp this with ⟨p, hp, rfl⟩
            exact hv (hinv.stack_sub_vis p hp)
          by_cases heq_anc : countin - countout =
              (adjList G π v).countP (fun w ↦ decide (w ∈ active))
          · simp only [heq_anc, ↓reduceIte]
            -- Passed ancestor check: `∀ w ∈ active, G.Adj v w`!
            have hv_all_act : ∀ w ∈ active, G.Adj v w :=
              (count_eq_anc_iff_forall_active_adj G π hinv.count_diff v).mp heq_anc
            have hv_nrev : v ∉ revOrder.reverse := fun hm ↦ hv ((hinv.vis_eq_rev v).mpr hm)
            have hrev_eq : (v :: revOrder).reverse = revOrder.reverse ++ [v] := List.reverse_cons
            have hpref : revOrder.reverse <+: revOrder.reverse ++ [v] := List.prefix_append _ _
            have hu_vis : u ∈ visited := hinv.stack_sub_vis (u, v :: vs) (List.mem_cons_self ..)
            have hu_old : u ∈ revOrder.reverse := (hinv.vis_eq_rev u).mp hu_vis
            -- Every earlier neighbor `x` of `v` is on the stack, hence `idxOf x ≤ idxOf u`!
            have hstack_rev_idx : ∀ a ∈ ((u, v :: vs) :: rest).map Prod.fst,
                revOrder.reverse.idxOf a ≤ revOrder.reverse.idxOf u := by
              intro a ha
              rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
              have hk' : k < ((u, v :: vs) :: rest).length := by simpa using hk
              have hchain_le : ∀ j (hj : j < ((u, v :: vs) :: rest).length),
                  revOrder.reverse.idxOf (((u, v :: vs) :: rest)[j]'hj).1 ≤
                  revOrder.reverse.idxOf u := by
                intro j
                induction j with
                | zero => intro _; exact le_rfl
                | succ m ihm =>
                  intro hm
                  have hm1 : m < ((u, v :: vs) :: rest).length := by omega
                  have hp_m := hinv.stack_parent_chain m hm
                  have hlt := hinv.parent_idx_lt _ _ hp_m
                  exact le_trans (le_of_lt hlt) (ihm hm1)
              have hget : (((u, v :: vs) :: rest).map Prod.fst)[k]'hk =
                  (((u, v :: vs) :: rest)[k]'hk').1 := List.getElem_map Prod.fst
              rw [hget]
              exact hchain_le k hk'
            have hstack_pri_v : ∀ w ∈ ((u, v :: vs) :: rest).map Prod.fst,
                π.symm w ≤ π.symm v := by
              intro w hw
              rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
              have hk' : k < ((u, v :: vs) :: rest).length := by simpa using hk
              have hget : (((u, v :: vs) :: rest).map Prod.fst)[k]'hk =
                  (((u, v :: vs) :: rest)[k]'hk').1 := List.getElem_map Prod.fst
              rw [hget]
              by_cases hlast : k + 1 = ((u, v :: vs) :: rest).length
              · have hne : (u, v :: vs) :: rest ≠ [] := List.cons_ne_nil _ _
                have heq_last : ((u, v :: vs) :: rest)[k]'hk' =
                  ((u, v :: vs) :: rest).getLast hne := by
                  rw [List.getLast_eq_getElem]
                  congr 1; omega
                rw [heq_last]
                exact hinv.stack_root_pri hne v hv
              · have hk1 : k + 1 < ((u, v :: vs) :: rest).length := by omega
                have hmem_act : (((u, v :: vs) :: rest)[k + 1]'hk1).1 ∈ active :=
                  (hinv.active_eq _).mpr (List.mem_map.mpr ⟨_, List.getElem_mem hk1, rfl⟩)
                have hadj_k1 : G.Adj (((u, v :: vs) :: rest)[k + 1]'hk1).1 v :=
                  (hv_all_act _ hmem_act).symm
                exact hinv.stack_child_pri k hk1 v hv hadj_k1
            let par' := Function.update parent v (some u)
            have hpar_self : par' v = some u := Function.update_self v (some u) parent
            have hpar_ne : ∀ {x : V}, x ≠ v → par' x = parent x := fun h ↦
              Function.update_of_ne h (some u) parent
            have hanc_u_in_act : ∀ z, Relation.TransGen (fun a b ↦ par' b = some a) z u →
                z ∈ active := by
              have hpar_eq_vis : ∀ x ∈ visited, par' x = parent x := fun x hx ↦
                hpar_ne (fun h ↦ hv (h ▸ hx))
              have hstack_anc : ∀ (k : ℕ) (hk : k < ((u, v :: vs) :: rest).length),
                  ∀ z, Relation.TransGen (fun a b ↦ par' b = some a) z
                    (((u, v :: vs) :: rest)[k]'hk).1 →
                    ∃ j, k < j ∧ ∃ hj : j < ((u, v :: vs) :: rest).length,
                      z = (((u, v :: vs) :: rest)[j]'hj).1 := by
                intro k hk z htr
                suffices hgen : ∀ a b, Relation.TransGen (fun x y ↦ par' y = some x) a b →
                    ∀ (k : ℕ) (hk : k < ((u, v :: vs) :: rest).length),
                      b = (((u, v :: vs) :: rest)[k]'hk).1 →
                      ∃ j, k < j ∧ ∃ hj : j < ((u, v :: vs) :: rest).length,
                        a = (((u, v :: vs) :: rest)[j]'hj).1 by
                  exact hgen z _ htr k hk rfl
                intro a b htr
                induction htr with
                | @single b hab =>
                  intro k hk hb
                  subst hb
                  have hb_vis := hinv.stack_sub_vis _ (List.getElem_mem hk)
                  rw [hpar_eq_vis _ hb_vis] at hab
                  by_cases hlast : k + 1 = ((u, v :: vs) :: rest).length
                  · have hne : (u, v :: vs) :: rest ≠ [] := List.cons_ne_nil _ _
                    have heq_last : ((u, v :: vs) :: rest)[k]'hk =
                        ((u, v :: vs) :: rest).getLast hne := by
                      rw [List.getLast_eq_getElem]; congr 1; omega
                    rw [heq_last, hinv.stack_root_none hne] at hab
                    exact nomatch hab
                  · have hk1 : k + 1 < ((u, v :: vs) :: rest).length := by omega
                    have hp_k := hinv.stack_parent_chain k hk1
                    exact ⟨k + 1, by omega, hk1, Option.some.inj (hab.symm.trans hp_k)⟩
                | @tail b c _ hbc ihab =>
                  intro k hk hc
                  subst hc
                  have hc_vis := hinv.stack_sub_vis _ (List.getElem_mem hk)
                  rw [hpar_eq_vis _ hc_vis] at hbc
                  by_cases hlast : k + 1 = ((u, v :: vs) :: rest).length
                  · have hne : (u, v :: vs) :: rest ≠ [] := List.cons_ne_nil _ _
                    have heq_last : ((u, v :: vs) :: rest)[k]'hk =
                        ((u, v :: vs) :: rest).getLast hne := by
                      rw [List.getLast_eq_getElem]; congr 1; omega
                    rw [heq_last, hinv.stack_root_none hne] at hbc
                    exact nomatch hbc
                  · have hk1 : k + 1 < ((u, v :: vs) :: rest).length := by omega
                    have hp_k := hinv.stack_parent_chain k hk1
                    have hbeq : b = (((u, v :: vs) :: rest)[k + 1]'hk1).1 :=
                      Option.some.inj (hbc.symm.trans hp_k)
                    obtain ⟨j, hkj, hj, rfl⟩ := ihab (k + 1) hk1 hbeq
                    exact ⟨j, by omega, hj, rfl⟩
              intro z htr
              obtain ⟨j, _, hj, rfl⟩ := hstack_anc 0 (by simp) z htr
              exact (hinv.active_eq _).mpr (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
            have hmap_eq : ((u, vs) :: rest).map Prod.fst = ((u, v :: vs) :: rest).map Prod.fst :=
              rfl
            have hinv' : TpgInv G π ((v, adjList G π v) :: (u, vs) :: rest) (insert v visited)
                (insert v active) (countin + 1) countout par' (v :: revOrder) := by
              refine
                { active_eq := fun w ↦ by
                    rw [Finset.mem_insert, List.map_cons, hmap_eq, List.mem_cons]
                    exact or_congr_right (hinv.active_eq w)
                  stack_nodup := by
                    rw [List.map_cons, hmap_eq, List.nodup_cons]
                    exact ⟨fun hm ↦ hv_nact ((hinv.active_eq v).mpr hm), hinv.stack_nodup⟩
                  stack_sub_vis := fun p hp ↦ by
                    rcases List.mem_cons.mp hp with rfl | hp1
                    · exact Finset.mem_insert_self ..
                    · rcases List.mem_cons.mp hp1 with rfl | hp2
                      · exact Finset.mem_insert_of_mem hu_vis
                      · exact Finset.mem_insert_of_mem
                          (hinv.stack_sub_vis p (List.mem_cons_of_mem _ hp2))
                  count_ge := by have := hinv.count_ge; omega
                  count_diff := by
                    have := hinv.count_ge; have := hinv.count_diff
                    rw [Finset.card_insert_of_notMem hv_nact]; omega
                  stack_sub := fun p hp ↦ by
                    rcases List.mem_cons.mp hp with rfl | hp1
                    · exact List.Sublist.refl _
                    · rcases List.mem_cons.mp hp1 with rfl | hp2
                      · exact (List.sublist_cons_self v vs).trans
                          (hinv.stack_sub (u, v :: vs) (List.mem_cons_self ..))
                      · exact hinv.stack_sub p (List.mem_cons_of_mem _ hp2)
                  stack_rem := fun p hp w hw ↦ by
                    rcases List.mem_cons.mp hp with rfl | hp1
                    · exact Or.inr ((mem_adjList_iff G π).mpr hw)
                    · rcases List.mem_cons.mp hp1 with rfl | hp2
                      · rcases hinv.stack_rem (u, v :: vs) (List.mem_cons_self ..) w hw with h1 | h2
                        · exact Or.inl (Finset.mem_insert_of_mem h1)
                        · rcases List.mem_cons.mp h2 with rfl | h2'
                          · exact Or.inl (Finset.mem_insert_self ..)
                          · exact Or.inr h2'
                      · rcases hinv.stack_rem p (List.mem_cons_of_mem _ hp2) w hw with h1 | h2
                        · exact Or.inl (Finset.mem_insert_of_mem h1)
                        · exact Or.inr h2
                  stack_clique := by
                    rw [List.map_cons, hmap_eq, List.pairwise_cons]
                    exact ⟨fun w hw ↦ hv_all_act w ((hinv.active_eq w).mpr hw), hinv.stack_clique⟩
                  stack_ord := by
                    rw [List.map_cons, hmap_eq, List.pairwise_cons]
                    exact ⟨hstack_pri_v, hinv.stack_ord⟩
                  stack_root_pri := fun _ w hw ↦ by
                    have hne' : (u, v :: vs) :: rest ≠ [] := List.cons_ne_nil _ _
                    have hw' : w ∉ visited := fun hm ↦ hw (Finset.mem_insert_of_mem hm)
                    cases rest with
                    | nil => simpa using hinv.stack_root_pri hne' w hw'
                    | cons q qs =>
                      simpa [List.getLast_cons (List.cons_ne_nil _ _),
                        List.getLast_cons (List.cons_ne_nil q qs)] using
                        hinv.stack_root_pri hne' w hw'
                  stack_child_pri := fun i hi w hw hadj ↦ by
                    have hw' : w ∉ visited := fun hm ↦ hw (Finset.mem_insert_of_mem hm)
                    cases i with
                    | zero =>
                      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hadj ⊢
                      have hmem_vvs : w ∈ v :: vs :=
                        (hinv.stack_rem (u,
                          v :: vs) (List.mem_cons_self ..) w hadj).resolve_left hw'
                      rcases List.mem_cons.mp hmem_vvs with rfl | hw_vs
                      · exact le_rfl
                      · have hsub_all : (v :: vs).Sublist (priorityList π) :=
                          (hinv.stack_sub (u, v :: vs) (List.mem_cons_self ..)).trans
                            List.filter_sublist
                        have hne : w ≠ v := fun heq ↦ hw (heq ▸ Finset.mem_insert_self ..)
                        have hidx_v : (v :: vs).idxOf v = 0 := List.idxOf_cons_self
                        have hidx_w : 0 < (v :: vs).idxOf w := by
                          rw [List.idxOf_cons_ne _ hne.symm]; omega
                        exact le_of_lt (priority_lt_of_sublist_idxOf_lt hsub_all
                          (List.mem_cons_self ..) (List.mem_cons_of_mem v hw_vs) (by omega))
                    | succ k =>
                      cases k with
                      | zero =>
                        exact hinv.stack_child_pri 0 (by simpa using hi) w hw' hadj
                      | succ m =>
                        exact hinv.stack_child_pri (m + 1) (by simpa using hi) w hw' hadj
                  rev_nodup := by
                    rw [hrev_eq, List.nodup_append]
                    exact ⟨hinv.rev_nodup, by simp, fun a ha b hb h ↦ by
                      subst h; exact hv_nrev (List.mem_singleton.mp hb ▸ ha)⟩
                  vis_eq_rev := fun w ↦ by
                    rw [hrev_eq]; simp [hinv.vis_eq_rev, or_comm]
                  parent_none_unvis := fun w hw ↦ by
                    have hne : w ≠ v := fun h ↦ hw (h ▸ Finset.mem_insert_self ..)
                    have hw' : w ∉ visited := fun hm ↦ hw (Finset.mem_insert_of_mem hm)
                    rw [hpar_ne hne]
                    exact hinv.parent_none_unvis w hw'
                  parent_in_vis := fun a p hp ↦ by
                    by_cases hav : a = v
                    · subst a
                      rw [hpar_self] at hp
                      rcases Option.some.inj hp with rfl
                      exact ⟨Finset.mem_insert_of_mem hu_vis, Finset.mem_insert_self .., huv⟩
                    · rw [hpar_ne hav] at hp
                      obtain ⟨h1, h2, h3⟩ := hinv.parent_in_vis a p hp
                      exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3⟩
                  parent_idx_lt := fun a p hp ↦ by
                    rw [hrev_eq]
                    by_cases hav : a = v
                    · subst a
                      rw [hpar_self] at hp
                      rcases Option.some.inj hp with rfl
                      exact idxOf_lt_of_isPrefix_mem_notMem hpref hu_old
                        (List.mem_append_right _ (by simp)) hv_nrev
                    · rw [hpar_ne hav] at hp
                      obtain ⟨h1, h2, _⟩ := hinv.parent_in_vis a p hp
                      rw [idxOf_eq_of_isPrefix hpref ((hinv.vis_eq_rev p).mp h1),
                        idxOf_eq_of_isPrefix hpref ((hinv.vis_eq_rev a).mp h2)]
                      exact hinv.parent_idx_lt a p hp
                  parent_last := fun a p hp d hd hpd hda ↦ by
                    rw [hrev_eq] at hd hpd hda
                    by_cases hav : a = v
                    · subst a
                      rw [hpar_self] at hp
                      rcases Option.some.inj hp with rfl
                      rcases List.mem_append.mp hd with hd_old | hd_v
                      · rw [idxOf_eq_of_isPrefix hpref hu_old,
                          idxOf_eq_of_isPrefix hpref hd_old] at hpd
                        intro hdv
                        have hd_st : d ∈ ((u, v :: vs) :: rest).map Prod.fst := by
                          by_contra hnot
                          exact hv (hinv.popped_closed d ((hinv.vis_eq_rev d).mpr hd_old) hnot v
                            hdv)
                        exact not_lt_of_ge (hstack_rev_idx d hd_st) hpd
                      · rw [List.mem_singleton.mp hd_v] at hda; omega
                    · rw [hpar_ne hav] at hp
                      obtain ⟨h1, h2, _⟩ := hinv.parent_in_vis a p hp
                      have hp_old := (hinv.vis_eq_rev p).mp h1
                      have ha_old := (hinv.vis_eq_rev a).mp h2
                      rw [idxOf_eq_of_isPrefix hpref hp_old] at hpd
                      rw [idxOf_eq_of_isPrefix hpref ha_old] at hda
                      rcases List.mem_append.mp hd with hd_old | hd_v
                      · rw [idxOf_eq_of_isPrefix hpref hd_old] at hpd hda
                        exact hinv.parent_last a p hp d hd_old hpd hda
                      · have hdv : d = v := List.mem_singleton.mp hd_v
                        rw [hdv] at hda
                        have hlt_v := idxOf_lt_of_isPrefix_mem_notMem hpref ha_old
                          (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hv_nrev
                        rw [idxOf_eq_of_isPrefix hpref ha_old] at hlt_v
                        omega
                  root_no_prev := fun a ha hpar d hd hda ↦ by
                    rw [hrev_eq] at ha hd hda
                    by_cases hav : a = v
                    · subst hav; simp [par'] at hpar
                    · rw [hpar_ne hav] at hpar
                      have ha_old : a ∈ revOrder.reverse := by
                        rcases List.mem_append.mp ha with h1 | h2
                        · exact h1
                        · exact (hav (List.mem_singleton.mp h2)).elim
                      rw [idxOf_eq_of_isPrefix hpref ha_old] at hda
                      rcases List.mem_append.mp hd with hd_old | hd_v
                      · rw [idxOf_eq_of_isPrefix hpref hd_old] at hda
                        exact hinv.root_no_prev a ha_old hpar d hd_old hda
                      · have hdv : d = v := List.mem_singleton.mp hd_v
                        rw [hdv] at hda
                        have hlt_v := idxOf_lt_of_isPrefix_mem_notMem hpref ha_old
                          (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hv_nrev
                        rw [idxOf_eq_of_isPrefix hpref ha_old] at hlt_v
                        omega
                  stack_parent_chain := fun i hi ↦ by
                    cases i with
                    | zero => simp [par']
                    | succ k =>
                      have hk_lt : k + 1 < ((u, v :: vs) :: rest).length := by simpa using hi
                      have hne : (((u, vs) :: rest)[k]'(by simpa using Nat.lt_of_succ_lt hk_lt)).1 ≠
                        v := by
                        intro heq
                        have hmem : (((u,
                          vs) :: rest)[k]'(by simpa using Nat.lt_of_succ_lt hk_lt)).1 ∈
                            ((u, v :: vs) :: rest).map Prod.fst := by
                          cases k with
                          | zero => simp
                          | succ m =>
                            exact List.mem_cons_of_mem u (List.mem_map.mpr ⟨_, List.getElem_mem _,
                              rfl⟩)
                        exact hv_nact ((hinv.active_eq v).mpr (heq ▸ hmem))
                      dsimp only [List.getElem_cons_succ]
                      rw [hpar_ne hne]
                      cases k with
                      | zero => simpa using hinv.stack_parent_chain 0 hk_lt
                      | succ m =>
                        exact hinv.stack_parent_chain (m + 1) hk_lt
                  stack_root_none := fun _ ↦ by
                    have hne' : (u, v :: vs) :: rest ≠ [] := List.cons_ne_nil _ _
                    have hroot_mem : (((u, v :: vs) :: rest).getLast hne').1 ∈
                        ((u, v :: vs) :: rest).map Prod.fst :=
                      List.mem_map.mpr ⟨_, List.getLast_mem hne', rfl⟩
                    have hne_v : (((u, v :: vs) :: rest).getLast hne').1 ≠ v := fun h ↦
                      hv_nact ((hinv.active_eq v).mpr (h ▸ hroot_mem))
                    cases rest with
                    | nil =>
                      simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
                      have hu_nev : u ≠ v := huv.ne
                      rw [hpar_ne hu_nev]
                      simpa using hinv.stack_root_none hne'
                    | cons q qs =>
                      simp only [List.getLast_cons (List.cons_ne_nil _ _)]
                      have hne_last : ((q :: qs).getLast (List.cons_ne_nil q qs)).1 ≠ v := by
                        simpa [List.getLast_cons (List.cons_ne_nil q qs)] using hne_v
                      rw [hpar_ne hne_last]
                      simpa [List.getLast_cons (List.cons_ne_nil q qs)] using
                        hinv.stack_root_none hne'
                  vis_anc_adj := fun a p hp z htr ↦ by
                    by_cases hav : a = v
                    · subst a
                      rw [hpar_self] at hp
                      rcases Option.some.inj hp with rfl
                      exact hv_all_act z (hanc_u_in_act z htr)
                    · rw [hpar_ne hav] at hp
                      have htr_old : ∀ x y, Relation.TransGen (fun c d ↦ par' d = some c) x y →
                          y ∈ visited → Relation.TransGen (fun c d ↦ parent d = some c) x y := by
                        intro x y ht
                        induction ht with
                        | @single y hxy =>
                          intro hy
                          rw [hpar_ne (fun h ↦ hv (h ▸ hy))] at hxy
                          exact Relation.TransGen.single hxy
                        | @tail y w _ hyw ihxy =>
                          intro hw
                          rw [hpar_ne (fun h ↦ hv (h ▸ hw))] at hyw
                          have hy_vis := (hinv.parent_in_vis w y hyw).1
                          exact Relation.TransGen.tail (ihxy hy_vis) hyw
                      exact hinv.vis_anc_adj a p hp z
                        (htr_old z p htr (hinv.parent_in_vis a p hp).1)
                  popped_closed := fun a ha hnot w hw ↦ by
                    rcases Finset.mem_insert.mp ha with rfl | ha_old
                    · exact (hnot (by simp)).elim
                    · exact Finset.mem_insert_of_mem (hinv.popped_closed a ha_old (fun hm ↦
                        hnot (List.mem_cons_of_mem v hm)) w hw) }
            have hlt : visited.card < Fintype.card V := by
              have : visited.card < (insert v visited).card := by
                rw [Finset.card_insert_of_notMem hv]; omega
              exact lt_of_lt_of_le this (Finset.card_le_univ _)
            have hsum_eq :
                (Finset.univ \ visited).sum (fun w ↦ (adjList G π w).length) =
                (adjList G π v).length +
                  (Finset.univ \ insert v visited).sum (fun w ↦ (adjList G π w).length) := by
              have hmem : v ∈ Finset.univ \ visited := by simp [hv]
              have herase : (Finset.univ \ visited).erase v = Finset.univ \ insert v visited := by
                ext w; simp [not_or]
              rw [← Finset.add_sum_erase _ _ hmem, herase]
            have hrem : tpgStackRem ((v, adjList G π v) :: (u, vs) :: rest) + 1 =
                (adjList G π v).length + tpgStackRem ((u, v :: vs) :: rest) := by
              simp only [tpgStackRem, List.map_cons, List.sum_cons, List.length_cons]; omega
            have hpot :
                2 * (Fintype.card V - (insert v visited).card) +
                  ((v, adjList G π v) :: (u, vs) :: rest).length +
                  tpgStackRem ((v, adjList G π v) :: (u, vs) :: rest) +
                  (Finset.univ \ insert v visited).sum (fun w ↦ (adjList G π w).length) + 2 =
                2 * (Fintype.card V - visited.card) +
                  ((u, v :: vs) :: rest).length +
                  tpgStackRem ((u, v :: vs) :: rest) +
                  (Finset.univ \ visited).sum (fun w ↦ (adjList G π w).length) := by
              rw [Finset.card_insert_of_notMem hv, hsum_eq]
              simp only [List.length_cons]; omega
            have hrec := ih ((v, adjList G π v) :: (u, vs) :: rest) (insert v visited)
              (insert v active) (countin + 1) countout par' (v :: revOrder) hinv' (by omega)
            refine ⟨?_, hrec.2⟩
            have hst := hrec.1
            rw [Finset.card_insert_of_notMem hv] at hst
            simp only [List.length_cons] at hst ⊢
            omega
          · simp only [heq_anc, ↓reduceIte]
            -- Failed ancestor check: `countin - countout ≠ anc`!
            have hnot_all : ¬ ∀ w ∈ active, G.Adj v w := fun hall ↦
              heq_anc ((count_eq_anc_iff_forall_active_adj G π hinv.count_diff v).mpr hall)
            push Not at hnot_all
            have hu_act : u ∈ active := (hinv.active_eq u).mpr (by simp)
            have hsum_ge : (adjList G π v).length ≤
                (Finset.univ \ visited).sum (fun w ↦ (adjList G π w).length) :=
              Finset.single_le_sum (f := fun w ↦ (adjList G π w).length)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
            refine ⟨by omega, huv, hu_act, hnot_all, ?_, ?_, hv_nact⟩
            · intro z hz hzu
              have hz_st := (hinv.active_eq z).mp hz
              rcases List.mem_cons.mp hz_st with rfl | hz_rest
              · exact (hzu rfl).elim
              · exact (List.pairwise_cons.mp hinv.stack_clique).1 z hz_rest
            · intro z hz
              have hz_st := (hinv.active_eq z).mp hz
              rcases List.mem_cons.mp hz_st with rfl | hz_rest
              · exact le_rfl
              · exact (List.pairwise_cons.mp hinv.stack_ord).1 z hz_rest

/-- Output certificate of **Algorithm 1** (`\label{TPG}`, `main.tex:522-608`): either a positive
certificate `(rank, parent)` (a `maxDFS` ordering avoiding Figure 5 together with the DFS
tree/forest whose transitive closure equals `G`), or a negative certificate (an explicit induced
`C₄` or `P₄` embedding). -/
inductive TpgCert (G : SimpleGraph V) [Fintype V]
  | positive (rank : Fin (Fintype.card V) ≃ V) (parent : V → Option V)
  | negative (cert : (cycleGraph 4 ↪g G) ⊕ (pathGraph 4 ↪g G))

/-- Algorithm 3 (`NegCertificate`, `main.tex:570-583`): extracts an explicit induced `C₄` or `P₄`
embedding when `tpgLoop` detects an ancestor-count violation at `(v, u, act)`. -/
private def tpgNegCert [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (hπ : IsNonIncreasingDegree G π)
    (v u : V) (act : Finset V)
    (hfail : G.Adj u v ∧ u ∈ act ∧ (∃ z ∈ act, ¬ G.Adj v z) ∧
      (∀ z ∈ act, z ≠ u → G.Adj u z) ∧
      (∀ z ∈ act, π.symm z ≤ π.symm u) ∧ v ∉ act) :
    (cycleGraph 4 ↪g G) ⊕ (pathGraph 4 ↪g G) :=
  match hz : (priorityList π).find? (fun w ↦ decide (w ∈ act ∧ ¬ G.Adj v w)) with
  | none =>
    absurd hz (by
      obtain ⟨z₀, hz₀_act, hz₀_nadj⟩ := hfail.2.2.1
      intro hnone
      have := List.find?_eq_none.mp hnone z₀ (mem_priorityList π z₀)
      simp [hz₀_act, hz₀_nadj] at this)
  | some z =>
    have hz_prop : z ∈ act ∧ ¬ G.Adj v z := by simpa using List.find?_some hz
    have hzu : z ≠ u := fun h ↦ hz_prop.2 (h ▸ hfail.1.symm)
    have huz : G.Adj u z := hfail.2.2.2.1 z hz_prop.1 hzu
    have hpri : π.symm z ≤ π.symm u := hfail.2.2.2.2.1 z hz_prop.1
    have hdeg : G.degree u ≤ G.degree z := by
      have h := hπ.antitone hpri
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    have hnezv : v ≠ z := fun h ↦ hfail.2.2.2.2.2 (h ▸ hz_prop.1)
    match ht : (adjList G π z).find? (fun t ↦ decide (¬ G.Adj u t ∧ t ≠ u)) with
    | none =>
      absurd ht (by
        intro hnone
        have hsub : (G.neighborFinset z).erase u ⊆ (G.neighborFinset u).erase z := by
          intro w hw
          rw [Finset.mem_erase] at hw ⊢
          have hzw : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).mp hw.2
          refine ⟨fun h ↦ G.loopless.irrefl z (h ▸ hzw), ?_⟩
          by_contra hwu
          have hmem := (mem_adjList_iff G π).mpr hzw
          have := List.find?_eq_none.mp hnone w hmem
          simp only [decide_eq_true_eq, not_and] at this
          exact this (fun h ↦ hwu ((SimpleGraph.mem_neighborFinset G u w).mpr h)) hw.1
        have hv_mem : v ∈ (G.neighborFinset u).erase z :=
          Finset.mem_erase.mpr ⟨hnezv, (SimpleGraph.mem_neighborFinset G u v).mpr hfail.1⟩
        have hv_not : v ∉ (G.neighborFinset z).erase u := fun h ↦
          hz_prop.2 ((SimpleGraph.mem_neighborFinset G z v).mp (Finset.mem_erase.mp h).2).symm
        have hssub : (G.neighborFinset z).erase u ⊂ (G.neighborFinset u).erase z :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hv_not (h ▸ hv_mem)⟩
        have hlt := Finset.card_lt_card hssub
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G z u).mpr huz.symm),
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u z).mpr huz),
          G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hlt
        have hu_pos : 1 ≤ G.degree u :=
          Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset G u z).mpr huz⟩
        omega)
    | some t =>
      have ht_mem : t ∈ adjList G π z := List.mem_of_find?_eq_some ht
      have hzt : G.Adj z t := (mem_adjList_iff G π).mp ht_mem
      have ht_prop : ¬ G.Adj u t ∧ t ≠ u := by simpa using List.find?_some ht
      have hnevt : v ≠ t := fun h ↦ hz_prop.2 (h ▸ hzt.symm)
      c4OrP4OfFour hfail.1.symm huz hzt hz_prop.2 ht_prop.1 hnezv hnevt ht_prop.2.symm

/-- Helper constructing the `TpgCert G` certificate from the outcome of `tpgLoop` and its
specification invariant (Algorithms 1–3, `main.tex:522-583`). -/
private def tpgCertifyAux [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (hπ : IsNonIncreasingDegree G π)
    (res : (List V × (V → Option V)) ⊕ (V × V × Finset V))
    (hspec : match res with
      | Sum.inl (ord, par) =>
        ord = dfsList G π ∧ ord.Nodup ∧ (∀ v : V, v ∈ ord) ∧ ord.length = Fintype.card V ∧
        (∀ v p, par v = some p ↔
          ord.idxOf p < ord.idxOf v ∧ G.Adj p v ∧
          ∀ d, ord.idxOf p < ord.idxOf d → ord.idxOf d < ord.idxOf v → ¬ G.Adj d v) ∧
        (∀ v p, par v = some p → ∀ z,
          Relation.TransGen (fun a b ↦ par b = some a) z p → G.Adj v z)
      | Sum.inr (v, u, act) =>
        G.Adj u v ∧ u ∈ act ∧ (∃ z ∈ act, ¬ G.Adj v z) ∧
        (∀ z ∈ act, z ≠ u → G.Adj u z) ∧
        (∀ z ∈ act, π.symm z ≤ π.symm u) ∧ v ∉ act) : TpgCert G :=
  match res, hspec with
  | Sum.inl (ord, par), hok =>
    TpgCert.positive (listToEquiv ord hok.2.2.2.1 hok.2.1 hok.2.2.1) par
  | Sum.inr (v, u, act), hfail =>
    TpgCert.negative (tpgNegCert G π hπ v u act hfail)

private lemma tpgCertifyAux_correct [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (hπ : IsNonIncreasingDegree G π)
    (res : (List V × (V → Option V)) ⊕ (V × V × Finset V))
    (hspec : match res with
      | Sum.inl (ord, par) =>
        ord = dfsList G π ∧ ord.Nodup ∧ (∀ v : V, v ∈ ord) ∧ ord.length = Fintype.card V ∧
        (∀ v p, par v = some p ↔
          ord.idxOf p < ord.idxOf v ∧ G.Adj p v ∧
          ∀ d, ord.idxOf p < ord.idxOf d → ord.idxOf d < ord.idxOf v → ¬ G.Adj d v) ∧
        (∀ v p, par v = some p → ∀ z,
          Relation.TransGen (fun a b ↦ par b = some a) z p → G.Adj v z)
      | Sum.inr (v, u, act) =>
        G.Adj u v ∧ u ∈ act ∧ (∃ z ∈ act, ¬ G.Adj v z) ∧
        (∀ z ∈ act, z ≠ u → G.Adj u z) ∧
        (∀ z ∈ act, π.symm z ≤ π.symm u) ∧ v ∉ act) :
    match tpgCertifyAux G π hπ res hspec with
    | .positive rank parent =>
      IsTriviallyPerfect G ∧
      IsMaxDFSOrdering G rank ∧
      AvoidsTPGLeft G rank ∧
      AvoidsTPGRight G rank ∧
      parent = dfsParent G rank ∧
      G = dfsTransitiveClosure G rank
    | .negative _ => ¬ IsTriviallyPerfect G := by
  cases res with
  | inl p =>
    rcases p with ⟨ord, par⟩
    obtain ⟨hord_eq, hnd, hmem, hlen, hpar_iff, hanc_adj⟩ := hspec
    dsimp only [tpgCertifyAux]
    let rank : Fin (Fintype.card V) ≃ V := listToEquiv ord hlen hnd hmem
    have hrank_eq : rank = dfsEquiv G π := by
      ext i
      change ord[i.val]'(by omega) = (dfsList G π)[i.val]'(by rw [length_dfsList]; exact i.isLt)
      simp [hord_eq]
    have hmax : IsMaxDFSOrdering G rank := isMaxDFSOrdering_iff.mpr ⟨π, hπ, hrank_eq⟩
    have hpar_eq : par = dfsParent G rank := by
      ext v p
      rw [hpar_iff, dfsParent_eq_some_iff]
      have hidx : ∀ w : V, ord.idxOf w = (rank.symm w).val := fun _ ↦ rfl
      simp only [hidx, Fin.lt_def]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun d hd1 hd2 ↦ by
          simpa using h3 (rank d) (by simpa using hd1) (by simpa using hd2)⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun d hd1 hd2 ↦ by
          simpa using h3 (rank.symm d) hd1 hd2⟩
    have hall : ∀ x y z : V, dfsParent G rank x = some y →
        StrictDFSAncestor G rank z y → G.Adj x z := by
      intro x y z hxy hzy
      rw [← hpar_eq] at hxy
      exact hanc_adj x y hxy z (hpar_eq ▸ strictDFSAncestor_iff.mp hzy)
    obtain ⟨hTP, hclosure⟩ := (dfsCondition_maxDFS_forest G hmax).2 hall
    obtain ⟨hL, hR⟩ := (isTriviallyPerfect_iff_maxDFS_avoids G hmax).mp hTP
    exact ⟨hTP, hmax, hL, hR, hpar_eq, hclosure⟩
  | inr err =>
    rcases err with ⟨v, u, act⟩
    dsimp only [tpgCertifyAux]
    intro hTP
    rcases tpgNegCert G π hπ v u act hspec with e | e
    · exact (isTriviallyPerfect_iff.mp hTP).1.false e
    · exact (isTriviallyPerfect_iff.mp hTP).2.false e

/-- Computable single-pass `maxDFS` certifying recognition algorithm (**Algorithms 1–3**,
`main.tex:522-583`) guided by a non-increasing degree ordering `π`. -/
def tpgCertify [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (hπ : IsNonIncreasingDegree G π) : TpgCert G :=
  let fuel := 2 * Fintype.card V + 2 * G.edgeFinset.card + 2
  have hsum : (Finset.univ \ (∅ : Finset V)).sum (fun v ↦ (adjList G π v).length) =
      2 * G.edgeFinset.card := by
    have hlen : ∀ v : V, (adjList G π v).length = G.degree v := fun v ↦ by
      have hnd : (adjList G π v).Nodup := (nodup_priorityList π).filter _
      rw [← List.toFinset_card_of_nodup hnd, ← G.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [mem_adjList_iff, SimpleGraph.mem_neighborFinset]
    simpa [hlen] using G.sum_degrees_eq_twice_card_edges
  have hspec := (tpgLoop_spec G π fuel [] ∅ ∅ 1 1 (fun _ ↦ none) [] (tpgInv_init G π) (by
    simp only [Finset.card_empty, Nat.sub_zero, List.length_nil, tpgStackRem, List.map_nil,
      List.sum_nil, hsum, fuel]; omega)).2
  tpgCertifyAux G π hπ
    (tpgLoop (adjList G π) (priorityList π) fuel [] ∅ ∅ 1 1 (fun _ ↦ none) []) hspec

/-- Total linear-time work counter for `tpgCertify` (Algorithm 1 + Algorithm 2 + Algorithm 3). -/
@[expose] def tpgCertifySteps [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) : ℕ :=
  let fuel := 2 * Fintype.card V + 2 * G.edgeFinset.card + 2
  tpgLoopSteps (adjList G π) (priorityList π) fuel [] ∅ ∅ 1 1 +
    match tpgLoop (adjList G π) (priorityList π) fuel [] ∅ ∅ 1 1 (fun _ ↦ none) [] with
    | Sum.inl _ => 0
    | Sum.inr (_, _, _) => Fintype.card V + 2 * G.edgeFinset.card

/-- **Theorem 4 (Linear-time bound)** (`\label{theorem_tp}`, `main.tex:518-520, 599-602`):
`tpgCertify` runs in `O(|V| + |E|)` elementary operations using `maxDFS` once and only once. -/
theorem tpgCertifySteps_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) :
    tpgCertifySteps G π ≤ 3 * Fintype.card V + 6 * G.edgeFinset.card + 1 := by
  let fuel := 2 * Fintype.card V + 2 * G.edgeFinset.card + 2
  have hsum : (Finset.univ \ (∅ : Finset V)).sum (fun v ↦ (adjList G π v).length) =
      2 * G.edgeFinset.card := by
    have hlen : ∀ v : V, (adjList G π v).length = G.degree v := fun v ↦ by
      have hnd : (adjList G π v).Nodup := (nodup_priorityList π).filter _
      rw [← List.toFinset_card_of_nodup hnd, ← G.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [mem_adjList_iff, SimpleGraph.mem_neighborFinset]
    simpa [hlen] using G.sum_degrees_eq_twice_card_edges
  have hstep := (tpgLoop_spec G π fuel [] ∅ ∅ 1 1 (fun _ ↦ none) [] (tpgInv_init G π) (by
    simp only [Finset.card_empty, Nat.sub_zero, List.length_nil, tpgStackRem, List.map_nil,
      List.sum_nil, hsum, fuel]; omega)).1
  simp only [Finset.card_empty, Nat.sub_zero, List.length_nil, tpgStackRem, List.map_nil,
    List.sum_nil, hsum, add_zero] at hstep
  dsimp only [tpgCertifySteps]
  change tpgLoopSteps (adjList G π) (priorityList π) fuel [] ∅ ∅ 1 1 + _ ≤ _
  split
  · exact hstep.trans (by omega)
  · exact (Nat.add_le_add_right hstep (Fintype.card V + 2 * G.edgeFinset.card)).trans (by omega)

/-- **Theorem 4 (Certifying correctness)** (`\label{theorem_tp}`, `main.tex:518-520, 599-608`):
given any non-increasing degree ordering `π` of `G`, the single-pass `maxDFS` algorithm
`tpgCertify G π hπ` certifies:
- If `tpgCertify G π hπ = .positive rank parent`: `G` is trivially perfect, `rank = dfsEquiv G π`
  is a `maxDFS` ordering avoiding both patterns of Figure 5, `parent = dfsParent G rank`, and `G`
  equals the undirected transitive closure `dfsTransitiveClosure G rank` of the DFS tree/forest.
- If `tpgCertify G π hπ = .negative cert`: `G` is NOT trivially perfect, certified directly by the
  explicit induced `C₄` or `P₄` embedding `cert`. -/
theorem tpgCertify_correct [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (hπ : IsNonIncreasingDegree G π) :
    match tpgCertify G π hπ with
    | .positive rank parent =>
      IsTriviallyPerfect G ∧
      IsMaxDFSOrdering G rank ∧
      AvoidsTPGLeft G rank ∧
      AvoidsTPGRight G rank ∧
      parent = dfsParent G rank ∧
      G = dfsTransitiveClosure G rank
    | .negative _ => ¬ IsTriviallyPerfect G :=
  tpgCertifyAux_correct G π hπ _ _

/-- Non-vacuity witness: `tpgCertify` certifies a nontrivial trivially perfect graph (`K₃` +
disjoint `K₂` on `Fin 5`) as positive, and certifies `cycleGraph 4` and `pathGraph 4` as negative.
-/
theorem witness_tpgCertify_positive_and_negative :
    (∃ G : SimpleGraph (Fin 5), ∃ _ : DecidableRel G.Adj,
      IsTriviallyPerfect G ∧ G ≠ ⊥ ∧ G ≠ ⊤ ∧
      ∃ π : Fin (Fintype.card (Fin 5)) ≃ Fin 5, ∃ hπ : IsNonIncreasingDegree G π,
        ∃ rank par, tpgCertify G π hπ = .positive rank par) ∧
    (∀ (π : Fin (Fintype.card (Fin 4)) ≃ Fin 4) (hπ : IsNonIncreasingDegree (cycleGraph 4) π),
      ∃ cert, tpgCertify (cycleGraph 4) π hπ = .negative cert) ∧
    (∀ (π : Fin (Fintype.card (Fin 4)) ≃ Fin 4) (hπ : IsNonIncreasingDegree (pathGraph 4) π),
      ∃ cert, tpgCertify (pathGraph 4) π hπ = .negative cert) := by
  refine ⟨?_, ?_, ?_⟩
  · let G : SimpleGraph (Fin 5) :=
      { Adj := fun u v ↦ u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp And.symm And.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let instAdj : DecidableRel G.Adj := fun u v ↦ by
      change Decidable (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)))
      infer_instance
    have hTP : IsTriviallyPerfect G := by
      refine isTriviallyPerfect_iff.mpr ⟨⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
      · have h01 := f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 0 1)
        have h12 := f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 1 2)
        have h02 : ¬ G.Adj (f 0) (f 2) := fun h ↦ absurd (f.map_adj_iff.mp h) (by decide)
        have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
        rcases h01.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h12.2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h02 ⟨hne02, Or.inl ⟨h0, h2⟩⟩
        · omega
        · omega
        · exact h02 ⟨hne02, Or.inr ⟨h0, h2⟩⟩
      · have h01 := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 0 1)
        have h12 := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 2)
        have h02 : ¬ G.Adj (f 0) (f 2) := fun h ↦ absurd (f.map_adj_iff.mp h) (by decide)
        have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
        rcases h01.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h12.2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h02 ⟨hne02, Or.inl ⟨h0, h2⟩⟩
        · omega
        · omega
        · exact h02 ⟨hne02, Or.inr ⟨h0, h2⟩⟩
    obtain ⟨π, hπ⟩ := @exists_isNonIncreasingDegree _ _ G instAdj
    refine ⟨G, instAdj, hTP, ?_, ?_, π, hπ, ?_⟩
    · intro hbot
      have h01 : G.Adj 0 1 := ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
      rw [hbot] at h01; exact h01
    · intro htop
      have h03 : ¬ G.Adj 0 3 := by intro ⟨_, h⟩; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> omega
      rw [htop] at h03; exact h03 (by decide)
    · have hc := @tpgCertify_correct _ _ _ G instAdj π hπ
      cases hres : @tpgCertify _ _ _ G instAdj π hπ with
      | positive rank par => exact ⟨rank, par, rfl⟩
      | negative cert => rw [hres] at hc; exact (hc hTP).elim
  · intro π hπ
    have hc := tpgCertify_correct (cycleGraph 4) π hπ
    cases hres : tpgCertify (cycleGraph 4) π hπ with
    | positive _ _ =>
      rw [hres] at hc
      exact ((isTriviallyPerfect_iff.mp hc.1).1.false Embedding.refl).elim
    | negative cert => exact ⟨cert, rfl⟩
  · intro π hπ
    have hc := tpgCertify_correct (pathGraph 4) π hπ
    cases hres : tpgCertify (pathGraph 4) π hπ with
    | positive _ _ =>
      rw [hres] at hc
      exact ((isTriviallyPerfect_iff.mp hc.1).2.false Embedding.refl).elim
    | negative cert => exact ⟨cert, rfl⟩

end CertifyingAlgorithm

end Papers.arxiv_2605_02387
