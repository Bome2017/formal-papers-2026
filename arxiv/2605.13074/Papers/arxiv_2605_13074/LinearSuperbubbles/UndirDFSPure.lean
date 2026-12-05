module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.UndirIncProg
import Mathlib.Tactic.Linarith

/-!
# Pure Explicit-Stack Iterative Undirected DFS Soundness (`UndirDFSPure`)

Pure functional model (`UDfsState`, `udfsStep`) of the explicit-stack iterative DFS over the
symmetric incidence lists `undirAdj U`, proving:

1. Exact progress potential `udfsProgress st ≤ U.n + 2 * U.m` increasing by `+1` on every non-empty
   stack step, guaranteeing termination within `U.n + 2 * U.m` steps.
2. Full stack/interval invariant `UDfsInv` yielding a certified `DFSTree U` (`dfsTreeOfUDfs`)
   rooted at `⟨0, hn⟩` whenever `U` is connected (`∀ u v, U.ReachWithout ∅ u v`), along with exact
   `preOrder` and `isTreeEdge` witnesses.

## Main definitions

* `Papers.«arxiv-2605.13074».UDfsState`, `Papers.«arxiv-2605.13074».udfsInit`,
  `Papers.«arxiv-2605.13074».udfsStep`, `Papers.«arxiv-2605.13074».UDfsInv`.
* `Papers.«arxiv-2605.13074».dfsTreeOfUDfs`: certified `DFSTree U` extracted on termination.

## Main results

* `Papers.«arxiv-2605.13074».udfsStep_preserves_inv`,
  `Papers.«arxiv-2605.13074».udfs_terminates_inv`.
-/

public section

namespace Papers.arxiv_2605_13074

/-- Pure state of explicit-stack iterative undirected DFS on `MultiGraph U` (stack top at head). -/
structure UDfsState (U : MultiGraph) where
  /-- Explicit call stack: `(u, idx)` means `u` is active with `idx` entries of `undirAdj U u`
  already scanned. -/
  stk : List (Fin U.n × ℕ)
  /-- Next discovery timestamp (`= vis.card`). -/
  timer : ℕ
  /-- Set of discovered vertices. -/
  vis : Finset (Fin U.n)
  /-- Discovery time of each discovered vertex. -/
  tin : Fin U.n → ℕ
  /-- Finish time (`tout`) of each finished (popped) vertex. -/
  tout : Fin U.n → ℕ
  /-- DFS tree parent (`par root = root`). -/
  par : Fin U.n → Fin U.n
  /-- DFS tree parent edge (meaningful for `v ∈ vis \ {root}`). -/
  parEdge : Fin U.n → Fin U.m
  /-- Discovery-time preorder list (`pre.length = timer`). -/
  pre : List (Fin U.n)
  /-- Set of discovered tree edges. -/
  treeEdges : Finset (Fin U.m)

/-- Initial DFS state after discovering root `⟨0, hn⟩` (with `0 < U.m` for default `parEdge`). -/
@[expose] def udfsInit (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) : UDfsState U where
  stk := [(⟨0, hn⟩, 0)]
  timer := 1
  vis := {⟨0, hn⟩}
  tin := fun _ => 0
  tout := fun _ => 0
  par := fun _ => ⟨0, hn⟩
  parEdge := fun _ => ⟨0, hm⟩
  pre := [⟨0, hn⟩]
  treeEdges := ∅

theorem udfsInit_stk (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    (udfsInit U hn hm).stk = [(⟨0, hn⟩, 0)] := rfl
theorem udfsInit_timer (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    (udfsInit U hn hm).timer = 1 := rfl
theorem udfsInit_vis (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    (udfsInit U hn hm).vis = {⟨0, hn⟩} := rfl
theorem udfsInit_tin (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    (udfsInit U hn hm).tin = fun _ => 0 := rfl
theorem udfsInit_tout (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    (udfsInit U hn hm).tout = fun _ => 0 := rfl
theorem udfsInit_par (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    (udfsInit U hn hm).par = fun _ => ⟨0, hn⟩ := rfl
theorem udfsInit_parEdge (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    (udfsInit U hn hm).parEdge = fun _ => ⟨0, hm⟩ := rfl
theorem udfsInit_pre (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    (udfsInit U hn hm).pre = [⟨0, hn⟩] := rfl
theorem udfsInit_treeEdges (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    (udfsInit U hn hm).treeEdges = ∅ := rfl

/-- Single step of explicit-stack iterative undirected DFS. -/
@[expose] def udfsStep (U : MultiGraph) (st : UDfsState U) : UDfsState U :=
  match st.stk with
  | [] => st
  | (u, idx) :: rest =>
    if h : idx < (undirAdj U u).length then
      let p := (undirAdj U u)[idx]'h
      let v := p.1
      let e := p.2
      if v ∈ st.vis then
        { st with stk := (u, idx + 1) :: rest }
      else
        { stk := (v, 0) :: (u, idx + 1) :: rest
          timer := st.timer + 1
          vis := insert v st.vis
          tin := Function.update st.tin v st.timer
          tout := st.tout
          par := Function.update st.par v u
          parEdge := Function.update st.parEdge v e
          pre := st.pre ++ [v]
          treeEdges := insert e st.treeEdges }
    else
      { st with
        stk := rest
        tout := Function.update st.tout u st.timer }

/-- Vertices currently active on the explicit DFS stack. -/
@[expose] def UDfsState.stkVerts {U : MultiGraph} (st : UDfsState U) : List (Fin U.n) :=
  st.stk.map Prod.fst

theorem UDfsState.stkVerts_eq {U : MultiGraph} (st : UDfsState U) :
    st.stkVerts = st.stk.map Prod.fst := rfl

/-- Finished (popped) vertices: discovered vertices no longer on the stack. -/
@[expose] def UDfsState.finished {U : MultiGraph} (st : UDfsState U) : Finset (Fin U.n) :=
  st.vis.filter fun v => v ∉ st.stkVerts

theorem UDfsState.finished_eq {U : MultiGraph} (st : UDfsState U) :
    st.finished = st.vis.filter fun v => v ∉ st.stkVerts := rfl

theorem udfsStep_of_nil {U : MultiGraph} {st : UDfsState U} (h : st.stk = []) :
    udfsStep U st = st := by unfold udfsStep; rw [h]

theorem udfsStep_of_cons {U : MultiGraph} {st : UDfsState U} {u : Fin U.n} {idx : ℕ}
    {rest : List (Fin U.n × ℕ)} (h : st.stk = (u, idx) :: rest) :
    udfsStep U st =
      if hlt : idx < (undirAdj U u).length then
        let p := (undirAdj U u)[idx]'hlt
        if p.1 ∈ st.vis then { st with stk := (u, idx + 1) :: rest }
        else
          { stk := (p.1, 0) :: (u, idx + 1) :: rest, timer := st.timer + 1,
            vis := insert p.1 st.vis, tin := Function.update st.tin p.1 st.timer,
            tout := st.tout, par := Function.update st.par p.1 u,
            parEdge := Function.update st.parEdge p.1 p.2,
            pre := st.pre ++ [p.1], treeEdges := insert p.2 st.treeEdges }
      else { st with stk := rest, tout := Function.update st.tout u st.timer } := by
  unfold udfsStep; rw [h]

/-- Progress potential: total scanned half-edges plus total popped vertices. -/
@[expose] def udfsProgress {U : MultiGraph} (st : UDfsState U) : ℕ :=
  (st.stk.map Prod.snd).sum +
  (∑ v ∈ st.finished, (undirAdj U v).length) +
  st.finished.card

/-- Exact invariant of explicit-stack iterative undirected DFS from `⟨0, hn⟩`. -/
structure UDfsInv (U : MultiGraph) (hn : 0 < U.n) (st : UDfsState U) : Prop where
  root_vis : ⟨0, hn⟩ ∈ st.vis
  tin_root : st.tin ⟨0, hn⟩ = 0
  par_root : st.par ⟨0, hn⟩ = ⟨0, hn⟩
  vis_card : st.vis.card = st.timer
  timer_le : st.timer ≤ U.n
  pre_len : st.pre.length = st.timer
  pre_mem : ∀ v, v ∈ st.pre ↔ v ∈ st.vis
  pre_get : ∀ v ∈ st.vis, ∃ h : st.tin v < st.pre.length, st.pre[st.tin v]'h = v
  tin_lt : ∀ v ∈ st.vis, st.tin v < st.timer
  tin_inj : ∀ u ∈ st.vis, ∀ v ∈ st.vis, st.tin u = st.tin v → u = v
  stk_nodup : st.stkVerts.Nodup
  stk_sub : ∀ f ∈ st.stk, f.1 ∈ st.vis ∧ f.2 ≤ (undirAdj U f.1).length
  stk_chain : ∀ k (hk : k + 1 < st.stk.length),
    st.par (st.stk[k]'(by omega)).1 = (st.stk[k + 1]'hk).1
  stk_bottom : ∀ hne : st.stk ≠ [], (st.stk.getLast hne).1 = ⟨0, hn⟩
  stk_tin_desc : ∀ i j (hi : i < st.stk.length) (hj : j < st.stk.length),
    i < j → st.tin (st.stk[j]'hj).1 < st.tin (st.stk[i]'hi).1
  stk_scanned_vis : ∀ f, (hf : f ∈ st.stk) → ∀ k (hk : k < f.2),
    have hlt : k < (undirAdj U f.1).length := lt_of_lt_of_le hk (stk_sub f hf).2
    ((undirAdj U f.1)[k]'hlt).1 ∈ st.vis
  par_props : ∀ v ∈ st.vis, v ≠ ⟨0, hn⟩ →
    st.par v ∈ st.vis ∧ st.tin (st.par v) < st.tin v ∧ U.Joins (st.parEdge v) (st.par v) v
  treeEdges_eq : ∀ e : Fin U.m, e ∈ st.treeEdges ↔
    ∃ v ∈ st.vis, v ≠ ⟨0, hn⟩ ∧ st.parEdge v = e
  parEdge_inj : ∀ u ∈ st.vis, ∀ v ∈ st.vis, u ≠ ⟨0, hn⟩ → v ≠ ⟨0, hn⟩ →
    st.parEdge u = st.parEdge v → u = v
  fin_bounds : ∀ v ∈ st.finished, st.tin v < st.tout v ∧ st.tout v ≤ st.timer
  fin_laminar : ∀ u ∈ st.finished, ∀ v ∈ st.vis,
    st.tin u ≤ st.tin v → st.tin v < st.tout u → v ∈ st.finished ∧ st.tout v ≤ st.tout u
  fin_par_in : ∀ u ∈ st.finished, ∀ v ∈ st.vis,
    st.tin u ≤ st.tin v → st.tin v < st.tout u → u ≠ v →
    st.tin u ≤ st.tin (st.par v) ∧ st.tin (st.par v) < st.tout u
  fin_adj_lt : ∀ u ∈ st.finished, ∀ p ∈ undirAdj U u,
    p.1 ∈ st.vis ∧ st.tin p.1 < st.tout u
  active_par_in : ∀ f ∈ st.stk, ∀ v ∈ st.vis,
    st.tin f.1 < st.tin v → st.tin f.1 ≤ st.tin (st.par v)

theorem udfsInv_init (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    UDfsInv U hn (udfsInit U hn hm) where
  root_vis := by simp [udfsInit]
  tin_root := rfl
  par_root := rfl
  vis_card := by simp [udfsInit]
  timer_le := hn
  pre_len := rfl
  pre_mem v := by simp [udfsInit]
  pre_get v hv := by
    simp only [udfsInit, Finset.mem_singleton] at hv; subst hv
    exact ⟨by simp [udfsInit], rfl⟩
  tin_lt v hv := by simp [udfsInit]
  tin_inj u hu v hv _ := by
    simp only [udfsInit, Finset.mem_singleton] at hu hv; exact hu.trans hv.symm
  stk_nodup := by simp [udfsInit, UDfsState.stkVerts]
  stk_sub f hf := by simp only [udfsInit, List.mem_singleton] at hf; subst hf; simp [udfsInit]
  stk_chain k hk := by simp [udfsInit] at hk
  stk_bottom _ := rfl
  stk_tin_desc i j hi hj hij := by simp [udfsInit] at hi hj; omega
  stk_scanned_vis f hf k hk := by simp only [udfsInit, List.mem_singleton] at hf; subst hf; omega
  par_props v hv hne := by simp only [udfsInit, Finset.mem_singleton] at hv; exact absurd hv hne
  treeEdges_eq e := by
    simp only [udfsInit, Finset.notMem_empty, false_iff, not_exists, not_and]
    intro v hv hne; simp only [Finset.mem_singleton] at hv; exact absurd hv hne
  parEdge_inj u hu _ _ hne := by
    simp only [udfsInit, Finset.mem_singleton] at hu; exact absurd hu hne
  fin_bounds v hv := by simp [udfsInit, UDfsState.finished, UDfsState.stkVerts] at hv
  fin_laminar u hu := by simp [udfsInit, UDfsState.finished, UDfsState.stkVerts] at hu
  fin_par_in u hu := by simp [udfsInit, UDfsState.finished, UDfsState.stkVerts] at hu
  fin_adj_lt u hu := by simp [udfsInit, UDfsState.finished, UDfsState.stkVerts] at hu
  active_par_in f hf v hv hlt := by
    simp only [udfsInit, Finset.mem_singleton] at hv
    simp only [udfsInit, List.mem_singleton] at hf
    subst hv; subst hf; simp [udfsInit] at hlt

theorem udfsProgress_le {U : MultiGraph} {hn : 0 < U.n} {st : UDfsState U}
    (h : UDfsInv U hn st) : udfsProgress st ≤ U.n + 2 * U.m := by
  have hfin_card : st.finished.card ≤ U.n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ st.finished
  have hstk_le : (st.stk.map Prod.snd).sum ≤
      ∑ v ∈ st.stkVerts.toFinset, (undirAdj U v).length := by
    have hgo : ∀ l : List (Fin U.n × ℕ), (l.map Prod.fst).Nodup →
        (∀ f ∈ l, f.2 ≤ (undirAdj U f.1).length) →
        (l.map Prod.snd).sum ≤ ∑ v ∈ (l.map Prod.fst).toFinset, (undirAdj U v).length := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons f rest ih =>
        intro hnd hsub
        rw [List.map_cons, List.nodup_cons] at hnd
        have hnot : f.1 ∉ (rest.map Prod.fst).toFinset := by simpa using hnd.1
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert hnot]
        have h1 := hsub f List.mem_cons_self
        have h2 := ih hnd.2 (fun g hg => hsub g (List.mem_cons_of_mem _ hg))
        omega
    exact hgo st.stk h.stk_nodup (fun f hf => (h.stk_sub f hf).2)
  have hdisj : Disjoint st.stkVerts.toFinset st.finished := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [List.mem_toFinset] at hv1
    exact (Finset.mem_filter.mp hv2).2 hv1
  have hsum_all : (∑ v : Fin U.n, (undirAdj U v).length) = 2 * U.m := by
    have h1 := undirOffset_full U
    rw [undirOffset_eq] at h1
    rw [List.take_of_length_le (by simp)] at h1
    rw [← h1]
    have hfin_eq : (Finset.univ : Finset (Fin U.n)) = (List.finRange U.n).toFinset := by
      ext x; simp
    rw [hfin_eq, List.sum_toFinset _ (List.nodup_finRange U.n)]
  have hsum_le : (∑ v ∈ st.stkVerts.toFinset, (undirAdj U v).length) +
      (∑ v ∈ st.finished, (undirAdj U v).length) ≤ 2 * U.m := by
    rw [← Finset.sum_union hdisj, ← hsum_all]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  unfold udfsProgress; omega

theorem udfsProgress_step {U : MultiGraph} {hn : 0 < U.n} {st : UDfsState U}
    (h : UDfsInv U hn st) (hne : st.stk ≠ []) :
    udfsProgress (udfsStep U st) = udfsProgress st + 1 := by
  cases hstk : st.stk with
  | nil => exact absurd hstk hne
  | cons f rest =>
    rcases f with ⟨u, idx⟩
    unfold udfsStep; rw [hstk]; dsimp only
    have hu_sub := h.stk_sub (u, idx) (by rw [hstk]; simp)
    have hnd := h.stk_nodup
    rw [UDfsState.stkVerts, hstk, List.map_cons, List.nodup_cons] at hnd
    dsimp only at hu_sub hnd
    by_cases hlt : idx < (undirAdj U u).length
    · rw [dite_eq_left hlt]
      set v := ((undirAdj U u)[idx]'hlt).1
      by_cases hv : v ∈ st.vis
      · rw [ite_eq_left hv]
        have hfin_eq : ({ st with stk := (u, idx + 1) :: rest } : UDfsState U).finished =
            st.finished := by
          ext x
          simp only [UDfsState.finished, Finset.mem_filter]
          rw [UDfsState.stkVerts, UDfsState.stkVerts, hstk]; simp
        unfold udfsProgress
        rw [hfin_eq]; simp [hstk]; omega
      · rw [ite_eq_right hv]
        let st1 : UDfsState U :=
          { stk := (v, 0) :: (u, idx + 1) :: rest
            timer := st.timer + 1
            vis := insert v st.vis
            tin := Function.update st.tin v st.timer
            tout := st.tout
            par := Function.update st.par v u
            parEdge := Function.update st.parEdge v ((undirAdj U u)[idx]'hlt).2
            pre := st.pre ++ [v]
            treeEdges := insert ((undirAdj U u)[idx]'hlt).2 st.treeEdges }
        have hfin_eq : st1.finished = st.finished := by
          ext x
          simp only [st1, UDfsState.finished, Finset.mem_filter, Finset.mem_insert]
          rw [UDfsState.stkVerts, UDfsState.stkVerts, hstk]
          simp only [List.map_cons, List.mem_cons]
          by_cases hxv : x = v
          · subst hxv; simp [hv]
          · simp [hxv]
        change udfsProgress st1 = udfsProgress st + 1
        unfold udfsProgress
        rw [hfin_eq]; simp [st1, hstk]; omega
    · rw [dite_eq_right hlt]
      have hidx_eq : idx = (undirAdj U u).length := by omega
      have hu_not_fin : u ∉ st.finished := fun hm =>
        (Finset.mem_filter.mp hm).2 (by rw [UDfsState.stkVerts, hstk]; simp)
      have hfin_eq : ({ st with stk := rest, tout := Function.update st.tout u st.timer } :
          UDfsState U).finished = insert u st.finished := by
        ext x
        simp only [UDfsState.finished, Finset.mem_filter, Finset.mem_insert]
        rw [UDfsState.stkVerts, UDfsState.stkVerts, hstk]
        simp only [List.map_cons, List.mem_cons]
        by_cases hxu : x = u
        · subst hxu; simp [hu_sub.1, hnd.1]
        · simp [hxu]
      unfold udfsProgress
      rw [hfin_eq, Finset.sum_insert hu_not_fin, Finset.card_insert_of_notMem hu_not_fin]
      simp [hstk, hidx_eq]; omega

theorem udfsStep_preserves_inv {U : MultiGraph} {hn : 0 < U.n} {st : UDfsState U}
    (h : UDfsInv U hn st) : UDfsInv U hn (udfsStep U st) := by
  cases hstk : st.stk with
  | nil => unfold udfsStep; rw [hstk]; exact h
  | cons f rest =>
    rcases f with ⟨u, idx⟩
    unfold udfsStep; rw [hstk]; dsimp only
    have hu_sub := h.stk_sub (u, idx) (by rw [hstk]; simp)
    have hnd := h.stk_nodup
    rw [UDfsState.stkVerts, hstk, List.map_cons, List.nodup_cons] at hnd
    dsimp only at hu_sub hnd
    have hstk_le_u : ∀ g ∈ st.stk, st.tin g.1 ≤ st.tin u := by
      intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      by_cases hj0 : j = 0
      · subst hj0; simp [hstk]
      · have hlt := h.stk_tin_desc 0 j (by rw [hstk]; simp) hj (by omega)
        simp only [hstk, List.getElem_cons_zero] at hlt ⊢; omega
    by_cases hlt : idx < (undirAdj U u).length
    · rw [dite_eq_left hlt]
      set p := (undirAdj U u)[idx]'hlt
      set v := p.1; set e := p.2
      have hjoins : U.Joins e u v := (mem_undirAdj_iff U u v e).mp (List.getElem_mem hlt)
      by_cases hv : v ∈ st.vis
      · rw [ite_eq_left hv]
        have hverts_eq : ({ st with stk := (u, idx + 1) :: rest } : UDfsState U).stkVerts =
            st.stkVerts := by simp [UDfsState.stkVerts, hstk]
        have hfin_eq : ({ st with stk := (u, idx + 1) :: rest } : UDfsState U).finished =
            st.finished := by ext x; simp [UDfsState.finished, hverts_eq]
        refine ⟨h.root_vis, h.tin_root, h.par_root, h.vis_card, h.timer_le, h.pre_len, h.pre_mem,
          h.pre_get, h.tin_lt, h.tin_inj, by rw [hverts_eq]; exact h.stk_nodup, ?_, ?_, ?_, ?_, ?_,
          h.par_props, h.treeEdges_eq, h.parEdge_inj, by rw [hfin_eq]; exact h.fin_bounds,
          by rw [hfin_eq]; exact h.fin_laminar, by rw [hfin_eq]; exact h.fin_par_in,
          by rw [hfin_eq]; exact h.fin_adj_lt, ?_⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hgr
          · exact ⟨hu_sub.1, by dsimp only; omega⟩
          · exact h.stk_sub g (by rw [hstk]; exact List.mem_cons_of_mem _ hgr)
        · intro k hk
          have h1 := h.stk_chain k (by rw [hstk]; exact hk)
          cases k <;> simpa [hstk] using h1
        · intro hne
          have h1 := h.stk_bottom (by rw [hstk]; simp)
          cases rest with
          | nil => simpa [hstk] using h1
          | cons g gs => simpa [hstk] using h1
        · intro i j hi hj hij
          have h1 := h.stk_tin_desc i j (by rw [hstk]; exact hi) (by rw [hstk]; exact hj) hij
          cases i <;> cases j
          · omega
          · simpa [hstk] using h1
          · omega
          · simpa [hstk] using h1
        · intro g hg k hk
          rcases List.mem_cons.mp hg with rfl | hgr
          · by_cases hki : k < idx
            · exact h.stk_scanned_vis (u, idx) (by rw [hstk]; simp) k hki
            · have hke : k = idx := by omega
              subst hke; exact hv
          · exact h.stk_scanned_vis g (by rw [hstk]; exact List.mem_cons_of_mem _ hgr) k hk
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hgr
          · exact h.active_par_in (u, idx) (by rw [hstk]; simp)
          · exact h.active_par_in g (by rw [hstk]; exact List.mem_cons_of_mem _ hgr)
      · rw [ite_eq_right hv]
        set st' : UDfsState U :=
          { stk := (v, 0) :: (u, idx + 1) :: rest
            timer := st.timer + 1
            vis := insert v st.vis
            tin := Function.update st.tin v st.timer
            tout := st.tout
            par := Function.update st.par v u
            parEdge := Function.update st.parEdge v e
            pre := st.pre ++ [v]
            treeEdges := insert e st.treeEdges }
        have hv_ne_root : v ≠ ⟨0, hn⟩ := fun heq => hv (heq ▸ h.root_vis)
        have htimer_lt : st.timer < U.n := by
          have h1 := Finset.card_insert_of_notMem hv
          have h2 : (insert v st.vis).card ≤ U.n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (insert v st.vis)
          rw [h.vis_card] at h1; omega
        have hfin_eq : st'.finished = st.finished := by
          ext x
          simp only [st', UDfsState.finished, UDfsState.stkVerts, Finset.mem_filter,
            Finset.mem_insert, List.map_cons, List.mem_cons, hstk]
          by_cases hxv : x = v
          · subst hxv; simp [hv]
          · simp [hxv]
        have hv_not_stk : v ∉ st.stkVerts := fun hm => by
          obtain ⟨g, hg, hgv⟩ := List.mem_map.mp hm
          exact hv (hgv ▸ (h.stk_sub g hg).1)
        have he_not_tree : e ∉ st.treeEdges := by
          intro hm
          obtain ⟨w, hw, hwr, hwe⟩ := (h.treeEdges_eq e).mp hm
          have hjw := (h.par_props w hw hwr).2.2
          rw [hwe] at hjw
          have hpw := (h.par_props w hw hwr).1
          rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjw with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hv (h2.symm.trans h4 ▸ hw)
          · exact hv (h2.symm.trans h4 ▸ hpw)
          · exact hv (h1.symm.trans h3 ▸ hpw)
          · exact hv (h1.symm.trans h3 ▸ hw)
        refine ⟨Finset.mem_insert_of_mem h.root_vis,
          by dsimp only [st']; rw [Function.update_of_ne hv_ne_root.symm, h.tin_root],
          by dsimp only [st']; rw [Function.update_of_ne hv_ne_root.symm, h.par_root],
          by dsimp only [st']; rw [Finset.card_insert_of_notMem hv, h.vis_card],
          by dsimp only [st']; omega,
          by dsimp only [st']; rw [List.length_append, List.length_singleton, h.pre_len],
          fun x => by dsimp only [st']; simp [h.pre_mem x, or_comm],
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          dsimp only [st'] at hx ⊢
          rcases Finset.mem_insert.mp hx with rfl | hx_old
          · refine ⟨by rw [Function.update_self, List.length_append, List.length_singleton,
              h.pre_len]; omega, ?_⟩
            simp only [Function.update_self]
            rw [List.getElem_append_right (by rw [h.pre_len])]
            simp [h.pre_len]
          · have hxv : x ≠ v := fun h1 => hv (h1 ▸ hx_old)
            obtain ⟨hlt_x, hget_x⟩ := h.pre_get x hx_old
            refine ⟨by rw [Function.update_of_ne hxv, List.length_append]; omega, ?_⟩
            simp only [Function.update_of_ne hxv]
            rw [List.getElem_append_left hlt_x, hget_x]
        · intro x hx; dsimp only [st'] at hx ⊢
          rcases Finset.mem_insert.mp hx with rfl | hx_old
          · rw [Function.update_self]; omega
          · have hxv : x ≠ v := fun h1 => hv (h1 ▸ hx_old)
            rw [Function.update_of_ne hxv]; have := h.tin_lt x hx_old; omega
        · intro x hx y hy heq; dsimp only [st'] at hx hy heq
          rcases Finset.mem_insert.mp hx with rfl | hx_old <;>
          rcases Finset.mem_insert.mp hy with rfl | hy_old
          · rfl
          · have hyv : y ≠ v := fun h1 => hv (h1 ▸ hy_old)
            rw [Function.update_self, Function.update_of_ne hyv] at heq
            have := h.tin_lt y hy_old; omega
          · have hxv : x ≠ v := fun h1 => hv (h1 ▸ hx_old)
            rw [Function.update_self, Function.update_of_ne hxv] at heq
            have := h.tin_lt x hx_old; omega
          · have hxv : x ≠ v := fun h1 => hv (h1 ▸ hx_old)
            have hyv : y ≠ v := fun h1 => hv (h1 ▸ hy_old)
            rw [Function.update_of_ne hxv, Function.update_of_ne hyv] at heq
            exact h.tin_inj x hx_old y hy_old heq
        · dsimp only [st', UDfsState.stkVerts]
          rw [List.map_cons, List.nodup_cons]
          refine ⟨by simpa [UDfsState.stkVerts, hstk] using hv_not_stk, ?_⟩
          simpa [UDfsState.stkVerts, hstk] using h.stk_nodup
        · intro g hg; dsimp only [st'] at hg ⊢
          rcases List.mem_cons.mp hg with rfl | hgr
          · exact ⟨Finset.mem_insert_self _ _, Nat.zero_le _⟩
          · rcases List.mem_cons.mp hgr with rfl | hgr2
            · exact ⟨Finset.mem_insert_of_mem hu_sub.1, by dsimp only; omega⟩
            · have := h.stk_sub g (by rw [hstk]; exact List.mem_cons_of_mem _ hgr2)
              exact ⟨Finset.mem_insert_of_mem this.1, this.2⟩
        · intro k hk; dsimp only [st'] at hk ⊢
          cases k with
          | zero => simp [Function.update_self]
          | succ k =>
            have h1 := h.stk_chain k (by rw [hstk]; simpa using hk)
            have hk_lt : k < st.stk.length := by
              rw [hstk]; simp only [List.length_cons] at hk ⊢; omega
            have hmem : (st.stk[k]'hk_lt).1 ∈ st.vis := (h.stk_sub _ (List.getElem_mem _)).1
            have hne_v : (st.stk[k]'hk_lt).1 ≠ v := fun heq => hv (heq ▸ hmem)
            cases k with
            | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 ⊢
              rw [Function.update_of_ne (by simpa [hstk] using hne_v)]
              simpa [hstk] using h1
            | succ k =>
              simp only [List.getElem_cons_succ] at h1 ⊢
              rw [Function.update_of_ne (by simpa [hstk] using hne_v)]
              simpa [hstk] using h1
        · intro hne
          have h1 := h.stk_bottom (by rw [hstk]; simp)
          dsimp only [st']
          cases rest with
          | nil => simpa [hstk] using h1
          | cons g gs => simpa [hstk] using h1
        · intro i j hi hj hij; dsimp only [st'] at hi hj ⊢
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j =>
              have hmem : (st.stk[j]'(by rw [hstk]; simpa using hj)).1 ∈ st.vis :=
                (h.stk_sub _ (List.getElem_mem _)).1
              have hne_v : (st.stk[j]'(by rw [hstk]; simpa using hj)).1 ≠ v :=
                fun heq => hv (heq ▸ hmem)
              have hlt_j := h.tin_lt _ hmem
              cases j with
              | zero =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero, Function.update_self]
                rw [Function.update_of_ne (by simpa [hstk] using hne_v)]
                simpa [hstk] using hlt_j
              | succ j =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero, Function.update_self]
                rw [Function.update_of_ne (by simpa [hstk] using hne_v)]
                simpa [hstk] using hlt_j
          | succ i =>
            cases j with
            | zero => omega
            | succ j =>
              have h1 := h.stk_tin_desc i j (by rw [hstk]; simpa using hi)
                (by rw [hstk]; simpa using hj) (by omega)
              have hmi : (st.stk[i]'(by rw [hstk]; simpa using hi)).1 ∈ st.vis :=
                (h.stk_sub _ (List.getElem_mem _)).1
              have hmj : (st.stk[j]'(by rw [hstk]; simpa using hj)).1 ∈ st.vis :=
                (h.stk_sub _ (List.getElem_mem _)).1
              have hnei : (st.stk[i]'(by rw [hstk]; simpa using hi)).1 ≠ v :=
                fun h2 => hv (h2 ▸ hmi)
              have hnej : (st.stk[j]'(by rw [hstk]; simpa using hj)).1 ≠ v :=
                fun h2 => hv (h2 ▸ hmj)
              cases i <;> cases j
              · omega
              · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 hnei hnej ⊢
                rw [Function.update_of_ne (by simpa [hstk] using hnej),
                  Function.update_of_ne (by simpa [hstk] using hnei)]
                simpa [hstk] using h1
              · omega
              · simp only [List.getElem_cons_succ] at h1 hnei hnej ⊢
                rw [Function.update_of_ne (by simpa [hstk] using hnej),
                  Function.update_of_ne (by simpa [hstk] using hnei)]
                simpa [hstk] using h1
        · intro g hg k hk; dsimp only [st'] at hg ⊢
          rcases List.mem_cons.mp hg with rfl | hgr
          · omega
          · rcases List.mem_cons.mp hgr with rfl | hgr2
            · by_cases hki : k < idx
              · exact Finset.mem_insert_of_mem
                  (h.stk_scanned_vis (u, idx) (by rw [hstk]; simp) k hki)
              · have hke : k = idx := by omega
                subst hke; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (h.stk_scanned_vis g (by rw [hstk]; exact List.mem_cons_of_mem _ hgr2) k hk)
        · intro x hx hxr; dsimp only [st'] at hx ⊢
          rcases Finset.mem_insert.mp hx with rfl | hx_old
          · have huv : u ≠ v := fun heq => hv (heq ▸ hu_sub.1)
            rw [Function.update_self, Function.update_self, Function.update_self,
              Function.update_of_ne huv]
            exact ⟨Finset.mem_insert_of_mem hu_sub.1, h.tin_lt u hu_sub.1, hjoins⟩
          · have hxv : x ≠ v := fun heq => hv (heq ▸ hx_old)
            have hp := h.par_props x hx_old hxr
            have hpv : st.par x ≠ v := fun heq => hv (heq ▸ hp.1)
            rw [Function.update_of_ne hxv, Function.update_of_ne hxv, Function.update_of_ne hxv,
              Function.update_of_ne hpv]
            exact ⟨Finset.mem_insert_of_mem hp.1, hp.2.1, hp.2.2⟩
        · intro e'; dsimp only [st']
          rw [Finset.mem_insert, h.treeEdges_eq e']
          constructor
          · rintro (rfl | ⟨w, hw, hwr, hwe⟩)
            · exact ⟨v, Finset.mem_insert_self _ _, hv_ne_root, Function.update_self _ _ _⟩
            · have hwv : w ≠ v := fun h1 => hv (h1 ▸ hw)
              exact ⟨w, Finset.mem_insert_of_mem hw, hwr, by rw [Function.update_of_ne hwv, hwe]⟩
          · rintro ⟨w, hw, hwr, hwe⟩
            rcases Finset.mem_insert.mp hw with rfl | hw_old
            · rw [Function.update_self] at hwe; exact Or.inl hwe.symm
            · have hwv : w ≠ v := fun h1 => hv (h1 ▸ hw_old)
              rw [Function.update_of_ne hwv] at hwe
              exact Or.inr ⟨w, hw_old, hwr, hwe⟩
        · intro x hx y hy hxr hyr heq; dsimp only [st'] at hx hy heq
          rcases Finset.mem_insert.mp hx with rfl | hx_old <;>
          rcases Finset.mem_insert.mp hy with rfl | hy_old
          · rfl
          · have hyv : y ≠ v := fun h1 => hv (h1 ▸ hy_old)
            rw [Function.update_self, Function.update_of_ne hyv] at heq
            exact absurd ((h.treeEdges_eq e).mpr ⟨y, hy_old, hyr, heq.symm⟩) he_not_tree
          · have hxv : x ≠ v := fun h1 => hv (h1 ▸ hx_old)
            rw [Function.update_self, Function.update_of_ne hxv] at heq
            exact absurd ((h.treeEdges_eq e).mpr ⟨x, hx_old, hxr, heq⟩) he_not_tree
          · have hxv : x ≠ v := fun h1 => hv (h1 ▸ hx_old)
            have hyv : y ≠ v := fun h1 => hv (h1 ▸ hy_old)
            rw [Function.update_of_ne hxv, Function.update_of_ne hyv] at heq
            exact h.parEdge_inj x hx_old y hy_old hxr hyr heq
        · intro x hx; rw [hfin_eq] at hx
          have hx_vis : x ∈ st.vis := (Finset.mem_filter.mp hx).1
          have hxv : x ≠ v := fun h1 => hv (h1 ▸ hx_vis)
          have hb := h.fin_bounds x hx
          dsimp only [st']; rw [Function.update_of_ne hxv]; omega
        · intro x hx y hy h1 h2; rw [hfin_eq] at hx ⊢
          have hx_vis : x ∈ st.vis := (Finset.mem_filter.mp hx).1
          have hxv : x ≠ v := fun h3 => hv (h3 ▸ hx_vis)
          have hxb := h.fin_bounds x hx
          dsimp only [st'] at hy h1 h2 ⊢
          rw [Function.update_of_ne hxv] at h1
          rcases Finset.mem_insert.mp hy with rfl | hy_old
          · rw [Function.update_self] at h2; omega
          · have hyv : y ≠ v := fun h3 => hv (h3 ▸ hy_old)
            rw [Function.update_of_ne hyv] at h1 h2
            exact h.fin_laminar x hx y hy_old h1 h2
        · intro x hx y hy h1 h2 hne; rw [hfin_eq] at hx
          have hx_vis : x ∈ st.vis := (Finset.mem_filter.mp hx).1
          have hxv : x ≠ v := fun h3 => hv (h3 ▸ hx_vis)
          have hxb := h.fin_bounds x hx
          dsimp only [st'] at hy h1 h2 ⊢
          rw [Function.update_of_ne hxv] at h1 ⊢
          rcases Finset.mem_insert.mp hy with rfl | hy_old
          · rw [Function.update_self] at h2; omega
          · have hyv : y ≠ v := fun h3 => hv (h3 ▸ hy_old)
            rw [Function.update_of_ne hyv] at h1 h2 ⊢
            have hyr : y ≠ ⟨0, hn⟩ := fun hr => by
              subst hr; rw [h.tin_root] at h1
              exact hne (h.tin_inj x hx_vis ⟨0, hn⟩ hy_old (by rw [h.tin_root]; omega))
            have hpv : st.par y ≠ v := fun h3 => hv (h3 ▸ (h.par_props y hy_old hyr).1)
            rw [Function.update_of_ne hpv]
            exact h.fin_par_in x hx y hy_old h1 h2 hne
        · intro x hx q hq; rw [hfin_eq] at hx
          have ha := h.fin_adj_lt x hx q hq
          have hqv : q.1 ≠ v := fun h1 => hv (h1 ▸ ha.1)
          dsimp only [st']; rw [Function.update_of_ne hqv]
          exact ⟨Finset.mem_insert_of_mem ha.1, ha.2⟩
        · intro g hg y hy hlt_y; dsimp only [st'] at hg hy hlt_y ⊢
          rcases List.mem_cons.mp hg with rfl | hgr
          · rw [Function.update_self] at hlt_y
            rcases Finset.mem_insert.mp hy with rfl | hy_old
            · rw [Function.update_self] at hlt_y; omega
            · have hyv : y ≠ v := fun h1 => hv (h1 ▸ hy_old)
              rw [Function.update_of_ne hyv] at hlt_y
              have := h.tin_lt y hy_old; omega
          · have hg_old : (if g = (u, idx + 1) then (u, idx) else g) ∈ st.stk := by
              rcases List.mem_cons.mp hgr with rfl | hgr2
              · rw [ite_eq_left rfl, hstk]; simp
              · by_cases heq : g = (u, idx + 1)
                · rw [ite_eq_left heq, hstk]; simp
                · rw [ite_eq_right heq, hstk]; exact List.mem_cons_of_mem _ hgr2
            have hgf_eq : (if g = (u, idx + 1) then (u, idx) else g).1 = g.1 := by
              split_ifs with heq <;> [rw [heq]; rfl]
            have hg_vis : g.1 ∈ st.vis := hgf_eq ▸ (h.stk_sub _ hg_old).1
            have hgv : g.1 ≠ v := fun h1 => hv (h1 ▸ hg_vis)
            rw [Function.update_of_ne hgv] at hlt_y ⊢
            rcases Finset.mem_insert.mp hy with rfl | hy_old
            · have huv : u ≠ v := fun h1 => hv (h1 ▸ hu_sub.1)
              rw [Function.update_self, Function.update_of_ne huv]
              have := hstk_le_u _ hg_old; rwa [hgf_eq] at this
            · have hyv : y ≠ v := fun h1 => hv (h1 ▸ hy_old)
              rw [Function.update_of_ne hyv] at hlt_y ⊢
              have hyr : y ≠ ⟨0, hn⟩ := fun hr => by
                subst hr; rw [h.tin_root] at hlt_y; omega
              have hpv : st.par y ≠ v := fun h1 => hv (h1 ▸ (h.par_props y hy_old hyr).1)
              rw [Function.update_of_ne hpv]
              have := h.active_par_in _ hg_old y hy_old (by rwa [hgf_eq])
              rwa [hgf_eq] at this
    · rw [dite_eq_right hlt]
      have hidx_eq : idx = (undirAdj U u).length := by omega
      set st' : UDfsState U := { st with stk := rest, tout := Function.update st.tout u st.timer }
      have hu_not_fin : u ∉ st.finished := fun hm =>
        (Finset.mem_filter.mp hm).2 (by rw [UDfsState.stkVerts, hstk]; simp)
      have hfin_eq : st'.finished = insert u st.finished := by
        ext x
        simp only [st', UDfsState.finished, Finset.mem_filter, Finset.mem_insert]
        rw [UDfsState.stkVerts, UDfsState.stkVerts, hstk]
        simp only [List.map_cons, List.mem_cons]
        by_cases hxu : x = u
        · subst hxu; simp [hu_sub.1, hnd.1]
        · simp [hxu]
      have hno_stk_gt : ∀ x ∈ st.vis, st.tin u < st.tin x → x ∉ rest.map Prod.fst := by
        intro x _ hlt_x hm
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
        have := hstk_le_u g (by rw [hstk]; exact List.mem_cons_of_mem _ hg)
        omega
      refine ⟨h.root_vis, h.tin_root, h.par_root, h.vis_card, h.timer_le, h.pre_len, h.pre_mem,
        h.pre_get, h.tin_lt, h.tin_inj,
        by dsimp only [st', UDfsState.stkVerts]; exact hnd.2,
        fun g hg => h.stk_sub g (by rw [hstk]; exact List.mem_cons_of_mem _ hg),
        fun k hk => by simpa [st', hstk] using h.stk_chain (k + 1) (by rw [hstk]; simpa using hk),
        fun hne => by
          have h1 := h.stk_bottom (by rw [hstk]; simp)
          dsimp only [st'] at hne ⊢
          simpa [hstk, List.getLast_cons hne] using h1,
        fun i j hi hj hij => by
          simpa [st', hstk] using h.stk_tin_desc (i + 1) (j + 1)
            (by rw [hstk]; simpa using hi) (by rw [hstk]; simpa using hj) (by omega),
        fun g hg k hk => h.stk_scanned_vis g (by rw [hstk]; exact List.mem_cons_of_mem _ hg) k hk,
        h.par_props, h.treeEdges_eq, h.parEdge_inj, ?_, ?_, ?_, ?_,
        fun g hg => h.active_par_in g (by rw [hstk]; exact List.mem_cons_of_mem _ hg)⟩
      · intro x hx; rw [hfin_eq] at hx
        dsimp only [st']
        rcases Finset.mem_insert.mp hx with hxu | hx_old
        · rw [hxu, Function.update_self]; exact ⟨h.tin_lt u hu_sub.1, le_rfl⟩
        · have hxu : x ≠ u := fun h1 => hu_not_fin (h1 ▸ hx_old)
          rw [Function.update_of_ne hxu]; exact h.fin_bounds x hx_old
      · intro x hx y hy h1 h2; rw [hfin_eq] at hx ⊢
        dsimp only [st'] at h1 h2 ⊢
        rcases Finset.mem_insert.mp hx with hxu | hx_old
        · rw [hxu] at h1 h2 ⊢; rw [Function.update_self] at h2
          by_cases hyu : y = u
          · rw [hyu, Function.update_self]
            exact ⟨Finset.mem_insert_self _ _, le_rfl⟩
          · have hlt_y : st.tin u < st.tin y := by
              have hne : st.tin u ≠ st.tin y := fun heq => hyu (h.tin_inj u hu_sub.1 y hy heq).symm
              omega
            have hy_fin : y ∈ st.finished := by
              refine Finset.mem_filter.mpr ⟨hy, ?_⟩
              rw [UDfsState.stkVerts, hstk, List.map_cons, List.mem_cons]
              rintro (rfl | hm)
              · exact hyu rfl
              · exact hno_stk_gt y hy hlt_y hm
            rw [Function.update_of_ne hyu, Function.update_self]
            exact ⟨Finset.mem_insert_of_mem hy_fin, (h.fin_bounds y hy_fin).2⟩
        · have hxu : x ≠ u := fun h3 => hu_not_fin (h3 ▸ hx_old)
          rw [Function.update_of_ne hxu] at h2 ⊢
          have hl := h.fin_laminar x hx_old y hy h1 h2
          have hyu : y ≠ u := fun h3 => hu_not_fin (h3 ▸ hl.1)
          rw [Function.update_of_ne hyu]
          exact ⟨Finset.mem_insert_of_mem hl.1, hl.2⟩
      · intro x hx y hy h1 h2 hne; rw [hfin_eq] at hx
        dsimp only [st'] at h1 h2 ⊢
        rcases Finset.mem_insert.mp hx with hxu | hx_old
        · rw [hxu] at h1 h2 hne ⊢; rw [Function.update_self] at h2 ⊢
          have hlt_y : st.tin u < st.tin y := by
            have : st.tin u ≠ st.tin y := fun heq => hne (h.tin_inj u hu_sub.1 y hy heq)
            omega
          have hyr : y ≠ ⟨0, hn⟩ := fun hr => by subst hr; rw [h.tin_root] at hlt_y; omega
          exact ⟨h.active_par_in (u, idx) (by rw [hstk]; simp) y hy hlt_y,
            lt_trans (h.par_props y hy hyr).2.1 (h.tin_lt y hy)⟩
        · have hxu : x ≠ u := fun h3 => hu_not_fin (h3 ▸ hx_old)
          rw [Function.update_of_ne hxu] at h2 ⊢
          exact h.fin_par_in x hx_old y hy h1 h2 hne
      · intro x hx q hq; rw [hfin_eq] at hx
        dsimp only [st']
        rcases Finset.mem_insert.mp hx with hxu | hx_old
        · rw [hxu] at hq ⊢; rw [Function.update_self]
          obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hq
          have hq_vis := h.stk_scanned_vis (u, idx) (by rw [hstk]; simp) k (by omega)
          exact ⟨hq_vis, h.tin_lt _ hq_vis⟩
        · have hxu : x ≠ u := fun h1 => hu_not_fin (h1 ▸ hx_old)
          rw [Function.update_of_ne hxu]
          exact h.fin_adj_lt x hx_old q hq

/-- Iterating `udfsStep` for `U.n + 2 * U.m` steps empties the stack and preserves `UDfsInv`. -/
theorem udfs_terminates_inv (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m) :
    let st := (udfsStep U)^[U.n + 2 * U.m] (udfsInit U hn hm)
    UDfsInv U hn st ∧ st.stk = [] := by
  have hinv_iter : ∀ k, UDfsInv U hn ((udfsStep U)^[k] (udfsInit U hn hm)) := by
    intro k; induction k with
    | zero => exact udfsInv_init U hn hm
    | succ k ih => rw [Function.iterate_succ_apply']; exact udfsStep_preserves_inv ih
  refine ⟨hinv_iter _, ?_⟩
  by_contra hne
  have hprog : ∀ k ≤ U.n + 2 * U.m,
      ((udfsStep U)^[k] (udfsInit U hn hm)).stk ≠ [] →
      k ≤ udfsProgress ((udfsStep U)^[k] (udfsInit U hn hm)) := by
    intro k; induction k with
    | zero => intro _ _; exact Nat.zero_le _
    | succ k ih =>
      intro hk hnek
      have hne_prev : ((udfsStep U)^[k] (udfsInit U hn hm)).stk ≠ [] := by
        intro hemp
        rw [Function.iterate_succ_apply'] at hnek
        have hfix : ∀ s : UDfsState U, s.stk = [] → udfsStep U s = s := fun s hs => by
          unfold udfsStep; rw [hs]
        rw [hfix _ hemp] at hnek; exact hnek hemp
      rw [Function.iterate_succ_apply', udfsProgress_step (hinv_iter k) hne_prev]
      have := ih (by omega) hne_prev; omega
  have hge := hprog (U.n + 2 * U.m) le_rfl hne
  have hle := udfsProgress_le (hinv_iter (U.n + 2 * U.m))
  have hnext := udfsProgress_step (hinv_iter (U.n + 2 * U.m)) hne
  have hle_next := udfsProgress_le (hinv_iter (U.n + 2 * U.m + 1))
  rw [Function.iterate_succ_apply'] at hle_next
  omega

/-- Extract a certified `DFSTree U` rooted at `⟨0, hn⟩` from any terminated `UDfsInv` state when
`U` is connected (`∀ u v, U.ReachWithout ∅ u v`). -/
@[expose] def dfsTreeOfUDfs {U : MultiGraph} {hn : 0 < U.n}
    (hconn : ∀ u v : Fin U.n, U.ReachWithout ∅ u v)
    {st : UDfsState U} (h : UDfsInv U hn st) (hemp : st.stk = []) : DFSTree U :=
  have hall_fin : ∀ v : Fin U.n, v ∈ st.vis → v ∈ st.finished := fun v hv => by
    simp [UDfsState.finished, UDfsState.stkVerts, hemp, hv]
  have hall_vis : ∀ v : Fin U.n, v ∈ st.vis := by
    intro v
    have hr := hconn ⟨0, hn⟩ v
    induction hr with
    | refl => exact h.root_vis
    | tail _ hab ih =>
      obtain ⟨e, _, hjoins⟩ := hab
      exact (h.fin_adj_lt _ (hall_fin _ ih) (_, e) ((mem_undirAdj_iff U _ _ e).mpr hjoins)).1
  have htimer_eq : st.timer = U.n := by
    have hu : st.vis = Finset.univ := by ext v; simp [hall_vis v]
    have := h.vis_card; rw [hu, Finset.card_univ, Fintype.card_fin] at this; omega
  { root := ⟨0, hn⟩
    tin := st.tin
    tout := st.tout
    parent := st.par
    parentEdge := st.parEdge
    tin_root := h.tin_root
    tin_lt := fun v => htimer_eq ▸ h.tin_lt v (hall_vis v)
    tin_inj := fun u v heq => h.tin_inj u (hall_vis u) v (hall_vis v) heq
    tin_lt_tout := fun v => htimer_eq ▸ h.fin_bounds v (hall_fin v (hall_vis v))
    tout_root := by
      have h1 := h.fin_bounds ⟨0, hn⟩ (hall_fin _ h.root_vis)
      have hreach_lt : ∀ v : Fin U.n, st.tin v < st.tout ⟨0, hn⟩ := by
        intro v
        have hr := hconn ⟨0, hn⟩ v
        induction hr with
        | refl => exact h1.1
        | @tail b c _ hab ih =>
          obtain ⟨e, _, hjoins⟩ := hab
          have hb_lam := h.fin_laminar ⟨0, hn⟩ (hall_fin _ h.root_vis) b (hall_vis b)
            (by rw [h.tin_root]; exact Nat.zero_le _) ih
          have hc_lt := (h.fin_adj_lt b hb_lam.1 (c, e) ((mem_undirAdj_iff U b c e).mpr hjoins)).2
          exact lt_of_lt_of_le hc_lt hb_lam.2
      have hcard : (Finset.univ.image st.tin).card = U.n := by
        rw [Finset.card_image_of_injective _ (fun u v heq =>
          h.tin_inj u (hall_vis u) v (hall_vis v) heq), Finset.card_univ, Fintype.card_fin]
      have hsub : Finset.univ.image st.tin ⊆ Finset.range (st.tout ⟨0, hn⟩) := by
        intro x hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (hreach_lt v)
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_range] at hle; omega
    parent_props := fun v hvr => by
      have hp := h.par_props v (hall_vis v) hvr
      have hpf := hall_fin (st.par v) hp.1
      have hv_lt : st.tin v < st.tout (st.par v) :=
        (h.fin_adj_lt (st.par v) hpf (v, st.parEdge v)
          ((mem_undirAdj_iff U _ _ _).mpr hp.2.2)).2
      have hlam := h.fin_laminar (st.par v) hpf v (hall_vis v) (le_of_lt hp.2.1) hv_lt
      exact ⟨hp.2.1, hlam.2, hp.2.2⟩
    laminar := fun u v ⟨h1, h2⟩ =>
      (h.fin_laminar u (hall_fin u (hall_vis u)) v (hall_vis v) h1 h2).2
    parent_step_in := fun u v _ h1 h2 huv =>
      h.fin_par_in u (hall_fin u (hall_vis u)) v (hall_vis v) h1 h2 huv
    parentEdge_inj := fun u v hu hv heq =>
      h.parEdge_inj u (hall_vis u) v (hall_vis v) hu hv heq
    no_cross := fun e => by
      have hne : st.tin (U.ep1 e) ≠ st.tin (U.ep2 e) := fun heq =>
        U.no_loop e (h.tin_inj _ (hall_vis _) _ (hall_vis _) heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Or.inl ⟨le_of_lt hlt, ?_⟩
        exact (h.fin_adj_lt (U.ep1 e) (hall_fin _ (hall_vis _)) (U.ep2 e, e)
          ((mem_undirAdj_iff U _ _ e).mpr (Or.inl ⟨rfl, rfl⟩))).2
      · refine Or.inr ⟨le_of_lt hgt, ?_⟩
        exact (h.fin_adj_lt (U.ep2 e) (hall_fin _ (hall_vis _)) (U.ep1 e, e)
          ((mem_undirAdj_iff U _ _ e).mpr (Or.inr ⟨rfl, rfl⟩))).2 }

end Papers.arxiv_2605_13074
