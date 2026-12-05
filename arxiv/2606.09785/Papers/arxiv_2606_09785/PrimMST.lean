module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic

/-!
# Exact `O(n ^ 2)` Prim's Minimum Spanning Tree

This module defines real edge-weighted graph weight, Hamming spanning tree weight, and an exact
`O(n ^ 2)` implementation of Prim's algorithm (`primMSTTimeM`) in `TimeM ℕ`, proved optimal via
the cut-property edge-exchange invariant.
-/

namespace Papers.arxiv_2606_09785

open Cslib.Algorithms.Lean

public section

/-! ### 1. Exact `O(n ^ 2)` Prim's Minimum Spanning Tree -/

section PrimMST

/-- Total real weight of a finite graph `T : SimpleGraph (Fin n)` with respect to a symmetric
edge-weight function `w : Fin n → Fin n → ℝ`. -/
@[expose] noncomputable def graphRealWeight {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ u v, w u v = w v u) (T : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ∑ e ∈ T.edgeFinset, Sym2.lift ⟨w, hw⟩ e

/-- Total Hamming weight of a graph `T : SimpleGraph (Fin n)` on binary vectors
`X : Fin n → Fin n → Bool`. -/
@[expose] noncomputable def hammingTreeWeight {n : ℕ} (X : Fin n → Fin n → Bool)
    (T : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ∑ e ∈ T.edgeFinset,
    Sym2.lift ⟨fun u v ↦ hammingDist (X u) (X v), fun u v ↦ hammingDist_comm (X u) (X v)⟩ e

/-- Characterization of `graphRealWeight` as the sum over `T.edgeFinset`. -/
theorem graphRealWeight_eq {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ u v, w u v = w v u) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    graphRealWeight w hw T = ∑ e ∈ T.edgeFinset, Sym2.lift ⟨w, hw⟩ e := by
  unfold graphRealWeight
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp

/-- Characterization of `hammingTreeWeight` as the sum over `T.edgeFinset`. -/
theorem hammingTreeWeight_eq {n : ℕ} (X : Fin n → Fin n → Bool)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    hammingTreeWeight X T = ∑ e ∈ T.edgeFinset,
      Sym2.lift ⟨fun u v ↦ hammingDist (X u) (X v), fun u v ↦ hammingDist_comm (X u) (X v)⟩ e := by
  unfold hammingTreeWeight
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp

/-- Minimum Hamming spanning tree weight over all spanning trees on `Fin n`. -/
@[expose] noncomputable def minHammingMSTWeight {n : ℕ} (X : Fin n → Fin n → Bool) : ℕ :=
  sInf {W : ℕ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ hammingTreeWeight X T = W}

private noncomputable def primPickStep {n : ℕ} (w : Fin n → Fin n → ℝ)
    (inTree : Finset (Fin n)) (best : Fin n → Fin n) (v : Fin n) (acc : Option (Fin n)) :
    Option (Fin n) :=
  if v ∈ inTree then acc
  else match acc with
    | none => some v
    | some cur => if w (best v) v < w (best cur) cur then some v else some cur

private noncomputable def primPickMinAux {n : ℕ} (w : Fin n → Fin n → ℝ)
    (inTree : Finset (Fin n)) (best : Fin n → Fin n) :
    List (Fin n) → Option (Fin n) → TimeM ℕ (Option (Fin n))
  | [], acc => pure acc
  | v :: vs, acc => do
    TimeM.tick 1
    primPickMinAux w inTree best vs (primPickStep w inTree best v acc)

private lemma primPickMinAux_time {n : ℕ} (w : Fin n → Fin n → ℝ)
    (inTree : Finset (Fin n)) (best : Fin n → Fin n) (L : List (Fin n)) (acc : Option (Fin n)) :
    (primPickMinAux w inTree best L acc).time = L.length := by
  induction L generalizing acc with
  | nil => simp [primPickMinAux]
  | cons v vs ih => simp [primPickMinAux, ih, Nat.add_comm]

private lemma primPickMinAux_spec {n : ℕ} (w : Fin n → Fin n → ℝ)
    (inTree : Finset (Fin n)) (best : Fin n → Fin n) :
    ∀ (L : List (Fin n)) (acc : Option (Fin n)),
      (∀ cur, acc = some cur → cur ∉ inTree) →
      match (primPickMinAux w inTree best L acc).ret with
      | none => acc = none ∧ ∀ v ∈ L, v ∈ inTree
      | some vstar =>
          vstar ∉ inTree ∧
          (∀ cur, acc = some cur → w (best vstar) vstar ≤ w (best cur) cur) ∧
          (∀ v ∈ L, v ∉ inTree → w (best vstar) vstar ≤ w (best v) v) := by
  intro L
  induction L with
  | nil =>
    intro acc hacc
    simp only [primPickMinAux, TimeM.ret_pure]
    cases acc with
    | none => exact ⟨rfl, fun _ h ↦ absurd h (List.not_mem_nil)⟩
    | some cur =>
      exact ⟨hacc cur rfl, fun c hc ↦ by cases hc; exact le_rfl,
        fun _ h ↦ absurd h (List.not_mem_nil)⟩
  | cons v vs ih =>
    intro acc hacc
    simp only [primPickMinAux, TimeM.ret_bind]
    let acc' := primPickStep w inTree best v acc
    have hacc' : ∀ cur, acc' = some cur → cur ∉ inTree := by
      intro cur hcur
      dsimp only [acc', primPickStep] at hcur
      split_ifs at hcur with hv
      · exact hacc cur hcur
      · cases acc with
        | none => cases hcur; exact hv
        | some c =>
          dsimp only at hcur
          split_ifs at hcur with hlt
          · cases hcur; exact hv
          · cases hcur; exact hacc cur rfl
    have hih := ih acc' hacc'
    cases hret : (primPickMinAux w inTree best vs acc').ret with
    | none =>
      rw [hret] at hih
      have h1 : acc' = none := hih.1
      have h2 : ∀ x ∈ vs, x ∈ inTree := hih.2
      have hv_in : v ∈ inTree := by
        by_contra hv
        dsimp only [acc', primPickStep] at h1
        simp only [hv, ↓reduceIte] at h1
        cases acc with
        | none => simp at h1
        | some c =>
          dsimp only at h1
          split_ifs at h1
      have hacc_none : acc = none := by
        dsimp only [acc', primPickStep] at h1; simpa only [hv_in, ↓reduceIte] using h1
      refine ⟨hacc_none, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hv_in
      · exact h2 x hxs
    | some vstar =>
      rw [hret] at hih
      obtain ⟨hvstar_not, hle_acc', hle_vs⟩ := hih
      refine ⟨hvstar_not, ?_, ?_⟩
      · intro cur hcur
        by_cases hv : v ∈ inTree
        · have hacc'_eq : acc' = some cur := by
            dsimp only [acc', primPickStep]; simp only [hv, ↓reduceIte, hcur]
          exact hle_acc' cur hacc'_eq
        · dsimp only [acc', primPickStep] at hle_acc'
          simp only [hv, ↓reduceIte, hcur] at hle_acc'
          by_cases hlt : w (best v) v < w (best cur) cur
          · have h1 := hle_acc' v (by simp [hlt])
            exact h1.trans hlt.le
          · exact hle_acc' cur (by simp [hlt])
      · intro x hx hx_not
        rcases List.mem_cons.mp hx with rfl | hxs
        · dsimp only [acc', primPickStep] at hle_acc'
          simp only [hx_not, ↓reduceIte] at hle_acc'
          cases acc with
          | none => exact hle_acc' x rfl
          | some cur =>
            dsimp only at hle_acc'
            by_cases hlt : w (best x) x < w (best cur) cur
            · exact hle_acc' x (by simp [hlt])
            · have h1 := hle_acc' cur (by simp [hlt])
              linarith
        · exact hle_vs x hxs hx_not

private noncomputable def primUpdateBestAux {n : ℕ} (w : Fin n → Fin n → ℝ) (vstar : Fin n) :
    List (Fin n) → (Fin n → Fin n) → TimeM ℕ (Fin n → Fin n)
  | [], best => pure best
  | v :: vs, best => do
    TimeM.tick 1
    let best' := Function.update best v (if w vstar v < w (best v) v then vstar else best v)
    primUpdateBestAux w vstar vs best'

private lemma primUpdateBestAux_time {n : ℕ} (w : Fin n → Fin n → ℝ) (vstar : Fin n)
    (L : List (Fin n)) (best : Fin n → Fin n) :
    (primUpdateBestAux w vstar L best).time = L.length := by
  induction L generalizing best with
  | nil => simp [primUpdateBestAux]
  | cons v vs ih => simp [primUpdateBestAux, ih, Nat.add_comm]

private lemma primUpdateBestAux_ret {n : ℕ} (w : Fin n → Fin n → ℝ) (vstar : Fin n)
    (L : List (Fin n)) (hnd : L.Nodup) (best : Fin n → Fin n) (x : Fin n) :
    (primUpdateBestAux w vstar L best).ret x =
      if x ∈ L then (if w vstar x < w (best x) x then vstar else best x) else best x := by
  induction L generalizing best with
  | nil => simp [primUpdateBestAux]
  | cons v vs ih =>
    simp only [primUpdateBestAux, TimeM.ret_bind]
    obtain ⟨hv_not, hnd_vs⟩ := List.nodup_cons.mp hnd
    rw [ih hnd_vs]
    by_cases hx : x = v
    · subst hx
      simp only [hv_not, ↓reduceIte, List.mem_cons_self, Function.update_self]
    · simp only [List.mem_cons, hx, false_or, Function.update_of_ne hx]

/-- State of Prim's MST algorithm after `k` steps: vertex set `inTree`, edge list `edges`, and
nearest-neighbor pointer `best : Fin n → Fin n`. -/
private structure PrimState (n : ℕ) where
  inTree : Finset (Fin n)
  edges : List (Fin n × Fin n)
  best : Fin n → Fin n

private noncomputable def primLoopTimeM {n : ℕ} (w : Fin n → Fin n → ℝ) :
    ℕ → PrimState n → TimeM ℕ (PrimState n)
  | 0, st => pure st
  | k + 1, st => do
    let opt ← primPickMinAux w st.inTree st.best (List.finRange n) none
    match opt with
    | none => pure st
    | some vstar =>
      let st' : PrimState n :=
        { inTree := insert vstar st.inTree
          edges := (st.best vstar, vstar) :: st.edges
          best := st.best }
      let best' ← primUpdateBestAux w vstar (List.finRange n) st.best
      primLoopTimeM w k { st' with best := best' }

private lemma primLoopTimeM_time_le {n : ℕ} (w : Fin n → Fin n → ℝ) :
    ∀ (k : ℕ) (st : PrimState n), (primLoopTimeM w k st).time ≤ 2 * k * n := by
  intro k
  induction k with
  | zero => intro st; simp [primLoopTimeM]
  | succ k ih =>
    intro st
    simp only [primLoopTimeM, TimeM.time_bind, primPickMinAux_time, List.length_finRange]
    cases hopt : (primPickMinAux w st.inTree st.best (List.finRange n) none).ret with
    | none =>
      simp only [TimeM.time_pure, add_zero]
      nlinarith
    | some vstar =>
      simp only [TimeM.time_bind, primUpdateBestAux_time, List.length_finRange]
      have h1 := ih
        { inTree := insert vstar st.inTree
          edges := (st.best vstar, vstar) :: st.edges
          best := (primUpdateBestAux w vstar (List.finRange n) st.best).ret }
      nlinarith

/-- Build a simple graph from a list of undirected pairs. -/
private def graphOfEdgeList {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ p ∈ edges, s(p.1, p.2) = e}

/-- **`O(n ^ 2)` Prim's Minimum Spanning Tree algorithm in `TimeM ℕ`**:
given `1 ≤ n` and a symmetric weight matrix `w : Fin n → Fin n → ℝ`, returns a spanning tree on
`Fin n` in at most `2 * n ^ 2` ticks. -/
noncomputable def primMSTTimeM {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin n → ℝ) :
    TimeM ℕ (SimpleGraph (Fin n)) := do
  let r0 : Fin n := ⟨0, hn⟩
  let st ← primLoopTimeM w (n - 1) { inTree := {r0}, edges := [], best := fun _ ↦ r0 }
  pure (graphOfEdgeList st.edges)

/-- Time complexity of `primMSTTimeM`: at most `2 * n ^ 2` ticks. -/
theorem primMSTTimeM_time_le {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin n → ℝ) :
    (primMSTTimeM hn w).time ≤ 2 * n ^ 2 := by
  simp only [primMSTTimeM, TimeM.time_bind, TimeM.time_pure, add_zero]
  have h1 := primLoopTimeM_time_le w (n - 1)
    { inTree := {⟨0, hn⟩}, edges := [], best := fun _ ↦ ⟨0, hn⟩ }
  have h2 : n - 1 ≤ n := Nat.sub_le n 1
  nlinarith

private lemma first_exit_edge_fin {n : ℕ} {T : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {u v : Fin n} (p : T.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b : Fin n, a ∈ S ∧ b ∉ S ∧ T.Adj a b ∧ s(a, b) ∈ p.edges := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · obtain ⟨a, b, ha, hb, hab, hmem⟩ := ih hy hv
      exact ⟨a, b, ha, hb, hab, List.mem_cons_of_mem _ hmem⟩
    · exact ⟨x, y, hu, hy, hxy, List.mem_cons_self ..⟩

private lemma tree_edge_swap_isTree {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {u v a b : Fin n} (hnot : ¬ T.Adj u v) (hab : T.Adj a b)
    (hon : ∀ p : T.Walk u v, p.IsPath → s(a, b) ∈ p.edges) :
    let T' : SimpleGraph (Fin n) := (T.deleteEdges {s(a, b)}) ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    T'.IsTree := by
  classical
  dsimp only
  let Td := T.deleteEdges {s(a, b)}
  let T' := Td ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hnot_reach_ab : ¬ Td.Reachable a b :=
    SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab)
  have hnot_reach_uv : ¬ Td.Reachable u v := by
    intro hreach
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    let pT : T.Walk u v := p.map (.ofLE (SimpleGraph.deleteEdges_le _))
    have hpT : pT.IsPath :=
      ⟨⟨by rw [SimpleGraph.Walk.edges_map]
           exact hp.edges_nodup.map (fun e1 e2 h ↦ by simpa using h)⟩,
        by rw [SimpleGraph.Walk.support_map]; simpa using hp.support_nodup⟩
    have hmem := hon pT hpT
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e, he, hEq⟩ := hmem
    have hEq' : e = s(a, b) := by simpa using hEq
    have hne := (SimpleGraph.deleteEdges_adj.mp (p.adj_of_mem_edges (hEq' ▸ he))).2
    exact hne rfl
  have huv_ne : u ≠ v := fun h ↦ hnot_reach_uv (h ▸ SimpleGraph.Reachable.refl u)
  -- Every vertex reaches either `a` or `b` in `Td`.
  have hside_or : ∀ x : Fin n, Td.Reachable a x ∨ Td.Reachable b x := by
    intro x
    by_cases hax : Td.Reachable a x
    · exact Or.inl hax
    · right
      obtain ⟨p, hp⟩ := hT.connected.exists_isPath a x
      have hmem : s(a, b) ∈ p.edges := p.mem_edges_of_not_reachable_deleteEdges hax
      cases p with
      | nil => exact absurd (SimpleGraph.Reachable.refl a) hax
      | @cons _ w _ haw q =>
        have ha_not : a ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff haw q).mp hp |>.2
        have hwb : w = b := by
          rcases List.mem_cons.mp hmem with hEq | hq_mem
          · exact (Sym2.eq_iff.mp hEq.symm).elim And.right fun h ↦ (hab.ne h.1).elim
          · exact (ha_not (q.fst_mem_support_of_mem_edges hq_mem)).elim
        subst hwb
        rw [SimpleGraph.reachable_deleteEdges_iff_exists_walk]
        exact ⟨q, fun hq_mem ↦ ha_not (q.fst_mem_support_of_mem_edges hq_mem)⟩
  -- `u` and `v` lie on opposite sides of `s(a, b)`, so adding `s(u, v)` connects `a` and `b`.
  have hab_T' : T'.Reachable a b := by
    have huv_T' : T'.Adj u v := Or.inr ⟨rfl, huv_ne⟩
    have hle : Td ≤ T' := le_sup_left
    rcases hside_or u with hau | hbu <;> rcases hside_or v with hav | hbv
    · exact absurd (hau.symm.trans hav) hnot_reach_uv
    · exact (hau.map (.ofLE hle)).trans (huv_T'.reachable.trans (hbv.symm.map (.ofLE hle)))
    · exact (hav.map (.ofLE hle)).trans (huv_T'.symm.reachable.trans (hbu.symm.map (.ofLE hle)))
    · exact absurd (hbu.symm.trans hbv) hnot_reach_uv
  have hconn : T'.Connected := by
    have : Nonempty (Fin n) := ⟨u⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hreach_a : ∀ z : Fin n, T'.Reachable a z := fun z ↦
      (hside_or z).elim (fun h ↦ h.map (.ofLE le_sup_left))
        (fun h ↦ hab_T'.trans (h.map (.ofLE le_sup_left)))
    exact (hreach_a x).symm.trans (hreach_a y)
  -- `T'` has the exact same edge count `n - 1` as `T`, so connectedness implies `IsTree`!
  have hcard_T' : T'.edgeFinset.card + 1 = n := by
    have hTcard : T.edgeFinset.card + 1 = n := by
      simpa only [Fintype.card_fin] using hT.card_edgeFinset
    have hTd_eq : Td.edgeFinset = T.edgeFinset.erase s(a, b) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Td, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
          Set.mem_singleton_iff, Finset.mem_erase, and_comm]
    have hT'_eq : T'.edgeFinset = insert s(u, v) Td.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [T', SimpleGraph.mem_edgeFinset, Finset.mem_insert]
        change (Td.Adj x y ∨ (s(x, y) = s(u, v) ∧ x ≠ y)) ↔ s(x, y) = s(u, v) ∨ Td.Adj x y
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · refine Or.inr ⟨h, fun hxy ↦ ?_⟩
            rw [hxy] at h
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact huv_ne (h1.symm.trans h2)
            · exact huv_ne (h2.symm.trans h1)
          · exact Or.inl h
    have hab_mem : s(a, b) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
    have huv_not : s(u, v) ∉ Td.edgeFinset := by
      rw [hTd_eq, Finset.mem_erase]
      intro h; exact hnot (SimpleGraph.mem_edgeFinset.mp h.2)
    rw [hT'_eq, Finset.card_insert_of_notMem huv_not, hTd_eq,
      Finset.card_erase_of_mem hab_mem]
    have hpos : 1 ≤ T.edgeFinset.card := Finset.card_pos.mpr ⟨s(a, b), hab_mem⟩
    omega
  -- Connected graph with `|E| + 1 = |V|` is a tree!
  refine (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← Set.toFinset_card]
  exact hcard_T'

/-- **Correctness and exact optimality of `primMSTTimeM`**:
for `1 ≤ n` and any symmetric weight function `w : Fin n → Fin n → ℝ`, `(primMSTTimeM hn w).ret`
is a spanning tree on `Fin n` minimizing `graphRealWeight w hw` over all spanning trees on `Fin n`.
-/
theorem primMSTTimeM_spec {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin n → ℝ)
    (hw : ∀ u v, w u v = w v u) :
    let T := (primMSTTimeM hn w).ret
    T.IsTree ∧ ∀ T' : SimpleGraph (Fin n), T'.IsTree →
      graphRealWeight w hw T ≤ graphRealWeight w hw T' := by
  classical
  -- Step 1: existence of a minimum-weight spanning tree `Topt` (finite set of trees on `Fin n`).
  have hfin_trees : (Finset.univ.filter fun T : SimpleGraph (Fin n) ↦ T.IsTree).Nonempty := by
    let star : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ (u = ⟨0, hn⟩ ∧ v ≠ ⟨0, hn⟩) ∨ (v = ⟨0, hn⟩ ∧ u ≠ ⟨0, hn⟩)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩ }
    have hconn : star.Connected := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      refine SimpleGraph.Connected.mk fun u v ↦ ?_
      have h0 : ∀ x : Fin n, star.Reachable ⟨0, hn⟩ x := fun x ↦ by
        by_cases hx : x = ⟨0, hn⟩
        · rw [hx]
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hx⟩)
      exact (h0 u).symm.trans (h0 v)
    have hcard : star.edgeFinset.card + 1 = Fintype.card (Fin n) := by
      have hbij : star.edgeFinset.card = (Finset.univ.erase (⟨0, hn⟩ : Fin n)).card := by
        refine Finset.card_bij (fun e he ↦ ?_) ?_ ?_ ?_
        · exact if h : ∃ v, v ≠ ⟨0, hn⟩ ∧ e = s(⟨0, hn⟩, v) then h.choose else ⟨0, hn⟩
        · intro e he
          have he' := SimpleGraph.mem_edgeFinset.mp he
          induction e using Sym2.ind with
          | _ x y =>
            have hex : ∃ v, v ≠ ⟨0, hn⟩ ∧ s(x, y) = s(⟨0, hn⟩, v) := by
              rcases he' with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
              · exact ⟨y, hy, rfl⟩
              · exact ⟨x, hx, Sym2.eq_swap⟩
            simp only [hex, ↓reduceDIte, Finset.mem_erase, Finset.mem_univ, and_true]
            exact hex.choose_spec.1
        · intro e₁ he₁ e₂ he₂ hEq
          have h1 : ∃ v, v ≠ ⟨0, hn⟩ ∧ e₁ = s(⟨0, hn⟩, v) := by
            have he' := SimpleGraph.mem_edgeFinset.mp he₁
            induction e₁ using Sym2.ind with
            | _ x y =>
              rcases he' with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
              · exact ⟨y, hy, rfl⟩
              · exact ⟨x, hx, Sym2.eq_swap⟩
          have h2 : ∃ v, v ≠ ⟨0, hn⟩ ∧ e₂ = s(⟨0, hn⟩, v) := by
            have he' := SimpleGraph.mem_edgeFinset.mp he₂
            induction e₂ using Sym2.ind with
            | _ x y =>
              rcases he' with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
              · exact ⟨y, hy, rfl⟩
              · exact ⟨x, hx, Sym2.eq_swap⟩
          simp only [h1, h2, ↓reduceDIte] at hEq
          rw [h1.choose_spec.2, h2.choose_spec.2, hEq]
        · intro v hv
          have hvne : v ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hv).1
          refine ⟨s(⟨0, hn⟩, v), SimpleGraph.mem_edgeFinset.mpr (Or.inl ⟨rfl, hvne⟩), ?_⟩
          have hex : ∃ x, x ≠ ⟨0, hn⟩ ∧ s(⟨0, hn⟩, v) = s(⟨0, hn⟩, x) := ⟨v, hvne, rfl⟩
          simp only [hex, ↓reduceDIte]
          have hsp := hex.choose_spec.2
          rcases Sym2.eq_iff.mp hsp with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h.symm
          · exact absurd h1.symm hex.choose_spec.1
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    exact ⟨star, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
        exact hcard⟩⟩⟩
  obtain ⟨Topt0, hTopt0_mem, hTopt0_min⟩ :=
    Finset.exists_min_image _ (graphRealWeight w hw) hfin_trees
  have hTopt0_tree : Topt0.IsTree := (Finset.mem_filter.mp hTopt0_mem).2
  have hTopt0_le : ∀ T' : SimpleGraph (Fin n), T'.IsTree →
      graphRealWeight w hw Topt0 ≤ graphRealWeight w hw T' :=
    fun T' hT' ↦ hTopt0_min T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)
  -- Step 2: loop invariant for `primLoopTimeM`.
  let Inv (k : ℕ) (st : PrimState n) : Prop :=
    st.inTree.card = n - k ∧
    st.edges.length = st.inTree.card - 1 ∧
    (∀ p ∈ st.edges, p.1 ∈ st.inTree ∧ p.2 ∈ st.inTree ∧ p.1 ≠ p.2) ∧
    (∀ u ∈ st.inTree, ∀ v ∈ st.inTree, (graphOfEdgeList st.edges).Reachable u v) ∧
    (∀ v ∉ st.inTree, st.best v ∈ st.inTree ∧ ∀ u ∈ st.inTree, w (st.best v) v ≤ w u v) ∧
    ∃ Topt : SimpleGraph (Fin n), Topt.IsTree ∧
      (∀ T' : SimpleGraph (Fin n), T'.IsTree →
        graphRealWeight w hw Topt ≤ graphRealWeight w hw T') ∧
      (∀ p ∈ st.edges, Topt.Adj p.1 p.2)
  have hstep : ∀ k (hk : k ≤ n - 1) (st : PrimState n), Inv k st →
      Inv 0 (primLoopTimeM w k st).ret := by
    intro k
    induction k with
    | zero => intro _ st hst; simpa only [primLoopTimeM, TimeM.ret_pure] using hst
    | succ k ih =>
      intro hk st ⟨hcard, hlen, hedges_in, hconn_in, hbest, Topt, hTopt_tree, hTopt_min, hTopt_sub⟩
      simp only [primLoopTimeM, TimeM.ret_bind]
      have hspec := primPickMinAux_spec w st.inTree st.best (List.finRange n) none
        (fun _ h ↦ by simp at h)
      cases hopt : (primPickMinAux w st.inTree st.best (List.finRange n) none).ret with
      | none =>
        rw [hopt] at hspec
        have hall : st.inTree = Finset.univ := by
          ext v; simp only [Finset.mem_univ, iff_true]
          exact hspec.2 v (List.mem_finRange v)
        rw [hall, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      | some vstar =>
        rw [hopt] at hspec
        obtain ⟨hvstar_not, _, hvstar_min⟩ := hspec
        simp only [TimeM.ret_bind]
        let ustar := st.best vstar
        have hustar_in : ustar ∈ st.inTree := (hbest vstar hvstar_not).1
        have hmin_cut : ∀ u ∈ st.inTree, ∀ v ∉ st.inTree, w ustar vstar ≤ w u v := by
          intro u hu v hv
          have h1 := hvstar_min v (List.mem_finRange v) hv
          have h2 := (hbest v hv).2 u hu
          exact h1.trans h2
        have hune : ustar ≠ vstar := fun h ↦ hvstar_not (h ▸ hustar_in)
        -- Cut-property edge exchange on `Topt`.
        have hex_opt' : ∃ Topt' : SimpleGraph (Fin n), Topt'.IsTree ∧
            (∀ T' : SimpleGraph (Fin n), T'.IsTree →
              graphRealWeight w hw Topt' ≤ graphRealWeight w hw T') ∧
            (∀ p ∈ (ustar, vstar) :: st.edges, Topt'.Adj p.1 p.2) := by
          by_cases hadj : Topt.Adj ustar vstar
          · refine ⟨Topt, hTopt_tree, hTopt_min, fun p hp ↦ ?_⟩
            rcases List.mem_cons.mp hp with rfl | hps
            · exact hadj
            · exact hTopt_sub p hps
          · obtain ⟨p0, hp0⟩ := hTopt_tree.connected.exists_isPath ustar vstar
            obtain ⟨a, b, ha_in, hb_not, hab_adj, hab_mem⟩ :=
              first_exit_edge_fin p0 hustar_in hvstar_not
            have hon : ∀ p : Topt.Walk ustar vstar, p.IsPath → s(a, b) ∈ p.edges := by
              intro p hp
              have huniq := hTopt_tree.existsUnique_path ustar vstar
              have hEq : p = p0 := huniq.unique hp hp0
              exact hEq ▸ hab_mem
            let Topt' := (Topt.deleteEdges {s(a, b)}) ⊔ SimpleGraph.fromEdgeSet {s(ustar, vstar)}
            have hTopt'_tree : Topt'.IsTree := tree_edge_swap_isTree hTopt_tree hadj hab_adj hon
            have hwt_le : graphRealWeight w hw Topt' ≤ graphRealWeight w hw Topt := by
              have hT'_eq : Topt'.edgeFinset =
                  insert s(ustar, vstar) (Topt.edgeFinset.erase s(a, b)) := by
                ext e; induction e using Sym2.ind with
                | _ x y =>
                  simp only [Topt', SimpleGraph.mem_edgeFinset, Finset.mem_insert,
                    Finset.mem_erase]
                  change ((Topt.deleteEdges {s(a, b)}).Adj x y ∨
                    (s(x, y) = s(ustar, vstar) ∧ x ≠ y)) ↔
                    s(x, y) = s(ustar, vstar) ∨ (s(x, y) ≠ s(a, b) ∧ Topt.Adj x y)
                  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
                  constructor
                  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
                    · exact Or.inr ⟨h2, h1⟩
                    · exact Or.inl h1
                  · rintro (h1 | ⟨h1, h2⟩)
                    · refine Or.inr ⟨h1, fun hxy ↦ ?_⟩
                      rw [hxy] at h1
                      rcases Sym2.eq_iff.mp h1 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
                      · exact hune (ha1.symm.trans ha2)
                      · exact hune (ha2.symm.trans ha1)
                    · exact Or.inl ⟨h2, h1⟩
              have huv_not_mem : s(ustar, vstar) ∉ Topt.edgeFinset.erase s(a, b) := by
                intro hmem; exact hadj (SimpleGraph.mem_edgeFinset.mp (Finset.mem_erase.mp hmem).2)
              have hab_mem_T : s(a, b) ∈ Topt.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab_adj
              have hsum1 : graphRealWeight w hw Topt' =
                  ∑ e ∈ Topt'.edgeFinset, Sym2.lift ⟨w, hw⟩ e := by
                simp only [graphRealWeight]; congr 1; ext e; simp
              have hsum2 : graphRealWeight w hw Topt =
                  ∑ e ∈ Topt.edgeFinset, Sym2.lift ⟨w, hw⟩ e := by
                simp only [graphRealWeight]
              rw [hsum1, hsum2, hT'_eq, Finset.sum_insert huv_not_mem, Sym2.lift_mk]
              have hsum_T := Finset.add_sum_erase Topt.edgeFinset
                (fun e ↦ Sym2.lift ⟨w, hw⟩ e) hab_mem_T
              rw [Sym2.lift_mk] at hsum_T
              have hle_edge : w ustar vstar ≤ w a b := hmin_cut a ha_in b hb_not
              linarith
            refine ⟨Topt', hTopt'_tree, fun T' hT' ↦ hwt_le.trans (hTopt_min T' hT'), fun p hp ↦ ?_⟩
            rcases List.mem_cons.mp hp with rfl | hps
            · exact Or.inr ⟨rfl, hune⟩
            · refine Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hTopt_sub p hps, fun hEq ↦ ?_⟩)
              obtain ⟨hp1, hp2, _⟩ := hedges_in p hps
              rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hb_not (h2 ▸ hp2)
              · exact hb_not (h1 ▸ hp1)
        -- Apply IH to the updated state.
        apply ih (by omega)
        refine ⟨?_, ?_, ?_, ?_, ?_, hex_opt'⟩
        · rw [Finset.card_insert_of_notMem hvstar_not]; omega
        · simp only [List.length_cons, Finset.card_insert_of_notMem hvstar_not]
          have hpos : 1 ≤ st.inTree.card := by omega
          omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hps
          · exact ⟨Finset.mem_insert_of_mem hustar_in, Finset.mem_insert_self .., hune⟩
          · obtain ⟨h1, h2, h3⟩ := hedges_in p hps
            exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3⟩
        · intro x hx y hy
          have hle_G : graphOfEdgeList st.edges ≤ graphOfEdgeList ((ustar, vstar) :: st.edges) :=
            SimpleGraph.fromEdgeSet_mono fun e ⟨p, hp, hpe⟩ ↦ ⟨p, List.mem_cons_of_mem _ hp, hpe⟩
          have huv_adj : (graphOfEdgeList ((ustar, vstar) :: st.edges)).Adj ustar vstar :=
            ⟨⟨(ustar, vstar), List.mem_cons_self .., rfl⟩, hune⟩
          have hreach_u : ∀ z ∈ insert vstar st.inTree,
              (graphOfEdgeList ((ustar, vstar) :: st.edges)).Reachable ustar z := fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hzs
            · exact huv_adj.reachable
            · exact (hconn_in ustar hustar_in z hzs).map (.ofLE hle_G)
          exact (hreach_u x hx).symm.trans (hreach_u y hy)
        · intro v hv
          dsimp only at hv ⊢
          have hv_ne : v ≠ vstar := fun h ↦ hv (h ▸ Finset.mem_insert_self ..)
          have hv_not : v ∉ st.inTree := fun h ↦ hv (Finset.mem_insert_of_mem h)
          rw [primUpdateBestAux_ret w vstar (List.finRange n) (List.nodup_finRange n) st.best v]
          simp only [List.mem_finRange, ↓reduceIte]
          split_ifs with hlt
          · refine ⟨Finset.mem_insert_self .., fun u hu ↦ ?_⟩
            rcases Finset.mem_insert.mp hu with rfl | hus
            · exact le_rfl
            · exact hlt.le.trans ((hbest v hv_not).2 u hus)
          · refine ⟨Finset.mem_insert_of_mem (hbest v hv_not).1, fun u hu ↦ ?_⟩
            rcases Finset.mem_insert.mp hu with rfl | hus
            · linarith
            · exact (hbest v hv_not).2 u hus
  -- Verify base invariant at `k = n - 1`.
  have hinit : Inv (n - 1) { inTree := {⟨0, hn⟩}, edges := [], best := fun _ ↦ ⟨0, hn⟩ } := by
    refine ⟨by simp; omega, by simp, fun _ h ↦ absurd h List.not_mem_nil, ?_, ?_,
      Topt0, hTopt0_tree, hTopt0_le, fun _ h ↦ absurd h List.not_mem_nil⟩
    · intro u hu v hv
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    · intro v _
      refine ⟨Finset.mem_singleton_self _, fun u hu ↦ ?_⟩
      rw [Finset.mem_singleton.mp hu]
  have hfinal := hstep (n - 1) le_rfl _ hinit
  obtain ⟨hcard, _, _, hconn_in, _, Topt, hTopt_tree, hTopt_min, hTopt_sub⟩ := hfinal
  have hall : (primLoopTimeM w (n - 1)
      { inTree := {⟨0, hn⟩}, edges := [], best := fun _ ↦ ⟨0, hn⟩ }).ret.inTree = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp only [Fintype.card_fin]; omega)
  -- The output graph `T` is connected and a subgraph of the tree `Topt`, hence `T = Topt`!
  set T := (primMSTTimeM hn w).ret
  have hT_eq_graph : T = graphOfEdgeList (primLoopTimeM w (n - 1)
      { inTree := {⟨0, hn⟩}, edges := [], best := fun _ ↦ ⟨0, hn⟩ }).ret.edges := rfl
  have hT_le : T ≤ Topt := by
    intro u v huv
    rw [hT_eq_graph] at huv
    obtain ⟨⟨p, hp, hpe⟩, _⟩ := huv
    have hadj := hTopt_sub p hp
    rcases Sym2.eq_iff.mp hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  have hT_conn : T.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    rw [hT_eq_graph]
    exact hconn_in u (hall ▸ Finset.mem_univ u) v (hall ▸ Finset.mem_univ v)
  have hT_eq : T = Topt := by
    refine le_antisymm hT_le fun u v huv ↦ ?_
    by_contra hnot
    obtain ⟨p, hp⟩ := hT_conn.exists_isPath u v
    let p' : Topt.Walk u v := p.map (.ofLE hT_le)
    have hp' : p'.IsPath :=
      ⟨⟨by rw [SimpleGraph.Walk.edges_map]
           exact hp.edges_nodup.map (fun e1 e2 h ↦ by simpa using h)⟩,
        by rw [SimpleGraph.Walk.support_map]; simpa using hp.support_nodup⟩
    have huniq := hTopt_tree.existsUnique_path u v
    have hEq : p' = SimpleGraph.Walk.cons huv .nil :=
      huniq.unique hp'
        (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne]))
    have hlen1 : p.length = 1 := by
      have := congrArg SimpleGraph.Walk.length hEq
      simpa [p'] using this
    cases p with
    | nil => simp at hlen1
    | cons h1 q =>
      cases q with
      | nil => exact hnot h1
      | cons _ _ => simp at hlen1
  rw [hT_eq]
  exact ⟨hTopt_tree, hTopt_min⟩

end PrimMST

end

end Papers.arxiv_2606_09785
