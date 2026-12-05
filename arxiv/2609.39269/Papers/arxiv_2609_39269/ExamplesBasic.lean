module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.Variants

/-!
# Concrete Examples for SND, Elimination, and Too-Long$^*$ Criteria

This module formalizes three concrete examples from the paper under standard Lean axioms only:

1. **Running example (`fig:snd-illustration`, `fig:dispatch-node-graph-illustration`)**:
   3-node, 3-commodity SND instance showing an unimplementable consolidated solution with an
   explicit too-long path and an implementable split solution with dispatch times `(1, 3, 1)`.
2. **Eliminated but not $\mathcal{T}$-relaxed too-long (`fig:eliminated_but_not_rtl`)**:
   6-node, 3-commodity instance exhibiting a minimal too-long path $W$ that is eliminated by
   $\mathcal{T}$ yet not $\mathcal{T}$-relaxed too-long (disproving the converse of
   `obs:eliminated_if_rtl`).
3. **Shared-arc too-long$^*$ example (`example:sharedarc:routes-2`)**:
   5-node instance realizing `fig:example:sharedarc:routes-2` where both minimal too-long paths
   are $\mathcal{T}$-relaxed too-long$^*$ under a time point in $[2, 6]$, whereas the second
   requires $[4, 6]$ under standard $\mathcal{T}$-relaxed too-long.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

private local instance instDecidableEqConsolidation {V K : Type*}
    [DecidableEq V] [DecidableEq K] : DecidableEq (Consolidation V K) := fun a b =>
  if h : a.src = b.src ∧ a.dst = b.dst ∧ a.commodities = b.commodities then
    isTrue (by rcases a; rcases b; simp_all)
  else
    isFalse (by intro heq; subst heq; exact h ⟨rfl, rfl, rfl⟩)

/-! ### Shared Potential, Decidability, and Walk Helpers -/

section Helpers

private lemma existsUnique_of_filter_card_eq_one {α : Type*}
    (s : Finset α) (P : α → Prop) [DecidablePred P]
    (h : (s.filter P).card = 1) : ∃! c, c ∈ s ∧ P c := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  have hmem : c ∈ s.filter P := by rw [hc]; exact Finset.mem_singleton_self c
  refine ⟨c, Finset.mem_filter.mp hmem, fun c' hc' => ?_⟩
  have hmem' : c' ∈ s.filter P := Finset.mem_filter.mpr hc'
  rw [hc, Finset.mem_singleton] at hmem'
  exact hmem'

private lemma dist_ge_of_potential {V K : Type*} [Fintype V] [Fintype K] [Nonempty K]
    (I : SNDInstance V K) (φ : V → ℤ)
    (hφ : ∀ x y, I.network.Adj x y → φ y - φ x ≤ (I.travelTime x y : ℤ))
    {a b : V} (hab : Nonempty (ArrowWalk I.network.AdjHom a b)) :
    φ b - φ a ≤ (I.dist a b : ℤ) := by
  obtain ⟨p, -, hp⟩ := I.exists_walk_netWalkDuration_eq_dist hab
  rw [← hp]
  clear hab hp
  let : Quiver V := ⟨I.network.AdjHom⟩
  induction p with
  | nil => simp
  | cons q e ih =>
    have hstep := hφ _ _ e.down
    change φ _ - φ a ≤ (I.netWalkDuration (ArrowWalk.cons q e) : ℤ)
    rw [SNDInstance.netWalkDuration_cons]
    have ih' : φ _ - φ a ≤ (I.netWalkDuration q : ℤ) := ih
    omega

private lemma arrowWalk_vertices_length' {α : Type*} {D : Digraph α} {u w : α}
    (W : ArrowWalk D.AdjHom u w) : W.vertices.length = W.length + 1 := by
  let : Quiver α := ⟨D.AdjHom⟩
  induction W with
  | nil => simp
  | cons p e ih =>
    change (ArrowWalk.cons p e).vertices.length = (ArrowWalk.cons p e).length + 1
    rw [ArrowWalk.vertices_cons, List.length_concat, ih]
    rfl

private lemma walkVertex_eq_getElem' {α : Type*} {D : Digraph α} {u w : α}
    (W : ArrowWalk D.AdjHom u w) (i : ℕ) (hi : i ≤ W.length) :
    walkVertex W i hi = W.vertices[i]'(by rw [arrowWalk_vertices_length']; omega) := by
  let s := walkSplit W i hi
  have hcomp : s.pref.comp s.suff = W := s.comp_eq
  have hplen : s.pref.vertices.length = i + 1 := by
    rw [arrowWalk_vertices_length', s.pref_length]
  have hdrop : s.pref.vertices.dropLast.length = i := by
    rw [List.length_dropLast, hplen]; omega
  have hvs : W.vertices = s.pref.vertices.dropLast ++ s.suff.vertices :=
    (congrArg ArrowWalk.vertices hcomp).symm.trans (ArrowWalk.vertices_comp s.pref s.suff)
  have hsuff_len : 0 < s.suff.vertices.length := by
    rw [arrowWalk_vertices_length']; omega
  have hsuff0 : s.suff.vertices[0]'hsuff_len = s.mid := by
    have hhead : s.suff.vertices.head? = some s.mid := by
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hsuff_len] at hhead
    exact Option.some.inj hhead
  have hget : W.vertices[i]'(by rw [arrowWalk_vertices_length']; omega) = s.mid := by
    have hi' : i < (s.pref.vertices.dropLast ++ s.suff.vertices).length := by
      rw [← hvs, arrowWalk_vertices_length']; omega
    have happ := List.length_append (as := s.pref.vertices.dropLast) (bs := s.suff.vertices)
    calc W.vertices[i]'(by rw [arrowWalk_vertices_length']; omega)
        = (s.pref.vertices.dropLast ++ s.suff.vertices)[i]'hi' := by simp only [hvs]
      _ = s.suff.vertices[i - s.pref.vertices.dropLast.length]'(by omega) :=
          List.getElem_append_right (by omega)
      _ = s.suff.vertices[0]'hsuff_len := by congr 1; omega
      _ = s.mid := hsuff0
  rw [walkVertex_def]
  exact hget.symm

end Helpers

/-! ### Example 1: Running Example (`fig:snd-illustration`) -/

section RunningExample

private def ex1Net : Digraph (Fin 3) where
  Adj u w := (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 0)

private def ex1Tau (u w : Fin 3) : ℕ :=
  if u = 2 ∧ w = 0 then 100 else 2

private def ex1Walk01 : ArrowWalk ex1Net.AdjHom 0 1 :=
  (ArrowWalk.nil (Q := ex1Net.AdjHom) 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩

private def ex1Walk12 : ArrowWalk ex1Net.AdjHom 1 2 :=
  (ArrowWalk.nil (Q := ex1Net.AdjHom) 1).cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private def ex1Walk20 : ArrowWalk ex1Net.AdjHom 2 0 :=
  (ArrowWalk.nil (Q := ex1Net.AdjHom) 2).cons ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private def ex1Walk02 : ArrowWalk ex1Net.AdjHom 0 2 := ex1Walk01.comp ex1Walk12

private lemma ex1Walk01_arcs : walkArcPairs ex1Walk01 = [(0, 1)] := by
  simp [ex1Walk01]

private lemma ex1Walk12_arcs : walkArcPairs ex1Walk12 = [(1, 2)] := by
  simp [ex1Walk12]

private lemma ex1Walk02_arcs : walkArcPairs ex1Walk02 = [(0, 1), (1, 2)] := by
  simp [ex1Walk02, walkArcPairs_comp, ex1Walk01_arcs, ex1Walk12_arcs]

private def ex1Orig : Fin 3 → Fin 3 | 0 => 0 | 1 => 0 | 2 => 1
private def ex1Dest : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 2
private def ex1Rel : Fin 3 → ℕ | 0 => 1 | 1 => 0 | 2 => 1
private def ex1Dead : Fin 3 → ℕ | 0 => 3 | 1 => 8 | 2 => 3

/-- Running SND instance from `fig:snd-illustration` (`sections/snd.tex:27-60`).
A high-cost return arc $v_3 \to v_1$ ($\tau = 100$) ensures global reachability without affecting
any shortest-path distance or simple commodity path. -/
def runningExampleInst : SNDInstance (Fin 3) (Fin 3) where
  network := ex1Net
  origin := ex1Orig
  dest := ex1Dest
  origin_ne_dest k := by fin_cases k <;> decide
  release := ex1Rel
  deadline := ex1Dead
  travelTime := ex1Tau
  travelTime_pos u w _ := by simp only [ex1Tau]; split_ifs <;> omega
  demand _ := 1
  flowCost _ _ _ := 0
  vehCap _ _ := 1
  vehCap_pos _ _ _ := Nat.one_pos
  vehCost _ _ := 1
  connected_from_origin k v := by
    fin_cases k <;> fin_cases v
    · exact ⟨ArrowWalk.nil 0⟩
    · exact ⟨ex1Walk01⟩
    · exact ⟨ex1Walk02⟩
    · exact ⟨ArrowWalk.nil 0⟩
    · exact ⟨ex1Walk01⟩
    · exact ⟨ex1Walk02⟩
    · exact ⟨ex1Walk12.comp ex1Walk20⟩
    · exact ⟨ArrowWalk.nil 1⟩
    · exact ⟨ex1Walk12⟩
  connected_to_dest k v := by
    fin_cases k <;> fin_cases v
    · exact ⟨ex1Walk01⟩
    · exact ⟨ArrowWalk.nil 1⟩
    · exact ⟨ex1Walk20.comp ex1Walk01⟩
    · exact ⟨ex1Walk02⟩
    · exact ⟨ex1Walk12⟩
    · exact ⟨ArrowWalk.nil 2⟩
    · exact ⟨ex1Walk02⟩
    · exact ⟨ex1Walk12⟩
    · exact ⟨ArrowWalk.nil 2⟩
  min_release_zero := ⟨1, rfl⟩

private def ex1Path : ∀ k : Fin 3, ArrowWalk runningExampleInst.network.AdjHom
    (runningExampleInst.origin k) (runningExampleInst.dest k)
  | ⟨0, _⟩ => ex1Walk01
  | ⟨1, _⟩ => ex1Walk02
  | ⟨2, _⟩ => ex1Walk12

private lemma ex1Path_isPath (k : Fin 3) : (ex1Path k).IsPath := by
  fin_cases k <;> (rw [ArrowWalk.isPath_def]; decide)

/-- Consolidated (unimplementable) solution of `fig:snd-illustration`:
$c_1 = (v_1 v_2, \{k_1, k_2\})$ and $c_2 = (v_2 v_3, \{k_2, k_3\})$. -/
def runningExampleConsolidatedSol : SNDSolution runningExampleInst where
  path := ex1Path
  path_isPath := ex1Path_isPath
  consolidations := {⟨0, 1, {0, 1}⟩, ⟨1, 2, {1, 2}⟩}
  cons_adj c hc := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> simp [runningExampleInst, ex1Net]
  cons_nonempty c hc := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> simp
  unique_on_path k x y hxy := by
    apply existsUnique_of_filter_card_eq_one
    fin_cases k
    · change (x, y) ∈ walkArcPairs ex1Walk01 at hxy
      rw [ex1Walk01_arcs, List.mem_singleton, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩; decide
    · change (x, y) ∈ walkArcPairs ex1Walk02 at hxy
      rw [ex1Walk02_arcs, List.mem_cons, List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · change (x, y) ∈ walkArcPairs ex1Walk12 at hxy
      rw [ex1Walk12_arcs, List.mem_singleton, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩; decide
  mem_path_of_cons c hc k hk := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> fin_cases k <;> simp at hk
    · change (0, 1) ∈ walkArcPairs ex1Walk01; rw [ex1Walk01_arcs]; simp
    · change (0, 1) ∈ walkArcPairs ex1Walk02; rw [ex1Walk02_arcs]; simp
    · change (1, 2) ∈ walkArcPairs ex1Walk02; rw [ex1Walk02_arcs]; simp
    · change (1, 2) ∈ walkArcPairs ex1Walk12; rw [ex1Walk12_arcs]; simp

/-- The too-long path $(v_1, k_2) \to (v_2, k_2) \to (v_3, k_3)$ in the dispatch-node graph of
`runningExampleConsolidatedSol` (`sections/ddd-algo.tex:73-96`). -/
def runningExampleTooLongWalk :
    ArrowWalk runningExampleConsolidatedSol.dispatchGraph.AdjHom (0, 1) (2, 2) :=
  ((ArrowWalk.nil (Q := runningExampleConsolidatedSol.dispatchGraph.AdjHom) (0, 1)).cons
    (x := (1, 1))
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨0, 1, {0, 1}⟩, by decide⟩⟩).cons
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨1, 2, {1, 2}⟩, by decide⟩⟩

/-- `runningExampleTooLongWalk` is a too-long dispatch walk ($0 + 2 + 2 = 4 > 3$). -/
theorem runningExampleTooLongWalk_isTooLong :
    runningExampleConsolidatedSol.IsDispatchWalk runningExampleTooLongWalk ∧
      runningExampleInst.IsTooLong runningExampleTooLongWalk := by
  refine ⟨?_, ?_⟩
  · rw [SNDSolution.isDispatchWalk_iff, SNDSolution.mem_dispatchVertices_iff]
    change (0 : Fin 3) ∈ ex1Walk02.vertices; decide
  · rw [SNDInstance.isTooLong_iff, runningExampleTooLongWalk, SNDInstance.realArrivalTime_cons,
      SNDInstance.realArrivalTime_cons, SNDInstance.realArrivalTime_nil]
    have hedt : runningExampleInst.edt 1 0 = 0 := by
      simpa [runningExampleInst, ex1Orig, ex1Rel] using runningExampleInst.edt_origin 1
    have hldt : runningExampleInst.ldt 2 2 = 3 := by
      simpa [runningExampleInst, ex1Dest, ex1Dead] using runningExampleInst.ldt_dest 2
    dsimp only
    rw [hedt, hldt]
    simp [runningExampleInst, ex1Tau]

/-- The consolidated solution of `fig:snd-illustration` is not implementable
(`sections/snd.tex:59`). -/
theorem runningExampleConsolidatedSol_not_isImplementable :
    ¬ runningExampleConsolidatedSol.IsImplementable := fun h =>
  h.no_tooLong runningExampleTooLongWalk
    runningExampleTooLongWalk_isTooLong.1 runningExampleTooLongWalk_isTooLong.2

/-- Split (implementable) solution of `fig:snd-illustration`:
$c_1 = (v_1 v_2, \{k_1, k_2\})$, $(v_2 v_3, \{k_2\})$, and $(v_2 v_3, \{k_3\})$
(`sections/snd.tex:60`). -/
def runningExampleSplitSol : SNDSolution runningExampleInst where
  path := ex1Path
  path_isPath := ex1Path_isPath
  consolidations := {⟨0, 1, {0, 1}⟩, ⟨1, 2, {1}⟩, ⟨1, 2, {2}⟩}
  cons_adj c hc := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp [runningExampleInst, ex1Net]
  cons_nonempty c hc := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp
  unique_on_path k x y hxy := by
    apply existsUnique_of_filter_card_eq_one
    fin_cases k
    · change (x, y) ∈ walkArcPairs ex1Walk01 at hxy
      rw [ex1Walk01_arcs, List.mem_singleton, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩; decide
    · change (x, y) ∈ walkArcPairs ex1Walk02 at hxy
      rw [ex1Walk02_arcs, List.mem_cons, List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · change (x, y) ∈ walkArcPairs ex1Walk12 at hxy
      rw [ex1Walk12_arcs, List.mem_singleton, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩; decide
  mem_path_of_cons c hc k hk := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> fin_cases k <;> simp at hk
    · change (0, 1) ∈ walkArcPairs ex1Walk01; rw [ex1Walk01_arcs]; simp
    · change (0, 1) ∈ walkArcPairs ex1Walk02; rw [ex1Walk02_arcs]; simp
    · change (1, 2) ∈ walkArcPairs ex1Walk02; rw [ex1Walk02_arcs]; simp
    · change (1, 2) ∈ walkArcPairs ex1Walk12; rw [ex1Walk12_arcs]; simp

/-- The split solution of `fig:snd-illustration` is implementable with dispatch times
$t(c_1) = 1$, $t(v_2 v_3, \{k_2\}) = 3$, and $t(v_2 v_3, \{k_3\}) = 1$
(`sections/snd.tex:60`). -/
theorem runningExampleSplitSol_isImplementable :
    runningExampleSplitSol.IsImplementableWith
      (fun c => if c.src = 1 ∧ c.dst = 2 ∧ c.commodities = {1} then 3 else 1) ∧
    runningExampleSplitSol.IsImplementable := by
  have hwith : runningExampleSplitSol.IsImplementableWith
      (fun c => if c.src = 1 ∧ c.dst = 2 ∧ c.commodities = {1} then 3 else 1) := by
    rw [SNDSolution.isImplementableWith_def]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc k hk hsrc
      simp only [runningExampleSplitSol, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> fin_cases k <;>
        simp_all [runningExampleInst, ex1Orig, ex1Rel]
    · intro c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
      simp only [runningExampleSplitSol, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;>
        fin_cases k <;> simp_all [runningExampleInst, ex1Tau]
    · intro c hc k hk hdst
      simp only [runningExampleSplitSol, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> fin_cases k <;>
        simp_all [runningExampleInst, ex1Dest, ex1Dead, ex1Tau]
  exact ⟨hwith, (SNDSolution.isImplementable_iff _).mpr ⟨_, hwith⟩⟩

end RunningExample

/-! ### Example 2: Eliminated But Not Relaxed Too-Long (`fig:eliminated_but_not_rtl`) -/

section EliminatedNotRTLExample

private def ex2Net : Digraph (Fin 6) where
  Adj u w :=
    (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 3) ∨
    (u = 3 ∧ w = 4) ∨ (u = 4 ∧ w = 5) ∨ (u = 0 ∧ w = 4) ∨ (u = 2 ∧ w = 5)

private def ex2Tau (u w : Fin 6) : ℕ :=
  if u = 0 ∧ w = 1 then 1
  else if u = 2 ∧ w = 5 then 4
  else 2

private def ex2Rel : Fin 3 → ℕ | 0 => 0 | 1 => 0 | 2 => 2
private def ex2Dead : Fin 3 → ℕ | 0 => 9 | 1 => 12 | 2 => 12
private def ex2Dist0Val : Fin 6 → ℕ | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 5 | 4 => 2 | 5 => 4
private def ex2Dist5Val : Fin 6 → ℕ | 0 => 4 | 1 => 6 | 2 => 4 | 3 => 4 | 4 => 2 | 5 => 0

private lemma ex2Net_lt {u w : Fin 6} (h : ex2Net.Adj u w) : u.val < w.val := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def ex2Edge01 : ex2Net.AdjHom 0 1 := ⟨by simp [ex2Net]⟩
private def ex2Edge12 : ex2Net.AdjHom 1 2 := ⟨by simp [ex2Net]⟩
private def ex2Edge23 : ex2Net.AdjHom 2 3 := ⟨by simp [ex2Net]⟩
private def ex2Edge34 : ex2Net.AdjHom 3 4 := ⟨by simp [ex2Net]⟩
private def ex2Edge45 : ex2Net.AdjHom 4 5 := ⟨by simp [ex2Net]⟩
private def ex2Edge04 : ex2Net.AdjHom 0 4 := ⟨by simp [ex2Net]⟩
private def ex2Edge25 : ex2Net.AdjHom 2 5 := ⟨by simp [ex2Net]⟩

private def ex2Walk01 : ArrowWalk ex2Net.AdjHom 0 1 := (ArrowWalk.nil 0).cons ex2Edge01
private def ex2Walk02 : ArrowWalk ex2Net.AdjHom 0 2 := ex2Walk01.cons ex2Edge12
private def ex2Walk03 : ArrowWalk ex2Net.AdjHom 0 3 := ex2Walk02.cons ex2Edge23
private def ex2Walk04Short : ArrowWalk ex2Net.AdjHom 0 4 := (ArrowWalk.nil 0).cons ex2Edge04
private def ex2Walk05Short : ArrowWalk ex2Net.AdjHom 0 5 := ex2Walk04Short.cons ex2Edge45
private def ex2WalkLong : ArrowWalk ex2Net.AdjHom 0 5 :=
  (ex2Walk03.cons ex2Edge34).cons ex2Edge45
private def ex2WalkK3 : ArrowWalk ex2Net.AdjHom 0 5 := ex2Walk02.cons ex2Edge25

private lemma ex2WalkLong_arcs :
    walkArcPairs ex2WalkLong = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)] := by
  simp [ex2WalkLong, ex2Walk03, ex2Walk02, ex2Walk01]

private lemma ex2WalkK3_arcs : walkArcPairs ex2WalkK3 = [(0, 1), (1, 2), (2, 5)] := by
  simp [ex2WalkK3, ex2Walk02, ex2Walk01]

/-- 6-node, 3-commodity SND instance from `fig:eliminated_but_not_rtl`
(`sections/ddd-algo.tex:271-319`). -/
def elimNotRTLInst : SNDInstance (Fin 6) (Fin 3) where
  network := ex2Net
  origin _ := 0
  dest _ := 5
  origin_ne_dest _ := by decide
  release := ex2Rel
  deadline := ex2Dead
  travelTime := ex2Tau
  travelTime_pos u w _ := by simp only [ex2Tau]; split_ifs <;> omega
  demand _ := 1
  flowCost _ _ _ := 0
  vehCap _ _ := 1
  vehCap_pos _ _ _ := Nat.one_pos
  vehCost _ _ := 1
  connected_from_origin _ v := by
    fin_cases v
    · exact ⟨ArrowWalk.nil 0⟩
    · exact ⟨ex2Walk01⟩
    · exact ⟨ex2Walk02⟩
    · exact ⟨ex2Walk03⟩
    · exact ⟨ex2Walk04Short⟩
    · exact ⟨ex2Walk05Short⟩
  connected_to_dest _ v := by
    fin_cases v
    · exact ⟨ex2Walk05Short⟩
    · exact ⟨((ArrowWalk.nil 1).cons ex2Edge12).cons ex2Edge25⟩
    · exact ⟨(ArrowWalk.nil 2).cons ex2Edge25⟩
    · exact ⟨((ArrowWalk.nil 3).cons ex2Edge34).cons ex2Edge45⟩
    · exact ⟨(ArrowWalk.nil 4).cons ex2Edge45⟩
    · exact ⟨ArrowWalk.nil 5⟩
  min_release_zero := ⟨0, rfl⟩

private lemma elimNotRTLInst_horizon : elimNotRTLInst.horizon = 13 := by
  rw [SNDInstance.horizon_def]; decide

private lemma elimNotRTL_dist0 (v : Fin 6) : elimNotRTLInst.dist 0 v = ex2Dist0Val v := by
  have hlo : (ex2Dist0Val v : ℤ) ≤ (elimNotRTLInst.dist 0 v : ℤ) := by
    have h := dist_ge_of_potential elimNotRTLInst (fun x => (ex2Dist0Val x : ℤ)) (by
      intro x y hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (elimNotRTLInst.connected_from_origin 0 v)
    change (ex2Dist0Val v : ℤ) - (ex2Dist0Val 0 : ℤ) ≤ (elimNotRTLInst.dist 0 v : ℤ) at h
    have h0 : ex2Dist0Val 0 = 0 := rfl
    omega
  have hup : elimNotRTLInst.dist 0 v ≤ ex2Dist0Val v := by
    fin_cases v
    · simp [ex2Dist0Val]
    · simpa [ex2Walk01, elimNotRTLInst, ex2Tau, ex2Dist0Val] using
        elimNotRTLInst.dist_le_netWalkDuration ex2Walk01
    · simpa [ex2Walk02, ex2Walk01, elimNotRTLInst, ex2Tau, ex2Dist0Val] using
        elimNotRTLInst.dist_le_netWalkDuration ex2Walk02
    · simpa [ex2Walk03, ex2Walk02, ex2Walk01, elimNotRTLInst, ex2Tau, ex2Dist0Val] using
        elimNotRTLInst.dist_le_netWalkDuration ex2Walk03
    · simpa [ex2Walk04Short, elimNotRTLInst, ex2Tau, ex2Dist0Val] using
        elimNotRTLInst.dist_le_netWalkDuration ex2Walk04Short
    · simpa [ex2Walk05Short, ex2Walk04Short, elimNotRTLInst, ex2Tau, ex2Dist0Val] using
        elimNotRTLInst.dist_le_netWalkDuration ex2Walk05Short
  omega

private lemma elimNotRTL_dist5 (v : Fin 6) : elimNotRTLInst.dist v 5 = ex2Dist5Val v := by
  have hlo : (ex2Dist5Val v : ℤ) ≤ (elimNotRTLInst.dist v 5 : ℤ) := by
    have h := dist_ge_of_potential elimNotRTLInst (fun x => -(ex2Dist5Val x : ℤ)) (by
      intro x y hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (elimNotRTLInst.connected_to_dest 0 v)
    change -(ex2Dist5Val 5 : ℤ) - -(ex2Dist5Val v : ℤ) ≤ (elimNotRTLInst.dist v 5 : ℤ) at h
    have h5 : ex2Dist5Val 5 = 0 := rfl
    omega
  have hup : elimNotRTLInst.dist v 5 ≤ ex2Dist5Val v := by
    fin_cases v
    · simpa [ex2Walk05Short, ex2Walk04Short, elimNotRTLInst, ex2Tau, ex2Dist5Val] using
        elimNotRTLInst.dist_le_netWalkDuration ex2Walk05Short
    · simpa [elimNotRTLInst, ex2Tau, ex2Dist5Val] using
        elimNotRTLInst.dist_le_netWalkDuration (((ArrowWalk.nil 1).cons ex2Edge12).cons ex2Edge25)
    · simpa [elimNotRTLInst, ex2Tau, ex2Dist5Val] using
        elimNotRTLInst.dist_le_netWalkDuration ((ArrowWalk.nil 2).cons ex2Edge25)
    · simpa [elimNotRTLInst, ex2Tau, ex2Dist5Val] using
        elimNotRTLInst.dist_le_netWalkDuration (((ArrowWalk.nil 3).cons ex2Edge34).cons ex2Edge45)
    · simpa [elimNotRTLInst, ex2Tau, ex2Dist5Val] using
        elimNotRTLInst.dist_le_netWalkDuration ((ArrowWalk.nil 4).cons ex2Edge45)
    · simp [ex2Dist5Val]
  omega

private lemma elimNotRTL_edt (k : Fin 3) (v : Fin 6) :
    elimNotRTLInst.edt k v = ex2Rel k + ex2Dist0Val v := by
  rw [SNDInstance.edt_def]; exact congrArg (ex2Rel k + ·) (elimNotRTL_dist0 v)

private lemma elimNotRTL_ldt (k : Fin 3) (v : Fin 6) :
    elimNotRTLInst.ldt k v = (ex2Dead k : ℤ) - (ex2Dist5Val v : ℤ) := by
  rw [SNDInstance.ldt_def]
  exact congrArg (fun d : ℕ => (ex2Dead k : ℤ) - (d : ℤ)) (elimNotRTL_dist5 v)

private def ex2Path : ∀ k : Fin 3, ArrowWalk elimNotRTLInst.network.AdjHom
    (elimNotRTLInst.origin k) (elimNotRTLInst.dest k)
  | ⟨0, _⟩ => ex2WalkLong
  | ⟨1, _⟩ => ex2WalkLong
  | ⟨2, _⟩ => ex2WalkK3

/-- Solution $S$ of `fig:eliminated_but_not_rtl` (`sections/ddd-algo.tex:302-308`). -/
def elimNotRTLSol : SNDSolution elimNotRTLInst where
  path := ex2Path
  path_isPath k := by fin_cases k <;> (rw [ArrowWalk.isPath_def]; decide)
  consolidations :=
    {⟨0, 1, {0, 2}⟩, ⟨0, 1, {1}⟩, ⟨1, 2, {0, 1}⟩, ⟨1, 2, {2}⟩,
     ⟨2, 3, {0}⟩, ⟨2, 3, {1}⟩, ⟨3, 4, {0}⟩, ⟨3, 4, {1}⟩,
     ⟨4, 5, {0, 1}⟩, ⟨2, 5, {2}⟩}
  cons_adj c hc := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [elimNotRTLInst, ex2Net]
  cons_nonempty c hc := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unique_on_path k x y hxy := by
    apply existsUnique_of_filter_card_eq_one
    fin_cases k
    · change (x, y) ∈ walkArcPairs ex2WalkLong at hxy
      rw [ex2WalkLong_arcs] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · change (x, y) ∈ walkArcPairs ex2WalkLong at hxy
      rw [ex2WalkLong_arcs] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · change (x, y) ∈ walkArcPairs ex2WalkK3 at hxy
      rw [ex2WalkK3_arcs] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  mem_path_of_cons c hc k hk := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases k <;> simp at hk <;>
      first | (change _ ∈ walkArcPairs ex2WalkLong; rw [ex2WalkLong_arcs]; simp)
            | (change _ ∈ walkArcPairs ex2WalkK3; rw [ex2WalkK3_arcs]; simp)

/-- Time discretisation $\mathcal{T}$ for `fig:eliminated_but_not_rtl`: full `[0..13]` except
$5 \notin \mathcal{T}_{v_2 v_3}$ and $6 \notin \mathcal{T}_{v_3 v_4}$
(`sections/ddd-algo.tex:275`). -/
def elimNotRTLDisc : TimeDiscretisation elimNotRTLInst where
  points u w :=
    if u = 2 ∧ w = 3 then (Finset.Iic 13).erase 5
    else if u = 3 ∧ w = 4 then (Finset.Iic 13).erase 6
    else Finset.Iic 13
  zero_mem u w := by split_ifs <;> decide
  horizon_mem u w := by rw [elimNotRTLInst_horizon]; split_ifs <;> decide
  le_horizon u w t ht := by
    rw [elimNotRTLInst_horizon]
    split_ifs at ht
    · exact Finset.mem_Iic.mp (Finset.mem_of_mem_erase ht)
    · exact Finset.mem_Iic.mp (Finset.mem_of_mem_erase ht)
    · exact Finset.mem_Iic.mp ht

/-- The walk $W = (v_0, k_3)(v_1, k_1)(v_2, k_2)(v_3, k_2)(v_4, k_2)(v_5, k_1)$ in
`elimNotRTLSol` (`sections/ddd-algo.tex:310`). -/
def elimNotRTLWalkW :
    ArrowWalk elimNotRTLSol.dispatchGraph.AdjHom (0, 2) (5, 0) :=
  (((((ArrowWalk.nil (Q := elimNotRTLSol.dispatchGraph.AdjHom) (0, 2)).cons (x := (1, 0))
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨0, 1, {0, 2}⟩, by decide⟩⟩).cons
    (x := (2, 1))
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨1, 2, {0, 1}⟩, by decide⟩⟩).cons
    (x := (3, 1))
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨2, 3, {1}⟩, by decide⟩⟩).cons
    (x := (4, 1))
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨3, 4, {1}⟩, by decide⟩⟩).cons
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨4, 5, {0, 1}⟩, by decide⟩⟩

/-- The walk $W' = (v_0, k_3)(v_1, k_1)(v_2, k_1)(v_3, k_1)$ in `elimNotRTLSol`
(`sections/ddd-algo.tex:311`). -/
def elimNotRTLWalkW' :
    ArrowWalk elimNotRTLSol.dispatchGraph.AdjHom (0, 2) (3, 0) :=
  (((ArrowWalk.nil (Q := elimNotRTLSol.dispatchGraph.AdjHom) (0, 2)).cons (x := (1, 0))
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨0, 1, {0, 2}⟩, by decide⟩⟩).cons
    (x := (2, 0))
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨1, 2, {0, 1}⟩, by decide⟩⟩).cons
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨2, 3, {0}⟩, by decide⟩⟩

private lemma elimNotRTLWalkW_length : elimNotRTLWalkW.length = 5 := rfl

private lemma elimNotRTLWalkW_vertices :
    elimNotRTLWalkW.vertices = [(0, 2), (1, 0), (2, 1), (3, 1), (4, 1), (5, 0)] := rfl

private lemma elimNotRTLWalkW'_vertices :
    elimNotRTLWalkW'.vertices = [(0, 2), (1, 0), (2, 0), (3, 0)] := rfl

private lemma elimNotRTLWalkW_walkVertex (i : ℕ) (hi : i ≤ elimNotRTLWalkW.length) :
    walkVertex elimNotRTLWalkW i hi =
      ([(0, 2), (1, 0), (2, 1), (3, 1), (4, 1), (5, 0)] : List (Fin 6 × Fin 3))[i]'(by
        have hi5 : i ≤ 5 := by rw [elimNotRTLWalkW_length] at hi; exact hi
        simp; omega) := by
  rw [walkVertex_eq_getElem' elimNotRTLWalkW i hi]
  simp only [elimNotRTLWalkW_vertices]

private lemma elimNotRTLWalkW_walkRealTime (i : ℕ) (hi : i ≤ elimNotRTLWalkW.length) :
    elimNotRTLInst.walkRealTime elimNotRTLWalkW i hi =
      ([2, 3, 5, 7, 9, 11] : List ℕ)[i]'(by
        have hi5 : i ≤ 5 := by rw [elimNotRTLWalkW_length] at hi; exact hi
        simp; omega) := by
  induction i with
  | zero => rw [SNDInstance.walkRealTime_zero, elimNotRTL_edt]; rfl
  | succ k ih =>
    have hk : k < elimNotRTLWalkW.length := Nat.lt_of_succ_le hi
    have hk5 : k < 5 := by rw [elimNotRTLWalkW_length] at hk; exact hk
    rw [elimNotRTLInst.walkRealTime_succ elimNotRTLWalkW k hk, ih hk.le,
      elimNotRTLWalkW_walkVertex k hk.le, elimNotRTLWalkW_walkVertex (k + 1) hi]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> rfl

/-- $W$ is a minimal too-long path in `elimNotRTLSol` (`sections/ddd-algo.tex:274`). -/
theorem elimNotRTLWalkW_isMinimalTooLong :
    elimNotRTLSol.IsMinimalTooLong elimNotRTLWalkW := by
  have hdisp : elimNotRTLSol.IsDispatchWalk elimNotRTLWalkW := by
    rw [SNDSolution.isDispatchWalk_iff, SNDSolution.mem_dispatchVertices_iff]
    change (0 : Fin 6) ∈ ex2WalkK3.vertices; decide
  rw [isMinimalTooLong_iff_lateness_slackConsumption hdisp]
  have hlat5 : elimNotRTLInst.lateness
      (elimNotRTLInst.walkTimedNode elimNotRTLWalkW elimNotRTLWalkW.length le_rfl) = 2 := by
    rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply,
      elimNotRTLWalkW_walkVertex elimNotRTLWalkW.length le_rfl,
      elimNotRTLWalkW_walkRealTime elimNotRTLWalkW.length le_rfl, elimNotRTL_ldt]
    simp only [elimNotRTLWalkW_length, List.getElem_cons_zero, List.getElem_cons_succ,
      ex2Dead, ex2Dist5Val]
    omega
  refine ⟨?_, by rw [hlat5]; omega, ?_⟩
  · intro i hi
    have hi5 : i < 5 := by rw [elimNotRTLWalkW_length] at hi; exact hi
    rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply,
      elimNotRTLWalkW_walkVertex i hi.le, elimNotRTLWalkW_walkRealTime i hi.le, elimNotRTL_ldt]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ex2Dead, ex2Dist5Val]; omega)
  · intro i hi0 hi
    have hi5 : i ≤ 5 := by rw [elimNotRTLWalkW_length] at hi; exact hi
    rw [hlat5, SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply,
      elimNotRTLWalkW_walkVertex i hi, elimNotRTLWalkW_walkRealTime i hi, elimNotRTL_edt]
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ex2Rel, ex2Dist0Val]; omega)

private lemma elimNotRTLDisc_roundDown_full (u w : Fin 6) (h23 : ¬ (u = 2 ∧ w = 3))
    (h34 : ¬ (u = 3 ∧ w = 4)) (t : ℕ) (ht : t ≤ 13) :
    elimNotRTLDisc.roundDown u w t = t := by
  apply TimeDiscretisation.roundDown_eq_self
  change t ∈ (if u = 2 ∧ w = 3 then (Finset.Iic 13).erase 5
    else if u = 3 ∧ w = 4 then (Finset.Iic 13).erase 6
    else Finset.Iic 13)
  simp only [h23, h34, ↓reduceIte, Finset.mem_Iic]
  exact ht

private lemma elimNotRTLDisc_roundDown_23_5 : elimNotRTLDisc.roundDown 2 3 5 = 4 := by
  refine le_antisymm ?_ (elimNotRTLDisc.le_roundDown (by decide) (by omega))
  have hmem := elimNotRTLDisc.roundDown_mem 2 3 5
  have hle := elimNotRTLDisc.roundDown_le 2 3 5
  change elimNotRTLDisc.roundDown 2 3 5 ∈ (Finset.Iic 13).erase 5 at hmem
  have hne : elimNotRTLDisc.roundDown 2 3 5 ≠ 5 := (Finset.mem_erase.mp hmem).1
  omega

private lemma elimNotRTLDisc_roundDown_34_6 : elimNotRTLDisc.roundDown 3 4 6 = 5 := by
  refine le_antisymm ?_ (elimNotRTLDisc.le_roundDown (by decide) (by omega))
  have hmem := elimNotRTLDisc.roundDown_mem 3 4 6
  have hle := elimNotRTLDisc.roundDown_le 3 4 6
  change elimNotRTLDisc.roundDown 3 4 6 ∈ (Finset.Iic 13).erase 6 at hmem
  have hne : elimNotRTLDisc.roundDown 3 4 6 ≠ 6 := (Finset.mem_erase.mp hmem).1
  omega

/-- $W$ is **not** $\mathcal{T}$-relaxed too-long ($\pi_W(5) = 9 \not> 9$)
(`sections/ddd-algo.tex:276`). -/
theorem elimNotRTLWalkW_not_isRelaxedTooLong :
    ¬ elimNotRTLInst.IsRelaxedTooLong elimNotRTLDisc elimNotRTLWalkW := by
  rw [SNDInstance.isRelaxedTooLong_iff, elimNotRTLWalkW]
  simp only [SNDInstance.relaxedArrivalTime_cons, SNDInstance.relaxedArrivalTime_nil]
  have hedt : elimNotRTLInst.edt 2 0 = 2 := by rw [elimNotRTL_edt]; rfl
  have hldt : elimNotRTLInst.ldt 0 5 = 9 := by rw [elimNotRTL_ldt]; rfl
  have hr01 : elimNotRTLDisc.roundDown 0 1 2 = 2 :=
    elimNotRTLDisc_roundDown_full 0 1 (by decide) (by decide) 2 (by omega)
  have hr12 : elimNotRTLDisc.roundDown 1 2 3 = 3 :=
    elimNotRTLDisc_roundDown_full 1 2 (by decide) (by decide) 3 (by omega)
  have hr45 : elimNotRTLDisc.roundDown 4 5 7 = 7 :=
    elimNotRTLDisc_roundDown_full 4 5 (by decide) (by decide) 7 (by omega)
  rw [hedt, hldt, hr01, show elimNotRTLInst.travelTime 0 1 = 1 from rfl,
    show 2 + 1 = 3 from rfl, hr12, show elimNotRTLInst.travelTime 1 2 = 2 from rfl,
    show 3 + 2 = 5 from rfl, elimNotRTLDisc_roundDown_23_5,
    show elimNotRTLInst.travelTime 2 3 = 2 from rfl, show 4 + 2 = 6 from rfl,
    elimNotRTLDisc_roundDown_34_6, show elimNotRTLInst.travelTime 3 4 = 2 from rfl,
    show 5 + 2 = 7 from rfl, hr45, show elimNotRTLInst.travelTime 4 5 = 2 from rfl]
  omega

/-- $W'$ **is** $\mathcal{T}$-relaxed too-long ($\pi_{W'}(3) = 6 > 5 = \overline{t}_{k_1}(v_3)$)
(`sections/ddd-algo.tex:279`). -/
theorem elimNotRTLWalkW'_isRelaxedTooLong :
    elimNotRTLInst.IsRelaxedTooLong elimNotRTLDisc elimNotRTLWalkW' := by
  rw [SNDInstance.isRelaxedTooLong_iff, elimNotRTLWalkW']
  simp only [SNDInstance.relaxedArrivalTime_cons, SNDInstance.relaxedArrivalTime_nil]
  have hedt : elimNotRTLInst.edt 2 0 = 2 := by rw [elimNotRTL_edt]; rfl
  have hldt : elimNotRTLInst.ldt 0 3 = 5 := by rw [elimNotRTL_ldt]; rfl
  have hr01 : elimNotRTLDisc.roundDown 0 1 2 = 2 :=
    elimNotRTLDisc_roundDown_full 0 1 (by decide) (by decide) 2 (by omega)
  have hr12 : elimNotRTLDisc.roundDown 1 2 3 = 3 :=
    elimNotRTLDisc_roundDown_full 1 2 (by decide) (by decide) 3 (by omega)
  rw [hedt, hldt, hr01, show elimNotRTLInst.travelTime 0 1 = 1 from rfl,
    show 2 + 1 = 3 from rfl, hr12, show elimNotRTLInst.travelTime 1 2 = 2 from rfl,
    show 3 + 2 = 5 from rfl, elimNotRTLDisc_roundDown_23_5,
    show elimNotRTLInst.travelTime 2 3 = 2 from rfl]
  omega

private lemma ex2Walk_mem_le {a b x : Fin 6} (p : ArrowWalk ex2Net.AdjHom a b)
    (hx : x ∈ p.vertices) : a.val ≤ x.val ∧ x.val ≤ b.val := by
  let : Quiver (Fin 6) := ⟨ex2Net.AdjHom⟩
  induction p generalizing x with
  | nil =>
    change x ∈ (ArrowWalk.nil (Q := ex2Net.AdjHom) a).vertices at hx
    simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hx
    subst hx; exact ⟨le_rfl, le_rfl⟩
  | cons q e ih =>
    have hyz := ex2Net_lt e.down
    change x ∈ (ArrowWalk.cons q e).vertices at hx
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨h1, h2⟩ := ih hx; exact ⟨h1, by omega⟩
    · have ha : a ∈ ArrowWalk.vertices (Q := ex2Net.AdjHom) q := by
        rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self
      obtain ⟨_, h2⟩ := ih ha; exact ⟨by omega, le_rfl⟩

private lemma ex2Walk_no_4_of_25 {p : ArrowWalk ex2Net.AdjHom 0 5}
    (h25 : (2, 5) ∈ walkArcPairs p) : (4 : Fin 6) ∉ p.vertices := by
  let : Quiver (Fin 6) := ⟨ex2Net.AdjHom⟩
  have hsplit : ∀ {b : Fin 6} (q : ArrowWalk ex2Net.AdjHom 0 b),
      (2, 5) ∈ walkArcPairs q → b = 5 ∧ (4 : Fin 6) ∉ q.vertices := by
    intro b q
    induction q with
    | nil => simp
    | cons r e ih =>
      intro hmem
      change (2, 5) ∈ walkArcPairs (ArrowWalk.cons r e) at hmem
      rw [walkArcPairs_cons, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · obtain ⟨hy5, _⟩ := ih hmem
        have hlt := ex2Net_lt e.down; subst hy5; omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
        refine ⟨rfl, fun h4 => ?_⟩
        change (4 : Fin 6) ∈ (ArrowWalk.cons r e).vertices at h4
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at h4
        rcases h4 with h4 | h4
        · have hle := (ex2Walk_mem_le r h4).2; omega
        · exact absurd h4 (by decide)
  exact (hsplit p h25).2

private lemma ex2Walk_has_23_of_12_and_45 (p : ArrowWalk ex2Net.AdjHom 0 5)
    (h12 : (1, 2) ∈ walkArcPairs p) (h45 : (4, 5) ∈ walkArcPairs p) :
    (2, 3) ∈ walkArcPairs p := by
  have h2mem : (2 : Fin 6) ∈ p.vertices := (mem_vertices_of_mem_walkArcPairs h12).2
  have h4mem : (4 : Fin 6) ∈ p.vertices := (mem_vertices_of_mem_walkArcPairs h45).1
  have hex_out : ∀ {b : Fin 6} (q : ArrowWalk ex2Net.AdjHom 0 b),
      (2 : Fin 6) ∈ q.vertices → b ≠ 2 → ∃ y : Fin 6, (2, y) ∈ walkArcPairs q := by
    intro b q
    let : Quiver (Fin 6) := ⟨ex2Net.AdjHom⟩
    induction q with
    | nil =>
      intro h2 _
      change (2 : Fin 6) ∈ (ArrowWalk.nil (Q := ex2Net.AdjHom) 0).vertices at h2; simp at h2
    | cons r e ih =>
      rename_i y z
      intro h2 hne
      change (2 : Fin 6) ∈ (ArrowWalk.cons r e).vertices at h2
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at h2
      rcases h2 with h2 | h2
      · by_cases hy2 : y = 2
        · subst hy2
          exact ⟨z, by
            change (2, z) ∈ walkArcPairs (ArrowWalk.cons r e)
            rw [walkArcPairs_cons, List.mem_append, List.mem_singleton]; exact Or.inr rfl⟩
        · obtain ⟨w, hw⟩ := ih h2 hy2
          exact ⟨w, by
            change (2, w) ∈ walkArcPairs (ArrowWalk.cons r e)
            rw [walkArcPairs_cons, List.mem_append]; exact Or.inl hw⟩
      · exact absurd h2.symm hne
  obtain ⟨y, hy⟩ := hex_out p h2mem (by decide)
  have hadj : ex2Net.Adj 2 y := adj_of_mem_walkArcPairs hy
  rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact hy
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h4mem (ex2Walk_no_4_of_25 hy)

/-- $W$ **is eliminated** by $\mathcal{T}$, disproving the converse of `obs:eliminated_if_rtl`
even for minimal too-long paths (`sections/ddd-algo.tex:271-280`). -/
theorem elimNotRTLWalkW_isEliminated :
    elimNotRTLInst.IsEliminated elimNotRTLDisc elimNotRTLWalkW.vertices := by
  have hW'elim := elimNotRTLInst.isEliminated_of_isRelaxedTooLong elimNotRTLWalkW'_isRelaxedTooLong
  rw [SNDInstance.isEliminated_iff] at hW'elim ⊢
  intro S' hrep hApp
  rw [SNDInstance.appearsIn_iff, elimNotRTLWalkW_vertices] at hApp
  obtain ⟨-, -, hchain⟩ := hApp
  have h01 : S'.dispatchGraph.Adj (0, 2) (1, 0) := by
    simp only [List.isChain_cons_cons] at hchain; exact hchain.1
  have h12 : S'.dispatchGraph.Adj (1, 0) (2, 1) := by
    simp only [List.isChain_cons_cons] at hchain; exact hchain.2.1
  have h45 : S'.dispatchGraph.Adj (4, 1) (5, 0) := by
    simp only [List.isChain_cons_cons] at hchain; exact hchain.2.2.2.2.1
  obtain ⟨c₁₂, hc₁₂, hsrc₁₂, hdst₁₂, hk0₁₂, -⟩ :=
    (SNDSolution.dispatchGraph_adj_iff S' (1, 0) (2, 1)).mp h12
  obtain ⟨c₄₅, hc₄₅, hsrc₄₅, hdst₄₅, -, hk0₄₅⟩ :=
    (SNDSolution.dispatchGraph_adj_iff S' (4, 1) (5, 0)).mp h45
  have hp12 : (1, 2) ∈ walkArcPairs (S'.path 0) := by
    have hp := S'.mem_path_of_cons c₁₂ hc₁₂ 0 hk0₁₂; rwa [hsrc₁₂, hdst₁₂] at hp
  have hp45 : (4, 5) ∈ walkArcPairs (S'.path 0) := by
    have hp := S'.mem_path_of_cons c₄₅ hc₄₅ 0 hk0₄₅; rwa [hsrc₄₅, hdst₄₅] at hp
  have hp23 : (2, 3) ∈ walkArcPairs (S'.path 0) := ex2Walk_has_23_of_12_and_45 (S'.path 0) hp12 hp45
  have h12_k0 : S'.dispatchGraph.Adj (1, 0) (2, 0) :=
    (SNDSolution.dispatchGraph_adj_iff S' (1, 0) (2, 0)).mpr
      ⟨c₁₂, hc₁₂, hsrc₁₂, hdst₁₂, hk0₁₂, hk0₁₂⟩
  obtain ⟨hc₂₃, hsrc₂₃, hdst₂₃, hk0₂₃⟩ := S'.consolidationOf_spec 0 2 3 hp23
  have h23_k0 : S'.dispatchGraph.Adj (2, 0) (3, 0) :=
    (SNDSolution.dispatchGraph_adj_iff S' (2, 0) (3, 0)).mpr
      ⟨S'.consolidationOf 0 2 3 hp23, hc₂₃, hsrc₂₃, hdst₂₃, hk0₂₃, hk0₂₃⟩
  apply hW'elim S' hrep
  rw [SNDInstance.appearsIn_iff, elimNotRTLWalkW'_vertices]
  refine ⟨by decide, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact S'.dispatchGraph_adj_mem_left h01
    · exact S'.dispatchGraph_adj_mem_right h01
    · exact S'.dispatchGraph_adj_mem_right h12_k0
    · exact S'.dispatchGraph_adj_mem_right h23_k0
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h01, h12_k0, h23_k0⟩

end EliminatedNotRTLExample

/-! ### Example 3: Shared-Arc Too-Long$^*$ Example (`example:sharedarc:routes-2`) -/

section SharedArcStarExample

private def ex4Net : Digraph (Fin 5) where
  Adj u w :=
    (u = 0 ∧ w = 1) ∨ (u = 0 ∧ w = 2) ∨ (u = 0 ∧ w = 3) ∨
    (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 3) ∨
    (u = 1 ∧ w = 4) ∨ (u = 2 ∧ w = 4) ∨ (u = 3 ∧ w = 4)

private def ex4Tau (u w : Fin 5) : ℕ :=
  if (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 3) then 5
  else if u = 3 ∧ w = 4 then 4
  else 1

private def ex4Dist0Val : Fin 5 → ℕ | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2
private def ex4Dist4Val : Fin 5 → ℕ | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 4 | 4 => 0

private def ex4Edge01 : ex4Net.AdjHom 0 1 := ⟨by simp [ex4Net]⟩
private def ex4Edge02 : ex4Net.AdjHom 0 2 := ⟨by simp [ex4Net]⟩
private def ex4Edge03 : ex4Net.AdjHom 0 3 := ⟨by simp [ex4Net]⟩
private def ex4Edge12 : ex4Net.AdjHom 1 2 := ⟨by simp [ex4Net]⟩
private def ex4Edge23 : ex4Net.AdjHom 2 3 := ⟨by simp [ex4Net]⟩
private def ex4Edge14 : ex4Net.AdjHom 1 4 := ⟨by simp [ex4Net]⟩
private def ex4Edge24 : ex4Net.AdjHom 2 4 := ⟨by simp [ex4Net]⟩
private def ex4Edge34 : ex4Net.AdjHom 3 4 := ⟨by simp [ex4Net]⟩

private def ex4PathK1 : ArrowWalk ex4Net.AdjHom 0 4 :=
  ((((ArrowWalk.nil 0).cons ex4Edge01).cons ex4Edge12).cons ex4Edge23).cons ex4Edge34

private def ex4PathK2 : ArrowWalk ex4Net.AdjHom 0 4 :=
  (((ArrowWalk.nil 0).cons ex4Edge02).cons ex4Edge23).cons ex4Edge34

private lemma ex4PathK1_arcs : walkArcPairs ex4PathK1 = [(0, 1), (1, 2), (2, 3), (3, 4)] := by
  simp [ex4PathK1]

private lemma ex4PathK2_arcs : walkArcPairs ex4PathK2 = [(0, 2), (2, 3), (3, 4)] := by
  simp [ex4PathK2]

/-- 5-node SND instance realizing the partial solution in `fig:example:sharedarc:routes-2`
(`sections/variants.tex:25-45`), with $\underline{t}_{k_1}(v_1) = 1$,
$\overline{t}_{k_1}(v_3) = 6$, and $\overline{t}_{k_2}(v_3) = 8$. -/
def sharedArcInst : SNDInstance (Fin 5) Bool where
  network := ex4Net
  origin _ := 0
  dest _ := 4
  origin_ne_dest _ := by decide
  release _ := 0
  deadline k := if k then 12 else 10
  travelTime := ex4Tau
  travelTime_pos u w _ := by simp only [ex4Tau]; split_ifs <;> omega
  demand _ := 1
  flowCost _ _ _ := 0
  vehCap _ _ := 1
  vehCap_pos _ _ _ := Nat.one_pos
  vehCost _ _ := 1
  connected_from_origin _ v := by
    fin_cases v
    · exact ⟨ArrowWalk.nil 0⟩
    · exact ⟨(ArrowWalk.nil 0).cons ex4Edge01⟩
    · exact ⟨(ArrowWalk.nil 0).cons ex4Edge02⟩
    · exact ⟨(ArrowWalk.nil 0).cons ex4Edge03⟩
    · exact ⟨((ArrowWalk.nil 0).cons ex4Edge01).cons ex4Edge14⟩
  connected_to_dest _ v := by
    fin_cases v
    · exact ⟨((ArrowWalk.nil 0).cons ex4Edge01).cons ex4Edge14⟩
    · exact ⟨(ArrowWalk.nil 1).cons ex4Edge14⟩
    · exact ⟨(ArrowWalk.nil 2).cons ex4Edge24⟩
    · exact ⟨(ArrowWalk.nil 3).cons ex4Edge34⟩
    · exact ⟨ArrowWalk.nil 4⟩
  min_release_zero := ⟨false, rfl⟩

private lemma sharedArcInst_horizon : sharedArcInst.horizon = 13 := by
  rw [SNDInstance.horizon_def]; decide

private lemma sharedArc_dist0 (v : Fin 5) : sharedArcInst.dist 0 v = ex4Dist0Val v := by
  have hlo : (ex4Dist0Val v : ℤ) ≤ (sharedArcInst.dist 0 v : ℤ) := by
    have h := dist_ge_of_potential sharedArcInst (fun x => (ex4Dist0Val x : ℤ)) (by
      intro x y hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (sharedArcInst.connected_from_origin false v)
    change (ex4Dist0Val v : ℤ) - (ex4Dist0Val 0 : ℤ) ≤ (sharedArcInst.dist 0 v : ℤ) at h
    have h0 : ex4Dist0Val 0 = 0 := rfl; omega
  have hup : sharedArcInst.dist 0 v ≤ ex4Dist0Val v := by
    fin_cases v
    · simp [ex4Dist0Val]
    · simpa [sharedArcInst, ex4Tau, ex4Dist0Val] using
        sharedArcInst.dist_le_netWalkDuration ((ArrowWalk.nil 0).cons ex4Edge01)
    · simpa [sharedArcInst, ex4Tau, ex4Dist0Val] using
        sharedArcInst.dist_le_netWalkDuration ((ArrowWalk.nil 0).cons ex4Edge02)
    · simpa [sharedArcInst, ex4Tau, ex4Dist0Val] using
        sharedArcInst.dist_le_netWalkDuration ((ArrowWalk.nil 0).cons ex4Edge03)
    · simpa [sharedArcInst, ex4Tau, ex4Dist0Val] using
        sharedArcInst.dist_le_netWalkDuration (((ArrowWalk.nil 0).cons ex4Edge01).cons ex4Edge14)
  omega

private lemma sharedArc_dist4 (v : Fin 5) : sharedArcInst.dist v 4 = ex4Dist4Val v := by
  have hlo : (ex4Dist4Val v : ℤ) ≤ (sharedArcInst.dist v 4 : ℤ) := by
    have h := dist_ge_of_potential sharedArcInst (fun x => -(ex4Dist4Val x : ℤ)) (by
      intro x y hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (sharedArcInst.connected_to_dest false v)
    change -(ex4Dist4Val 4 : ℤ) - -(ex4Dist4Val v : ℤ) ≤ (sharedArcInst.dist v 4 : ℤ) at h
    have h4 : ex4Dist4Val 4 = 0 := rfl; omega
  have hup : sharedArcInst.dist v 4 ≤ ex4Dist4Val v := by
    fin_cases v
    · simpa [sharedArcInst, ex4Tau, ex4Dist4Val] using
        sharedArcInst.dist_le_netWalkDuration (((ArrowWalk.nil 0).cons ex4Edge01).cons ex4Edge14)
    · simpa [sharedArcInst, ex4Tau, ex4Dist4Val] using
        sharedArcInst.dist_le_netWalkDuration ((ArrowWalk.nil 1).cons ex4Edge14)
    · simpa [sharedArcInst, ex4Tau, ex4Dist4Val] using
        sharedArcInst.dist_le_netWalkDuration ((ArrowWalk.nil 2).cons ex4Edge24)
    · simpa [sharedArcInst, ex4Tau, ex4Dist4Val] using
        sharedArcInst.dist_le_netWalkDuration ((ArrowWalk.nil 3).cons ex4Edge34)
    · simp [ex4Dist4Val]
  omega

private lemma sharedArc_edt (k : Bool) (v : Fin 5) : sharedArcInst.edt k v = ex4Dist0Val v := by
  rw [SNDInstance.edt_def]
  change 0 + sharedArcInst.dist 0 v = _
  rw [Nat.zero_add, sharedArc_dist0]

private lemma sharedArc_ldt (k : Bool) (v : Fin 5) :
    sharedArcInst.ldt k v = ((if k then 12 else 10 : ℕ) : ℤ) - (ex4Dist4Val v : ℤ) := by
  rw [SNDInstance.ldt_def]
  exact congrArg (fun d : ℕ => ((if k then 12 else 10 : ℕ) : ℤ) - (d : ℤ)) (sharedArc_dist4 v)

private def ex4Path : ∀ k : Bool, ArrowWalk sharedArcInst.network.AdjHom
    (sharedArcInst.origin k) (sharedArcInst.dest k)
  | false => ex4PathK1
  | true => ex4PathK2

/-- Solution realizing `fig:example:sharedarc:routes-2`, consolidating $\{k_1\}$ on $v_1 v_2$
and $\{k_1, k_2\}$ on $v_2 v_3$. -/
def sharedArcSol : SNDSolution sharedArcInst where
  path := ex4Path
  path_isPath k := by cases k <;> (rw [ArrowWalk.isPath_def]; decide)
  consolidations :=
    {⟨0, 1, {false}⟩, ⟨0, 2, {true}⟩, ⟨1, 2, {false}⟩,
     ⟨2, 3, {false, true}⟩, ⟨3, 4, {false}⟩, ⟨3, 4, {true}⟩}
  cons_adj c hc := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sharedArcInst, ex4Net]
  cons_nonempty c hc := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unique_on_path k x y hxy := by
    apply existsUnique_of_filter_card_eq_one
    cases k
    · change (x, y) ∈ walkArcPairs ex4PathK1 at hxy
      rw [ex4PathK1_arcs] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · change (x, y) ∈ walkArcPairs ex4PathK2 at hxy
      rw [ex4PathK2_arcs] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  mem_path_of_cons c hc k hk := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> cases k <;> simp at hk <;>
      first | (change _ ∈ walkArcPairs ex4PathK1; rw [ex4PathK1_arcs]; simp)
            | (change _ ∈ walkArcPairs ex4PathK2; rw [ex4PathK2_arcs]; simp)

/-- Path $W_1 = (v_1, k_1)(v_2, k_1)(v_3, k_1)$ (`sections/variants.tex:28`). -/
def sharedArcWalk1 : ArrowWalk sharedArcSol.dispatchGraph.AdjHom (1, false) (3, false) :=
  ((ArrowWalk.nil (Q := sharedArcSol.dispatchGraph.AdjHom) (1, false)).cons (x := (2, false))
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨1, 2, {false}⟩, by decide⟩⟩).cons
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨2, 3, {false, true}⟩, by decide⟩⟩

/-- Path $W_2 = (v_1, k_1)(v_2, k_1)(v_3, k_2)$ (`sections/variants.tex:28`). -/
def sharedArcWalk2 : ArrowWalk sharedArcSol.dispatchGraph.AdjHom (1, false) (3, true) :=
  ((ArrowWalk.nil (Q := sharedArcSol.dispatchGraph.AdjHom) (1, false)).cons (x := (2, false))
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨1, 2, {false}⟩, by decide⟩⟩).cons
    ⟨(SNDSolution.dispatchGraph_adj_iff _ _ _).mpr ⟨⟨2, 3, {false, true}⟩, by decide⟩⟩

private lemma sharedArcWalk1_length : sharedArcWalk1.length = 2 := rfl
private lemma sharedArcWalk2_length : sharedArcWalk2.length = 2 := rfl

private lemma sharedArcWalk1_walkVertex (i : ℕ) (hi : i ≤ sharedArcWalk1.length) :
    walkVertex sharedArcWalk1 i hi =
      ([(1, false), (2, false), (3, false)] : List (Fin 5 × Bool))[i]'(by
        have hi2 : i ≤ 2 := by rw [sharedArcWalk1_length] at hi; exact hi
        simp; omega) := by
  rw [walkVertex_eq_getElem' sharedArcWalk1 i hi]; rfl

private lemma sharedArcWalk2_walkVertex (i : ℕ) (hi : i ≤ sharedArcWalk2.length) :
    walkVertex sharedArcWalk2 i hi =
      ([(1, false), (2, false), (3, true)] : List (Fin 5 × Bool))[i]'(by
        have hi2 : i ≤ 2 := by rw [sharedArcWalk2_length] at hi; exact hi
        simp; omega) := by
  rw [walkVertex_eq_getElem' sharedArcWalk2 i hi]; rfl

private lemma sharedArcWalk1_walkRealTime (i : ℕ) (hi : i ≤ sharedArcWalk1.length) :
    sharedArcInst.walkRealTime sharedArcWalk1 i hi =
      ([1, 6, 11] : List ℕ)[i]'(by
        have hi2 : i ≤ 2 := by rw [sharedArcWalk1_length] at hi; exact hi
        simp; omega) := by
  induction i with
  | zero => rw [SNDInstance.walkRealTime_zero, sharedArc_edt]; rfl
  | succ k ih =>
    have hk : k < sharedArcWalk1.length := Nat.lt_of_succ_le hi
    have hk2 : k < 2 := by rw [sharedArcWalk1_length] at hk; exact hk
    rw [sharedArcInst.walkRealTime_succ sharedArcWalk1 k hk, ih hk.le,
      sharedArcWalk1_walkVertex k hk.le, sharedArcWalk1_walkVertex (k + 1) hi]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl

private lemma sharedArcWalk2_walkRealTime (i : ℕ) (hi : i ≤ sharedArcWalk2.length) :
    sharedArcInst.walkRealTime sharedArcWalk2 i hi =
      ([1, 6, 11] : List ℕ)[i]'(by
        have hi2 : i ≤ 2 := by rw [sharedArcWalk2_length] at hi; exact hi
        simp; omega) := by
  induction i with
  | zero => rw [SNDInstance.walkRealTime_zero, sharedArc_edt]; rfl
  | succ k ih =>
    have hk : k < sharedArcWalk2.length := Nat.lt_of_succ_le hi
    have hk2 : k < 2 := by rw [sharedArcWalk2_length] at hk; exact hk
    rw [sharedArcInst.walkRealTime_succ sharedArcWalk2 k hk, ih hk.le,
      sharedArcWalk2_walkVertex k hk.le, sharedArcWalk2_walkVertex (k + 1) hi]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl

/-- Both $W_1$ and $W_2$ are minimal too-long paths (`sections/variants.tex:28`). -/
theorem sharedArcWalks_isMinimalTooLong :
    sharedArcSol.IsMinimalTooLong sharedArcWalk1 ∧
      sharedArcSol.IsMinimalTooLong sharedArcWalk2 := by
  have hdisp : (1, false) ∈ sharedArcSol.dispatchVertices := by
    rw [SNDSolution.mem_dispatchVertices_iff]
    change (1 : Fin 5) ∈ ex4PathK1.vertices; decide
  constructor
  · rw [isMinimalTooLong_iff_lateness_slackConsumption
      ((SNDSolution.isDispatchWalk_iff _ _).mpr hdisp)]
    have hlat2 : sharedArcInst.lateness
        (sharedArcInst.walkTimedNode sharedArcWalk1 sharedArcWalk1.length le_rfl) = 5 := by
      rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply,
        sharedArcWalk1_walkVertex sharedArcWalk1.length le_rfl,
        sharedArcWalk1_walkRealTime sharedArcWalk1.length le_rfl, sharedArc_ldt]
      simp only [sharedArcWalk1_length, List.getElem_cons_zero, List.getElem_cons_succ,
        ex4Dist4Val, Bool.false_eq_true, ↓reduceIte]
      omega
    refine ⟨?_, by rw [hlat2]; omega, ?_⟩
    · intro i hi
      have hi2 : i < 2 := by rw [sharedArcWalk1_length] at hi; exact hi
      rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply,
        sharedArcWalk1_walkVertex i hi.le, sharedArcWalk1_walkRealTime i hi.le, sharedArc_ldt]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ex4Dist4Val,
          Bool.false_eq_true, ↓reduceIte]; omega)
    · intro i hi0 hi
      have hi2 : i ≤ 2 := by rw [sharedArcWalk1_length] at hi; exact hi
      rw [hlat2, SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply,
        sharedArcWalk1_walkVertex i hi, sharedArcWalk1_walkRealTime i hi, sharedArc_edt]
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ex4Dist0Val]; omega)
  · rw [isMinimalTooLong_iff_lateness_slackConsumption
      ((SNDSolution.isDispatchWalk_iff _ _).mpr hdisp)]
    have hlat2 : sharedArcInst.lateness
        (sharedArcInst.walkTimedNode sharedArcWalk2 sharedArcWalk2.length le_rfl) = 3 := by
      rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply,
        sharedArcWalk2_walkVertex sharedArcWalk2.length le_rfl,
        sharedArcWalk2_walkRealTime sharedArcWalk2.length le_rfl, sharedArc_ldt]
      simp only [sharedArcWalk2_length, List.getElem_cons_zero, List.getElem_cons_succ,
        ex4Dist4Val, ↓reduceIte]
      omega
    refine ⟨?_, by rw [hlat2]; omega, ?_⟩
    · intro i hi
      have hi2 : i < 2 := by rw [sharedArcWalk2_length] at hi; exact hi
      rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply,
        sharedArcWalk2_walkVertex i hi.le, sharedArcWalk2_walkRealTime i hi.le, sharedArc_ldt]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ex4Dist4Val,
          Bool.false_eq_true, ↓reduceIte]; omega)
    · intro i hi0 hi
      have hi2 : i ≤ 2 := by rw [sharedArcWalk2_length] at hi; exact hi
      rw [hlat2, SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply,
        sharedArcWalk2_walkVertex i hi, sharedArcWalk2_walkRealTime i hi, sharedArc_edt]
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ex4Dist0Val]; omega)

/-- Exact time-point criteria on arc $v_2 v_3$ when arc $v_1 v_2$ contains $1$
(`sections/variants.tex:29-30`):
- $W_1$ is $\mathcal{T}$-relaxed too-long iff $\mathcal{T}_{v_2 v_3}$ hits $[2, 6]$,
- $W_2$ is $\mathcal{T}$-relaxed too-long iff $\mathcal{T}_{v_2 v_3}$ hits $[4, 6]$,
- $W_2$ is $\mathcal{T}$-relaxed too-long$^*$ iff $\mathcal{T}_{v_2 v_3}$ hits $[2, 6]$. -/
theorem sharedArc_timePoint_criteria (T : TimeDiscretisation sharedArcInst)
    (h12 : 1 ∈ T.points 1 2) :
    (sharedArcInst.IsRelaxedTooLong T sharedArcWalk1 ↔
      ∃ t ∈ T.points 2 3, 2 ≤ t ∧ t ≤ 6) ∧
    (sharedArcInst.IsRelaxedTooLong T sharedArcWalk2 ↔
      ∃ t ∈ T.points 2 3, 4 ≤ t ∧ t ≤ 6) ∧
    (sharedArcInst.IsRelaxedTooLongStar T sharedArcWalk2
        (by rw [sharedArcWalk2_length]; omega) ↔
      ∃ t ∈ T.points 2 3, 2 ≤ t ∧ t ≤ 6) := by
  have hedt1 : sharedArcInst.edt false 1 = 1 := by rw [sharedArc_edt]; rfl
  have hldt1 : sharedArcInst.ldt false 3 = 6 := by rw [sharedArc_ldt]; rfl
  have hldt2 : sharedArcInst.ldt true 3 = 8 := by rw [sharedArc_ldt]; rfl
  have hr12 : T.roundDown 1 2 1 = 1 := T.roundDown_eq_self h12
  have hτ12 : sharedArcInst.travelTime 1 2 = 5 := rfl
  have hτ23 : sharedArcInst.travelTime 2 3 = 5 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [SNDInstance.isRelaxedTooLong_iff, sharedArcWalk1]
    simp only [SNDInstance.relaxedArrivalTime_cons, SNDInstance.relaxedArrivalTime_nil]
    rw [hedt1, hldt1, hr12, hτ12, hτ23, show 1 + 5 = 6 from rfl]
    have hiff : (6 : ℤ) < (T.roundDown 2 3 6 + 5 : ℕ) ↔ 2 ≤ T.roundDown 2 3 6 := by omega
    rw [hiff, T.le_roundDown_iff]
  · rw [SNDInstance.isRelaxedTooLong_iff, sharedArcWalk2]
    simp only [SNDInstance.relaxedArrivalTime_cons, SNDInstance.relaxedArrivalTime_nil]
    rw [hedt1, hldt2, hr12, hτ12, hτ23, show 1 + 5 = 6 from rfl]
    have hiff : (8 : ℤ) < (T.roundDown 2 3 6 + 5 : ℕ) ↔ 4 ≤ T.roundDown 2 3 6 := by omega
    rw [hiff, T.le_roundDown_iff]
  · rw [SNDInstance.isRelaxedTooLongStar_iff, SNDInstance.relaxedArrivalTimeStar_def]
    have hv1 : walkVertex sharedArcWalk2 1 (by rw [sharedArcWalk2_length]; omega) = (2, false) :=
      sharedArcWalk2_walkVertex 1 (by rw [sharedArcWalk2_length]; omega)
    have hvl : walkVertex sharedArcWalk2 (sharedArcWalk2.length - 1) (Nat.sub_le _ _) =
        (2, false) := by
      have h := sharedArcWalk2_walkVertex (sharedArcWalk2.length - 1) (Nat.sub_le _ _)
      simpa [sharedArcWalk2_length] using h
    rw [hv1, hvl, SNDInstance.arcStartEdt_apply, SNDInstance.arcEndLdt_apply]
    dsimp only
    rw [hedt1, max_self, hldt1, hldt2, min_eq_left (by omega : (6 : ℤ) ≤ 8)]
    rw [sharedArcWalk2]
    simp only [SNDInstance.relaxedArrivalTimeFrom_cons, SNDInstance.relaxedArrivalTimeFrom_nil]
    rw [hr12, hτ12, hτ23, show 1 + 5 = 6 from rfl]
    have hiff : (6 : ℤ) < (T.roundDown 2 3 6 + 5 : ℕ) ↔ 2 ≤ T.roundDown 2 3 6 := by omega
    rw [hiff, T.le_roundDown_iff]

/-- Concrete discretisation for `example:sharedarc:routes-2`: full on $v_1 v_2$ and
$\{0, 2, H\}$ on $v_2 v_3$ (`sections/variants.tex:29-31`). -/
def sharedArcDisc : TimeDiscretisation sharedArcInst where
  points u w := if u = 1 ∧ w = 2 then Finset.Iic 13 else {0, 2, 13}
  zero_mem u w := by split_ifs <;> decide
  horizon_mem u w := by rw [sharedArcInst_horizon]; split_ifs <;> decide
  le_horizon u w t ht := by
    rw [sharedArcInst_horizon]
    split_ifs at ht
    · exact Finset.mem_Iic.mp ht
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> omega

/-- Under `sharedArcDisc`, both $W_1$ and $W_2$ are $\mathcal{T}$-relaxed too-long$^*$, while
$W_2$ is **not** standard $\mathcal{T}$-relaxed too-long (`sections/variants.tex:29-31`). -/
theorem sharedArcDisc_separates_star_from_standard :
    sharedArcInst.IsRelaxedTooLongStar sharedArcDisc sharedArcWalk1
      (by rw [sharedArcWalk1_length]; omega) ∧
    sharedArcInst.IsRelaxedTooLongStar sharedArcDisc sharedArcWalk2
      (by rw [sharedArcWalk2_length]; omega) ∧
    ¬ sharedArcInst.IsRelaxedTooLong sharedArcDisc sharedArcWalk2 := by
  have h12 : 1 ∈ sharedArcDisc.points 1 2 := by decide
  obtain ⟨hW1, hW2, hW2s⟩ := sharedArc_timePoint_criteria sharedArcDisc h12
  have h2mem : ∃ t ∈ sharedArcDisc.points 2 3, 2 ≤ t ∧ t ≤ 6 := ⟨2, by decide, le_rfl, by omega⟩
  have hW1rtl : sharedArcInst.IsRelaxedTooLong sharedArcDisc sharedArcWalk1 := hW1.mpr h2mem
  refine ⟨hW1rtl.isRelaxedTooLongStar (by rw [sharedArcWalk1_length]; omega), hW2s.mpr h2mem, ?_⟩
  rw [hW2]
  rintro ⟨t, ht, h4, h6⟩
  change t ∈ (if (2 : Fin 5) = 1 ∧ (3 : Fin 5) = 2 then Finset.Iic 13 else {0, 2, 13}) at ht
  simp only [Finset.mem_insert, Finset.mem_singleton, show ¬ ((2 : Fin 5) = 1 ∧ (3 : Fin 5) = 2)
    by decide, ↓reduceIte] at ht
  rcases ht with rfl | rfl | rfl <;> omega

end SharedArcStarExample

end Papers.arxiv_2609_39269
