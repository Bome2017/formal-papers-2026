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

public import Papers.arxiv_2609_39269.BasicCharacterisations

/-!
# Case-1 Counterexample for the Representability Characterisation

This module formalizes an explicit finite counterexample showing that the verbatim converse of
Theorem `characterisation:representable` (`sections/ddd-algo.tex`) fails without the
`SNDSolution.HasValidArcs` hypothesis, even when `SNDSolution.NoSingleNodeTooLong` holds, under
standard Lean axioms only.

The counterexample constructs a 4-vertex, 1-commodity SND instance on `Fin 4` with arc travel
times `0 → 1` (2), `1 → 2` (2), `2 → 3` (1), `1 → 3` (1), `0 → 2` (1), release `0`, deadline `4`,
horizon `5`, solution path `0 → 1 → 2 → 3`, and coarse discretisation `{0, 5}` on every arc.
Every node satisfies `edt ≤ ldt`, and every dispatch walk in $D_S$ has relaxed arrival time at
most `2 ≤ ldt`, yet arc `1 → 2` has empty dispatch interval `[2, 1]`, so the solution is not
representable.

## Main declarations

- `exists_counterexample_representable_without_hasValidArcs`: explicit counterexample demonstrating
  necessity of `SNDSolution.HasValidArcs` in
  `SNDSolution.isRepresentable_iff_hasValidArcs_and_no_relaxedTooLong`.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

section Counterexample

private def cexAdj : Fin 4 → Fin 4 → Prop
  | 0, 1 => True
  | 1, 2 => True
  | 2, 3 => True
  | 1, 3 => True
  | 0, 2 => True
  | _, _ => False

private def cexTau : Fin 4 → Fin 4 → ℕ
  | 0, 1 => 2
  | 1, 2 => 2
  | 2, 3 => 1
  | 1, 3 => 1
  | 0, 2 => 1
  | _, _ => 1

private def cexNet : Digraph (Fin 4) where
  Adj := cexAdj

private def cexInstance : SNDInstance (Fin 4) (Fin 1) where
  network := cexNet
  origin _ := 0
  dest _ := 3
  origin_ne_dest _ := by decide
  release _ := 0
  deadline _ := 4
  travelTime := cexTau
  travelTime_pos u v _ := by fin_cases u <;> fin_cases v <;> decide
  demand _ := 1
  flowCost _ _ _ := 0
  vehCap _ _ := 1
  vehCap_pos _ _ _ := Nat.one_pos
  vehCost _ _ := 0
  connected_from_origin _ v := by
    fin_cases v
    · exact ⟨ArrowWalk.nil 0⟩
    · exact ⟨(ArrowWalk.nil 0).cons ⟨trivial⟩⟩
    · exact ⟨(ArrowWalk.nil 0).cons ⟨trivial⟩⟩
    · exact ⟨((ArrowWalk.nil (Q := cexNet.AdjHom) 0).cons (x := (2 : Fin 4)) ⟨trivial⟩).cons
        (x := (3 : Fin 4)) ⟨trivial⟩⟩
  connected_to_dest _ v := by
    fin_cases v
    · exact ⟨((ArrowWalk.nil (Q := cexNet.AdjHom) 0).cons (x := (2 : Fin 4)) ⟨trivial⟩).cons
        (x := (3 : Fin 4)) ⟨trivial⟩⟩
    · exact ⟨(ArrowWalk.nil (Q := cexNet.AdjHom) 1).cons (x := (3 : Fin 4)) ⟨trivial⟩⟩
    · exact ⟨(ArrowWalk.nil (Q := cexNet.AdjHom) 2).cons (x := (3 : Fin 4)) ⟨trivial⟩⟩
    · exact ⟨ArrowWalk.nil 3⟩
  min_release_zero := ⟨0, rfl⟩

private def cexPhi : Fin 4 → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 2

private def cexPsi : Fin 4 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 0

private lemma cex_phi_le : ∀ {a b : Fin 4} (p : ArrowWalk cexInstance.network.AdjHom a b),
    cexPhi b ≤ cexPhi a + cexInstance.netWalkDuration p := by
  let : Quiver (Fin 4) := ⟨cexInstance.network.AdjHom⟩
  intro a b p
  induction p with
  | nil => simp
  | cons q e ih =>
    rename_i x y
    change cexPhi y ≤ cexPhi a + cexInstance.netWalkDuration (ArrowWalk.cons q e)
    rw [SNDInstance.netWalkDuration_cons]
    have hedge : cexPhi y ≤ cexPhi x + cexInstance.travelTime x y := by
      have hadj : cexAdj x y := e.down
      fin_cases x <;> fin_cases y <;> simp [cexAdj, cexPhi, cexInstance, cexTau] at hadj ⊢
    omega

private lemma cex_psi_le : ∀ {a b : Fin 4} (p : ArrowWalk cexInstance.network.AdjHom a b),
    cexPsi a ≤ cexInstance.netWalkDuration p + cexPsi b := by
  let : Quiver (Fin 4) := ⟨cexInstance.network.AdjHom⟩
  intro a b p
  induction p with
  | nil => simp
  | cons q e ih =>
    rename_i x y
    change cexPsi a ≤ cexInstance.netWalkDuration (ArrowWalk.cons q e) + cexPsi y
    rw [SNDInstance.netWalkDuration_cons]
    have hedge : cexPsi x ≤ cexInstance.travelTime x y + cexPsi y := by
      have hadj : cexAdj x y := e.down
      fin_cases x <;> fin_cases y <;> simp [cexAdj, cexPsi, cexInstance, cexTau] at hadj ⊢
    omega

private lemma cex_dist_from_zero (v : Fin 4) : cexInstance.dist 0 v = cexPhi v := by
  refine le_antisymm ?_ ?_
  · fin_cases v
    · simp [cexPhi]
    · have h := cexInstance.dist_le_netWalkDuration
        ((ArrowWalk.nil (Q := cexInstance.network.AdjHom) 0).cons (x := (1 : Fin 4)) ⟨trivial⟩)
      simpa [SNDInstance.netWalkDuration_cons, SNDInstance.netWalkDuration_nil, cexInstance,
        cexTau, cexPhi] using h
    · have h := cexInstance.dist_le_netWalkDuration
        ((ArrowWalk.nil (Q := cexInstance.network.AdjHom) 0).cons (x := (2 : Fin 4)) ⟨trivial⟩)
      simpa [SNDInstance.netWalkDuration_cons, SNDInstance.netWalkDuration_nil, cexInstance,
        cexTau, cexPhi] using h
    · have h := cexInstance.dist_le_netWalkDuration
        (((ArrowWalk.nil (Q := cexInstance.network.AdjHom) 0).cons (x := (2 : Fin 4))
          ⟨trivial⟩).cons (x := (3 : Fin 4)) ⟨trivial⟩)
      simpa [SNDInstance.netWalkDuration_cons, SNDInstance.netWalkDuration_nil, cexInstance,
        cexTau, cexPhi] using h
  · obtain ⟨p, -, hp⟩ :=
      cexInstance.exists_walk_netWalkDuration_eq_dist (cexInstance.connected_from_origin 0 v)
    change cexInstance.netWalkDuration p = cexInstance.dist 0 v at hp
    have h := cex_phi_le p
    change cexPhi v ≤ 0 + cexInstance.netWalkDuration p at h
    omega

private lemma cex_dist_to_three (v : Fin 4) : cexInstance.dist v 3 = cexPsi v := by
  refine le_antisymm ?_ ?_
  · fin_cases v
    · have h := cexInstance.dist_le_netWalkDuration
        (((ArrowWalk.nil (Q := cexInstance.network.AdjHom) 0).cons (x := (2 : Fin 4))
          ⟨trivial⟩).cons (x := (3 : Fin 4)) ⟨trivial⟩)
      simpa [SNDInstance.netWalkDuration_cons, SNDInstance.netWalkDuration_nil, cexInstance,
        cexTau, cexPsi] using h
    · have h := cexInstance.dist_le_netWalkDuration
        ((ArrowWalk.nil (Q := cexInstance.network.AdjHom) 1).cons (x := (3 : Fin 4)) ⟨trivial⟩)
      simpa [SNDInstance.netWalkDuration_cons, SNDInstance.netWalkDuration_nil, cexInstance,
        cexTau, cexPsi] using h
    · have h := cexInstance.dist_le_netWalkDuration
        ((ArrowWalk.nil (Q := cexInstance.network.AdjHom) 2).cons (x := (3 : Fin 4)) ⟨trivial⟩)
      simpa [SNDInstance.netWalkDuration_cons, SNDInstance.netWalkDuration_nil, cexInstance,
        cexTau, cexPsi] using h
    · simp [cexPsi]
  · obtain ⟨p, -, hp⟩ :=
      cexInstance.exists_walk_netWalkDuration_eq_dist (cexInstance.connected_to_dest 0 v)
    change cexInstance.netWalkDuration p = cexInstance.dist v 3 at hp
    have h := cex_psi_le p
    change cexPsi v ≤ cexInstance.netWalkDuration p + 0 at h
    omega

private def cexPath : ArrowWalk cexInstance.network.AdjHom 0 3 :=
  (((ArrowWalk.nil (Q := cexInstance.network.AdjHom) 0).cons (x := (1 : Fin 4)) ⟨trivial⟩).cons
    (x := (2 : Fin 4)) ⟨trivial⟩).cons (x := (3 : Fin 4)) ⟨trivial⟩

private lemma cexPath_walkArcPairs :
    walkArcPairs cexPath = [(0, 1), (1, 2), (2, 3)] := by
  simp [cexPath, walkArcPairs_cons, walkArcPairs_nil]

private local instance instDecidableEqCexCons :
    DecidableEq (Consolidation (Fin 4) (Fin 1)) := fun a b =>
  if h : a.src = b.src ∧ a.dst = b.dst ∧ a.commodities = b.commodities then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro heq; subst heq; exact h ⟨rfl, rfl, rfl⟩)

private def cexCons : Finset (Consolidation (Fin 4) (Fin 1)) :=
  {Consolidation.mk 0 1 {0}, Consolidation.mk 1 2 {0}, Consolidation.mk 2 3 {0}}

private noncomputable def cexSolution : SNDSolution cexInstance where
  path _ := cexPath
  path_isPath _ := by
    change cexPath.IsPath
    rw [ArrowWalk.isPath_def]
    simp only [cexPath, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append]
    decide
  consolidations := cexCons
  cons_adj c hc := by
    simp only [cexCons, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> trivial
  cons_nonempty c hc := by
    simp only [cexCons, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨0, Finset.mem_singleton_self 0⟩
  unique_on_path k x y hxy := by
    change (x, y) ∈ walkArcPairs cexPath at hxy
    rw [cexPath_walkArcPairs] at hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rcases hxy with h | h | h <;> cases h
    · refine ⟨Consolidation.mk 0 1 {0},
        ⟨by simp [cexCons], rfl, rfl, Finset.mem_singleton_self 0⟩, ?_⟩
      rintro c ⟨hc, h1, h2, -⟩
      simp only [cexCons, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> simp at h1 h2 ⊢
    · refine ⟨Consolidation.mk 1 2 {0},
        ⟨by simp [cexCons], rfl, rfl, Finset.mem_singleton_self 0⟩, ?_⟩
      rintro c ⟨hc, h1, h2, -⟩
      simp only [cexCons, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> simp at h1 h2 ⊢
    · refine ⟨Consolidation.mk 2 3 {0},
        ⟨by simp [cexCons], rfl, rfl, Finset.mem_singleton_self 0⟩, ?_⟩
      rintro c ⟨hc, h1, h2, -⟩
      simp only [cexCons, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> simp at h1 h2 ⊢
  mem_path_of_cons c hc k _ := by
    change (c.src, c.dst) ∈ walkArcPairs cexPath
    rw [cexPath_walkArcPairs]
    simp only [cexCons, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp

private def cexDisc : TimeDiscretisation cexInstance where
  points _ _ := {0, cexInstance.horizon}
  zero_mem _ _ := Finset.mem_insert_self _ _
  horizon_mem _ _ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  le_horizon _ _ t ht := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Nat.zero_le _
    · exact le_rfl

private lemma cex_horizon : cexInstance.horizon = 5 := by
  simp [SNDInstance.horizon_def, cexInstance]

private lemma cexPhi_le_two (v : Fin 4) : cexPhi v ≤ 2 := by fin_cases v <;> decide

private lemma cexPsi_le_two (v : Fin 4) : cexPsi v ≤ 2 := by fin_cases v <;> decide

private lemma cexTau_le_two (x y : Fin 4) : cexTau x y ≤ 2 := by
  fin_cases x <;> fin_cases y <;> decide

private lemma cex_not_hasValidArcs : ¬ cexSolution.HasValidArcs := by
  intro hValid
  rw [SNDSolution.hasValidArcs_iff] at hValid
  have hfeas := hValid (Consolidation.mk 1 2 {0}) (by simp [cexSolution, cexCons]) 0
    (Finset.mem_singleton_self 0)
  rw [SNDInstance.mem_feasibleCommodities_iff, cexInstance.edt_def, cexInstance.ldt_def] at hfeas
  change (0 + cexInstance.dist 0 1 : ℤ) ≤
    (4 : ℤ) - (cexInstance.dist 2 3 : ℤ) - (2 : ℤ) at hfeas
  rw [cex_dist_from_zero, cex_dist_to_three] at hfeas
  change (0 + 2 : ℤ) ≤ (4 : ℤ) - (1 : ℤ) - (2 : ℤ) at hfeas
  omega

/-- Case-1 counterexample to the verbatim converse of Theorem `characterisation:representable`
without `HasValidArcs`: there exist an SND instance on `Fin 4` with one commodity, a solution `S`
satisfying `S.NoSingleNodeTooLong`, and a coarse discretisation `T` such that no dispatch walk in
$D_S$ is `T`-relaxed too-long, yet `¬ S.HasValidArcs` and `¬ S.IsRepresentable T`. -/
theorem exists_counterexample_representable_without_hasValidArcs :
    ∃ (I : SNDInstance (Fin 4) (Fin 1)) (S : SNDSolution I) (T : TimeDiscretisation I),
      S.NoSingleNodeTooLong ∧
      (∀ ⦃u v : Fin 4 × Fin 1⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u v),
        S.IsDispatchWalk W → ¬ I.IsRelaxedTooLong T W) ∧
      ¬ S.HasValidArcs ∧
      ¬ S.IsRepresentable T := by
  refine ⟨cexInstance, cexSolution, cexDisc, ?_, ?_, cex_not_hasValidArcs,
    fun h => cex_not_hasValidArcs h.hasValidArcs⟩
  · rw [SNDSolution.noSingleNodeTooLong_iff]
    intro ⟨v, k⟩ _
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rw [cexInstance.edt_def, cexInstance.ldt_def]
    change (0 + cexInstance.dist 0 v : ℤ) ≤ (4 : ℤ) - (cexInstance.dist v 3 : ℤ)
    rw [cex_dist_from_zero, cex_dist_to_three]
    have h1 := cexPhi_le_two v
    have h2 := cexPsi_le_two v
    omega
  · have hbound : ∀ ⦃u v : Fin 4 × Fin 1⦄ (W : ArrowWalk cexSolution.dispatchGraph.AdjHom u v),
        cexInstance.relaxedArrivalTime cexDisc W ≤ 2 := by
      let : Quiver (Fin 4 × Fin 1) := ⟨cexSolution.dispatchGraph.AdjHom⟩
      intro u v W
      induction W with
      | nil =>
        rw [SNDInstance.relaxedArrivalTime_nil, cexInstance.edt_def]
        have hk : u.2 = 0 := Subsingleton.elim u.2 0
        rw [hk]
        change 0 + cexInstance.dist 0 u.1 ≤ 2
        rw [cex_dist_from_zero]
        have h := cexPhi_le_two u.1
        omega
      | cons p e ih =>
        rename_i x y
        change cexInstance.relaxedArrivalTime cexDisc (ArrowWalk.cons p e) ≤ 2
        rw [SNDInstance.relaxedArrivalTime_cons]
        have hrd : cexDisc.roundDown x.1 y.1 (cexInstance.relaxedArrivalTime cexDisc p) = 0 := by
          have hmem := cexDisc.roundDown_mem x.1 y.1 (cexInstance.relaxedArrivalTime cexDisc p)
          have hle := cexDisc.roundDown_le x.1 y.1 (cexInstance.relaxedArrivalTime cexDisc p)
          change _ ∈ ({0, cexInstance.horizon} : Finset ℕ) at hmem
          rw [cex_horizon] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h0 | h5
          · exact h0
          · omega
        have htau : cexInstance.travelTime x.1 y.1 ≤ 2 := cexTau_le_two x.1 y.1
        omega
    intro u v W _
    rw [SNDInstance.isRelaxedTooLong_iff, cexInstance.ldt_def]
    have h1 := hbound W
    have hk : v.2 = 0 := Subsingleton.elim v.2 0
    rw [hk]
    change ¬ (4 : ℤ) - (cexInstance.dist v.1 3 : ℤ) <
      (cexInstance.relaxedArrivalTime cexDisc W : ℤ)
    rw [cex_dist_to_three]
    have hpsi := cexPsi_le_two v.1
    omega

end Counterexample

end Papers.arxiv_2609_39269
