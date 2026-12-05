module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, Leeja R,
   "Hardness and Tractability of T_{h+1}-Free Edge Deletion", arXiv:2602.00644,
   https://arxiv.org/abs/2602.00644, DOI: https://doi.org/10.1016/j.tcs.2026.116312. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00644.ApproxAndDAG
public import Papers.arxiv_2602_00644.CliqueModulatorIQP
public import Papers.arxiv_2602_00644.ClusterDeletion
public import Papers.arxiv_2602_00644.Defs
public import Papers.arxiv_2602_00644.Hardness
public import Papers.arxiv_2602_00644.IntervalGraph
public import Papers.arxiv_2602_00644.IntervalGraphsDP
public import Papers.arxiv_2602_00644.IntervalGraphsFPT
public import Papers.arxiv_2602_00644.NeighborhoodDiversityILP
public import Papers.arxiv_2602_00644.SplitGraphs
public import Papers.arxiv_2602_00644.SplitGraphsFPT

/-!
# Hardness and Tractability of `T_{h+1}`-Free Edge Deletion (`arXiv:2602.00644`)

Root umbrella module exporting all formalizations of:
Ajinkya Gaikwad, Soumen Maity, and Leeja R,
*"Hardness and Tractability of $T_{h+1}$-Free Edge Deletion"*,
arXiv:2602.00644, DOI: 10.1016/j.tcs.2026.116312.

## Module Structure

- `IntervalGraph`: Interval graphs, clique path decompositions, and nice clique path decompositions.
- `Defs`: `T_{h+1}`-Free Edge Deletion, tree-exclusion equivalence, structural parameters,
  `UnaryBinPackingInstance`, `HittingSetInstance`, and `T_{h+1}`-Free Arc Deletion on DAGs.
- `Hardness`: Theorem 1 (`Unary Bin Packing` reduction for modulator to `ℱ`), Corollary 2
  (parameterized hardness for `tc`, `cvd`, `td`, `pw`, `tw`, `cw`, `mw`), Corollary 3
  (vertex-deletion distance to paths/stars).
- `ClusterDeletion`: Lemma 4 (at most one small component in `C'`), Lemma 5 (Reduction Rule 1
  safeness), Theorem 6 (`pathwidth` bound and DP state-space bound in `cvd + h`).
- `CliqueModulatorIQP`: Theorem 7 (IQP characterization and variable/guess bounds in `vdc`).
- `NeighborhoodDiversityILP`: Theorem 9 (ILP characterization and variable/objective bounds in
  `nd + h`, reusing `PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity`).
- `ApproxAndDAG`: `2kh` kernelization, Theorem 10 (`(4k, h)`-bicriteria FPT approximation),
  Theorem 11 (`W[2]`-hardness of `T_{h+1}`-Free Arc Deletion on DAGs).
- `SplitGraphs`: Theorem 12 (`Unary Bin Packing` reduction on split graphs) and Corollary 13
  (chordal graphs).
- `SplitGraphsFPT`: Theorem 14 (FPT algorithm on split graphs parameterized by `k`).
- `IntervalGraphsDP`: Lemma 15 (interval graph component-size lemma), Theorem 16 Case 1
  (`2k(k+1)` kernel when `h ≤ k + 1`), DP recurrence and soundness.
- `IntervalGraphsFPT`: Theorem 16 Case 2 completeness, pruning soundness, and state-space bounds
  for `T_{h+1}`-Free Edge Deletion on interval graphs parameterized by `k`.

## Concrete Non-Vacuity Witnesses

The witnesses below jointly instantiate the main structures and theorems on concrete finite
graphs and source instances.
-/

namespace Papers.arxiv_2602_00644

public section NonVacuityWitnesses

/-- Concrete valid yes-instance of Unary Bin Packing: 2 items of size 1 into 2 bins of capacity 1.
Exercises both Theorem 1 (`Hardness`) and Theorem 12 (`SplitGraphs`). -/
theorem witness_unaryBinPacking_theorems1_and_12 :
    ∃ I : UnaryBinPackingInstance,
      I.Valid ∧ 2 ≤ I.n ∧ UnaryBinPackingYes I ∧
      HasTFreeEdgeDeletion (binPackGraph I fun s ↦ (⊤ : SimpleGraph (Fin s)))
        (binPackK I) (binPackH I) ∧
      HasTFreeEdgeDeletion (splitRedGraph I) (splitK I) (splitH I) := by
  let I : UnaryBinPackingInstance := ⟨2, fun _ ↦ 1, 2, 1⟩
  have hVal : I.Valid := ⟨fun _ ↦ le_rfl, by decide, by decide⟩
  have hn : 2 ≤ I.n := le_rfl
  have hYes : UnaryBinPackingYes I := by
    refine ⟨id, fun j ↦ ?_⟩
    fin_cases j <;> decide
  have hgen : ∀ s, 1 ≤ s → (⊤ : SimpleGraph (Fin s)).Connected := fun s hs ↦ by
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable h
  exact ⟨I, hVal, hn, hYes,
    (unaryBinPacking_iff_hasTFreeEdgeDeletion hVal hgen).mp hYes,
    (theorem12_unaryBinPacking_iff_split I hVal hn).mp hYes⟩

/-- Concrete valid yes-instance of Hitting Set exercising Theorem 11 on a DAG. -/
theorem witness_theorem11_dag :
    ∃ I : HittingSetInstance,
      2 ≤ I.n ∧ (∀ j : Fin I.m, (I.sets j).Nonempty) ∧
      HasHittingSet I ∧
      DigraphIsAcyclic (dagRedGraph I) ∧
      HasTFreeArcDeletion (dagRedGraph I) I.k (I.n ^ 4) := by
  let I : HittingSetInstance := ⟨2, 1, fun _ ↦ {0}, 1⟩
  have hne : ∀ j : Fin I.m, (I.sets j).Nonempty := fun j ↦ ⟨0, Finset.mem_singleton_self 0⟩
  have hYes : HasHittingSet I :=
    ⟨{0}, by simp [I], fun _ ↦ ⟨0, by simp [I]⟩⟩
  exact ⟨I, le_rfl, hne, hYes, dagRedGraph_acyclic I,
    (theorem11_hittingSet_iff_dagArcDeletion I le_rfl hne).mp hYes⟩

/-- Concrete finite interval graph (`pathGraph 3`) exercising `IsIntervalGraph`,
`IsNiceCliquePathDecomposition`, Theorem 16 DP characterization, and Theorem 10 approximation. -/
theorem witness_interval_and_approx :
    let G := SimpleGraph.pathGraph 3
    IsIntervalGraph G ∧
    HasTFreeEdgeDeletion G 1 2 ∧
    (∃ F, theorem10ApproxAlgo G 1 2 (exactCutOracle G 1 2) = some F ∧
      IsTFreeEdgeDeletionSet G 2 F ∧ F.card ≤ 4) ∧
    (∃ m : ℕ, ∃ B : Fin m → Set (Fin 3),
      ∃ hB : IsNiceCliquePathDecomposition G B,
        IntervalDPFeasible G B 2 (m - 1) (Nat.sub_lt hB.2.choose zero_lt_one) ∅ (fun _ ↦ 0) 1) := by
  classical
  let G := SimpleGraph.pathGraph 3
  have hInt : IsIntervalGraph G := isIntervalGraph_pathGraph 3
  have hYes : HasTFreeEdgeDeletion G 1 2 := by
    refine ⟨{s((0 : Fin 3), (1 : Fin 3))}, ⟨?_, ?_⟩, by simp⟩
    · intro e he
      have heq : e = s((0 : Fin 3), (1 : Fin 3)) := Finset.mem_singleton.mp (Finset.mem_coe.mp he)
      subst heq
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
      decide
    · rw [hasBoundedComponents_iff_card_filter]
      intro v
      let G' := G.deleteEdges (({s((0 : Fin 3), (1 : Fin 3))} : Finset (Sym2 (Fin 3))) :
        Set (Sym2 (Fin 3)))
      have hno0 : ∀ w : Fin 3, ¬ G'.Adj 0 w := by
        intro w h
        obtain ⟨hadj, hnot⟩ := G.deleteEdges_adj.mp h
        rw [SimpleGraph.pathGraph_adj] at hadj
        have hw1 : w = 1 := by omega
        subst hw1
        exact hnot (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
      have hnot01 : ¬ G'.Reachable 0 1 := by
        rintro ⟨p⟩
        cases p with | cons hadj _ => exact hno0 _ hadj
      have hnot02 : ¬ G'.Reachable 0 2 := by
        rintro ⟨p⟩
        cases p with | cons hadj _ => exact hno0 _ hadj
      change (Finset.univ.filter fun w : Fin 3 ↦ G'.Reachable v w).card ≤ 2
      fin_cases v
      · have hsub : (Finset.univ.filter fun w : Fin 3 ↦ G'.Reachable 0 w) ⊆ {0} := by
          intro w hw
          have hr := (Finset.mem_filter.mp hw).2
          fin_cases w
          · exact Finset.mem_singleton_self 0
          · exact (hnot01 hr).elim
          · exact (hnot02 hr).elim
        exact (Finset.card_le_card hsub).trans (by decide : ({0} : Finset (Fin 3)).card ≤ 2)
      · have hsub : (Finset.univ.filter fun w : Fin 3 ↦ G'.Reachable 1 w) ⊆ {1, 2} := by
          intro w hw
          have hr := (Finset.mem_filter.mp hw).2
          fin_cases w
          · exact (hnot01 hr.symm).elim
          · decide
          · decide
        exact (Finset.card_le_card hsub).trans (by decide : ({1, 2} : Finset (Fin 3)).card ≤ 2)
      · have hsub : (Finset.univ.filter fun w : Fin 3 ↦ G'.Reachable 2 w) ⊆ {1, 2} := by
          intro w hw
          have hr := (Finset.mem_filter.mp hw).2
          fin_cases w
          · exact (hnot02 hr.symm).elim
          · decide
          · decide
        exact (Finset.card_le_card hsub).trans (by decide : ({1, 2} : Finset (Fin 3)).card ≤ 2)
  obtain ⟨F, hFsome, hFfeas, hFcard⟩ :=
    theorem10_complete (by decide : 1 ≤ 2) (exactCutOracle_valid G 1 2) hYes
  obtain ⟨B, hB⟩ := hInt.exists_isNiceCliquePathDecomposition
  have hDP : IntervalDPFeasible G B 2 (2 * Nat.card (Fin 3) + 1 - 1)
      (Nat.sub_lt hB.2.choose zero_lt_one) ∅ (fun _ ↦ 0) 1 :=
    (theorem16_dp_iff_hasTFreeEdgeDeletion hB 1 2).mpr hYes
  exact ⟨hInt, hYes, ⟨F, hFsome, hFfeas, by simpa using hFcard⟩,
    ⟨2 * Nat.card (Fin 3) + 1, B, hB, hDP⟩⟩

/-- Concrete finite split graph (`K_2` clique + 1 leaf) exercising Theorem 14 (Case 2) and
Theorem 7 (clique modulator IQP). -/
theorem witness_split_and_iqp :
    let G := SimpleGraph.pathGraph 3
    let K : Finset (Fin 3) := {0, 1}
    let I : Finset (Fin 3) := {2}
    G.IsSplitPartition (K : Set (Fin 3)) (I : Set (Fin 3)) ∧
    (∃ (c : {u // u ∈ K} → Fin K.card) (a : {v // v ∈ I} → Option (Fin K.card)),
      SplitPartitionFeasible G K I 1 2 c a) ∧
    IsCliqueModulator G (I : Set (Fin 3)) := by
  let G := SimpleGraph.pathGraph 3
  let K : Finset (Fin 3) := {0, 1}
  let I : Finset (Fin 3) := {2}
  have hsplit : G.IsSplitPartition (K : Set (Fin 3)) (I : Set (Fin 3)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_iff]
      intro x ⟨hxK, hxI⟩
      have h1 : x = 0 ∨ x = 1 := by simpa [K] using hxK
      have h2 : x = 2 := by simpa [I] using hxI
      rcases h1 with rfl | rfl <;> simp at h2
    · ext x
      simp only [Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]
      fin_cases x <;> simp [K, I]
    · intro u hu v hv hne
      have hu' : u = 0 ∨ u = 1 := by simpa [K] using hu
      have hv' : v = 0 ∨ v = 1 := by simpa [K] using hv
      rw [SimpleGraph.pathGraph_adj]
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> omega
    · intro u hu v hv hne
      have hu' : u = 2 := by simpa [I] using hu
      have hv' : v = 2 := by simpa [I] using hv
      exact (hne (hu'.trans hv'.symm)).elim
  have hYes : HasTFreeEdgeDeletion G 1 2 := witness_interval_and_approx.2.1
  have hPart := (theorem14_split_case2_characterization G K I 1 2 hsplit (by decide)).mp hYes
  have hMod : IsCliqueModulator G (I : Set (Fin 3)) := by
    intro u hu v hv hne
    have huK : u ∈ (K : Set (Fin 3)) := (hsplit.mem_or_mem u).resolve_right hu
    have hvK : v ∈ (K : Set (Fin 3)) := (hsplit.mem_or_mem v).resolve_right hv
    exact hsplit.isClique huK hvK hne
  exact ⟨hsplit, hPart, hMod⟩

end NonVacuityWitnesses

end Papers.arxiv_2602_00644
