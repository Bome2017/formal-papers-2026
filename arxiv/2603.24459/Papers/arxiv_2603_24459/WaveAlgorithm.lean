module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maike C. de Jongh, Richard J. Boucherie, M.
   N. M. van Lieshout, "Optimal local interventions in the two-dimensional Abelian sandpile
   model", arXiv:2603.24459, https://arxiv.org/abs/2603.24459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2603_24459.WaveDecomposition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_24459.SquareRings

/-!
# Generator Splitting and the Wave-Decomposition Avalanche Algorithm

Construction of a generator whose post-first-wave critical set splits into disconnected child
generators with distinct second-wave sizes, together with the directed-multigraph state machine on
the wired lattice computing conditional expected avalanche sizes via wave decomposition and its
correctness and termination proofs, formalized under standard Lean axioms.

## Main declarations
- `exists_generator_split_diff_second_wave`: explicit stable sandpile configuration on the
  $9 \times 9$ wired lattice with a generator $A$ whose post-wave critical subset splits into two
  connected components $A_1, A_2$ producing second waves of sizes $2$ and $1$.
- `AlgGraph`, `algEmptyGraph`, `algIndeg`, `algOutdeg`, `algAddOutgoing`, `algInitState`,
  `AlgStep4`, `AlgStep4Terminal`, `algStep5Sandpile`, `AlgEvaluatesTo`, `avalancheAnalysisAlg`:
  directed multigraph state machine on the wired lattice $\mathrm{Option}\,(\mathrm{Vertex}\,L)$
  (both nondeterministic relational semantics and total recursive evaluation) for wave-based
  conditional expected avalanche size computation.
- `algStep4_terminates`, `algStep4_terminal_spec`, `algEvaluatesTo_condExpAvalancheSize`,
  `algEvaluatesTo_iff_eq_condExpAvalancheSize`, `avalancheAnalysisAlg_eq_condExpAvalancheSize`:
  termination, invariance under Step-4 vertex selection order, equivalence with the first-wave set
  $W_A(\eta)$ and post-wave sandpile $\eta^A$, and exact evaluation to
  $\mathbb{E}[X(\eta) \mid Y \in A]$.
- `boxOnlyStep5Sandpile`, `boxOnlyAlg_boundary_counterexample`: comparison with a box-restricted
  directed graph on $V \times V$ omitting wired sink edges on a $2 \times 2$ corner generator of
  the $3 \times 3$ lattice.

## Source correspondence
- `20260316.tex` (`arXiv:2603.24459v1`), Section 3, Figure 1
  (`\label{Dorso_Dadamia_failure}`, lines 225–246): generator splitting into two post-wave
  components with second waves of sizes $2$ and $1$.
- `20260316.tex` (`arXiv:2603.24459v1`), Section 3, Algorithm 1
  (`\label{Avalanche_analysis}`, lines 325–343) and Theorem 3.3 (`\label{rec_to_alg}`, lines
  349–362): wave-decomposition algorithm and proof of termination and correctness.
-/

@[expose] public section

namespace Papers.arxiv_2603_24459

/-! ### Enclosed First-Wave Helper and Generator-Splitting Witness -/

private lemma list_count_eq_one_of_nodup_mem {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) {x : α} (hx : x ∈ l) : l.count x = 1 := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [List.count_cons_self, List.count_eq_zero.mpr hy]
    · have hne : y ≠ x := fun h ↦ hy (h ▸ hmem)
      rw [List.count_cons_of_ne hne]; exact ih hys hmem

private lemma sum_neighbor_count_eq_card_inter {L : ℕ} {l : List (Vertex L)} (hl : l.Nodup)
    (w : Vertex L) :
    (∑ u ∈ (latticeGraph L).neighborFinset w, (l.count u : ℤ)) =
      (((latticeGraph L).neighborFinset w ∩ l.toFinset).card : ℤ) := by
  have hcnt : ∀ u : Vertex L, (l.count u : ℤ) = if u ∈ l.toFinset then 1 else 0 := fun u ↦ by
    by_cases hu : u ∈ l
    · simp [hu, list_count_eq_one_of_nodup_mem hl hu]
    · simp [hu, List.count_eq_zero.mpr hu]
  simp_rw [hcnt]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_one]

private lemma firstWave_and_generatorWave_eq_self {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {S : Finset (Vertex L)} (hS : IsGenerator η S)
    (hout : ∀ z : Vertex L, z ∉ S →
      η z + (((latticeGraph L).neighborFinset z ∩ S).card : ℤ) ≤ 3) :
    generatorWave η S = S ∧ ∀ v ∈ S, firstWave η v = S ∧ firstWaveSize η v = S.card := by
  have hmem_wave : ∀ v ∈ S, firstWave η v = S ∧ firstWaveSize η v = S.card := by
    intro v hv
    have hv3 : η v = 3 := (isGenerator_def η S ▸ hS).2.1 v hv
    have hle : ∀ w, w ≠ v → η w ≤ 3 := fun w _ ↦ by have := (isStable_iff.mp hη w).2; omega
    obtain ⟨tS, hnod, hfin, hleg⟩ := exists_isLegalSeq_perm_of_isGenerator hS hv
    obtain ⟨hv_leg, ht_leg⟩ := (isLegalSeq_cons _ _ _).mp hleg
    have ht_res : IsRestrictedLegalSeq v (topple v (addGrain v η)) tS :=
      isRestrictedLegalSeq_iff.mpr ⟨ht_leg, (List.nodup_cons.mp hnod).1⟩
    have hws : IsWaveSeq η v (v :: tS) := by
      rw [isWaveSeq_def]
      refine ⟨tS, rfl, hv_leg, ht_res, fun w hwv ↦ ?_⟩
      rw [toppleSeq_apply, addGrain_apply, sum_neighbor_count_eq_card_inter hnod w, hfin]
      simp only [hwv, ↓reduceIte]
      by_cases hwS : w ∈ S
      · have hw_mem : w ∈ v :: tS := List.mem_toFinset.mp (hfin.symm ▸ hwS)
        rw [list_count_eq_one_of_nodup_mem hnod hw_mem]
        have hw3 : η w = 3 := (isGenerator_def η S ▸ hS).2.1 w hwS
        have hdeg : ((latticeGraph L).neighborFinset w ∩ S).card ≤ 4 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (latticeGraph_degree_le_four w)
        omega
      · have hw_not : w ∉ v :: tS := fun hm ↦ hwS (hfin ▸ List.mem_toFinset.mpr hm)
        rw [List.count_eq_zero.mpr hw_not]
        have := hout w hwS; omega
    have hfw : firstWave η v = S := by rw [firstWave_eq_toFinset hv3 hle hws, hfin]
    exact ⟨hfw, by rw [firstWaveSize_def, hfw]⟩
  obtain ⟨v₀, hv₀⟩ := hS.nonempty
  exact ⟨by rw [generatorWave_eq_firstWave hη hS hv₀, (hmem_wave v₀ hv₀).1], hmem_wave⟩

private def splitGenSet : Finset (Vertex 9) :=
  Finset.univ.filter fun v ↦
    (1 ≤ v.1.1 ∧ v.1.1 ≤ 3 ∧ 1 ≤ v.2.1 ∧ v.2.1 ≤ 4) ∨
    (v.1.1 = 4 ∧ v.2.1 = 1) ∨
    (5 ≤ v.1.1 ∧ v.1.1 ≤ 7 ∧ 1 ≤ v.2.1 ∧ v.2.1 ≤ 3)

private lemma mem_splitGenSet {v : Vertex 9} :
    v ∈ splitGenSet ↔
      (1 ≤ v.1.1 ∧ v.1.1 ≤ 3 ∧ 1 ≤ v.2.1 ∧ v.2.1 ≤ 4) ∨
      (v.1.1 = 4 ∧ v.2.1 = 1) ∨
      (5 ≤ v.1.1 ∧ v.1.1 ≤ 7 ∧ 1 ≤ v.2.1 ∧ v.2.1 ≤ 3) := by
  simp [splitGenSet]

private def splitUpperComp : Finset (Vertex 9) :=
  {((2 : Fin 9), (2 : Fin 9)), ((2 : Fin 9), (3 : Fin 9))}

private def splitLowerComp : Finset (Vertex 9) := {((6 : Fin 9), (2 : Fin 9))}

private def splitSandpile : Sandpile 9 := fun v ↦ if v ∈ splitGenSet then 3 else 0

private lemma splitGenSet_reach_col1 :
    ∀ (d : ℕ) {r c : ℕ} (hr : r < 9) (hc : c < 9),
      1 ≤ c → c - 1 = d →
      (hv : (⟨r, hr⟩, ⟨c, hc⟩) ∈ splitGenSet) →
      (h1 : (⟨r, hr⟩, ⟨1, by decide⟩) ∈ splitGenSet) →
      ((latticeGraph 9).induce (splitGenSet : Set (Vertex 9))).Reachable
        ⟨(⟨r, hr⟩, ⟨c, hc⟩), hv⟩ ⟨(⟨r, hr⟩, ⟨1, by decide⟩), h1⟩
  | 0, r, c, hr, hc, hc1, hd, hv, h1 => by
    have heq : c = 1 := by omega
    subst heq; exact SimpleGraph.Reachable.refl _
  | d + 1, r, c, hr, hc, hc1, hd, hv, h1 => by
    have hc' : c - 1 < 9 := by omega
    have hm : (⟨r, hr⟩, ⟨c - 1, hc'⟩) ∈ splitGenSet := by
      rw [mem_splitGenSet] at hv ⊢; dsimp only at hv ⊢; omega
    have hadj : ((latticeGraph 9).induce (splitGenSet : Set (Vertex 9))).Adj
        ⟨(⟨r, hr⟩, ⟨c, hc⟩), hv⟩ ⟨(⟨r, hr⟩, ⟨c - 1, hc'⟩), hm⟩ := by
      change (latticeGraph 9).Adj (⟨r, hr⟩, ⟨c, hc⟩) (⟨r, hr⟩, ⟨c - 1, hc'⟩)
      rw [← SimpleGraph.mem_neighborFinset, mem_neighborFinset_latticeGraph]
      exact Or.inl ⟨rfl, Or.inr (by simp; omega)⟩
    exact hadj.reachable.trans (splitGenSet_reach_col1 d hr hc' (by omega) (by omega) hm h1)

private lemma splitGenSet_reach_origin :
    ∀ (d : ℕ) {r : ℕ} (hr : r < 9),
      1 ≤ r → r - 1 = d →
      (hv : (⟨r, hr⟩, ⟨1, by decide⟩) ∈ splitGenSet) →
      (h0 : ((1 : Fin 9), (1 : Fin 9)) ∈ splitGenSet) →
      ((latticeGraph 9).induce (splitGenSet : Set (Vertex 9))).Reachable
        ⟨(⟨r, hr⟩, ⟨1, by decide⟩), hv⟩ ⟨((1 : Fin 9), (1 : Fin 9)), h0⟩
  | 0, r, hr, hr1, hd, hv, h0 => by
    have heq : r = 1 := by omega
    subst heq; exact SimpleGraph.Reachable.refl _
  | d + 1, r, hr, hr1, hd, hv, h0 => by
    have hr' : r - 1 < 9 := by omega
    have hm : (⟨r - 1, hr'⟩, ⟨1, by decide⟩) ∈ splitGenSet := by
      rw [mem_splitGenSet] at hv ⊢; dsimp only at hv ⊢; omega
    have hadj : ((latticeGraph 9).induce (splitGenSet : Set (Vertex 9))).Adj
        ⟨(⟨r, hr⟩, ⟨1, by decide⟩), hv⟩ ⟨(⟨r - 1, hr'⟩, ⟨1, by decide⟩), hm⟩ := by
      change (latticeGraph 9).Adj (⟨r, hr⟩, ⟨1, by decide⟩) (⟨r - 1, hr'⟩, ⟨1, by decide⟩)
      rw [← SimpleGraph.mem_neighborFinset, mem_neighborFinset_latticeGraph]
      exact Or.inr ⟨rfl, Or.inr (by simp; omega)⟩
    exact hadj.reachable.trans (splitGenSet_reach_origin d hr' (by omega) (by omega) hm h0)

private lemma isGenerator_splitGenSet : IsGenerator splitSandpile splitGenSet := by
  rw [isGenerator_def]
  have hbase : ((1 : Fin 9), (1 : Fin 9)) ∈ splitGenSet := by rw [mem_splitGenSet]; decide
  have : Nonempty (splitGenSet : Set (Vertex 9)) := ⟨⟨((1 : Fin 9), (1 : Fin 9)), hbase⟩⟩
  refine ⟨⟨fun ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, hx⟩ ⟨⟨⟨r', hr'⟩, ⟨c', hc'⟩⟩, hy⟩ ↦ ?_⟩,
    fun v hv ↦ by simp [splitSandpile, hv],
    fun v _ w _ hw ↦ by by_contra hnot; simp [splitSandpile, hnot] at hw⟩
  have hx' := mem_splitGenSet.mp hx; dsimp only at hx'
  have hy' := mem_splitGenSet.mp hy; dsimp only at hy'
  have hx1 : (⟨r, hr⟩, ⟨1, by decide⟩) ∈ splitGenSet := by rw [mem_splitGenSet]; dsimp only; omega
  have hy1 : (⟨r', hr'⟩, ⟨1, by decide⟩) ∈ splitGenSet := by rw [mem_splitGenSet]; dsimp only; omega
  have hrx := (splitGenSet_reach_col1 (c - 1) hr hc (by omega) rfl hx hx1).trans
    (splitGenSet_reach_origin (r - 1) hr (by omega) rfl hx1 hbase)
  have hry := (splitGenSet_reach_col1 (c' - 1) hr' hc' (by omega) rfl hy hy1).trans
    (splitGenSet_reach_origin (r' - 1) hr' (by omega) rfl hy1 hbase)
  exact hrx.trans hry.symm

private lemma card_neighbor_inter_splitGenSet_eq_four_iff {w : Vertex 9} :
    ((latticeGraph 9).neighborFinset w ∩ splitGenSet).card = 4 ↔
      w ∈ splitUpperComp ∨ w ∈ splitLowerComp := by
  constructor
  · intro h4
    have hdeg_le := latticeGraph_degree_le_four w
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg_le
    have heq : (latticeGraph 9).neighborFinset w ∩ splitGenSet =
        (latticeGraph 9).neighborFinset w :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hdeg4 : (latticeGraph 9).degree w = 4 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← heq, h4]
    rw [latticeGraph_degree_eq] at hdeg4
    have hbnd : 0 < w.1.1 ∧ w.1.1 + 1 < 9 ∧ 0 < w.2.1 ∧ w.2.1 + 1 < 9 := by
      split_ifs at hdeg4 <;> omega
    have hmem_nb : ∀ u : Vertex 9, u ∈ (latticeGraph 9).neighborFinset w → u ∈ splitGenSet :=
      fun u hu ↦ (Finset.mem_inter.mp (heq.symm ▸ hu)).2
    have hu1 : (⟨w.1.1 - 1, by omega⟩, w.2) ∈ splitGenSet :=
      hmem_nb _ (mem_neighborFinset_latticeGraph.mpr (Or.inr ⟨rfl, Or.inr (by simp; omega)⟩))
    have hu2 : (⟨w.1.1 + 1, by omega⟩, w.2) ∈ splitGenSet :=
      hmem_nb _ (mem_neighborFinset_latticeGraph.mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    have hu3 : (w.1, ⟨w.2.1 - 1, by omega⟩) ∈ splitGenSet :=
      hmem_nb _ (mem_neighborFinset_latticeGraph.mpr (Or.inl ⟨rfl, Or.inr (by simp; omega)⟩))
    have hu4 : (w.1, ⟨w.2.1 + 1, by omega⟩) ∈ splitGenSet :=
      hmem_nb _ (mem_neighborFinset_latticeGraph.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
    rw [mem_splitGenSet] at hu1 hu2 hu3 hu4
    dsimp only at hu1 hu2 hu3 hu4
    simp only [splitUpperComp, splitLowerComp, Finset.mem_insert, Finset.mem_singleton,
      Prod.ext_iff, Fin.ext_iff]
    omega
  · intro hw
    have hdeg4 : (latticeGraph 9).degree w = 4 := by
      rcases hw with hw | hw <;>
      · simp only [splitUpperComp, splitLowerComp, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> (rw [latticeGraph_degree_eq]; decide)
    have hsub : (latticeGraph 9).neighborFinset w ⊆ splitGenSet := by
      intro u hu
      rw [mem_neighborFinset_latticeGraph] at hu
      rw [mem_splitGenSet]
      simp only [splitUpperComp, splitLowerComp, Finset.mem_insert, Finset.mem_singleton,
        Prod.ext_iff, Fin.ext_iff] at hw
      simp only [Fin.ext_iff] at hu
      omega
    rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree, hdeg4]

/-- There exist a stable sandpile $\eta$ and a generator $A$ whose post-wave critical vertices split
into two distinct connected components $A_1, A_2$ such that dropping a grain in $A_1$ produces a
second wave of size $2$, whereas dropping a grain in $A_2$ produces a second wave of size $1$. -/
theorem exists_generator_split_diff_second_wave :
    ∃ (L : ℕ) (η : Sandpile L) (A A₁ A₂ : Finset (Vertex L)) (v₁ v₂ : Vertex L),
      IsStable η ∧ IsGenerator η A ∧ nextGenerators η A = {A₁, A₂} ∧ A₁ ≠ A₂ ∧
      v₁ ∈ A₁ ∧ v₂ ∈ A₂ ∧
      (∃ h₁ : 1 < numWaves η v₁, waveSize η v₁ ⟨1, h₁⟩ = 2) ∧
      (∃ h₂ : 1 < numWaves η v₂, waveSize η v₂ ⟨1, h₂⟩ = 1) := by
  let v₁ : Vertex 9 := ((2 : Fin 9), (2 : Fin 9))
  let v₂ : Vertex 9 := ((6 : Fin 9), (2 : Fin 9))
  have hη : IsStable splitSandpile := by
    rw [isStable_iff]; intro w; simp only [splitSandpile]; split_ifs <;> omega
  have hA : IsGenerator splitSandpile splitGenSet := isGenerator_splitGenSet
  have houtA : ∀ z : Vertex 9, z ∉ splitGenSet →
      splitSandpile z + (((latticeGraph 9).neighborFinset z ∩ splitGenSet).card : ℤ) ≤ 3 := by
    intro z hz
    have hle4 : ((latticeGraph 9).neighborFinset z ∩ splitGenSet).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (latticeGraph_degree_le_four z)
    have hne4 : ((latticeGraph 9).neighborFinset z ∩ splitGenSet).card ≠ 4 := by
      intro h4
      have hmem := card_neighbor_inter_splitGenSet_eq_four_iff.mp h4
      apply hz; rw [mem_splitGenSet]
      simp only [splitUpperComp, splitLowerComp, Finset.mem_insert, Finset.mem_singleton,
        Prod.ext_iff, Fin.ext_iff] at hmem
      omega
    simp only [splitSandpile, hz, ↓reduceIte]; omega
  have hgwA : generatorWave splitSandpile splitGenSet = splitGenSet :=
    (firstWave_and_generatorWave_eq_self hη hA houtA).1
  have hrem_eq : remainingCritical splitSandpile splitGenSet = splitUpperComp ∪ splitLowerComp := by
    ext w
    rw [mem_remainingCritical_iff, postWaveSandpile_apply, hgwA, Finset.mem_union,
      ← card_neighbor_inter_splitGenSet_eq_four_iff]
    constructor
    · rintro ⟨hwA, hp3⟩
      simp only [splitSandpile, hwA, ↓reduceIte] at hp3; omega
    · intro h4
      have hwA : w ∈ splitGenSet := by
        have hm := card_neighbor_inter_splitGenSet_eq_four_iff.mp h4
        rw [mem_splitGenSet]
        simp only [splitUpperComp, splitLowerComp, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff] at hm
        omega
      refine ⟨hwA, ?_⟩
      simp only [splitSandpile, hwA, ↓reduceIte]; omega
  have hno_cross : ∀ u ∈ splitUpperComp, ∀ w ∈ splitLowerComp, ¬ (latticeGraph 9).Adj u w := by
    intro u hu w hw hadj
    rw [← SimpleGraph.mem_neighborFinset, mem_neighborFinset_latticeGraph] at hadj
    simp only [splitUpperComp, splitLowerComp, Finset.mem_insert, Finset.mem_singleton,
      Prod.ext_iff, Fin.ext_iff] at hu hw
    simp only [Fin.ext_iff] at hadj; omega
  have hnext : nextGenerators splitSandpile splitGenSet = {splitUpperComp, splitLowerComp} := by
    rw [nextGenerators_def]
    obtain ⟨hbiU, _⟩ :=
      biUnion_and_pairwiseDisjoint_connectedComponentsOf
        (remainingCritical splitSandpile splitGenSet)
    have hv₁_rem : v₁ ∈ remainingCritical splitSandpile splitGenSet := by
      rw [hrem_eq]; exact Finset.mem_union_left _ (by simp [splitUpperComp, v₁])
    have hv₂_rem : v₂ ∈ remainingCritical splitSandpile splitGenSet := by
      rw [hrem_eq]; exact Finset.mem_union_right _ (by simp [splitLowerComp, v₂])
    have hex_comp : ∀ u ∈ remainingCritical splitSandpile splitGenSet,
        ∃ B ∈ connectedComponentsOf (remainingCritical splitSandpile splitGenSet), u ∈ B := by
      intro u hu; rw [← hbiU, Finset.mem_biUnion] at hu; obtain ⟨B, hB, huB⟩ := hu
      exact ⟨B, hB, huB⟩
    have hcomp_eq : ∀ B ∈ connectedComponentsOf (remainingCritical splitSandpile splitGenSet),
        B = splitUpperComp ∨ B = splitLowerComp := by
      intro B hB
      obtain ⟨⟨u, huB⟩, hBsub, hBconn, hBclosed⟩ := mem_connectedComponentsOf_props hB
      have hu_rem := hBsub huB; rw [hrem_eq, Finset.mem_union] at hu_rem
      have hwalk : ∀ {a b : ↥(B : Set (Vertex 9))},
          ((latticeGraph 9).induce (B : Set (Vertex 9))).Walk a b →
          a.1 ∈ splitUpperComp → b.1 ∈ splitUpperComp := by
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons x' y' z' hadj' rest ih =>
          have hy_rem := hBsub y'.2; rw [hrem_eq, Finset.mem_union] at hy_rem
          rcases hy_rem with hy1 | hy2
          · exact ih hy1
          · exact False.elim (hno_cross x'.1 ha y'.1 hy2 hadj')
      rcases hu_rem with hu1 | hu2
      · left; apply Finset.Subset.antisymm
        · intro x hxB
          have hx_rem := hBsub hxB; rw [hrem_eq, Finset.mem_union] at hx_rem
          rcases hx_rem with hx1 | _
          · exact hx1
          · obtain ⟨p⟩ := hBconn.preconnected ⟨u, huB⟩ ⟨x, hxB⟩
            exact hwalk p hu1
        · have hv₁B : v₁ ∈ B := by
            have hu1' : u = v₁ ∨ u = ((2 : Fin 9), (3 : Fin 9)) := by
              simpa [splitUpperComp, v₁] using hu1
            rcases hu1' with rfl | rfl
            · exact huB
            · refine hBclosed _ huB v₁ hv₁_rem ?_
              rw [← SimpleGraph.mem_neighborFinset, mem_neighborFinset_latticeGraph]
              exact Or.inl ⟨rfl, Or.inr rfl⟩
          intro x hx
          have hx' : x = v₁ ∨ x = ((2 : Fin 9), (3 : Fin 9)) := by
            simpa [splitUpperComp, v₁] using hx
          rcases hx' with rfl | rfl
          · exact hv₁B
          · refine hBclosed v₁ hv₁B _ ?_ ?_
            · rw [hrem_eq]; exact Finset.mem_union_left _ (by simp [splitUpperComp])
            · rw [← SimpleGraph.mem_neighborFinset, mem_neighborFinset_latticeGraph]
              exact Or.inl ⟨rfl, Or.inl rfl⟩
      · right; apply Finset.Subset.antisymm
        · intro x hxB
          have hx_rem := hBsub hxB; rw [hrem_eq, Finset.mem_union] at hx_rem
          rcases hx_rem with hx1 | hx2
          · obtain ⟨p⟩ := hBconn.preconnected ⟨x, hxB⟩ ⟨u, huB⟩
            have hu1 := hwalk p hx1
            simp only [splitUpperComp, splitLowerComp, Finset.mem_insert, Finset.mem_singleton,
              Prod.ext_iff, Fin.ext_iff] at hu1 hu2
            omega
          · exact hx2
        · have hu_eq : u = v₂ := by simpa [splitLowerComp, v₂] using hu2
          subst hu_eq
          intro x hx; have hx_eq : x = v₂ := by simpa [splitLowerComp, v₂] using hx
          rwa [hx_eq]
    obtain ⟨B₁, hB₁, hv₁B₁⟩ := hex_comp v₁ hv₁_rem
    obtain ⟨B₂, hB₂, hv₂B₂⟩ := hex_comp v₂ hv₂_rem
    have hB₁_eq : B₁ = splitUpperComp :=
      (hcomp_eq B₁ hB₁).resolve_right fun h ↦ by simp [h, splitLowerComp, v₁] at hv₁B₁
    have hB₂_eq : B₂ = splitLowerComp :=
      (hcomp_eq B₂ hB₂).resolve_left fun h ↦ by simp [h, splitUpperComp, v₂] at hv₂B₂
    ext B; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hcomp_eq B, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hB₁_eq ▸ hB₁) (fun h2 ↦ h2 ▸ hB₂_eq ▸ hB₂)⟩
  set η' := postWaveSandpile splitSandpile splitGenSet
  have hrem_ne : (remainingCritical splitSandpile splitGenSet).Nonempty :=
    ⟨v₁, by rw [hrem_eq]; exact Finset.mem_union_left _ (by simp [splitUpperComp, v₁])⟩
  have hη' : IsStable η' :=
    (isStable_postWaveSandpile_of_remainingCritical_nonempty hη hA hrem_ne).2
  have hA₁_gen : IsGenerator η' splitUpperComp :=
    isGenerator_of_mem_nextGenerators hη hA (by rw [hnext]; simp)
  have hA₂_gen : IsGenerator η' splitLowerComp :=
    isGenerator_of_mem_nextGenerators hη hA (by rw [hnext]; simp)
  have hout₁ : ∀ z : Vertex 9, z ∉ splitUpperComp →
      η' z + (((latticeGraph 9).neighborFinset z ∩ splitUpperComp).card : ℤ) ≤ 3 := by
    intro z hz
    by_cases hadj_ex : ∃ u ∈ splitUpperComp, u ∈ (latticeGraph 9).neighborFinset z
    · obtain ⟨u, hu₁, huz⟩ := hadj_ex
      have hzA : z ∈ splitGenSet := by
        rw [mem_neighborFinset_latticeGraph] at huz; rw [mem_splitGenSet]
        simp only [splitUpperComp, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff] at hu₁
        simp only [Fin.ext_iff] at huz; omega
      have hz_not_rem : z ∉ remainingCritical splitSandpile splitGenSet := by
        rw [hrem_eq, Finset.mem_union, not_or]; refine ⟨hz, fun hz2 ↦ ?_⟩
        rw [mem_neighborFinset_latticeGraph] at huz
        simp only [splitUpperComp, splitLowerComp, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff] at hu₁ hz2
        simp only [Fin.ext_iff] at huz; omega
      have hz_le2 : η' z ≤ 2 := by
        have hb : η' z ≤ 3 := (postWaveSandpile_bounds hη hA).2 z hzA
        have hne3 : η' z ≠ 3 := fun h3 ↦ hz_not_rem (mem_remainingCritical_iff.mpr ⟨hzA, h3⟩)
        omega
      have hcard_le1 : ((latticeGraph 9).neighborFinset z ∩ splitUpperComp).card ≤ 1 := by
        refine Finset.card_le_one_iff.mpr fun {x y} hx hy ↦ ?_
        obtain ⟨hxz, hx1⟩ := Finset.mem_inter.mp hx
        obtain ⟨hyz, hy1⟩ := Finset.mem_inter.mp hy
        rw [mem_neighborFinset_latticeGraph] at hxz hyz
        simp only [splitUpperComp, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff] at hx1 hy1 hz
        simp only [Fin.ext_iff] at hxz hyz
        ext <;> omega
      omega
    · push Not at hadj_ex
      have hempty : (latticeGraph 9).neighborFinset z ∩ splitUpperComp = ∅ := by
        ext u; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        exact fun huz hu1 ↦ hadj_ex u hu1 huz
      rw [hempty, Finset.card_empty]
      have := (isStable_iff.mp hη' z).2; omega
  have hout₂ : ∀ z : Vertex 9, z ∉ splitLowerComp →
      η' z + (((latticeGraph 9).neighborFinset z ∩ splitLowerComp).card : ℤ) ≤ 3 := by
    intro z hz
    by_cases hadj_ex : ∃ u ∈ splitLowerComp, u ∈ (latticeGraph 9).neighborFinset z
    · obtain ⟨u, hu₂, huz⟩ := hadj_ex
      have hzA : z ∈ splitGenSet := by
        rw [mem_neighborFinset_latticeGraph] at huz; rw [mem_splitGenSet]
        simp only [splitLowerComp, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff] at hu₂
        simp only [Fin.ext_iff] at huz; omega
      have hz_not_rem : z ∉ remainingCritical splitSandpile splitGenSet := by
        rw [hrem_eq, Finset.mem_union, not_or]; refine ⟨fun hz1 ↦ ?_, hz⟩
        rw [mem_neighborFinset_latticeGraph] at huz
        simp only [splitUpperComp, splitLowerComp, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff] at hz1 hu₂
        simp only [Fin.ext_iff] at huz; omega
      have hz_le2 : η' z ≤ 2 := by
        have hb : η' z ≤ 3 := (postWaveSandpile_bounds hη hA).2 z hzA
        have hne3 : η' z ≠ 3 := fun h3 ↦ hz_not_rem (mem_remainingCritical_iff.mpr ⟨hzA, h3⟩)
        omega
      have hsub : (latticeGraph 9).neighborFinset z ∩ splitLowerComp ⊆ splitLowerComp :=
        Finset.inter_subset_right
      have hcard_le1 : ((latticeGraph 9).neighborFinset z ∩ splitLowerComp).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp [splitLowerComp])
      omega
    · push Not at hadj_ex
      have hempty : (latticeGraph 9).neighborFinset z ∩ splitLowerComp = ∅ := by
        ext u; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        exact fun huz hu2 ↦ hadj_ex u hu2 huz
      rw [hempty, Finset.card_empty]
      have := (isStable_iff.mp hη' z).2; omega
  have hv₁_in1 : v₁ ∈ splitUpperComp := by simp [splitUpperComp, v₁]
  have hv₂_in2 : v₂ ∈ splitLowerComp := by simp [splitLowerComp, v₂]
  have hv₁_inA : v₁ ∈ splitGenSet := by rw [mem_splitGenSet]; decide
  have hv₂_inA : v₂ ∈ splitGenSet := by rw [mem_splitGenSet]; decide
  have hfw1 := (firstWave_and_generatorWave_eq_self hη' hA₁_gen hout₁).2 v₁ hv₁_in1
  have hfw2 := (firstWave_and_generatorWave_eq_self hη' hA₂_gen hout₂).2 v₂ hv₂_in2
  have hcard1 : splitUpperComp.card = 2 := by decide
  have hcard2 : splitLowerComp.card = 1 := by decide
  have hwave_step : ∀ v : Vertex 9, v ∈ splitGenSet → η' v = 3 →
      waveList splitSandpile v = firstWave splitSandpile v :: waveList η' v := by
    intro v hvA hv'3
    have hop := firstWaveOp_eq_addGrain_postWaveSandpile hη hA hvA
    have h4 : firstWaveOp splitSandpile v v = 4 := by
      rw [hop, addGrain_apply]; simp only [↓reduceIte]; change η' v + 1 = 4; omega
    have hbase : nextWaveBase splitSandpile v = η' := by
      ext w; rw [nextWaveBase_apply, hop, addGrain_apply]
      split_ifs with hwv
      · subst hwv; exact hv'3.symm
      · rfl
    rw [waveList_eq_of_isStable hη ((isGenerator_def _ _ ▸ hA).2.1 v hvA)]
    simp [h4, hbase]
  have hwl₁ : waveList splitSandpile v₁ =
      firstWave splitSandpile v₁ :: firstWave η' v₁ ::
        (if firstWaveOp η' v₁ v₁ = 4 then waveList (nextWaveBase η' v₁) v₁ else []) := by
    rw [hwave_step v₁ hv₁_inA ((isGenerator_def _ _ ▸ hA₁_gen).2.1 v₁ hv₁_in1),
      waveList_eq_of_isStable hη' ((isGenerator_def _ _ ▸ hA₁_gen).2.1 v₁ hv₁_in1)]
    split_ifs <;> rfl
  have hwl₂ : waveList splitSandpile v₂ =
      firstWave splitSandpile v₂ :: firstWave η' v₂ ::
        (if firstWaveOp η' v₂ v₂ = 4 then waveList (nextWaveBase η' v₂) v₂ else []) := by
    rw [hwave_step v₂ hv₂_inA ((isGenerator_def _ _ ▸ hA₂_gen).2.1 v₂ hv₂_in2),
      waveList_eq_of_isStable hη' ((isGenerator_def _ _ ▸ hA₂_gen).2.1 v₂ hv₂_in2)]
    split_ifs <;> rfl
  have hlt₁ : 1 < numWaves splitSandpile v₁ := by rw [numWaves_def, hwl₁]; simp
  have hlt₂ : 1 < numWaves splitSandpile v₂ := by rw [numWaves_def, hwl₂]; simp
  have hws₁ : waveSize splitSandpile v₁ ⟨1, hlt₁⟩ = 2 := by
    rw [waveSize_def]; simp [hwl₁, hfw1.1, hcard1]
  have hws₂ : waveSize splitSandpile v₂ ⟨1, hlt₂⟩ = 1 := by
    rw [waveSize_def]; simp [hwl₂, hfw2.1, hcard2]
  have hne12 : splitUpperComp ≠ splitLowerComp := by
    intro heq
    have : v₁ ∈ splitLowerComp := heq ▸ hv₁_in1
    simp [splitLowerComp, v₁] at this
  exact ⟨9, splitSandpile, splitGenSet, splitUpperComp, splitLowerComp, v₁, v₂,
    hη, hA, hnext, hne12, hv₁_in1, hv₂_in2, ⟨hlt₁, hws₁⟩, ⟨hlt₂, hws₂⟩⟩

/-! ### Wave-Decomposition Algorithm on the Wired Lattice and Correctness -/

/-- Directed multigraph on the wired lattice $\mathrm{Option}\,(\mathrm{Vertex}\,L)$, assigning an
edge multiplicity in $\mathbb{N}$ to each ordered pair of vertices (`none` is the sink $s$ and
`some v` is box vertex $v$). -/
abbrev AlgGraph (L : ℕ) : Type := Option (Vertex L) → Option (Vertex L) → ℕ

/-- The empty directed multigraph $E = \emptyset$ on the wired lattice. -/
def algEmptyGraph (L : ℕ) : AlgGraph L := fun _ _ ↦ 0

/-- Definitional unfolding of `algEmptyGraph`. -/
lemma algEmptyGraph_def (L : ℕ) : algEmptyGraph L = fun _ _ ↦ 0 := rfl

/-- Every edge multiplicity in `algEmptyGraph` is $0$. -/
@[simp, grind =] lemma algEmptyGraph_apply (L : ℕ) (x y : Option (Vertex L)) :
    algEmptyGraph L x y = 0 := rfl

/-- Indegree $\mathrm{indeg}(v)$ of box vertex $v$ in the directed multigraph $E$. -/
def algIndeg {L : ℕ} (E : AlgGraph L) (v : Vertex L) : ℕ :=
  ∑ x : Option (Vertex L), E x (some v)

/-- Definitional unfolding of `algIndeg`. -/
lemma algIndeg_def {L : ℕ} (E : AlgGraph L) (v : Vertex L) :
    algIndeg E v = ∑ x : Option (Vertex L), E x (some v) := rfl

/-- Every box vertex has indegree $0$ in `algEmptyGraph`. -/
@[simp, grind =] lemma algIndeg_empty {L : ℕ} (v : Vertex L) :
    algIndeg (algEmptyGraph L) v = 0 := by simp [algIndeg_def]

/-- Outdegree $\mathrm{outdeg}(v)$ of box vertex $v$ in the directed multigraph $E$. -/
def algOutdeg {L : ℕ} (E : AlgGraph L) (v : Vertex L) : ℕ :=
  ∑ y : Option (Vertex L), E (some v) y

/-- Definitional unfolding of `algOutdeg`. -/
lemma algOutdeg_def {L : ℕ} (E : AlgGraph L) (v : Vertex L) :
    algOutdeg E v = ∑ y : Option (Vertex L), E (some v) y := rfl

/-- Every box vertex has outdegree $0$ in `algEmptyGraph`. -/
@[simp, grind =] lemma algOutdeg_empty {L : ℕ} (v : Vertex L) :
    algOutdeg (algEmptyGraph L) v = 0 := by simp [algOutdeg_def]

/-- Add directed edges from box vertex $v$ to each of its wired-lattice neighbors (with sink
multiplicity `sinkEdgeMultiplicity v` to `none` and $1$ to each adjacent box vertex). -/
def algAddOutgoing {L : ℕ} (v : Vertex L) (E : AlgGraph L) : AlgGraph L :=
  fun x y ↦ E x y + if x = some v then wiredEdgeMultiplicity L (some v) y else 0

/-- Definitional unfolding of `algAddOutgoing`. -/
lemma algAddOutgoing_def {L : ℕ} (v : Vertex L) (E : AlgGraph L) :
    algAddOutgoing v E =
      fun x y ↦ E x y + if x = some v then wiredEdgeMultiplicity L (some v) y else 0 := rfl

/-- Pointwise edge-multiplicity evaluation of `algAddOutgoing`. -/
@[simp, grind =] lemma algAddOutgoing_apply {L : ℕ} (v : Vertex L) (E : AlgGraph L)
    (x y : Option (Vertex L)) :
    algAddOutgoing v E x y =
      E x y + if x = some v then wiredEdgeMultiplicity L (some v) y else 0 := rfl

/-- Adding outgoing wired-lattice edges commutes across distinct or identical source vertices. -/
theorem algAddOutgoing_comm {L : ℕ} (u v : Vertex L) (E : AlgGraph L) :
    algAddOutgoing u (algAddOutgoing v E) = algAddOutgoing v (algAddOutgoing u E) := by
  ext x y; simp only [algAddOutgoing_apply]; omega

/-- Adding outgoing wired-lattice edges from $v$ increases $\mathrm{outdeg}(v)$ by $4$ and leaves
$\mathrm{outdeg}(w)$ unchanged for all $w \ne v$. -/
theorem algOutdeg_algAddOutgoing {L : ℕ} (v : Vertex L) (E : AlgGraph L) (w : Vertex L) :
    algOutdeg (algAddOutgoing v E) w = algOutdeg E w + if w = v then 4 else 0 := by
  rw [algOutdeg_def, algOutdeg_def]
  simp only [algAddOutgoing_apply, Finset.sum_add_distrib, Option.some.injEq]
  split_ifs with hwv
  · subst hwv; rw [sum_wiredEdgeMultiplicity_some]
  · simp

/-- Adding outgoing wired-lattice edges from $v$ increases $\mathrm{indeg}(w)$ by $1$ on
`(latticeGraph L).neighborFinset v` and leaves all other box indegrees unchanged. -/
theorem algIndeg_algAddOutgoing {L : ℕ} (v : Vertex L) (E : AlgGraph L) (w : Vertex L) :
    algIndeg (algAddOutgoing v E) w =
      algIndeg E w + if w ∈ (latticeGraph L).neighborFinset v then 1 else 0 := by
  rw [algIndeg_def, algIndeg_def]
  simp only [algAddOutgoing_apply, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, wiredEdgeMultiplicity_some_some, SimpleGraph.mem_neighborFinset]

/-- Initial state $(E_0, |A|)$ obtained after adding outgoing wired-lattice edges from every vertex
$v \in A$ and setting $w' = |A|$. -/
noncomputable def algInitState {L : ℕ} (A : Finset (Vertex L)) : AlgGraph L × ℕ :=
  (A.toList.foldl (fun E v ↦ algAddOutgoing v E) (algEmptyGraph L), A.card)

/-- Definitional unfolding of `algInitState`. -/
lemma algInitState_def {L : ℕ} (A : Finset (Vertex L)) :
    algInitState A = (A.toList.foldl (fun E v ↦ algAddOutgoing v E) (algEmptyGraph L), A.card) :=
  rfl

/-- Nondeterministic single transition of the wave-expansion loop: select any vertex $v \notin A$
with $\eta(v) + \mathrm{indeg}(v) - \mathrm{outdeg}(v) \ge 4$, add outgoing wired-lattice edges from
$v$, and increment $w'$ by $1$. -/
inductive AlgStep4 {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    (AlgGraph L × ℕ) → (AlgGraph L × ℕ) → Prop
  | step {E : AlgGraph L} {w' : ℕ} (v : Vertex L) (hvA : v ∉ A)
      (hthr : 4 ≤ η v + (algIndeg E v : ℤ) - (algOutdeg E v : ℤ)) :
      AlgStep4 η A (E, w') (algAddOutgoing v E, w' + 1)

/-- Termination predicate for the wave-expansion loop: every vertex $v \notin A$ satisfies
$\eta(v) + \mathrm{indeg}(v) - \mathrm{outdeg}(v) < 4$. -/
def AlgStep4Terminal {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L))
    (st : AlgGraph L × ℕ) : Prop :=
  ∀ v : Vertex L, v ∉ A → η v + (algIndeg st.1 v : ℤ) - (algOutdeg st.1 v : ℤ) < 4

/-- Definitional unfolding of `AlgStep4Terminal`. -/
lemma algStep4Terminal_def {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L))
    (st : AlgGraph L × ℕ) :
    AlgStep4Terminal η A st =
      (∀ v : Vertex L, v ∉ A → η v + (algIndeg st.1 v : ℤ) - (algOutdeg st.1 v : ℤ) < 4) := rfl

/-- Characterization of `AlgStep4Terminal`. -/
@[simp, grind =] lemma algStep4Terminal_iff {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    {st : AlgGraph L × ℕ} :
    AlgStep4Terminal η A st ↔
      ∀ v : Vertex L, v ∉ A → η v + (algIndeg st.1 v : ℤ) - (algOutdeg st.1 v : ℤ) < 4 := Iff.rfl

/-- Updated sandpile configuration $\eta'(v) = \eta(v) + \mathrm{indeg}(v) - \mathrm{outdeg}(v)$
computed from the directed multigraph $E$ after the wave-expansion loop terminates. -/
def algStep5Sandpile {L : ℕ} (η : Sandpile L) (E : AlgGraph L) : Sandpile L :=
  fun v ↦ η v + (algIndeg E v : ℤ) - (algOutdeg E v : ℤ)

/-- Definitional unfolding of `algStep5Sandpile`. -/
lemma algStep5Sandpile_def {L : ℕ} (η : Sandpile L) (E : AlgGraph L) :
    algStep5Sandpile η E = fun v ↦ η v + (algIndeg E v : ℤ) - (algOutdeg E v : ℤ) := rfl

/-- Pointwise evaluation of `algStep5Sandpile`. -/
@[simp, grind =] lemma algStep5Sandpile_apply {L : ℕ} (η : Sandpile L) (E : AlgGraph L)
    (v : Vertex L) :
    algStep5Sandpile η E v = η v + (algIndeg E v : ℤ) - (algOutdeg E v : ℤ) := rfl

/-- Relational evaluation semantics of the wave-decomposition algorithm across all nondeterministic
choices of vertices in the wave-expansion loop and recursive component evaluations. -/
inductive AlgEvaluatesTo {L : ℕ} : Sandpile L → Finset (Vertex L) → ℝ → Prop
  | base {η : Sandpile L} {A : Finset (Vertex L)} {E : AlgGraph L} {w' : ℕ}
      (hrun : Relation.ReflTransGen (AlgStep4 η A) (algInitState A) (E, w'))
      (hterm : AlgStep4Terminal η A (E, w'))
      (hempty : (A.filter fun v ↦ algStep5Sandpile η E v = 3) = ∅) :
      AlgEvaluatesTo η A (w' : ℝ)
  | rec_step {η : Sandpile L} {A : Finset (Vertex L)} {E : AlgGraph L} {w' : ℕ}
      (hrun : Relation.ReflTransGen (AlgStep4 η A) (algInitState A) (E, w'))
      (hterm : AlgStep4Terminal η A (E, w'))
      (hne : (A.filter fun v ↦ algStep5Sandpile η E v = 3).Nonempty)
      (z : Finset (Vertex L) → ℝ)
      (hz : ∀ a ∈ connectedComponentsOf (A.filter fun v ↦ algStep5Sandpile η E v = 3),
        AlgEvaluatesTo (algStep5Sandpile η E) a (z a)) :
      AlgEvaluatesTo η A
        ((w' : ℝ) + ∑ a ∈ connectedComponentsOf (A.filter fun v ↦ algStep5Sandpile η E v = 3),
          ((a.card : ℝ) / (A.card : ℝ)) * z a)

/-! #### Multigraph Fold Invariants, Termination, and Terminal State Specification -/

private def algAddSeq {L : ℕ} (l : List (Vertex L)) (E : AlgGraph L) : AlgGraph L :=
  l.foldl (fun G v ↦ algAddOutgoing v G) E

private lemma algAddSeq_nil {L : ℕ} (E : AlgGraph L) : algAddSeq [] E = E := rfl

private lemma algAddSeq_cons {L : ℕ} (v : Vertex L) (l : List (Vertex L)) (E : AlgGraph L) :
    algAddSeq (v :: l) E = algAddSeq l (algAddOutgoing v E) := rfl

private lemma algAddSeq_append {L : ℕ} (l₁ l₂ : List (Vertex L)) (E : AlgGraph L) :
    algAddSeq (l₁ ++ l₂) E = algAddSeq l₂ (algAddSeq l₁ E) := List.foldl_append

private lemma algOutdeg_algAddSeq {L : ℕ} (l : List (Vertex L)) (E : AlgGraph L) (w : Vertex L) :
    algOutdeg (algAddSeq l E) w = algOutdeg E w + 4 * l.count w := by
  induction l generalizing E with
  | nil => simp [algAddSeq_nil]
  | cons v t ih =>
    rw [algAddSeq_cons, ih, algOutdeg_algAddOutgoing]
    by_cases hwv : w = v
    · subst hwv; simp [List.count_cons_self]; omega
    · rw [List.count_cons_of_ne (Ne.symm hwv)]; simp [hwv]

private lemma algIndeg_algAddSeq {L : ℕ} (l : List (Vertex L)) (E : AlgGraph L) (w : Vertex L) :
    algIndeg (algAddSeq l E) w =
      algIndeg E w + ∑ u ∈ (latticeGraph L).neighborFinset w, l.count u := by
  induction l generalizing E with
  | nil => simp [algAddSeq_nil]
  | cons v t ih =>
    rw [algAddSeq_cons, ih, algIndeg_algAddOutgoing]
    have hcnt : ∀ u : Vertex L, (v :: t).count u = t.count u + if u = v then 1 else 0 := fun u ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · rw [List.count_cons_of_ne (Ne.symm huv)]; simp [huv]
    simp_rw [hcnt, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hadj_iff : w ∈ (latticeGraph L).neighborFinset v ↔
        v ∈ (latticeGraph L).neighborFinset w := by
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    simp only [hadj_iff]; omega

private lemma algStep5Sandpile_algAddSeq_empty {L : ℕ} (η : Sandpile L) (l : List (Vertex L)) :
    algStep5Sandpile η (algAddSeq l (algEmptyGraph L)) = toppleSeq l η := by
  ext w
  rw [algStep5Sandpile_apply, algIndeg_algAddSeq, algOutdeg_algAddSeq, algIndeg_empty,
    algOutdeg_empty, toppleSeq_apply]
  push_cast; ring

private lemma reflTransGen_algStep4_trace {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    {st : AlgGraph L × ℕ} (h : Relation.ReflTransGen (AlgStep4 η A) (algInitState A) st) :
    ∃ r : List (Vertex L),
      st.1 = algAddSeq (A.toList ++ r) (algEmptyGraph L) ∧
      st.2 = A.card + r.length ∧
      (∀ u ∈ r, u ∉ A) ∧
      IsLegalSeq (toppleSeq A.toList η) r := by
  induction h with
  | refl =>
    exact ⟨[], by simp [algInitState_def, algAddSeq], by simp [algInitState_def],
      by simp, isLegalSeq_nil _⟩
  | @tail b c _ hstep ih =>
    obtain ⟨r, hb1, hb2, hrA, hr_leg⟩ := ih
    cases hstep with
    | @step E w' v hvA hthr =>
      dsimp only at hb1 hb2
      refine ⟨r ++ [v], ?_, ?_, ?_, ?_⟩
      · dsimp only
        rw [← List.append_assoc, algAddSeq_append, algAddSeq_cons, algAddSeq_nil, ← hb1]
      · dsimp only; rw [List.length_append, List.length_singleton, hb2]; omega
      · intro u hu
        rcases List.mem_append.mp hu with hur | huv
        · exact hrA u hur
        · rw [List.mem_singleton.mp huv]; exact hvA
      · rw [isLegalSeq_append, isLegalSeq_cons]
        refine ⟨hr_leg, ?_, isLegalSeq_nil _⟩
        rw [isLegalTopple_iff, ← toppleSeq_append, ← algStep5Sandpile_algAddSeq_empty, ← hb1,
          algStep5Sandpile_apply]
        omega

private lemma nodup_append_of_algStep4_trace {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} {r : List (Vertex L)} (hrA : ∀ u ∈ r, u ∉ A)
    (hr_leg : IsLegalSeq (toppleSeq A.toList η) r) : (A.toList ++ r).Nodup := by
  induction r using List.reverseRecOn with
  | nil => simpa using A.nodup_toList
  | append_singleton p v ih =>
    have hpA : ∀ u ∈ p, u ∉ A := fun u hu ↦ hrA u (List.mem_append_left _ hu)
    have hv_leg : IsLegalTopple (toppleSeq (A.toList ++ p) η) v := by
      obtain ⟨_, hv_cons⟩ := (isLegalSeq_append _ p [v]).mp hr_leg
      rw [toppleSeq_append]; exact ((isLegalSeq_cons _ v []).mp hv_cons).1
    have hnod_p : (A.toList ++ p).Nodup := ih hpA ((isLegalSeq_append _ p [v]).mp hr_leg).1
    have hv_not : v ∉ A.toList ++ p := by
      intro hmem
      rw [isLegalTopple_iff, toppleSeq_apply, sum_neighbor_count_eq_card_inter hnod_p v,
        list_count_eq_one_of_nodup_mem hnod_p hmem] at hv_leg
      have hdeg : ((latticeGraph L).neighborFinset v ∩ (A.toList ++ p).toFinset).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (latticeGraph_degree_le_four v)
      have hv_lt4 : η v < 4 := (isStable_iff.mp hη v).2
      omega
    rw [← List.append_assoc, List.nodup_append]
    exact ⟨hnod_p, List.nodup_singleton v, fun x hx y hy hxy ↦ by
      rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hv_not hx⟩

/-- Bounded-fuel deterministic driver for the wave-expansion loop. -/
noncomputable def algStep4Loop {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    ℕ → (AlgGraph L × ℕ) → (AlgGraph L × ℕ)
  | 0, st => st
  | k + 1, st =>
    if h : ∃ v : Vertex L, v ∉ A ∧
        4 ≤ η v + (algIndeg st.1 v : ℤ) - (algOutdeg st.1 v : ℤ) then
      algStep4Loop η A k (algAddOutgoing h.choose st.1, st.2 + 1)
    else st

/-- Deterministic execution of the wave-expansion loop starting from `algInitState A`. -/
noncomputable def algStep4Run {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    AlgGraph L × ℕ :=
  algStep4Loop η A ((exists_legalSeq_length_bound (toppleSeq A.toList η)).choose + 1)
    (algInitState A)

/-- For every sandpile $\eta$ and subset $A \subseteq V$, `algStep4Run η A` is reachable from
`algInitState A` via `AlgStep4` transitions and satisfies `AlgStep4Terminal`. -/
theorem algStep4Run_spec {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    Relation.ReflTransGen (AlgStep4 η A) (algInitState A) (algStep4Run η A) ∧
      AlgStep4Terminal η A (algStep4Run η A) := by
  set B := (exists_legalSeq_length_bound (toppleSeq A.toList η)).choose
  have hB : ∀ s : List (Vertex L), IsLegalSeq (toppleSeq A.toList η) s → s.length ≤ B :=
    (exists_legalSeq_length_bound (toppleSeq A.toList η)).choose_spec
  change Relation.ReflTransGen (AlgStep4 η A) (algInitState A)
      (algStep4Loop η A (B + 1) (algInitState A)) ∧
    AlgStep4Terminal η A (algStep4Loop η A (B + 1) (algInitState A))
  have h0 : B + 1 - ((algInitState A).2 - A.card) ≤ B + 1 := Nat.sub_le _ _
  suffices ∀ (k : ℕ) (st : AlgGraph L × ℕ),
      Relation.ReflTransGen (AlgStep4 η A) (algInitState A) st →
      B + 1 - (st.2 - A.card) ≤ k →
      Relation.ReflTransGen (AlgStep4 η A) (algInitState A) (algStep4Loop η A k st) ∧
        AlgStep4Terminal η A (algStep4Loop η A k st) from
    this (B + 1) (algInitState A) Relation.ReflTransGen.refl h0
  intro k; induction k with
  | zero =>
    intro st hrun hk
    obtain ⟨r, _, hst2, _, hr_leg⟩ := reflTransGen_algStep4_trace hrun
    have hlen := hB r hr_leg; omega
  | succ k ih =>
    intro st hrun hk
    rw [algStep4Loop]
    split_ifs with hex
    · obtain ⟨hvA, hthr⟩ := hex.choose_spec
      let st' : AlgGraph L × ℕ := (algAddOutgoing hex.choose st.1, st.2 + 1)
      have hstep : AlgStep4 η A st st' := AlgStep4.step hex.choose hvA hthr
      have hrun' := hrun.tail hstep
      obtain ⟨r, _, hst2, _, _⟩ := reflTransGen_algStep4_trace hrun
      obtain ⟨r', _, hst2', _, hr'_leg⟩ := reflTransGen_algStep4_trace hrun'
      have hlen' := hB r' hr'_leg
      have hsub : st'.2 = st.2 + 1 := rfl
      exact ih st' hrun' (by omega)
    · refine ⟨hrun, algStep4Terminal_iff.mpr fun v hvA ↦ ?_⟩
      by_contra hge; push Not at hge
      exact hex ⟨v, hvA, hge⟩

/-- Termination and fresh-vertex invariant of the wave-expansion loop: for any stable sandpile
$\eta$ and generator $A$, every reachable state has outdegrees in $\{0, 4\}$ and at most
$L^2 - |A|$ loop iterations, every `AlgStep4` transition selects a fresh vertex with
$\mathrm{outdeg}(v) = 0$ (satisfying $w' + 1 \le L^2$), and there exists a reachable terminal state
`st` with $0 < \mathrm{st}.2$. -/
theorem algStep4_terminates {L : ℕ} {η : Sandpile L} (hη : IsStable η) {A : Finset (Vertex L)}
    (hA : IsGenerator η A) :
    (∀ (E : AlgGraph L) (w' : ℕ),
      Relation.ReflTransGen (AlgStep4 η A) (algInitState A) (E, w') →
      (∀ u : Vertex L, algOutdeg E u = 0 ∨ algOutdeg E u = 4) ∧ w' - A.card ≤ L ^ 2 - A.card) ∧
    (∀ (E : AlgGraph L) (w' : ℕ) (v : Vertex L),
      Relation.ReflTransGen (AlgStep4 η A) (algInitState A) (E, w') →
      v ∉ A → 4 ≤ η v + (algIndeg E v : ℤ) - (algOutdeg E v : ℤ) →
      algOutdeg E v = 0 ∧ w' + 1 ≤ L ^ 2) ∧
    ∃ st : AlgGraph L × ℕ,
      Relation.ReflTransGen (AlgStep4 η A) (algInitState A) st ∧
        AlgStep4Terminal η A st ∧ 0 < st.2 := by
  have hrun_spec := algStep4Run_spec η A
  obtain ⟨r₀, _, hst2₀, _, _⟩ := reflTransGen_algStep4_trace hrun_spec.1
  have hcard_pos : 0 < A.card := Finset.card_pos.mpr hA.nonempty
  refine ⟨fun E w' hrun ↦ ?_, fun E w' v hrun hvA hthr ↦ ?_,
    algStep4Run η A, hrun_spec.1, hrun_spec.2, by omega⟩
  · obtain ⟨r, hE, hw', hrA, hr_leg⟩ := reflTransGen_algStep4_trace hrun
    dsimp only at hE hw'
    have hnod := nodup_append_of_algStep4_trace hη hrA hr_leg
    have hlen_le := hnod.length_le_card
    rw [card_vertex, List.length_append, Finset.length_toList] at hlen_le
    refine ⟨fun u ↦ ?_, by omega⟩
    rw [hE, algOutdeg_algAddSeq, algOutdeg_empty, zero_add]
    by_cases hum : u ∈ A.toList ++ r
    · right; rw [list_count_eq_one_of_nodup_mem hnod hum]
    · left; rw [List.count_eq_zero.mpr hum]
  · have hstep : AlgStep4 η A (E, w') (algAddOutgoing v E, w' + 1) := AlgStep4.step v hvA hthr
    have hrun' := hrun.tail hstep
    obtain ⟨r, hE, hw', hrA, hr_leg⟩ := reflTransGen_algStep4_trace hrun
    obtain ⟨r', _, hw'', hr'A, hr'_leg⟩ := reflTransGen_algStep4_trace hrun'
    dsimp only at hE hw' hw''
    have hnod' := nodup_append_of_algStep4_trace hη hr'A hr'_leg
    have hlen_le := hnod'.length_le_card
    rw [card_vertex, List.length_append, Finset.length_toList] at hlen_le
    have hv_not : v ∉ A.toList ++ r := by
      intro hmem
      have hnod := nodup_append_of_algStep4_trace hη hrA hr_leg
      have hcnt1 := list_count_eq_one_of_nodup_mem hnod hmem
      have hout4 : algOutdeg E v = 4 := by
        rw [hE, algOutdeg_algAddSeq, algOutdeg_empty, hcnt1]
      have hind_le : algIndeg E v ≤ 4 := by
        rw [hE, algIndeg_algAddSeq, algIndeg_empty, zero_add]
        have hle1 : ∀ u ∈ (latticeGraph L).neighborFinset v, (A.toList ++ r).count u ≤ 1 := by
          intro u _
          by_cases hum : u ∈ A.toList ++ r
          · exact le_of_eq (list_count_eq_one_of_nodup_mem hnod hum)
          · rw [List.count_eq_zero.mpr hum]; omega
        calc (∑ u ∈ (latticeGraph L).neighborFinset v, (A.toList ++ r).count u)
            ≤ ∑ _u ∈ (latticeGraph L).neighborFinset v, 1 := Finset.sum_le_sum hle1
          _ = (latticeGraph L).degree v := by simp
          _ ≤ 4 := latticeGraph_degree_le_four v
      have hv_lt4 : η v < 4 := (isStable_iff.mp hη v).2
      omega
    have hout0 : algOutdeg E v = 0 := by
      rw [hE, algOutdeg_algAddSeq, algOutdeg_empty, List.count_eq_zero.mpr hv_not]
    exact ⟨hout0, by omega⟩

/-- Terminal-state specification of the wave-expansion loop: for any stable sandpile $\eta$,
generator $A$, and reachable terminal state `(E, w')`, a vertex has positive outdegree in $E$ iff
it belongs to $W_A(\eta)$, $w' = w_A(\eta)$, and `algStep5Sandpile η E` equals the post-wave
sandpile $\eta^A$. -/
theorem algStep4_terminal_spec {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) {E : AlgGraph L} {w' : ℕ}
    (hrun : Relation.ReflTransGen (AlgStep4 η A) (algInitState A) (E, w'))
    (hterm : AlgStep4Terminal η A (E, w')) :
    (∀ v : Vertex L, 0 < algOutdeg E v ↔ v ∈ generatorWave η A) ∧
      w' = generatorWaveSize η A ∧
      algStep5Sandpile η E = postWaveSandpile η A := by
  obtain ⟨r, hE, hw', hrA, hr_leg⟩ := reflTransGen_algStep4_trace hrun
  dsimp only at hE hw'
  have hnod := nodup_append_of_algStep4_trace hη hrA hr_leg
  obtain ⟨v₀, hv₀⟩ := hA.nonempty
  have hv₀3 : η v₀ = 3 := (isGenerator_def η A ▸ hA).2.1 v₀ hv₀
  have hle_v₀ : ∀ z, z ≠ v₀ → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
  obtain ⟨tA, hnod_tA, hfin_tA, hleg_tA⟩ := exists_isLegalSeq_perm_of_isGenerator hA hv₀
  have hpermA : (v₀ :: tA).Perm A.toList := by
    rw [List.perm_iff_count]; intro z
    by_cases hzA : z ∈ A
    · have h1 : z ∈ v₀ :: tA := List.mem_toFinset.mp (hfin_tA.symm ▸ hzA)
      have h2 : z ∈ A.toList := Finset.mem_toList.mpr hzA
      rw [list_count_eq_one_of_nodup_mem hnod_tA h1,
        list_count_eq_one_of_nodup_mem A.nodup_toList h2]
    · have h1 : z ∉ v₀ :: tA := fun h ↦ hzA (hfin_tA ▸ List.mem_toFinset.mpr h)
      have h2 : z ∉ A.toList := by simpa using hzA
      rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
  have hperm_full : (v₀ :: (tA ++ r)).Perm (A.toList ++ r) := hpermA.append_right r
  have hr_leg_add : IsLegalSeq (toppleSeq (v₀ :: tA) (addGrain v₀ η)) r := by
    have hcongr : ∀ {ξ₁ ξ₂ : Sandpile L} {s : List (Vertex L)},
        (∀ z ∈ s, z ∉ A) → (∀ z, z ∉ A → ξ₁ z = ξ₂ z) → IsLegalSeq ξ₁ s → IsLegalSeq ξ₂ s := by
      intro ξ₁ ξ₂ s hdisj heq hs
      induction s generalizing ξ₁ ξ₂ with
      | nil => exact isLegalSeq_nil _
      | cons u q ih =>
        obtain ⟨hu_leg, hq_leg⟩ := (isLegalSeq_cons _ u q).mp hs
        have huA : u ∉ A := hdisj u List.mem_cons_self
        have hu_leg₂ : IsLegalTopple ξ₂ u := by
          rw [isLegalTopple_iff] at hu_leg ⊢; rwa [← heq u huA]
        refine (isLegalSeq_cons _ u q).mpr ⟨hu_leg₂,
          ih (fun z hz ↦ hdisj z (List.mem_cons_of_mem u hz)) (fun z hzA ↦ ?_) hq_leg⟩
        simp only [topple_apply, heq z hzA]
    refine hcongr hrA (fun z hzA ↦ ?_) hr_leg
    have hzv₀ : z ≠ v₀ := fun h ↦ hzA (h ▸ hv₀)
    rw [toppleSeq_addGrain_comm, toppleSeq_perm hpermA.symm η, addGrain_apply]
    simp [hzv₀]
  have hfull_leg : IsLegalSeq (addGrain v₀ η) (v₀ :: (tA ++ r)) := by
    have heq_l : v₀ :: (tA ++ r) = (v₀ :: tA) ++ r := rfl
    rw [heq_l, isLegalSeq_append]; exact ⟨hleg_tA, hr_leg_add⟩
  have hv₀_not : v₀ ∉ tA ++ r := by
    rw [List.mem_append, not_or]
    exact ⟨(List.nodup_cons.mp hnod_tA).1, fun hvr ↦ hrA v₀ hvr hv₀⟩
  have htAr_res : IsRestrictedLegalSeq v₀ (topple v₀ (addGrain v₀ η)) (tA ++ r) :=
    isRestrictedLegalSeq_iff.mpr ⟨((isLegalSeq_cons _ _ _).mp hfull_leg).2, hv₀_not⟩
  have hws : IsWaveSeq η v₀ (v₀ :: (tA ++ r)) := by
    rw [isWaveSeq_def]
    refine ⟨tA ++ r, rfl, ((isLegalSeq_cons _ _ _).mp hleg_tA).1, htAr_res, fun z hzv₀ ↦ ?_⟩
    rw [toppleSeq_addGrain_comm, toppleSeq_perm hperm_full η, addGrain_apply]
    simp only [hzv₀, ↓reduceIte]
    by_cases hzA : z ∈ A
    · have hz_mem : z ∈ A.toList ++ r := List.mem_append_left _ (Finset.mem_toList.mpr hzA)
      rw [toppleSeq_apply, sum_neighbor_count_eq_card_inter hnod z,
        list_count_eq_one_of_nodup_mem hnod hz_mem]
      have hz3 : η z = 3 := (isGenerator_def η A ▸ hA).2.1 z hzA
      have hdeg : ((latticeGraph L).neighborFinset z ∩ (A.toList ++ r).toFinset).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (latticeGraph_degree_le_four z)
      omega
    · have hlt4 := algStep4Terminal_iff.mp hterm z hzA
      dsimp only at hlt4
      rw [← algStep5Sandpile_apply η E z, hE, algStep5Sandpile_algAddSeq_empty] at hlt4
      omega
  have hgw_eq : generatorWave η A = (A.toList ++ r).toFinset := by
    rw [generatorWave_eq_firstWave hη hA hv₀, firstWave_eq_toFinset hv₀3 hle_v₀ hws]
    ext z; simp only [List.mem_toFinset]; exact hperm_full.mem_iff
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · rw [hE, algOutdeg_algAddSeq, algOutdeg_empty, zero_add, hgw_eq, List.mem_toFinset]
    exact ⟨fun hpos ↦ List.count_pos_iff.mp (by omega),
      fun hmem ↦ by have := List.count_pos_iff.mpr hmem; omega⟩
  · rw [generatorWaveSize_def, hgw_eq, List.toFinset_card_of_nodup hnod, List.length_append,
      Finset.length_toList, hw']
  · rw [hE, algStep5Sandpile_algAddSeq_empty, postWaveSandpile_eq_toppleSeq hnod hgw_eq.symm]

private lemma filter_postWaveSandpile_eq_remainingCritical {L : ℕ} (η : Sandpile L)
    (A : Finset (Vertex L)) :
    (A.filter fun v ↦ postWaveSandpile η A v = 3) = remainingCritical η A := by
  ext v; rw [Finset.mem_filter, mem_remainingCritical_iff]

private lemma generatorDepth_lt_of_mem_nextGenerators {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A B : Finset (Vertex L)} (hA : IsGenerator η A) (hB : B ∈ nextGenerators η A) :
    generatorDepth (postWaveSandpile η A) B < generatorDepth η A := by
  have hne : (remainingCritical η A).Nonempty := nonempty_nextGenerators_iff.mp ⟨B, hB⟩
  rw [generatorDepth_of_remainingCritical_nonempty hη hA hne]
  have hle := Finset.le_max' ((nextGenerators η A).image (generatorDepth (postWaveSandpile η A)))
    (generatorDepth (postWaveSandpile η A) B)
    (Finset.mem_image_of_mem (generatorDepth (postWaveSandpile η A)) hB)
  omega

/-- Total recursive wave-decomposition algorithm computing the conditional expected avalanche size
from `algStep4Run` and recursive calls on the connected components of critical post-wave vertices
in $A$. -/
noncomputable def avalancheAnalysisAlg {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) : ℝ :=
  let st := algStep4Run η A
  let η' := algStep5Sandpile η st.1
  let R := A.filter fun v ↦ η' v = 3
  @dite _ (IsStable η ∧ IsGenerator η A ∧ R.Nonempty) (Classical.propDecidable _)
    (fun _h ↦
      (st.2 : ℝ) + ∑ a ∈ (connectedComponentsOf R).attach,
        ((a.1.card : ℝ) / (A.card : ℝ)) * avalancheAnalysisAlg η' a.1)
    (fun _ ↦ (st.2 : ℝ))
termination_by generatorDepth η A
decreasing_by
  obtain ⟨hrun, hterm⟩ := algStep4Run_spec η A
  have hspec := algStep4_terminal_spec _h.1 _h.2.1 hrun hterm
  have hη' : η' = postWaveSandpile η A := hspec.2.2
  let b : Finset (Vertex L) := a.1
  have hb_in_R : b ∈ connectedComponentsOf R := a.2
  have hR : R = remainingCritical η A := by
    dsimp only [R]; rw [hη', filter_postWaveSandpile_eq_remainingCritical]
  have hb_mem : b ∈ nextGenerators η A := by
    rw [nextGenerators_def, ← hR]; exact hb_in_R
  change generatorDepth η' b < generatorDepth η A
  rw [hη']
  exact generatorDepth_lt_of_mem_nextGenerators _h.1 _h.2.1 hb_mem

/-- Recursive step equation of `avalancheAnalysisAlg` on any stable sandpile $\eta$ and generator
$A$. -/
theorem avalancheAnalysisAlg_eq_step {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    let st := algStep4Run η A
    let η' := algStep5Sandpile η st.1
    let R := A.filter fun v ↦ η' v = 3
    avalancheAnalysisAlg η A =
      if R.Nonempty then
        (st.2 : ℝ) + ∑ a ∈ connectedComponentsOf R,
          ((a.card : ℝ) / (A.card : ℝ)) * avalancheAnalysisAlg η' a
      else (st.2 : ℝ) := by
  dsimp only
  rw [avalancheAnalysisAlg.eq_1]
  split_ifs with hc hne hne2
  · congr 1
    exact Finset.sum_attach _ fun a ↦
      ((a.card : ℝ) / (A.card : ℝ)) *
        avalancheAnalysisAlg (algStep5Sandpile η (algStep4Run η A).1) a
  · exact False.elim (hne hc.2.2)
  · exact False.elim (hc ⟨hη, hA, hne2⟩)
  · rfl

/-- `avalancheAnalysisAlg η A` is a valid output of the nondeterministic algorithm semantics
`AlgEvaluatesTo` for every stable sandpile $\eta$ and generator $A$. -/
theorem algEvaluatesTo_avalancheAnalysisAlg {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    AlgEvaluatesTo η A (avalancheAnalysisAlg η A) := by
  suffices ∀ (k : ℕ) (ξ : Sandpile L) (C : Finset (Vertex L)),
      generatorDepth ξ C ≤ k → IsStable ξ → IsGenerator ξ C →
      AlgEvaluatesTo ξ C (avalancheAnalysisAlg ξ C) from
    this (generatorDepth η A) η A le_rfl hη hA
  intro k; induction k with
  | zero =>
    intro ξ C hk _ _
    have := one_le_generatorDepth ξ C; omega
  | succ k ih =>
    intro ξ C hk hξ hC
    obtain ⟨hrun, hterm⟩ := algStep4Run_spec ξ C
    have hspec := algStep4_terminal_spec hξ hC hrun hterm
    set st := algStep4Run ξ C
    set ξ' := algStep5Sandpile ξ st.1
    set R := C.filter fun v ↦ ξ' v = 3
    have hξ'_eq : ξ' = postWaveSandpile ξ C := hspec.2.2
    have hR_eq : R = remainingCritical ξ C := by
      dsimp only [R]; rw [hξ'_eq, filter_postWaveSandpile_eq_remainingCritical]
    have hstep_eq :
        avalancheAnalysisAlg ξ C =
          if R.Nonempty then
            (st.2 : ℝ) + ∑ a ∈ connectedComponentsOf R,
              ((a.card : ℝ) / (C.card : ℝ)) * avalancheAnalysisAlg ξ' a
          else (st.2 : ℝ) :=
      avalancheAnalysisAlg_eq_step hξ hC
    rw [hstep_eq]
    split_ifs with hne
    · have hrem_ne : (remainingCritical ξ C).Nonempty := hR_eq ▸ hne
      have hstab' : IsStable (postWaveSandpile ξ C) :=
        (isStable_postWaveSandpile_of_remainingCritical_nonempty hξ hC hrem_ne).2
      refine AlgEvaluatesTo.rec_step hrun hterm hne (avalancheAnalysisAlg ξ') fun a ha ↦ ?_
      have ha_next : a ∈ nextGenerators ξ C := by rw [nextGenerators_def, ← hR_eq]; exact ha
      have ha_gen : IsGenerator (postWaveSandpile ξ C) a :=
        isGenerator_of_mem_nextGenerators hξ hC ha_next
      have hlt := generatorDepth_lt_of_mem_nextGenerators hξ hC ha_next
      change AlgEvaluatesTo ξ' a (avalancheAnalysisAlg ξ' a)
      rw [hξ'_eq]
      exact ih (postWaveSandpile ξ C) a (by omega) hstab' ha_gen
    · have hempty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      exact AlgEvaluatesTo.base hrun hterm hempty

/-- Soundness of `AlgEvaluatesTo`: every execution of the wave-decomposition algorithm on a stable
sandpile $\eta$ and generator $A$ evaluates to `condExpAvalancheSize η A`. -/
theorem eq_condExpAvalancheSize_of_algEvaluatesTo {L : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} {w : ℝ} (hev : AlgEvaluatesTo η A w) (hη : IsStable η)
    (hA : IsGenerator η A) :
    w = condExpAvalancheSize η A := by
  induction hev with
  | @base ξ C E w' hrun hterm hempty =>
    have hspec := algStep4_terminal_spec hη hA hrun hterm
    have hrem_empty : remainingCritical ξ C = ∅ := by
      rw [← filter_postWaveSandpile_eq_remainingCritical, ← hspec.2.2, hempty]
    have hnot_ne : ¬ (remainingCritical ξ C).Nonempty := by simp [hrem_empty]
    rw [condExpAvalancheSize_generator_rec hη hA, hspec.2.1]; simp [hnot_ne]
  | @rec_step ξ C E w' hrun hterm hne z _ ih =>
    have hspec := algStep4_terminal_spec hη hA hrun hterm
    have hR_eq : (C.filter fun v ↦ algStep5Sandpile ξ E v = 3) = remainingCritical ξ C := by
      rw [hspec.2.2, filter_postWaveSandpile_eq_remainingCritical]
    have hrem_ne : (remainingCritical ξ C).Nonempty := hR_eq ▸ hne
    have hstab' : IsStable (postWaveSandpile ξ C) :=
      (isStable_postWaveSandpile_of_remainingCritical_nonempty hη hA hrem_ne).2
    have hcomp_eq : connectedComponentsOf (C.filter fun v ↦ algStep5Sandpile ξ E v = 3) =
        nextGenerators ξ C := by rw [hR_eq, nextGenerators_def]
    rw [condExpAvalancheSize_generator_rec hη hA]
    simp only [hrem_ne, ↓reduceIte, hspec.2.1, hcomp_eq]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_in : a ∈ connectedComponentsOf (C.filter fun v ↦ algStep5Sandpile ξ E v = 3) :=
      hcomp_eq.symm ▸ ha
    have ha_gen : IsGenerator (postWaveSandpile ξ C) a :=
      isGenerator_of_mem_nextGenerators hη hA ha
    have hza : z a = condExpAvalancheSize (postWaveSandpile ξ C) a := by
      rw [← hspec.2.2]
      exact ih a ha_in (hspec.2.2.symm ▸ hstab') (hspec.2.2.symm ▸ ha_gen)
    rw [hza]

/-- Total recursive wave-decomposition evaluation agrees with $\mathbb{E}[X(\eta) \mid Y \in A]$
for every stable sandpile $\eta$ and generator $A$. -/
theorem avalancheAnalysisAlg_eq_condExpAvalancheSize {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    avalancheAnalysisAlg η A = condExpAvalancheSize η A :=
  eq_condExpAvalancheSize_of_algEvaluatesTo (algEvaluatesTo_avalancheAnalysisAlg hη hA) hη hA

/-- Existence/termination theorem for `AlgEvaluatesTo`: for every stable sandpile $\eta$ and
generator $A$, the wave-decomposition algorithm terminates and evaluates to
$\mathbb{E}[X(\eta) \mid Y \in A]$. -/
theorem algEvaluatesTo_condExpAvalancheSize {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    AlgEvaluatesTo η A (condExpAvalancheSize η A) := by
  rw [← avalancheAnalysisAlg_eq_condExpAvalancheSize hη hA]
  exact algEvaluatesTo_avalancheAnalysisAlg hη hA

/-- Complete characterization of `AlgEvaluatesTo`: for every stable sandpile $\eta$ and generator
$A$, `AlgEvaluatesTo η A w` holds if and only if $w = \mathbb{E}[X(\eta) \mid Y \in A]$. -/
theorem algEvaluatesTo_iff_eq_condExpAvalancheSize {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) {w : ℝ} :
    AlgEvaluatesTo η A w ↔ w = condExpAvalancheSize η A :=
  ⟨fun hev ↦ eq_condExpAvalancheSize_of_algEvaluatesTo hev hη hA,
    fun hw ↦ hw ▸ algEvaluatesTo_condExpAvalancheSize hη hA⟩

/-! ### Boundary Counterexample for Box-Restricted Directed Edges -/

/-- Post-wave sandpile candidate obtained when outgoing edges in the auxiliary directed graph are
restricted strictly to internal box edges in $V \times V$ (omitting wired sink edges, so each
$v \in W$ has outdegree $\deg_V(v)$ instead of $4$). -/
def boxOnlyStep5Sandpile {L : ℕ} (η : Sandpile L) (W : Finset (Vertex L)) : Sandpile L :=
  fun v ↦ η v + (((latticeGraph L).neighborFinset v ∩ W).card : ℤ) -
    if v ∈ W then ((latticeGraph L).degree v : ℤ) else 0

/-- Definitional unfolding of `boxOnlyStep5Sandpile`. -/
lemma boxOnlyStep5Sandpile_def {L : ℕ} (η : Sandpile L) (W : Finset (Vertex L)) :
    boxOnlyStep5Sandpile η W = fun v ↦ η v + (((latticeGraph L).neighborFinset v ∩ W).card : ℤ) -
      if v ∈ W then ((latticeGraph L).degree v : ℤ) else 0 := rfl

/-- Pointwise evaluation of `boxOnlyStep5Sandpile`. -/
@[simp, grind =] lemma boxOnlyStep5Sandpile_apply {L : ℕ} (η : Sandpile L)
    (W : Finset (Vertex L)) (v : Vertex L) :
    boxOnlyStep5Sandpile η W v = η v + (((latticeGraph L).neighborFinset v ∩ W).card : ℤ) -
      if v ∈ W then ((latticeGraph L).degree v : ℤ) else 0 := rfl

/-- On the $3 \times 3$ lattice with the $2 \times 2$ corner generator
$A = \{(0, 0), (0, 1), (1, 0), (1, 1)\}$ and $\eta = 3 \cdot \mathbf{1}_A$, the first wave is
$W_A(\eta) = A$ (no vertex outside $A$ triggers in the wave-expansion loop), yet restricting
directed edges strictly to $V \times V$ without wired sink edges gives
$\eta'((0, 0)) = 3 \ne 1 = \eta^A((0, 0))$, leaving a spurious critical vertex $(0, 0)$ where
`remainingCritical η A = ∅`. -/
theorem boxOnlyAlg_boundary_counterexample :
    let A : Finset (Vertex 3) :=
      {((0 : Fin 3), (0 : Fin 3)), ((0 : Fin 3), (1 : Fin 3)),
       ((1 : Fin 3), (0 : Fin 3)), ((1 : Fin 3), (1 : Fin 3))}
    let η : Sandpile 3 := fun v ↦ if v ∈ A then 3 else 0
    IsStable η ∧ IsGenerator η A ∧ generatorWave η A = A ∧
      (∀ z : Vertex 3, z ∉ A →
        η z + (((latticeGraph 3).neighborFinset z ∩ A).card : ℤ) < 4) ∧
      boxOnlyStep5Sandpile η A ((0 : Fin 3), (0 : Fin 3)) = 3 ∧
      postWaveSandpile η A ((0 : Fin 3), (0 : Fin 3)) = 1 ∧
      (A.filter fun v ↦ boxOnlyStep5Sandpile η A v = 3) = {((0 : Fin 3), (0 : Fin 3))} ∧
      remainingCritical η A = ∅ := by
  dsimp only
  set A : Finset (Vertex 3) :=
    {((0 : Fin 3), (0 : Fin 3)), ((0 : Fin 3), (1 : Fin 3)),
     ((1 : Fin 3), (0 : Fin 3)), ((1 : Fin 3), (1 : Fin 3))}
  set η : Sandpile 3 := fun v ↦ if v ∈ A then 3 else 0
  have hA_sq_eq : A = squareSet 3 0 0 2 := by
    ext ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    rw [mem_squareSet]
    simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    omega
  have hA_sq : IsSquareSet 2 A := ⟨by omega, 0, 0, by omega, by omega, hA_sq_eq⟩
  have hη : IsStable η := by
    rw [isStable_iff]; intro v; simp only [η]; split_ifs <;> omega
  have hA : IsGenerator η A := by
    rw [isGenerator_def]
    exact ⟨connected_of_isSquareSet hA_sq, fun v hv ↦ by simp [η, hv],
      fun _ _ w _ hw ↦ by by_contra hnot; simp [η, hnot] at hw⟩
  have hout3 : ∀ z : Vertex 3, z ∉ A →
      η z + (((latticeGraph 3).neighborFinset z ∩ A).card : ℤ) ≤ 3 := by
    intro z hz
    have hle1 : ((latticeGraph 3).neighborFinset z ∩ A).card ≤ 1 := by
      rw [← internalDegree_def]; exact internalDegree_le_one_of_notMem hA_sq hz
    simp only [η, hz, ↓reduceIte]; omega
  have hgw : generatorWave η A = A := (firstWave_and_generatorWave_eq_self hη hA hout3).1
  have hdeg00 : (latticeGraph 3).degree ((0 : Fin 3), (0 : Fin 3)) = 2 := by
    rw [latticeGraph_degree_eq]; decide
  have hnb00 : ((latticeGraph 3).neighborFinset ((0 : Fin 3), (0 : Fin 3)) ∩ A).card = 2 := by
    have hsub : (latticeGraph 3).neighborFinset ((0 : Fin 3), (0 : Fin 3)) ⊆ A := by
      intro u hu
      rw [mem_neighborFinset_latticeGraph] at hu
      simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff] at hu ⊢
      omega
    rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree, hdeg00]
  have h00A : ((0 : Fin 3), (0 : Fin 3)) ∈ A := by simp [A]
  have hbox00 : boxOnlyStep5Sandpile η A ((0 : Fin 3), (0 : Fin 3)) = 3 := by
    rw [boxOnlyStep5Sandpile_apply, hnb00, hdeg00]; simp [η, h00A]
  have hpost00 : postWaveSandpile η A ((0 : Fin 3), (0 : Fin 3)) = 1 := by
    rw [postWaveSandpile_apply, hgw, hnb00]; simp [η, h00A]
  have hbox_flt : (A.filter fun v ↦ boxOnlyStep5Sandpile η A v = 3) =
      {((0 : Fin 3), (0 : Fin 3))} := by
    ext v
    rw [Finset.mem_filter, Finset.mem_singleton, boxOnlyStep5Sandpile_apply, latticeGraph_degree_eq]
    constructor
    · rintro ⟨hvA, h3⟩
      rcases (by simpa [A] using hvA :
          v = ((0 : Fin 3), (0 : Fin 3)) ∨ v = ((0 : Fin 3), (1 : Fin 3)) ∨
          v = ((1 : Fin 3), (0 : Fin 3)) ∨ v = ((1 : Fin 3), (1 : Fin 3))) with
        rfl | rfl | rfl | rfl
      · rfl
      · have hc : ((latticeGraph 3).neighborFinset ((0 : Fin 3), (1 : Fin 3)) ∩ A).card = 2 := by
          rw [← internalDegree_def, hA_sq_eq, internalDegree_squareSet (by omega) (by omega)
            (by rw [ ← hA_sq_eq]; exact hvA)]; decide
        simp only [η, hvA, ↓reduceIte, hc] at h3; exfalso; revert h3; decide
      · have hc : ((latticeGraph 3).neighborFinset ((1 : Fin 3), (0 : Fin 3)) ∩ A).card = 2 := by
          rw [← internalDegree_def, hA_sq_eq, internalDegree_squareSet (by omega) (by omega)
            (by rw [← hA_sq_eq]; exact hvA)]; decide
        simp only [η, hvA, ↓reduceIte, hc] at h3; exfalso; revert h3; decide
      · have hc : ((latticeGraph 3).neighborFinset ((1 : Fin 3), (1 : Fin 3)) ∩ A).card = 2 := by
          rw [← internalDegree_def, hA_sq_eq, internalDegree_squareSet (by omega) (by omega)
            (by rw [← hA_sq_eq]; exact hvA)]; decide
        simp only [η, hvA, ↓reduceIte, hc] at h3; exfalso; revert h3; decide
    · rintro rfl
      rw [← latticeGraph_degree_eq, ← boxOnlyStep5Sandpile_apply]
      exact ⟨h00A, hbox00⟩
  have hrem_empty : remainingCritical η A = ∅ := by
    ext v
    simp only [mem_remainingCritical_iff, Finset.notMem_empty, iff_false, not_and]
    intro hvA
    rw [postWaveSandpile_apply, hgw]
    have hsub : (latticeGraph 3).neighborFinset v ∩ A ⊆ A.erase v := by
      intro u hu
      obtain ⟨huv, huA⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_erase.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp huv |>.ne', huA⟩
    have hcard_le : ((latticeGraph 3).neighborFinset v ∩ A).card ≤ 3 := by
      calc ((latticeGraph 3).neighborFinset v ∩ A).card
          ≤ (A.erase v).card := Finset.card_le_card hsub
        _ = A.card - 1 := Finset.card_erase_of_mem hvA
        _ = 3 := by rw [hA_sq.card]; norm_num
    simp only [η, hvA, ↓reduceIte]; omega
  exact ⟨hη, hA, hgw, fun z hz ↦ lt_of_le_of_lt (hout3 z hz) (by omega),
    hbox00, hpost00, hbox_flt, hrem_empty⟩

end Papers.arxiv_2603_24459
