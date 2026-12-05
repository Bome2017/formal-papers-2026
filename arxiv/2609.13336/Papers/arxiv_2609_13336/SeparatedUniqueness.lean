module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth, "NOC NOC,
   who's there? Clustering systems of tree-child and normal networks", arXiv:2609.13336,
   https://arxiv.org/abs/2609.13336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth,
"NOC NOC, who's there? Clustering systems of tree-child and normal networks",
arXiv:2609.13336 (v1), https://arxiv.org/abs/2609.13336.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.13336/README.md.
-/

public import Papers.arxiv_2609_13336.SeparatedNetwork

/-!
# Uniqueness of Semi-Regular, Phylogenetic, and Separated Realizations (`arXiv:2609.13336`)

This module proves that every semi-regular, phylogenetic, and separated phylogenetic network
realizing a clustering system `ℭ` is isomorphic (via `PhylogeneticNetwork.Iso`) to the canonical
separated network `separatedNetwork hℭ`, formalizing the uniqueness part of Hellmuth et al. (2023),
Theorem 6 and Proposition 8 cited in Section 4 (Corollary 9) of Anna
Lindeberg and Marc Hellmuth, *"NOC NOC, who's there? Clustering systems of tree-child and normal
networks"* (`arXiv:2609.13336v1`).

## Main declarations

* `PhylogeneticNetwork.iso_separatedNetwork_of_isSemiRegular_isPhylogenetic_isSeparated`:
  every semi-regular, phylogenetic, and separated realization of `ℭ` is isomorphic to
  `separatedNetwork hℭ`.
* `PhylogeneticNetwork.iso_of_isSemiRegular_isPhylogenetic_isSeparated_of_clusteringSystem_eq`:
  uniqueness up to `Iso` among semi-regular, phylogenetic, and separated networks.
* `PhylogeneticNetwork.iso_of_isNormal_isPhylogenetic_isSeparated_of_clusteringSystem_eq`:
  uniqueness up to `Iso` among normal, phylogenetic, and separated networks.

## Source correspondence

`main.tex` (`arXiv:2609.13336v1`):

* Section 4 (Corollary 9, lines 543–556, invoking Hellmuth
  et al. 2023, Theorem 6 and Proposition 8):
  `iso_separatedNetwork_of_isSemiRegular_isPhylogenetic_isSeparated`,
  `iso_of_isSemiRegular_isPhylogenetic_isSeparated_of_clusteringSystem_eq`,
  `iso_of_isNormal_isPhylogenetic_isSeparated_of_clusteringSystem_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13336

open Finset Function Relation

universe u

namespace PhylogeneticNetwork

section Uniqueness

variable {X : Type u} [Fintype X]

private lemma exists_min_reachLe (N : PhylogeneticNetwork X) {S : Finset N.V} (hne : S.Nonempty)
    (hcomp : ∀ u ∈ S, ∀ v ∈ S, N.AreComparable u v) :
    ∃ b ∈ S, ∀ v ∈ S, N.ReachLe b v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨b, hbs, hbmin⟩ := ih hs fun u hu v hv ↦
        hcomp u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
      rcases hcomp a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hbs) with hab | hba
      · refine ⟨a, Finset.mem_insert_self a s, fun v hv ↦ ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact N.reachLe_refl _
        · exact hab.trans (hbmin v hvs)
      · refine ⟨b, Finset.mem_insert_of_mem hbs, fun v hv ↦ ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact hba
        · exact hbmin v hvs
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨a, Finset.mem_singleton_self a, fun v hv ↦ by
        rw [Finset.mem_singleton.mp hv]; exact N.reachLe_refl _⟩

private lemma exists_max_reachLe (N : PhylogeneticNetwork X) {S : Finset N.V} (hne : S.Nonempty)
    (hcomp : ∀ u ∈ S, ∀ v ∈ S, N.AreComparable u v) :
    ∃ t ∈ S, ∀ v ∈ S, N.ReachLe v t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨t, hts, htmax⟩ := ih hs fun u hu v hv ↦
        hcomp u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
      rcases hcomp a (Finset.mem_insert_self a s) t (Finset.mem_insert_of_mem hts) with hat | hta
      · refine ⟨t, Finset.mem_insert_of_mem hts, fun v hv ↦ ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact hat
        · exact htmax v hvs
      · refine ⟨a, Finset.mem_insert_self a s, fun v hv ↦ ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact N.reachLe_refl _
        · exact (htmax v hvs).trans hta
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨a, Finset.mem_singleton_self a, fun v hv ↦ by
        rw [Finset.mem_singleton.mp hv]; exact N.reachLe_refl _⟩

private noncomputable def clusterFiber (N : PhylogeneticNetwork X) (C : Finset X) : Finset N.V := by
  classical exact Finset.univ.filter (fun v : N.V ↦ N.cluster v = C)

private lemma mem_clusterFiber {N : PhylogeneticNetwork X} {C : Finset X} {v : N.V} :
    v ∈ clusterFiber N C ↔ N.cluster v = C := by
  classical simp [clusterFiber]

private lemma clusterFiber_nonempty {N : PhylogeneticNetwork X} {ℭ : Finset (Finset X)}
    (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) : (clusterFiber N C.1).Nonempty := by
  have hmem : C.1 ∈ N.clusteringSystem := hReal.symm ▸ C.2
  obtain ⟨v, hv⟩ := mem_clusteringSystem.mp hmem
  exact ⟨v, mem_clusterFiber.mpr hv⟩

private lemma clusterFiber_comparable {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    (C : Finset X) :
    ∀ u ∈ clusterFiber N C, ∀ v ∈ clusterFiber N C, N.AreComparable u v := by
  intro u hu v hv
  refine (hSR.2 u v).mpr (Or.inl ?_)
  rw [mem_clusterFiber.mp hu, mem_clusterFiber.mp hv]

private noncomputable def botFiber (N : PhylogeneticNetwork X) (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) : N.V :=
  (exists_min_reachLe N (clusterFiber_nonempty hReal C) (clusterFiber_comparable hSR C.1)).choose

private lemma botFiber_cluster {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) :
    N.cluster (botFiber N hSR hReal C) = C.1 :=
  mem_clusterFiber.mp
    (exists_min_reachLe N (clusterFiber_nonempty hReal C)
      (clusterFiber_comparable hSR C.1)).choose_spec.1

private lemma botFiber_le {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) {v : N.V}
    (hv : N.cluster v = C.1) : N.ReachLe (botFiber N hSR hReal C) v :=
  (exists_min_reachLe N (clusterFiber_nonempty hReal C)
    (clusterFiber_comparable hSR C.1)).choose_spec.2 v (mem_clusterFiber.mpr hv)

private noncomputable def topFiber (N : PhylogeneticNetwork X) (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) : N.V :=
  (exists_max_reachLe N (clusterFiber_nonempty hReal C) (clusterFiber_comparable hSR C.1)).choose

private lemma topFiber_cluster {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) :
    N.cluster (topFiber N hSR hReal C) = C.1 :=
  mem_clusterFiber.mp
    (exists_max_reachLe N (clusterFiber_nonempty hReal C)
      (clusterFiber_comparable hSR C.1)).choose_spec.1

private lemma le_topFiber {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) {v : N.V}
    (hv : N.cluster v = C.1) : N.ReachLe v (topFiber N hSR hReal C) :=
  (exists_max_reachLe N (clusterFiber_nonempty hReal C)
    (clusterFiber_comparable hSR C.1)).choose_spec.2 v (mem_clusterFiber.mpr hv)

private lemma cluster_eq_of_unique_child {N : PhylogeneticNetwork X} {u w : N.V}
    (huw : N.digraph.Adj u w) (huniq : ∀ w' : N.V, N.digraph.Adj u w' → w' = w) :
    N.cluster u = N.cluster w := by
  refine Subset.antisymm (fun x hx ↦ ?_) (cluster_mono (ReachLe.of_adj huw))
  rw [mem_cluster, reachLe_iff] at hx ⊢
  rcases reflTransGen_iff_eq_or_transGen.mp hx with rfl | htr
  · exact False.elim (N.isSink_leaf x w huw)
  · obtain ⟨w', huw', hw'x⟩ := TransGen.head'_iff.mp htr
    exact (huniq w' huw') ▸ hw'x

private lemma outDegree_botFiber_ne_one {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) :
    N.digraph.outDegree (botFiber N hSR hReal C) ≠ 1 := by
  intro hdeg
  have hpos : 0 < N.digraph.outDegree (botFiber N hSR hReal C) := by omega
  obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp hpos
  have hle1 : (N.digraph.outNeighborSet (botFiber N hSR hReal C)).ncard ≤ 1 := by
    rw [← Digraph.outDegree_def, hdeg]
  have huniq : ∀ w' : N.V, N.digraph.Adj (botFiber N hSR hReal C) w' → w' = w := fun w' hw' ↦
    (Set.ncard_le_one_iff (Set.toFinite _)).mp hle1 hw' hw
  have hcw : N.cluster w = C.1 :=
    (cluster_eq_of_unique_child hw huniq).symm.trans (botFiber_cluster hSR hReal C)
  have hbw : N.ReachLe (botFiber N hSR hReal C) w := botFiber_le hSR hReal C hcw
  have hwb : N.ReachLe w (botFiber N hSR hReal C) := ReachLe.of_adj hw
  exact N.isAcyclic.isLoopless.ne_of_adj hw (hbw.antisymm hwb)

private lemma outDegree_eq_one_of_ne_botFiber {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) {v : N.V}
    (hv : N.cluster v = C.1) (hne : v ≠ botFiber N hSR hReal C) :
    N.digraph.outDegree v = 1 ∧ ∃ w : N.V, N.digraph.Adj v w ∧ N.cluster w = C.1 ∧
      ∀ w' : N.V, N.digraph.Adj v w' → w' = w := by
  have htr : TransGen N.digraph.Adj v (botFiber N hSR hReal C) :=
    (reflTransGen_iff_eq_or_transGen.mp (botFiber_le hSR hReal C hv)).resolve_left hne.symm
  obtain ⟨w₀, hvw₀, hw₀b⟩ := TransGen.head'_iff.mp htr
  have hcw₀ : N.cluster w₀ = C.1 := Subset.antisymm
    (hv ▸ cluster_mono (ReachLe.of_adj hvw₀))
    (botFiber_cluster hSR hReal C ▸ cluster_mono hw₀b)
  have huniq : ∀ w' : N.V, N.digraph.Adj v w' → w' = w₀ := by
    intro w' hvw'
    have hsub : N.cluster w' ⊆ N.cluster w₀ := by
      rw [hcw₀, ← hv]
      exact cluster_mono (ReachLe.of_adj hvw')
    have hcomp : N.AreComparable w' w₀ := (hSR.2 w' w₀).mpr (Or.inl hsub)
    rcases hcomp with hw'w₀ | hw₀w'
    · rcases hSR.1.eq_or_eq_of_adj_of_reachLe hvw' hw'w₀ (ReachLe.of_adj hvw₀) with rfl | rfl
      · exact False.elim (N.isAcyclic.isLoopless.ne_of_adj hvw₀ rfl)
      · rfl
    · rcases hSR.1.eq_or_eq_of_adj_of_reachLe hvw₀ hw₀w' (ReachLe.of_adj hvw') with rfl | rfl
      · exact False.elim (N.isAcyclic.isLoopless.ne_of_adj hvw' rfl)
      · rfl
  have hset : N.digraph.outNeighborSet v = {w₀} := by
    ext w'
    rw [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]
    exact ⟨huniq w', fun h ↦ h ▸ hvw₀⟩
  refine ⟨?_, w₀, hvw₀, hcw₀, huniq⟩
  rw [Digraph.outDegree_def, hset, Set.ncard_singleton]

private lemma inDegree_eq_one_of_ne_topFiber {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) {v : N.V}
    (hv : N.cluster v = C.1) (hne : v ≠ topFiber N hSR hReal C) :
    N.digraph.inDegree v = 1 ∧ ∃ u : N.V, N.digraph.Adj u v ∧ N.cluster u = C.1 ∧
      ∀ u' : N.V, N.digraph.Adj u' v → u' = u := by
  have htr : TransGen N.digraph.Adj (topFiber N hSR hReal C) v :=
    (reflTransGen_iff_eq_or_transGen.mp (le_topFiber hSR hReal C hv)).resolve_left hne
  obtain ⟨u₀, htu₀, hu₀v⟩ := TransGen.tail'_iff.mp htr
  have hcu₀ : N.cluster u₀ = C.1 := Subset.antisymm
    (topFiber_cluster hSR hReal C ▸ cluster_mono htu₀)
    (hv ▸ cluster_mono (ReachLe.of_adj hu₀v))
  have huniq : ∀ u' : N.V, N.digraph.Adj u' v → u' = u₀ := by
    intro u' hu'v
    have hsub : N.cluster u₀ ⊆ N.cluster u' := by
      rw [hcu₀, ← hv]
      exact cluster_mono (ReachLe.of_adj hu'v)
    have hcomp : N.AreComparable u' u₀ := (hSR.2 u' u₀).mpr (Or.inr hsub)
    rcases hcomp with hu'u₀ | hu₀u'
    · rcases hSR.1.eq_or_eq_of_adj_of_reachLe hu₀v (ReachLe.of_adj hu'v) hu'u₀ with rfl | rfl
      · rfl
      · exact False.elim (N.isAcyclic.isLoopless.ne_of_adj hu'v rfl)
    · rcases hSR.1.eq_or_eq_of_adj_of_reachLe hu'v (ReachLe.of_adj hu₀v) hu₀u' with rfl | rfl
      · rfl
      · exact False.elim (N.isAcyclic.isLoopless.ne_of_adj hu₀v rfl)
  have hset : N.digraph.inNeighborSet v = {u₀} := by
    ext u'
    rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
    exact ⟨huniq u', fun h ↦ h ▸ hu₀v⟩
  refine ⟨?_, u₀, hu₀v, hcu₀, huniq⟩
  rw [Digraph.inDegree_def, hset, Set.ncard_singleton]

private lemma eq_topFiber_or_eq_botFiber {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    (hPhyl : N.IsPhylogenetic) {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ)
    (C : {C : Finset X // C ∈ ℭ}) {v : N.V} (hv : N.cluster v = C.1) :
    v = topFiber N hSR hReal C ∨ v = botFiber N hSR hReal C := by
  by_contra hnot
  rw [not_or] at hnot
  have hout := (outDegree_eq_one_of_ne_botFiber hSR hReal C hv hnot.2).1
  have hin := (inDegree_eq_one_of_ne_topFiber hSR hReal C hv hnot.1).1
  exact hPhyl v ⟨hout, hin.le⟩

private lemma adj_topFiber_botFiber_of_ne {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    (hPhyl : N.IsPhylogenetic) {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ)
    (C : {C : Finset X // C ∈ ℭ}) (hne : topFiber N hSR hReal C ≠ botFiber N hSR hReal C) :
    N.digraph.Adj (topFiber N hSR hReal C) (botFiber N hSR hReal C) := by
  obtain ⟨-, w, htw, hcw, -⟩ :=
    outDegree_eq_one_of_ne_botFiber hSR hReal C (topFiber_cluster hSR hReal C) hne
  rcases eq_topFiber_or_eq_botFiber hSR hPhyl hReal C hcw with htop | hbot
  · exact False.elim (N.isAcyclic.isLoopless.ne_of_adj htw htop.symm)
  · exact hbot ▸ htw

private lemma adj_interFiber_iff {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) {A B : {C : Finset X // C ∈ ℭ}}
    (hAB : A ≠ B) {u v : N.V} (hu : N.cluster u = A.1) (hv : N.cluster v = B.1) :
    N.digraph.Adj u v ↔
      u = botFiber N hSR hReal A ∧ v = topFiber N hSR hReal B ∧ CoversIn ℭ A.1 B.1 := by
  constructor
  · intro hadj
    have hu_eq : u = botFiber N hSR hReal A := by
      by_contra hne
      obtain ⟨-, w, -, hcw, huniq⟩ := outDegree_eq_one_of_ne_botFiber hSR hReal A hu hne
      have hvw : v = w := huniq v hadj
      exact hAB (Subtype.ext (hu.symm.trans (hu.trans ((hcw.symm.trans (hvw ▸ hv))))))
    have hv_eq : v = topFiber N hSR hReal B := by
      by_contra hne
      obtain ⟨-, w, -, hcw, huniq⟩ := inDegree_eq_one_of_ne_topFiber hSR hReal B hv hne
      have huw : u = w := huniq u hadj
      exact hAB (Subtype.ext (hu.symm.trans (huw ▸ hcw)))
    have hBA_ss : B.1 ⊂ A.1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hAB (Subtype.ext heq.symm)⟩
      exact hv ▸ hu ▸ cluster_mono (ReachLe.of_adj hadj)
    refine ⟨hu_eq, hv_eq, hBA_ss, ?_⟩
    rintro ⟨C, hC, hBC, hCA⟩
    let w : N.V := botFiber N hSR hReal ⟨C, hC⟩
    have hcw : N.cluster w = C := botFiber_cluster hSR hReal ⟨C, hC⟩
    have hwu : N.ReachLe w u := by
      rcases (hSR.2 w u).mpr (Or.inl (hcw.symm ▸ hu.symm ▸ hCA.subset)) with hwu | huw
      · exact hwu
      · exact False.elim (hCA.2 (hu ▸ hcw ▸ cluster_mono huw))
    have hvw : N.ReachLe v w := by
      rcases (hSR.2 v w).mpr (Or.inl (hv.symm ▸ hcw.symm ▸ hBC.subset)) with hvw | hwv
      · exact hvw
      · exact False.elim (hBC.2 (hcw ▸ hv ▸ cluster_mono hwv))
    rcases hSR.1.eq_or_eq_of_adj_of_reachLe hadj hvw hwu with rfl | rfl
    · exact hCA.ne (hcw.symm.trans hu)
    · exact hBC.ne (hv.symm.trans hcw)
  · rintro ⟨rfl, rfl, hcov⟩
    have hne : botFiber N hSR hReal A ≠ topFiber N hSR hReal B := fun h ↦
      hcov.1.ne ((topFiber_cluster hSR hReal B).symm.trans
        ((congrArg N.cluster h).symm.trans (botFiber_cluster hSR hReal A)))
    have hle : N.ReachLe (topFiber N hSR hReal B) (botFiber N hSR hReal A) := by
      rcases (hSR.2 (topFiber N hSR hReal B) (botFiber N hSR hReal A)).mpr
          (Or.inl (topFiber_cluster hSR hReal B ▸ botFiber_cluster hSR hReal A ▸ hcov.1.subset))
          with h1 | h2
      · exact h1
      · exact False.elim (hcov.1.2 (botFiber_cluster hSR hReal A ▸
          topFiber_cluster hSR hReal B ▸ cluster_mono h2))
    have htr : TransGen N.digraph.Adj (botFiber N hSR hReal A) (topFiber N hSR hReal B) :=
      (reflTransGen_iff_eq_or_transGen.mp hle).resolve_left hne.symm
    obtain ⟨w, hbw, hwt⟩ := TransGen.head'_iff.mp htr
    have hw_mem : N.cluster w ∈ ℭ := hReal ▸ N.cluster_mem_clusteringSystem w
    have hw_sub_A : N.cluster w ⊆ A.1 :=
      botFiber_cluster hSR hReal A ▸ cluster_mono (ReachLe.of_adj hbw)
    have B_sub_hw : B.1 ⊆ N.cluster w :=
      topFiber_cluster hSR hReal B ▸ cluster_mono hwt
    have hw_ne_A : N.cluster w ≠ A.1 := by
      intro hcw
      have hbw_le : N.ReachLe (botFiber N hSR hReal A) w := botFiber_le hSR hReal A hcw
      have heq : w = botFiber N hSR hReal A := (ReachLe.of_adj hbw).antisymm hbw_le
      exact N.isAcyclic.isLoopless.ne_of_adj hbw heq.symm
    have hw_ss_A : N.cluster w ⊂ A.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hw_sub_A, hw_ne_A⟩
    have hw_eq_B : N.cluster w = B.1 := by
      rcases eq_or_ssubset_of_subset B_sub_hw with heq | hss
      · exact heq.symm
      · exact False.elim (hcov.2 ⟨N.cluster w, hw_mem, hss, hw_ss_A⟩)
    have hwt_le : N.ReachLe w (topFiber N hSR hReal B) := le_topFiber hSR hReal B hw_eq_B
    have heq : w = topFiber N hSR hReal B := hwt_le.antisymm hwt
    exact heq ▸ hbw

private lemma inDegree_topFiber_eq {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    {ℭ : Finset (Finset X)} (hReal : N.Realizes ℭ) (B : {C : Finset X // C ∈ ℭ}) :
    N.digraph.inDegree (topFiber N hSR hReal B) = (coverParents ℭ B.1).card := by
  classical
  rw [@Digraph.inDegree_eq_card_filter _ _ N.digraph (Classical.decRel _)]
  refine Finset.card_bij (fun u _ ↦ N.cluster u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hu_mem : N.cluster u ∈ ℭ := hReal ▸ N.cluster_mem_clusteringSystem u
    let A : {C : Finset X // C ∈ ℭ} := ⟨N.cluster u, hu_mem⟩
    have hAB : A ≠ B := by
      intro heq
      have hle := le_topFiber hSR hReal B (congrArg Subtype.val heq)
      have hut : u = topFiber N hSR hReal B := hle.antisymm (ReachLe.of_adj hu.2)
      exact N.isAcyclic.isLoopless.ne_of_adj hu.2 hut
    have hcov := ((adj_interFiber_iff hSR hReal hAB rfl
      (topFiber_cluster hSR hReal B)).mp hu.2).2.2
    exact mem_coverParents.mpr ⟨hu_mem, hcov⟩
  · intro u₁ hu₁ u₂ hu₂ hEq
    rw [Finset.mem_filter] at hu₁ hu₂
    have hu₁_mem : N.cluster u₁ ∈ ℭ := hReal ▸ N.cluster_mem_clusteringSystem u₁
    have hu₂_mem : N.cluster u₂ ∈ ℭ := hReal ▸ N.cluster_mem_clusteringSystem u₂
    let A₁ : {C : Finset X // C ∈ ℭ} := ⟨N.cluster u₁, hu₁_mem⟩
    let A₂ : {C : Finset X // C ∈ ℭ} := ⟨N.cluster u₂, hu₂_mem⟩
    have hAB₁ : A₁ ≠ B := by
      intro heq
      have hle := le_topFiber hSR hReal B (congrArg Subtype.val heq)
      exact N.isAcyclic.isLoopless.ne_of_adj hu₁.2 (hle.antisymm (ReachLe.of_adj hu₁.2))
    have hAB₂ : A₂ ≠ B := by
      intro heq
      have hle := le_topFiber hSR hReal B (congrArg Subtype.val heq)
      exact N.isAcyclic.isLoopless.ne_of_adj hu₂.2 (hle.antisymm (ReachLe.of_adj hu₂.2))
    have hu₁_eq := ((adj_interFiber_iff hSR hReal hAB₁ rfl
      (topFiber_cluster hSR hReal B)).mp hu₁.2).1
    have hu₂_eq := ((adj_interFiber_iff hSR hReal hAB₂ rfl
      (topFiber_cluster hSR hReal B)).mp hu₂.2).1
    have hA_eq : A₁ = A₂ := Subtype.ext hEq
    exact hu₁_eq.trans ((congrArg (botFiber N hSR hReal) hA_eq).trans hu₂_eq.symm)
  · intro P hP
    obtain ⟨hPℭ, hcov⟩ := mem_coverParents.mp hP
    let A : {C : Finset X // C ∈ ℭ} := ⟨P, hPℭ⟩
    have hAB : A ≠ B := fun h ↦ hcov.1.ne (congrArg Subtype.val h).symm
    have hadj : N.digraph.Adj (botFiber N hSR hReal A) (topFiber N hSR hReal B) :=
      (adj_interFiber_iff hSR hReal hAB (botFiber_cluster hSR hReal A)
        (topFiber_cluster hSR hReal B)).mpr ⟨rfl, rfl, hcov⟩
    exact ⟨botFiber N hSR hReal A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
      botFiber_cluster hSR hReal A⟩

private lemma topFiber_ne_botFiber_iff {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular)
    (hPhyl : N.IsPhylogenetic) (hSep : N.IsSeparated) {ℭ : Finset (Finset X)}
    (hReal : N.Realizes ℭ) (C : {C : Finset X // C ∈ ℭ}) :
    topFiber N hSR hReal C ≠ botFiber N hSR hReal C ↔ IsClusterReticulation ℭ C.1 := by
  rw [isClusterReticulation_iff, ← inDegree_topFiber_eq hSR hReal C]
  constructor
  · intro hne
    have hout := (outDegree_eq_one_of_ne_botFiber hSR hReal C
      (topFiber_cluster hSR hReal C) hne).1
    by_contra hle
    exact hPhyl (topFiber N hSR hReal C) ⟨hout, Nat.le_of_not_lt hle⟩
  · intro hin hEq
    have hout : N.digraph.outDegree (topFiber N hSR hReal C) = 1 := hSep _ hin
    rw [hEq] at hout
    exact outDegree_botFiber_ne_one hSR hReal C hout

/-- Any semi-regular, phylogenetic, and separated network `N` realizing a clustering system `ℭ` is
isomorphic to `separatedNetwork hℭ`. -/
theorem iso_separatedNetwork_of_isSemiRegular_isPhylogenetic_isSeparated
    {N : PhylogeneticNetwork X} (hSR : N.IsSemiRegular) (hPhyl : N.IsPhylogenetic)
    (hSep : N.IsSeparated) {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ)
    (hReal : N.Realizes ℭ) : Nonempty (N.Iso (separatedNetwork hℭ)) := by
  let φ : SeparatedVertex ℭ → N.V :=
    fun v ↦ if v.1.2 then topFiber N hSR hReal v.1.1 else botFiber N hSR hReal v.1.1
  have hφ_low : ∀ C : {C : Finset X // C ∈ ℭ},
      φ (lowVertex C) = botFiber N hSR hReal C := fun _ ↦ rfl
  have hφ_top : ∀ C : {C : Finset X // C ∈ ℭ},
      φ (topVertex C) = topFiber N hSR hReal C := by
    intro C
    by_cases hret : IsClusterReticulation ℭ C.1
    · simp [φ, (topVertex_fst_snd_eq_true_iff C).mpr hret]
    · have heq : topFiber N hSR hReal C = botFiber N hSR hReal C := by
        by_contra hne
        exact hret ((topFiber_ne_botFiber_iff hSR hPhyl hSep hReal C).mp hne)
      rw [(topVertex_eq_lowVertex_iff C).mpr hret, hφ_low, heq]
  have hφ_cluster : ∀ v : SeparatedVertex ℭ, N.cluster (φ v) = v.1.1.1 := by
    intro v
    cases hb : v.1.2
    · simp [φ, hb, botFiber_cluster]
    · simp [φ, hb, topFiber_cluster]
  have hinj : Function.Injective φ := by
    intro u v hEq
    have hC : u.1.1 = v.1.1 := by
      have hc := congrArg N.cluster hEq
      rw [hφ_cluster u, hφ_cluster v] at hc
      exact Subtype.ext hc
    cases hu : u.1.2 <;> cases hv : v.1.2
    · exact SeparatedVertex.ext hC (hu.trans hv.symm)
    · exfalso
      have hret := isClusterReticulation_of_snd_eq_true hv
      have hne := (topFiber_ne_botFiber_iff hSR hPhyl hSep hReal v.1.1).mpr hret
      simp only [φ, hu, hv, Bool.false_eq_true, ↓reduceIte] at hEq
      exact hne ((congrArg (botFiber N hSR hReal) hC.symm).trans hEq).symm
    · exfalso
      have hret := isClusterReticulation_of_snd_eq_true hu
      have hne := (topFiber_ne_botFiber_iff hSR hPhyl hSep hReal u.1.1).mpr hret
      simp only [φ, hu, hv, Bool.false_eq_true, ↓reduceIte] at hEq
      exact hne (hEq.trans (congrArg (botFiber N hSR hReal) hC.symm))
    · exact SeparatedVertex.ext hC (hu.trans hv.symm)
  have hsurj : Function.Surjective φ := by
    intro w
    let C : {C : Finset X // C ∈ ℭ} :=
      ⟨N.cluster w, hReal ▸ N.cluster_mem_clusteringSystem w⟩
    rcases eq_topFiber_or_eq_botFiber hSR hPhyl hReal C rfl with htop | hbot
    · exact ⟨topVertex C, (hφ_top C).trans htop.symm⟩
    · exact ⟨lowVertex C, (hφ_low C).trans hbot.symm⟩
  have hmap_rel : ∀ u v : SeparatedVertex ℭ,
      N.digraph.Adj (φ u) (φ v) ↔ (separatedDigraph ℭ).Adj u v := by
    intro u v
    by_cases hC : u.1.1 = v.1.1
    · constructor
      · intro hadj
        have hne : φ u ≠ φ v := N.isAcyclic.isLoopless.ne_of_adj hadj
        have hret : IsClusterReticulation ℭ u.1.1.1 := by
          by_contra hnot
          have hu_f := u.2.resolve_right hnot
          have hv_f := v.2.resolve_right (hC ▸ hnot)
          have hu_eq : φ u = botFiber N hSR hReal u.1.1 := by simp [φ, hu_f]
          have hv_eq : φ v = botFiber N hSR hReal u.1.1 := by simp [φ, hv_f, hC]
          exact hne (hu_eq.trans hv_eq.symm)
        have hf_ne := (topFiber_ne_botFiber_iff hSR hPhyl hSep hReal u.1.1).mpr hret
        have hu_t : u.1.2 = true := by
          by_contra hu_f
          have hu_false : u.1.2 = false := Bool.eq_false_iff.mpr hu_f
          have hv_true : v.1.2 = true := by
            by_contra hv_f
            have hv_false : v.1.2 = false := Bool.eq_false_iff.mpr hv_f
            have hEq : φ u = φ v := by simp [φ, hu_false, hv_false, hC]
            exact hne hEq
          have hu_eq : φ u = botFiber N hSR hReal u.1.1 := by simp [φ, hu_false]
          have hv_eq : φ v = topFiber N hSR hReal u.1.1 := by simp [φ, hv_true, hC]
          rw [hu_eq, hv_eq] at hadj
          have hadj_tb := adj_topFiber_botFiber_of_ne hSR hPhyl hReal u.1.1 hf_ne
          exact N.isAcyclic _ ((TransGen.single hadj).tail hadj_tb)
        have hv_f : v.1.2 = false := by
          by_contra hv_t
          have hv_true : v.1.2 = true := Bool.eq_true_of_not_eq_false hv_t
          have hEq : φ u = φ v := by simp [φ, hu_t, hv_true, hC]
          exact hne hEq
        exact Or.inl ⟨hC, hu_t, hv_f⟩
      · rintro (⟨-, hu_t, hv_f⟩ | ⟨-, -, hcov⟩)
        · have hret := isClusterReticulation_of_snd_eq_true hu_t
          have hf_ne := (topFiber_ne_botFiber_iff hSR hPhyl hSep hReal u.1.1).mpr hret
          have hu_eq : φ u = topFiber N hSR hReal u.1.1 := by simp [φ, hu_t]
          have hv_eq : φ v = botFiber N hSR hReal u.1.1 := by simp [φ, hv_f, hC]
          rw [hu_eq, hv_eq]
          exact adj_topFiber_botFiber_of_ne hSR hPhyl hReal u.1.1 hf_ne
        · exact False.elim (hcov.1.ne (congrArg Subtype.val hC).symm)
    · rw [adj_interFiber_iff hSR hReal hC (hφ_cluster u) (hφ_cluster v), separatedDigraph_adj]
      have hu_iff : φ u = botFiber N hSR hReal u.1.1 ↔ u.1.2 = false := by
        cases hb : u.1.2
        · simp [φ, hb]
        · have hret := isClusterReticulation_of_snd_eq_true hb
          have hne := (topFiber_ne_botFiber_iff hSR hPhyl hSep hReal u.1.1).mpr hret
          simp [φ, hb, hne]
      have hv_iff : φ v = topFiber N hSR hReal v.1.1 ↔ v = topVertex v.1.1 := by
        rw [eq_topVertex_iff]
        cases hb : v.1.2
        · have hiff : ¬ IsClusterReticulation ℭ v.1.1.1 ↔
              botFiber N hSR hReal v.1.1 = topFiber N hSR hReal v.1.1 := by
            rw [← topFiber_ne_botFiber_iff hSR hPhyl hSep hReal v.1.1, not_not, eq_comm]
          simp [φ, hb, hiff]
        · simp [φ, hb]
      rw [hu_iff, hv_iff]
      constructor
      · exact fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1, h2, h3⟩
      · rintro (⟨h1, -⟩ | ⟨h1, h2, h3⟩)
        · exact False.elim (hC h1)
        · exact ⟨h1, h2, h3⟩
  let e : SeparatedVertex ℭ ≃ N.V := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  let ψ : (separatedNetwork hℭ).Iso N :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_rel_iff' := fun {a b} ↦ hmap_rel a b
      map_leaf := fun x ↦ by
        change φ (lowVertex ⟨{x}, hℭ.singleton_mem x⟩) = N.leaf x
        rw [hφ_low]
        exact N.eq_leaf_of_reachLe_leaf
          (botFiber_le hSR hReal ⟨{x}, hℭ.singleton_mem x⟩ (N.cluster_leaf x)) }
  exact ⟨ψ.symm⟩

/-- Any two semi-regular, phylogenetic, and separated phylogenetic networks on `X` with the same
clustering system are isomorphic. -/
theorem iso_of_isSemiRegular_isPhylogenetic_isSeparated_of_clusteringSystem_eq
    {N₁ N₂ : PhylogeneticNetwork X} (hSR₁ : N₁.IsSemiRegular) (hPhyl₁ : N₁.IsPhylogenetic)
    (hSep₁ : N₁.IsSeparated) (hSR₂ : N₂.IsSemiRegular) (hPhyl₂ : N₂.IsPhylogenetic)
    (hSep₂ : N₂.IsSeparated) (hC : N₁.clusteringSystem = N₂.clusteringSystem) :
    Nonempty (N₁.Iso N₂) := by
  have hℭ : IsClusteringSystem N₁.clusteringSystem :=
    ⟨N₁.univ_mem_clusteringSystem, N₁.empty_notMem_clusteringSystem,
      N₁.singleton_mem_clusteringSystem⟩
  obtain ⟨ψ₁⟩ := iso_separatedNetwork_of_isSemiRegular_isPhylogenetic_isSeparated
    hSR₁ hPhyl₁ hSep₁ hℭ rfl
  obtain ⟨ψ₂⟩ := iso_separatedNetwork_of_isSemiRegular_isPhylogenetic_isSeparated
    hSR₂ hPhyl₂ hSep₂ hℭ hC.symm
  exact ⟨ψ₁.trans ψ₂.symm⟩

/-- Any two normal, phylogenetic, and separated phylogenetic networks on `X` with the same
clustering system are isomorphic. -/
theorem iso_of_isNormal_isPhylogenetic_isSeparated_of_clusteringSystem_eq
    {N₁ N₂ : PhylogeneticNetwork X} (hN₁ : N₁.IsNormal) (hPhyl₁ : N₁.IsPhylogenetic)
    (hSep₁ : N₁.IsSeparated) (hN₂ : N₂.IsNormal) (hPhyl₂ : N₂.IsPhylogenetic)
    (hSep₂ : N₂.IsSeparated) (hC : N₁.clusteringSystem = N₂.clusteringSystem) :
    Nonempty (N₁.Iso N₂) :=
  iso_of_isSemiRegular_isPhylogenetic_isSeparated_of_clusteringSystem_eq
    hN₁.isSemiRegular hPhyl₁ hSep₁ hN₂.isSemiRegular hPhyl₂ hSep₂ hC

end Uniqueness

end PhylogeneticNetwork

end Papers.arxiv_2609_13336
