module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyun Zhang, Zhen Yang, Haozhao Wang, Ru
   Zhang, Yongfeng Huang, "EnCAgg: Enhanced Clustering Aggregation for Robust Federated Learning
   against Dynamic Model Poisoning", arXiv:2605.22506, https://arxiv.org/abs/2605.22506.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style

/-!
# DBSCAN Density-Reachability Clustering for EnCAgg

This module formalizes Section 4.2.3 ("Density-based Clustering", `main.tex:216-230`) and the
root-pair cluster-coherence property (`main.tex:264`) of Zhang, Yang, Wang, Zhang, and Huang,
*EnCAgg: Enhanced Clustering Aggregation for Robust Federated Learning against Dynamic Model
Poisoning* (`arXiv:2605.22506`).

All definitions and theorems are proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2605_22506.epsNeighbors`, `Papers.arxiv_2605_22506.isCorePoint`:
  DBSCAN `ε`-neighborhood and core-point predicate (`main.tex:227`).
* `Papers.arxiv_2605_22506.directlyDensityReachable`, `Papers.arxiv_2605_22506.densityReachable`,
  `Papers.arxiv_2605_22506.coreAdj`, `Papers.arxiv_2605_22506.coreConnected`:
  DBSCAN density-reachability and core-point connectivity relations.
* `Papers.arxiv_2605_22506.DBSCANResult`, `Papers.arxiv_2605_22506.dbscan`:
  full DBSCAN clustering pass returning clusters, noise labels, and cluster mean centers
  (`main.tex:216-230`).

## Main results

* `Papers.arxiv_2605_22506.root_pair_mem_epsNeighbors`: mutual `ε`-reachability of the root pair
  (`main.tex:264`).
* `Papers.arxiv_2605_22506.dbscan_label_core_eq_iff`: two core points share a cluster label iff
  they are `coreConnected`.
* `Papers.arxiv_2605_22506.dbscan_label_eq_none_iff`,
  `Papers.arxiv_2605_22506.dbscan_isolated_eq_none`: characterization of DBSCAN noise points
  (`main.tex:227`).
* `Papers.arxiv_2605_22506.dbscan_cluster_nonempty`,
  `Papers.arxiv_2605_22506.dbscan_card_partition`: non-emptiness of clusters and exact partition
  identity `n = |N| + ∑ |C_k|` (`main.tex:224`).
* `Papers.arxiv_2605_22506.dbscan_mem_cluster_density_reachable`,
  `Papers.arxiv_2605_22506.dbscan_root_pair_same_label_of_core`: density-reachability of every
  clustered point and root-pair same-cluster coherence (`main.tex:264`).
-/

public section

open Finset

namespace Papers.arxiv_2605_22506

section DBSCAN

/-- DBSCAN `ε`-neighborhood `{j | ‖g j - g i‖ ≤ ε}` (`main.tex:227`). -/
noncomputable def epsNeighbors {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (i : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ ‖g j - g i‖ ≤ ε) (Classical.decPred _) Finset.univ

/-- DBSCAN core-point condition: at least `minSamples` points lie within radius `ε`
(`main.tex:227`). -/
def isCorePoint {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i : Fin n) : Prop :=
  minSamples ≤ (epsNeighbors g ε i).card

/-- Characterization of `isCorePoint`. -/
theorem isCorePoint_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i : Fin n) :
    isCorePoint g ε minSamples i ↔ minSamples ≤ (epsNeighbors g ε i).card :=
  Iff.rfl

/-- Membership in `epsNeighbors g ε i`. -/
theorem mem_epsNeighbors_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (i j : Fin n) :
    j ∈ epsNeighbors g ε i ↔ ‖g j - g i‖ ≤ ε := by
  classical
  simp [epsNeighbors]

/-- **Root-pair mutual `ε`-reachability** (`main.tex:264`):
when `ε = ‖g r₁ - g r₂‖`, the two root benign gradients lie in each other's `ε`-neighborhoods. -/
theorem root_pair_mem_epsNeighbors {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (r₁ r₂ : Fin n) :
    r₂ ∈ epsNeighbors g ‖g r₁ - g r₂‖ r₁ ∧ r₁ ∈ epsNeighbors g ‖g r₁ - g r₂‖ r₂ := by
  rw [mem_epsNeighbors_iff, mem_epsNeighbors_iff, norm_sub_rev]
  exact ⟨le_rfl, le_rfl⟩

/-- Direct density-reachability: `j` lies in the `ε`-neighborhood of core point `i`. -/
def directlyDensityReachable {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i j : Fin n) : Prop :=
  isCorePoint g ε minSamples i ∧ j ∈ epsNeighbors g ε i

/-- Density-reachability: reflexive-transitive closure of `directlyDensityReachable`
(`main.tex:218-227`). -/
def densityReachable {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (directlyDensityReachable g ε minSamples) i j

/-- Symmetric core-point adjacency: both `i` and `j` are core points within distance `ε`. -/
def coreAdj {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i j : Fin n) : Prop :=
  isCorePoint g ε minSamples i ∧ isCorePoint g ε minSamples j ∧ ‖g j - g i‖ ≤ ε

/-- Characterization of `coreAdj`. -/
theorem coreAdj_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i j : Fin n) :
    coreAdj g ε minSamples i j ↔
      isCorePoint g ε minSamples i ∧ isCorePoint g ε minSamples j ∧ ‖g j - g i‖ ≤ ε :=
  Iff.rfl

theorem coreAdj_symm {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n} (h : coreAdj g ε minSamples i j) :
    coreAdj g ε minSamples j i :=
  ⟨h.2.1, h.1, by simpa [norm_sub_rev] using h.2.2⟩

/-- Core-connectivity: `i` and `j` are core points connected by a chain of `coreAdj` steps. -/
def coreConnected {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i j : Fin n) : Prop :=
  isCorePoint g ε minSamples i ∧ isCorePoint g ε minSamples j ∧
    Relation.ReflTransGen (coreAdj g ε minSamples) i j

/-- Characterization of `coreConnected`. -/
theorem coreConnected_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i j : Fin n) :
    coreConnected g ε minSamples i j ↔
      isCorePoint g ε minSamples i ∧ isCorePoint g ε minSamples j ∧
        Relation.ReflTransGen (coreAdj g ε minSamples) i j :=
  Iff.rfl

theorem coreConnected_refl {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i : Fin n} (hi : isCorePoint g ε minSamples i) :
    coreConnected g ε minSamples i i :=
  ⟨hi, hi, Relation.ReflTransGen.refl⟩

private lemma reflTransGen_coreAdj_symm {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n}
    (h : Relation.ReflTransGen (coreAdj g ε minSamples) i j) :
    Relation.ReflTransGen (coreAdj g ε minSamples) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (coreAdj_symm g ε minSamples hstep)) ih

theorem coreConnected_symm {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n} (h : coreConnected g ε minSamples i j) :
    coreConnected g ε minSamples j i :=
  ⟨h.2.1, h.1, reflTransGen_coreAdj_symm g ε minSamples h.2.2⟩

theorem coreConnected_trans {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j k : Fin n}
    (h₁ : coreConnected g ε minSamples i j) (h₂ : coreConnected g ε minSamples j k) :
    coreConnected g ε minSamples i k :=
  ⟨h₁.1, h₂.2.1, Relation.ReflTransGen.trans h₁.2.2 h₂.2.2⟩

private lemma reflTransGen_coreAdj_imp_densityReachable {n : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (minSamples : ℕ) {i j : Fin n}
    (hrt : Relation.ReflTransGen (coreAdj g ε minSamples) i j) :
    densityReachable g ε minSamples i j := by
  induction hrt with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ⟨hstep.1, (mem_epsNeighbors_iff g ε _ _).mpr hstep.2.2⟩

/-- Every `coreConnected` pair is density-reachable. -/
theorem coreConnected_imp_densityReachable {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n} (h : coreConnected g ε minSamples i j) :
    densityReachable g ε minSamples i j :=
  reflTransGen_coreAdj_imp_densityReachable g ε minSamples h.2.2

/-- Core-connected component of `i : Fin n`. -/
noncomputable def coreComponent {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ coreConnected g ε minSamples i j) (Classical.decPred _)
    Finset.univ

theorem mem_coreComponent_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i j : Fin n) :
    j ∈ coreComponent g ε minSamples i ↔ coreConnected g ε minSamples i j := by
  classical
  simp [coreComponent]

/-- Canonical minimum-index representative of the core-connected component of `i`. -/
noncomputable def coreRep {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i : Fin n) : Fin n :=
  @dite (Fin n) (coreComponent g ε minSamples i).Nonempty (Classical.propDecidable _)
    (fun h ↦ (coreComponent g ε minSamples i).min' h) (fun _ ↦ i)

theorem coreComponent_eq_of_coreConnected {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n} (hij : coreConnected g ε minSamples i j) :
    coreComponent g ε minSamples i = coreComponent g ε minSamples j := by
  ext k
  rw [mem_coreComponent_iff, mem_coreComponent_iff]
  exact ⟨fun hik ↦ coreConnected_trans g ε minSamples (coreConnected_symm g ε minSamples hij) hik,
    fun hjk ↦ coreConnected_trans g ε minSamples hij hjk⟩

theorem coreRep_mem_coreComponent {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i : Fin n} (hi : isCorePoint g ε minSamples i) :
    coreRep g ε minSamples i ∈ coreComponent g ε minSamples i := by
  have hne : (coreComponent g ε minSamples i).Nonempty :=
    ⟨i, (mem_coreComponent_iff g ε minSamples i i).mpr (coreConnected_refl g ε minSamples hi)⟩
  unfold coreRep
  split_ifs
  exact Finset.min'_mem _ hne

theorem coreConnected_coreRep {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i : Fin n} (hi : isCorePoint g ε minSamples i) :
    coreConnected g ε minSamples i (coreRep g ε minSamples i) :=
  (mem_coreComponent_iff g ε minSamples i _).mp (coreRep_mem_coreComponent g ε minSamples hi)

theorem coreRep_eq_of_coreConnected {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n} (hij : coreConnected g ε minSamples i j) :
    coreRep g ε minSamples i = coreRep g ε minSamples j := by
  have heq := coreComponent_eq_of_coreConnected g ε minSamples hij
  have hnei : (coreComponent g ε minSamples i).Nonempty :=
    ⟨i, (mem_coreComponent_iff g ε minSamples i i).mpr (coreConnected_refl g ε minSamples hij.1)⟩
  have hnej : (coreComponent g ε minSamples j).Nonempty :=
    ⟨j, (mem_coreComponent_iff g ε minSamples j j).mpr (coreConnected_refl g ε minSamples hij.2.1)⟩
  unfold coreRep
  split_ifs
  simp only [heq]

theorem coreConnected_of_coreRep_eq {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n} (hi : isCorePoint g ε minSamples i)
    (hj : isCorePoint g ε minSamples j)
    (heq : coreRep g ε minSamples i = coreRep g ε minSamples j) :
    coreConnected g ε minSamples i j := by
  have h₁ := coreConnected_coreRep g ε minSamples hi
  have h₂ := coreConnected_coreRep g ε minSamples hj
  rw [heq] at h₁
  exact coreConnected_trans g ε minSamples h₁ (coreConnected_symm g ε minSamples h₂)

theorem coreRep_le_of_coreConnected {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n} (hij : coreConnected g ε minSamples i j) :
    coreRep g ε minSamples i ≤ j := by
  have hne : (coreComponent g ε minSamples i).Nonempty :=
    ⟨i, (mem_coreComponent_iff g ε minSamples i i).mpr (coreConnected_refl g ε minSamples hij.1)⟩
  unfold coreRep
  split_ifs
  exact Finset.min'_le _ _ ((mem_coreComponent_iff g ε minSamples i j).mpr hij)

/-- Set of canonical cluster representatives produced by DBSCAN. -/
noncomputable def dbscanCoreReps {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) : Finset (Fin n) :=
  (@Finset.filter (Fin n) (isCorePoint g ε minSamples) (Classical.decPred _)
    Finset.univ).image (coreRep g ε minSamples)

/-- Membership in `dbscanCoreReps`. -/
theorem mem_dbscanCoreReps_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (r : Fin n) :
    r ∈ dbscanCoreReps g ε minSamples ↔
      ∃ i : Fin n, isCorePoint g ε minSamples i ∧ coreRep g ε minSamples i = r := by
  classical
  simp [dbscanCoreReps]

/-- Number of clusters `c` detected by DBSCAN (`main.tex:223`). -/
noncomputable abbrev dbscanNumClusters {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) : ℕ :=
  (dbscanCoreReps g ε minSamples).card

theorem mem_dbscanCoreReps {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i : Fin n} (hi : isCorePoint g ε minSamples i) :
    coreRep g ε minSamples i ∈ dbscanCoreReps g ε minSamples :=
  (mem_dbscanCoreReps_iff g ε minSamples _).mpr ⟨i, hi, rfl⟩

/-- Cluster index `Fin (dbscanNumClusters g ε minSamples)` of a core point `i`. -/
noncomputable def dbscanCoreLabel {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i : Fin n) (hi : isCorePoint g ε minSamples i) :
    Fin (dbscanNumClusters g ε minSamples) :=
  ((dbscanCoreReps g ε minSamples).orderIsoOfFin rfl).symm
    ⟨coreRep g ε minSamples i, mem_dbscanCoreReps g ε minSamples hi⟩

/-- Core points within `ε` of `j` (used to assign border points in DBSCAN). -/
noncomputable def dbscanCoreNeighbors {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (j : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ isCorePoint g ε minSamples i ∧ j ∈ epsNeighbors g ε i)
    (Classical.decPred _) Finset.univ

theorem mem_dbscanCoreNeighbors_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (j i : Fin n) :
    i ∈ dbscanCoreNeighbors g ε minSamples j ↔
      isCorePoint g ε minSamples i ∧ j ∈ epsNeighbors g ε i := by
  classical
  simp [dbscanCoreNeighbors]

/-- DBSCAN point-wise cluster assignment (`some k` for cluster `k`, `none` for noise `-1`,
`main.tex:216-230`): core points take their core-component label, non-core points within `ε` of
some core point are assigned to the smallest-index reaching core point's cluster, and all remaining
points are labeled noise (`none`). -/
noncomputable def dbscanLabel {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (j : Fin n) :
    Option (Fin (dbscanNumClusters g ε minSamples)) :=
  @dite _ (isCorePoint g ε minSamples j) (Classical.propDecidable _)
    (fun hj ↦ some (dbscanCoreLabel g ε minSamples j hj))
    (fun _ ↦
      @dite _ (dbscanCoreNeighbors g ε minSamples j).Nonempty (Classical.propDecidable _)
        (fun hreach ↦
          let i₀ := (dbscanCoreNeighbors g ε minSamples j).min' hreach
          have hi₀ : isCorePoint g ε minSamples i₀ :=
            ((mem_dbscanCoreNeighbors_iff g ε minSamples j i₀).mp
              (Finset.min'_mem _ hreach)).1
          some (dbscanCoreLabel g ε minSamples i₀ hi₀))
        (fun _ ↦ none))

private lemma dbscanLabel_of_core {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {j : Fin n} (hj : isCorePoint g ε minSamples j) :
    dbscanLabel g ε minSamples j = some (dbscanCoreLabel g ε minSamples j hj) := by
  simp [dbscanLabel, hj]

private lemma dbscanLabel_of_border {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {j : Fin n} (hj : ¬ isCorePoint g ε minSamples j)
    (hreach : (dbscanCoreNeighbors g ε minSamples j).Nonempty) :
    let i₀ := (dbscanCoreNeighbors g ε minSamples j).min' hreach
    have hi₀ : isCorePoint g ε minSamples i₀ :=
      ((mem_dbscanCoreNeighbors_iff g ε minSamples j i₀).mp (Finset.min'_mem _ hreach)).1
    dbscanLabel g ε minSamples j = some (dbscanCoreLabel g ε minSamples i₀ hi₀) := by
  simp [dbscanLabel, hj, hreach]

private lemma dbscanLabel_of_noise {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {j : Fin n} (hj : ¬ isCorePoint g ε minSamples j)
    (hreach : ¬ (dbscanCoreNeighbors g ε minSamples j).Nonempty) :
    dbscanLabel g ε minSamples j = none := by
  simp [dbscanLabel, hj, hreach]

/-- Output of the DBSCAN clustering pass (`main.tex:220-227`): number of clusters `c`, cluster/noise
labels (`some k` or `none`), and cluster mean centers `C_k`. -/
structure DBSCANResult (n : ℕ) where
  /-- Number of clusters `c`. -/
  numClusters : ℕ
  /-- Point label (`some k` for cluster `k`, `none` for noise `-1`). -/
  label : Fin n → Option (Fin numClusters)
  /-- Mean center of each cluster (`main.tex:227`). -/
  centers : Fin numClusters → EuclideanSpace ℝ (Fin 2)

/-- Benign cluster `C_benign = {i | label i = lBenign}` (Algorithm 1 line 12, `main.tex:257`). -/
def benignCluster {n c : ℕ} (label : Fin n → Option (Fin c))
    (lBenign : Option (Fin c)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ label i = lBenign

/-- Membership in `benignCluster`. -/
theorem mem_benignCluster_iff {n c : ℕ} (label : Fin n → Option (Fin c))
    (lBenign : Option (Fin c)) (i : Fin n) :
    i ∈ benignCluster label lBenign ↔ label i = lBenign := by
  simp [benignCluster]

/-- Noise set `N = {i | label i = none}` (`main.tex:224, 259`). -/
def noiseSet {n c : ℕ} (label : Fin n → Option (Fin c)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ label i = none

/-- Membership in `noiseSet`. -/
theorem mem_noiseSet_iff {n c : ℕ} (label : Fin n → Option (Fin c)) (i : Fin n) :
    i ∈ noiseSet label ↔ label i = none := by
  simp [noiseSet]

/-- **DBSCAN Density-Based Clustering Pass** (`main.tex:216-230`):
clusters projected gradients `{g₁, …, g_n}` into `c` density-reachable clusters and noise `N`, and
computes the mean center of each cluster. -/
noncomputable def dbscan {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) : DBSCANResult n where
  numClusters := dbscanNumClusters g ε minSamples
  label := dbscanLabel g ε minSamples
  centers := fun k ↦
    let C := benignCluster (dbscanLabel g ε minSamples) (some k)
    (1 / (C.card : ℝ)) • ∑ i ∈ C, g i

/-- Number of clusters returned by `dbscan` equals `(dbscanCoreReps g ε minSamples).card`. -/
theorem dbscan_numClusters_eq {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) :
    (dbscan g ε minSamples).numClusters = (dbscanCoreReps g ε minSamples).card := by
  unfold dbscan
  rfl

/-- Any core point `i` receives a cluster label `some _` from `dbscan`. -/
theorem dbscan_label_core_isSome {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i : Fin n} (hi : isCorePoint g ε minSamples i) :
    ∃ k : Fin (dbscan g ε minSamples).numClusters,
      (dbscan g ε minSamples).label i = some k :=
  ⟨dbscanCoreLabel g ε minSamples i hi, dbscanLabel_of_core g ε minSamples hi⟩

theorem dbscanCoreLabel_eq_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n} (hi : isCorePoint g ε minSamples i)
    (hj : isCorePoint g ε minSamples j) :
    dbscanCoreLabel g ε minSamples i hi = dbscanCoreLabel g ε minSamples j hj ↔
      coreConnected g ε minSamples i j := by
  dsimp only [dbscanCoreLabel]
  rw [(((dbscanCoreReps g ε minSamples).orderIsoOfFin rfl).symm).injective.eq_iff]
  simp only [Subtype.mk.injEq]
  exact ⟨coreConnected_of_coreRep_eq g ε minSamples hi hj,
    coreRep_eq_of_coreConnected g ε minSamples⟩

theorem dbscanCoreLabel_lt_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n} (hi : isCorePoint g ε minSamples i)
    (hj : isCorePoint g ε minSamples j) :
    dbscanCoreLabel g ε minSamples i hi < dbscanCoreLabel g ε minSamples j hj ↔
      coreRep g ε minSamples i < coreRep g ε minSamples j := by
  dsimp only [dbscanCoreLabel]
  exact (((dbscanCoreReps g ε minSamples).orderIsoOfFin rfl).symm).lt_iff_lt

/-- Two core points receive the same `dbscan` label iff they are `coreConnected`. -/
theorem dbscan_label_core_eq_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) {i j : Fin n} (hi : isCorePoint g ε minSamples i)
    (hj : isCorePoint g ε minSamples j) :
    (dbscan g ε minSamples).label i = (dbscan g ε minSamples).label j ↔
      coreConnected g ε minSamples i j := by
  change dbscanLabel g ε minSamples i = dbscanLabel g ε minSamples j ↔ _
  rw [dbscanLabel_of_core g ε minSamples hi, dbscanLabel_of_core g ε minSamples hj,
    Option.some.injEq]
  exact dbscanCoreLabel_eq_iff g ε minSamples hi hj

/-- Characterization of DBSCAN noise points (`main.tex:227`): a point is labeled noise (`none`)
iff it is neither a core point nor within `ε` of any core point. -/
theorem dbscan_label_eq_none_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (j : Fin n) :
    (dbscan g ε minSamples).label j = none ↔
      ¬ isCorePoint g ε minSamples j ∧
        ∀ i : Fin n, isCorePoint g ε minSamples i → j ∉ epsNeighbors g ε i := by
  change dbscanLabel g ε minSamples j = none ↔ _
  by_cases hj : isCorePoint g ε minSamples j
  · rw [dbscanLabel_of_core g ε minSamples hj]
    simp [hj]
  · by_cases hreach : (dbscanCoreNeighbors g ε minSamples j).Nonempty
    · rw [dbscanLabel_of_border g ε minSamples hj hreach]
      simp only [reduceCtorEq, false_iff, not_and, not_forall, not_not]
      intro _
      rcases hreach with ⟨i, hi⟩
      have hi' := (mem_dbscanCoreNeighbors_iff g ε minSamples j i).mp hi
      exact ⟨i, hi'.1, hi'.2⟩
    · rw [dbscanLabel_of_noise g ε minSamples hj hreach]
      simp only [true_iff]
      refine ⟨hj, fun i hi hmem ↦ hreach ⟨i, ?_⟩⟩
      exact (mem_dbscanCoreNeighbors_iff g ε minSamples j i).mpr ⟨hi, hmem⟩

/-- An isolated point (`2 ≤ minSamples` and no distinct point within `ε`) is labeled noise by
DBSCAN (`main.tex:227`). -/
theorem dbscan_isolated_eq_none {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) {minSamples : ℕ} (hm : 2 ≤ minSamples) {j : Fin n}
    (hiso : ∀ i : Fin n, i ≠ j → ε < ‖g j - g i‖) :
    (dbscan g ε minSamples).label j = none := by
  rw [dbscan_label_eq_none_iff]
  have hcard_le : (epsNeighbors g ε j).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rw [mem_epsNeighbors_iff] at ha hb
    have ha_eq : a = j := by
      by_contra hne
      have hlt := hiso a hne
      rw [norm_sub_rev] at hlt
      linarith
    have hb_eq : b = j := by
      by_contra hne
      have hlt := hiso b hne
      rw [norm_sub_rev] at hlt
      linarith
    rw [ha_eq, hb_eq]
  refine ⟨fun hcore ↦ by unfold isCorePoint at hcore; omega, fun i hi hmem ↦ ?_⟩
  rw [mem_epsNeighbors_iff] at hmem
  by_cases hij : i = j
  · subst hij
    unfold isCorePoint at hi
    omega
  · linarith [hiso i hij]

/-- Every cluster returned by `dbscan` is nonempty. -/
theorem dbscan_cluster_nonempty {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (k : Fin (dbscan g ε minSamples).numClusters) :
    (benignCluster (dbscan g ε minSamples).label (some k)).Nonempty := by
  let r := ((dbscanCoreReps g ε minSamples).orderIsoOfFin rfl) k
  rcases (mem_dbscanCoreReps_iff g ε minSamples r.1).mp r.2 with ⟨i, hi, hi_rep⟩
  refine ⟨i, (mem_benignCluster_iff _ _ _).mpr ?_⟩
  change dbscanLabel g ε minSamples i = some k
  rw [dbscanLabel_of_core g ε minSamples hi]
  apply congrArg some
  dsimp only [dbscanCoreLabel]
  have hsub :
      (⟨coreRep g ε minSamples i, mem_dbscanCoreReps g ε minSamples hi⟩ :
        dbscanCoreReps g ε minSamples) = r :=
    Subtype.ext hi_rep
  rw [hsub]
  exact ((dbscanCoreReps g ε minSamples).orderIsoOfFin rfl).symm_apply_apply k

/-- Partition cardinality identity for DBSCAN (`main.tex:224`):
`n = |N| + ∑_{k=0}^{c-1} |C_k|`. -/
theorem dbscan_card_partition {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) :
    (noiseSet (dbscan g ε minSamples).label).card +
        ∑ k : Fin (dbscan g ε minSamples).numClusters,
          (benignCluster (dbscan g ε minSamples).label (some k)).card = n := by
  have hcard_part :
      (noiseSet (dbscan g ε minSamples).label).card +
          (Finset.univ.filter fun i : Fin n ↦
            ((dbscan g ε minSamples).label i).isSome).card = n := by
    have hdisj :
        Disjoint (noiseSet (dbscan g ε minSamples).label)
          (Finset.univ.filter fun i : Fin n ↦ ((dbscan g ε minSamples).label i).isSome) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [mem_noiseSet_iff] at hi1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi2
      rw [hi1] at hi2
      simp at hi2
    have hunion :
        noiseSet (dbscan g ε minSamples).label ∪
            (Finset.univ.filter fun i : Fin n ↦
              ((dbscan g ε minSamples).label i).isSome) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, mem_noiseSet_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      cases (dbscan g ε minSamples).label i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum_clusters :
      ∑ k : Fin (dbscan g ε minSamples).numClusters,
          (benignCluster (dbscan g ε minSamples).label (some k)).card =
        (Finset.univ.filter fun i : Fin n ↦
          ((dbscan g ε minSamples).label i).isSome).card := by
    have hbi :
        (Finset.univ.filter fun i : Fin n ↦ ((dbscan g ε minSamples).label i).isSome) =
          Finset.univ.biUnion fun k : Fin (dbscan g ε minSamples).numClusters ↦
            benignCluster (dbscan g ε minSamples).label (some k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        mem_benignCluster_iff]
      cases h : (dbscan g ε minSamples).label i with
      | none => simp
      | some k => simp
    rw [hbi, Finset.card_biUnion]
    intro a _ b _ hab
    change Disjoint (benignCluster (dbscan g ε minSamples).label (some a))
      (benignCluster (dbscan g ε minSamples).label (some b))
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [mem_benignCluster_iff] at hi1 hi2
    rw [hi1] at hi2
    exact hab (Option.some.inj hi2)
  rw [hsum_clusters, hcard_part]

/-- Every point assigned to cluster `some k` by `dbscan` is directly density-reachable from a core
point in cluster `some k` (for `0 ≤ ε`). -/
theorem dbscan_mem_cluster_density_reachable {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (hε : 0 ≤ ε) (minSamples : ℕ) {j : Fin n}
    {k : Fin (dbscan g ε minSamples).numClusters}
    (hj : (dbscan g ε minSamples).label j = some k) :
    ∃ i : Fin n, (dbscan g ε minSamples).label i = some k ∧
      directlyDensityReachable g ε minSamples i j := by
  change dbscanLabel g ε minSamples j = some k at hj
  by_cases hcore : isCorePoint g ε minSamples j
  · refine ⟨j, ?_, hcore, (mem_epsNeighbors_iff g ε j j).mpr (by simpa using hε)⟩
    exact hj
  · by_cases hreach : (dbscanCoreNeighbors g ε minSamples j).Nonempty
    · let i₀ := (dbscanCoreNeighbors g ε minSamples j).min' hreach
      have hi₀_mem := (mem_dbscanCoreNeighbors_iff g ε minSamples j i₀).mp
        (Finset.min'_mem _ hreach)
      refine ⟨i₀, ?_, hi₀_mem⟩
      change dbscanLabel g ε minSamples i₀ = some k
      rw [dbscanLabel_of_core g ε minSamples hi₀_mem.1]
      rw [dbscanLabel_of_border g ε minSamples hcore hreach] at hj
      exact hj
    · rw [dbscanLabel_of_noise g ε minSamples hcore hreach] at hj
      simp at hj

/-- **Root-Pair Same-Cluster Theorem** (`main.tex:264`):
when `ε = ‖g r₁ - g r₂‖` and both root clients are DBSCAN core points, `dbscan` necessarily assigns
them to the same cluster `some l`. -/
theorem dbscan_root_pair_same_label_of_core {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (minSamples : ℕ) {r₁ r₂ : Fin n}
    (h₁ : isCorePoint g ‖g r₁ - g r₂‖ minSamples r₁)
    (h₂ : isCorePoint g ‖g r₁ - g r₂‖ minSamples r₂) :
    ∃ l : Fin (dbscan g ‖g r₁ - g r₂‖ minSamples).numClusters,
      (dbscan g ‖g r₁ - g r₂‖ minSamples).label r₁ = some l ∧
        (dbscan g ‖g r₁ - g r₂‖ minSamples).label r₂ = some l := by
  have hconn : coreConnected g ‖g r₁ - g r₂‖ minSamples r₁ r₂ :=
    ⟨h₁, h₂, Relation.ReflTransGen.single ⟨h₁, h₂, by rw [norm_sub_rev]⟩⟩
  have heq := (dbscan_label_core_eq_iff g ‖g r₁ - g r₂‖ minSamples h₁ h₂).mpr hconn
  rcases dbscan_label_core_isSome g ‖g r₁ - g r₂‖ minSamples h₁ with ⟨l, hl⟩
  exact ⟨l, hl, heq.symm.trans hl⟩

attribute [nolint defsWithUnderscore] epsNeighbors isCorePoint directlyDensityReachable
  densityReachable coreAdj coreConnected coreComponent coreRep dbscanCoreReps
  dbscanNumClusters dbscanCoreLabel dbscanCoreNeighbors dbscanLabel
  DBSCANResult.numClusters DBSCANResult.label DBSCANResult.centers benignCluster
  noiseSet dbscan

end DBSCAN

end Papers.arxiv_2605_22506
