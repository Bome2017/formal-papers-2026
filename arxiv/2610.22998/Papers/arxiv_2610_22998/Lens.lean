module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Kumar, Nandyala Hemachandra, "A Label
   Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution",
   arXiv:2610.22998 (v1), https://arxiv.org/abs/2610.22998. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22998.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators

/-!
# LENS: Leave-one-out Entropy Node Screening and Relabeling

Formalization of the Leave-one-out Entropy Node Screening (`LENS`) framework from Kumar and
Hemachandra (`arXiv:2610.22998v1`), including leave-one-out NLD and entropy via vertex removal,
`LENS(Sum)` and `LENS(Vote)` screening with boundary-entropy filtering, clean/noisy partitioning,
secondary-prediction relabeling, and boundary false-positive / noisy-node witnesses.

## Main declarations

- **Leave-one-out NLD & entropy (`sec:identify_noisy`, `fig:algo_lens`)**:
  `leaveOneOutDegree`, `leaveOneOutClassCount`, `leaveOneOutNldVec`, `leaveOneOutNldPMF`,
  `nodeEntropy`, `leaveOneOutEntropy`, `leaveOneOutEntropyDiff`, and the induced-subgraph
  identification `classCount_induce_ne_eq` / `nodeEntropy_induce_ne_eq`.
- **LENS screening & partition (`sec:identify_noisy`, `sec:high_fp`, `fig:algo_lens`)**:
  `lensSumScore`, `lensVoteScore`, `lensNoisyPredicate`, `lensNoisySet`, `lensCleanSet`,
  `lensCleanSet_disjoint_lensNoisySet`, and `lensCleanSet_union_lensNoisySet`.
- **Relabeling (`tab:relabeling_comparison`, `fig:algo_lens`)**:
  `argmaxLabel`, `secondArgmaxLabel`, `lensRelabel`, `lensRelabel_ne_of_ne`,
  `augmentedLabels`, `cleanLabeledSet`, `relabeledNoisySet`, and `augmentedTrainSet`.
- **Boundary & noisy-node properties (`sec:high_fp`)**:
  `leaveOneOutEntropyDiff_pos_of_singleton_outlier`, `lens_boundary_false_positive_witness`, and
  `lens_noisy_detection_witness`.

## Source correspondence

Read against `log_2026.tex` (`arXiv:2610.22998v1`) and
`figures/LENS_algo.drawio.pdf`:
- Section 4.1 (`sec:identify_noisy`): `leaveOneOutEntropyDiff`, `lensSumScore`, `lensVoteScore`,
  `lensCleanSet`, `lensNoisySet`.
- Section 4.2.1 (`sec:high_fp`): boundary entropy guard `nodeEntropy G y v < t` in
  `lensNoisyPredicate`, `lens_boundary_false_positive_witness`.
- Section 5.4 (`tab:relabeling_comparison`) and `fig:algo_lens`: `argmaxLabel`, `secondArgmaxLabel`,
  `lensRelabel`, `augmentedTrainSet`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal
open Finset InformationTheory

namespace Papers.arxiv_2610_22998

section LeaveOneOutNLD

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}

/-- Degree of vertex `u` in `G` after removing vertex `v` from its neighborhood. -/
noncomputable def leaveOneOutDegree (v u : V) : ℕ := by
  classical exact #((G.neighborFinset u).erase v)

lemma leaveOneOutDegree_def (v u : V) :
    leaveOneOutDegree G v u = by classical exact #((G.neighborFinset u).erase v) := by
  rw [leaveOneOutDegree]

lemma leaveOneOutDegree_eq_filter (v u : V) :
    leaveOneOutDegree G v u = by classical exact #{w ∈ G.neighborFinset u | w ≠ v} := by
  classical rw [leaveOneOutDegree_def]; congr 1; ext w; simp [Finset.mem_erase, and_comm]

lemma leaveOneOutDegree_eq_sub_one {v u : V} (hv : v ∈ G.neighborFinset u) :
    leaveOneOutDegree G v u = G.degree u - 1 := by
  classical rw [leaveOneOutDegree_def, Finset.card_erase_of_mem hv, G.card_neighborFinset_eq_degree]

lemma leaveOneOutDegree_eq_of_notMem {v u : V} (hv : v ∉ G.neighborFinset u) :
    leaveOneOutDegree G v u = G.degree u := by
  classical
  rw [leaveOneOutDegree_def, Finset.erase_eq_of_notMem hv, G.card_neighborFinset_eq_degree]

/-- Number of neighbors of `u` other than `v` with label `j`. -/
noncomputable def leaveOneOutClassCount (y : V → Fin K) (v u : V) (j : Fin K) : ℕ := by
  classical exact #{w ∈ (G.neighborFinset u).erase v | y w = j}

lemma leaveOneOutClassCount_def (y : V → Fin K) (v u : V) (j : Fin K) :
    leaveOneOutClassCount G y v u j = by
      classical exact #{w ∈ (G.neighborFinset u).erase v | y w = j} := by
  rw [leaveOneOutClassCount]

lemma leaveOneOutClassCount_le_leaveOneOutDegree (y : V → Fin K) (v u : V) (j : Fin K) :
    leaveOneOutClassCount G y v u j ≤ leaveOneOutDegree G v u := by
  classical rw [leaveOneOutClassCount_def, leaveOneOutDegree_def]; exact Finset.card_filter_le _ _

@[simp]
lemma sum_leaveOneOutClassCount_eq (y : V → Fin K) (v u : V) :
    ∑ j : Fin K, leaveOneOutClassCount G y v u j = leaveOneOutDegree G v u := by
  classical
  simp only [leaveOneOutClassCount_def, leaveOneOutDegree_def]
  rw [← Finset.card_biUnion]
  · congr 1; ext w; simp
  · intro a _ b _ hab; simp only [Finset.disjoint_left, Finset.mem_filter]
    rintro w ⟨_, rfl⟩ ⟨_, hba⟩; exact hab hba

/-- Leave-one-out Neighborhood Label Distribution (NLD) vector of node `u` after removing `v`. -/
noncomputable def leaveOneOutNldVec (y : V → Fin K) (v u : V) (j : Fin K) : ℝ :=
  (leaveOneOutClassCount G y v u j : ℝ) / (leaveOneOutDegree G v u : ℝ)

lemma leaveOneOutNldVec_def (y : V → Fin K) (v u : V) (j : Fin K) :
    leaveOneOutNldVec G y v u j =
      (leaveOneOutClassCount G y v u j : ℝ) / (leaveOneOutDegree G v u : ℝ) := by
  rw [leaveOneOutNldVec]

lemma leaveOneOutNldVec_nonneg (y : V → Fin K) (v u : V) (j : Fin K) :
    0 ≤ leaveOneOutNldVec G y v u j := by rw [leaveOneOutNldVec_def]; positivity

lemma leaveOneOutNldVec_le_one (y : V → Fin K) (v u : V) (j : Fin K) :
    leaveOneOutNldVec G y v u j ≤ 1 := by
  rw [leaveOneOutNldVec_def]
  rcases Nat.eq_zero_or_pos (leaveOneOutDegree G v u) with hd | hd
  · simp [hd]
  · rw [div_le_one (Nat.cast_pos.mpr hd)]
    exact_mod_cast leaveOneOutClassCount_le_leaveOneOutDegree G y v u j

lemma sum_leaveOneOutNldVec_eq_one (y : V → Fin K) {v u : V} (huv : 0 < leaveOneOutDegree G v u) :
    ∑ j : Fin K, leaveOneOutNldVec G y v u j = 1 := by
  simp only [leaveOneOutNldVec_def, ← Finset.sum_div, ← Nat.cast_sum, sum_leaveOneOutClassCount_eq]
  exact div_self (Nat.cast_pos.mpr huv).ne'

/-- Leave-one-out NLD of `u` (with `v` removed) packaged as a `PMF (Fin K)` when
`0 < leaveOneOutDegree G v u`. -/
noncomputable def leaveOneOutNldPMF (y : V → Fin K) (v u : V)
    (huv : 0 < leaveOneOutDegree G v u) : PMF (Fin K) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (leaveOneOutNldVec G y v u j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ leaveOneOutNldVec_nonneg G y v u j),
      sum_leaveOneOutNldVec_eq_one G y huv, ENNReal.ofReal_one]

lemma leaveOneOutNldPMF_apply (y : V → Fin K) (v u : V) (huv : 0 < leaveOneOutDegree G v u)
    (j : Fin K) :
    leaveOneOutNldPMF G y v u huv j = ENNReal.ofReal (leaveOneOutNldVec G y v u j) := by
  rw [leaveOneOutNldPMF, PMF.ofFintype_apply]

@[simp]
lemma leaveOneOutNldPMF_toReal (y : V → Fin K) (v u : V) (huv : 0 < leaveOneOutDegree G v u)
    (j : Fin K) : (leaveOneOutNldPMF G y v u huv j).toReal = leaveOneOutNldVec G y v u j := by
  rw [leaveOneOutNldPMF_apply, ENNReal.toReal_ofReal (leaveOneOutNldVec_nonneg G y v u j)]

lemma pmfShannonEntropyReal_leaveOneOutNldPMF (y : V → Fin K) (v u : V)
    (huv : 0 < leaveOneOutDegree G v u) :
    pmfShannonEntropyReal (leaveOneOutNldPMF G y v u huv) =
      ∑ j : Fin K, Real.negMulLog (leaveOneOutNldVec G y v u j) := by
  simp [pmfShannonEntropyReal_def]

/-- NLD Shannon entropy `h(u) = H(NLD(u))`, totalized to `0` on isolated vertices (`G.degree u =
0`). -/
noncomputable def nodeEntropy (y : V → Fin K) (u : V) : ℝ :=
  if hu : 0 < G.degree u then pmfShannonEntropyReal (nldPMF G y hu) else 0

lemma nodeEntropy_def (y : V → Fin K) (u : V) :
    nodeEntropy G y u =
      if hu : 0 < G.degree u then pmfShannonEntropyReal (nldPMF G y hu) else 0 := by
  rw [nodeEntropy]

lemma nodeEntropy_eq_of_pos (y : V → Fin K) {u : V} (hu : 0 < G.degree u) :
    nodeEntropy G y u = pmfShannonEntropyReal (nldPMF G y hu) := by simp [nodeEntropy_def, hu]

lemma nodeEntropy_eq_zero_of_degree_zero (y : V → Fin K) {u : V} (hu : G.degree u = 0) :
    nodeEntropy G y u = 0 := by simp [nodeEntropy_def, hu]

lemma nodeEntropy_nonneg (y : V → Fin K) (u : V) : 0 ≤ nodeEntropy G y u := by
  rw [nodeEntropy_def]; split_ifs <;> [exact pmfShannonEntropyReal_nonneg _; exact le_rfl]

lemma nodeEntropy_eq_sum (y : V → Fin K) (u : V) :
    nodeEntropy G y u = ∑ j : Fin K, Real.negMulLog (nldVec G y u j) := by
  rw [nodeEntropy_def]; split_ifs with hu
  · exact pmfShannonEntropyReal_nldPMF G y hu
  · have hd0 : G.degree u = 0 := by omega
    simp [nldVec_def, hd0]

/-- Leave-one-out NLD Shannon entropy `h_{-v}(u)` after removing `v` from `N(u)`, totalized to
`0` when `u` has no remaining neighbors. -/
noncomputable def leaveOneOutEntropy (y : V → Fin K) (v u : V) : ℝ :=
  if huv : 0 < leaveOneOutDegree G v u then
    pmfShannonEntropyReal (leaveOneOutNldPMF G y v u huv)
  else 0

lemma leaveOneOutEntropy_def (y : V → Fin K) (v u : V) :
    leaveOneOutEntropy G y v u =
      if huv : 0 < leaveOneOutDegree G v u then
        pmfShannonEntropyReal (leaveOneOutNldPMF G y v u huv)
      else 0 := by rw [leaveOneOutEntropy]

lemma leaveOneOutEntropy_eq_of_pos (y : V → Fin K) {v u : V}
    (huv : 0 < leaveOneOutDegree G v u) :
    leaveOneOutEntropy G y v u = pmfShannonEntropyReal (leaveOneOutNldPMF G y v u huv) := by
  simp [leaveOneOutEntropy_def, huv]

lemma leaveOneOutEntropy_eq_zero_of_degree_zero (y : V → Fin K) {v u : V}
    (huv : leaveOneOutDegree G v u = 0) : leaveOneOutEntropy G y v u = 0 := by
  simp [leaveOneOutEntropy_def, huv]

lemma leaveOneOutEntropy_nonneg (y : V → Fin K) (v u : V) : 0 ≤ leaveOneOutEntropy G y v u := by
  rw [leaveOneOutEntropy_def]; split_ifs <;> [exact pmfShannonEntropyReal_nonneg _; exact le_rfl]

lemma leaveOneOutEntropy_eq_sum (y : V → Fin K) (v u : V) :
    leaveOneOutEntropy G y v u = ∑ j : Fin K, Real.negMulLog (leaveOneOutNldVec G y v u j) := by
  rw [leaveOneOutEntropy_def]; split_ifs with huv
  · exact pmfShannonEntropyReal_leaveOneOutNldPMF G y v u huv
  · have hd0 : leaveOneOutDegree G v u = 0 := by omega
    simp [leaveOneOutNldVec_def, hd0]

/-- Leave-one-out entropy reduction `h(u) - h_{-v}(u)` experienced by neighbor `u` when node `v`
is removed. -/
noncomputable def leaveOneOutEntropyDiff (y : V → Fin K) (v u : V) : ℝ :=
  nodeEntropy G y u - leaveOneOutEntropy G y v u

lemma leaveOneOutEntropyDiff_def (y : V → Fin K) (v u : V) :
    leaveOneOutEntropyDiff G y v u = nodeEntropy G y u - leaveOneOutEntropy G y v u := by
  rw [leaveOneOutEntropyDiff]

/-- Identifying `leaveOneOutClassCount` with `classCount` on the vertex-deleted induced subgraph
`G.induce {w : V | w ≠ v}`. -/
theorem classCount_induce_ne_eq [DecidableEq V] (y : V → Fin K) (v : V)
    (u : {w : V | w ≠ v}) (j : Fin K) :
    classCount (G.induce {w : V | w ≠ v}) (fun w ↦ y w.1) u j =
      leaveOneOutClassCount G y v u.1 j := by
  classical
  rw [classCount_def, leaveOneOutClassCount_def]
  refine Finset.card_nbij (fun w ↦ w.1) (fun w hw ↦ ?_) (fun a _ b _ h ↦ Subtype.ext h)
    (fun w hw ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
      SimpleGraph.induce_adj, Finset.mem_erase] at hw ⊢
    exact ⟨⟨w.2, hw.1⟩, hw.2⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset] at hw
    exact ⟨⟨w, hw.1.1⟩, by
      simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        SimpleGraph.induce_adj]; exact ⟨hw.1.2, hw.2⟩, rfl⟩

/-- Degree in `G.induce {w : V | w ≠ v}` equals `leaveOneOutDegree`. -/
theorem degree_induce_ne_eq [DecidableEq V] (v : V) (u : {w : V | w ≠ v}) :
    (G.induce {w : V | w ≠ v}).degree u = leaveOneOutDegree G v u.1 := by
  classical
  have h1 := sum_classCount_eq_degree (G.induce {w : V | w ≠ v}) (fun _ ↦ (0 : Fin 1)) u
  have h2 := sum_leaveOneOutClassCount_eq G (fun _ ↦ (0 : Fin 1)) v u.1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1 h2
  rw [← h1, ← h2]; exact classCount_induce_ne_eq G (fun _ ↦ (0 : Fin 1)) v u 0

/-- NLD vector in `G.induce {w : V | w ≠ v}` equals `leaveOneOutNldVec`. -/
theorem nldVec_induce_ne_eq [DecidableEq V] (y : V → Fin K) (v : V)
    (u : {w : V | w ≠ v}) (j : Fin K) :
    nldVec (G.induce {w : V | w ≠ v}) (fun w ↦ y w.1) u j = leaveOneOutNldVec G y v u.1 j := by
  rw [nldVec_def, leaveOneOutNldVec_def, classCount_induce_ne_eq, degree_induce_ne_eq]

/-- NLD PMF in `G.induce {w : V | w ≠ v}` equals `leaveOneOutNldPMF`. -/
theorem nldPMF_induce_ne_eq [DecidableEq V] (y : V → Fin K) (v : V)
    (u : {w : V | w ≠ v}) (hu : 0 < leaveOneOutDegree G v u.1) :
    let hu' : 0 < (G.induce {w : V | w ≠ v}).degree u := by rwa [degree_induce_ne_eq]
    nldPMF (G.induce {w : V | w ≠ v}) (fun w ↦ y w.1) hu' = leaveOneOutNldPMF G y v u.1 hu := by
  intro hu'; ext j
  conv_lhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)]
  conv_rhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)]
  congr 1; rw [nldPMF_toReal, leaveOneOutNldPMF_toReal, nldVec_induce_ne_eq]

/-- Node entropy in `G.induce {w : V | w ≠ v}` equals `leaveOneOutEntropy`. -/
theorem nodeEntropy_induce_ne_eq [DecidableEq V] (y : V → Fin K) (v : V) (u : {w : V | w ≠ v}) :
    nodeEntropy (G.induce {w : V | w ≠ v}) (fun w ↦ y w.1) u =
      leaveOneOutEntropy G y v u.1 := by
  rw [nodeEntropy_eq_sum, leaveOneOutEntropy_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg Real.negMulLog (nldVec_induce_ne_eq G y v u j)

end LeaveOneOutNLD

section LensScreening

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}

/-- LENS(Sum) aggregation score `δ_v^sum = ∑_{u ∈ N(v)} (h(u) - h_{-v}(u))` (`sec:identify_noisy`).
-/
noncomputable def lensSumScore (y : V → Fin K) (v : V) : ℝ :=
  ∑ u ∈ G.neighborFinset v, leaveOneOutEntropyDiff G y v u

lemma lensSumScore_def (y : V → Fin K) (v : V) :
    lensSumScore G y v = ∑ u ∈ G.neighborFinset v, leaveOneOutEntropyDiff G y v u := by
  rw [lensSumScore]

lemma lensSumScore_eq_zero_of_degree_zero (y : V → Fin K) {v : V} (hv : G.degree v = 0) :
    lensSumScore G y v = 0 := by
  have hne : G.neighborFinset v = ∅ := by
    rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree, hv]
  rw [lensSumScore_def, hne, Finset.sum_empty]

/-- LENS(Vote) aggregation score `δ_v^vote = |{u ∈ N(v) | h(u) - h_{-v}(u) > 0}| / |N(v)|`
(`sec:identify_noisy`). -/
noncomputable def lensVoteScore (y : V → Fin K) (v : V) : ℝ := by
  classical
  exact (#{u ∈ G.neighborFinset v | 0 < leaveOneOutEntropyDiff G y v u} : ℝ) / (G.degree v : ℝ)

lemma lensVoteScore_def (y : V → Fin K) (v : V) :
    lensVoteScore G y v = by
      classical
      exact (#{u ∈ G.neighborFinset v | 0 < leaveOneOutEntropyDiff G y v u} : ℝ) /
        (G.degree v : ℝ) := by rw [lensVoteScore]

lemma lensVoteScore_nonneg (y : V → Fin K) (v : V) : 0 ≤ lensVoteScore G y v := by
  rw [lensVoteScore_def]; positivity

lemma lensVoteScore_le_one (y : V → Fin K) (v : V) : lensVoteScore G y v ≤ 1 := by
  classical
  rw [lensVoteScore_def]
  rcases Nat.eq_zero_or_pos (G.degree v) with hd | hd
  · simp [hd]
  · rw [div_le_one (Nat.cast_pos.mpr hd), ← G.card_neighborFinset_eq_degree]
    exact_mod_cast Finset.card_filter_le _ _

lemma lensVoteScore_eq_zero_of_degree_zero (y : V → Fin K) {v : V} (hv : G.degree v = 0) :
    lensVoteScore G y v = 0 := by rw [lensVoteScore_def, hv]; simp

/-- LENS noisy-node identification predicate (`fig:algo_lens`, `sec:high_fp`): a node `v` is
flagged as noisy iff its aggregated score exceeds `τ` and its own NLD entropy satisfies
`nodeEntropy G y v < t`. -/
def lensNoisyPredicate (y : V → Fin K) (score : V → ℝ) (τ t : ℝ) (v : V) : Prop :=
  τ < score v ∧ nodeEntropy G y v < t

lemma lensNoisyPredicate_iff (y : V → Fin K) (score : V → ℝ) (τ t : ℝ) (v : V) :
    lensNoisyPredicate G y score τ t v ↔ τ < score v ∧ nodeEntropy G y v < t := Iff.rfl

/-- Set `D_n` of training nodes identified as noisy by LENS. -/
def lensNoisySet (y : V → Fin K) (trainSet : Set V) (score : V → ℝ) (τ t : ℝ) : Set V :=
  {v ∈ trainSet | lensNoisyPredicate G y score τ t v}

lemma mem_lensNoisySet_iff (y : V → Fin K) (trainSet : Set V) (score : V → ℝ) (τ t : ℝ) (v : V) :
    v ∈ lensNoisySet G y trainSet score τ t ↔
      v ∈ trainSet ∧ lensNoisyPredicate G y score τ t v := Iff.rfl

/-- Set `D_c` of training nodes retained as clean by LENS. -/
def lensCleanSet (y : V → Fin K) (trainSet : Set V) (score : V → ℝ) (τ t : ℝ) : Set V :=
  {v ∈ trainSet | ¬ lensNoisyPredicate G y score τ t v}

lemma mem_lensCleanSet_iff (y : V → Fin K) (trainSet : Set V) (score : V → ℝ) (τ t : ℝ) (v : V) :
    v ∈ lensCleanSet G y trainSet score τ t ↔
      v ∈ trainSet ∧ ¬ lensNoisyPredicate G y score τ t v := Iff.rfl

/-- Clean and noisy node sets produced by LENS are disjoint (`D_c ∩ D_n = ∅`). -/
theorem lensCleanSet_disjoint_lensNoisySet (y : V → Fin K) (trainSet : Set V) (score : V → ℝ)
    (τ t : ℝ) :
    Disjoint (lensCleanSet G y trainSet score τ t) (lensNoisySet G y trainSet score τ t) := by
  rw [Set.disjoint_left]
  intro v hc hn; rw [mem_lensCleanSet_iff] at hc; rw [mem_lensNoisySet_iff] at hn; exact hc.2 hn.2

/-- Clean and noisy node sets partition the training set (`D_c ∪ D_n = D_train`). -/
theorem lensCleanSet_union_lensNoisySet (y : V → Fin K) (trainSet : Set V) (score : V → ℝ)
    (τ t : ℝ) :
    lensCleanSet G y trainSet score τ t ∪ lensNoisySet G y trainSet score τ t = trainSet := by
  ext v; simp only [Set.mem_union, mem_lensCleanSet_iff, mem_lensNoisySet_iff]; tauto

end LensScreening

section LensRelabeling

/-- Nonemptiness of the argmax-achieving subset over a nonempty finite subset `S`. -/
lemma finset_argmax_nonempty {K : ℕ} {S : Finset (Fin K)} (hS : S.Nonempty) (p : Fin K → ℝ) :
    {j ∈ S | p j = (S.image p).max' (hS.image p)}.Nonempty := by
  obtain ⟨j, hjS, hjp⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hS.image p))
  exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjp⟩⟩

/-- Deterministic argmax over a nonempty `Fin K` subset (ties broken by smallest index). -/
noncomputable def finsetArgmax {K : ℕ} {S : Finset (Fin K)} (hS : S.Nonempty)
    (p : Fin K → ℝ) : Fin K :=
  {j ∈ S | p j = (S.image p).max' (hS.image p)}.min' (finset_argmax_nonempty hS p)

lemma finsetArgmax_def {K : ℕ} {S : Finset (Fin K)} (hS : S.Nonempty) (p : Fin K → ℝ) :
    finsetArgmax hS p =
      {j ∈ S | p j = (S.image p).max' (hS.image p)}.min' (finset_argmax_nonempty hS p) := by
  rw [finsetArgmax]

lemma finsetArgmax_mem {K : ℕ} {S : Finset (Fin K)} (hS : S.Nonempty) (p : Fin K → ℝ) :
    finsetArgmax hS p ∈ S := by
  rw [finsetArgmax_def]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (finset_argmax_nonempty hS p))).1

lemma le_apply_finsetArgmax {K : ℕ} {S : Finset (Fin K)} (hS : S.Nonempty) (p : Fin K → ℝ)
    {j : Fin K} (hj : j ∈ S) : p j ≤ p (finsetArgmax hS p) := by
  have hmax : p (finsetArgmax hS p) = (S.image p).max' (hS.image p) := by
    rw [finsetArgmax_def]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ (finset_argmax_nonempty hS p))).2
  rw [hmax]; exact Finset.le_max' (S.image p) (p j) (Finset.mem_image_of_mem p hj)

/-- `Finset.univ : Finset (Fin K)` is nonempty whenever `0 < K`. -/
lemma univ_fin_nonempty {K : ℕ} (hK : 0 < K) : (Finset.univ : Finset (Fin K)).Nonempty :=
  ⟨⟨0, hK⟩, Finset.mem_univ _⟩

/-- Primary predicted class `argmax(p_v)` from a `K`-class prediction vector `p` (`0 < K`). -/
noncomputable def argmaxLabel {K : ℕ} (hK : 0 < K) (p : Fin K → ℝ) : Fin K :=
  finsetArgmax (univ_fin_nonempty hK) p

lemma argmaxLabel_def {K : ℕ} (hK : 0 < K) (p : Fin K → ℝ) :
    argmaxLabel hK p = finsetArgmax (univ_fin_nonempty hK) p := by rw [argmaxLabel]

lemma le_apply_argmaxLabel {K : ℕ} (hK : 0 < K) (p : Fin K → ℝ) (j : Fin K) :
    p j ≤ p (argmaxLabel hK p) := by
  rw [argmaxLabel_def]; exact le_apply_finsetArgmax _ p (Finset.mem_univ j)

/-- Deleting `argmaxLabel` leaves a nonempty subset of `Fin K` whenever `2 ≤ K`. -/
lemma erase_argmax_nonempty {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) :
    (Finset.univ.erase (argmaxLabel (by omega) p)).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega

/-- Second-highest predicted class `2ⁿᵈ argmax(p_v)` from a `K`-class prediction vector `p`
(`2 ≤ K`). -/
noncomputable def secondArgmaxLabel {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) : Fin K :=
  finsetArgmax (erase_argmax_nonempty hK p) p

lemma secondArgmaxLabel_def {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) :
    secondArgmaxLabel hK p =
      finsetArgmax (erase_argmax_nonempty hK p) p := by rw [secondArgmaxLabel]

/-- `secondArgmaxLabel` is always distinct from `argmaxLabel` for `K ≥ 2`. -/
theorem secondArgmaxLabel_ne_argmaxLabel {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) :
    secondArgmaxLabel hK p ≠ argmaxLabel (by omega) p := by
  rw [secondArgmaxLabel_def]
  exact (Finset.mem_erase.mp (finsetArgmax_mem (erase_argmax_nonempty hK p) p)).1

lemma le_apply_secondArgmaxLabel {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) {j : Fin K}
    (hj : j ≠ argmaxLabel (by omega) p) : p j ≤ p (secondArgmaxLabel hK p) := by
  rw [secondArgmaxLabel_def]
  exact le_apply_finsetArgmax _ p (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

lemma apply_secondArgmaxLabel_le {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) :
    p (secondArgmaxLabel hK p) ≤ p (argmaxLabel (by omega) p) :=
  le_apply_argmaxLabel (by omega) p (secondArgmaxLabel hK p)

/-- LENS relabeling rule (`fig:algo_lens`, `tab:relabeling_comparison`): assigns `argmax(p_v)`
when `argmax(p_v) ≠ y_v`, and falls back to `2ⁿᵈ argmax(p_v)` when `argmax(p_v) = y_v`. -/
noncomputable def lensRelabel {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) (y₀ : Fin K) : Fin K :=
  if argmaxLabel (by omega) p ≠ y₀ then argmaxLabel (by omega) p else secondArgmaxLabel hK p

lemma lensRelabel_def {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) (y₀ : Fin K) :
    lensRelabel hK p y₀ =
      if argmaxLabel (by omega) p ≠ y₀ then argmaxLabel (by omega) p
      else secondArgmaxLabel hK p := by rw [lensRelabel]

lemma lensRelabel_eq_argmaxLabel {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) {y₀ : Fin K}
    (h : argmaxLabel (by omega) p ≠ y₀) :
    lensRelabel hK p y₀ = argmaxLabel (by omega) p := by simp [lensRelabel_def, h]

lemma lensRelabel_eq_secondArgmaxLabel {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) {y₀ : Fin K}
    (h : argmaxLabel (by omega) p = y₀) :
    lensRelabel hK p y₀ = secondArgmaxLabel hK p := by simp [lensRelabel_def, h]

/-- When `argmaxLabel p_v ≠ secondArgmaxLabel p_v` (which holds whenever `K ≥ 2`), relabeling
always produces a label distinct from `y_v`. -/
theorem lensRelabel_ne_of_ne {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) (y₀ : Fin K)
    (hne : argmaxLabel (by omega) p ≠ secondArgmaxLabel hK p) : lensRelabel hK p y₀ ≠ y₀ := by
  by_cases h : argmaxLabel (by omega) p = y₀
  · rw [lensRelabel_eq_secondArgmaxLabel hK p h, ← h]; exact hne.symm
  · rw [lensRelabel_eq_argmaxLabel hK p h]; exact h

/-- For any `K ≥ 2`, `lensRelabel` always changes the original noisy label `y_v`. -/
theorem lensRelabel_ne {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) (y₀ : Fin K) :
    lensRelabel hK p y₀ ≠ y₀ :=
  lensRelabel_ne_of_ne hK p y₀ (secondArgmaxLabel_ne_argmaxLabel hK p).symm

/-- Node-level label assignment after LENS relabeling on `D_n`: preserves `y v` on `D_c` and
applies `lensRelabel` on `D_n`. -/
noncomputable def augmentedLabels {V : Type*} {K : ℕ} (hK : 2 ≤ K) (y : V → Fin K)
    (noisySet : Set V) (pred : V → Fin K → ℝ) (v : V) : Fin K := by
  classical exact if v ∈ noisySet then lensRelabel hK (pred v) (y v) else y v

lemma augmentedLabels_def {V : Type*} {K : ℕ} (hK : 2 ≤ K) (y : V → Fin K)
    (noisySet : Set V) (pred : V → Fin K → ℝ) (v : V) :
    augmentedLabels hK y noisySet pred v =
      (by classical exact if v ∈ noisySet then lensRelabel hK (pred v) (y v) else y v) := by
  rw [augmentedLabels]

/-- Labeled pairs `(v, y v)` for nodes retained as clean in `D_c`. -/
def cleanLabeledSet {V : Type*} {K : ℕ} (y : V → Fin K) (cleanSet : Set V) : Set (V × Fin K) :=
  {p | p.1 ∈ cleanSet ∧ p.2 = y p.1}

lemma mem_cleanLabeledSet_iff {V : Type*} {K : ℕ} (y : V → Fin K) (cleanSet : Set V)
    (p : V × Fin K) : p ∈ cleanLabeledSet y cleanSet ↔ p.1 ∈ cleanSet ∧ p.2 = y p.1 := Iff.rfl

/-- Relabeled pairs `D_n^* = {(v, y_v^*) | v ∈ D_n}` for nodes identified as noisy
(`tab:relabeling_comparison`, `fig:algo_lens`). -/
def relabeledNoisySet {V : Type*} {K : ℕ} (hK : 2 ≤ K) (y : V → Fin K)
    (noisySet : Set V) (pred : V → Fin K → ℝ) : Set (V × Fin K) :=
  {p | p.1 ∈ noisySet ∧ p.2 = lensRelabel hK (pred p.1) (y p.1)}

lemma mem_relabeledNoisySet_iff {V : Type*} {K : ℕ} (hK : 2 ≤ K) (y : V → Fin K)
    (noisySet : Set V) (pred : V → Fin K → ℝ) (p : V × Fin K) :
    p ∈ relabeledNoisySet hK y noisySet pred ↔
      p.1 ∈ noisySet ∧ p.2 = lensRelabel hK (pred p.1) (y p.1) := Iff.rfl

section AugmentedTrainSet

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {K : ℕ} (hK : 2 ≤ K) (y : V → Fin K) (trainSet : Set V) (score : V → ℝ)
  (τ t : ℝ) (pred : V → Fin K → ℝ)

/-- Augmented training set `D^* = D_c ∪ D_n^*` combining clean labeled nodes and relabeled noisy
nodes (`tab:relabeling_comparison`, `fig:algo_lens`). -/
def augmentedTrainSet : Set (V × Fin K) :=
  cleanLabeledSet y (lensCleanSet G y trainSet score τ t) ∪
    relabeledNoisySet hK y (lensNoisySet G y trainSet score τ t) pred

lemma augmentedTrainSet_def :
    augmentedTrainSet G hK y trainSet score τ t pred =
      cleanLabeledSet y (lensCleanSet G y trainSet score τ t) ∪
        relabeledNoisySet hK y (lensNoisySet G y trainSet score τ t) pred := by
  rw [augmentedTrainSet]

/-- Clean and relabeled noisy pair sets have disjoint node supports (`D_c ∩ D_n^* = ∅`). -/
theorem cleanLabeledSet_disjoint_relabeledNoisySet :
    Disjoint (cleanLabeledSet y (lensCleanSet G y trainSet score τ t))
      (relabeledNoisySet hK y (lensNoisySet G y trainSet score τ t) pred) :=
  Set.disjoint_left.mpr fun _ hc hn ↦
    Set.disjoint_left.mp (lensCleanSet_disjoint_lensNoisySet G y trainSet score τ t) hc.1 hn.1

/-- Membership characterization of `augmentedTrainSet` via `augmentedLabels`. -/
theorem mem_augmentedTrainSet_iff (p : V × Fin K) :
    p ∈ augmentedTrainSet G hK y trainSet score τ t pred ↔
      p.1 ∈ trainSet ∧
        p.2 = augmentedLabels hK y (lensNoisySet G y trainSet score τ t) pred p.1 := by
  classical
  rw [augmentedTrainSet_def, Set.mem_union, mem_cleanLabeledSet_iff, mem_relabeledNoisySet_iff,
    mem_lensCleanSet_iff, mem_lensNoisySet_iff, augmentedLabels_def]
  by_cases hpred : lensNoisyPredicate G y score τ t p.1 <;> by_cases ht : p.1 ∈ trainSet
  · have hmem : p.1 ∈ lensNoisySet G y trainSet score τ t := ⟨ht, hpred⟩; simp [ht, hpred, hmem]
  · simp [ht]
  · have hnot : p.1 ∉ lensNoisySet G y trainSet score τ t := fun h ↦ hpred h.2
    simp [ht, hpred, hnot]
  · simp [ht]

/-- The node-coordinate projection of `augmentedTrainSet` recovers `trainSet`. -/
theorem fst_image_augmentedTrainSet :
    Prod.fst '' augmentedTrainSet G hK y trainSet score τ t pred = trainSet := by
  ext v; simp only [Set.mem_image, mem_augmentedTrainSet_iff]
  exact ⟨fun ⟨_, ⟨hv', _⟩, hfst⟩ ↦ hfst ▸ hv',
    fun hv ↦ ⟨⟨v, augmentedLabels hK y (lensNoisySet G y trainSet score τ t) pred v⟩, ⟨hv, rfl⟩,
      rfl⟩⟩

/-- For any flagged noisy node `v ∈ D_n`, its original noisy pair `(v, y v)` is removed from
`augmentedTrainSet`. -/
theorem orig_notMem_augmentedTrainSet_of_mem_noisy {v : V}
    (hv : v ∈ lensNoisySet G y trainSet score τ t) :
    (v, y v) ∉ augmentedTrainSet G hK y trainSet score τ t pred := by
  classical
  rw [mem_augmentedTrainSet_iff, augmentedLabels_def]; simp only [hv, ite_true]
  rintro ⟨_, heq⟩; exact lensRelabel_ne hK (pred v) (y v) heq.symm

end AugmentedTrainSet

end LensRelabeling

section TheoreticalPropertiesAndWitnesses

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}

private lemma pmf_ofFintype_count_eq_pure {α : Type*} (S : Finset α) (y : α → Fin K)
    (hS : 0 < S.card) {c : Fin K} (hall : ∀ w ∈ S, y w = c) (p : PMF (Fin K))
    (hp : ∀ j, (p j).toReal = (#{w ∈ S | y w = j} : ℝ) / (S.card : ℝ)) : p = PMF.pure c := by
  ext j
  conv_lhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)]
  conv_rhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)]
  congr 1; rw [hp j]
  by_cases hj : j = c
  · subst hj
    rw [Finset.filter_eq_self.mpr hall, div_self (Nat.cast_pos.mpr hS).ne', PMF.pure_apply]; simp
  · have h0 : #{w ∈ S | y w = j} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; rw [hall w hw]; exact Ne.symm hj
    rw [h0, Nat.cast_zero, zero_div, PMF.pure_apply]; simp [hj]

private lemma nldPMF_eq_pure_of_all_eq (y : V → Fin K) {u : V} (hu : 0 < G.degree u)
    {c : Fin K} (hall : ∀ w ∈ G.neighborFinset u, y w = c) : nldPMF G y hu = PMF.pure c :=
  pmf_ofFintype_count_eq_pure (G.neighborFinset u) y
    (by rwa [G.card_neighborFinset_eq_degree]) hall _
    (fun j ↦ by rw [nldPMF_toReal, nldVec_def, classCount_def, G.card_neighborFinset_eq_degree])

private lemma leaveOneOutNldPMF_eq_pure_of_all_eq (y : V → Fin K) {v u : V}
    (huv : 0 < leaveOneOutDegree G v u) {c : Fin K}
    (hall : ∀ w ∈ G.neighborFinset u, w ≠ v → y w = c) :
    leaveOneOutNldPMF G y v u huv = PMF.pure c := by
  classical
  exact pmf_ofFintype_count_eq_pure ((G.neighborFinset u).erase v) y
    (by rwa [← leaveOneOutDegree_def])
    (fun w hw ↦ hall w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1) _
    (fun j ↦ by
      rw [leaveOneOutNldPMF_toReal, leaveOneOutNldVec_def, leaveOneOutClassCount_def,
        leaveOneOutDegree_def])

private lemma leaveOneOutEntropyDiff_zero_of_all_eq (y : V → Fin K) {v u : V}
    (hdeg : 2 ≤ G.degree u) {c : Fin K} (hall : ∀ w ∈ G.neighborFinset u, y w = c) :
    leaveOneOutEntropyDiff G y v u = 0 := by
  classical
  have hu : 0 < G.degree u := by omega
  have hnode : nodeEntropy G y u = 0 := by
    rw [nodeEntropy_eq_of_pos G y hu, nldPMF_eq_pure_of_all_eq G y hu hall,
      pmfShannonEntropyReal_pure]
  have huv : 0 < leaveOneOutDegree G v u := by
    by_cases hv : v ∈ G.neighborFinset u
    · rw [leaveOneOutDegree_eq_sub_one G hv]; omega
    · rw [leaveOneOutDegree_eq_of_notMem G hv]; omega
  have hloo : leaveOneOutEntropy G y v u = 0 := by
    rw [leaveOneOutEntropy_eq_of_pos G y huv,
      leaveOneOutNldPMF_eq_pure_of_all_eq G y huv (fun w hw _ ↦ hall w hw),
      pmfShannonEntropyReal_pure]
  rw [leaveOneOutEntropyDiff_def, hnode, hloo, sub_zero]

/-- **Singleton-outlier entropy reduction**: if `u` has degree `≥ 2`, `v ∈ N(u)`, and every other
neighbor of `u` shares a label `c ≠ y v`, then removing `v` collapses `u`'s NLD entropy to `0`,
while `u`'s original NLD entropy is strictly positive; hence `0 < h(u) - h_{-v}(u)`. -/
theorem leaveOneOutEntropyDiff_pos_of_singleton_outlier (y : V → Fin K) {v u : V}
    (hdeg : 2 ≤ G.degree u) (hv : v ∈ G.neighborFinset u) {c : Fin K} (hcv : y v ≠ c)
    (hall : ∀ w ∈ G.neighborFinset u, w ≠ v → y w = c) :
    leaveOneOutEntropy G y v u = 0 ∧ 0 < nodeEntropy G y u ∧
      0 < leaveOneOutEntropyDiff G y v u := by
  classical
  have huv_deg : leaveOneOutDegree G v u = G.degree u - 1 := leaveOneOutDegree_eq_sub_one G hv
  have huv_pos : 0 < leaveOneOutDegree G v u := by omega
  have hloo_zero : leaveOneOutEntropy G y v u = 0 := by
    rw [leaveOneOutEntropy_eq_of_pos G y huv_pos,
      leaveOneOutNldPMF_eq_pure_of_all_eq G y huv_pos hall, pmfShannonEntropyReal_pure]
  have hu_pos : 0 < G.degree u := by omega
  obtain ⟨w, hw⟩ : ((G.neighborFinset u).erase v).Nonempty := by
    rw [← Finset.card_pos, ← leaveOneOutDegree_def]; exact huv_pos
  obtain ⟨hwv, hwu⟩ := Finset.mem_erase.mp hw
  have hwc : y w = c := hall w hwu hwv
  have hnode_pos : 0 < nodeEntropy G y u := by
    rw [nodeEntropy_eq_of_pos G y hu_pos]
    refine lt_of_le_of_ne (pmfShannonEntropyReal_nonneg _) fun h0 ↦ ?_
    obtain ⟨a, ha⟩ := (pmfShannonEntropyReal_eq_zero_iff _).1 h0.symm
    have hayv : (nldPMF G y hu_pos (y v)).toReal = (PMF.pure a (y v)).toReal := by rw [ha]
    have hac : (nldPMF G y hu_pos c).toReal = (PMF.pure a c).toReal := by rw [ha]
    rw [nldPMF_toReal, nldVec_def, classCount_def] at hayv hac
    have hpos : ∀ z ∈ G.neighborFinset u,
        (0 : ℝ) < (#{x ∈ G.neighborFinset u | y x = y z} : ℝ) / (G.degree u : ℝ) := fun z hz ↦
      div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩))
        (Nat.cast_pos.mpr hu_pos)
    have hpos1 := hpos v hv
    have hpos2 := hpos w hwu
    rw [hwc] at hpos2
    by_cases hya : y v = a
    · simp only [PMF.pure_apply, show c ≠ a from hya ▸ hcv.symm, ↓reduceIte,
        ENNReal.toReal_zero] at hac; linarith
    · simp only [PMF.pure_apply, hya, ↓reduceIte, ENNReal.toReal_zero] at hayv; linarith
  exact ⟨hloo_zero, hnode_pos,
    by rw [leaveOneOutEntropyDiff_def, hloo_zero, sub_zero]; exact hnode_pos⟩

private def boundaryWitnessEdges (a b : Fin 9) : Bool :=
  (a == 0 && (b == 1 || b == 2 || b == 3 || b == 4)) ||
  (b == 0 && (a == 1 || a == 2 || a == 3 || a == 4)) ||
  (a == 1 && b == 5) || (b == 1 && a == 5) || (a == 2 && b == 6) || (b == 2 && a == 6) ||
  (a == 3 && b == 7) || (b == 3 && a == 7) || (a == 4 && b == 8) || (b == 4 && a == 8)

private def boundaryWitnessGraph : SimpleGraph (Fin 9) where
  Adj a b := boundaryWitnessEdges a b = true
  symm := ⟨fun a b h ↦ by revert a b h; decide⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

private instance instDecidableBoundaryWitnessAdj : DecidableRel boundaryWitnessGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (boundaryWitnessEdges a b = true))

/-- Concrete non-degenerate boundary false-positive witness (`sec:high_fp`, `fig:algo_lens`):
on a `9`-vertex `4`-class graph (`K = 4 ≥ 3`), a clean boundary node `0` triggers unguarded
`0 < lensSumScore` (`τ_s = 0`) and `1 / 2 < lensVoteScore` (`τ_v = 0.5`), while the boundary
entropy guard `t = 6 / 5 ≤ nodeEntropy G y 0` keeps `0` in `lensCleanSet` and out of
`lensNoisySet`. -/
theorem lens_boundary_false_positive_witness :
    ∃ (G : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj) (y : Fin 9 → Fin 4),
      Function.Surjective y ∧
      0 < lensSumScore G y 0 ∧
      (1 / 2 : ℝ) < lensVoteScore G y 0 ∧
      (6 / 5 : ℝ) ≤ nodeEntropy G y 0 ∧
      0 ∈ lensCleanSet G y Set.univ (lensSumScore G y) 0 (6 / 5) ∧
      0 ∉ lensNoisySet G y Set.univ (lensSumScore G y) 0 (6 / 5) ∧
      0 ∈ lensCleanSet G y Set.univ (lensVoteScore G y) (1 / 2) (6 / 5) ∧
      0 ∉ lensNoisySet G y Set.univ (lensVoteScore G y) (1 / 2) (6 / 5) := by
  let G := boundaryWitnessGraph
  let y : Fin 9 → Fin 4 := fun u ↦ match u with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 0
  have hsurj : Function.Surjective y := fun c ↦ by
    fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
  have hdiff1 := leaveOneOutEntropyDiff_pos_of_singleton_outlier G y
    (u := 1) (v := 0) (c := 1) (by decide) (by decide) (by decide) (by decide)
  have hdiff2 := leaveOneOutEntropyDiff_pos_of_singleton_outlier G y
    (u := 2) (v := 0) (c := 2) (by decide) (by decide) (by decide) (by decide)
  have hdiff3 := leaveOneOutEntropyDiff_pos_of_singleton_outlier G y
    (u := 3) (v := 0) (c := 3) (by decide) (by decide) (by decide) (by decide)
  have hdiff4 := leaveOneOutEntropyDiff_zero_of_all_eq G y
    (u := 4) (v := 0) (c := 0) (by decide) (by decide)
  have hnbr0 : G.neighborFinset 0 = {1, 2, 3, 4} := by decide
  have hdeg0 : G.degree 0 = 4 := by decide
  have hsum_pos : 0 < lensSumScore G y 0 := by
    rw [lensSumScore_def, hnbr0,
      Finset.sum_insert (by decide : (1 : Fin 9) ∉ ({2, 3, 4} : Finset (Fin 9))),
      Finset.sum_insert (by decide : (2 : Fin 9) ∉ ({3, 4} : Finset (Fin 9))),
      Finset.sum_insert (by decide : (3 : Fin 9) ∉ ({4} : Finset (Fin 9))),
      Finset.sum_singleton, hdiff4]
    linarith [hdiff1.2.2, hdiff2.2.2, hdiff3.2.2]
  have hvote_gt : (1 / 2 : ℝ) < lensVoteScore G y 0 := by
    classical
    rw [lensVoteScore_def, hnbr0, hdeg0]
    have hsub : ({1, 2, 3} : Finset (Fin 9)) ⊆
        {u ∈ ({1, 2, 3, 4} : Finset (Fin 9)) | 0 < leaveOneOutEntropyDiff G y 0 u} := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rw [Finset.mem_filter]
      rcases hu with rfl | rfl | rfl
      · exact ⟨by decide, hdiff1.2.2⟩
      · exact ⟨by decide, hdiff2.2.2⟩
      · exact ⟨by decide, hdiff3.2.2⟩
    have hcard : (3 : ℝ) ≤
        (#{u ∈ ({1, 2, 3, 4} : Finset (Fin 9)) | 0 < leaveOneOutEntropyDiff G y 0 u} : ℝ) := by
      exact_mod_cast (by decide : 3 = #({1, 2, 3} : Finset (Fin 9))) ▸ Finset.card_le_card hsub
    norm_num; linarith
  have hv0 : 0 < G.degree 0 := by omega
  have hunif0 : nldPMF G y hv0 = PMF.uniformFintype (Fin 4) := by
    have hc : ∀ j : Fin 4, #{u ∈ ({1, 2, 3, 4} : Finset (Fin 9)) | y u = j} = 1 := by decide
    ext j
    conv_lhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)]
    conv_rhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)]
    congr 1; rw [nldPMF_toReal, nldVec_def, classCount_def, hdeg0, hnbr0, hc j,
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
    norm_num
  have hent0 : (6 / 5 : ℝ) ≤ nodeEntropy G y 0 := by
    rw [nodeEntropy_eq_of_pos G y hv0, hunif0,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin,
      show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_gt_d9]
  exact ⟨G, inferInstance, y, hsurj, hsum_pos, hvote_gt, hent0,
    ⟨Set.mem_univ _, fun h ↦ by linarith [h.2]⟩, fun h ↦ by linarith [h.2.2],
    ⟨Set.mem_univ _, fun h ↦ by linarith [h.2]⟩, fun h ↦ by linarith [h.2.2]⟩

private def noisyWitnessEdges (a b : Fin 6) : Bool :=
  (a == 0 && (b == 1 || b == 2)) || (b == 0 && (a == 1 || a == 2)) ||
  (a == 1 && b == 3) || (b == 1 && a == 3) || (a == 2 && b == 4) || (b == 2 && a == 4) ||
  (a == 3 && b == 5) || (b == 3 && a == 5)

private def noisyWitnessGraph : SimpleGraph (Fin 6) where
  Adj a b := noisyWitnessEdges a b = true
  symm := ⟨fun a b h ↦ by revert a b h; decide⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

private instance instDecidableNoisyWitnessAdj : DecidableRel noisyWitnessGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (noisyWitnessEdges a b = true))

/-- Concrete non-degenerate noisy-node witness (`sec:identify_noisy`, `fig:algo_lens`): on a
`6`-vertex `3`-class graph (`K = 3`), a corrupted vertex `0` (`y 0 = 1`) in homogeneous class-`0`
neighborhoods triggers `0 < lensSumScore`, `1 / 2 < lensVoteScore`, and `nodeEntropy G y 0 < 6 / 5`,
so it lies in `lensNoisySet` under both `LENS(Sum)` and `LENS(Vote)`. -/
theorem lens_noisy_detection_witness :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (y : Fin 6 → Fin 3),
      Function.Surjective y ∧
      0 < lensSumScore G y 0 ∧
      (1 / 2 : ℝ) < lensVoteScore G y 0 ∧
      nodeEntropy G y 0 < (6 / 5 : ℝ) ∧
      0 ∈ lensNoisySet G y Set.univ (lensSumScore G y) 0 (6 / 5) ∧
      0 ∈ lensNoisySet G y Set.univ (lensVoteScore G y) (1 / 2) (6 / 5) := by
  let G := noisyWitnessGraph
  let y : Fin 6 → Fin 3 := fun u ↦ match u with
    | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 2
  have hsurj : Function.Surjective y := fun c ↦ by
    fin_cases c <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨5, rfl⟩]
  have hdiff1 := leaveOneOutEntropyDiff_pos_of_singleton_outlier G y
    (u := 1) (v := 0) (c := 0) (by decide) (by decide) (by decide) (by decide)
  have hdiff2 := leaveOneOutEntropyDiff_pos_of_singleton_outlier G y
    (u := 2) (v := 0) (c := 0) (by decide) (by decide) (by decide) (by decide)
  have hnbr0 : G.neighborFinset 0 = {1, 2} := by decide
  have hdeg0 : G.degree 0 = 2 := by decide
  have hsum_pos : 0 < lensSumScore G y 0 := by
    rw [lensSumScore_def, hnbr0, Finset.sum_pair (by decide)]; linarith [hdiff1.2.2, hdiff2.2.2]
  have hvote_gt : (1 / 2 : ℝ) < lensVoteScore G y 0 := by
    classical
    rw [lensVoteScore_def, hnbr0, hdeg0]
    have hfilt : {u ∈ ({1, 2} : Finset (Fin 6)) | 0 < leaveOneOutEntropyDiff G y 0 u} = {1, 2} :=
      Finset.filter_eq_self.mpr fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> [exact hdiff1.2.2; exact hdiff2.2.2]
    rw [hfilt, Finset.card_pair (by decide)]; norm_num
  have hv0 : 0 < G.degree 0 := by omega
  have hent_lt : nodeEntropy G y 0 < (6 / 5 : ℝ) := by
    have hall : ∀ w ∈ G.neighborFinset 0, y w = 0 := by decide
    rw [nodeEntropy_eq_of_pos G y hv0, nldPMF_eq_pure_of_all_eq G y hv0 hall,
      pmfShannonEntropyReal_pure]
    norm_num
  exact ⟨G, inferInstance, y, hsurj, hsum_pos, hvote_gt, hent_lt,
    ⟨Set.mem_univ _, hsum_pos, hent_lt⟩, ⟨Set.mem_univ _, hvote_gt, hent_lt⟩⟩

end TheoreticalPropertiesAndWitnesses

end Papers.arxiv_2610_22998
