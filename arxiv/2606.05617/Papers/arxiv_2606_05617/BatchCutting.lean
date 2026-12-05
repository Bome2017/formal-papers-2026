module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani, "On Parallel and
   Batch-Cutting Strategies for Norm-Minimization-Based Convex Vector Optimization",
   arXiv:2606.05617, https://arxiv.org/abs/2606.05617, DOI:
   https://doi.org/10.1016/j.cam.2026.118013. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05617.HSequenceAndPacking
public import Papers.arxiv_2606_05617.NormMinimization

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Batch-Cutting Norm-Minimization Algorithm and $O(k^{2/(1-q)})$ Convergence Rate

This module formalizes the $H(r, A)$-sequence bridge for the sequential and synchronous parallel
norm-minimization algorithms, the multi-cut batch-cutting outer-approximation algorithm
(`ConvexVectorOpt.batchNormMinSeq`), and the $O(k^{2/(1-q)})$ outer-iteration convergence rate:

1. **$H(r, A)$-sequence bridges**: `ConvexVectorOpt.seqNormMinSeq_isHSequence_two`,
   `ConvexVectorOpt.seqNormMinSeq_isHSequence_of_lp`,
   `ConvexVectorOpt.parallelNormMinSeq_isHSequence_two`,
   `ConvexVectorOpt.parallelNormMinSeq_isHSequence_of_lp`, and CVOP specializations taking
   `ConvexVectorOpt.StandingAssumptions` and `ConvexVectorOpt.IsUpperImageSlice`.
2. **Batch-cutting algorithm**: eligible vertices (`ConvexVectorOpt.eligibleVertices`,
   `ConvexVectorOpt.eligibleCount`), descending score order
   (`ConvexVectorOpt.sortedEligibleVertices`), cut batch (`ConvexVectorOpt.batchCutSet`),
   algorithm iterates (`ConvexVectorOpt.batchNormMinStep`, `ConvexVectorOpt.batchNormMinSeq`),
   equivalence with sequential/parallel at `K = 1`, polytope/nestedness invariants, and
   single-cut improvement (`ConvexVectorOpt.batchNormMinSeq_hausdorffDist_le_single_cut`).
3. **Convergence rate $O(k^{2/(1-q)})$ and finite termination**:
   `ConvexVectorOpt.batchNormMinSeq_rate`, `ConvexVectorOpt.batchNormMinSeq_isBigO`,
   `ConvexVectorOpt.batchNormMinSeq_tendsto_zero`,
   `ConvexVectorOpt.batchNormMinAlg_le_and_termination`, `ConvexVectorOpt.seqNormMinSeq_rate`,
   `ConvexVectorOpt.seqNormMinSeq_isBigO`, `ConvexVectorOpt.parallelNormMinSeq_rate`,
   `ConvexVectorOpt.parallelNormMinSeq_isBigO`, CVOP specializations, and a 2D witness.

## Main declarations

In `namespace ConvexVectorOpt`:

- `seqNormMinSeq_isHSequence_two`, `seqNormMinSeq_isHSequence_of_lp`,
  `parallelNormMinSeq_isHSequence_two`, `parallelNormMinSeq_isHSequence_of_lp`,
  `seqNormMinSeq_isHSequence_two_cvop`, `seqNormMinSeq_isHSequence_of_lp_cvop`,
  `parallelNormMinSeq_isHSequence_two_cvop`, `parallelNormMinSeq_isHSequence_of_lp_cvop`.
- `eligibleVertices`, `eligibleVertices_def`, `mem_eligibleVertices_iff`,
  `eligibleVertices_subset_vertexFinset`, `eligibleCount`, `eligibleCount_def`,
  `sortedEligibleVertices`, `sortedEligibleVertices_def`, `sortedEligibleVertices_nodup`,
  `mem_sortedEligibleVertices_iff`, `sortedEligibleVertices_pairwise_ge`,
  `argMaxVertex_mem_eligibleVertices_of_nonempty`, `argMaxVertex_mem_eligibleVertices`,
  `head?_sortedEligibleVertices`, `head?_sortedEligibleVertices_of_nonempty`, `batchCutSet`,
  `batchCutSet_def`, `batchCutSet_subset_eligible`, `batchCutSet_card_eq`,
  `argMaxVertex_mem_batchCutSet`, `batchNormMinStep`, `batchNormMinStep_def`, `batchNormMinSeq`,
  `batchNormMinSeq_zero`, `batchNormMinSeq_succ`, `batchNormMinStep_one_zero_eq_seqNormMinStep`,
  `batchNormMinSeq_one_zero_eq_seqNormMinSeq`,
  `batchNormMinSeq_one_zero_eq_parallelNormMinSeq`, `batchNormMinSeq_one_eq_seqNormMinAlgIter`,
  `batchNormMinSeq_isPolytope_and_superset`, `batchNormMinSeq_antitone`,
  `batchNormMinSeq_hausdorffDist_antitone`, `batchNormMinSeq_hausdorffDist_le_single_cut`,
  `batchNormMinSeq_hausdorffDist_le_single_cut_zero`, `batchNormMinSeq_stationary_of_le`.
- `batchNormMinSeq_rate`, `batchNormMinSeq_rate_cvop`, `batchNormMinSeq_isBigO`,
  `batchNormMinSeq_isBigO_cvop`, `batchNormMinSeq_tendsto_zero`,
  `batchNormMinSeq_tendsto_zero_cvop`, `batchNormMinAlg_le_and_termination`,
  `seqNormMinSeq_rate`, `seqNormMinSeq_isBigO`, `seqNormMinSeq_rate_cvop`,
  `parallelNormMinSeq_rate`, `parallelNormMinSeq_isBigO`, `parallelNormMinSeq_rate_cvop`,
  `exists_batchCutting_witness_fin_two`.

## Source correspondence

Source paper: `main.tex` (`arXiv:2606.05617`).

- `\label{prop:h-sequence}`: `seqNormMinSeq_isHSequence_two`, `seqNormMinSeq_isHSequence_of_lp`,
  `seqNormMinSeq_isHSequence_two_cvop`, `seqNormMinSeq_isHSequence_of_lp_cvop`.
- `\label{prop:parallel-convergence}`: `parallelNormMinSeq_isHSequence_two`,
  `parallelNormMinSeq_isHSequence_of_lp`, `parallelNormMinSeq_isHSequence_two_cvop`,
  `parallelNormMinSeq_isHSequence_of_lp_cvop`, `parallelNormMinSeq_rate`,
  `parallelNormMinSeq_isBigO`, `parallelNormMinSeq_rate_cvop`.
- `\label{alg:batch}`: `eligibleVertices`, `eligibleCount`, `sortedEligibleVertices`,
  `batchCutSet`, `batchNormMinStep`, `batchNormMinSeq`,
  `batchNormMinStep_one_zero_eq_seqNormMinStep`, `batchNormMinSeq_isPolytope_and_superset`,
  `batchNormMinSeq_antitone`.
- `\label{rem:batch-improvement}`: `batchNormMinSeq_hausdorffDist_le_single_cut`,
  `batchNormMinSeq_hausdorffDist_le_single_cut_zero`.
- `\label{thm:batch-rate}`: `batchNormMinSeq_rate`, `batchNormMinSeq_rate_cvop`,
  `batchNormMinSeq_isBigO`, `batchNormMinSeq_tendsto_zero`, `batchNormMinAlg_le_and_termination`.
- `\label{thm:rate}`: `seqNormMinSeq_rate`, `seqNormMinSeq_isBigO`, `seqNormMinSeq_rate_cvop`.

-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2606_05617.ConvexVectorOpt

/-! ### 1. $H(r, A)$-Sequence Bridges for Sequential and Parallel Algorithms -/

section HSequenceBridges

private lemma seqNormMinSeq_exists_inwardHalfspace {q : ℕ} {p : ℝ}
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hAne : A.Nonempty) (k : ℕ) :
    ∃ w : EuclideanSpace ℝ (Fin q),
      seqNormMinSeq p A P₀ (k + 1) = seqNormMinSeq p A P₀ k ∩ inwardHalfspace w A := by
  classical
  rw [seqNormMinSeq_succ, seqNormMinStep_def]
  split_ifs
  · refine ⟨0, ?_⟩
    have huniv : inwardHalfspace (0 : EuclideanSpace ℝ (Fin q)) A = Set.univ := by
      ext y; rw [mem_inwardHalfspace_iff, inner_zero_left]
      have himg : (inner ℝ (0 : EuclideanSpace ℝ (Fin q)) ·) '' A = {0} := by
        ext t; simp only [Set.mem_image, inner_zero_left, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, ht⟩ ↦ ht.symm, fun ht ↦ let ⟨a, ha⟩ := hAne; ⟨a, ha, ht.symm⟩⟩
      rw [himg, csInf_singleton]; simp
    rw [huniv, Set.inter_univ]
  · exact ⟨_, by rw [subproblemCut_def]⟩

section SeqAndParHSeq

variable {q : ℕ} {A P₀ : Set (EuclideanSpace ℝ (Fin q))}

/-- In the Euclidean norm (`p = 2`), `ConvexVectorOpt.seqNormMinSeq 2 A P₀` forms an
$H(1, A)$-sequence with exact Euclidean step identities. -/
theorem seqNormMinSeq_isHSequence_two (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    IsHSequence 1 A (seqNormMinSeq 2 A P₀) ∧
      ∀ k, Metric.hausdorffDist (seqNormMinSeq 2 A P₀ k) (seqNormMinSeq 2 A P₀ (k + 1)) =
          Metric.hausdorffDist (seqNormMinSeq 2 A P₀ k) A ∧
        Metric.hausdorffDist (seqNormMinSeq 2 A P₀ k) A =
          ‖subproblemDev 2 A (argMaxVertex 2 A (seqNormMinSeq 2 A P₀ k))‖ := by
  have hstep := fun k ↦ seqNormMinSeq_hausdorffDist_step_eq_two hA hAne hAconv hP₀ hsub k
  refine ⟨?_, hstep⟩
  rw [isHSequence_iff]
  refine ⟨hAne, hA, hAconv, zero_lt_one,
    seqNormMinSeq_isPolytope_and_superset 2 hP₀ hA hsub, fun k ↦ ?_⟩
  obtain ⟨w, hw⟩ := seqNormMinSeq_exists_inwardHalfspace (p := 2) (P₀ := P₀) hAne k
  exact ⟨w, hw, by rw [one_mul, (hstep k).1]⟩

/-- For `1 < p` and `0 < q`, `ConvexVectorOpt.seqNormMinSeq p A P₀` is an
$H(lpLowerConst q / lpUpperConst p q, A)$-sequence. -/
theorem seqNormMinSeq_isHSequence_of_lp {p : ℝ} (hp : 1 < p) (hq : 0 < q) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    IsHSequence (lpLowerConst q / lpUpperConst p q) A (seqNormMinSeq p A P₀) := by
  rw [isHSequence_iff]
  refine ⟨hAne, hA, hAconv,
    div_pos (lpLowerConst_pos hq) (lpUpperConst_pos (zero_lt_one.trans hp) hq),
    seqNormMinSeq_isPolytope_and_superset p hP₀ hA hsub, fun k ↦ ?_⟩
  obtain ⟨w, hw⟩ := seqNormMinSeq_exists_inwardHalfspace (p := p) (P₀ := P₀) hAne k
  exact ⟨w, hw, seqNormMinSeq_hausdorffDist_step_ge_ratio hp hq hA hAne hAconv hP₀ hsub k⟩

/-- In `p = 2` with `1 ≤ W`, `ConvexVectorOpt.parallelNormMinSeq W 2 A P₀` equals
`ConvexVectorOpt.seqNormMinSeq 2 A P₀` and forms an $H(1, A)$-sequence. -/
theorem parallelNormMinSeq_isHSequence_two {W : ℕ} (hW : 1 ≤ W) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    IsHSequence 1 A (parallelNormMinSeq W 2 A P₀) ∧
      (∀ k, Metric.hausdorffDist (parallelNormMinSeq W 2 A P₀ k)
            (parallelNormMinSeq W 2 A P₀ (k + 1)) =
          Metric.hausdorffDist (parallelNormMinSeq W 2 A P₀ k) A ∧
        Metric.hausdorffDist (parallelNormMinSeq W 2 A P₀ k) A =
          ‖subproblemDev 2 A (parallelArgMaxVertex W 2 A (parallelNormMinSeq W 2 A P₀ k))‖) ∧
      parallelNormMinSeq W 2 A P₀ = seqNormMinSeq 2 A P₀ := by
  have heq := parallelNormMinSeq_eq_seqNormMinSeq hW 2 A P₀
  exact ⟨heq ▸ (seqNormMinSeq_isHSequence_two hA hAne hAconv hP₀ hsub).1,
    fun k ↦ parallelNormMinSeq_hausdorffDist_step_eq_two hW hA hAne hAconv hP₀ hsub k, heq⟩

/-- For `1 ≤ W`, `1 < p`, and `0 < q`, `ConvexVectorOpt.parallelNormMinSeq W p A P₀` equals
`ConvexVectorOpt.seqNormMinSeq p A P₀` and forms an
$H(lpLowerConst q / lpUpperConst p q, A)$-sequence. -/
theorem parallelNormMinSeq_isHSequence_of_lp {W : ℕ} (hW : 1 ≤ W) {p : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀)
    (hsub : A ⊆ P₀) :
    IsHSequence (lpLowerConst q / lpUpperConst p q) A (parallelNormMinSeq W p A P₀) ∧
      parallelNormMinSeq W p A P₀ = seqNormMinSeq p A P₀ := by
  have heq := parallelNormMinSeq_eq_seqNormMinSeq hW p A P₀
  exact ⟨heq ▸ seqNormMinSeq_isHSequence_of_lp hp hq hA hAne hAconv hP₀ hsub, heq⟩

end SeqAndParHSeq

section CvopHSeq

variable {n q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
  {A P₀ : Set (EuclideanSpace ℝ (Fin q))}

/-- CVOP specialization of `ConvexVectorOpt.seqNormMinSeq_isHSequence_two`. -/
theorem seqNormMinSeq_isHSequence_two_cvop
    (hA : IsUpperImageSlice C X Γ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    IsHSequence 1 A (seqNormMinSeq 2 A P₀) ∧
      ∀ k, Metric.hausdorffDist (seqNormMinSeq 2 A P₀ k) (seqNormMinSeq 2 A P₀ (k + 1)) =
          Metric.hausdorffDist (seqNormMinSeq 2 A P₀ k) A ∧
        Metric.hausdorffDist (seqNormMinSeq 2 A P₀ k) A =
          ‖subproblemDev 2 A (argMaxVertex 2 A (seqNormMinSeq 2 A P₀ k))‖ :=
  seqNormMinSeq_isHSequence_two hA.isCompact hA.nonempty hA.convex hP₀ hsub

/-- CVOP specialization of `ConvexVectorOpt.seqNormMinSeq_isHSequence_of_lp`. -/
theorem seqNormMinSeq_isHSequence_of_lp_cvop {p : ℝ} (hp : 1 < p)
    (hStand : StandingAssumptions C X Γ) (hA : IsUpperImageSlice C X Γ A)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    IsHSequence (lpLowerConst q / lpUpperConst p q) A (seqNormMinSeq p A P₀) :=
  seqNormMinSeq_isHSequence_of_lp hp (Nat.lt_of_lt_of_le (by norm_num) hStand.two_le)
    hA.isCompact hA.nonempty hA.convex hP₀ hsub

/-- CVOP specialization of `ConvexVectorOpt.parallelNormMinSeq_isHSequence_two`. -/
theorem parallelNormMinSeq_isHSequence_two_cvop {W : ℕ} (hW : 1 ≤ W)
    (hA : IsUpperImageSlice C X Γ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    IsHSequence 1 A (parallelNormMinSeq W 2 A P₀) ∧
      (∀ k, Metric.hausdorffDist (parallelNormMinSeq W 2 A P₀ k)
            (parallelNormMinSeq W 2 A P₀ (k + 1)) =
          Metric.hausdorffDist (parallelNormMinSeq W 2 A P₀ k) A ∧
        Metric.hausdorffDist (parallelNormMinSeq W 2 A P₀ k) A =
          ‖subproblemDev 2 A (parallelArgMaxVertex W 2 A (parallelNormMinSeq W 2 A P₀ k))‖) ∧
      parallelNormMinSeq W 2 A P₀ = seqNormMinSeq 2 A P₀ :=
  parallelNormMinSeq_isHSequence_two hW hA.isCompact hA.nonempty hA.convex hP₀ hsub

/-- CVOP specialization of `ConvexVectorOpt.parallelNormMinSeq_isHSequence_of_lp`. -/
theorem parallelNormMinSeq_isHSequence_of_lp_cvop {W : ℕ} (hW : 1 ≤ W) {p : ℝ} (hp : 1 < p)
    (hStand : StandingAssumptions C X Γ) (hA : IsUpperImageSlice C X Γ A)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    IsHSequence (lpLowerConst q / lpUpperConst p q) A (parallelNormMinSeq W p A P₀) ∧
      parallelNormMinSeq W p A P₀ = seqNormMinSeq p A P₀ :=
  parallelNormMinSeq_isHSequence_of_lp hW hp (Nat.lt_of_lt_of_le (by norm_num) hStand.two_le)
    hA.isCompact hA.nonempty hA.convex hP₀ hsub

end CvopHSeq

end HSequenceBridges

/-! ### 2. Batch-Cutting Norm-Minimization Algorithm -/

section BatchAlgorithm

variable {q : ℕ}

/-- Extreme vertices of `P` whose $\ell_p$-deviation to `A` strictly exceeds tolerance `ε`. -/
noncomputable def eligibleVertices (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    Finset (EuclideanSpace ℝ (Fin q)) := by
  classical
  exact (vertexFinset P).filter fun v ↦ ε < lpNorm p (subproblemDev p A v)

/-- Definitional equality for `ConvexVectorOpt.eligibleVertices`. -/
theorem eligibleVertices_def (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    eligibleVertices p ε A P =
      (by
        classical
        exact (vertexFinset P).filter fun v ↦ ε < lpNorm p (subproblemDev p A v)) := rfl

/-- Membership characterization for `ConvexVectorOpt.eligibleVertices`. -/
@[simp, grind =]
theorem mem_eligibleVertices_iff {p ε : ℝ} {A P : Set (EuclideanSpace ℝ (Fin q))}
    {v : EuclideanSpace ℝ (Fin q)} :
    v ∈ eligibleVertices p ε A P ↔ v ∈ vertexFinset P ∧ ε < lpNorm p (subproblemDev p A v) := by
  classical
  rw [eligibleVertices_def]; simp only [Finset.mem_filter]

/-- Every eligible vertex belongs to `vertexFinset P`. -/
theorem eligibleVertices_subset_vertexFinset (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    eligibleVertices p ε A P ⊆ vertexFinset P := fun _ hv ↦ (mem_eligibleVertices_iff.mp hv).1

/-- Number `N_k^ε` of eligible vertices of `P` whose $\ell_p$-deviation strictly exceeds `ε`. -/
noncomputable def eligibleCount (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) : ℕ :=
  (eligibleVertices p ε A P).card

/-- Definitional equality for `ConvexVectorOpt.eligibleCount`. -/
theorem eligibleCount_def (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    eligibleCount p ε A P = (eligibleVertices p ε A P).card := rfl

/-- Eligible vertices of `P` sorted in non-increasing order of `vertexScore p A`. -/
noncomputable def sortedEligibleVertices (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    List (EuclideanSpace ℝ (Fin q)) := by
  classical
  exact (eligibleVertices p ε A P).toList.mergeSort
    fun u v ↦ decide (vertexScore p A v ≤ vertexScore p A u)

/-- Definitional equality for `ConvexVectorOpt.sortedEligibleVertices`. -/
theorem sortedEligibleVertices_def (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    sortedEligibleVertices p ε A P =
      (by
        classical
        exact (eligibleVertices p ε A P).toList.mergeSort
          fun u v ↦ decide (vertexScore p A v ≤ vertexScore p A u)) := rfl

/-- `ConvexVectorOpt.sortedEligibleVertices` has no duplicate vertices. -/
theorem sortedEligibleVertices_nodup (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    (sortedEligibleVertices p ε A P).Nodup := by
  classical
  rw [sortedEligibleVertices_def]; exact (Finset.nodup_toList _).mergeSort

/-- Membership characterization for `ConvexVectorOpt.sortedEligibleVertices`. -/
@[simp]
theorem mem_sortedEligibleVertices_iff {p ε : ℝ} {A P : Set (EuclideanSpace ℝ (Fin q))}
    {v : EuclideanSpace ℝ (Fin q)} :
    v ∈ sortedEligibleVertices p ε A P ↔ v ∈ eligibleVertices p ε A P := by
  classical
  rw [sortedEligibleVertices_def, List.mem_mergeSort, Finset.mem_toList]

/-- Pairwise non-increasing `vertexScore` ordering on `ConvexVectorOpt.sortedEligibleVertices`. -/
theorem sortedEligibleVertices_pairwise_ge (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    (sortedEligibleVertices p ε A P).Pairwise
      (fun u v ↦ vertexScore p A v ≤ vertexScore p A u) := by
  classical
  rw [sortedEligibleVertices_def]
  refine (List.pairwise_mergeSort ?_ ?_ _).imp fun h ↦ by simpa using h
  · intro a b c hab hbc; rw [decide_eq_true_iff] at hab hbc ⊢; exact hbc.trans hab
  · intro a b; rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact le_total _ _

private lemma vertexScore_injective_aux (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q))) :
    Function.Injective (vertexScore p A) := by
  intro u v huv
  have hlist : List.ofFn (fun i : Fin q ↦ u i) = List.ofFn (fun i : Fin q ↦ v i) := by
    simpa [vertexScore_def] using congrArg (fun z ↦ (ofLex z).2) huv
  ext i; exact congrFun (List.ofFn_injective hlist) i

private lemma argMaxVertex_isMax_vertexScore (p : ℝ) {A P : Set (EuclideanSpace ℝ (Fin q))}
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ∈ vertexFinset P) :
    vertexScore p A v ≤ vertexScore p A (argMaxVertex p A P) := by
  classical
  rw [argMaxVertex_def]
  have hS : (vertexFinset P).Nonempty := ⟨v, hv⟩
  have hdef : selectMaxVertex p A (vertexFinset P) =
      (Finset.exists_max_image (vertexFinset P) (vertexScore p A) hS).choose :=
    dite_eq_left_of_eq_true (eq_true hS)
  rw [hdef]
  exact (Finset.exists_max_image (vertexFinset P) (vertexScore p A) hS).choose_spec.2 v hv

/-- If `P` is a convex polytope and `eligibleVertices p ε A P` is nonempty, then
`ConvexVectorOpt.argMaxVertex p A P` lies in `eligibleVertices p ε A P`. -/
theorem argMaxVertex_mem_eligibleVertices_of_nonempty {p ε : ℝ}
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hP : Convex.IsPolytope P)
    (hne : (eligibleVertices p ε A P).Nonempty) :
    argMaxVertex p A P ∈ eligibleVertices p ε A P := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨hvV, hv_gt⟩ := mem_eligibleVertices_iff.mp hv
  have hv_ext := (mem_vertexFinset_iff hP).mp hvV
  rw [mem_eligibleVertices_iff]
  exact ⟨(mem_vertexFinset_iff hP).mpr (argMaxVertex_mem_extremePoints p hP ⟨v, extremePoints_subset
    hv_ext⟩), hv_gt.trans_le (argMaxVertex_isMaxOn p hP hv_ext)⟩

/-- When `1 ≤ p`, `P` is a convex polytope containing nonempty compact convex `A`, and
`ε < lpHausdorffDist p P A`, `ConvexVectorOpt.argMaxVertex p A P` is eligible. -/
theorem argMaxVertex_mem_eligibleVertices {p ε : ℝ} (hp : 1 ≤ p)
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP : Convex.IsPolytope P) (hsub : A ⊆ P)
    (hlt : ε < lpHausdorffDist p P A) : argMaxVertex p A P ∈ eligibleVertices p ε A P := by
  rw [mem_eligibleVertices_iff]
  refine ⟨(mem_vertexFinset_iff hP).mpr (argMaxVertex_mem_extremePoints p hP (hAne.mono hsub)), ?_⟩
  rwa [lpNorm_argMaxVertex_eq_lpHausdorffDist hp hP hA hAne hAconv hsub]

/-- Whenever `argMaxVertex p A P` is eligible, it is the head of
`ConvexVectorOpt.sortedEligibleVertices p ε A P`. -/
theorem head?_sortedEligibleVertices {p ε : ℝ} {A P : Set (EuclideanSpace ℝ (Fin q))}
    (hmem : argMaxVertex p A P ∈ eligibleVertices p ε A P) :
    (sortedEligibleVertices p ε A P).head? = some (argMaxVertex p A P) := by
  cases hlist : sortedEligibleVertices p ε A P with
  | nil =>
    have hmem' := mem_sortedEligibleVertices_iff.mpr hmem
    rw [hlist] at hmem'; exact False.elim (List.not_mem_nil hmem')
  | cons h t =>
    simp only [List.head?_cons, Option.some.injEq]
    have hpair := sortedEligibleVertices_pairwise_ge p ε A P
    rw [hlist, List.pairwise_cons] at hpair
    have hh_mem : h ∈ sortedEligibleVertices p ε A P := by rw [hlist]; simp
    have hhV := eligibleVertices_subset_vertexFinset p ε A P
      (mem_sortedEligibleVertices_iff.mp hh_mem)
    rcases List.mem_cons.mp (by rw [← hlist]; exact mem_sortedEligibleVertices_iff.mpr hmem) with
      rfl | ham_t
    · rfl
    · exact vertexScore_injective_aux p A
        (le_antisymm (argMaxVertex_isMax_vertexScore p hhV) (hpair.1 _ ham_t))

/-- Head characterization of `ConvexVectorOpt.sortedEligibleVertices` assuming `P` is a polytope
and `eligibleVertices p ε A P` is nonempty. -/
theorem head?_sortedEligibleVertices_of_nonempty {p ε : ℝ} {A P : Set (EuclideanSpace ℝ (Fin q))}
    (hP : Convex.IsPolytope P) (hne : (eligibleVertices p ε A P).Nonempty) :
    (sortedEligibleVertices p ε A P).head? = some (argMaxVertex p A P) :=
  head?_sortedEligibleVertices (argMaxVertex_mem_eligibleVertices_of_nonempty hP hne)

/-- Batch cut set `C_k` consisting of the top `min K N_k^ε` eligible vertices sorted by
`vertexScore p A`. -/
noncomputable def batchCutSet (K : ℕ) (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    Finset (EuclideanSpace ℝ (Fin q)) := by
  classical
  exact ((sortedEligibleVertices p ε A P).take K).toFinset

/-- Definitional equality for `ConvexVectorOpt.batchCutSet`. -/
theorem batchCutSet_def (K : ℕ) (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    batchCutSet K p ε A P =
      (by
        classical
        exact ((sortedEligibleVertices p ε A P).take K).toFinset) := rfl

/-- Every vertex in `ConvexVectorOpt.batchCutSet K p ε A P` is eligible. -/
theorem batchCutSet_subset_eligible (K : ℕ) (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    batchCutSet K p ε A P ⊆ eligibleVertices p ε A P := by
  classical
  intro v hv; rw [batchCutSet_def, List.mem_toFinset] at hv
  exact mem_sortedEligibleVertices_iff.mp (List.mem_of_mem_take hv)

/-- Cardinality of `ConvexVectorOpt.batchCutSet K p ε A P` equals
`min K (eligibleCount p ε A P)`. -/
theorem batchCutSet_card_eq (K : ℕ) (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    (batchCutSet K p ε A P).card = min K (eligibleCount p ε A P) := by
  classical
  rw [batchCutSet_def, List.toFinset_card_of_nodup ((sortedEligibleVertices_nodup p ε A P).sublist
      (List.take_sublist K _)), List.length_take, sortedEligibleVertices_def,
    (List.mergeSort_perm _ _).length_eq, Finset.length_toList, eligibleCount_def]

/-- When `1 ≤ K` and `argMaxVertex p A P` is eligible, it belongs to `batchCutSet K p ε A P`. -/
theorem argMaxVertex_mem_batchCutSet {K : ℕ} (hK : 1 ≤ K) {p ε : ℝ}
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hmem : argMaxVertex p A P ∈ eligibleVertices p ε A P) :
    argMaxVertex p A P ∈ batchCutSet K p ε A P := by
  classical
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp (head?_sortedEligibleVertices hmem)
  rw [batchCutSet_def, List.mem_toFinset, ht, ← Nat.sub_add_cancel hK, List.take_succ_cons]
  exact List.mem_cons_self

/-- One step of the batch-cutting norm-minimization algorithm, intersecting `P` with all
supporting halfspace cuts generated by `batchCutSet K p ε A P` when eligible vertices exist. -/
noncomputable def batchNormMinStep (K : ℕ) (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    Set (EuclideanSpace ℝ (Fin q)) := by
  classical
  exact if (eligibleVertices p ε A P).Nonempty then
    P ∩ ⋂ v ∈ batchCutSet K p ε A P, subproblemCut p A v
  else P

/-- Definitional equality for `ConvexVectorOpt.batchNormMinStep`. -/
theorem batchNormMinStep_def (K : ℕ) (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    batchNormMinStep K p ε A P =
      (by
        classical
        exact if (eligibleVertices p ε A P).Nonempty then
          P ∩ ⋂ v ∈ batchCutSet K p ε A P, subproblemCut p A v
        else P) := rfl

private lemma batchNormMinStep_subset (K : ℕ) (p ε : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    batchNormMinStep K p ε A P ⊆ P := by
  classical
  rw [batchNormMinStep_def]; split_ifs; exacts [Set.inter_subset_left, Subset.rfl]

/-- Batch-cutting norm-minimization outer-approximation sequence `{P_k}_{k ≥ 0}`. -/
noncomputable def batchNormMinSeq (K : ℕ) (p ε : ℝ) (A P₀ : Set (EuclideanSpace ℝ (Fin q))) :
    ℕ → Set (EuclideanSpace ℝ (Fin q)) :=
  Nat.rec P₀ fun _ P ↦ batchNormMinStep K p ε A P

/-- Initial polytope of `ConvexVectorOpt.batchNormMinSeq`. -/
@[simp] theorem batchNormMinSeq_zero (K : ℕ) (p ε : ℝ) (A P₀ : Set (EuclideanSpace ℝ (Fin q))) :
    batchNormMinSeq K p ε A P₀ 0 = P₀ := rfl

/-- Inductive step of `ConvexVectorOpt.batchNormMinSeq`. -/
@[simp] theorem batchNormMinSeq_succ (K : ℕ) (p ε : ℝ) (A P₀ : Set (EuclideanSpace ℝ (Fin q)))
    (k : ℕ) : batchNormMinSeq K p ε A P₀ (k + 1) =
      batchNormMinStep K p ε A (batchNormMinSeq K p ε A P₀ k) := rfl

private lemma argMaxVertex_notMem_of_not_subset_aux {p : ℝ} (hp : 1 ≤ p)
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hP : Convex.IsPolytope P) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hsub : A ⊆ P) (hnot : ¬ P ⊆ A) :
    0 < lpNorm p (subproblemDev p A (argMaxVertex p A P)) := by
  obtain ⟨x, hxP, hxA⟩ := Set.not_subset.mp hnot
  have hinf_pos : 0 < infLpDist p x A := by
    rw [infLpDist_eq_lpDist_lpProj hp hA hAne x, lpDist_def]
    exact lpNorm_pos_of_ne_zero hp (sub_ne_zero.mpr fun h ↦ hxA (h ▸ lpProj_mem hp hA hAne x))
  obtain ⟨v₀, _, hv₀max⟩ :=
    exists_mem_extremePoints_isMaxOn_infLpDist hp hP (hAne.mono hsub) hA hAne hAconv
  rw [lpNorm_argMaxVertex_eq_lpHausdorffDist hp hP hA hAne hAconv hsub,
    lpHausdorffDist_eq_sSup_infLpDist_of_subset p hsub]
  exact hinf_pos.trans_le
    (le_csSup ⟨infLpDist p v₀ A, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ hv₀max hy⟩ ⟨x, hxP, rfl⟩)

private lemma batchCutSet_one_eq_singleton {p ε : ℝ} {A P : Set (EuclideanSpace ℝ (Fin q))}
    (hmem : argMaxVertex p A P ∈ eligibleVertices p ε A P) :
    batchCutSet 1 p ε A P = {argMaxVertex p A P} := by
  classical
  rw [batchCutSet_def, List.take_one, head?_sortedEligibleVertices hmem]; simp

/-- For `K = 1` and `ε = 0`, one batch step reduces to `ConvexVectorOpt.seqNormMinStep`. -/
theorem batchNormMinStep_one_zero_eq_seqNormMinStep {p : ℝ} (hp : 1 ≤ p)
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP : Convex.IsPolytope P) (hsub : A ⊆ P) :
    batchNormMinStep 1 p 0 A P = seqNormMinStep p A P := by
  classical
  rw [batchNormMinStep_def, seqNormMinStep_def]
  by_cases hPA : P ⊆ A
  · have hempty : ¬ (eligibleVertices p 0 A P).Nonempty := by
      rintro ⟨v, hv⟩
      obtain ⟨hvV, hvpos⟩ := mem_eligibleVertices_iff.mp hv
      have hvA : v ∈ A := hPA (extremePoints_subset ((mem_vertexFinset_iff hP).mp hvV))
      have hdev0 : subproblemDev p A v = 0 := by
        rw [subproblemDev_def, subproblemSol_def, lpProj_eq_self_of_mem hp hA hvA, sub_self]
      rw [hdev0, lpNorm_zero] at hvpos; exact lt_irrefl 0 hvpos
    simp only [hempty, ↓reduceIte, hPA]
  · have hmem : argMaxVertex p A P ∈ eligibleVertices p 0 A P := by
      rw [mem_eligibleVertices_iff]
      exact ⟨(mem_vertexFinset_iff hP).mpr (argMaxVertex_mem_extremePoints p hP (hAne.mono hsub)),
        argMaxVertex_notMem_of_not_subset_aux hp hP hA hAne hAconv hsub hPA⟩
    have hne : (eligibleVertices p 0 A P).Nonempty := ⟨_, hmem⟩
    simp only [hne, ↓reduceIte, hPA, batchCutSet_one_eq_singleton hmem,
      Finset.set_biInter_singleton]

/-- For `K = 1` and `ε = 0`, `ConvexVectorOpt.batchNormMinSeq 1 p 0 A P₀` equals
`ConvexVectorOpt.seqNormMinSeq p A P₀`. -/
theorem batchNormMinSeq_one_zero_eq_seqNormMinSeq {p : ℝ} (hp : 1 ≤ p)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    batchNormMinSeq 1 p 0 A P₀ = seqNormMinSeq p A P₀ := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    have hinv := seqNormMinSeq_isPolytope_and_superset p hP₀ hA hsub k
    rw [batchNormMinSeq_succ, seqNormMinSeq_succ, ih]
    exact batchNormMinStep_one_zero_eq_seqNormMinStep hp hA hAne hAconv hinv.1 hinv.2

/-- For `K = 1`, `ε = 0`, and `1 ≤ W`, `ConvexVectorOpt.batchNormMinSeq 1 p 0 A P₀` equals
`ConvexVectorOpt.parallelNormMinSeq W p A P₀`. -/
theorem batchNormMinSeq_one_zero_eq_parallelNormMinSeq {W : ℕ} (hW : 1 ≤ W) {p : ℝ} (hp : 1 ≤ p)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    batchNormMinSeq 1 p 0 A P₀ = parallelNormMinSeq W p A P₀ := by
  rw [batchNormMinSeq_one_zero_eq_seqNormMinSeq hp hA hAne hAconv hP₀ hsub,
    parallelNormMinSeq_eq_seqNormMinSeq hW]

/-- Every iterate of `ConvexVectorOpt.batchNormMinSeq K p ε A P₀` is a convex polytope containing
`A`. -/
theorem batchNormMinSeq_isPolytope_and_superset (K : ℕ) (p ε : ℝ)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hP₀ : Convex.IsPolytope P₀) (hA : IsCompact A)
    (hsub : A ⊆ P₀) :
    ∀ k, Convex.IsPolytope (batchNormMinSeq K p ε A P₀ k) ∧
      A ⊆ batchNormMinSeq K p ε A P₀ k := by
  intro k; induction k with
  | zero => exact ⟨hP₀, hsub⟩
  | succ k ih =>
    classical
    rw [batchNormMinSeq_succ, batchNormMinStep_def]; split_ifs
    · refine ⟨?_, Set.subset_inter ih.2 (Set.subset_iInter₂ fun v _ ↦
        subset_subproblemCut p hA.isBounded v)⟩
      simp_rw [subproblemCut_def]
      exact isPolytope_inter_biInter_inwardHalfspace ih.1 (batchCutSet K p ε A _)
        (fun v ↦ subproblemNormal p A v) A
    · exact ih

/-- For `K = 1` and `0 ≤ ε`, `ConvexVectorOpt.batchNormMinSeq 1 p ε A P₀` equals
`ConvexVectorOpt.seqNormMinAlgIter p ε A P₀`. -/
theorem batchNormMinSeq_one_eq_seqNormMinAlgIter {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    batchNormMinSeq 1 p ε A P₀ = seqNormMinAlgIter p ε A P₀ := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    classical
    have hinv := seqNormMinAlgIter_isPolytope_and_superset p ε hP₀ hA hsub k
    rw [batchNormMinSeq_succ, seqNormMinAlgIter_succ, ih, batchNormMinStep_def]
    set P := seqNormMinAlgIter p ε A P₀ k
    by_cases hstop : lpNorm p (subproblemDev p A (argMaxVertex p A P)) ≤ ε
    · have hempty : ¬ (eligibleVertices p ε A P).Nonempty := fun ⟨v, hv⟩ ↦ by
        obtain ⟨hvV, _⟩ := mem_eligibleVertices_iff.mp hv
        linarith [argMaxVertex_isMaxOn (A := A) p hinv.1 ((mem_vertexFinset_iff hinv.1).mp hvV)]
      simp only [hempty, ↓reduceIte, hstop]
    · have hgt : ε < lpNorm p (subproblemDev p A (argMaxVertex p A P)) := lt_of_not_ge hstop
      have hPA : ¬ P ⊆ A := fun hsubA ↦ by
        have hvA := hsubA (extremePoints_subset (argMaxVertex_mem_extremePoints (A := A) p hinv.1
          (hAne.mono hinv.2)))
        have hdev0 : subproblemDev p A (argMaxVertex p A P) = 0 := by
          rw [subproblemDev_def, subproblemSol_def, lpProj_eq_self_of_mem hp hA hvA, sub_self]
        linarith [hε.trans_lt hgt, hdev0 ▸ lpNorm_zero (q := q) p]
      have hmem : argMaxVertex p A P ∈ eligibleVertices p ε A P := by
        rw [mem_eligibleVertices_iff]
        exact ⟨(mem_vertexFinset_iff hinv.1).mpr
          (argMaxVertex_mem_extremePoints p hinv.1 (hAne.mono hinv.2)), hgt⟩
      have hne : (eligibleVertices p ε A P).Nonempty := ⟨_, hmem⟩
      simp only [hne, ↓reduceIte, hstop, batchCutSet_one_eq_singleton hmem,
        Finset.set_biInter_singleton, seqNormMinStep_def, hPA]

/-- The batch-cutting polytope sequence `ConvexVectorOpt.batchNormMinSeq K p ε A P₀` is
antitone (nested). -/
theorem batchNormMinSeq_antitone (K : ℕ) (p ε : ℝ) (A P₀ : Set (EuclideanSpace ℝ (Fin q))) :
    Antitone (batchNormMinSeq K p ε A P₀) := by
  intro m n hmn; induction n, hmn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact (batchNormMinStep_subset K p ε A (batchNormMinSeq K p ε A P₀ n)).trans ih

/-- The Euclidean Hausdorff error `k ↦ Metric.hausdorffDist (batchNormMinSeq K p ε A P₀ k) A` is
non-increasing. -/
theorem batchNormMinSeq_hausdorffDist_antitone (K : ℕ) (p ε : ℝ)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hP₀ : Convex.IsPolytope P₀) (hA : IsCompact A)
    (hAne : A.Nonempty) (hsub : A ⊆ P₀) :
    Antitone (fun k ↦ Metric.hausdorffDist (batchNormMinSeq K p ε A P₀ k) A) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hk_inv := batchNormMinSeq_isPolytope_and_superset K p ε hP₀ hA hsub k
  have hnext_inv := batchNormMinSeq_isPolytope_and_superset K p ε hP₀ hA hsub (k + 1)
  rw [← lpHausdorffDist_two_eq_hausdorffDist hnext_inv.1.isCompact (hAne.mono hnext_inv.2) hA hAne,
    ← lpHausdorffDist_two_eq_hausdorffDist hk_inv.1.isCompact (hAne.mono hk_inv.2) hA hAne]
  exact lpHausdorffDist_mono_left (by norm_num) hk_inv.1.isCompact hnext_inv.2
    (batchNormMinSeq_antitone K p ε A P₀ (Nat.le_succ k))

private lemma batchNormMinSeq_step_subset_single_cut {K : ℕ} (hK : 1 ≤ K) {p ε : ℝ} (hp : 1 ≤ p)
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP : Convex.IsPolytope P) (hsub : A ⊆ P)
    (hgt : ε < lpHausdorffDist p P A) :
    batchNormMinStep K p ε A P ⊆ P ∩ subproblemCut p A (argMaxVertex p A P) := by
  classical
  have hmem := argMaxVertex_mem_eligibleVertices hp hA hAne hAconv hP hsub hgt
  have hne : (eligibleVertices p ε A P).Nonempty := ⟨_, hmem⟩
  rw [batchNormMinStep_def]; simp only [hne, ↓reduceIte]
  exact Set.inter_subset_inter_right P
    (Set.biInter_subset_of_mem (argMaxVertex_mem_batchCutSet hK hmem))

/-- At any active step `ε < lpHausdorffDist p (P_k) A` (`1 ≤ K`, `1 ≤ p`), batch cutting yields
Euclidean Hausdorff error no larger than the single farthest-vertex cut alone. -/
theorem batchNormMinSeq_hausdorffDist_le_single_cut {K : ℕ} (hK : 1 ≤ K) {p ε : ℝ} (hp : 1 ≤ p)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) (k : ℕ)
    (hgt : ε < lpHausdorffDist p (batchNormMinSeq K p ε A P₀ k) A) :
    Metric.hausdorffDist (batchNormMinSeq K p ε A P₀ (k + 1)) A ≤
      Metric.hausdorffDist (batchNormMinSeq K p ε A P₀ k ∩
        subproblemCut p A (argMaxVertex p A (batchNormMinSeq K p ε A P₀ k))) A := by
  let P_k := batchNormMinSeq K p ε A P₀ k
  let P_single := P_k ∩ subproblemCut p A (argMaxVertex p A P_k)
  have hk_inv := batchNormMinSeq_isPolytope_and_superset K p ε hP₀ hA hsub k
  have hnext_inv := batchNormMinSeq_isPolytope_and_superset K p ε hP₀ hA hsub (k + 1)
  have hsingle_poly : Convex.IsPolytope P_single := by
    dsimp only [P_single]
    rw [subproblemCut_def]
    exact isPolytope_inter_inwardHalfspace hk_inv.1 _ A
  have hsingle_subA : A ⊆ P_single :=
    Set.subset_inter hk_inv.2 (subset_subproblemCut p hA.isBounded _)
  rw [← lpHausdorffDist_two_eq_hausdorffDist hnext_inv.1.isCompact (hAne.mono hnext_inv.2) hA hAne,
    ← lpHausdorffDist_two_eq_hausdorffDist hsingle_poly.isCompact (hAne.mono hsingle_subA) hA hAne]
  exact lpHausdorffDist_mono_left (by norm_num) hsingle_poly.isCompact hnext_inv.2
    (batchNormMinSeq_step_subset_single_cut hK hp hA hAne hAconv hk_inv.1 hk_inv.2 hgt)

/-- For `ε = 0`, `1 ≤ K`, and `1 ≤ p`, one step of batch cutting always produces a Euclidean
Hausdorff error no larger than the single farthest-vertex cut alone. -/
theorem batchNormMinSeq_hausdorffDist_le_single_cut_zero {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp : 1 ≤ p)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) (k : ℕ) :
    Metric.hausdorffDist (batchNormMinSeq K p 0 A P₀ (k + 1)) A ≤
      Metric.hausdorffDist (batchNormMinSeq K p 0 A P₀ k ∩
        subproblemCut p A (argMaxVertex p A (batchNormMinSeq K p 0 A P₀ k))) A := by
  let P_k := batchNormMinSeq K p 0 A P₀ k
  have hk_inv := batchNormMinSeq_isPolytope_and_superset K p 0 hP₀ hA hsub k
  by_cases hPkA : P_k ⊆ A
  · have hnext_inv := batchNormMinSeq_isPolytope_and_superset K p 0 hP₀ hA hsub (k + 1)
    have hnext_eqA : batchNormMinSeq K p 0 A P₀ (k + 1) = A :=
      Subset.antisymm ((batchNormMinSeq_antitone K p 0 A P₀ (Nat.le_succ k)).trans hPkA)
        hnext_inv.2
    rw [hnext_eqA, Metric.hausdorffDist_self_zero]; exact Metric.hausdorffDist_nonneg
  · have hpos := argMaxVertex_notMem_of_not_subset_aux hp hk_inv.1 hA hAne hAconv hk_inv.2 hPkA
    rw [lpNorm_argMaxVertex_eq_lpHausdorffDist hp hk_inv.1 hA hAne hAconv hk_inv.2] at hpos
    exact batchNormMinSeq_hausdorffDist_le_single_cut hK hp hA hAne hAconv hP₀ hsub k hpos

/-- Once `lpHausdorffDist p (batchNormMinSeq K p ε A P₀ k) A ≤ ε` (`1 ≤ p`), no eligible vertices
remain and `batchNormMinSeq K p ε A P₀` remains stationary thereafter. -/
theorem batchNormMinSeq_stationary_of_le (K : ℕ) {p ε : ℝ} (hp : 1 ≤ p)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) {k : ℕ}
    (hle : lpHausdorffDist p (batchNormMinSeq K p ε A P₀ k) A ≤ ε) :
    eligibleVertices p ε A (batchNormMinSeq K p ε A P₀ k) = ∅ ∧
      ∀ m, k ≤ m → batchNormMinSeq K p ε A P₀ m = batchNormMinSeq K p ε A P₀ k := by
  have hk_inv := batchNormMinSeq_isPolytope_and_superset K p ε hP₀ hA hsub k
  have hempty : eligibleVertices p ε A (batchNormMinSeq K p ε A P₀ k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨hvV, _⟩ := mem_eligibleVertices_iff.mp hv
    have hv_le := argMaxVertex_isMaxOn (A := A) p hk_inv.1 ((mem_vertexFinset_iff hk_inv.1).mp hvV)
    rw [lpNorm_argMaxVertex_eq_lpHausdorffDist hp hk_inv.1 hA hAne hAconv hk_inv.2] at hv_le
    linarith
  refine ⟨hempty, fun m hm ↦ ?_⟩
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    classical
    rw [batchNormMinSeq_succ, ih, batchNormMinStep_def, hempty]; simp

end BatchAlgorithm

/-! ### 3. $O(k^{2/(1-q)})$ Convergence Rate and Finite Termination -/

section ConvergenceRate

private lemma lpRatio_le_one {q : ℕ} {p : ℝ} (hp : 0 < p) (hq : 1 ≤ q) :
    lpLowerConst q / lpUpperConst p q ≤ 1 := by
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hlow : lpLowerConst q ≤ 1 := by
    rw [lpLowerConst_def]; exact Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
  have hup : 1 ≤ lpUpperConst p q := by
    rw [lpUpperConst_def]; exact Real.one_le_rpow hq1 (one_div_nonneg.mpr hp.le)
  exact div_le_one_of_le₀ (hlow.trans hup) (zero_le_one.trans hup)

private lemma batch_step_geometry {q : ℕ} {p : ℝ} (hp : 1 < p) (hq : 0 < q)
    {A P_i : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hPi : Convex.IsPolytope P_i) (hAi : A ⊆ P_i)
    (hpos : 0 < Metric.hausdorffDist P_i A) :
    let v := argMaxVertex p A P_i; let y := subproblemSol p A v; let z := subproblemDev p A v
    let w := subproblemNormal p A v; let u := ‖w‖⁻¹ • w
    let c := lpLowerConst q / lpUpperConst p q
    v ∈ P_i ∧ y ∈ A ∧ z = y - v ∧ ‖u‖ = 1 ∧ (∀ a ∈ A, 0 ≤ inner ℝ u (a - y)) ∧
      (∀ x ∈ P_i ∩ subproblemCut p A v, 0 ≤ inner ℝ u (x - y)) ∧
      c * Metric.hausdorffDist P_i A ≤ inner ℝ u z ∧ c * ‖z‖ ≤ inner ℝ u z ∧
      ‖z‖ ≤ c⁻¹ * Metric.hausdorffDist P_i A := by
  intro v y z w u c
  have hPne := hAne.mono hAi; have hlow_pos := lpLowerConst_pos hq
  have hup_pos := lpUpperConst_pos (zero_lt_one.trans hp) hq
  have hlp_pos : 0 < lpNorm p z := by
    rw [lpNorm_argMaxVertex_eq_lpHausdorffDist hp.le hPi hA hAne hAconv hAi]
    exact (mul_pos hlow_pos hpos).trans_le
      (lpLowerConst_mul_hausdorffDist_le_lpHausdorffDist hp.le hq hPi.isCompact hPne hA hAne)
  have hv_not : v ∉ A := fun hvA ↦ by
    have hz0 : z = 0 := by
      dsimp only [z, y]
      rw [subproblemDev_def, subproblemSol_def, lpProj_eq_self_of_mem hp.le hA hvA, sub_self]
    rw [hz0, lpNorm_zero] at hlp_pos; exact lt_irrefl 0 hlp_pos
  have hz_ne : z ≠ 0 := fun hz0 ↦ by rw [hz0, lpNorm_zero] at hlp_pos; exact lt_irrefl 0 hlp_pos
  have hw_ne : w ≠ 0 := by
    dsimp only [w]; rw [subproblemNormal_def]; exact lpNormGrad_ne_zero hp hz_ne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hwu : ∀ x, inner ℝ u x = ‖w‖⁻¹ * inner ℝ w x := fun x ↦ by
    dsimp only [u]; rw [inner_smul_left, RCLike.conj_to_real]
  have hw_le_up : ‖w‖ ≤ lpUpperConst p q := by
    dsimp only [w]; rw [subproblemNormal_def]; exact norm_lpNormGrad_le_lpUpperConst hp hq hz_ne
  have huz_eq : inner ℝ u z = lpNorm p z / ‖w‖ := by
    rw [hwu, div_eq_inv_mul]; congr 1
    dsimp only [w]; rw [subproblemNormal_def]; exact inner_lpNormGrad_self hp hz_ne
  have hlow_hd : lpLowerConst q * Metric.hausdorffDist P_i A ≤ lpNorm p z := by
    rw [lpNorm_argMaxVertex_eq_lpHausdorffDist hp.le hPi hA hAne hAconv hAi]
    exact lpLowerConst_mul_hausdorffDist_le_lpHausdorffDist hp.le hq hPi.isCompact hPne hA hAne
  have hlow_z := lpLowerConst_mul_norm_le_lpNorm hp.le hq z
  have hup_hd : lpNorm p z ≤ lpUpperConst p q * Metric.hausdorffDist P_i A := by
    rw [lpNorm_argMaxVertex_eq_lpHausdorffDist hp.le hPi hA hAne hAconv hAi]
    exact lpHausdorffDist_le_lpUpperConst_mul_hausdorffDist hp.le hq hPi.isCompact hPne hA hAne
  refine ⟨extremePoints_subset (argMaxVertex_mem_extremePoints p hPi hPne),
    lpProj_mem hp.le hA hAne v, subproblemDev_def p A v, hu_norm, fun a ha ↦ ?_,
    fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · rw [hwu]; refine mul_nonneg (inv_nonneg.mpr hw_pos.le) ?_
    dsimp only [w, y]
    rw [subproblemNormal_def, subproblemSol_def, subproblemDev_def, subproblemSol_def]
    exact inner_lpNormGrad_sub_lpProj_nonneg hp hA hAne hAconv hv_not ha
  · rw [hwu]; have hmem := hx.2
    rw [mem_subproblemCut_iff, sInf_inner_subproblemNormal_eq hp hA hAne hAconv hv_not] at hmem
    exact mul_nonneg (inv_nonneg.mpr hw_pos.le) (by rw [inner_sub_right, sub_nonneg]; exact hmem)
  · rw [huz_eq, show c * Metric.hausdorffDist P_i A =
        (lpLowerConst q * Metric.hausdorffDist P_i A) / lpUpperConst p q by dsimp [c]; ring]
    exact (div_le_div_of_nonneg_right hlow_hd hup_pos.le).trans
      (div_le_div_of_nonneg_left (lpNorm_nonneg p z) hw_pos hw_le_up)
  · rw [huz_eq, show c * ‖z‖ = (lpLowerConst q * ‖z‖) / lpUpperConst p q by dsimp [c]; ring]
    exact (div_le_div_of_nonneg_right hlow_z hup_pos.le).trans
      (div_le_div_of_nonneg_left (lpNorm_nonneg p z) hw_pos hw_le_up)
  · rw [show c⁻¹ = lpUpperConst p q / lpLowerConst q by dsimp [c]; rw [inv_div]]
    calc ‖z‖ = (lpLowerConst q * ‖z‖) / lpLowerConst q := by field_simp
      _ ≤ (lpUpperConst p q * Metric.hausdorffDist P_i A) / lpLowerConst q :=
          div_le_div_of_nonneg_right (hlow_z.trans hup_hd) hlow_pos.le
      _ = (lpUpperConst p q / lpLowerConst q) * Metric.hausdorffDist P_i A := by ring

private lemma batch_quad_sep {q : ℕ} {η c : ℝ} (hη : 0 < η) (hc_pos : 0 < c) (hc_le : c ≤ 1)
    {uᵢ uⱼ yᵢ yⱼ vⱼ zⱼ : EuclideanSpace ℝ (Fin q)} (huᵢ : ‖uᵢ‖ = 1) (huⱼ : ‖uⱼ‖ = 1)
    (hzⱼ : zⱼ = yⱼ - vⱼ) (hsuppᵢ : 0 ≤ inner ℝ uᵢ (yⱼ - yᵢ)) (hsuppⱼ : 0 ≤ inner ℝ uⱼ (yᵢ - yⱼ))
    (hcut : 0 ≤ inner ℝ uᵢ (vⱼ - yᵢ)) (hd_ge : c * ‖zⱼ‖ ≤ inner ℝ uⱼ zⱼ)
    (hz_small : ‖zⱼ‖ ≤ η * c / 2) :
    η * inner ℝ uⱼ zⱼ ≤ ‖(yᵢ - η • uᵢ) - (yⱼ - η • uⱼ)‖ ^ 2 := by
  let d : ℝ := inner ℝ uⱼ zⱼ; let t : ℝ := ‖uᵢ - uⱼ‖
  have hdev := (norm_deviation_sub_ge_of_inner_supp hη.le hsuppᵢ hsuppⱼ).2.2
  have hinner_ge : inner ℝ uᵢ zⱼ ≤ inner ℝ uᵢ (yⱼ - yᵢ) := by
    rw [show yⱼ - yᵢ = (vⱼ - yᵢ) + zⱼ by rw [hzⱼ]; abel, inner_add_right]; linarith
  have hinner_uu : inner ℝ uᵢ uⱼ = 1 - t ^ 2 / 2 := by
    have ht2 : t ^ 2 = 2 - 2 * inner ℝ uᵢ uⱼ := by
      dsimp only [t]; rw [norm_sub_sq_real, huᵢ, huⱼ]; ring
    linarith
  have horth : inner ℝ uⱼ (zⱼ - d • uⱼ) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, huⱼ, one_pow, mul_one]
    dsimp only [d]; ring
  have hproj_norm : ‖zⱼ - d • uⱼ‖ ≤ ‖zⱼ‖ := by
    have hsq : ‖zⱼ - d • uⱼ‖ ^ 2 ≤ ‖zⱼ‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_of_nonneg ((mul_nonneg hc_pos.le (norm_nonneg _)).trans hd_ge), huⱼ, mul_one]
      have hd_def : inner ℝ uⱼ zⱼ = d := rfl
      rw [hd_def]; nlinarith [sq_nonneg d]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hiz_ge : d * (1 - t ^ 2 / 2) - t * ‖zⱼ‖ ≤ inner ℝ uᵢ zⱼ := by
    have hperp : inner ℝ uᵢ (zⱼ - d • uⱼ) = inner ℝ (uᵢ - uⱼ) (zⱼ - d • uⱼ) := by
      rw [inner_sub_left, horth, sub_zero]
    have hcs : -inner ℝ (uᵢ - uⱼ) (zⱼ - d • uⱼ) ≤ t * ‖zⱼ‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm _ _).trans
        (by rw [norm_neg]; exact mul_le_mul_of_nonneg_left hproj_norm (norm_nonneg _))
    calc d * (1 - t ^ 2 / 2) - t * ‖zⱼ‖
        = inner ℝ uᵢ (d • uⱼ) - t * ‖zⱼ‖ := by rw [inner_smul_right, hinner_uu]
      _ ≤ inner ℝ uᵢ (d • uⱼ) + inner ℝ (uᵢ - uⱼ) (zⱼ - d • uⱼ) := by linarith
      _ = inner ℝ uᵢ (d • uⱼ + (zⱼ - d • uⱼ)) := by rw [← hperp, ← inner_add_right]
      _ = inner ℝ uᵢ zⱼ := by rw [add_sub_cancel]
  have hd_le : d ≤ η / 2 := ((real_inner_le_norm _ _).trans_eq (by rw [huⱼ, one_mul])).trans
    (hz_small.trans (by have := mul_le_mul_of_nonneg_left hc_le hη.le; linarith))
  have hquad1 : (η ^ 2 / 2) * t ^ 2 - 2 * η * ‖zⱼ‖ * t + 2 * η * d ≤
      ‖(yᵢ - η • uᵢ) - (yⱼ - η • uⱼ)‖ ^ 2 := by
    have hpoly : η ^ 2 * t ^ 2 + 2 * η * (d * (1 - t ^ 2 / 2) - t * ‖zⱼ‖) =
        η * (η - d) * t ^ 2 - 2 * η * ‖zⱼ‖ * t + 2 * η * d := by ring
    have hcoeff : (η ^ 2 / 2) * t ^ 2 ≤ η * (η - d) * t ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg t)
    linarith [mul_le_mul_of_nonneg_left (hiz_ge.trans hinner_ge) (by positivity : 0 ≤ 2 * η)]
  have hcomplete : 2 * η * d - 2 * ‖zⱼ‖ ^ 2 ≤
      (η ^ 2 / 2) * t ^ 2 - 2 * η * ‖zⱼ‖ * t + 2 * η * d := by
    have hid : (η ^ 2 / 2) * t ^ 2 - 2 * η * ‖zⱼ‖ * t + 2 * η * d - (2 * η * d - 2 * ‖zⱼ‖ ^ 2) =
        (η ^ 2 / 2) * (t - 2 * ‖zⱼ‖ / η) ^ 2 := by field_simp; ring
    have hsq_nn : 0 ≤ (η ^ 2 / 2) * (t - 2 * ‖zⱼ‖ / η) ^ 2 := by positivity
    linarith
  have hrem : η * d ≤ 2 * η * d - 2 * ‖zⱼ‖ ^ 2 := by
    have h1 : 2 * ‖zⱼ‖ ^ 2 ≤ η * (c * ‖zⱼ‖) := by
      have : 2 * ‖zⱼ‖ ≤ η * c := by linarith
      calc 2 * ‖zⱼ‖ ^ 2 = (2 * ‖zⱼ‖) * ‖zⱼ‖ := by ring
        _ ≤ (η * c) * ‖zⱼ‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = η * (c * ‖zⱼ‖) := by ring
    linarith [mul_le_mul_of_nonneg_left hd_ge hη.le]
  exact hrem.trans (hcomplete.trans hquad1)

private lemma batch_init_K0_lt_delta {q : ℕ} (hq1 : 1 ≤ q) {p η R c δ₀ : ℝ}
    (hp : 1 < p) (hη : 0 < η) (hR : 0 < R) (hc_pos : 0 < c) (hδ₀ : 0 < δ₀)
    (hc_def : c = lpLowerConst q / lpUpperConst p q)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} {x₀ : EuclideanSpace ℝ (Fin q)}
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hin : Metric.closedBall x₀ η ⊆ A) (hP0_out : P₀ ⊆ Metric.closedBall x₀ R)
    (hA_out : A ⊆ Metric.closedBall x₀ R) (P : ℕ → Set (EuclideanSpace ℝ (Fin q))) (m K₀ : ℕ)
    (hK₀_lt : K₀ < m)
    (hK₀_gt : 1 + packConst q η R * (η * c * δ₀ / (2 * R)) ^ (-((q : ℝ) - 1)) < (K₀ : ℝ))
    (hP0 : P 0 = P₀) (hinv : ∀ k ≤ m, Convex.IsPolytope (P k) ∧ A ⊆ P k)
    (hstep : ∀ i < m, P (i + 1) ⊆ P i ∩ subproblemCut p A (argMaxVertex p A (P i)))
    (hsub_le : ∀ {i j : ℕ}, i ≤ j → j ≤ m → P j ⊆ P i)
    (hhd_anti : ∀ {i j : ℕ}, i ≤ j → j ≤ m →
      Metric.hausdorffDist (P j) A ≤ Metric.hausdorffDist (P i) A) :
    Metric.hausdorffDist (P K₀) A < δ₀ := by
  by_contra hge; push Not at hge
  let ε₀ : ℝ := η * c * δ₀ / (2 * R)
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  let v : ℕ → EuclideanSpace ℝ (Fin q) := fun i ↦ argMaxVertex p A (P i)
  let y : ℕ → EuclideanSpace ℝ (Fin q) := fun i ↦ subproblemSol p A (v i)
  let z : ℕ → EuclideanSpace ℝ (Fin q) := fun i ↦ subproblemDev p A (v i)
  let w : ℕ → EuclideanSpace ℝ (Fin q) := fun i ↦ subproblemNormal p A (v i)
  let u : ℕ → EuclideanSpace ℝ (Fin q) := fun i ↦ ‖w i‖⁻¹ • w i
  have hgeom : ∀ i : Fin K₀,
      v i.val ∈ P i.val ∧ y i.val ∈ A ∧ z i.val = y i.val - v i.val ∧ ‖u i.val‖ = 1 ∧
        (∀ a ∈ A, 0 ≤ inner ℝ (u i.val) (a - y i.val)) ∧
        (∀ x ∈ P i.val ∩ subproblemCut p A (v i.val), 0 ≤ inner ℝ (u i.val) (x - y i.val)) ∧
        c * Metric.hausdorffDist (P i.val) A ≤ inner ℝ (u i.val) (z i.val) ∧
        c * ‖z i.val‖ ≤ inner ℝ (u i.val) (z i.val) ∧
        ‖z i.val‖ ≤ c⁻¹ * Metric.hausdorffDist (P i.val) A := fun i ↦ by
    simpa [hc_def] using batch_step_geometry hp hq1 hA hAne hAconv
      (hinv i.val (le_trans i.isLt.le hK₀_lt.le)).1
      (hinv i.val (le_trans i.isLt.le hK₀_lt.le)).2
      (hδ₀.trans_le (hge.trans (hhd_anti i.isLt.le hK₀_lt.le)))
  have hlt_aux : ∀ i j : Fin K₀, i < j →
      ε₀ ≤ dist (y i.val - η • u i.val) (y j.val - η • u j.val) := fun i j hij ↦ by
    have hgi := hgeom i; have hgj := hgeom j
    have hvj_ge := hgi.2.2.2.2.2.1 _ ((hsub_le (Nat.succ_le_of_lt hij)
      (le_trans j.isLt.le hK₀_lt.le)).trans (hstep i.val (lt_of_lt_of_le i.isLt hK₀_lt.le)) hgj.1)
    have hyi_le : inner ℝ (u j.val) (y j.val - y i.val) ≤ 0 := by
      have h1 := hgj.2.2.2.2.1 (y i.val) hgi.2.1
      rw [show y j.val - y i.val = -(y i.val - y j.val) by abel, inner_neg_right]; linarith
    have hvj_yi_norm : ‖v j.val - y i.val‖ ≤ 2 * R := by
      have hvj_ball := Metric.mem_closedBall.mp
        (hP0_out (hP0 ▸ hsub_le (Nat.zero_le j.val) (le_trans j.isLt.le hK₀_lt.le) hgj.1))
      have hyi_ball := Metric.mem_closedBall.mp (hA_out hgi.2.1)
      calc ‖v j.val - y i.val‖ = dist (v j.val) (y i.val) := (dist_eq_norm _ _).symm
        _ ≤ dist (v j.val) x₀ + dist (y i.val) x₀ := by
            rw [dist_comm (y i.val) x₀]; exact dist_triangle _ _ _
        _ ≤ R + R := add_le_add hvj_ball hyi_ball
        _ = 2 * R := by ring
    have hstep_j : c * δ₀ ≤ ‖u i.val - u j.val‖ * (2 * R) := calc
      c * δ₀ ≤ c * Metric.hausdorffDist (P K₀) A := mul_le_mul_of_nonneg_left hge hc_pos.le
      _ ≤ c * Metric.hausdorffDist (P j.val) A :=
          mul_le_mul_of_nonneg_left (hhd_anti j.isLt.le hK₀_lt.le) hc_pos.le
      _ ≤ inner ℝ (u j.val) (z j.val) := hgj.2.2.2.2.2.2.1
      _ = inner ℝ (u j.val) (y j.val - y i.val) + inner ℝ (u j.val) (y i.val - v j.val) := by
          rw [hgj.2.2.1, ← inner_add_right]; congr 1; abel
      _ ≤ inner ℝ (u j.val) (y i.val - v j.val) + inner ℝ (u i.val) (v j.val - y i.val) := by
          linarith
      _ = inner ℝ (u i.val - u j.val) (v j.val - y i.val) := by
          rw [inner_sub_left, show y i.val - v j.val = -(v j.val - y i.val) by abel,
            inner_neg_right]; ring
      _ ≤ ‖u i.val - u j.val‖ * (2 * R) :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hvj_yi_norm (norm_nonneg _))
    have hdev := (norm_deviation_sub_ge_of_inner_supp hη.le
      (hgi.2.2.2.2.1 (y j.val) hgj.2.1) (hgj.2.2.2.2.1 (y i.val) hgi.2.1)).2.1
    rw [← dist_eq_norm] at hdev
    calc ε₀ = η * (c * δ₀ / (2 * R)) := by dsimp only [ε₀]; ring
      _ ≤ η * ‖u i.val - u j.val‖ :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < 2 * R)).mpr hstep_j) hη.le
      _ ≤ dist (y i.val - η • u i.val) (y j.val - η • u j.val) := hdev
  have hpack₀ := card_le_of_isSeparatedBy_deviation hq1 hη hR hA hAconv hin hA_out
    (Finset.univ : Finset (Fin K₀)) (fun i ↦ y i.val) (fun i ↦ u i.val)
    (fun i _ ↦ (hgeom i).2.1) (fun i _ ↦ (hgeom i).2.2.2.1)
    (fun i _ a ha ↦ (hgeom i).2.2.2.2.1 a ha) hε₀_pos fun i _ j _ hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hlt_aux i j hlt
      · rw [dist_comm]; exact hlt_aux j i hgt
  rw [Finset.card_univ, Fintype.card_fin] at hpack₀; linarith

private lemma batch_solve_packing_bound {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) {B η c hd : ℝ}
    (hB : 0 < B) (hη : 0 < η) (hc : 0 < c) (hhd : 0 < hd)
    (hm_le : (m : ℝ) ≤ B * ((Real.sqrt (η * c * hd)) ^ ((q : ℝ) - 1))⁻¹) :
    hd ≤ ((η * c)⁻¹ * B ^ ((2 : ℝ) / ((q : ℝ) - 1))) *
      (m : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) := by
  let ε_m : ℝ := Real.sqrt (η * c * hd)
  have hε_pos : 0 < ε_m := Real.sqrt_pos.mpr (mul_pos (mul_pos hη hc) hhd)
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have h2q : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hε_pow_pos : 0 < ε_m ^ ((q : ℝ) - 1) := Real.rpow_pos_of_pos hε_pos _
  have hε_pow_le : ε_m ^ ((q : ℝ) - 1) ≤ B * (m : ℝ) ^ (-1 : ℝ) := by
    have h1 : (m : ℝ) * ε_m ^ ((q : ℝ) - 1) ≤ B := by
      have := mul_le_mul_of_nonneg_right hm_le hε_pow_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hε_pow_pos.ne', mul_one] at this
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hm_pos]; linarith
  have hε_le : ε_m ≤ B ^ ((1 : ℝ) / ((q : ℝ) - 1)) * (m : ℝ) ^ ((1 : ℝ) / (1 - (q : ℝ))) := by
    have h1 := Real.rpow_le_rpow hε_pow_pos.le hε_pow_le (div_pos zero_lt_one hq_sub_pos).le
    rw [← Real.rpow_mul hε_pos.le, mul_one_div_cancel hq_sub_pos.ne', Real.rpow_one,
      Real.mul_rpow hB.le (Real.rpow_nonneg (Nat.cast_nonneg m) _),
      ← Real.rpow_mul (Nat.cast_nonneg m),
      show (-1 : ℝ) * ((1 : ℝ) / ((q : ℝ) - 1)) = (1 : ℝ) / (1 - (q : ℝ)) by
        have : 1 - (q : ℝ) ≠ 0 := by linarith
        field_simp; ring] at h1
    exact h1
  have hsq_bound : ε_m ^ 2 ≤ B ^ ((2 : ℝ) / ((q : ℝ) - 1)) *
      (m : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) := by
    have h1 := pow_le_pow_left₀ hε_pos.le hε_le 2
    rw [mul_pow, ← Real.rpow_natCast (B ^ _), ← Real.rpow_natCast ((m : ℝ) ^ _),
      ← Real.rpow_mul hB.le, ← Real.rpow_mul (Nat.cast_nonneg m), Nat.cast_ofNat,
      div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, one_mul] at h1
    exact h1
  rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hη.le hc.le) hhd.le)] at hsq_bound
  have hηc_pos : 0 < η * c := mul_pos hη hc
  have hmul := mul_le_mul_of_nonneg_left hsq_bound (inv_nonneg.mpr hηc_pos.le)
  rw [show (η * c)⁻¹ * (η * c * hd) = hd by
    rw [← mul_assoc, inv_mul_cancel₀ hηc_pos.ne', one_mul]] at hmul
  simpa [mul_assoc] using hmul

private lemma batch_horizon_rate {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp : 1 < p)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty) (hP₀ : Convex.IsPolytope P₀) :
    ∃ C > 0, ∀ (P : ℕ → Set (EuclideanSpace ℝ (Fin q))) (m : ℕ),
      P 0 = P₀ → (∀ k ≤ m, Convex.IsPolytope (P k) ∧ A ⊆ P k) →
      (∀ i < m, P (i + 1) ⊆ P i ∩ subproblemCut p A (argMaxVertex p A (P i))) → 1 ≤ m →
      Metric.hausdorffDist (P m) A ≤ C * (m : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq; have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨x₀, η, hη, hin⟩ := inball_subset_of_nonempty_interior hAint
  obtain ⟨R₁, hR₁⟩ := hP₀.isCompact.isBounded.subset_closedBall x₀
  let R : ℝ := max R₁ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  have hP0_out : P₀ ⊆ Metric.closedBall x₀ R :=
    hR₁.trans (Metric.closedBall_subset_closedBall (le_max_left R₁ 1))
  let c : ℝ := lpLowerConst q / lpUpperConst p q
  have hc_pos : 0 < c := div_pos (lpLowerConst_pos hq1) (lpUpperConst_pos hp0 hq1)
  have hc_le : c ≤ 1 := lpRatio_le_one hp0 hq1
  let δ₀ : ℝ := η * c ^ 2 / 2; have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  let ε₀ : ℝ := η * c * δ₀ / (2 * R)
  let K₀ : ℕ := Nat.floor (1 + packConst q η R * ε₀ ^ (-((q : ℝ) - 1))) + 1
  have hK₀_gt : 1 + packConst q η R * ε₀ ^ (-((q : ℝ) - 1)) < (K₀ : ℝ) := by
    simpa [K₀] using Nat.lt_floor_add_one (1 + packConst q η R * ε₀ ^ (-((q : ℝ) - 1)))
  let N₀ : ℕ := max (2 * K₀) (K₀ + 2)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) :=
    Nat.cast_pos.mpr (le_trans (by omega : 1 ≤ K₀ + 2) (le_max_right _ _))
  let B : ℝ := 4 * packConst q η R
  have hB_pos : 0 < B := by dsimp [B]; exact mul_pos (by norm_num) (packConst_pos hq1 hη hR)
  let C_init : ℝ := (Metric.hausdorffDist P₀ A + 1) * (N₀ : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1))
  let C : ℝ := max C_init ((η * c)⁻¹ * B ^ ((2 : ℝ) / ((q : ℝ) - 1)))
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos
    (by linarith [Metric.hausdorffDist_nonneg (s := P₀) (t := A)])
    (Real.rpow_pos_of_pos hN₀_pos _)) (le_max_left _ _)
  refine ⟨C, hC_pos, fun P m hP0 hinv hstep hm1 ↦ ?_⟩
  have hsub_le : ∀ {i j : ℕ}, i ≤ j → j ≤ m → P j ⊆ P i := fun {i j} hij hjm ↦ by
    induction j, hij using Nat.le_induction with
    | base => exact Subset.rfl
    | succ j _ ih => exact ((hstep j hjm).trans Set.inter_subset_left).trans (ih (by omega))
  have hA_out : A ⊆ Metric.closedBall x₀ R := (hinv 0 (Nat.zero_le m)).2.trans (hP0 ▸ hP0_out)
  have hhd_anti : ∀ {i j : ℕ}, i ≤ j → j ≤ m →
      Metric.hausdorffDist (P j) A ≤ Metric.hausdorffDist (P i) A := fun {i j} hij hjm ↦ by
    have hi := hinv i (hij.trans hjm); have hj := hinv j hjm
    rw [← lpHausdorffDist_two_eq_hausdorffDist hj.1.isCompact (hAne.mono hj.2) hA hAne,
      ← lpHausdorffDist_two_eq_hausdorffDist hi.1.isCompact (hAne.mono hi.2) hA hAne]
    exact lpHausdorffDist_mono_left (by norm_num) hi.1.isCompact hj.2 (hsub_le hij hjm)
  by_cases hm_lt : m < N₀
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have h2q : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hrpow_le : (N₀ : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) ≤ (m : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hm_lt.le)
        (div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))
    have hhd_le : Metric.hausdorffDist (P m) A ≤ Metric.hausdorffDist P₀ A + 1 := by
      have h1 := hhd_anti (Nat.zero_le m) le_rfl; rw [hP0] at h1; linarith
    have hcancel : (N₀ : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1)) *
        (N₀ : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) = 1 := by
      rw [← Real.rpow_add hN₀_pos, show (2 : ℝ) / ((q : ℝ) - 1) + (2 : ℝ) / (1 - (q : ℝ)) = 0 by
        have hne1 : 1 - (q : ℝ) ≠ 0 := by linarith
        have hne2 : (q : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring, Real.rpow_zero]
    calc Metric.hausdorffDist (P m) A ≤ (Metric.hausdorffDist P₀ A + 1) * 1 := by simpa using hhd_le
      _ = C_init * (N₀ : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) := by
          dsimp only [C_init]; rw [mul_assoc, hcancel]
      _ ≤ C_init * (m : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) := mul_le_mul_of_nonneg_left hrpow_le
          (mul_nonneg (by linarith [Metric.hausdorffDist_nonneg (s := P₀) (t := A)])
            (Real.rpow_nonneg hN₀_pos.le _))
      _ ≤ C * (m : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _)
  · push Not at hm_lt
    by_cases hzero : Metric.hausdorffDist (P m) A ≤ 0
    · rw [le_antisymm hzero Metric.hausdorffDist_nonneg]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    · push Not at hzero
      have hK₀_lt_m : K₀ < m := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hm_lt)
      have hK₀_lt_delta := batch_init_K0_lt_delta hq1 hp hη hR hc_pos hδ₀_pos rfl hA hAne
        hAconv hin hP0_out hA_out P m K₀ hK₀_lt_m hK₀_gt hP0 hinv hstep hsub_le hhd_anti
      let r : ℕ := m - K₀
      have hr2 : 2 ≤ r := by have : K₀ + 2 ≤ m := le_trans (le_max_right _ _) hm_lt; omega
      let idx : Fin r → ℕ := fun a ↦ K₀ + a.val
      have hidx_lt : ∀ a : Fin r, idx a < m := fun a ↦ by dsimp only [idx]; omega
      let v : ℕ → EuclideanSpace ℝ (Fin q) := fun i ↦ argMaxVertex p A (P i)
      let y : ℕ → EuclideanSpace ℝ (Fin q) := fun i ↦ subproblemSol p A (v i)
      let z : ℕ → EuclideanSpace ℝ (Fin q) := fun i ↦ subproblemDev p A (v i)
      let w : ℕ → EuclideanSpace ℝ (Fin q) := fun i ↦ subproblemNormal p A (v i)
      let u : ℕ → EuclideanSpace ℝ (Fin q) := fun i ↦ ‖w i‖⁻¹ • w i
      have hgeom : ∀ a : Fin r,
          v (idx a) ∈ P (idx a) ∧ y (idx a) ∈ A ∧ z (idx a) = y (idx a) - v (idx a) ∧
            ‖u (idx a)‖ = 1 ∧ (∀ x ∈ A, 0 ≤ inner ℝ (u (idx a)) (x - y (idx a))) ∧
            (∀ x ∈ P (idx a) ∩ subproblemCut p A (v (idx a)),
              0 ≤ inner ℝ (u (idx a)) (x - y (idx a))) ∧
            c * Metric.hausdorffDist (P (idx a)) A ≤ inner ℝ (u (idx a)) (z (idx a)) ∧
            c * ‖z (idx a)‖ ≤ inner ℝ (u (idx a)) (z (idx a)) ∧
            ‖z (idx a)‖ ≤ c⁻¹ * Metric.hausdorffDist (P (idx a)) A := fun a ↦
        batch_step_geometry hp hq1 hA hAne hAconv (hinv (idx a) (hidx_lt a).le).1
          (hinv (idx a) (hidx_lt a).le).2 (hzero.trans_le (hhd_anti (hidx_lt a).le le_rfl))
      let ε_m : ℝ := Real.sqrt (η * c * Metric.hausdorffDist (P m) A)
      have hε_m_pos : 0 < ε_m := Real.sqrt_pos.mpr (mul_pos (mul_pos hη hc_pos) hzero)
      have hlt_sep : ∀ a b : Fin r, a < b →
          ε_m ≤ dist (y (idx a) - η • u (idx a)) (y (idx b) - η • u (idx b)) := fun a b hab ↦ by
        have hga := hgeom a; have hgb := hgeom b
        have hvb_cut := (hsub_le (Nat.succ_le_of_lt (Nat.add_lt_add_left hab K₀))
          (hidx_lt b).le).trans (hstep (idx a) (hidx_lt a)) hgb.1
        have hz_small : ‖z (idx b)‖ ≤ η * c / 2 := by
          have hhd_lt := (hhd_anti (Nat.le_add_right K₀ b.val) (hidx_lt b).le).trans
            hK₀_lt_delta.le
          calc ‖z (idx b)‖ ≤ c⁻¹ * Metric.hausdorffDist (P (idx b)) A := hgb.2.2.2.2.2.2.2.2
            _ ≤ c⁻¹ * δ₀ := mul_le_mul_of_nonneg_left hhd_lt (inv_nonneg.mpr hc_pos.le)
            _ = η * c / 2 := by dsimp only [δ₀]; field_simp
        have hquad := batch_quad_sep hη hc_pos hc_le hga.2.2.2.1 hgb.2.2.2.1 hgb.2.2.1
          (hga.2.2.2.2.1 (y (idx b)) hgb.2.1) (hgb.2.2.2.2.1 (y (idx a)) hga.2.1)
          (hga.2.2.2.2.2.1 _ hvb_cut) hgb.2.2.2.2.2.2.2.1 hz_small
        have hsq_le : η * c * Metric.hausdorffDist (P m) A ≤
            ‖(y (idx a) - η • u (idx a)) - (y (idx b) - η • u (idx b))‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left (hhd_anti (hidx_lt b).le le_rfl)
            (mul_nonneg hη.le hc_pos.le)).trans
            (by
              rw [mul_assoc]
              exact (mul_le_mul_of_nonneg_left hgb.2.2.2.2.2.2.1 hη.le).trans hquad)
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq_le
      have hpack_m := card_le_of_isSeparatedBy_deviation hq1 hη hR hA hAconv hin hA_out
        (Finset.univ : Finset (Fin r)) (fun a ↦ y (idx a)) (fun a ↦ u (idx a))
        (fun a _ ↦ (hgeom a).2.1) (fun a _ ↦ (hgeom a).2.2.2.1)
        (fun a _ x hx ↦ (hgeom a).2.2.2.2.1 x hx) hε_m_pos fun a _ b _ hab ↦ by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact hlt_sep a b hlt
          · rw [dist_comm]; exact hlt_sep b a hgt
      rw [Finset.card_univ, Fintype.card_fin] at hpack_m
      have hm_le : (m : ℝ) ≤ B * (ε_m ^ ((q : ℝ) - 1))⁻¹ := by
        have hr_real : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        have h2K₀ : 2 * K₀ ≤ m := le_trans (le_max_left _ _) hm_lt
        have hm_r : (m : ℝ) / 2 ≤ (r : ℝ) := by
          have hcast : (m : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * r)
          linarith
        rw [Real.rpow_neg hε_m_pos.le] at hpack_m; dsimp only [B]; linarith
      exact (batch_solve_packing_bound hq hm1 hB_pos hη hc_pos hzero hm_le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg m) _))

private lemma batchNormMinSeq_zero_step_subset_single_cut {q K : ℕ} (hK : 1 ≤ K) {p : ℝ}
    (hp : 1 ≤ p) {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) (i : ℕ) :
    batchNormMinSeq K p 0 A P₀ (i + 1) ⊆
      batchNormMinSeq K p 0 A P₀ i ∩
        subproblemCut p A (argMaxVertex p A (batchNormMinSeq K p 0 A P₀ i)) := by
  let P_i := batchNormMinSeq K p 0 A P₀ i
  have hi_inv := batchNormMinSeq_isPolytope_and_superset K p 0 hP₀ hA hsub i
  by_cases hPA : P_i ⊆ A
  · have hnext_inv := batchNormMinSeq_isPolytope_and_superset K p 0 hP₀ hA hsub (i + 1)
    have hnext_eqA : batchNormMinSeq K p 0 A P₀ (i + 1) = A :=
      Subset.antisymm ((batchNormMinSeq_antitone K p 0 A P₀ (Nat.le_succ i)).trans hPA)
        hnext_inv.2
    rw [hnext_eqA]; exact Set.subset_inter hi_inv.2 (subset_subproblemCut p hA.isBounded _)
  · have hpos := argMaxVertex_notMem_of_not_subset_aux hp hi_inv.1 hA hAne hAconv hi_inv.2 hPA
    rw [lpNorm_argMaxVertex_eq_lpHausdorffDist hp hi_inv.1 hA hAne hAconv hi_inv.2] at hpos
    exact batchNormMinSeq_step_subset_single_cut hK hp hA hAne hAconv hi_inv.1 hi_inv.2 hpos

private lemma tendsto_rpow_two_div_one_sub {q : ℕ} (hq : 2 ≤ q) :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ)))) Filter.atTop (𝓝 0) := by
  have h2q : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (2 : ℝ) / ((q : ℝ) - 1) := div_pos (by norm_num) (by linarith)
  refine ((tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop).congr fun k ↦ ?_
  dsimp only [Function.comp_def]; congr 1
  have hne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hne' : 1 - (q : ℝ) ≠ 0 := by linarith
  field_simp; ring

section RateTheorems

variable {q : ℕ} {A P₀ : Set (EuclideanSpace ℝ (Fin q))}

/-- **Convergence rate of the batch-cutting algorithm**: for `2 ≤ q`, `1 ≤ K`, `1 < p`, and
compact convex `A` with nonempty interior inside a polytope `P₀`,
`Metric.hausdorffDist (batchNormMinSeq K p 0 A P₀ k) A ≤ C * k ^ (2 / (1 - q))` for `k ≥ 1`. -/
theorem batchNormMinSeq_rate {K : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K) {p : ℝ} (hp : 1 < p)
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (batchNormMinSeq K p 0 A P₀ k) A ≤
        C * (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) := by
  obtain ⟨C, hC, hrate⟩ := batch_horizon_rate hq hp hA hAne hAconv hAint hP₀
  exact ⟨C, hC, fun k hk ↦ hrate (batchNormMinSeq K p 0 A P₀) k (batchNormMinSeq_zero K p 0 A P₀)
    (fun j _ ↦ batchNormMinSeq_isPolytope_and_superset K p 0 hP₀ hA hsub j)
    (fun i _ ↦ batchNormMinSeq_zero_step_subset_single_cut hK hp.le hA hAne hAconv hP₀ hsub i) hk⟩

/-- Asymptotic big-O rate `O(k ^ (2 / (1 - q)))` for `ConvexVectorOpt.batchNormMinSeq`. -/
theorem batchNormMinSeq_isBigO {K : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K) {p : ℝ} (hp : 1 < p)
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    (fun k : ℕ ↦ Metric.hausdorffDist (batchNormMinSeq K p 0 A P₀ k) A) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ)))) := by
  obtain ⟨C, _, hC⟩ := batchNormMinSeq_rate hq hK hp hA hAne hAconv hAint hP₀ hsub
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  rw [Real.norm_of_nonneg Metric.hausdorffDist_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
  exact hC k hk

/-- Convergence `Metric.hausdorffDist (batchNormMinSeq K p 0 A P₀ k) A → 0` as `k → ∞`. -/
theorem batchNormMinSeq_tendsto_zero {K : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K) {p : ℝ} (hp : 1 < p)
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    Filter.Tendsto (fun k : ℕ ↦ Metric.hausdorffDist (batchNormMinSeq K p 0 A P₀ k) A)
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := batchNormMinSeq_rate hq hK hp hA hAne hAconv hAint hP₀ hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_two_div_one_sub hq))
    (Filter.Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg)
    (Filter.eventually_atTop.mpr ⟨1, hC⟩)

/-- Tolerance-`ε` (`0 < ε`) pre-stopping rate bound and finite termination for batch cutting. -/
theorem batchNormMinAlg_le_and_termination {K : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K) {p ε : ℝ}
    (hp : 1 < p) (hε : 0 < ε) (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hAint : (interior A).Nonempty) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    (∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      (∀ j < k, (eligibleVertices p ε A (batchNormMinSeq K p ε A P₀ j)).Nonempty) →
      Metric.hausdorffDist (batchNormMinSeq K p ε A P₀ k) A ≤
        C * (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ)))) ∧
      ∃ k, lpHausdorffDist p (batchNormMinSeq K p ε A P₀ k) A ≤ ε ∧
        eligibleVertices p ε A (batchNormMinSeq K p ε A P₀ k) = ∅ ∧
        ∀ m, k ≤ m → batchNormMinSeq K p ε A P₀ m = batchNormMinSeq K p ε A P₀ k := by
  obtain ⟨C, hC, hrate⟩ := batch_horizon_rate hq hp hA hAne hAconv hAint hP₀
  have hstep_active : ∀ i, (eligibleVertices p ε A (batchNormMinSeq K p ε A P₀ i)).Nonempty →
      batchNormMinSeq K p ε A P₀ (i + 1) ⊆
        batchNormMinSeq K p ε A P₀ i ∩
          subproblemCut p A (argMaxVertex p A (batchNormMinSeq K p ε A P₀ i)) := fun i hne ↦ by
    have hi_inv := batchNormMinSeq_isPolytope_and_superset K p ε hP₀ hA hsub i
    have hmem := argMaxVertex_mem_eligibleVertices_of_nonempty hi_inv.1 hne
    classical
    rw [batchNormMinSeq_succ, batchNormMinStep_def]
    simp only [hne, ↓reduceIte]
    exact Set.inter_subset_inter_right _
      (Set.biInter_subset_of_mem (argMaxVertex_mem_batchCutSet hK hmem))
  have hpre : ∀ k : ℕ, 1 ≤ k →
      (∀ j < k, (eligibleVertices p ε A (batchNormMinSeq K p ε A P₀ j)).Nonempty) →
      Metric.hausdorffDist (batchNormMinSeq K p ε A P₀ k) A ≤
        C * (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) := fun k hk hact ↦
    hrate (batchNormMinSeq K p ε A P₀) k (batchNormMinSeq_zero K p ε A P₀)
      (fun j _ ↦ batchNormMinSeq_isPolytope_and_superset K p ε hP₀ hA hsub j)
      (fun i hi ↦ hstep_active i (hact i hi)) hk
  refine ⟨⟨C, hC, hpre⟩, ?_⟩
  by_contra hno; push Not at hno
  have hall_active : ∀ j, (eligibleVertices p ε A (batchNormMinSeq K p ε A P₀ j)).Nonempty := by
    intro j; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hj_inv := batchNormMinSeq_isPolytope_and_superset K p ε hP₀ hA hsub j
    have hle : lpHausdorffDist p (batchNormMinSeq K p ε A P₀ j) A ≤ ε := by
      rw [← lpNorm_argMaxVertex_eq_lpHausdorffDist hp.le hj_inv.1 hA hAne hAconv hj_inv.2]
      by_contra hgt; push Not at hgt
      have hmem : argMaxVertex p A (batchNormMinSeq K p ε A P₀ j) ∈
          eligibleVertices p ε A (batchNormMinSeq K p ε A P₀ j) := by
        rw [mem_eligibleVertices_iff]
        exact ⟨(mem_vertexFinset_iff hj_inv.1).mpr
          (argMaxVertex_mem_extremePoints p hj_inv.1 (hAne.mono hj_inv.2)), hgt⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    obtain ⟨m, hm_ge, hm⟩ := hno j hle hempty
    exact hm ((batchNormMinSeq_stationary_of_le K hp.le hA hAne hAconv hP₀ hsub hle).2 m hm_ge)
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hup_pos := lpUpperConst_pos (zero_lt_one.trans hp) hq_pos
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ (lpUpperConst p q * C) * (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))))
      Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_two_div_one_sub hq)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let k := max N 1
  have hk_inv := batchNormMinSeq_isPolytope_and_superset K p ε hP₀ hA hsub k
  have hle_eps : lpHausdorffDist p (batchNormMinSeq K p ε A P₀ k) A ≤ ε := by
    calc lpHausdorffDist p (batchNormMinSeq K p ε A P₀ k) A
        ≤ lpUpperConst p q * Metric.hausdorffDist (batchNormMinSeq K p ε A P₀ k) A :=
          lpHausdorffDist_le_lpUpperConst_mul_hausdorffDist hp.le hq_pos hk_inv.1.isCompact
            (hAne.mono hk_inv.2) hA hAne
      _ ≤ lpUpperConst p q * (C * (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hpre k (le_max_right N 1) fun j _ ↦ hall_active j)
            hup_pos.le
      _ ≤ ε := by simpa [mul_assoc] using (hN k (le_max_left N 1)).le
  have hstat := batchNormMinSeq_stationary_of_le K hp.le hA hAne hAconv hP₀ hsub hle_eps
  obtain ⟨m, hm_ge, hm⟩ := hno k hle_eps hstat.1
  exact hm (hstat.2 m hm_ge)

/-- **Convergence rate of the sequential norm-minimization algorithm**, deduced directly from
`ConvexVectorOpt.batchNormMinSeq_rate` at `K = 1`. -/
theorem seqNormMinSeq_rate (hq : 2 ≤ q) {p : ℝ} (hp : 1 < p) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (seqNormMinSeq p A P₀ k) A ≤
        C * (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) := by
  rw [← batchNormMinSeq_one_zero_eq_seqNormMinSeq hp.le hA hAne hAconv hP₀ hsub]
  exact batchNormMinSeq_rate hq le_rfl hp hA hAne hAconv hAint hP₀ hsub

/-- Asymptotic big-O rate `O(k ^ (2 / (1 - q)))` for `ConvexVectorOpt.seqNormMinSeq`. -/
theorem seqNormMinSeq_isBigO (hq : 2 ≤ q) {p : ℝ} (hp : 1 < p) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    (fun k : ℕ ↦ Metric.hausdorffDist (seqNormMinSeq p A P₀ k) A) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ)))) := by
  rw [← batchNormMinSeq_one_zero_eq_seqNormMinSeq hp.le hA hAne hAconv hP₀ hsub]
  exact batchNormMinSeq_isBigO hq le_rfl hp hA hAne hAconv hAint hP₀ hsub

/-- **Convergence rate of the synchronous parallel norm-minimization algorithm**, deduced directly
from `ConvexVectorOpt.batchNormMinSeq_rate` at `K = 1`. -/
theorem parallelNormMinSeq_rate {W : ℕ} (hq : 2 ≤ q) (hW : 1 ≤ W) {p : ℝ} (hp : 1 < p)
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (parallelNormMinSeq W p A P₀ k) A ≤
        C * (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) := by
  rw [← batchNormMinSeq_one_zero_eq_parallelNormMinSeq hW hp.le hA hAne hAconv hP₀ hsub]
  exact batchNormMinSeq_rate hq le_rfl hp hA hAne hAconv hAint hP₀ hsub

/-- Asymptotic big-O rate `O(k ^ (2 / (1 - q)))` for `ConvexVectorOpt.parallelNormMinSeq`. -/
theorem parallelNormMinSeq_isBigO {W : ℕ} (hq : 2 ≤ q) (hW : 1 ≤ W) {p : ℝ} (hp : 1 < p)
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    (fun k : ℕ ↦ Metric.hausdorffDist (parallelNormMinSeq W p A P₀ k) A) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ)))) := by
  rw [← batchNormMinSeq_one_zero_eq_parallelNormMinSeq hW hp.le hA hAne hAconv hP₀ hsub]
  exact batchNormMinSeq_isBigO hq le_rfl hp hA hAne hAconv hAint hP₀ hsub

end RateTheorems

section CvopRateTheorems

variable {n q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
  {A P₀ : Set (EuclideanSpace ℝ (Fin q))}

/-- CVOP specialization of `ConvexVectorOpt.batchNormMinSeq_rate`. -/
theorem batchNormMinSeq_rate_cvop {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp : 1 < p)
    (hStand : StandingAssumptions C X Γ) (hA : IsUpperImageSlice C X Γ A)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (batchNormMinSeq K p 0 A P₀ k) A ≤
        c * (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) :=
  batchNormMinSeq_rate hStand.two_le hK hp hA.isCompact hA.nonempty hA.convex
    hA.nonempty_interior hP₀ hsub

/-- CVOP specialization of `ConvexVectorOpt.batchNormMinSeq_isBigO`. -/
theorem batchNormMinSeq_isBigO_cvop {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp : 1 < p)
    (hStand : StandingAssumptions C X Γ) (hA : IsUpperImageSlice C X Γ A)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    (fun k : ℕ ↦ Metric.hausdorffDist (batchNormMinSeq K p 0 A P₀ k) A) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ)))) :=
  batchNormMinSeq_isBigO hStand.two_le hK hp hA.isCompact hA.nonempty hA.convex
    hA.nonempty_interior hP₀ hsub

/-- CVOP specialization of `ConvexVectorOpt.batchNormMinSeq_tendsto_zero`. -/
theorem batchNormMinSeq_tendsto_zero_cvop {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp : 1 < p)
    (hStand : StandingAssumptions C X Γ) (hA : IsUpperImageSlice C X Γ A)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    Filter.Tendsto (fun k : ℕ ↦ Metric.hausdorffDist (batchNormMinSeq K p 0 A P₀ k) A)
      Filter.atTop (𝓝 0) :=
  batchNormMinSeq_tendsto_zero hStand.two_le hK hp hA.isCompact hA.nonempty hA.convex
    hA.nonempty_interior hP₀ hsub

/-- CVOP specialization of `ConvexVectorOpt.seqNormMinSeq_rate`. -/
theorem seqNormMinSeq_rate_cvop {p : ℝ} (hp : 1 < p) (hStand : StandingAssumptions C X Γ)
    (hA : IsUpperImageSlice C X Γ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (seqNormMinSeq p A P₀ k) A ≤
        c * (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) :=
  seqNormMinSeq_rate hStand.two_le hp hA.isCompact hA.nonempty hA.convex hA.nonempty_interior
    hP₀ hsub

/-- CVOP specialization of `ConvexVectorOpt.parallelNormMinSeq_rate`. -/
theorem parallelNormMinSeq_rate_cvop {W : ℕ} (hW : 1 ≤ W) {p : ℝ} (hp : 1 < p)
    (hStand : StandingAssumptions C X Γ) (hA : IsUpperImageSlice C X Γ A)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (parallelNormMinSeq W p A P₀ k) A ≤
        c * (k : ℝ) ^ ((2 : ℝ) / (1 - (q : ℝ))) :=
  parallelNormMinSeq_rate hStand.two_le hW hp hA.isCompact hA.nonempty hA.convex
    hA.nonempty_interior hP₀ hsub

end CvopRateTheorems

end ConvergenceRate

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain witness in `EuclideanSpace ℝ (Fin 2)`: the closed unit ball `A`
inside the circumscribed square polytope `P₀` satisfies all hypotheses of the batch-cutting
(`K = 2`, `p = 2`) $O(k^{-2})$ convergence rate and finite termination theorems. -/
theorem exists_batchCutting_witness_fin_two :
    ∃ (A P₀ : Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact A ∧ A.Nonempty ∧ Convex ℝ A ∧ (interior A).Nonempty ∧
      Convex.IsPolytope P₀ ∧ A ⊆ P₀ ∧
      (∃ C > 0, ∀ k : ℕ, 1 ≤ k →
        Metric.hausdorffDist (batchNormMinSeq 2 2 0 A P₀ k) A ≤
          C * (k : ℝ) ^ ((2 : ℝ) / (1 - (2 : ℝ)))) ∧
      (∃ k, lpHausdorffDist 2 (batchNormMinSeq 2 2 (1 / 4) A P₀ k) A ≤ 1 / 4) := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let v₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂, v₃}
  let P₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hA : IsCompact A := isCompact_closedBall 0 1
  have hAne : A.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hAconv : Convex ℝ A := convex_closedBall 0 1
  have hAint : (interior A).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩
  have hP₀ : Convex.IsPolytope P₀ := ⟨S, rfl⟩
  have hsub : A ⊆ P₀ := fun x hx ↦ by
    have hbox : ∀ i : Fin 2, |x i| ≤ 1 := fun i ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
    let a : ℝ := (1 + x 0) / 2; let b : ℝ := (1 + x 1) / 2
    have ha0 : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp (hbox 0)).1]
    have ha1 : 0 ≤ 1 - a := by dsimp [a]; linarith [(abs_le.mp (hbox 0)).2]
    have hb0 : 0 ≤ b := by dsimp [b]; linarith [(abs_le.mp (hbox 1)).1]
    have hb1 : 0 ≤ 1 - b := by dsimp [b]; linarith [(abs_le.mp (hbox 1)).2]
    have hv₀ : v₀ ∈ P₀ := subset_convexHull ℝ _ (by simp [S])
    have hv₁ : v₁ ∈ P₀ := subset_convexHull ℝ _ (by simp [S])
    have hv₂ : v₂ ∈ P₀ := subset_convexHull ℝ _ (by simp [S])
    have hv₃ : v₃ ∈ P₀ := subset_convexHull ℝ _ (by simp [S])
    have hl := hP₀.convex hv₀ hv₁ hb0 hb1 (add_sub_cancel b 1)
    have hr := hP₀.convex hv₂ hv₃ hb0 hb1 (add_sub_cancel b 1)
    have hcomb := hP₀.convex hl hr ha0 ha1 (add_sub_cancel a 1)
    have heq : a • (b • v₀ + (1 - b) • v₁) + (1 - a) • (b • v₂ + (1 - b) • v₃) = x := by
      ext i; fin_cases i <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, v₁, v₂, v₃] <;>
        dsimp [a, b] <;> ring
    exact heq ▸ hcomb
  obtain ⟨C, hC, hrate⟩ := batchNormMinSeq_rate (q := 2) (K := 2) le_rfl (by norm_num) (p := 2)
    (by norm_num) hA hAne hAconv hAint hP₀ hsub
  obtain ⟨k, hk, _, _⟩ := (batchNormMinAlg_le_and_termination (q := 2) (K := 2) le_rfl
    (by norm_num) (p := 2) (ε := 1 / 4) (by norm_num) (by norm_num) hA hAne hAconv hAint hP₀
    hsub).2
  exact ⟨A, P₀, hA, hAne, hAconv, hAint, hP₀, hsub, ⟨C, hC, hrate⟩, ⟨k, hk⟩⟩

end Witness

end Papers.arxiv_2606_05617.ConvexVectorOpt

end
