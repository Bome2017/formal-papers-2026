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

public import Papers.arxiv_2606_05617.CvopSetting
public import Papers.arxiv_2606_05617.LpNormGeometry

/-!
# Norm-Minimization Outer-Approximation Algorithm, Parallel Execution, and Amdahl's Law

This module formalizes the norm-minimization outer-approximation algorithm for convex vector
optimization (CVOP), its synchronous parallel variant, its $H(r, A)$-sequence properties, and
Amdahl's per-iteration speedup model:

1. **Closest-point subproblem and separating cuts**: `ConvexVectorOpt.subproblemSol`,
   `ConvexVectorOpt.subproblemDev`, `ConvexVectorOpt.subproblemNormal`, and
   `ConvexVectorOpt.subproblemCut`, together with validity (`ConvexVectorOpt.subset_subproblemCut`),
   support-value attainment (`ConvexVectorOpt.sInf_inner_subproblemNormal_eq`), strict separation of
   external vertices (`ConvexVectorOpt.notMem_subproblemCut`), and dual/Cauchy–Schwarz lower bounds
   on distances to points inside the cut (`ConvexVectorOpt.lpNorm_sub_ge_of_mem_subproblemCut`,
   `ConvexVectorOpt.lpNorm_le_norm_subproblemNormal_mul_dist`,
   `ConvexVectorOpt.dist_sub_ge_of_mem_subproblemCut`).
2. **Vertex enumeration and sequential outer approximation**: `ConvexVectorOpt.vertexFinset`,
   deterministic tie-broken farthest-vertex selection `ConvexVectorOpt.argMaxVertex` attaining the
   $\ell_p$-Hausdorff error (`ConvexVectorOpt.lpNorm_argMaxVertex_eq_lpHausdorffDist`,
   `ConvexVectorOpt.norm_argMaxVertex_two_eq_hausdorffDist`), the sequential sequence
   `ConvexVectorOpt.seqNormMinSeq` and stopping variant `ConvexVectorOpt.seqNormMinAlgIter`,
   polytope and superset invariants (`ConvexVectorOpt.seqNormMinSeq_isPolytope_and_superset`),
   nestedness (`ConvexVectorOpt.seqNormMinSeq_antitone`), the exact step identities
   `ConvexVectorOpt.seqNormMinSeq_lpHausdorffDist_step_eq` and
   `ConvexVectorOpt.seqNormMinSeq_hausdorffDist_step_eq_two`, and the $H(r, A)$ step ratio bound
   `ConvexVectorOpt.seqNormMinSeq_hausdorffDist_step_ge_ratio`.
3. **Synchronous parallel algorithm**: explicit modulo partitioning of the vertex set across $W$
   workers (`ConvexVectorOpt.workerPartition`), per-worker subproblem evaluation and local argmax
   (`ConvexVectorOpt.evalSubproblem`, `ConvexVectorOpt.workerEval`, `ConvexVectorOpt.workerBest`),
   global worker reduction (`ConvexVectorOpt.parallelArgMaxVertex`), and the parallel sequences
   `ConvexVectorOpt.parallelNormMinSeq` and `ConvexVectorOpt.parallelNormMinAlg`, proving exact
   equivalence with the sequential trajectory
   (`ConvexVectorOpt.parallelNormMinSeq_eq_seqNormMinSeq`,
   `ConvexVectorOpt.parallelNormMinAlg_eq_seqNormMinAlgIter`).
4. **Amdahl's law**: sequential and parallel iteration time models `ConvexVectorOpt.seqIterTime` and
   `ConvexVectorOpt.parIterTime`, serial fraction `ConvexVectorOpt.serialFraction`, speedup
   `ConvexVectorOpt.parallelSpeedup`, and the bounds `ConvexVectorOpt.amdahl_speedup_le` and
   `ConvexVectorOpt.amdahl_speedup_le_workers`.

## Main declarations

In `namespace ConvexVectorOpt`:

- **Subproblem & cuts**: `subproblemSol`, `subproblemSol_def`, `subproblemDev`, `subproblemDev_def`,
  `subproblemNormal`, `subproblemNormal_def`, `subproblemCut`, `subproblemCut_def`,
  `mem_subproblemCut_iff`, `subset_subproblemCut`, `sInf_inner_subproblemNormal_eq`,
  `notMem_subproblemCut`, `lpNorm_sub_ge_of_mem_subproblemCut`,
  `lpNorm_le_norm_subproblemNormal_mul_dist`, `dist_sub_ge_of_mem_subproblemCut`.
- **Vertex enumeration & sequential algorithm**: `vertexFinset`, `mem_vertexFinset_iff`,
  `vertexFinset_nonempty`, `vertexScore`, `vertexScore_def`, `selectMaxVertex`, `argMaxVertex`,
  `argMaxVertex_def`, `argMaxVertex_mem_extremePoints`, `argMaxVertex_isMaxOn`,
  `lpNorm_argMaxVertex_eq_lpHausdorffDist`, `norm_argMaxVertex_two_eq_hausdorffDist`,
  `seqNormMinStep`, `seqNormMinStep_def`, `seqNormMinSeq`, `seqNormMinSeq_zero`,
  `seqNormMinSeq_succ`, `seqNormMinAlgIter`, `seqNormMinAlgIter_zero`, `seqNormMinAlgIter_succ`,
  `seqNormMinAlgIter_eq_seqNormMinSeq_of_lt`, `seqNormMinAlgIter_stationary_of_le`,
  `seqNormMinAlgIter_isPolytope_and_superset`, `lpHausdorffDist_seqNormMinAlgIter_le_of_stopped`,
  `seqNormMinSeq_isPolytope_and_superset`, `seqNormMinSeq_antitone`,
  `seqNormMinSeq_lpHausdorffDist_step_eq`, `seqNormMinSeq_hausdorffDist_step_eq_two`,
  `seqNormMinSeq_hausdorffDist_step_ge_ratio`.
- **Parallel algorithm**: `evalSubproblem`, `evalSubproblem_def`, `workerPartition`,
  `mem_workerPartition_iff`, `workerPartition_subset`, `workerPartition_disjoint`,
  `biUnion_workerPartition`, `workerEval`, `recordScore`, `recordScore_def`, `workerBest`,
  `parallelArgMaxRecord`, `parallelArgMaxVertex`, `parallelNormMinStep`,
  `parallelNormMinStep_def`, `parallelNormMinSeq`, `parallelNormMinSeq_zero`,
  `parallelNormMinSeq_succ`, `parallelNormMinAlg`, `parallelArgMaxVertex_eq_argMaxVertex`,
  `parallelNormMinStep_eq_seqNormMinStep`, `parallelNormMinSeq_eq_seqNormMinSeq`,
  `parallelNormMinAlg_eq_seqNormMinAlgIter`, `parallelNormMinSeq_lpHausdorffDist_step_eq`,
  `parallelNormMinSeq_hausdorffDist_step_eq_two`,
  `parallelNormMinSeq_hausdorffDist_step_ge_ratio`.
- **Amdahl's law**: `seqIterTime`, `seqIterTime_def`, `parIterTime`, `parIterTime_def`,
  `serialFraction`, `serialFraction_def`, `parallelSpeedup`, `parallelSpeedup_def`,
  `serialFraction_nonneg`, `serialFraction_le_one`, `amdahl_speedup_le`,
  `amdahl_speedup_le_workers`.
- **Witness**: `exists_normMin_step_witness_fin_two`.

## Source correspondence

Source paper: `main.tex` (`arXiv:2606.05617`).

- `\label{eq:subproblem}`: `subproblemSol`, `subproblemDev`, `subproblemNormal`, `subproblemCut`,
  `subset_subproblemCut`, `sInf_inner_subproblemNormal_eq`, `notMem_subproblemCut`,
  `lpNorm_sub_ge_of_mem_subproblemCut`, `lpNorm_le_norm_subproblemNormal_mul_dist`,
  `dist_sub_ge_of_mem_subproblemCut`.
- `\label{sec:prelim}`, `\label{def:h-sequence}`, `\label{eq:h-property}`,
  `\label{prop:h-sequence}`: `vertexFinset`, `argMaxVertex`, `seqNormMinStep`, `seqNormMinSeq`,
  `seqNormMinAlgIter`, `seqNormMinSeq_isPolytope_and_superset`, `seqNormMinSeq_antitone`,
  `seqNormMinSeq_lpHausdorffDist_step_eq`, `seqNormMinSeq_hausdorffDist_step_eq_two`,
  `seqNormMinSeq_hausdorffDist_step_ge_ratio`.
- `\label{alg:parallel}`, `\label{prop:parallel-convergence}`: `evalSubproblem`,
  `workerPartition`, `workerEval`, `workerBest`, `parallelArgMaxRecord`, `parallelArgMaxVertex`,
  `parallelNormMinStep`, `parallelNormMinSeq`, `parallelNormMinAlg`,
  `parallelNormMinSeq_eq_seqNormMinSeq`, `parallelNormMinAlg_eq_seqNormMinAlgIter`.
- `\label{eq:parallel-time}`, `\label{eq:amdahl}`: `seqIterTime`, `parIterTime`,
  `serialFraction`, `parallelSpeedup`, `serialFraction_nonneg`, `serialFraction_le_one`,
  `amdahl_speedup_le`, `amdahl_speedup_le_workers`.

-/

@[expose] public section

open Set

namespace Papers.arxiv_2606_05617.ConvexVectorOpt

/-! ### 1. Closest-Point Subproblem and Separating Cuts -/

section Subproblem

/-- Closest-point projection solution `y^v := argmin_{y ∈ A} ‖y - v‖_p` for the subproblem at
vertex `v`. -/
noncomputable def subproblemSol {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  lpProj p A v

/-- Definitional equality for `ConvexVectorOpt.subproblemSol`. -/
theorem subproblemSol_def {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) :
    subproblemSol p A v = lpProj p A v := rfl

/-- Deviation vector `z^v := y^v - v` from vertex `v` to its closest-point projection in `A`. -/
noncomputable def subproblemDev {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  subproblemSol p A v - v

/-- Definitional equality for `ConvexVectorOpt.subproblemDev`. -/
theorem subproblemDev_def {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) :
    subproblemDev p A v = subproblemSol p A v - v := rfl

/-- Cut normal `w^v := ∇‖z^v‖_p` associated with the subproblem deviation at `v`. -/
noncomputable def subproblemNormal {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  lpNormGrad p (subproblemDev p A v)

/-- Definitional equality for `ConvexVectorOpt.subproblemNormal`. -/
theorem subproblemNormal_def {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) :
    subproblemNormal p A v = lpNormGrad p (subproblemDev p A v) := rfl

/-- Inward supporting halfspace cut generated by solving the $\ell_p$ subproblem at `v`. -/
noncomputable def subproblemCut {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin q)) :=
  inwardHalfspace (subproblemNormal p A v) A

/-- Definitional equality for `ConvexVectorOpt.subproblemCut`. -/
theorem subproblemCut_def {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) :
    subproblemCut p A v = inwardHalfspace (subproblemNormal p A v) A := rfl

/-- Membership characterization for `ConvexVectorOpt.subproblemCut`. -/
@[simp, grind =]
theorem mem_subproblemCut_iff {q : ℕ} {p : ℝ} {A : Set (EuclideanSpace ℝ (Fin q))}
    {v y : EuclideanSpace ℝ (Fin q)} :
    y ∈ subproblemCut p A v ↔
      sInf ((inner ℝ (subproblemNormal p A v) ·) '' A) ≤ inner ℝ (subproblemNormal p A v) y := by
  rw [subproblemCut_def, mem_inwardHalfspace_iff]

private lemma subproblemDev_ne_zero_of_notMem {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A) : subproblemDev p A v ≠ 0 := by
  rw [subproblemDev_def, subproblemSol_def]
  exact sub_ne_zero.mpr (lpProj_ne_of_notMem hp hA hAne hv)

private lemma lpNorm_subproblemDev_eq_infLpDist {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (v : EuclideanSpace ℝ (Fin q)) :
    lpNorm p (subproblemDev p A v) = infLpDist p v A := by
  rw [subproblemDev_def, subproblemSol_def, ← lpNorm_neg p (lpProj p A v - v), neg_sub,
    ← lpDist_def, ← infLpDist_eq_lpDist_lpProj hp hA hAne v]

/-- Every bounded target set `A` is contained in the subproblem cut `subproblemCut p A v`. -/
theorem subset_subproblemCut {q : ℕ} (p : ℝ) {A : Set (EuclideanSpace ℝ (Fin q))}
    (hA : Bornology.IsBounded A) (v : EuclideanSpace ℝ (Fin q)) :
    A ⊆ subproblemCut p A v := by
  rw [subproblemCut_def]
  exact subset_inwardHalfspace _ hA

/-- For `1 < p`, nonempty compact convex `A`, and `v ∉ A`, the support functional of
`subproblemNormal p A v` attains its infimum over `A` at `subproblemSol p A v`. -/
theorem sInf_inner_subproblemNormal_eq {q : ℕ} {p : ℝ} (hp : 1 < p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) {v : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A) :
    sInf ((inner ℝ (subproblemNormal p A v) ·) '' A) =
      inner ℝ (subproblemNormal p A v) (subproblemSol p A v) := by
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow ((inner ℝ (subproblemNormal p A v) ·) '' A) :=
      (hA.image (continuous_const.inner continuous_id)).bddBelow
    exact csInf_le hbdd ⟨subproblemSol p A v, lpProj_mem hp.le hA hAne v, rfl⟩
  · refine le_csInf (hAne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have hge := inner_lpNormGrad_sub_lpProj_nonneg hp hA hAne hAconv hv ha
    rw [← subproblemSol_def, ← subproblemDev_def, ← subproblemNormal_def,
      inner_sub_right, sub_nonneg] at hge
    exact hge

/-- For `1 < p`, nonempty compact convex `A`, and `v ∉ A`, the external point `v` is strictly
separated from `A` by `subproblemCut p A v`. -/
theorem notMem_subproblemCut {q : ℕ} {p : ℝ} (hp : 1 < p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) {v : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A) :
    v ∉ subproblemCut p A v := by
  intro hvcut
  rw [mem_subproblemCut_iff, sInf_inner_subproblemNormal_eq hp hA hAne hAconv hv] at hvcut
  have hz : subproblemDev p A v ≠ 0 := subproblemDev_ne_zero_of_notMem hp.le hA hAne hv
  have hinner : inner ℝ (subproblemNormal p A v) (subproblemDev p A v) ≤ 0 := by
    rw [subproblemDev_def, inner_sub_right, sub_nonpos]
    exact hvcut
  rw [subproblemNormal_def, inner_lpNormGrad_self hp hz] at hinner
  exact (lpNorm_pos_of_ne_zero hp.le hz).not_ge hinner

private lemma lpNorm_subproblemDev_le_inner_sub {q : ℕ} {p : ℝ} (hp : 1 < p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) {v y : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A)
    (hy : y ∈ subproblemCut p A v) :
    lpNorm p (subproblemDev p A v) ≤ inner ℝ (subproblemNormal p A v) (y - v) := by
  have hz : subproblemDev p A v ≠ 0 := subproblemDev_ne_zero_of_notMem hp.le hA hAne hv
  rw [mem_subproblemCut_iff, sInf_inner_subproblemNormal_eq hp hA hAne hAconv hv] at hy
  calc lpNorm p (subproblemDev p A v)
      = inner ℝ (subproblemNormal p A v) (subproblemDev p A v) := by
          rw [subproblemNormal_def, inner_lpNormGrad_self hp hz]
    _ = inner ℝ (subproblemNormal p A v) (subproblemSol p A v) -
          inner ℝ (subproblemNormal p A v) v := by
          rw [subproblemDev_def, inner_sub_right]
    _ ≤ inner ℝ (subproblemNormal p A v) y - inner ℝ (subproblemNormal p A v) v :=
          sub_le_sub_right hy _
    _ = inner ℝ (subproblemNormal p A v) (y - v) := (inner_sub_right _ _ _).symm

/-- For `1 < p`, nonempty compact convex `A`, and `v ∉ A`, every point `y ∈ subproblemCut p A v`
is at $\ell_p$-distance at least `lpNorm p (subproblemDev p A v)` from `v`. -/
theorem lpNorm_sub_ge_of_mem_subproblemCut {q : ℕ} {p : ℝ} (hp : 1 < p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) {v y : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A)
    (hy : y ∈ subproblemCut p A v) :
    lpNorm p (subproblemDev p A v) ≤ lpNorm p (y - v) := by
  have hz : subproblemDev p A v ≠ 0 := subproblemDev_ne_zero_of_notMem hp.le hA hAne hv
  exact (lpNorm_subproblemDev_le_inner_sub hp hA hAne hAconv hv hy).trans
    (by rw [subproblemNormal_def]; exact inner_lpNormGrad_le hp hz (y - v))

/-- Cauchy–Schwarz lower bound on the Euclidean distance from `v ∉ A` to any point
`y ∈ subproblemCut p A v`: `lpNorm p (subproblemDev p A v) ≤ ‖subproblemNormal p A v‖ * dist y v`.
-/
theorem lpNorm_le_norm_subproblemNormal_mul_dist {q : ℕ} {p : ℝ} (hp : 1 < p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) {v y : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A)
    (hy : y ∈ subproblemCut p A v) :
    lpNorm p (subproblemDev p A v) ≤ ‖subproblemNormal p A v‖ * dist y v := by
  calc lpNorm p (subproblemDev p A v)
      ≤ inner ℝ (subproblemNormal p A v) (y - v) :=
        lpNorm_subproblemDev_le_inner_sub hp hA hAne hAconv hv hy
    _ ≤ ‖subproblemNormal p A v‖ * ‖y - v‖ := real_inner_le_norm _ _
    _ = ‖subproblemNormal p A v‖ * dist y v := by rw [dist_eq_norm]

/-- Euclidean case (`p = 2`) of the cut lower bound: for `v ∉ A` and `y ∈ subproblemCut 2 A v`,
`dist v (subproblemSol 2 A v) ≤ dist y v`. -/
theorem dist_sub_ge_of_mem_subproblemCut {q : ℕ} {A : Set (EuclideanSpace ℝ (Fin q))}
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    {v y : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A) (hy : y ∈ subproblemCut 2 A v) :
    dist v (subproblemSol 2 A v) ≤ dist y v := by
  have h := lpNorm_sub_ge_of_mem_subproblemCut (p := 2) (by norm_num) hA hAne hAconv hv hy
  rwa [lpNorm_two, lpNorm_two, subproblemDev_def, ← dist_eq_norm, dist_comm, ← dist_eq_norm] at h

end Subproblem

/-! ### 2. Vertex Enumeration and Deterministic Sequential Algorithm -/

section SequentialAlgorithm

/-- Finite set of extreme points (vertices) of a convex polytope `P`, and `∅` when `P` is not a
polytope. -/
noncomputable def vertexFinset {q : ℕ} (P : Set (EuclideanSpace ℝ (Fin q))) :
    Finset (EuclideanSpace ℝ (Fin q)) := by
  classical
  exact if hP : Convex.IsPolytope P then hP.extremePoints_finite.toFinset else ∅

/-- Membership criterion for `ConvexVectorOpt.vertexFinset` when `P` is a convex polytope. -/
@[grind =]
theorem mem_vertexFinset_iff {q : ℕ} {P : Set (EuclideanSpace ℝ (Fin q))}
    (hP : Convex.IsPolytope P) {v : EuclideanSpace ℝ (Fin q)} :
    v ∈ vertexFinset P ↔ v ∈ P.extremePoints ℝ := by
  classical
  simp only [vertexFinset, hP, ↓reduceDIte, Set.Finite.mem_toFinset]

/-- Nonemptiness of `ConvexVectorOpt.vertexFinset P` for a nonempty convex polytope `P`. -/
theorem vertexFinset_nonempty {q : ℕ} {P : Set (EuclideanSpace ℝ (Fin q))}
    (hP : Convex.IsPolytope P) (hPne : P.Nonempty) : (vertexFinset P).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hext_empty : P.extremePoints ℝ = ∅ := by
    ext v
    rw [← mem_vertexFinset_iff hP, hne]
    simp
  have hPeq := hP.convexHull_extremePoints
  rw [hext_empty, convexHull_empty] at hPeq
  exact hPne.ne_empty hPeq

/-- Tie-broken deviation score `(lpNorm p (subproblemDev p A v), List.ofFn v)` used for
deterministic argmax vertex selection across sequential and parallel reductions. -/
noncomputable def vertexScore {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) : ℝ ×ₗ List ℝ :=
  toLex (lpNorm p (subproblemDev p A v), List.ofFn (fun i : Fin q ↦ v i))

/-- Definitional equality for `ConvexVectorOpt.vertexScore`. -/
theorem vertexScore_def {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) :
    vertexScore p A v =
      toLex (lpNorm p (subproblemDev p A v), List.ofFn (fun i : Fin q ↦ v i)) := rfl

private lemma vertexScore_injective {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q))) :
    Function.Injective (vertexScore p A) := by
  intro u v huv
  have hlist : List.ofFn (fun i : Fin q ↦ u i) = List.ofFn (fun i : Fin q ↦ v i) := by
    simpa [vertexScore_def] using congrArg (fun z ↦ (ofLex z).2) huv
  have hfun : (fun i : Fin q ↦ u i) = (fun i : Fin q ↦ v i) := List.ofFn_injective hlist
  ext i
  exact congrFun hfun i

/-- Deterministic selection of the unique vertex in a finite set `S` maximizing
`ConvexVectorOpt.vertexScore p A`, returning `0` when `S` is empty. -/
noncomputable def selectMaxVertex {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (S : Finset (EuclideanSpace ℝ (Fin q))) : EuclideanSpace ℝ (Fin q) := by
  classical
  exact if hS : S.Nonempty then
    (Finset.exists_max_image S (vertexScore p A) hS).choose
  else 0

private lemma selectMaxVertex_mem {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    {S : Finset (EuclideanSpace ℝ (Fin q))} (hS : S.Nonempty) :
    selectMaxVertex p A S ∈ S := by
  classical
  simp only [selectMaxVertex, hS, ↓reduceDIte]
  exact (Finset.exists_max_image S (vertexScore p A) hS).choose_spec.1

private lemma selectMaxVertex_isMax_score {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    {S : Finset (EuclideanSpace ℝ (Fin q))} {v : EuclideanSpace ℝ (Fin q)} (hv : v ∈ S) :
    vertexScore p A v ≤ vertexScore p A (selectMaxVertex p A S) := by
  classical
  have hS : S.Nonempty := ⟨v, hv⟩
  simp only [selectMaxVertex, hS, ↓reduceDIte]
  exact (Finset.exists_max_image S (vertexScore p A) hS).choose_spec.2 v hv

private lemma selectMaxVertex_eq_of_isMax {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    {S : Finset (EuclideanSpace ℝ (Fin q))} {u : EuclideanSpace ℝ (Fin q)} (hu : u ∈ S)
    (hmax : ∀ v ∈ S, vertexScore p A v ≤ vertexScore p A u) :
    selectMaxVertex p A S = u := by
  have hS : S.Nonempty := ⟨u, hu⟩
  exact vertexScore_injective p A
    (le_antisymm (hmax _ (selectMaxVertex_mem p A hS)) (selectMaxVertex_isMax_score p A hu))

private lemma selectMaxVertex_eq_empty {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q))) :
    selectMaxVertex p A ∅ = 0 := by
  classical
  simp [selectMaxVertex]

/-- Deterministic farthest-vertex selector on `vertexFinset P`, maximizing `vertexScore p A` over
the extreme points of `P` and returning `0` when `vertexFinset P` is empty. -/
noncomputable def argMaxVertex {q : ℕ} (p : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    EuclideanSpace ℝ (Fin q) :=
  selectMaxVertex p A (vertexFinset P)

/-- Definitional equality for `ConvexVectorOpt.argMaxVertex`. -/
theorem argMaxVertex_def {q : ℕ} (p : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    argMaxVertex p A P = selectMaxVertex p A (vertexFinset P) := rfl

/-- `ConvexVectorOpt.argMaxVertex p A P` lies in `P.extremePoints ℝ` whenever `P` is a nonempty
convex polytope. -/
theorem argMaxVertex_mem_extremePoints {q : ℕ} (p : ℝ) {A P : Set (EuclideanSpace ℝ (Fin q))}
    (hP : Convex.IsPolytope P) (hPne : P.Nonempty) :
    argMaxVertex p A P ∈ P.extremePoints ℝ :=
  (mem_vertexFinset_iff hP).mp (selectMaxVertex_mem p A (vertexFinset_nonempty hP hPne))

/-- `ConvexVectorOpt.argMaxVertex p A P` maximizes `v ↦ lpNorm p (subproblemDev p A v)` over all
extreme points `v ∈ P.extremePoints ℝ`. -/
theorem argMaxVertex_isMaxOn {q : ℕ} (p : ℝ) {A P : Set (EuclideanSpace ℝ (Fin q))}
    (hP : Convex.IsPolytope P) {v : EuclideanSpace ℝ (Fin q)} (hv : v ∈ P.extremePoints ℝ) :
    lpNorm p (subproblemDev p A v) ≤ lpNorm p (subproblemDev p A (argMaxVertex p A P)) := by
  have hle := selectMaxVertex_isMax_score p A ((mem_vertexFinset_iff hP).mpr hv)
  have hfst := Prod.Lex.monotone_fst _ _ hle
  simpa [vertexScore_def, argMaxVertex_def] using hfst

/-- For `1 ≤ p`, a convex polytope `P` containing a nonempty compact convex set `A` satisfies
`lpNorm p (subproblemDev p A (argMaxVertex p A P)) = lpHausdorffDist p P A`. -/
theorem lpNorm_argMaxVertex_eq_lpHausdorffDist {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hP : Convex.IsPolytope P) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hsub : A ⊆ P) :
    lpNorm p (subproblemDev p A (argMaxVertex p A P)) = lpHausdorffDist p P A := by
  have hPne : P.Nonempty := hAne.mono hsub
  obtain ⟨v₀, hv₀ext, hv₀max⟩ :=
    exists_mem_extremePoints_isMaxOn_infLpDist hp hP hPne hA hAne hAconv
  have hbdd : BddAbove ((infLpDist p · A) '' P) :=
    ⟨infLpDist p v₀ A, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hv₀max hx⟩
  have hdist_eq : lpHausdorffDist p P A = infLpDist p v₀ A := by
    rw [lpHausdorffDist_eq_sSup_infLpDist_of_subset p hsub]
    exact le_antisymm
      (csSup_le (hPne.image _) fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hv₀max hx)
      (le_csSup hbdd ⟨v₀, extremePoints_subset hv₀ext, rfl⟩)
  have hle : infLpDist p (argMaxVertex p A P) A ≤ infLpDist p v₀ A :=
    hv₀max (extremePoints_subset (argMaxVertex_mem_extremePoints p hP hPne))
  have hge : infLpDist p v₀ A ≤ infLpDist p (argMaxVertex p A P) A := by
    rw [← lpNorm_subproblemDev_eq_infLpDist hp hA hAne v₀,
      ← lpNorm_subproblemDev_eq_infLpDist hp hA hAne (argMaxVertex p A P)]
    exact argMaxVertex_isMaxOn p hP hv₀ext
  rw [hdist_eq, lpNorm_subproblemDev_eq_infLpDist hp hA hAne (argMaxVertex p A P)]
  exact le_antisymm hle hge

/-- Euclidean case (`p = 2`): `‖subproblemDev 2 A (argMaxVertex 2 A P)‖ = Metric.hausdorffDist P A`.
-/
theorem norm_argMaxVertex_two_eq_hausdorffDist {q : ℕ} {A P : Set (EuclideanSpace ℝ (Fin q))}
    (hP : Convex.IsPolytope P) (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hsub : A ⊆ P) :
    ‖subproblemDev 2 A (argMaxVertex 2 A P)‖ = Metric.hausdorffDist P A := by
  rw [← lpNorm_two (subproblemDev 2 A (argMaxVertex 2 A P)),
    lpNorm_argMaxVertex_eq_lpHausdorffDist (by norm_num) hP hA hAne hAconv hsub,
    lpHausdorffDist_two_eq_hausdorffDist hP.isCompact (hAne.mono hsub) hA hAne]

/-- One step of the sequential norm-minimization outer-approximation algorithm. -/
noncomputable def seqNormMinStep {q : ℕ} (p : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    Set (EuclideanSpace ℝ (Fin q)) := by
  classical
  exact if P ⊆ A then P else P ∩ subproblemCut p A (argMaxVertex p A P)

/-- Definitional equality for `ConvexVectorOpt.seqNormMinStep`. -/
theorem seqNormMinStep_def {q : ℕ} (p : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    seqNormMinStep p A P =
      (by
        classical
        exact if P ⊆ A then P else P ∩ subproblemCut p A (argMaxVertex p A P)) := rfl

private lemma seqNormMinStep_subset {q : ℕ} (p : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) :
    seqNormMinStep p A P ⊆ P := by
  classical
  rw [seqNormMinStep_def]
  split_ifs
  · exact Subset.rfl
  · exact Set.inter_subset_left

/-- Sequential norm-minimization outer-approximation sequence `{P_k}_{k ≥ 0}`. -/
noncomputable def seqNormMinSeq {q : ℕ} (p : ℝ) (A P₀ : Set (EuclideanSpace ℝ (Fin q))) :
    ℕ → Set (EuclideanSpace ℝ (Fin q)) :=
  Nat.rec P₀ fun _ P ↦ seqNormMinStep p A P

/-- Initial polytope of `ConvexVectorOpt.seqNormMinSeq`. -/
@[simp]
theorem seqNormMinSeq_zero {q : ℕ} (p : ℝ) (A P₀ : Set (EuclideanSpace ℝ (Fin q))) :
    seqNormMinSeq p A P₀ 0 = P₀ := rfl

/-- Inductive step of `ConvexVectorOpt.seqNormMinSeq`. -/
@[simp]
theorem seqNormMinSeq_succ {q : ℕ} (p : ℝ) (A P₀ : Set (EuclideanSpace ℝ (Fin q))) (k : ℕ) :
    seqNormMinSeq p A P₀ (k + 1) = seqNormMinStep p A (seqNormMinSeq p A P₀ k) := rfl

/-- Tolerance-$\varepsilon$ stopping sequential norm-minimization algorithm, freezing once
`lpNorm p (subproblemDev p A (argMaxVertex p A P)) ≤ ε`. -/
noncomputable def seqNormMinAlgIter {q : ℕ} (p ε : ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) : ℕ → Set (EuclideanSpace ℝ (Fin q)) :=
  Nat.rec P₀ fun _ P ↦ by
    classical
    exact if lpNorm p (subproblemDev p A (argMaxVertex p A P)) ≤ ε then P else seqNormMinStep p A P

/-- Initial polytope of `ConvexVectorOpt.seqNormMinAlgIter`. -/
@[simp]
theorem seqNormMinAlgIter_zero {q : ℕ} (p ε : ℝ) (A P₀ : Set (EuclideanSpace ℝ (Fin q))) :
    seqNormMinAlgIter p ε A P₀ 0 = P₀ := rfl

/-- Inductive step of `ConvexVectorOpt.seqNormMinAlgIter`. -/
@[simp]
theorem seqNormMinAlgIter_succ {q : ℕ} (p ε : ℝ) (A P₀ : Set (EuclideanSpace ℝ (Fin q)))
    (k : ℕ) :
    seqNormMinAlgIter p ε A P₀ (k + 1) = by
      classical
      exact if lpNorm p (subproblemDev p A (argMaxVertex p A (seqNormMinAlgIter p ε A P₀ k))) ≤ ε
        then seqNormMinAlgIter p ε A P₀ k
        else seqNormMinStep p A (seqNormMinAlgIter p ε A P₀ k) := rfl

/-- Before stopping, `ConvexVectorOpt.seqNormMinAlgIter` coincides with
`ConvexVectorOpt.seqNormMinSeq`. -/
theorem seqNormMinAlgIter_eq_seqNormMinSeq_of_lt {q : ℕ} (p ε : ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) {k : ℕ}
    (hlt : ∀ j < k, ε < lpNorm p (subproblemDev p A (argMaxVertex p A (seqNormMinSeq p A P₀ j)))) :
    seqNormMinAlgIter p ε A P₀ k = seqNormMinSeq p A P₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev : seqNormMinAlgIter p ε A P₀ k = seqNormMinSeq p A P₀ k :=
      ih fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj)
    have hgt : ε < lpNorm p (subproblemDev p A (argMaxVertex p A (seqNormMinSeq p A P₀ k))) :=
      hlt k (Nat.lt_succ_self k)
    rw [seqNormMinAlgIter_succ, hprev]
    simp only [not_le.mpr hgt, ↓reduceIte, seqNormMinSeq_succ]

/-- Once the stopping criterion `lpNorm p (subproblemDev p A (argMaxVertex p A P_k)) ≤ ε` holds,
`ConvexVectorOpt.seqNormMinAlgIter` remains stationary. -/
theorem seqNormMinAlgIter_stationary_of_le {q : ℕ} (p ε : ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) {k : ℕ}
    (hstop : lpNorm p (subproblemDev p A (argMaxVertex p A (seqNormMinAlgIter p ε A P₀ k))) ≤ ε) :
    ∀ m, k ≤ m → seqNormMinAlgIter p ε A P₀ m = seqNormMinAlgIter p ε A P₀ k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rw [seqNormMinAlgIter_succ, ih]
    simp only [hstop, ↓reduceIte]

private lemma isPolytope_and_superset_seqNormMinStep {q : ℕ} (p : ℝ)
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hP : Convex.IsPolytope P) (hA : IsCompact A)
    (hsub : A ⊆ P) :
    Convex.IsPolytope (seqNormMinStep p A P) ∧ A ⊆ seqNormMinStep p A P := by
  classical
  rw [seqNormMinStep_def]
  split_ifs
  · exact ⟨hP, hsub⟩
  · refine ⟨?_, Set.subset_inter hsub (subset_subproblemCut p hA.isBounded _)⟩
    rw [subproblemCut_def]
    exact isPolytope_inter_inwardHalfspace hP _ A

/-- Every iterate of `ConvexVectorOpt.seqNormMinSeq` is a convex polytope containing `A`. -/
theorem seqNormMinSeq_isPolytope_and_superset {q : ℕ} (p : ℝ)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hP₀ : Convex.IsPolytope P₀) (hA : IsCompact A)
    (hsub : A ⊆ P₀) :
    ∀ k, Convex.IsPolytope (seqNormMinSeq p A P₀ k) ∧ A ⊆ seqNormMinSeq p A P₀ k := by
  intro k
  induction k with
  | zero => exact ⟨hP₀, hsub⟩
  | succ k ih => exact isPolytope_and_superset_seqNormMinStep p ih.1 hA ih.2

/-- Every iterate of `ConvexVectorOpt.seqNormMinAlgIter` is a convex polytope containing `A`. -/
theorem seqNormMinAlgIter_isPolytope_and_superset {q : ℕ} (p ε : ℝ)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hP₀ : Convex.IsPolytope P₀) (hA : IsCompact A)
    (hsub : A ⊆ P₀) :
    ∀ k, Convex.IsPolytope (seqNormMinAlgIter p ε A P₀ k) ∧
      A ⊆ seqNormMinAlgIter p ε A P₀ k := by
  intro k
  induction k with
  | zero => exact ⟨hP₀, hsub⟩
  | succ k ih =>
    classical
    rw [seqNormMinAlgIter_succ]
    split_ifs
    · exact ih
    · exact isPolytope_and_superset_seqNormMinStep p ih.1 hA ih.2

/-- Once `ConvexVectorOpt.seqNormMinAlgIter` reaches the stopping condition at step `k`, the
$\ell_p$-Hausdorff error of `P_k` to `A` is at most `ε`. -/
theorem lpHausdorffDist_seqNormMinAlgIter_le_of_stopped {q : ℕ} {p : ℝ} (hp : 1 ≤ p) (ε : ℝ)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) {k : ℕ}
    (hstop : lpNorm p (subproblemDev p A (argMaxVertex p A (seqNormMinAlgIter p ε A P₀ k))) ≤ ε) :
    lpHausdorffDist p (seqNormMinAlgIter p ε A P₀ k) A ≤ ε := by
  have hinv := seqNormMinAlgIter_isPolytope_and_superset p ε hP₀ hA hsub k
  rwa [← lpNorm_argMaxVertex_eq_lpHausdorffDist hp hinv.1 hA hAne hAconv hinv.2]

/-- The sequence `ConvexVectorOpt.seqNormMinSeq p A P₀` is antitone (nested):
`P_n ⊆ P_m` for `m ≤ n`. -/
theorem seqNormMinSeq_antitone {q : ℕ} (p : ℝ) (A P₀ : Set (EuclideanSpace ℝ (Fin q))) :
    Antitone (seqNormMinSeq p A P₀) := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih =>
    exact (seqNormMinStep_subset p A (seqNormMinSeq p A P₀ n)).trans ih

private lemma argMaxVertex_notMem_of_not_subset {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hP : Convex.IsPolytope P) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hsub : A ⊆ P) (hnot : ¬ P ⊆ A) :
    argMaxVertex p A P ∉ A := by
  intro hvA
  have hdev0 : subproblemDev p A (argMaxVertex p A P) = 0 := by
    rw [subproblemDev_def, subproblemSol_def, lpProj_eq_self_of_mem hp hA hvA, sub_self]
  have hdist0 : lpHausdorffDist p P A = 0 := by
    rw [← lpNorm_argMaxVertex_eq_lpHausdorffDist hp hP hA hAne hAconv hsub, hdev0, lpNorm_zero]
  apply hnot
  intro x hxP
  have hle0 : infLpDist p x A ≤ 0 := by
    have hPne : P.Nonempty := hAne.mono hsub
    obtain ⟨v₀, hv₀ext, hv₀max⟩ :=
      exists_mem_extremePoints_isMaxOn_infLpDist hp hP hPne hA hAne hAconv
    have hle_v₀ : infLpDist p x A ≤ infLpDist p v₀ A := hv₀max hxP
    have hv₀_le : infLpDist p v₀ A ≤ 0 := by
      rw [← lpNorm_subproblemDev_eq_infLpDist hp hA hAne v₀]
      calc lpNorm p (subproblemDev p A v₀)
          ≤ lpNorm p (subproblemDev p A (argMaxVertex p A P)) := argMaxVertex_isMaxOn p hP hv₀ext
        _ = 0 := by rw [hdev0, lpNorm_zero]
    exact hle_v₀.trans hv₀_le
  have hproj0 : lpNorm p (x - lpProj p A x) = 0 := by
    have heq0 : infLpDist p x A = 0 := le_antisymm hle0 (infLpDist_nonneg p x A)
    rwa [infLpDist_eq_lpDist_lpProj hp hA hAne x, lpDist_def] at heq0
  have hxeq : x = lpProj p A x := sub_eq_zero.mp ((lpNorm_eq_zero_iff hp).mp hproj0)
  exact hxeq ▸ lpProj_mem hp hA hAne x

/-- For any `1 < p`, every step of `ConvexVectorOpt.seqNormMinSeq` satisfies the exact
$\ell_p$-Hausdorff step identity `lpHausdorffDist p (P k) (P (k + 1)) = lpHausdorffDist p (P k) A =
lpNorm p (subproblemDev p A (argMaxVertex p A (P k)))`. -/
theorem seqNormMinSeq_lpHausdorffDist_step_eq {q : ℕ} {p : ℝ} (hp : 1 < p)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) (k : ℕ) :
    lpHausdorffDist p (seqNormMinSeq p A P₀ k) (seqNormMinSeq p A P₀ (k + 1)) =
        lpHausdorffDist p (seqNormMinSeq p A P₀ k) A ∧
      lpHausdorffDist p (seqNormMinSeq p A P₀ k) A =
        lpNorm p (subproblemDev p A (argMaxVertex p A (seqNormMinSeq p A P₀ k))) := by
  let P_k := seqNormMinSeq p A P₀ k
  let P_next := seqNormMinSeq p A P₀ (k + 1)
  have hPk_inv := seqNormMinSeq_isPolytope_and_superset p hP₀ hA hsub k
  have hPn_inv := seqNormMinSeq_isPolytope_and_superset p hP₀ hA hsub (k + 1)
  have hPk : Convex.IsPolytope P_k := hPk_inv.1
  have hAk : A ⊆ P_k := hPk_inv.2
  have hAnext : A ⊆ P_next := hPn_inv.2
  have hPne : P_k.Nonempty := hAne.mono hAk
  have hPnext_ne : P_next.Nonempty := hAne.mono hAnext
  have hnext_sub : P_next ⊆ P_k := seqNormMinSeq_antitone p A P₀ (Nat.le_succ k)
  have hnorm_eq :
      lpHausdorffDist p P_k A = lpNorm p (subproblemDev p A (argMaxVertex p A P_k)) :=
    (lpNorm_argMaxVertex_eq_lpHausdorffDist hp.le hPk hA hAne hAconv hAk).symm
  refine ⟨?_, hnorm_eq⟩
  obtain ⟨v₀, hv₀ext, hv₀max⟩ :=
    exists_mem_extremePoints_isMaxOn_infLpDist hp.le hPk hPne hA hAne hAconv
  have hpt_le : ∀ x ∈ P_k, infLpDist p x P_next ≤ lpHausdorffDist p P_k A := fun x hx ↦ by
    have hinf_le : infLpDist p x P_next ≤ infLpDist p x A := by
      rw [infLpDist_eq_lpDist_lpProj hp.le hA hAne x]
      exact infLpDist_le_lpDist_of_mem (hAnext (lpProj_mem hp.le hA hAne x))
    have hv₀_le : infLpDist p v₀ A ≤ lpHausdorffDist p P_k A := by
      rw [lpHausdorffDist_eq_sSup_infLpDist_of_subset p hAk]
      exact le_csSup ⟨infLpDist p v₀ A, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ hv₀max hy⟩
        ⟨v₀, extremePoints_subset hv₀ext, rfl⟩
    exact hinf_le.trans ((hv₀max hx).trans hv₀_le)
  have hle : lpHausdorffDist p P_k P_next ≤ lpHausdorffDist p P_k A := by
    rw [lpHausdorffDist_eq_sSup_infLpDist_of_subset p hnext_sub]
    exact csSup_le (hPne.image _) fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hpt_le x hx
  have hge : lpHausdorffDist p P_k A ≤ lpHausdorffDist p P_k P_next := by
    by_cases hPkA : P_k ⊆ A
    · have hzero : lpHausdorffDist p P_k A = 0 := by
        rw [lpHausdorffDist_eq_sSup_infLpDist_of_subset p hAk]
        refine le_antisymm (csSup_le (hPne.image _) fun _ ⟨x, hx, hfx⟩ ↦ ?_)
          (Real.sSup_nonneg fun _ ⟨x, _, hfx⟩ ↦ hfx ▸ infLpDist_nonneg p x A)
        rw [← hfx]
        exact (infLpDist_le_lpDist_of_mem (hPkA hx)).trans_eq (by simp [lpDist_def])
      rw [hzero]
      exact lpHausdorffDist_nonneg p P_k P_next
    · have hv_not : argMaxVertex p A P_k ∉ A :=
        argMaxVertex_notMem_of_not_subset hp.le hPk hA hAne hAconv hAk hPkA
      have hPnext_eq : P_next = P_k ∩ subproblemCut p A (argMaxVertex p A P_k) := by
        classical
        change seqNormMinStep p A P_k = _
        rw [seqNormMinStep_def]
        simp only [hPkA, ↓reduceIte]
      have hcut_le : lpNorm p (subproblemDev p A (argMaxVertex p A P_k)) ≤
          infLpDist p (argMaxVertex p A P_k) P_next := by
        rw [le_infLpDist hPnext_ne]
        intro y hy
        rw [hPnext_eq] at hy
        rw [lpDist_def, ← lpNorm_neg p (argMaxVertex p A P_k - y), neg_sub]
        exact lpNorm_sub_ge_of_mem_subproblemCut hp hA hAne hAconv hv_not hy.2
      have hbdd_next : BddAbove ((infLpDist p · P_next) '' P_k) :=
        ⟨lpHausdorffDist p P_k A, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hpt_le x hx⟩
      rw [hnorm_eq]
      refine hcut_le.trans ?_
      rw [lpHausdorffDist_eq_sSup_infLpDist_of_subset p hnext_sub]
      exact le_csSup hbdd_next ⟨argMaxVertex p A P_k,
        extremePoints_subset (argMaxVertex_mem_extremePoints p hPk hPne), rfl⟩
  exact le_antisymm hle hge

/-- In the Euclidean norm (`p = 2`), `ConvexVectorOpt.seqNormMinSeq` generates an $H(1, A)$-sequence
with `Metric.hausdorffDist (P k) (P (k + 1)) = Metric.hausdorffDist (P k) A =
‖subproblemDev 2 A (argMaxVertex 2 A (P k))‖`. -/
theorem seqNormMinSeq_hausdorffDist_step_eq_two {q : ℕ} {A P₀ : Set (EuclideanSpace ℝ (Fin q))}
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀)
    (hsub : A ⊆ P₀) (k : ℕ) :
    Metric.hausdorffDist (seqNormMinSeq 2 A P₀ k) (seqNormMinSeq 2 A P₀ (k + 1)) =
        Metric.hausdorffDist (seqNormMinSeq 2 A P₀ k) A ∧
      Metric.hausdorffDist (seqNormMinSeq 2 A P₀ k) A =
        ‖subproblemDev 2 A (argMaxVertex 2 A (seqNormMinSeq 2 A P₀ k))‖ := by
  have hPk_inv := seqNormMinSeq_isPolytope_and_superset 2 hP₀ hA hsub k
  have hPn_inv := seqNormMinSeq_isPolytope_and_superset 2 hP₀ hA hsub (k + 1)
  have hstep := seqNormMinSeq_lpHausdorffDist_step_eq (p := 2) (by norm_num) hA hAne hAconv hP₀
    hsub k
  rwa [lpHausdorffDist_two_eq_hausdorffDist hPk_inv.1.isCompact (hAne.mono hPk_inv.2)
        hPn_inv.1.isCompact (hAne.mono hPn_inv.2),
    lpHausdorffDist_two_eq_hausdorffDist hPk_inv.1.isCompact (hAne.mono hPk_inv.2) hA hAne,
    lpNorm_two] at hstep

/-- For any `1 < p` and `0 < q`, `ConvexVectorOpt.seqNormMinSeq p A P₀` satisfies the $H(r, A)$
step bound with `r = lpLowerConst q / lpUpperConst p q > 0` in the Euclidean Hausdorff metric. -/
theorem seqNormMinSeq_hausdorffDist_step_ge_ratio {q : ℕ} {p : ℝ} (hp : 1 < p) (hq : 0 < q)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) (k : ℕ) :
    (lpLowerConst q / lpUpperConst p q) *
        Metric.hausdorffDist (seqNormMinSeq p A P₀ k) A ≤
      Metric.hausdorffDist (seqNormMinSeq p A P₀ k) (seqNormMinSeq p A P₀ (k + 1)) := by
  let P_k := seqNormMinSeq p A P₀ k
  let P_next := seqNormMinSeq p A P₀ (k + 1)
  have hPk_inv := seqNormMinSeq_isPolytope_and_superset p hP₀ hA hsub k
  have hPn_inv := seqNormMinSeq_isPolytope_and_superset p hP₀ hA hsub (k + 1)
  have hPk : Convex.IsPolytope P_k := hPk_inv.1
  have hAk : A ⊆ P_k := hPk_inv.2
  have hPne : P_k.Nonempty := hAne.mono hAk
  have hPnext_ne : P_next.Nonempty := hAne.mono hPn_inv.2
  by_cases hPkA : P_k ⊆ A
  · have hPeqA : P_k = A := Subset.antisymm hPkA hAk
    have hPnext_eq : P_next = P_k := by
      classical
      change seqNormMinStep p A P_k = P_k
      rw [seqNormMinStep_def]
      simp only [hPkA, ↓reduceIte]
    rw [show Metric.hausdorffDist P_k A = 0 from hPeqA ▸ Metric.hausdorffDist_self_zero,
      show Metric.hausdorffDist P_k P_next = 0 from hPnext_eq ▸ Metric.hausdorffDist_self_zero,
      mul_zero]
  · have hv_not : argMaxVertex p A P_k ∉ A :=
      argMaxVertex_notMem_of_not_subset hp.le hPk hA hAne hAconv hAk hPkA
    have hz : subproblemDev p A (argMaxVertex p A P_k) ≠ 0 :=
      subproblemDev_ne_zero_of_notMem hp.le hA hAne hv_not
    have hPnext_eq : P_next = P_k ∩ subproblemCut p A (argMaxVertex p A P_k) := by
      classical
      change seqNormMinStep p A P_k = _
      rw [seqNormMinStep_def]
      simp only [hPkA, ↓reduceIte]
    have hupper_pos : 0 < lpUpperConst p q := lpUpperConst_pos (zero_lt_one.trans hp) hq
    have hnormal_le : ‖subproblemNormal p A (argMaxVertex p A P_k)‖ ≤ lpUpperConst p q := by
      rw [subproblemNormal_def]
      exact norm_lpNormGrad_le_lpUpperConst hp hq hz
    have hinf_ge : lpNorm p (subproblemDev p A (argMaxVertex p A P_k)) / lpUpperConst p q ≤
        Metric.infDist (argMaxVertex p A P_k) P_next := by
      rw [Metric.le_infDist hPnext_ne]
      intro y hy
      rw [hPnext_eq] at hy
      have hcs := lpNorm_le_norm_subproblemNormal_mul_dist hp hA hAne hAconv hv_not hy.2
      have hmul : lpNorm p (subproblemDev p A (argMaxVertex p A P_k)) ≤
          lpUpperConst p q * dist (argMaxVertex p A P_k) y := by
        rw [dist_comm]
        exact hcs.trans (mul_le_mul_of_nonneg_right hnormal_le dist_nonneg)
      exact (div_le_iff₀' hupper_pos).mpr hmul
    have hdir_le : Metric.infDist (argMaxVertex p A P_k) P_next ≤
        Metric.hausdorffDist P_k P_next := by
      rw [hausdorffDist_eq_directedHausdorffDist_of_subset hPk.isCompact hPne hPn_inv.1.isCompact
        hPnext_ne (seqNormMinSeq_antitone p A P₀ (Nat.le_succ k))]
      exact Metric.infDist_le_directedHausdorffDist hPk.isCompact
        (extremePoints_subset (argMaxVertex_mem_extremePoints p hPk hPne))
    have hlow : lpLowerConst q * Metric.hausdorffDist P_k A ≤
        lpNorm p (subproblemDev p A (argMaxVertex p A P_k)) := by
      rw [lpNorm_argMaxVertex_eq_lpHausdorffDist hp.le hPk hA hAne hAconv hAk]
      exact lpLowerConst_mul_hausdorffDist_le_lpHausdorffDist hp.le hq hPk.isCompact hPne hA hAne
    calc (lpLowerConst q / lpUpperConst p q) * Metric.hausdorffDist P_k A
        = (lpLowerConst q * Metric.hausdorffDist P_k A) / lpUpperConst p q := by ring
      _ ≤ lpNorm p (subproblemDev p A (argMaxVertex p A P_k)) / lpUpperConst p q :=
          div_le_div_of_nonneg_right hlow hupper_pos.le
      _ ≤ Metric.infDist (argMaxVertex p A P_k) P_next := hinf_ge
      _ ≤ Metric.hausdorffDist P_k P_next := hdir_le

end SequentialAlgorithm

/-! ### 3. Parallel Norm-Minimization Algorithm -/

section ParallelAlgorithm

/-- Subproblem triple `(y^v, z^v, w^v) = (subproblemSol p A v, subproblemDev p A v,
subproblemNormal p A v)` evaluated at vertex `v`. -/
noncomputable def evalSubproblem {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) :=
  (subproblemSol p A v, subproblemDev p A v, subproblemNormal p A v)

/-- Definitional equality for `ConvexVectorOpt.evalSubproblem`. -/
theorem evalSubproblem_def {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) :
    evalSubproblem p A v =
      (subproblemSol p A v, subproblemDev p A v, subproblemNormal p A v) := rfl

/-- Modulo partition of `vertexFinset P` across `W` workers (`w : Fin W`), assigning vertex `v` at
enumeration index `k` to worker `k % W`. -/
noncomputable def workerPartition {q : ℕ} (W : ℕ) (P : Set (EuclideanSpace ℝ (Fin q))) :
    Fin W → Finset (EuclideanSpace ℝ (Fin q)) := fun w ↦ by
  classical
  let V := vertexFinset P
  let e := V.equivFin
  exact (V.attach.filter fun v ↦ (e v).val % W = w.val).image Subtype.val

/-- Membership characterization for `ConvexVectorOpt.workerPartition`. -/
theorem mem_workerPartition_iff {q : ℕ} (W : ℕ) (P : Set (EuclideanSpace ℝ (Fin q)))
    (w : Fin W) {v : EuclideanSpace ℝ (Fin q)} :
    v ∈ workerPartition W P w ↔
      ∃ hv : v ∈ vertexFinset P, ((vertexFinset P).equivFin ⟨v, hv⟩).val % W = w.val := by
  classical
  simp only [workerPartition, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
    true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, hmod, heq⟩ ↦ ⟨heq ▸ ha, by subst heq; exact hmod⟩,
    fun ⟨hv, hmod⟩ ↦ ⟨v, hv, hmod, rfl⟩⟩

/-- Every worker chunk is contained in `vertexFinset P`. -/
theorem workerPartition_subset {q : ℕ} (W : ℕ) (P : Set (EuclideanSpace ℝ (Fin q)))
    (w : Fin W) : workerPartition W P w ⊆ vertexFinset P := by
  intro v hv
  exact ((mem_workerPartition_iff W P w).mp hv).1

/-- Distinct workers receive disjoint vertex chunks. -/
theorem workerPartition_disjoint {q : ℕ} (W : ℕ) (P : Set (EuclideanSpace ℝ (Fin q)))
    {w₁ w₂ : Fin W} (hne : w₁ ≠ w₂) :
    Disjoint (workerPartition W P w₁) (workerPartition W P w₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨hmem₁, hmod₁⟩ := (mem_workerPartition_iff W P w₁).mp hv₁
  obtain ⟨hmem₂, hmod₂⟩ := (mem_workerPartition_iff W P w₂).mp hv₂
  have heq : (⟨v, hmem₁⟩ : {x // x ∈ vertexFinset P}) = ⟨v, hmem₂⟩ := rfl
  apply hne
  ext
  rw [← hmod₁, heq, hmod₂]

/-- When `1 ≤ W`, the `W` worker chunks cover all of `vertexFinset P`. -/
theorem biUnion_workerPartition {q : ℕ} {W : ℕ} (hW : 1 ≤ W)
    (P : Set (EuclideanSpace ℝ (Fin q))) :
    Finset.univ.biUnion (workerPartition W P) = vertexFinset P := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_workerPartition_iff]
  refine ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ?_⟩
  exact ⟨⟨((vertexFinset P).equivFin ⟨v, hv⟩).val % W, Nat.mod_lt _ hW⟩, hv, rfl⟩

/-- Per-worker evaluation of `(v, (y^v, z^v, w^v))` over all vertices in worker `w`'s chunk. -/
noncomputable def workerEval {q : ℕ} (W : ℕ) (p : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q)))
    (w : Fin W) :
    Finset (EuclideanSpace ℝ (Fin q) ×
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))) := by
  classical
  exact (workerPartition W P w).image fun v ↦ (v, evalSubproblem p A v)

/-- Tie-broken score of an evaluated vertex record `(v, (y^v, z^v, w^v))` using its computed
deviation `z^v = r.2.2.1` and coordinate tie-breaker on `r.1`. -/
noncomputable def recordScore {q : ℕ} (p : ℝ)
    (r : EuclideanSpace ℝ (Fin q) ×
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))) :
    ℝ ×ₗ List ℝ :=
  toLex (lpNorm p r.2.2.1, List.ofFn (fun i : Fin q ↦ r.1 i))

/-- Definitional equality for `ConvexVectorOpt.recordScore`. -/
theorem recordScore_def {q : ℕ} (p : ℝ)
    (r : EuclideanSpace ℝ (Fin q) ×
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))) :
    recordScore p r =
      toLex (lpNorm p r.2.2.1, List.ofFn (fun i : Fin q ↦ r.1 i)) := rfl

private lemma recordScore_evalSubproblem {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) :
    recordScore p (v, evalSubproblem p A v) = vertexScore p A v := rfl

/-- Local argmax record `(v, (y^v, z^v, w^v))` selected by worker `w`, or `none` if worker `w`'s
chunk is empty. -/
noncomputable def workerBest {q : ℕ} (W : ℕ) (p : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q)))
    (w : Fin W) :
    Option (EuclideanSpace ℝ (Fin q) ×
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))) := by
  classical
  let E := workerEval W p A P w
  exact if hE : E.Nonempty then
    some (Finset.exists_max_image E (recordScore p) hE).choose
  else none

/-- Global reduction across all `W` workers of their local argmax records, returning `none` when no
worker has any vertices. -/
noncomputable def parallelArgMaxRecord {q : ℕ} (W : ℕ) (p : ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) :
    Option (EuclideanSpace ℝ (Fin q) ×
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))) := by
  classical
  let R := Finset.univ.biUnion fun w : Fin W ↦ (workerBest W p A P w).toFinset
  exact if hR : R.Nonempty then
    some (Finset.exists_max_image R (recordScore p) hR).choose
  else none

/-- Farthest vertex selected by the `W`-worker parallel reduction, returning `0` if `vertexFinset P`
or `Fin W` is empty. -/
noncomputable def parallelArgMaxVertex {q : ℕ} (W : ℕ) (p : ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) : EuclideanSpace ℝ (Fin q) :=
  (parallelArgMaxRecord W p A P).elim 0 Prod.fst

private lemma workerBest_eq_some_evalSubproblem {q : ℕ} (W : ℕ) (p : ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) (w : Fin W)
    (hw : (workerPartition W P w).Nonempty) :
    workerBest W p A P w =
      some (selectMaxVertex p A (workerPartition W P w),
        evalSubproblem p A (selectMaxVertex p A (workerPartition W P w))) := by
  classical
  have hE : (workerEval W p A P w).Nonempty := hw.image _
  simp only [workerBest, hE, ↓reduceDIte, Option.some.injEq]
  let r := (Finset.exists_max_image (workerEval W p A P w) (recordScore p) hE).choose
  have hr_spec := (Finset.exists_max_image (workerEval W p A P w) (recordScore p) hE).choose_spec
  have hr_mem : r ∈ workerEval W p A P w := hr_spec.1
  obtain ⟨v, hv, hrv⟩ := Finset.mem_image.mp hr_mem
  have hv_eq : v = selectMaxVertex p A (workerPartition W P w) := by
    refine (selectMaxVertex_eq_of_isMax p A hv fun u hu ↦ ?_).symm
    have huE : (u, evalSubproblem p A u) ∈ workerEval W p A P w :=
      Finset.mem_image_of_mem _ hu
    have hle := hr_spec.2 _ huE
    change recordScore p (u, evalSubproblem p A u) ≤ recordScore p r at hle
    rw [← hrv] at hle
    exact hle
  change r = _
  rw [← hrv, hv_eq]

private lemma workerBest_eq_none_of_empty {q : ℕ} (W : ℕ) (p : ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) (w : Fin W)
    (hw : workerPartition W P w = ∅) :
    workerBest W p A P w = none := by
  classical
  have hE : workerEval W p A P w = ∅ := by simp [workerEval, hw]
  simp [workerBest, hE]

private lemma parallelArgMaxRecord_eq_none_of_empty {q : ℕ} (W : ℕ) (p : ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) (hV : vertexFinset P = ∅) :
    parallelArgMaxRecord W p A P = none := by
  classical
  have hR : (Finset.univ.biUnion fun w : Fin W ↦ (workerBest W p A P w).toFinset) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hr
    have hw_empty : workerPartition W P w = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hmem := workerPartition_subset W P w hv
      rw [hV] at hmem
      exact Finset.notMem_empty v hmem
    rw [workerBest_eq_none_of_empty W p A P w hw_empty] at hw
    simp at hw
  simp [parallelArgMaxRecord, hR]

private lemma parallelArgMaxRecord_eq_some_evalSubproblem {q : ℕ} {W : ℕ} (hW : 1 ≤ W)
    (p : ℝ) (A P : Set (EuclideanSpace ℝ (Fin q))) (hV : (vertexFinset P).Nonempty) :
    parallelArgMaxRecord W p A P =
      some (argMaxVertex p A P, evalSubproblem p A (argMaxVertex p A P)) := by
  classical
  let R := Finset.univ.biUnion fun w : Fin W ↦ (workerBest W p A P w).toFinset
  have hvstar_mem : argMaxVertex p A P ∈ vertexFinset P := selectMaxVertex_mem p A hV
  rw [← biUnion_workerPartition hW P, Finset.mem_biUnion] at hvstar_mem
  obtain ⟨w₀, _, hw₀⟩ := hvstar_mem
  have hvstar_w₀ : selectMaxVertex p A (workerPartition W P w₀) = argMaxVertex p A P :=
    selectMaxVertex_eq_of_isMax p A hw₀ fun u hu ↦
      selectMaxVertex_isMax_score p A (workerPartition_subset W P w₀ hu)
  have hbest_w₀ : workerBest W p A P w₀ =
      some (argMaxVertex p A P, evalSubproblem p A (argMaxVertex p A P)) := by
    rw [workerBest_eq_some_evalSubproblem W p A P w₀ ⟨argMaxVertex p A P, hw₀⟩, hvstar_w₀]
  have hmemR : (argMaxVertex p A P, evalSubproblem p A (argMaxVertex p A P)) ∈ R :=
    Finset.mem_biUnion.mpr ⟨w₀, Finset.mem_univ w₀, by simp [hbest_w₀]⟩
  have hR : R.Nonempty := ⟨_, hmemR⟩
  simp only [parallelArgMaxRecord]
  rw [dite_eq_left_of_eq_true (eq_true hR), Option.some.injEq]
  let r := (Finset.exists_max_image R (recordScore p) hR).choose
  have hr_spec := (Finset.exists_max_image R (recordScore p) hR).choose_spec
  obtain ⟨w, _, hwbest⟩ := Finset.mem_biUnion.mp hr_spec.1
  rw [Option.mem_toFinset] at hwbest
  have hwne : (workerPartition W P w).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [workerBest_eq_none_of_empty W p A P w hempty] at hwbest
    cases hwbest
  rw [workerBest_eq_some_evalSubproblem W p A P w hwne] at hwbest
  have hwbest' : r = (selectMaxVertex p A (workerPartition W P w),
      evalSubproblem p A (selectMaxVertex p A (workerPartition W P w))) := by
    simpa [r] using hwbest.symm
  have hrv_mem : r.1 ∈ vertexFinset P := by
    rw [hwbest']
    exact workerPartition_subset W P w (selectMaxVertex_mem p A hwne)
  have hscore_le : vertexScore p A r.1 ≤ vertexScore p A (argMaxVertex p A P) :=
    selectMaxVertex_isMax_score p A hrv_mem
  have hscore_ge : vertexScore p A (argMaxVertex p A P) ≤ vertexScore p A r.1 := by
    have h1 := hr_spec.2 _ hmemR
    change recordScore p (argMaxVertex p A P, evalSubproblem p A (argMaxVertex p A P)) ≤
      recordScore p r at h1
    rw [hwbest', recordScore_evalSubproblem, recordScore_evalSubproblem] at h1
    simpa [hwbest'] using h1
  have hr1_eq : r.1 = argMaxVertex p A P :=
    vertexScore_injective p A (le_antisymm hscore_le hscore_ge)
  have hr_eq : r = (r.1, evalSubproblem p A r.1) := by simp only [hwbest']
  change r = _
  rw [hr_eq, hr1_eq]

/-- When `1 ≤ W`, the parallel argmax vertex reduction equals `ConvexVectorOpt.argMaxVertex`. -/
theorem parallelArgMaxVertex_eq_argMaxVertex {q : ℕ} {W : ℕ} (hW : 1 ≤ W) (p : ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) :
    parallelArgMaxVertex W p A P = argMaxVertex p A P := by
  by_cases hV : (vertexFinset P).Nonempty
  · rw [parallelArgMaxVertex, parallelArgMaxRecord_eq_some_evalSubproblem hW p A P hV]
    rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    rw [parallelArgMaxVertex, parallelArgMaxRecord_eq_none_of_empty W p A P hV, Option.elim_none,
      argMaxVertex_def, hV, selectMaxVertex_eq_empty]

/-- One step of the `W`-worker synchronous parallel norm-minimization algorithm, cutting with the
winning worker normal `(y^v, z^v, w^v).2.2`. -/
noncomputable def parallelNormMinStep {q : ℕ} (W : ℕ) (p : ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) : Set (EuclideanSpace ℝ (Fin q)) := by
  classical
  exact if P ⊆ A then P else
    match parallelArgMaxRecord W p A P with
    | none => P ∩ inwardHalfspace (subproblemNormal p A 0) A
    | some (_, _, _, wv) => P ∩ inwardHalfspace wv A

/-- Definitional equality for `ConvexVectorOpt.parallelNormMinStep`. -/
theorem parallelNormMinStep_def {q : ℕ} (W : ℕ) (p : ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) :
    parallelNormMinStep W p A P =
      (by
        classical
        exact if P ⊆ A then P else
          match parallelArgMaxRecord W p A P with
          | none => P ∩ inwardHalfspace (subproblemNormal p A 0) A
          | some (_, _, _, wv) => P ∩ inwardHalfspace wv A) := rfl

/-- When `1 ≤ W`, one step of the parallel algorithm agrees identically with
`ConvexVectorOpt.seqNormMinStep`. -/
theorem parallelNormMinStep_eq_seqNormMinStep {q : ℕ} {W : ℕ} (hW : 1 ≤ W) (p : ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) :
    parallelNormMinStep W p A P = seqNormMinStep p A P := by
  classical
  rw [parallelNormMinStep_def, seqNormMinStep_def]
  split_ifs with hsub
  · rfl
  · by_cases hV : (vertexFinset P).Nonempty
    · rw [parallelArgMaxRecord_eq_some_evalSubproblem hW p A P hV, evalSubproblem_def,
        subproblemCut_def]
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      rw [parallelArgMaxRecord_eq_none_of_empty W p A P hV, argMaxVertex_def, hV,
        selectMaxVertex_eq_empty, subproblemCut_def]

/-- Outer-approximation polytope sequence `{P_k}_{k ≥ 0}` generated by the `W`-worker synchronous
parallel norm-minimization algorithm. -/
noncomputable def parallelNormMinSeq {q : ℕ} (W : ℕ) (p : ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) : ℕ → Set (EuclideanSpace ℝ (Fin q)) :=
  Nat.rec P₀ fun _ P ↦ parallelNormMinStep W p A P

/-- Initial polytope of `ConvexVectorOpt.parallelNormMinSeq`. -/
@[simp]
theorem parallelNormMinSeq_zero {q : ℕ} (W : ℕ) (p : ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) :
    parallelNormMinSeq W p A P₀ 0 = P₀ := rfl

/-- Inductive step of `ConvexVectorOpt.parallelNormMinSeq`. -/
@[simp]
theorem parallelNormMinSeq_succ {q : ℕ} (W : ℕ) (p : ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) (k : ℕ) :
    parallelNormMinSeq W p A P₀ (k + 1) =
      parallelNormMinStep W p A (parallelNormMinSeq W p A P₀ k) := rfl

/-- Tolerance-$\varepsilon$ stopping synchronous parallel norm-minimization algorithm, halting
once `lpNorm p z^{v^k} ≤ ε` for the winning worker record. -/
noncomputable def parallelNormMinAlg {q : ℕ} (W : ℕ) (p ε : ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) : ℕ → Set (EuclideanSpace ℝ (Fin q)) :=
  Nat.rec P₀ fun _ P ↦ by
    classical
    let zv := match parallelArgMaxRecord W p A P with
      | none => subproblemDev p A 0
      | some (_, _, z, _) => z
    exact if lpNorm p zv ≤ ε then P else parallelNormMinStep W p A P

/-- For any `1 ≤ W`, the synchronous parallel algorithm generates the exact same polytope sequence
as the sequential algorithm. -/
theorem parallelNormMinSeq_eq_seqNormMinSeq {q : ℕ} {W : ℕ} (hW : 1 ≤ W) (p : ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) :
    parallelNormMinSeq W p A P₀ = seqNormMinSeq p A P₀ := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parallelNormMinSeq_succ, seqNormMinSeq_succ, ih, parallelNormMinStep_eq_seqNormMinStep hW]

/-- For any `1 ≤ W`, the stopping parallel algorithm generates the exact same iterate sequence as
`ConvexVectorOpt.seqNormMinAlgIter`. -/
theorem parallelNormMinAlg_eq_seqNormMinAlgIter {q : ℕ} {W : ℕ} (hW : 1 ≤ W) (p ε : ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) :
    parallelNormMinAlg W p ε A P₀ = seqNormMinAlgIter p ε A P₀ := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    classical
    change (let zv := match parallelArgMaxRecord W p A (parallelNormMinAlg W p ε A P₀ k) with
        | none => subproblemDev p A 0
        | some (_, _, z, _) => z
      if lpNorm p zv ≤ ε then parallelNormMinAlg W p ε A P₀ k
      else parallelNormMinStep W p A (parallelNormMinAlg W p ε A P₀ k)) =
      (if lpNorm p (subproblemDev p A (argMaxVertex p A (seqNormMinAlgIter p ε A P₀ k))) ≤ ε
        then seqNormMinAlgIter p ε A P₀ k
        else seqNormMinStep p A (seqNormMinAlgIter p ε A P₀ k))
    rw [ih]
    set P := seqNormMinAlgIter p ε A P₀ k
    have hzv :
        (match parallelArgMaxRecord W p A P with
          | none => subproblemDev p A 0
          | some (_, _, z, _) => z) =
        subproblemDev p A (argMaxVertex p A P) := by
      by_cases hV : (vertexFinset P).Nonempty
      · rw [parallelArgMaxRecord_eq_some_evalSubproblem hW p A P hV, evalSubproblem_def]
      · rw [Finset.not_nonempty_iff_eq_empty] at hV
        rw [parallelArgMaxRecord_eq_none_of_empty W p A P hV, argMaxVertex_def, hV,
          selectMaxVertex_eq_empty]
    dsimp only
    rw [hzv, parallelNormMinStep_eq_seqNormMinStep hW]

/-- For `1 < p` and `1 ≤ W`, the synchronous parallel algorithm satisfies the exact
$\ell_p$-Hausdorff step identity. -/
theorem parallelNormMinSeq_lpHausdorffDist_step_eq {q : ℕ} {W : ℕ} (hW : 1 ≤ W) {p : ℝ}
    (hp : 1 < p) {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) (k : ℕ) :
    lpHausdorffDist p (parallelNormMinSeq W p A P₀ k) (parallelNormMinSeq W p A P₀ (k + 1)) =
        lpHausdorffDist p (parallelNormMinSeq W p A P₀ k) A ∧
      lpHausdorffDist p (parallelNormMinSeq W p A P₀ k) A =
        lpNorm p (subproblemDev p A (parallelArgMaxVertex W p A
          (parallelNormMinSeq W p A P₀ k))) := by
  rw [parallelNormMinSeq_eq_seqNormMinSeq hW, parallelArgMaxVertex_eq_argMaxVertex hW]
  exact seqNormMinSeq_lpHausdorffDist_step_eq hp hA hAne hAconv hP₀ hsub k

/-- For `p = 2` and `1 ≤ W`, the synchronous parallel algorithm generates the exact same
$H(1, A)$-sequence with `Metric.hausdorffDist (P k) (P (k + 1)) = Metric.hausdorffDist (P k) A =
‖subproblemDev 2 A (parallelArgMaxVertex W 2 A (P k))‖`. -/
theorem parallelNormMinSeq_hausdorffDist_step_eq_two {q : ℕ} {W : ℕ} (hW : 1 ≤ W)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) (k : ℕ) :
    Metric.hausdorffDist (parallelNormMinSeq W 2 A P₀ k) (parallelNormMinSeq W 2 A P₀ (k + 1)) =
        Metric.hausdorffDist (parallelNormMinSeq W 2 A P₀ k) A ∧
      Metric.hausdorffDist (parallelNormMinSeq W 2 A P₀ k) A =
        ‖subproblemDev 2 A (parallelArgMaxVertex W 2 A (parallelNormMinSeq W 2 A P₀ k))‖ := by
  rw [parallelNormMinSeq_eq_seqNormMinSeq hW, parallelArgMaxVertex_eq_argMaxVertex hW]
  exact seqNormMinSeq_hausdorffDist_step_eq_two hA hAne hAconv hP₀ hsub k

/-- For `1 < p`, `0 < q`, and `1 ≤ W`, the synchronous parallel algorithm satisfies the $H(r, A)$
step bound with `r = lpLowerConst q / lpUpperConst p q`. -/
theorem parallelNormMinSeq_hausdorffDist_step_ge_ratio {q : ℕ} {W : ℕ} (hW : 1 ≤ W) {p : ℝ}
    (hp : 1 < p) (hq : 0 < q) {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A)
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀)
    (k : ℕ) :
    (lpLowerConst q / lpUpperConst p q) *
        Metric.hausdorffDist (parallelNormMinSeq W p A P₀ k) A ≤
      Metric.hausdorffDist (parallelNormMinSeq W p A P₀ k)
        (parallelNormMinSeq W p A P₀ (k + 1)) := by
  rw [parallelNormMinSeq_eq_seqNormMinSeq hW]
  exact seqNormMinSeq_hausdorffDist_step_ge_ratio hp hq hA hAne hAconv hP₀ hsub k

end ParallelAlgorithm

/-! ### 4. Amdahl's Law Speedup Model -/

section AmdahlLaw

/-- Sequential per-iteration execution time
`T_k^{\mathrm{seq}} = T_k^{\mathrm{vrep}} + N_k · \bar{t}_k + T_k^{\mathrm{other}}`. -/
def seqIterTime (tVrep tBar tOther : ℝ) (N : ℕ) : ℝ :=
  tVrep + (N : ℝ) * tBar + tOther

/-- Definitional equality for `ConvexVectorOpt.seqIterTime`. -/
theorem seqIterTime_def (tVrep tBar tOther : ℝ) (N : ℕ) :
    seqIterTime tVrep tBar tOther N = tVrep + (N : ℝ) * tBar + tOther := rfl

/-- Parallel per-iteration execution time with `W` workers:
`T_k^{\mathrm{par}}(W) = T_k^{\mathrm{vrep}} + ⌈N_k / W⌉ · \bar{t}_k +`
`T_k^{\mathrm{overhead}} + T_k^{\mathrm{other}}`. -/
noncomputable def parIterTime (tVrep tBar tOverhead tOther : ℝ) (N W : ℕ) : ℝ :=
  tVrep + (Nat.ceil ((N : ℝ) / (W : ℝ)) : ℝ) * tBar + tOverhead + tOther

/-- Definitional equality for `ConvexVectorOpt.parIterTime`. -/
theorem parIterTime_def (tVrep tBar tOverhead tOther : ℝ) (N W : ℕ) :
    parIterTime tVrep tBar tOverhead tOther N W =
      tVrep + (Nat.ceil ((N : ℝ) / (W : ℝ)) : ℝ) * tBar + tOverhead + tOther := rfl

/-- Serial fraction `f_k := (T_k^{\mathrm{vrep}} + T_k^{\mathrm{other}}) / T_k^{\mathrm{seq}}`. -/
noncomputable def serialFraction (tVrep tBar tOther : ℝ) (N : ℕ) : ℝ :=
  (tVrep + tOther) / seqIterTime tVrep tBar tOther N

/-- Definitional equality for `ConvexVectorOpt.serialFraction`. -/
theorem serialFraction_def (tVrep tBar tOther : ℝ) (N : ℕ) :
    serialFraction tVrep tBar tOther N =
      (tVrep + tOther) / seqIterTime tVrep tBar tOther N := rfl

/-- Per-iteration parallel speedup `S_k(W) := T_k^{\mathrm{seq}} / T_k^{\mathrm{par}}(W)`. -/
noncomputable def parallelSpeedup (tVrep tBar tOverhead tOther : ℝ) (N W : ℕ) : ℝ :=
  seqIterTime tVrep tBar tOther N / parIterTime tVrep tBar tOverhead tOther N W

/-- Definitional equality for `ConvexVectorOpt.parallelSpeedup`. -/
theorem parallelSpeedup_def (tVrep tBar tOverhead tOther : ℝ) (N W : ℕ) :
    parallelSpeedup tVrep tBar tOverhead tOther N W =
      seqIterTime tVrep tBar tOther N / parIterTime tVrep tBar tOverhead tOther N W := rfl

/-- Nonnegativity of `ConvexVectorOpt.serialFraction` under nonnegative component timings. -/
theorem serialFraction_nonneg {tVrep tBar tOther : ℝ} {N : ℕ}
    (htVrep : 0 ≤ tVrep) (htBar : 0 ≤ tBar) (htOther : 0 ≤ tOther) :
    0 ≤ serialFraction tVrep tBar tOther N := by
  rw [serialFraction_def, seqIterTime_def]
  exact div_nonneg (add_nonneg htVrep htOther)
    (add_nonneg (add_nonneg htVrep (mul_nonneg (Nat.cast_nonneg N) htBar)) htOther)

/-- Upper bound `serialFraction ≤ 1` under nonnegative component timings. -/
theorem serialFraction_le_one {tVrep tBar tOther : ℝ} {N : ℕ}
    (htVrep : 0 ≤ tVrep) (htBar : 0 ≤ tBar) (htOther : 0 ≤ tOther) :
    serialFraction tVrep tBar tOther N ≤ 1 := by
  rw [serialFraction_def, seqIterTime_def]
  have hbar : 0 ≤ (N : ℝ) * tBar := mul_nonneg (Nat.cast_nonneg N) htBar
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Amdahl's law upper bound on per-iteration parallel speedup:
`parallelSpeedup ≤ 1 / (f + (1 - f) / W)`. -/
theorem amdahl_speedup_le {tVrep tBar tOverhead tOther : ℝ} {N W : ℕ}
    (htVrep : 0 ≤ tVrep) (htBar : 0 ≤ tBar) (htOverhead : 0 ≤ tOverhead) (htOther : 0 ≤ tOther)
    (hW : 1 ≤ W) (hseq : 0 < seqIterTime tVrep tBar tOther N) :
    parallelSpeedup tVrep tBar tOverhead tOther N W ≤
      1 / (serialFraction tVrep tBar tOther N +
        (1 - serialFraction tVrep tBar tOther N) / (W : ℝ)) := by
  have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := Nat.one_le_cast.mpr hW
  have hW_pos : (0 : ℝ) < (W : ℝ) := zero_lt_one.trans_le hW_ge1
  set Tseq := seqIterTime tVrep tBar tOther N
  set Tpar := parIterTime tVrep tBar tOverhead tOther N W
  set f := serialFraction tVrep tBar tOther N
  have hf_mul : f * Tseq = tVrep + tOther := by
    rw [show f = (tVrep + tOther) / Tseq from rfl, div_mul_cancel₀ _ hseq.ne']
  have h1mf_mul : (1 - f) * Tseq = (N : ℝ) * tBar := by
    rw [sub_mul, one_mul, hf_mul, show Tseq = tVrep + (N : ℝ) * tBar + tOther from rfl]
    ring
  have hden_mul : (f + (1 - f) / (W : ℝ)) * Tseq =
      tVrep + ((N : ℝ) / (W : ℝ)) * tBar + tOther := by
    rw [add_mul, hf_mul, div_mul_eq_mul_div, h1mf_mul]
    ring
  have hceil : ((N : ℝ) / (W : ℝ)) * tBar ≤ (Nat.ceil ((N : ℝ) / (W : ℝ)) : ℝ) * tBar :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) htBar
  have hden_le_par : (f + (1 - f) / (W : ℝ)) * Tseq ≤ Tpar := by
    rw [hden_mul, show Tpar = tVrep + (Nat.ceil ((N : ℝ) / (W : ℝ)) : ℝ) * tBar +
      tOverhead + tOther from rfl]
    linarith
  have hserial_nn : 0 ≤ tVrep + tOther := add_nonneg htVrep htOther
  have hdiv_le : (tVrep + tOther) / (W : ℝ) ≤ tVrep + tOther :=
    div_le_self hserial_nn hW_ge1
  have hseq_div_le : Tseq / (W : ℝ) ≤ (f + (1 - f) / (W : ℝ)) * Tseq := by
    rw [hden_mul, show Tseq = tVrep + (N : ℝ) * tBar + tOther from rfl,
      show (tVrep + (N : ℝ) * tBar + tOther) / (W : ℝ) =
        (tVrep + tOther) / (W : ℝ) + ((N : ℝ) / (W : ℝ)) * tBar by ring]
    linarith
  have hden_mul_pos : 0 < (f + (1 - f) / (W : ℝ)) * Tseq :=
    lt_of_lt_of_le (div_pos hseq hW_pos) hseq_div_le
  rw [parallelSpeedup_def]
  calc Tseq / Tpar
      ≤ Tseq / ((f + (1 - f) / (W : ℝ)) * Tseq) :=
        div_le_div_of_nonneg_left hseq.le hden_mul_pos hden_le_par
    _ = 1 / (f + (1 - f) / (W : ℝ)) := by
        rw [mul_comm (f + (1 - f) / (W : ℝ)) Tseq, ← div_div, div_self hseq.ne']

/-- Amdahl's law worker cap: per-iteration speedup cannot exceed the worker count `W`. -/
theorem amdahl_speedup_le_workers {tVrep tBar tOverhead tOther : ℝ} {N W : ℕ}
    (htVrep : 0 ≤ tVrep) (htBar : 0 ≤ tBar) (htOverhead : 0 ≤ tOverhead) (htOther : 0 ≤ tOther)
    (hW : 1 ≤ W) (hseq : 0 < seqIterTime tVrep tBar tOther N) :
    parallelSpeedup tVrep tBar tOverhead tOther N W ≤ (W : ℝ) := by
  have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := Nat.one_le_cast.mpr hW
  have hW_pos : (0 : ℝ) < (W : ℝ) := zero_lt_one.trans_le hW_ge1
  set f := serialFraction tVrep tBar tOther N
  have hf_nn : 0 ≤ f := serialFraction_nonneg htVrep htBar htOther
  have hmul_ge : 1 ≤ (W : ℝ) * (f + (1 - f) / (W : ℝ)) := by
    calc (1 : ℝ) ≤ 1 + f * ((W : ℝ) - 1) :=
          le_add_of_nonneg_right (mul_nonneg hf_nn (sub_nonneg.mpr hW_ge1))
      _ = (W : ℝ) * (f + (1 - f) / (W : ℝ)) := by field_simp; ring
  have hden_pos : 0 < f + (1 - f) / (W : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hmul_ge) hW_pos.le
  have hbound := amdahl_speedup_le htVrep htBar htOverhead htOther hW hseq
  refine hbound.trans ?_
  rw [div_le_iff₀ hden_pos]
  exact hmul_ge

end AmdahlLaw

/-! ### 5. Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain witness in `EuclideanSpace ℝ (Fin 2)`: the closed unit ball `A`
inside the circumscribed square polytope `P₀` satisfies all hypotheses of the sequential and
parallel $H(1, A)$ step theorems with `Metric.hausdorffDist P₀ A > 0` and
`parallelNormMinSeq W 2 A P₀ = seqNormMinSeq 2 A P₀` for `W = 4`. -/
theorem exists_normMin_step_witness_fin_two :
    ∃ (A P₀ : Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact A ∧ A.Nonempty ∧ Convex ℝ A ∧ Convex.IsPolytope P₀ ∧ A ⊆ P₀ ∧
      0 < Metric.hausdorffDist P₀ A ∧
      parallelNormMinSeq 4 2 A P₀ = seqNormMinSeq 2 A P₀ ∧
      Metric.hausdorffDist (seqNormMinSeq 2 A P₀ 0) (seqNormMinSeq 2 A P₀ 1) =
        Metric.hausdorffDist (seqNormMinSeq 2 A P₀ 0) A := by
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
  have hP₀ : Convex.IsPolytope P₀ := ⟨S, rfl⟩
  have hbox : ∀ x ∈ A, ∀ i : Fin 2, |x i| ≤ 1 := by
    intro x hx i
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
  have hsub : A ⊆ P₀ := by
    intro x hx
    have hx0 : |x 0| ≤ 1 := hbox x hx 0
    have hx1 : |x 1| ≤ 1 := hbox x hx 1
    let a0p : ℝ := (1 + x 0) / 2
    let a0m : ℝ := (1 - x 0) / 2
    let a1p : ℝ := (1 + x 1) / 2
    let a1m : ℝ := (1 - x 1) / 2
    have h0p : 0 ≤ a0p := by dsimp [a0p]; linarith [(abs_le.mp hx0).1]
    have h0m : 0 ≤ a0m := by dsimp [a0m]; linarith [(abs_le.mp hx0).2]
    have h1p : 0 ≤ a1p := by dsimp [a1p]; linarith [(abs_le.mp hx1).1]
    have h1m : 0 ≤ a1m := by dsimp [a1m]; linarith [(abs_le.mp hx1).2]
    have hsum0 : a0p + a0m = 1 := by dsimp [a0p, a0m]; ring
    have hsum1 : a1p + a1m = 1 := by dsimp [a1p, a1m]; ring
    have hv₀P : v₀ ∈ P₀ := subset_convexHull ℝ _ (by simp [S])
    have hv₁P : v₁ ∈ P₀ := subset_convexHull ℝ _ (by simp [S])
    have hv₂P : v₂ ∈ P₀ := subset_convexHull ℝ _ (by simp [S])
    have hv₃P : v₃ ∈ P₀ := subset_convexHull ℝ _ (by simp [S])
    have hl : a1p • v₀ + a1m • v₁ ∈ P₀ := hP₀.convex hv₀P hv₁P h1p h1m hsum1
    have hr : a1p • v₂ + a1m • v₃ ∈ P₀ := hP₀.convex hv₂P hv₃P h1p h1m hsum1
    have hcomb : a0p • (a1p • v₀ + a1m • v₁) + a0m • (a1p • v₂ + a1m • v₃) ∈ P₀ :=
      hP₀.convex hl hr h0p h0m hsum0
    have heq : a0p • (a1p • v₀ + a1m • v₁) + a0m • (a1p • v₂ + a1m • v₃) = x := by
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, v₁, v₂, v₃]
        dsimp [a0p, a0m, a1p, a1m]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, v₁, v₂, v₃]
        dsimp [a0p, a0m, a1p, a1m]
        ring
    exact heq ▸ hcomb
  have hv₀_dist : 1 < ‖v₀‖ := by
    have hsq : ‖v₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_two, v₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    nlinarith [norm_nonneg v₀]
  have hinf_pos : 0 < Metric.infDist v₀ A := by
    have hge : ‖v₀‖ - 1 ≤ Metric.infDist v₀ A := by
      rw [Metric.le_infDist hAne]
      intro a ha
      rw [Metric.mem_closedBall, dist_zero_right] at ha
      have htri : ‖v₀‖ - ‖a‖ ≤ ‖v₀ - a‖ := sub_le_iff_le_add.mpr (norm_le_norm_sub_add v₀ a)
      rw [dist_eq_norm]
      linarith
    linarith
  have hhd_pos : 0 < Metric.hausdorffDist P₀ A := by
    have hle : Metric.infDist v₀ A ≤ Metric.hausdorffDist P₀ A := by
      rw [hausdorffDist_eq_directedHausdorffDist_of_subset hP₀.isCompact (hAne.mono hsub) hA hAne
        hsub]
      exact Metric.infDist_le_directedHausdorffDist hP₀.isCompact
        (subset_convexHull ℝ _ (by simp [S]))
    exact lt_of_lt_of_le hinf_pos hle
  refine ⟨A, P₀, hA, hAne, hAconv, hP₀, hsub, hhd_pos, ?_, ?_⟩
  · exact parallelNormMinSeq_eq_seqNormMinSeq (by norm_num) 2 A P₀
  · exact (seqNormMinSeq_hausdorffDist_step_eq_two hA hAne hAconv hP₀ hsub 0).1

end Witness

end Papers.arxiv_2606_05617.ConvexVectorOpt

end
