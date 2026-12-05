module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nahidul Hasan Sabit, Faija Anjum,
   "Stability of Partitions Induced by Nearest-Center Assignment Under Perturbations",
   arXiv:2604.15578, https://arxiv.org/abs/2604.15578. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2604_15578.Defs

/-!
# Deterministic Stability of Nearest-Center Assignment

Deterministic margin-based stability theory for nearest-center assignment with fixed centers in
`EuclideanSpace ℝ (Fin d)`, proved both for arbitrary deterministic tie-breaking rules
(`IsNearestCenterRule`) and for the canonical smallest-index rule (`nearestCenterAssign`), along
with Borel measurability, partition distance bounds, the two-center specialization, and an
intended-domain three-center witness. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_15578.IsNearestCenterRule`, `Papers.arxiv_2604_15578.rulePartition`,
  `Papers.arxiv_2604_15578.rulePointMargin`, `Papers.arxiv_2604_15578.ruleMinMargin`:
  general deterministic nearest-center rules, induced partitions, and margins.
- `Papers.arxiv_2604_15578.nearestCenterAssign`,
  `Papers.arxiv_2604_15578.measurable_nearestCenterAssign`,
  `Papers.arxiv_2604_15578.nearestCenterPartition`, `Papers.arxiv_2604_15578.pointMargin`,
  `Papers.arxiv_2604_15578.minMargin`: canonical smallest-index nearest-center assignment, Borel
  measurability, induced partition, and margins.
- `Papers.arxiv_2604_15578.assign_eq_of_norm_sub_lt_half_rulePointMargin`,
  `Papers.arxiv_2604_15578.nearestCenterAssign_eq_of_norm_sub_lt_half_margin`,
  `Papers.arxiv_2604_15578.no_switch_of_lt_half_ruleMinMargin`,
  `Papers.arxiv_2604_15578.nearestCenter_no_switch_of_lt_half_minMargin`,
  `Papers.arxiv_2604_15578.rulePartition_eq_of_lt_half_ruleMinMargin`,
  `Papers.arxiv_2604_15578.nearestCenterPartition_eq_of_lt_half_minMargin`: boundary-margin
  criterion and global no-switch stability.
- `Papers.arxiv_2604_15578.rulePointMargin_le_two_mul_of_assign_ne`,
  `Papers.arxiv_2604_15578.pointMargin_le_two_mul_of_assign_ne`,
  `Papers.arxiv_2604_15578.half_ruleMinMargin_le_stabilityRadius`,
  `Papers.arxiv_2604_15578.half_minMargin_le_stabilityRadius`,
  `Papers.arxiv_2604_15578.stabilityRadius_rulePartition_ne_top`,
  `Papers.arxiv_2604_15578.stabilityRadius_nearestCenterPartition_ne_top`: boundary localization,
  stability radius lower bound, and finiteness for distinct centers.
- `Papers.arxiv_2604_15578.partitionDist_rulePartition_le_min`,
  `Papers.arxiv_2604_15578.partitionDist_nearestCenterPartition_le_min`: partition distance bound.
- `Papers.arxiv_2604_15578.twoCenterAssign`, `Papers.arxiv_2604_15578.twoCenterPartition`,
  `Papers.arxiv_2604_15578.twoCenterMargin`, `Papers.arxiv_2604_15578.twoCenterMinMargin`,
  `Papers.arxiv_2604_15578.twoCenter_no_switch_of_lt_half_minMargin`,
  `Papers.arxiv_2604_15578.twoCenterPartition_eq_of_lt_half_minMargin`: two-center specialization.
- `Papers.arxiv_2604_15578.exists_intended_three_center_strict_margin`: joint non-vacuity witness.

## Source correspondence

From `main.tex` (`arXiv:2604.15578`, Section 4, Section 5,
Section 9.5, Appendix A.1, and Appendix A.2):
- Section 4 Definition (Margin) & Theorem: `twoCenterAssign`, `twoCenterPartition`,
  `twoCenterMargin`, `twoCenterMinMargin`, `twoCenter_no_switch_of_lt_half_minMargin`,
  `twoCenterPartition_eq_of_lt_half_minMargin`.
- Section 5 Definition (Margin): `IsNearestCenterRule`, `rulePartition`, `rulePointMargin`,
  `ruleMinMargin`, `nearestCenterAssign`, `measurable_nearestCenterAssign`,
  `nearestCenterPartition`, `pointMargin`, `minMargin`.
- Section 5 Lemma (Boundary-margin criterion) & Appendix A.1 Lemma:
  `assign_eq_of_norm_sub_lt_half_rulePointMargin`, `assign_apply_eq_of_lt_half_rulePointMargin`,
  `nearestCenterAssign_eq_of_norm_sub_lt_half_margin`,
  `nearestCenterAssign_apply_eq_of_lt_half_pointMargin`.
- Section 5 Proposition (Global no-switch condition) & Section 9.5:
  `no_switch_of_lt_half_ruleMinMargin`, `nearestCenter_no_switch_of_lt_half_minMargin`,
  `rulePartition_eq_of_lt_half_ruleMinMargin`, `nearestCenterPartition_eq_of_lt_half_minMargin`,
  `partitionDist_rulePartition_eq_zero_of_lt`, `partitionDist_nearestCenterPartition_eq_zero_of_lt`.
- Section 5 Proposition (Boundary localization): `rulePointMargin_le_two_mul_of_assign_ne`,
  `pointMargin_le_two_mul_of_assign_ne`.
- Section 5 Corollary (Stability radius lower bound): `half_ruleMinMargin_le_stabilityRadius`,
  `half_minMargin_le_stabilityRadius`, `stabilityRadius_rulePartition_ne_top`,
  `stabilityRadius_nearestCenterPartition_ne_top`.
- Appendix A.2 Lemma (A bound on partition distance): `partitionDist_rulePartition_le_min`,
  `partitionDist_nearestCenterPartition_le_min`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2604_15578

variable {d n k : ℕ}

/-! ### Deterministic Nearest-Center Assignment Rules and Margins -/

/-- Predicate asserting that `assign` is a deterministic nearest-center rule for fixed centers `c`:
every `x` lies in the Euclidean Voronoi cell of `c (assign x)`. -/
def IsNearestCenterRule (c : Fin k → EuclideanSpace ℝ (Fin d))
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) : Prop :=
  ∀ x, ProbabilityTheory.IsInGenVoronoiCell (fun u v ↦ ‖u - v‖) c (assign x) x
/-- Defining equation for `IsNearestCenterRule`. -/
lemma isNearestCenterRule_def (c : Fin k → EuclideanSpace ℝ (Fin d))
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) :
    IsNearestCenterRule c assign =
      (∀ x, ProbabilityTheory.IsInGenVoronoiCell (fun u v ↦ ‖u - v‖) c (assign x) x) := by rfl
/-- Pointwise distance characterization of `IsNearestCenterRule`. -/
@[simp]
lemma isNearestCenterRule_iff (c : Fin k → EuclideanSpace ℝ (Fin d))
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) :
    IsNearestCenterRule c assign ↔ ∀ x j, ‖x - c (assign x)‖ ≤ ‖x - c j‖ := by
  simp [IsNearestCenterRule]

/-- Any rule satisfying `IsNearestCenterRule c assign` achieves minimal Euclidean distance to `c`.
-/
lemma norm_sub_assign_le {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin k) : ‖x - c (assign x)‖ ≤ ‖x - c j‖ :=
  (isNearestCenterRule_iff c assign).mp hassign x j

/-- Under `IsNearestCenterRule c assign`, if `c l` is strictly closer to `x` than all `c j`
(`j ≠ l`), then `assign x = l`. -/
lemma assign_eq_of_strict {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    {l : Fin k} {x : EuclideanSpace ℝ (Fin d)}
    (hstrict : ∀ j : Fin k, j ≠ l → ‖x - c l‖ < ‖x - c j‖) : assign x = l := by
  by_contra hne
  exact lt_irrefl _ ((hstrict (assign x) hne).trans_le (norm_sub_assign_le hassign x l))

/-- Partition of `Fin n` induced by a deterministic center-assignment map `assign`. -/
noncomputable def rulePartition (assign : EuclideanSpace ℝ (Fin d) → Fin k)
    (X : PointConfig d n) : IndexPartition n :=
  partitionOfAssign fun i ↦ assign (X i)
/-- Defining equation for `rulePartition`. -/
lemma rulePartition_def (assign : EuclideanSpace ℝ (Fin d) → Fin k) :
    rulePartition (n := n) assign = fun X ↦ partitionOfAssign fun i ↦ assign (X i) := by rfl
/-- Evaluation of `rulePartition` on a point configuration `X`. -/
lemma rulePartition_apply (assign : EuclideanSpace ℝ (Fin d) → Fin k) (X : PointConfig d n) :
    rulePartition assign X = partitionOfAssign fun i ↦ assign (X i) := by rfl
/-- Co-membership characterization for `rulePartition assign X`. -/
@[simp]
lemma rulePartition_part_eq_iff (assign : EuclideanSpace ℝ (Fin d) → Fin k)
    (X : PointConfig d n) (i j : Fin n) :
    (rulePartition assign X).part i = (rulePartition assign X).part j ↔
      assign (X i) = assign (X j) := by simp [rulePartition]
/-- Pairwise co-membership indicator for `rulePartition assign X`. -/
@[simp]
lemma partitionIndicator_rulePartition (assign : EuclideanSpace ℝ (Fin d) → Fin k)
    (X : PointConfig d n) (i j : Fin n) :
    partitionIndicator (rulePartition assign X) i j =
      if assign (X i) = assign (X j) then 1 else 0 := by simp [rulePartition]

/-- For `2 ≤ k`, removing any single index `l : Fin k` from `Finset.univ` leaves a nonempty set. -/
lemma erase_univ_nonempty_of_two_le (hk : 2 ≤ k) (l : Fin k) :
    (Finset.univ.erase l).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
    Fintype.card_fin]
  omega

/-- Per-point margin $\gamma(x) = \min_{j \ne \ell} (\|x - c_j\| - \|x - c_\ell\|)$ for `k ≥ 2`
centers under an assignment map `assign` (`ℓ = assign x`). -/
noncomputable def rulePointMargin (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.univ.erase (assign x)).inf' (erase_univ_nonempty_of_two_le hk (assign x))
    fun j ↦ ‖x - c j‖ - ‖x - c (assign x)‖
/-- Defining equation for `rulePointMargin`. -/
lemma rulePointMargin_def (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) (x : EuclideanSpace ℝ (Fin d)) :
    rulePointMargin hk c assign x =
      (Finset.univ.erase (assign x)).inf' (erase_univ_nonempty_of_two_le hk (assign x))
        fun j ↦ ‖x - c j‖ - ‖x - c (assign x)‖ := by rfl
/-- Nonnegativity of `rulePointMargin` under `IsNearestCenterRule c assign`. -/
lemma rulePointMargin_nonneg (hk : 2 ≤ k) {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ rulePointMargin hk c assign x := by
  rw [rulePointMargin_def, Finset.le_inf'_iff]
  exact fun j _ ↦ by linarith [norm_sub_assign_le hassign x j]
/-- Upper bound `rulePointMargin hk c assign x ≤ ‖x - c j‖ - ‖x - c (assign x)‖` for `j ≠ assign x`.
-/
lemma rulePointMargin_le (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) (x : EuclideanSpace ℝ (Fin d)) {j : Fin k}
    (hj : j ≠ assign x) : rulePointMargin hk c assign x ≤ ‖x - c j‖ - ‖x - c (assign x)‖ :=
  Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- Minimum margin $\gamma_{\min} = \min_{1 \le i \le n} \gamma_i$ across a nonempty configuration
`X` (`1 ≤ n`) with respect to fixed centers `c` and an assignment map `assign` (`2 ≤ k`). -/
noncomputable def ruleMinMargin (hk : 2 ≤ k) (hn : 1 ≤ n) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) (X : PointConfig d n) : ℝ :=
  have : NeZero n := ⟨by omega⟩
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ rulePointMargin hk c assign (X i)
/-- Defining equation for `ruleMinMargin`. -/
lemma ruleMinMargin_def (hk : 2 ≤ k) (hn : 1 ≤ n) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) (X : PointConfig d n) :
    ruleMinMargin hk hn c assign X =
      have : NeZero n := ⟨by omega⟩
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ rulePointMargin hk c assign (X i) := by rfl
/-- Nonnegativity of `ruleMinMargin` under `IsNearestCenterRule c assign`. -/
lemma ruleMinMargin_nonneg (hk : 2 ≤ k) (hn : 1 ≤ n) {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    (X : PointConfig d n) : 0 ≤ ruleMinMargin hk hn c assign X := by
  have : NeZero n := ⟨by omega⟩
  rw [ruleMinMargin_def, Finset.le_inf'_iff]
  exact fun i _ ↦ rulePointMargin_nonneg hk hassign (X i)
/-- Every point margin dominates `ruleMinMargin`. -/
lemma ruleMinMargin_le_rulePointMargin (hk : 2 ≤ k) (hn : 1 ≤ n)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (assign : EuclideanSpace ℝ (Fin d) → Fin k)
    (X : PointConfig d n) (i : Fin n) :
    ruleMinMargin hk hn c assign X ≤ rulePointMargin hk c assign (X i) := by
  have : NeZero n := ⟨by omega⟩
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-! ### Canonical Smallest-Index Nearest-Center Assignment and Measurability -/

/-- Canonical smallest-index tie-breaking nearest-center assignment for `k` fixed centers `c`:
selects the smallest index `ℓ : Fin k` minimizing `‖x - c ℓ‖`. -/
noncomputable def nearestCenterAssign [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Fin k :=
  ProbabilityTheory.genVoronoiAssign (fun u v ↦ ‖u - v‖) c x
/-- Defining equation for `nearestCenterAssign`. -/
lemma nearestCenterAssign_def [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    nearestCenterAssign c x = ProbabilityTheory.genVoronoiAssign (fun u v ↦ ‖u - v‖) c x := by rfl
/-- Canonical `nearestCenterAssign c` satisfies `IsNearestCenterRule c`. -/
theorem isNearestCenterRule_nearestCenterAssign [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsNearestCenterRule c (nearestCenterAssign c) :=
  fun x ↦ ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign (fun u v ↦ ‖u - v‖) c x
/-- Nearest-center assignment achieves minimal distance to the centers. -/
lemma norm_sub_nearestCenterAssign_le [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    ‖x - c (nearestCenterAssign c x)‖ ≤ ‖x - c j‖ :=
  norm_sub_assign_le (isNearestCenterRule_nearestCenterAssign c) x j
/-- Strict nearest-center assignment: if `‖x - c l‖ < ‖x - c j‖` for all `j ≠ l`, then
`nearestCenterAssign c x = l`. -/
lemma nearestCenterAssign_eq_of_strict [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d))
    {l : Fin k} {x : EuclideanSpace ℝ (Fin d)}
    (hstrict : ∀ j : Fin k, j ≠ l → ‖x - c l‖ < ‖x - c j‖) : nearestCenterAssign c x = l :=
  assign_eq_of_strict (isNearestCenterRule_nearestCenterAssign c) hstrict
/-- Characterization of `nearestCenterAssign c x = l` via weak minimality against all centers and
strict minimality against earlier indices `j < l`. -/
lemma nearestCenterAssign_eq_iff [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d))
    (l : Fin k) (x : EuclideanSpace ℝ (Fin d)) :
    nearestCenterAssign c x = l ↔
      (∀ j : Fin k, ‖x - c l‖ ≤ ‖x - c j‖) ∧ ∀ j : Fin k, j < l → ‖x - c l‖ < ‖x - c j‖ :=
  ProbabilityTheory.genVoronoiAssign_eq_iff (fun u v ↦ ‖u - v‖) c l x

/-- Borel measurability of canonical `nearestCenterAssign c`. -/
theorem measurable_nearestCenterAssign [NeZero k]
    (c : Fin k → EuclideanSpace ℝ (Fin d)) : Measurable (nearestCenterAssign c) := by
  classical
  intro s _
  have hpre : nearestCenterAssign c ⁻¹' s =
      ⋃ l ∈ Finset.univ.filter (fun l : Fin k ↦ l ∈ s), nearestCenterAssign c ⁻¹' {l} := by
    ext x; simp
  rw [hpre]
  refine Finset.measurableSet_biUnion _ fun l _ ↦ ?_
  have hfiber : nearestCenterAssign c ⁻¹' {l} =
      (⋂ j : Fin k, {x : EuclideanSpace ℝ (Fin d) | ‖x - c l‖ ≤ ‖x - c j‖}) ∩
        (⋂ j : {j : Fin k // j < l},
          {x : EuclideanSpace ℝ (Fin d) | ‖x - c l‖ < ‖x - c j.1‖}) := by
    ext x; simp [Set.mem_preimage, nearestCenterAssign_eq_iff]
  rw [hfiber]
  refine (MeasurableSet.iInter fun _ ↦ ?_).inter (MeasurableSet.iInter fun _ ↦ ?_)
  · exact (isClosed_le (continuous_id.sub continuous_const).norm
      (continuous_id.sub continuous_const).norm).measurableSet
  · exact (isOpen_lt (continuous_id.sub continuous_const).norm
      (continuous_id.sub continuous_const).norm).measurableSet

/-- Partition of `Fin n` induced by `nearestCenterAssign c`. -/
noncomputable def nearestCenterPartition [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) : IndexPartition n :=
  partitionOfAssign fun i ↦ nearestCenterAssign c (X i)
/-- Defining equation for `nearestCenterPartition`. -/
lemma nearestCenterPartition_def [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) :
    nearestCenterPartition c X = partitionOfAssign fun i ↦ nearestCenterAssign c (X i) := by rfl
/-- `rulePartition` specialized to `nearestCenterAssign c` equals `nearestCenterPartition c`. -/
@[simp]
lemma rulePartition_nearestCenterAssign [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    rulePartition (n := n) (nearestCenterAssign c) = nearestCenterPartition c := by rfl
/-- Co-membership characterization for `nearestCenterPartition c X`. -/
@[simp]
lemma nearestCenterPartition_part_eq_iff [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) (i j : Fin n) :
    (nearestCenterPartition c X).part i = (nearestCenterPartition c X).part j ↔
      nearestCenterAssign c (X i) = nearestCenterAssign c (X j) := by simp [nearestCenterPartition]
/-- Pairwise co-membership indicator for `nearestCenterPartition c X`. -/
@[simp]
lemma partitionIndicator_nearestCenterPartition [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) (i j : Fin n) :
    partitionIndicator (nearestCenterPartition c X) i j =
      if nearestCenterAssign c (X i) = nearestCenterAssign c (X j) then 1 else 0 := by
  simp [nearestCenterPartition]

/-- Per-point margin $\gamma(x) = \min_{j \ne \ell} (\|x - c_j\| - \|x - c_\ell\|)$ for `k ≥ 2`
centers under canonical `nearestCenterAssign`. -/
noncomputable def pointMargin (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let _ : NeZero k := ⟨by omega⟩
  rulePointMargin hk c (nearestCenterAssign c) x
/-- Defining equation for `pointMargin`. -/
lemma pointMargin_def [NeZero k] (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pointMargin hk c x =
      (Finset.univ.erase (nearestCenterAssign c x)).inf'
        (erase_univ_nonempty_of_two_le hk (nearestCenterAssign c x))
        fun j ↦ ‖x - c j‖ - ‖x - c (nearestCenterAssign c x)‖ := by rfl
/-- `rulePointMargin` specialized to `nearestCenterAssign c` equals `pointMargin`. -/
@[simp]
lemma rulePointMargin_nearestCenterAssign [NeZero k] (hk : 2 ≤ k)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    rulePointMargin hk c (nearestCenterAssign c) x = pointMargin hk c x := by rfl
/-- Nonnegativity of `pointMargin`. -/
lemma pointMargin_nonneg (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ pointMargin hk c x := by
  let _ : NeZero k := ⟨by omega⟩
  exact rulePointMargin_nonneg hk (isNearestCenterRule_nearestCenterAssign c) x
/-- Upper bound `pointMargin hk c x ≤ ‖x - c j‖ - ‖x - c (nearestCenterAssign c x)‖` for `j ≠ ℓ`.
-/
lemma pointMargin_le [NeZero k] (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {j : Fin k} (hj : j ≠ nearestCenterAssign c x) :
    pointMargin hk c x ≤ ‖x - c j‖ - ‖x - c (nearestCenterAssign c x)‖ :=
  rulePointMargin_le hk c (nearestCenterAssign c) x hj

/-- Minimum margin $\gamma_{\min} = \min_{1 \le i \le n} \gamma_i$ across a nonempty configuration
`X` (`1 ≤ n`) under canonical `nearestCenterAssign`. -/
noncomputable def minMargin (hk : 2 ≤ k) (hn : 1 ≤ n) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) : ℝ :=
  let _ : NeZero k := ⟨by omega⟩
  ruleMinMargin hk hn c (nearestCenterAssign c) X
/-- Defining equation for `minMargin`. -/
lemma minMargin_def (hk : 2 ≤ k) (hn : 1 ≤ n) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) :
    minMargin hk hn c X =
      have : NeZero n := ⟨by omega⟩
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ pointMargin hk c (X i) := by rfl
/-- `ruleMinMargin` specialized to `nearestCenterAssign c` equals `minMargin`. -/
@[simp]
lemma ruleMinMargin_nearestCenterAssign [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n) :
    ruleMinMargin hk hn c (nearestCenterAssign c) X = minMargin hk hn c X := by rfl
/-- Nonnegativity of `minMargin`. -/
lemma minMargin_nonneg (hk : 2 ≤ k) (hn : 1 ≤ n) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) : 0 ≤ minMargin hk hn c X := by
  let _ : NeZero k := ⟨by omega⟩
  exact ruleMinMargin_nonneg hk hn (isNearestCenterRule_nearestCenterAssign c) X
/-- Each point margin dominates `minMargin`. -/
lemma minMargin_le_pointMargin (hk : 2 ≤ k) (hn : 1 ≤ n) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) (i : Fin n) : minMargin hk hn c X ≤ pointMargin hk c (X i) := by
  let _ : NeZero k := ⟨by omega⟩
  exact ruleMinMargin_le_rulePointMargin hk hn c (nearestCenterAssign c) X i

/-! ### Boundary-Margin Criterion, Global No-Switch, and Structural Bounds -/

/-- Pointwise boundary-margin criterion for any deterministic nearest-center rule: if `‖x - x'‖ ≤ ε`
and `ε < rulePointMargin hk c assign x / 2`, then `assign x' = assign x`. -/
theorem assign_eq_of_norm_sub_lt_half_rulePointMargin (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) {x x' : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hx : ‖x - x'‖ ≤ ε) (hε : ε < rulePointMargin hk c assign x / 2) : assign x' = assign x := by
  set l := assign x
  refine assign_eq_of_strict hassign fun j hjl ↦ ?_
  have h1 : ‖x - c j‖ ≤ ‖x' - c j‖ + ε := by
    calc ‖x - c j‖ = ‖(x - x') + (x' - c j)‖ := by congr 1; abel
      _ ≤ ‖x - x'‖ + ‖x' - c j‖ := norm_add_le _ _
      _ ≤ ‖x' - c j‖ + ε := by linarith
  have h2 : ‖x' - c l‖ ≤ ‖x - c l‖ + ε := by
    calc ‖x' - c l‖ = ‖(x' - x) + (x - c l)‖ := by congr 1; abel
      _ ≤ ‖x' - x‖ + ‖x - c l‖ := norm_add_le _ _
      _ = ‖x - x'‖ + ‖x - c l‖ := by rw [norm_sub_rev]
      _ ≤ ‖x - c l‖ + ε := by linarith
  linarith [rulePointMargin_le hk c assign x hjl]

/-- Configuration boundary-margin criterion for any deterministic nearest-center rule. -/
theorem assign_apply_eq_of_lt_half_rulePointMargin (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) {X X' : PointConfig d n} {ε : ℝ}
    (hX : ‖X - X'‖ ≤ ε) {i : Fin n} (hε : ε < rulePointMargin hk c assign (X i) / 2) :
    assign (X' i) = assign (X i) :=
  assign_eq_of_norm_sub_lt_half_rulePointMargin hk hassign
    ((norm_apply_sub_le X X' i).trans hX) hε

/-- Pointwise boundary-margin criterion for canonical `nearestCenterAssign`: if `‖x - x'‖ ≤ ε` and
`ε < pointMargin hk c x / 2`, then `nearestCenterAssign c x' = nearestCenterAssign c x`. -/
theorem nearestCenterAssign_eq_of_norm_sub_lt_half_margin [NeZero k] (hk : 2 ≤ k)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) {x x' : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hx : ‖x - x'‖ ≤ ε) (hε : ε < pointMargin hk c x / 2) :
    nearestCenterAssign c x' = nearestCenterAssign c x :=
  assign_eq_of_norm_sub_lt_half_rulePointMargin hk (isNearestCenterRule_nearestCenterAssign c) hx hε

/-- Configuration boundary-margin criterion for canonical `nearestCenterAssign`. -/
theorem nearestCenterAssign_apply_eq_of_lt_half_pointMargin [NeZero k] (hk : 2 ≤ k)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) {X X' : PointConfig d n} {ε : ℝ}
    (hX : ‖X - X'‖ ≤ ε) {i : Fin n} (hε : ε < pointMargin hk c (X i) / 2) :
    nearestCenterAssign c (X' i) = nearestCenterAssign c (X i) :=
  assign_apply_eq_of_lt_half_rulePointMargin hk (isNearestCenterRule_nearestCenterAssign c) hX hε

/-- Global no-switch condition on assignments for any deterministic nearest-center rule. -/
theorem no_switch_of_lt_half_ruleMinMargin (hk : 2 ≤ k) (hn : 1 ≤ n)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) {X X' : PointConfig d n} {ε : ℝ}
    (hX : ‖X - X'‖ ≤ ε) (hε : ε < ruleMinMargin hk hn c assign X / 2) (i : Fin n) :
    assign (X' i) = assign (X i) :=
  assign_apply_eq_of_lt_half_rulePointMargin hk hassign hX
    (by linarith [ruleMinMargin_le_rulePointMargin hk hn c assign X i])

/-- Global no-switch condition on assignments for canonical `nearestCenterAssign`. -/
theorem nearestCenter_no_switch_of_lt_half_minMargin [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) {X X' : PointConfig d n} {ε : ℝ}
    (hX : ‖X - X'‖ ≤ ε) (hε : ε < minMargin hk hn c X / 2) (i : Fin n) :
    nearestCenterAssign c (X' i) = nearestCenterAssign c (X i) :=
  no_switch_of_lt_half_ruleMinMargin hk hn (isNearestCenterRule_nearestCenterAssign c) hX hε i

/-- Global no-switch condition on partitions for any deterministic nearest-center rule. -/
theorem rulePartition_eq_of_lt_half_ruleMinMargin (hk : 2 ≤ k) (hn : 1 ≤ n)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) {X X' : PointConfig d n} {ε : ℝ}
    (hX : ‖X - X'‖ ≤ ε) (hε : ε < ruleMinMargin hk hn c assign X / 2) :
    rulePartition assign X' = rulePartition assign X :=
  partitionOfAssign_congr fun i ↦ no_switch_of_lt_half_ruleMinMargin hk hn hassign hX hε i

/-- Global no-switch condition on partitions for canonical `nearestCenterAssign`. -/
theorem nearestCenterPartition_eq_of_lt_half_minMargin [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) {X X' : PointConfig d n} {ε : ℝ}
    (hX : ‖X - X'‖ ≤ ε) (hε : ε < minMargin hk hn c X / 2) :
    nearestCenterPartition c X' = nearestCenterPartition c X :=
  rulePartition_eq_of_lt_half_ruleMinMargin hk hn (isNearestCenterRule_nearestCenterAssign c) hX hε

/-- Below the half-minimum-margin threshold, `partitionDist` vanishes under `rulePartition`. -/
theorem partitionDist_rulePartition_eq_zero_of_lt (hk : 2 ≤ k) (hn : 1 ≤ n)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) {X X' : PointConfig d n} {ε : ℝ}
    (hX : ‖X - X'‖ ≤ ε) (hε : ε < ruleMinMargin hk hn c assign X / 2) :
    partitionDist (rulePartition assign X) (rulePartition assign X') = 0 := by
  rw [rulePartition_eq_of_lt_half_ruleMinMargin hk hn hassign hX hε, partitionDist_self]

/-- Below the half-minimum-margin threshold, `partitionDist` vanishes under
`nearestCenterPartition`. -/
theorem partitionDist_nearestCenterPartition_eq_zero_of_lt [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) {X X' : PointConfig d n} {ε : ℝ}
    (hX : ‖X - X'‖ ≤ ε) (hε : ε < minMargin hk hn c X / 2) :
    partitionDist (nearestCenterPartition c X) (nearestCenterPartition c X') = 0 :=
  partitionDist_rulePartition_eq_zero_of_lt hk hn (isNearestCenterRule_nearestCenterAssign c) hX hε

/-- Boundary localization of assignment switches for any deterministic nearest-center rule: if
`‖X - X'‖ ≤ ε` and `assign (X' i) ≠ assign (X i)`, then `rulePointMargin hk c assign (X i) ≤ 2 * ε`.
-/
theorem rulePointMargin_le_two_mul_of_assign_ne (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) {X X' : PointConfig d n} {ε : ℝ}
    (hX : ‖X - X'‖ ≤ ε) {i : Fin n} (hchg : assign (X' i) ≠ assign (X i)) :
    rulePointMargin hk c assign (X i) ≤ 2 * ε := by
  by_contra hgt; push Not at hgt
  exact hchg (assign_apply_eq_of_lt_half_rulePointMargin hk hassign hX (by linarith))

/-- Boundary localization of assignment switches for canonical `nearestCenterAssign`. -/
theorem pointMargin_le_two_mul_of_assign_ne [NeZero k] (hk : 2 ≤ k)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) {X X' : PointConfig d n} {ε : ℝ} (hX : ‖X - X'‖ ≤ ε)
    {i : Fin n} (hchg : nearestCenterAssign c (X' i) ≠ nearestCenterAssign c (X i)) :
    pointMargin hk c (X i) ≤ 2 * ε :=
  rulePointMargin_le_two_mul_of_assign_ne hk (isNearestCenterRule_nearestCenterAssign c) hX hchg

/-- Stability radius lower bound $r(X, A) \ge \gamma_{\min} / 2$ for any deterministic
nearest-center rule (`1 ≤ n`, `2 ≤ k`). -/
theorem half_ruleMinMargin_le_stabilityRadius (hk : 2 ≤ k) (hn : 1 ≤ n)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) (X : PointConfig d n) :
    ENNReal.ofReal (ruleMinMargin hk hn c assign X / 2) ≤
      stabilityRadius (rulePartition assign) X :=
  le_stabilityRadius_of_forall_lt fun _ _ hε _ hX ↦
    rulePartition_eq_of_lt_half_ruleMinMargin hk hn hassign hX hε

/-- Stability radius lower bound $r(X, A) \ge \gamma_{\min} / 2$ for canonical
`nearestCenterPartition` (`1 ≤ n`, `2 ≤ k`). -/
theorem half_minMargin_le_stabilityRadius [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n) :
    ENNReal.ofReal (minMargin hk hn c X / 2) ≤ stabilityRadius (nearestCenterPartition c) X :=
  half_ruleMinMargin_le_stabilityRadius hk hn (isNearestCenterRule_nearestCenterAssign c) X

/-- For `2 ≤ k`, `2 ≤ n`, and injective centers `c`, `stabilityRadius (rulePartition assign) X` is
finite (`≠ ⊤`). -/
theorem stabilityRadius_rulePartition_ne_top (hk : 2 ≤ k) (hn : 2 ≤ n)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hc : Function.Injective c) (hassign : IsNearestCenterRule c assign) (X : PointConfig d n) :
    stabilityRadius (rulePartition assign) X ≠ ⊤ := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  have hidx_ne : idx0 ≠ idx1 := by simp [idx0, idx1]
  have hc_ne : c0 ≠ c1 := by simp [c0, c1]
  let X_same : PointConfig d n := fun _ ↦ c c0
  let X_diff : PointConfig d n := fun i ↦ if i = idx1 then c c1 else c c0
  have h_at_center : ∀ l : Fin k, assign (c l) = l := fun l ↦
    assign_eq_of_strict hassign fun j hj ↦ by
      simp only [sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
      exact fun h ↦ hj (hc h.symm)
  have hpart_ne : rulePartition assign X_same ≠ rulePartition assign X_diff := by
    intro heq
    have h1 : (rulePartition assign X_same).part idx0 =
        (rulePartition assign X_same).part idx1 := by rw [rulePartition_part_eq_iff]
    have h2 : (rulePartition assign X_diff).part idx0 =
        (rulePartition assign X_diff).part idx1 :=
      (congr_arg (fun P : IndexPartition n ↦ P.part idx0 = P.part idx1) heq).mp h1
    rw [rulePartition_part_eq_iff] at h2
    simp only [X_diff, hidx_ne, ↓reduceIte, h_at_center] at h2
    exact hc_ne h2
  intro htop
  have hlt1 : (‖X - X_same‖₊ : ENNReal) < stabilityRadius (rulePartition assign) X := by
    rw [htop]; exact ENNReal.coe_lt_top
  have hlt2 : (‖X - X_diff‖₊ : ENNReal) < stabilityRadius (rulePartition assign) X := by
    rw [htop]; exact ENNReal.coe_lt_top
  exact hpart_ne ((eq_of_enorm_sub_lt_stabilityRadius hlt1).trans
    (eq_of_enorm_sub_lt_stabilityRadius hlt2).symm)

/-- For `2 ≤ k`, `2 ≤ n`, and injective centers `c`, `stabilityRadius (nearestCenterPartition c) X`
is finite (`≠ ⊤`). -/
theorem stabilityRadius_nearestCenterPartition_ne_top [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} (hc : Function.Injective c) (X : PointConfig d n) :
    stabilityRadius (nearestCenterPartition c) X ≠ ⊤ :=
  stabilityRadius_rulePartition_ne_top hk hn hc (isNearestCenterRule_nearestCenterAssign c) X

/-- Partition distance upper bound $\min(1, 2m / (n - 1))$ when at most `m` indices switch their
assigned center under `assign` (`2 ≤ n`). -/
theorem partitionDist_rulePartition_le_min (hn : 2 ≤ n)
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) (X X' : PointConfig d n) {m : ℝ}
    (hm : ((switchedIndexSet (fun i ↦ assign (X i)) (fun i ↦ assign (X' i))).card : ℝ) ≤ m) :
    partitionDist (rulePartition assign X) (rulePartition assign X') ≤
      min 1 (2 * m / ((n : ℝ) - 1)) :=
  partitionDist_partitionOfAssign_le_min hn _ _ hm

/-- Partition distance upper bound $\min(1, 2m / (n - 1))$ when at most `m` indices switch their
assigned center under `nearestCenterAssign c` (`2 ≤ n`). -/
theorem partitionDist_nearestCenterPartition_le_min [NeZero k] (hn : 2 ≤ n)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (X X' : PointConfig d n) {m : ℝ}
    (hm : ((switchedIndexSet (fun i ↦ nearestCenterAssign c (X i))
      (fun i ↦ nearestCenterAssign c (X' i))).card : ℝ) ≤ m) :
    partitionDist (nearestCenterPartition c X) (nearestCenterPartition c X') ≤
      min 1 (2 * m / ((n : ℝ) - 1)) :=
  partitionDist_rulePartition_le_min hn (nearestCenterAssign c) X X' hm

/-! ### Two-Cluster Specialization -/

/-- Nearest-center assignment for two fixed centers `c₁, c₂ ∈ EuclideanSpace ℝ (Fin d)`: assigns
`0` if `‖x - c₁‖ ≤ ‖x - c₂‖` (tie-breaking in favor of `c₁`) and `1` otherwise. -/
noncomputable def twoCenterAssign (c₁ c₂ x : EuclideanSpace ℝ (Fin d)) : Fin 2 :=
  if ‖x - c₁‖ ≤ ‖x - c₂‖ then 0 else 1
/-- Defining equation for `twoCenterAssign`. -/
lemma twoCenterAssign_def (c₁ c₂ x : EuclideanSpace ℝ (Fin d)) :
    twoCenterAssign c₁ c₂ x = if ‖x - c₁‖ ≤ ‖x - c₂‖ then 0 else 1 := by rfl

/-- `twoCenterAssign c₁ c₂` agrees identically with `nearestCenterAssign ![c₁, c₂]`. -/
theorem twoCenterAssign_eq_nearestCenterAssign (c₁ c₂ x : EuclideanSpace ℝ (Fin d)) :
    twoCenterAssign c₁ c₂ x = nearestCenterAssign ![c₁, c₂] x := by
  rw [twoCenterAssign_def]
  split_ifs with hle
  · symm
    rw [nearestCenterAssign_eq_iff]
    refine ⟨fun j ↦ ?_, fun j hj ↦ by fin_cases j <;> simp at hj⟩
    fin_cases j
    · exact le_rfl
    · simpa using hle
  · push Not at hle
    symm
    refine nearestCenterAssign_eq_of_strict ![c₁, c₂] fun j hj ↦ ?_
    fin_cases j
    · simpa using hle
    · exact absurd rfl hj

/-- `twoCenterAssign c₁ c₂` satisfies `IsNearestCenterRule ![c₁, c₂]`. -/
lemma isNearestCenterRule_twoCenterAssign (c₁ c₂ : EuclideanSpace ℝ (Fin d)) :
    IsNearestCenterRule ![c₁, c₂] (twoCenterAssign c₁ c₂) := by
  rw [show twoCenterAssign c₁ c₂ = nearestCenterAssign ![c₁, c₂] from
    funext (twoCenterAssign_eq_nearestCenterAssign c₁ c₂)]
  exact isNearestCenterRule_nearestCenterAssign ![c₁, c₂]

/-- Partition of `Fin n` induced by `twoCenterAssign c₁ c₂`. -/
noncomputable def twoCenterPartition (c₁ c₂ : EuclideanSpace ℝ (Fin d)) (X : PointConfig d n) :
    IndexPartition n :=
  partitionOfAssign fun i ↦ twoCenterAssign c₁ c₂ (X i)
/-- Defining equation for `twoCenterPartition`. -/
lemma twoCenterPartition_def (c₁ c₂ : EuclideanSpace ℝ (Fin d)) (X : PointConfig d n) :
    twoCenterPartition c₁ c₂ X = partitionOfAssign fun i ↦ twoCenterAssign c₁ c₂ (X i) := by rfl
/-- Co-membership characterization for `twoCenterPartition c₁ c₂ X`. -/
@[simp]
lemma twoCenterPartition_part_eq_iff (c₁ c₂ : EuclideanSpace ℝ (Fin d)) (X : PointConfig d n)
    (i j : Fin n) :
    (twoCenterPartition c₁ c₂ X).part i = (twoCenterPartition c₁ c₂ X).part j ↔
      twoCenterAssign c₁ c₂ (X i) = twoCenterAssign c₁ c₂ (X j) := by simp [twoCenterPartition]
/-- `twoCenterPartition c₁ c₂` agrees with `nearestCenterPartition ![c₁, c₂]`. -/
lemma twoCenterPartition_eq_nearestCenterPartition (c₁ c₂ : EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) : twoCenterPartition c₁ c₂ X = nearestCenterPartition ![c₁, c₂] X :=
  partitionOfAssign_congr fun i ↦ twoCenterAssign_eq_nearestCenterAssign c₁ c₂ (X i)

/-- Two-center margin $\gamma(x) = \left|\|x - c_1\| - \|x - c_2\|\right|$. -/
noncomputable def twoCenterMargin (c₁ c₂ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |‖x - c₁‖ - ‖x - c₂‖|
/-- Defining equation for `twoCenterMargin`. -/
lemma twoCenterMargin_def (c₁ c₂ x : EuclideanSpace ℝ (Fin d)) :
    twoCenterMargin c₁ c₂ x = |‖x - c₁‖ - ‖x - c₂‖| := by rfl

private lemma inf'_eq_of_eq_singleton {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ)
    {a : α} (h : s = {a}) : s.inf' hs f = f a := by subst h; simp

/-- `twoCenterMargin c₁ c₂` equals `pointMargin` for `![c₁, c₂]`. -/
theorem twoCenterMargin_eq_pointMargin (c₁ c₂ x : EuclideanSpace ℝ (Fin d)) :
    twoCenterMargin c₁ c₂ x = pointMargin (by omega : 2 ≤ 2) ![c₁, c₂] x := by
  have hass : nearestCenterAssign ![c₁, c₂] x = twoCenterAssign c₁ c₂ x :=
    (twoCenterAssign_eq_nearestCenterAssign c₁ c₂ x).symm
  rw [twoCenterMargin_def, pointMargin_def]
  rw [twoCenterAssign_def] at hass
  split_ifs at hass with hle
  · rw [inf'_eq_of_eq_singleton _ _ (a := 1) (by rw [hass]; decide)]
    simp [hass, abs_of_nonpos (sub_nonpos.mpr hle)]
  · push Not at hle
    rw [inf'_eq_of_eq_singleton _ _ (a := 0) (by rw [hass]; decide)]
    simp [hass, abs_of_pos (sub_pos.mpr hle)]

/-- Two-center minimum margin $\gamma_{\min} = \min_{1 \le i \le n} \gamma_i$ for `1 ≤ n`. -/
noncomputable def twoCenterMinMargin (hn : 1 ≤ n) (c₁ c₂ : EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) : ℝ :=
  have : NeZero n := ⟨by omega⟩
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ twoCenterMargin c₁ c₂ (X i)
/-- Defining equation for `twoCenterMinMargin`. -/
lemma twoCenterMinMargin_def (hn : 1 ≤ n) (c₁ c₂ : EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) :
    twoCenterMinMargin hn c₁ c₂ X =
      have : NeZero n := ⟨by omega⟩
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ twoCenterMargin c₁ c₂ (X i) := by rfl
/-- `twoCenterMinMargin` equals `minMargin` for `![c₁, c₂]`. -/
lemma twoCenterMinMargin_eq_minMargin (hn : 1 ≤ n) (c₁ c₂ : EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) :
    twoCenterMinMargin hn c₁ c₂ X = minMargin (by omega : 2 ≤ 2) hn ![c₁, c₂] X := by
  have : NeZero n := ⟨by omega⟩
  simp only [twoCenterMinMargin_def, minMargin_def, twoCenterMargin_eq_pointMargin]

/-- Two-cluster deterministic stability on assignments: if `‖X - X'‖ ≤ ε` and `ε < γ_min / 2`, then
no point changes its assigned center. -/
theorem twoCenter_no_switch_of_lt_half_minMargin (hn : 1 ≤ n) (c₁ c₂ : EuclideanSpace ℝ (Fin d))
    {X X' : PointConfig d n} {ε : ℝ} (hX : ‖X - X'‖ ≤ ε)
    (hε : ε < twoCenterMinMargin hn c₁ c₂ X / 2) (i : Fin n) :
    twoCenterAssign c₁ c₂ (X' i) = twoCenterAssign c₁ c₂ (X i) := by
  rw [twoCenterAssign_eq_nearestCenterAssign, twoCenterAssign_eq_nearestCenterAssign]
  rw [twoCenterMinMargin_eq_minMargin] at hε
  exact nearestCenter_no_switch_of_lt_half_minMargin (by omega : 2 ≤ 2) hn ![c₁, c₂] hX hε i

/-- Two-cluster deterministic stability on partitions: if `‖X - X'‖ ≤ ε` and `ε < γ_min / 2`, then
`twoCenterPartition c₁ c₂ X' = twoCenterPartition c₁ c₂ X`. -/
theorem twoCenterPartition_eq_of_lt_half_minMargin (hn : 1 ≤ n) (c₁ c₂ : EuclideanSpace ℝ (Fin d))
    {X X' : PointConfig d n} {ε : ℝ} (hX : ‖X - X'‖ ≤ ε)
    (hε : ε < twoCenterMinMargin hn c₁ c₂ X / 2) :
    twoCenterPartition c₁ c₂ X' = twoCenterPartition c₁ c₂ X :=
  partitionOfAssign_congr fun i ↦ twoCenter_no_switch_of_lt_half_minMargin hn c₁ c₂ hX hε i

/-! ### Concrete Intended-Domain Three-Center Non-Vacuity Witness -/

private noncomputable def pt2x (t : ℝ) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 t

private lemma norm_pt2x_sub (a b : ℝ) : ‖pt2x a - pt2x b‖ = |a - b| := by
  have hsub : pt2x a - pt2x b = EuclideanSpace.single (0 : Fin 2) (a - b) := by
    ext i; simp [pt2x]; split_ifs <;> ring
  rw [hsub, PiLp.norm_single, Real.norm_eq_abs]

/-- Intended-domain joint non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` with `k = 3` distinct
centers and `n = 3` points: there exist injective centers `c`, distinct configurations `X ≠ X'`, and
`ε > 0` jointly satisfying `0 < minMargin`, `‖X - X'‖ ≤ ε < minMargin / 2`, and
`nearestCenterPartition c X' = nearestCenterPartition c X`. -/
theorem exists_intended_three_center_strict_margin :
    ∃ (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (X X' : PointConfig 2 3) (ε : ℝ),
      Function.Injective c ∧ X ≠ X' ∧ 0 < ε ∧
        0 < minMargin (by omega : 2 ≤ 3) (by omega : 1 ≤ 3) c X ∧ ‖X - X'‖ ≤ ε ∧
        ε < minMargin (by omega : 2 ≤ 3) (by omega : 1 ≤ 3) c X / 2 ∧
        nearestCenterPartition c X' = nearestCenterPartition c X := by
  let c : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![pt2x (-4), pt2x 0, pt2x 4]
  let X : PointConfig 2 3 := c
  let X' : PointConfig 2 3 := ![pt2x (-3), EuclideanSpace.single 1 1, pt2x 4]
  have hc_inj : Function.Injective c := by
    intro i j hij
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hij
    fin_cases i <;> fin_cases j <;> simp [c, pt2x] at h0 ⊢
    all_goals norm_num at h0
  have hmargin_ge : 4 ≤ minMargin (by omega : 2 ≤ 3) (by omega : 1 ≤ 3) c X := by
    rw [minMargin_def, Finset.le_inf'_iff]
    intro i _
    have hassign_i : nearestCenterAssign c (X i) = i := by
      refine nearestCenterAssign_eq_of_strict c fun j hj ↦ ?_
      fin_cases i <;> fin_cases j <;> simp_all [X, c, norm_pt2x_sub]
      norm_num
    rw [pointMargin_def, Finset.le_inf'_iff]
    intro j hj
    have hji : j ≠ i := by rw [hassign_i] at hj; exact (Finset.mem_erase.mp hj).1
    rw [hassign_i]
    fin_cases i <;> fin_cases j <;> simp_all [X, c, norm_pt2x_sub]
    all_goals norm_num
  have hnorm : ‖X - X'‖ ≤ 1 := by
    rw [norm_sub_le_iff X X' zero_le_one]
    intro i
    fin_cases i
    · change ‖c 0 - X' 0‖ ≤ 1; simp only [c, X', Matrix.cons_val_zero, norm_pt2x_sub]; norm_num
    · change ‖c 1 - X' 1‖ ≤ 1
      have h1 : c 1 - X' 1 = EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) := by
        ext r; fin_cases r <;> simp [c, X', pt2x]
      rw [h1, PiLp.norm_single]; norm_num
    · change ‖c 2 - X' 2‖ ≤ 1; simp [c, X']
  have hne : X ≠ X' := by
    intro heq
    have h0 := congr_arg (fun Y : PointConfig 2 3 ↦ (Y 0).ofLp 0) heq
    simp [X, c, X', pt2x] at h0
  have hlt : (1 : ℝ) < minMargin (by omega : 2 ≤ 3) (by omega : 1 ≤ 3) c X / 2 := by linarith
  exact ⟨c, X, X', 1, hc_inj, hne, zero_lt_one, by linarith, hnorm, hlt,
    nearestCenterPartition_eq_of_lt_half_minMargin (by omega : 2 ≤ 3) (by omega : 1 ≤ 3)
      c hnorm hlt⟩

end Papers.arxiv_2604_15578
