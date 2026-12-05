module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oguzhan Baser, Mirac Sozen, Kaan Kale,
   Sandeep Chinchali, Sriram Vishwanath, "RoboShape: Information-Theoretic Point Cloud
   Representations for Privacy-Aware Robot Perception", arXiv:2608.21380 (v1),
   https://arxiv.org/abs/2608.21380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.InformationTheory.KullbackLeibler.Variational
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

/-!
# Core Definitions for RoboShape Point Cloud Voxelization, Neural Projection, and DV Estimation

This module develops the core geometric, architectural, variational, and information-theoretic
definitions for privacy-aware 3D point cloud representation learning on $\mathbb{R}^3$, together
with foundational structural lemmas proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21380.voxelCell`, `Papers.arxiv_2608_21380.activeVoxels`,
  `Papers.arxiv_2608_21380.voxelPoints`: spatial grid quantization of points in
  $\mathbb{R}^3$ at resolution $\delta > 0$, active voxel index sets, and per-voxel constituent
  point fibers, with partition identities (`voxelPoints_nonempty_iff`, `disjoint_voxelPoints`,
  `biUnion_voxelPoints_eq`, `sum_card_voxelPoints_eq_card`) and diameter bounds
  (`abs_coord_sub_lt_of_voxelCell_eq`, `dist_le_sqrt_three_mul_of_voxelCell_eq`).
* `Papers.arxiv_2608_21380.labelFreq`, `Papers.arxiv_2608_21380.IsMajorityVoxelLabel`:
  constituent-point semantic label frequencies and majority-vote voxel label assignment, with
  existence on finite nonempty label alphabets (`exists_isMajorityVoxelLabel`) and uniqueness on
  semantically pure or strict-majority voxels (`isMajorityVoxelLabel_iff_of_const`,
  `isMajorityVoxelLabel_iff_of_strict_majority`).
* `Papers.arxiv_2608_21380.sonataDim`, `Papers.arxiv_2608_21380.roboShapeDim`,
  `Papers.arxiv_2608_21380.reluVec`, `Papers.arxiv_2608_21380.AffineLayer`,
  `Papers.arxiv_2608_21380.FeedforwardProj`, `Papers.arxiv_2608_21380.DVCriticNet`:
  concrete Euclidean MLP projection head $\phi_\Theta : \mathbb{R}^{512} \to \mathbb{R}^{64}$
  ($172{,}480$ parameters, $8\times$ compression) and two-hidden-layer ReLU Donsker--Varadhan
  critic networks $F_{\omega_i}$, including Lipschitz/continuity/measurability regularity and exact
  realizability of arbitrary affine maps (`FeedforwardProj.ofAffine`,
  `FeedforwardProj.eval_ofAffine`).
* `Papers.arxiv_2608_21380.dvObjective`, `Papers.arxiv_2608_21380.dvMIObj`,
  `Papers.arxiv_2608_21380.dvClassBound`, `Papers.arxiv_2608_21380.dvMIClassBound`,
  `Papers.arxiv_2608_21380.empPartFun`, `Papers.arxiv_2608_21380.empLogMeanExp`,
  `Papers.arxiv_2608_21380.empDVEst`: population Donsker--Varadhan variational functionals,
  critic-class lower bounds on relative entropy and mutual information, shift invariance, and
  empirical mini-batch log-mean-exp estimators.
* `Papers.arxiv_2608_21380.roboShapeObjective`,
  `Papers.arxiv_2608_21380.utilityPrivacyObjective`: extended-real (`EReal`-valued)
  multi-objective rate-utility-privacy mutual information functional
  $\gamma\,I(\phi(X); X) + \lambda\,I(\phi(X); L) - \mu\,I(\phi(X); S)$ and its $\gamma = 0$
  specialization (`roboShapeObjective_zero_rate`), together with finite-mutual-information real
  coercion bridges (`roboShapeObjective_eq_coe_of_ne_top`,
  `utilityPrivacyObjective_eq_coe_of_ne_top`) and the $-\infty$ infinite-leakage penalty identity
  (`utilityPrivacyObjective_eq_bot_of_privacy_top`).

## Source correspondence

*  and  in
  `example.tex`: 3D point cloud voxelization (`voxelCell`,
  `activeVoxels`, `voxelPoints`) and $512 \to 64$ embedding dimensions (`sonataDim`,
  `roboShapeDim`, `compressionRatio_eq`, `compressionSavings_eq`).
*  in `example.tex`: per-voxel semantic
  label aggregation via majority voting (`labelFreq`, `IsMajorityVoxelLabel`,
  `exists_isMajorityVoxelLabel`, `isMajorityVoxelLabel_iff_of_const`,
  `isMajorityVoxelLabel_iff_of_strict_majority`).
*  and  in
  `example.tex`: trainable feedforward ReLU projection network
  $\phi_\Theta$ (`AffineLayer`, `FeedforwardProj`, `roboShape_paramCount_eq`,
  `FeedforwardProj.ofAffine`) and two-hidden-layer DV critic networks (`DVCriticNet`,
  `rateCriticInputDim_eq`, `labelCriticInputDim_eq`).
*  and  in `example.tex`:
  Donsker--Varadhan variational objectives, critic-class suprema, and empirical mini-batch
  estimators (`dvObjective`, `dvMIObj`, `dvClassBound`, `dvMIClassBound`, `empPartFun`,
  `empLogMeanExp`, `empDVEst`).
*  in `example.tex`: multi-objective mutual
  information shaping functional (`roboShapeObjective`, `utilityPrivacyObjective`,
  `roboShapeObjective_zero_rate`, `roboShapeObjective_eq_coe_of_ne_top`,
  `utilityPrivacyObjective_eq_coe_of_ne_top`, `utilityPrivacyObjective_eq_bot_of_privacy_top`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2608_21380

/-! ### 1. 3D Point Cloud Voxelization and Majority-Vote Semantic Aggregation -/

section Voxelization

/-- Integer grid cell coordinates in $\mathbb{Z}^3$ assigned to a 3D point $p \in \mathbb{R}^3$ at
spatial voxel edge length $\delta$, obtained by taking the coordinatewise floor
$\lfloor p_i / \delta \rfloor$. -/
noncomputable def voxelCell (δ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℤ :=
  fun i ↦ ⌊p.ofLp i / δ⌋

/-- Definitional unfolding of `voxelCell` as the coordinatewise floor map
`fun i ↦ ⌊p.ofLp i / δ⌋`. -/
theorem voxelCell_def (δ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    voxelCell δ p = fun i ↦ ⌊p.ofLp i / δ⌋ :=
  (rfl)

/-- Evaluation of `voxelCell δ p` at spatial axis `i : Fin 3`. -/
@[simp, grind =]
theorem voxelCell_apply (δ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    voxelCell δ p i = ⌊p.ofLp i / δ⌋ :=
  (rfl)

/-- The finite set of active integer voxel coordinates occupied by a finite 3D point cloud
$P \subset \mathbb{R}^3$ at spatial resolution $\delta$. -/
noncomputable def activeVoxels (δ : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    Finset (Fin 3 → ℤ) :=
  P.image (voxelCell δ)

/-- Definitional unfolding of `activeVoxels` as `P.image (voxelCell δ)`. -/
theorem activeVoxels_def (δ : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    activeVoxels δ P = P.image (voxelCell δ) :=
  (rfl)

/-- A grid coordinate $v \in \mathbb{Z}^3$ belongs to `activeVoxels δ P` if and only if some point
of $P$ maps to $v$ under `voxelCell δ`. -/
@[simp, grind =]
theorem mem_activeVoxels_iff {δ : ℝ} {P : Finset (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 3 → ℤ} :
    v ∈ activeVoxels δ P ↔ ∃ p ∈ P, voxelCell δ p = v :=
  Finset.mem_image

/-- The constituent subset of points in $P$ falling inside the integer voxel cell
$v \in \mathbb{Z}^3$ at resolution $\delta$. -/
noncomputable def voxelPoints (δ : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (v : Fin 3 → ℤ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  P.filter fun p ↦ voxelCell δ p = v

/-- Definitional unfolding of `voxelPoints` as `P.filter fun p ↦ voxelCell δ p = v`. -/
theorem voxelPoints_def (δ : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (v : Fin 3 → ℤ) :
    voxelPoints δ P v = P.filter fun p ↦ voxelCell δ p = v :=
  (rfl)

/-- A point $p$ belongs to `voxelPoints δ P v` if and only if $p \in P$ and `voxelCell δ p = v`. -/
@[simp, grind =]
theorem mem_voxelPoints_iff {δ : ℝ} {P : Finset (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 3 → ℤ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ voxelPoints δ P v ↔ p ∈ P ∧ voxelCell δ p = v :=
  Finset.mem_filter

/-- The constituent fiber `voxelPoints δ P v` is nonempty if and only if $v$ is an active voxel of
$P$. -/
theorem voxelPoints_nonempty_iff {δ : ℝ} {P : Finset (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 3 → ℤ} :
    (voxelPoints δ P v).Nonempty ↔ v ∈ activeVoxels δ P := by
  simp [Finset.Nonempty]

/-- Distinct voxel cells have disjoint constituent point sets. -/
theorem disjoint_voxelPoints {δ : ℝ} {P : Finset (EuclideanSpace ℝ (Fin 3))}
    {v₁ v₂ : Fin 3 → ℤ} (hne : v₁ ≠ v₂) :
    Disjoint (voxelPoints δ P v₁) (voxelPoints δ P v₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_voxelPoints_iff] at hp₁ hp₂
  exact hne (hp₁.2.symm.trans hp₂.2)

/-- The active voxel fibers partition the finite point cloud $P$: their union over
`activeVoxels δ P` recovers $P$. -/
theorem biUnion_voxelPoints_eq [DecidableEq (EuclideanSpace ℝ (Fin 3))] (δ : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    (activeVoxels δ P).biUnion (voxelPoints δ P) = P := by
  ext p
  simp only [Finset.mem_biUnion, mem_activeVoxels_iff, mem_voxelPoints_iff]
  exact ⟨fun ⟨_, _, ⟨hp, rfl⟩⟩ ↦ hp, fun hp ↦ ⟨voxelCell δ p, ⟨p, hp, rfl⟩, hp, rfl⟩⟩

/-- The cardinalities of the constituent point sets across all active voxels sum to the total number
of points in $P$. -/
theorem sum_card_voxelPoints_eq_card (δ : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    ∑ v ∈ activeVoxels δ P, (voxelPoints δ P v).card = P.card := by
  classical
  rw [← Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦ disjoint_voxelPoints hne),
    biUnion_voxelPoints_eq]

/-- Any two 3D points lying in the same voxel cell of positive edge length $\delta > 0$ differ by
strictly less than $\delta$ in every coordinate. -/
theorem abs_coord_sub_lt_of_voxelCell_eq {δ : ℝ} {p q : EuclideanSpace ℝ (Fin 3)}
    (hδ : 0 < δ) (hv : voxelCell δ p = voxelCell δ q) (i : Fin 3) :
    |p.ofLp i - q.ofLp i| < δ := by
  have hvi : ⌊p.ofLp i / δ⌋ = ⌊q.ofLp i / δ⌋ := by
    simpa [voxelCell_apply] using congrFun hv i
  have hp_le : (⌊p.ofLp i / δ⌋ : ℝ) ≤ p.ofLp i / δ := Int.floor_le _
  have hp_lt : p.ofLp i / δ < (⌊p.ofLp i / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hq_le : (⌊p.ofLp i / δ⌋ : ℝ) ≤ q.ofLp i / δ := hvi ▸ Int.floor_le _
  have hq_lt : q.ofLp i / δ < (⌊p.ofLp i / δ⌋ : ℝ) + 1 := hvi ▸ Int.lt_floor_add_one _
  have hdiv_lt : |(p.ofLp i - q.ofLp i) / δ| < 1 := by
    rw [sub_div, abs_lt]
    exact ⟨by linarith, by linarith⟩
  rw [abs_div, abs_of_pos hδ, div_lt_one hδ] at hdiv_lt
  exact hdiv_lt

/-- Any two 3D points lying in the same voxel cell of positive edge length $\delta > 0$ have
Euclidean distance at most $\sqrt{3}\,\delta$. -/
theorem dist_le_sqrt_three_mul_of_voxelCell_eq {δ : ℝ} {p q : EuclideanSpace ℝ (Fin 3)}
    (hδ : 0 < δ) (hv : voxelCell δ p = voxelCell δ q) :
    dist p q ≤ √3 * δ := by
  rw [EuclideanSpace.dist_eq]
  have hcoord : ∀ i : Fin 3, dist (p.ofLp i) (q.ofLp i) ^ 2 ≤ δ ^ 2 := fun i ↦ by
    rw [Real.dist_eq]
    have hlt := (abs_coord_sub_lt_of_voxelCell_eq hδ hv i).le
    nlinarith [abs_nonneg (p.ofLp i - q.ofLp i)]
  have hsum : ∑ i : Fin 3, dist (p.ofLp i) (q.ofLp i) ^ 2 ≤ (√3 * δ) ^ 2 := by
    calc ∑ i : Fin 3, dist (p.ofLp i) (q.ofLp i) ^ 2
        ≤ ∑ _i : Fin 3, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 3 * δ ^ 2 := by simp
      _ = (√3 * δ) ^ 2 := by
          rw [mul_pow, sq_sqrt (by positivity)]
  exact (sqrt_le_sqrt hsum).trans_eq (sqrt_sq (by positivity))

/-- Number of constituent elements in a finite set `pts` carrying semantic label `ℓ` under `lab`. -/
noncomputable def labelFreq {α ℒ : Type*} (pts : Finset α) (lab : α → ℒ) (ℓ : ℒ) : ℕ := by
  classical
  exact (pts.filter fun p ↦ lab p = ℓ).card

/-- Unfolding of `labelFreq` as the cardinality of the filtered subset `{p ∈ pts | lab p = ℓ}` for
any decidable equality on `ℒ`. -/
theorem labelFreq_def {α ℒ : Type*} [DecidableEq ℒ] (pts : Finset α) (lab : α → ℒ) (ℓ : ℒ) :
    labelFreq pts lab ℓ = (pts.filter fun p ↦ lab p = ℓ).card := by
  unfold labelFreq
  congr 1
  ext p
  simp

/-- The label frequency on the empty set is zero. -/
@[simp, grind =]
theorem labelFreq_empty {α ℒ : Type*} (lab : α → ℒ) (ℓ : ℒ) :
    labelFreq (∅ : Finset α) lab ℓ = 0 := by
  classical
  simp [labelFreq_def]

/-- No single label frequency can exceed the total number of constituent points in `pts`. -/
theorem labelFreq_le_card {α ℒ : Type*} (pts : Finset α) (lab : α → ℒ) (ℓ : ℒ) :
    labelFreq pts lab ℓ ≤ pts.card := by
  classical
  rw [labelFreq_def]
  exact Finset.card_filter_le _ _

/-- Summing `labelFreq pts lab ℓ` across a finite label alphabet `ℒ` recovers `pts.card`. -/
theorem sum_labelFreq_eq_card {α ℒ : Type*} [Fintype ℒ] (pts : Finset α) (lab : α → ℒ) :
    ∑ ℓ : ℒ, labelFreq pts lab ℓ = pts.card := by
  classical
  simp_rw [labelFreq_def]
  exact Finset.sum_card_fiberwise_eq_card_filter pts Finset.univ lab |>.trans (by simp)

/-- Predicate asserting that `ℓ` achieves the maximum constituent-point frequency in `pts` under
`lab` (majority-vote voxel semantic label). -/
def IsMajorityVoxelLabel {α ℒ : Type*} (pts : Finset α) (lab : α → ℒ) (ℓ : ℒ) : Prop :=
  ∀ ℓ' : ℒ, labelFreq pts lab ℓ' ≤ labelFreq pts lab ℓ

/-- Definitional unfolding of `IsMajorityVoxelLabel`. -/
theorem isMajorityVoxelLabel_def {α ℒ : Type*} (pts : Finset α) (lab : α → ℒ) (ℓ : ℒ) :
    IsMajorityVoxelLabel pts lab ℓ = ∀ ℓ' : ℒ, labelFreq pts lab ℓ' ≤ labelFreq pts lab ℓ :=
  (rfl)

/-- Characterization of `IsMajorityVoxelLabel` via universal dominance of `labelFreq`. -/
@[simp, grind =]
theorem isMajorityVoxelLabel_iff {α ℒ : Type*} {pts : Finset α} {lab : α → ℒ} {ℓ : ℒ} :
    IsMajorityVoxelLabel pts lab ℓ ↔ ∀ ℓ' : ℒ, labelFreq pts lab ℓ' ≤ labelFreq pts lab ℓ :=
  Iff.rfl

/-- Every finite point set `pts` admits at least one majority label over any finite nonempty label
alphabet `ℒ`. -/
theorem exists_isMajorityVoxelLabel {α ℒ : Type*} [Finite ℒ] [Nonempty ℒ]
    (pts : Finset α) (lab : α → ℒ) :
    ∃ ℓ : ℒ, IsMajorityVoxelLabel pts lab ℓ := by
  let _ : Fintype ℒ := Fintype.ofFinite ℒ
  obtain ⟨ℓ, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (labelFreq pts lab) Finset.univ_nonempty
  exact ⟨ℓ, fun ℓ' ↦ hmax ℓ' (Finset.mem_univ ℓ')⟩

/-- On a nonempty semantically pure point set where every constituent point carries label `ℓ₀`,
`ℓ₀` is the unique majority voxel label. -/
theorem isMajorityVoxelLabel_iff_of_const {α ℒ : Type*} {pts : Finset α} {lab : α → ℒ}
    {ℓ₀ ℓ : ℒ} (hpts : pts.Nonempty) (hconst : ∀ p ∈ pts, lab p = ℓ₀) :
    IsMajorityVoxelLabel pts lab ℓ ↔ ℓ = ℓ₀ := by
  classical
  have hfreq₀ : labelFreq pts lab ℓ₀ = pts.card := by
    rw [labelFreq_def, Finset.filter_true_of_mem hconst]
  refine ⟨fun hmaj ↦ ?_, ?_⟩
  · by_contra hne
    have hfreq_zero : labelFreq pts lab ℓ = 0 := by
      rw [labelFreq_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp heq
      exact hne (heq.symm.trans (hconst p hp))
    have hle := hmaj ℓ₀
    rw [hfreq₀, hfreq_zero] at hle
    exact (Nat.not_lt_zero 0 (hpts.card_pos.trans_le hle)).elim
  · intro h
    rw [h]
    intro ℓ'
    rw [hfreq₀]
    exact labelFreq_le_card pts lab ℓ'

/-- Whenever a label `ℓ₀` is carried by strictly more than half of the constituent points in `pts`
(`pts.card < 2 * labelFreq pts lab ℓ₀`), `ℓ₀` is the unique majority voxel label. -/
theorem isMajorityVoxelLabel_iff_of_strict_majority {α ℒ : Type*} {pts : Finset α}
    {lab : α → ℒ} {ℓ₀ ℓ : ℒ} (hmaj₀ : pts.card < 2 * labelFreq pts lab ℓ₀) :
    IsMajorityVoxelLabel pts lab ℓ ↔ ℓ = ℓ₀ := by
  classical
  have hlt_of_ne : ∀ ℓ' : ℒ, ℓ' ≠ ℓ₀ → labelFreq pts lab ℓ' < labelFreq pts lab ℓ₀ := by
    intro ℓ' hne
    have hdisj : Disjoint (pts.filter fun p ↦ lab p = ℓ') (pts.filter fun p ↦ lab p = ℓ₀) := by
      rw [Finset.disjoint_filter]
      intro p _ h₁ h₂
      exact hne (h₁.symm.trans h₂)
    have hsub : (pts.filter fun p ↦ lab p = ℓ') ∪ (pts.filter fun p ↦ lab p = ℓ₀) ⊆ pts :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hadd : labelFreq pts lab ℓ' + labelFreq pts lab ℓ₀ ≤ pts.card := by
      rw [labelFreq_def, labelFreq_def, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    omega
  refine ⟨fun hmaj ↦ ?_, ?_⟩
  · by_contra hne
    exact (hlt_of_ne ℓ hne).not_ge (hmaj ℓ₀)
  · intro heq
    rw [heq]
    intro ℓ'
    by_cases h : ℓ' = ℓ₀
    · rw [h]
    · exact (hlt_of_ne ℓ' h).le

end Voxelization

/-! ### 2. Feedforward ReLU Projection Network and DV Critic Networks -/

section Architecture

/-- Per-voxel feature embedding dimension $d = 512$ produced by the frozen 3D backbone encoder. -/
def sonataDim : ℕ := 512

/-- Definitional value of `sonataDim`. -/
theorem sonataDim_def : sonataDim = 512 := (rfl)

/-- Compressed per-voxel representation dimension $d' = 64$ produced by the trainable projection
head. -/
def roboShapeDim : ℕ := 64

/-- Definitional value of `roboShapeDim`. -/
theorem roboShapeDim_def : roboShapeDim = 64 := (rfl)

/-- The dimensional compression ratio $d / d'$ from $512$ to $64$ coordinates equals $8$. -/
theorem compressionRatio_eq : sonataDim / roboShapeDim = 8 := (rfl)

/-- Projecting per-voxel embeddings from `sonataDim` ($512$) to `roboShapeDim` ($64$) reduces
embedding size by a fraction $1 - 64 / 512 = 7 / 8$ ($87.5\%$). -/
theorem compressionSavings_eq : 1 - (roboShapeDim : ℝ) / (sonataDim : ℝ) = 7 / 8 := by
  rw [sonataDim_def, roboShapeDim_def]
  norm_num

/-- Coordinatewise rectified linear unit (ReLU) activation on `EuclideanSpace ℝ (Fin n)`, mapping
each coordinate $x_i$ to $\max(x_i, 0)$. -/
noncomputable def reluVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ max (x.ofLp i) 0

/-- Definitional unfolding of `reluVec`. -/
theorem reluVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    reluVec x = WithLp.toLp 2 fun i ↦ max (x.ofLp i) 0 :=
  (rfl)

/-- Coordinatewise evaluation of `reluVec`. -/
@[simp, grind =]
theorem reluVec_ofLp_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (reluVec x).ofLp i = max (x.ofLp i) 0 :=
  (rfl)

/-- Every coordinate of `reluVec x` is nonnegative. -/
theorem reluVec_ofLp_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ (reluVec x).ofLp i :=
  le_max_right _ _

/-- `reluVec` maps the zero vector to zero. -/
@[simp]
theorem reluVec_zero {n : ℕ} : reluVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  simp

/-- `reluVec` is idempotent: applying `reluVec` twice agrees with applying it once. -/
@[simp]
theorem reluVec_reluVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    reluVec (reluVec x) = reluVec x := by
  ext i
  simp

/-- Coordinatewise ReLU on `EuclideanSpace ℝ (Fin n)` is $1$-Lipschitz ($L^2$-nonexpansive). -/
theorem lipschitzWith_reluVec {n : ℕ} : LipschitzWith 1 (reluVec (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [reluVec_ofLp_apply, Real.dist_eq]
  have habs : |max (x.ofLp i) 0 - max (y.ofLp i) 0| ≤ |x.ofLp i - y.ofLp i| := by
    simpa using abs_max_sub_max_le_max (x.ofLp i) 0 (y.ofLp i) 0
  nlinarith [abs_nonneg (max (x.ofLp i) 0 - max (y.ofLp i) 0), sq_abs (x.ofLp i - y.ofLp i),
    sq_abs (max (x.ofLp i) 0 - max (y.ofLp i) 0)]

/-- Coordinatewise ReLU on `EuclideanSpace ℝ (Fin n)` is continuous. -/
theorem continuous_reluVec {n : ℕ} : Continuous (reluVec (n := n)) :=
  lipschitzWith_reluVec.continuous

/-- Coordinatewise ReLU on `EuclideanSpace ℝ (Fin n)` is Borel measurable. -/
theorem measurable_reluVec {n : ℕ} : Measurable (reluVec (n := n)) :=
  continuous_reluVec.measurable

/-- Exact signed-channel recovery identity for ReLU: every real scalar $t$ decomposes as the
difference of its positive part $\max(t, 0)$ and negative part $\max(-t, 0)$. -/
theorem relu_sub_relu_neg (t : ℝ) : max t 0 - max (-t) 0 = t := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.2 ht), sub_zero]
  · rw [max_eq_right ht, max_eq_left (neg_nonneg.2 ht), zero_sub, neg_neg]

private lemma lipschitzWith_add_const_right {E : Type*} [SeminormedAddCommGroup E] (b : E) :
    LipschitzWith 1 (fun y : E ↦ y + b) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_add_right]

/-- Dense affine transformation layer mapping `EuclideanSpace ℝ (Fin dIn)` to
`EuclideanSpace ℝ (Fin dOut)` via $x \mapsto W x + b$. -/
@[ext]
structure AffineLayer (dIn dOut : ℕ) where
  /-- Weight matrix $W \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$. -/
  weight : Matrix (Fin dOut) (Fin dIn) ℝ
  /-- Bias vector $b \in \mathbb{R}^{d_{\mathrm{out}}}$. -/
  bias : EuclideanSpace ℝ (Fin dOut)

/-- Forward evaluation $x \mapsto W x + b$ of an `AffineLayer` on `EuclideanSpace ℝ (Fin dIn)`. -/
noncomputable def AffineLayer.eval {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2 (L.weight *ᵥ x.ofLp) + L.bias

/-- Definitional unfolding of `AffineLayer.eval`. -/
theorem AffineLayer.eval_def {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) :
    L.eval x = WithLp.toLp 2 (L.weight *ᵥ x.ofLp) + L.bias :=
  (rfl)

/-- Coordinatewise evaluation of `AffineLayer.eval`. -/
@[simp, grind =]
theorem AffineLayer.eval_ofLp_apply {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) (i : Fin dOut) :
    (L.eval x).ofLp i = (L.weight *ᵥ x.ofLp) i + L.bias.ofLp i :=
  (rfl)

/-- Every `AffineLayer` defines a globally Lipschitz map between Euclidean spaces. -/
theorem AffineLayer.exists_lipschitzWith {dIn dOut : ℕ} (L : AffineLayer dIn dOut) :
    ∃ K : ℝ≥0, LipschitzWith K L.eval := by
  let lin : EuclideanSpace ℝ (Fin dIn) →ₗ[ℝ] EuclideanSpace ℝ (Fin dOut) :=
    (WithLp.linearEquiv 2 ℝ (Fin dOut → ℝ)).symm.toLinearMap.comp
      (L.weight.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin dIn → ℝ)).toLinearMap)
  let clm : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin dOut) :=
    lin.toContinuousLinearMap
  have heq : L.eval = (fun y ↦ y + L.bias) ∘ clm := by
    ext x i
    simp [AffineLayer.eval, clm, lin]
  rw [heq]
  exact ⟨1 * ‖clm‖₊, (lipschitzWith_add_const_right L.bias).comp clm.lipschitzWith⟩

/-- Forward evaluation of an `AffineLayer` is continuous. -/
theorem AffineLayer.continuous_eval {dIn dOut : ℕ} (L : AffineLayer dIn dOut) :
    Continuous L.eval := by
  obtain ⟨K, hK⟩ := L.exists_lipschitzWith
  exact hK.continuous

/-- Forward evaluation of an `AffineLayer` is Borel measurable. -/
theorem AffineLayer.measurable_eval {dIn dOut : ℕ} (L : AffineLayer dIn dOut) :
    Measurable L.eval :=
  L.continuous_eval.measurable

/-- Number of scalar trainable parameters $d_{\mathrm{in}} d_{\mathrm{out}} + d_{\mathrm{out}}$
(weights plus biases) in a dense affine layer from dimension `dIn` to `dOut`. -/
def AffineLayer.paramCount (dIn dOut : ℕ) : ℕ :=
  dIn * dOut + dOut

/-- Definitional unfolding of `AffineLayer.paramCount`. -/
theorem AffineLayer.paramCount_def (dIn dOut : ℕ) :
    AffineLayer.paramCount dIn dOut = dIn * dOut + dOut :=
  (rfl)

/-- Three-layer feedforward ReLU projection network
$\mathrm{Linear}(d_0, d_1) \to \mathrm{ReLU} \to \mathrm{Linear}(d_1, d_2) \to \mathrm{ReLU} \to
\mathrm{Linear}(d_2, d_3)$ without normalization or dropout. -/
@[ext]
structure FeedforwardProj (d₀ d₁ d₂ d₃ : ℕ) where
  /-- First affine layer mapping $\mathbb{R}^{d_0} \to \mathbb{R}^{d_1}$. -/
  layer1 : AffineLayer d₀ d₁
  /-- Second affine layer mapping $\mathbb{R}^{d_1} \to \mathbb{R}^{d_2}$. -/
  layer2 : AffineLayer d₁ d₂
  /-- Output affine layer mapping $\mathbb{R}^{d_2} \to \mathbb{R}^{d_3}$. -/
  layer3 : AffineLayer d₂ d₃

/-- Forward evaluation of a three-layer ReLU `FeedforwardProj` network on
`EuclideanSpace ℝ (Fin d₀)`. -/
noncomputable def FeedforwardProj.eval {d₀ d₁ d₂ d₃ : ℕ} (net : FeedforwardProj d₀ d₁ d₂ d₃)
    (x : EuclideanSpace ℝ (Fin d₀)) : EuclideanSpace ℝ (Fin d₃) :=
  net.layer3.eval (reluVec (net.layer2.eval (reluVec (net.layer1.eval x))))

/-- Definitional unfolding of `FeedforwardProj.eval`. -/
theorem FeedforwardProj.eval_def {d₀ d₁ d₂ d₃ : ℕ} (net : FeedforwardProj d₀ d₁ d₂ d₃)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    net.eval x = net.layer3.eval (reluVec (net.layer2.eval (reluVec (net.layer1.eval x)))) :=
  (rfl)

/-- Every `FeedforwardProj` network defines a globally Lipschitz map between Euclidean spaces. -/
theorem FeedforwardProj.exists_lipschitzWith {d₀ d₁ d₂ d₃ : ℕ}
    (net : FeedforwardProj d₀ d₁ d₂ d₃) :
    ∃ K : ℝ≥0, LipschitzWith K net.eval := by
  obtain ⟨K₁, hK₁⟩ := net.layer1.exists_lipschitzWith
  obtain ⟨K₂, hK₂⟩ := net.layer2.exists_lipschitzWith
  obtain ⟨K₃, hK₃⟩ := net.layer3.exists_lipschitzWith
  refine ⟨K₃ * (1 * (K₂ * (1 * K₁))), ?_⟩
  exact hK₃.comp (lipschitzWith_reluVec.comp (hK₂.comp (lipschitzWith_reluVec.comp hK₁)))

/-- Forward evaluation of a `FeedforwardProj` network is continuous. -/
theorem FeedforwardProj.continuous_eval {d₀ d₁ d₂ d₃ : ℕ}
    (net : FeedforwardProj d₀ d₁ d₂ d₃) :
    Continuous net.eval := by
  obtain ⟨K, hK⟩ := net.exists_lipschitzWith
  exact hK.continuous

/-- Forward evaluation of a `FeedforwardProj` network is Borel measurable. -/
theorem FeedforwardProj.measurable_eval {d₀ d₁ d₂ d₃ : ℕ}
    (net : FeedforwardProj d₀ d₁ d₂ d₃) :
    Measurable net.eval :=
  net.continuous_eval.measurable

/-- Total number of scalar trainable parameters across all three affine layers of a
`FeedforwardProj` network. -/
def FeedforwardProj.paramCount (d₀ d₁ d₂ d₃ : ℕ) : ℕ :=
  AffineLayer.paramCount d₀ d₁ + AffineLayer.paramCount d₁ d₂ + AffineLayer.paramCount d₂ d₃

/-- Definitional unfolding of `FeedforwardProj.paramCount`. -/
theorem FeedforwardProj.paramCount_def (d₀ d₁ d₂ d₃ : ℕ) :
    FeedforwardProj.paramCount d₀ d₁ d₂ d₃ =
      AffineLayer.paramCount d₀ d₁ + AffineLayer.paramCount d₁ d₂ +
        AffineLayer.paramCount d₂ d₃ :=
  (rfl)

/-- The architecture $512 \to 256 \to 128 \to 64$ has exactly $172{,}480$ trainable scalar
parameters ($131{,}328 + 32{,}896 + 8{,}256$). -/
theorem roboShape_paramCount_eq :
    FeedforwardProj.paramCount sonataDim 256 128 roboShapeDim = 172480 :=
  (rfl)

/-- Exact realization of an arbitrary affine map $L : \mathbb{R}^{d_0} \to \mathbb{R}^{d_3}$ inside
`FeedforwardProj d₀ d₁ d₂ d₃` whenever both hidden widths satisfy $2 d_3 \le d_1$ and
$2 d_3 \le d_2$, constructed by splitting $W x$ into positive and negative ReLU channels of width
$d_3$, forwarding those $2 d_3$ nonnegative activations through the second ReLU layer, and
recombining $(W x)_k^+ - (W x)_k^- + b_k$ in the output layer. -/
noncomputable def FeedforwardProj.ofAffine {d₀ d₁ d₂ d₃ : ℕ} (L : AffineLayer d₀ d₃)
    (h₁ : 2 * d₃ ≤ d₁) (h₂ : 2 * d₃ ≤ d₂) : FeedforwardProj d₀ d₁ d₂ d₃ where
  layer1 :=
    { weight := fun i j ↦
        if hi : i.1 < d₃ then L.weight ⟨i.1, hi⟩ j
        else if hi2 : i.1 < 2 * d₃ then -L.weight ⟨i.1 - d₃, by omega⟩ j
        else 0
      bias := 0 }
  layer2 :=
    { weight := fun m i ↦
        if hm : m.1 < 2 * d₃ then
          if i = ⟨m.1, by omega⟩ then 1 else 0
        else 0
      bias := 0 }
  layer3 :=
    { weight := fun k m ↦
        (if m = ⟨k.1, by omega⟩ then 1 else 0) -
          (if m = ⟨d₃ + k.1, by omega⟩ then 1 else 0)
      bias := L.bias }

/-- Output-layer bias preservation for `FeedforwardProj.ofAffine`. -/
theorem FeedforwardProj.ofAffine_layer3_bias {d₀ d₁ d₂ d₃ : ℕ} (L : AffineLayer d₀ d₃)
    (h₁ : 2 * d₃ ≤ d₁) (h₂ : 2 * d₃ ≤ d₂) :
    (FeedforwardProj.ofAffine L h₁ h₂).layer3.bias = L.bias :=
  (rfl)

/-- **Exact affine realizability**: whenever $2 d_3 \le d_1$ and $2 d_3 \le d_2$ (satisfied in
particular by $512 \to 256 \to 128 \to 64$ since $2 \times 64 = 128 \le 256$),
`FeedforwardProj.ofAffine L h₁ h₂` computes $L$ identically on all of $\mathbb{R}^{d_0}$. -/
@[simp]
theorem FeedforwardProj.eval_ofAffine {d₀ d₁ d₂ d₃ : ℕ} (L : AffineLayer d₀ d₃)
    (h₁ : 2 * d₃ ≤ d₁) (h₂ : 2 * d₃ ≤ d₂) (x : EuclideanSpace ℝ (Fin d₀)) :
    (FeedforwardProj.ofAffine L h₁ h₂).eval x = L.eval x := by
  ext k
  have hk_lt2 : k.1 < 2 * d₃ := by omega
  have hdk_lt2 : d₃ + k.1 < 2 * d₃ := by omega
  have hdk_not_lt : ¬ d₃ + k.1 < d₃ := by omega
  let net := FeedforwardProj.ofAffine L h₁ h₂
  let u₁ := reluVec (net.layer1.eval x)
  let u₂ := reluVec (net.layer2.eval u₁)
  change (net.layer3.eval u₂).ofLp k = (L.eval x).ofLp k
  have hu₁_pos : u₁.ofLp ⟨k.1, by omega⟩ = max ((L.weight *ᵥ x.ofLp) k) 0 := by
    simp only [u₁, net, FeedforwardProj.ofAffine, reluVec_ofLp_apply, AffineLayer.eval_ofLp_apply,
      WithLp.ofLp_zero, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
    simp [k.2]
  have hu₁_neg : u₁.ofLp ⟨d₃ + k.1, by omega⟩ = max (-((L.weight *ᵥ x.ofLp) k)) 0 := by
    simp only [u₁, net, FeedforwardProj.ofAffine, reluVec_ofLp_apply, AffineLayer.eval_ofLp_apply,
      WithLp.ofLp_zero, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
    have hsub : (⟨d₃ + k.1 - d₃, by omega⟩ : Fin d₃) = k := by
      apply Fin.ext
      dsimp only
      omega
    simp only [hdk_not_lt, hdk_lt2, ↓reduceDIte, neg_mul, Finset.sum_neg_distrib]
    rw [hsub]
  have hu₂_at : ∀ (m : Fin d₂) (hm : m.1 < 2 * d₃),
      u₂.ofLp m = u₁.ofLp ⟨m.1, by omega⟩ := by
    intro m hm
    simp only [u₂, net, FeedforwardProj.ofAffine, reluVec_ofLp_apply, AffineLayer.eval_ofLp_apply,
      WithLp.ofLp_zero, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
    simp only [hm, ↓reduceDIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact max_eq_left (reluVec_ofLp_nonneg _ _)
  simp only [net, FeedforwardProj.ofAffine, AffineLayer.eval_ofLp_apply, Matrix.mulVec, dotProduct,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [hu₂_at ⟨k.1, by omega⟩ hk_lt2, hu₂_at ⟨d₃ + k.1, by omega⟩ hdk_lt2, hu₁_pos, hu₁_neg,
    relu_sub_relu_neg]
  rfl

/-- Two-hidden-layer ReLU scalar critic network $d_{\mathrm{in}} \to h_1 \to h_2 \to 1$ used for
neural Donsker--Varadhan mutual information estimation. -/
@[ext]
structure DVCriticNet (dIn h₁ h₂ : ℕ) where
  /-- First hidden affine layer mapping $\mathbb{R}^{d_{\mathrm{in}}} \to \mathbb{R}^{h_1}$. -/
  layer1 : AffineLayer dIn h₁
  /-- Second hidden affine layer mapping $\mathbb{R}^{h_1} \to \mathbb{R}^{h_2}$. -/
  layer2 : AffineLayer h₁ h₂
  /-- Scalar output readout weight vector in $\mathbb{R}^{h_2}$. -/
  outWeight : EuclideanSpace ℝ (Fin h₂)
  /-- Scalar output bias in $\mathbb{R}$. -/
  outBias : ℝ

/-- Scalar forward evaluation of a `DVCriticNet` on `EuclideanSpace ℝ (Fin dIn)`. -/
noncomputable def DVCriticNet.eval {dIn h₁ h₂ : ℕ} (net : DVCriticNet dIn h₁ h₂)
    (u : EuclideanSpace ℝ (Fin dIn)) : ℝ :=
  inner ℝ net.outWeight (reluVec (net.layer2.eval (reluVec (net.layer1.eval u)))) + net.outBias

/-- Definitional unfolding of `DVCriticNet.eval`. -/
theorem DVCriticNet.eval_def {dIn h₁ h₂ : ℕ} (net : DVCriticNet dIn h₁ h₂)
    (u : EuclideanSpace ℝ (Fin dIn)) :
    net.eval u =
      inner ℝ net.outWeight (reluVec (net.layer2.eval (reluVec (net.layer1.eval u)))) +
        net.outBias :=
  (rfl)

/-- Constant scalar critic network with zero hidden/output weights and scalar bias `c`. -/
noncomputable def DVCriticNet.const {dIn h₁ h₂ : ℕ} (c : ℝ) : DVCriticNet dIn h₁ h₂ where
  layer1 := ⟨0, 0⟩
  layer2 := ⟨0, 0⟩
  outWeight := 0
  outBias := c

/-- Definitional unfolding of `DVCriticNet.const`. -/
theorem DVCriticNet.const_def {dIn h₁ h₂ : ℕ} (c : ℝ) :
    DVCriticNet.const (dIn := dIn) (h₁ := h₁) (h₂ := h₂) c =
      ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, c⟩ :=
  (rfl)

/-- Evaluating `DVCriticNet.const c` at any input vector returns `c`. -/
@[simp]
theorem DVCriticNet.eval_const {dIn h₁ h₂ : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin dIn)) :
    (DVCriticNet.const (dIn := dIn) (h₁ := h₁) (h₂ := h₂) c).eval u = c := by
  simp [DVCriticNet.eval, DVCriticNet.const]

/-- Shifting the output bias of a `DVCriticNet` by an additive constant `c`. -/
noncomputable def DVCriticNet.addConst {dIn h₁ h₂ : ℕ} (net : DVCriticNet dIn h₁ h₂)
    (c : ℝ) : DVCriticNet dIn h₁ h₂ :=
  { net with outBias := net.outBias + c }

/-- Definitional unfolding of `DVCriticNet.addConst`. -/
theorem DVCriticNet.addConst_def {dIn h₁ h₂ : ℕ} (net : DVCriticNet dIn h₁ h₂) (c : ℝ) :
    net.addConst c = { net with outBias := net.outBias + c } :=
  (rfl)

/-- Shifting `outBias` by `c` shifts `DVCriticNet.eval` by `+ c` at every input. -/
@[simp]
theorem DVCriticNet.eval_addConst {dIn h₁ h₂ : ℕ} (net : DVCriticNet dIn h₁ h₂) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin dIn)) :
    (net.addConst c).eval u = net.eval u + c := by
  simp [DVCriticNet.eval, DVCriticNet.addConst, add_assoc]

/-- Every `DVCriticNet` defines a globally Lipschitz real-valued function on
`EuclideanSpace ℝ (Fin dIn)`. -/
theorem DVCriticNet.exists_lipschitzWith {dIn h₁ h₂ : ℕ} (net : DVCriticNet dIn h₁ h₂) :
    ∃ K : ℝ≥0, LipschitzWith K net.eval := by
  obtain ⟨K₁, hK₁⟩ := net.layer1.exists_lipschitzWith
  obtain ⟨K₂, hK₂⟩ := net.layer2.exists_lipschitzWith
  let rd : EuclideanSpace ℝ (Fin h₂) →L[ℝ] ℝ := innerSL ℝ net.outWeight
  have heq : net.eval =
      (fun t : ℝ ↦ t + net.outBias) ∘
        (rd ∘ reluVec ∘ net.layer2.eval ∘ reluVec ∘ net.layer1.eval) := by
    ext u
    rfl
  rw [heq]
  exact ⟨1 * (‖rd‖₊ * (1 * (K₂ * (1 * K₁)))),
    (lipschitzWith_add_const_right net.outBias).comp
      (rd.lipschitzWith.comp
        (lipschitzWith_reluVec.comp (hK₂.comp (lipschitzWith_reluVec.comp hK₁))))⟩

/-- Forward evaluation of a `DVCriticNet` is continuous. -/
theorem DVCriticNet.continuous_eval {dIn h₁ h₂ : ℕ} (net : DVCriticNet dIn h₁ h₂) :
    Continuous net.eval := by
  obtain ⟨K, hK⟩ := net.exists_lipschitzWith
  exact hK.continuous

/-- Forward evaluation of a `DVCriticNet` is Borel measurable. -/
theorem DVCriticNet.measurable_eval {dIn h₁ h₂ : ℕ} (net : DVCriticNet dIn h₁ h₂) :
    Measurable net.eval :=
  net.continuous_eval.measurable

/-- Concatenating a compressed `roboShapeDim` ($64$) vector with an uncompressed `sonataDim`
($512$) vector produces a $576$-dimensional input for the rate MI critic. -/
theorem rateCriticInputDim_eq : roboShapeDim + sonataDim = 576 := (rfl)

/-- Concatenating a compressed `roboShapeDim` ($64$) vector with a scalar label produces a
$65$-dimensional input for the utility and privacy MI critics. -/
theorem labelCriticInputDim_eq : roboShapeDim + 1 = 65 := (rfl)

end Architecture

/-! ### 3. Donsker--Varadhan Variational Functionals and Empirical Estimators -/

section DonskerVaradhan

/-- Population Donsker--Varadhan variational objective
$\mathbb{E}_P[F] - \log \mathbb{E}_Q[e^F]$ for measures $P, Q$ on $\alpha$ and critic function
$F : \alpha \to \mathbb{R}$. -/
noncomputable def dvObjective {α : Type*} [MeasurableSpace α] (P Q : Measure α) (F : α → ℝ) : ℝ :=
  ∫ x, F x ∂P - log (∫ x, exp (F x) ∂Q)

/-- Definitional unfolding of `dvObjective`. -/
theorem dvObjective_def {α : Type*} [MeasurableSpace α] (P Q : Measure α) (F : α → ℝ) :
    dvObjective P Q F = ∫ x, F x ∂P - log (∫ x, exp (F x) ∂Q) :=
  (rfl)

/-- For any measure $P$ and probability measure $Q$, the Donsker--Varadhan objective at the zero
critic vanishes. -/
@[simp, grind =]
theorem dvObjective_zero {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure Q] :
    dvObjective P Q 0 = 0 := by
  simp [dvObjective]

/-- For probability measures $P$ and $Q$, the Donsker--Varadhan objective vanishes on every
constant critic $x \mapsto c$. -/
@[simp]
theorem dvObjective_const {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (c : ℝ) :
    dvObjective P Q (fun _ ↦ c) = 0 := by
  simp [dvObjective]

/-- **Shift invariance of the Donsker--Varadhan objective**: adding a constant $c \in \mathbb{R}$
to an integrable critic $F$ with $e^F \in L^1(Q)$ leaves `dvObjective P Q` unchanged. -/
theorem dvObjective_add_const {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : α → ℝ}
    (hFP : Integrable F P) (hFQ : Integrable (fun x ↦ exp (F x)) Q) (c : ℝ) :
    dvObjective P Q (fun x ↦ F x + c) = dvObjective P Q F := by
  have hZ : 0 < ∫ x, exp (F x) ∂Q := integral_exp_pos hFQ
  have hexp : (fun x ↦ exp (F x + c)) = fun x ↦ exp (F x) * exp c := by
    ext x
    exact exp_add (F x) c
  rw [dvObjective_def, dvObjective_def, integral_add hFP (integrable_const c), integral_const,
    probReal_univ, one_smul, hexp, integral_mul_const, log_mul hZ.ne' (exp_pos c).ne', log_exp]
  ring

/-- Population Donsker--Varadhan mutual information objective for random variables
$X : \Omega \to \alpha$ and $Y : \Omega \to \beta$ under $P$ evaluated at a joint critic
$F : \alpha \times \beta \to \mathbb{R}$. -/
noncomputable def dvMIObj {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (F : α × β → ℝ) : ℝ :=
  dvObjective (P.map fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y)) F

/-- Definitional unfolding of `dvMIObj` in terms of `dvObjective` on the joint law against the
product of marginals. -/
theorem dvMIObj_def {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (F : α × β → ℝ) :
    dvMIObj X Y P F = dvObjective (P.map fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y)) F :=
  (rfl)

/-- At the zero joint critic, `dvMIObj X Y P 0 = 0` under any probability measure $P$. -/
@[simp]
theorem dvMIObj_zero {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P] :
    dvMIObj X Y P 0 = 0 :=
  dvObjective_zero _ _

/-- On any constant critic $z \mapsto c$, `dvMIObj` vanishes under any probability measure $P$. -/
@[simp]
theorem dvMIObj_const {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℝ) :
    dvMIObj X Y P (fun _ ↦ c) = 0 :=
  dvObjective_const _ _ c

/-- Adding a scalar constant $c$ to a joint critic leaves `dvMIObj X Y P` invariant under the
corresponding joint and product-marginal integrability hypotheses. -/
theorem dvMIObj_add_const {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : α × β → ℝ} (hFP : Integrable F (P.map fun ω ↦ (X ω, Y ω)))
    (hFQ : Integrable (fun z ↦ exp (F z)) ((P.map X).prod (P.map Y))) (c : ℝ) :
    dvMIObj X Y P (fun z ↦ F z + c) = dvMIObj X Y P F :=
  dvObjective_add_const _ _ hFP hFQ c

/-- Restricted Donsker--Varadhan variational supremum over a critic family
$\mathcal{F} \subseteq (\alpha \to \mathbb{R})$, valued in $[0, \infty]$ via `ENNReal.ofReal`. -/
noncomputable def dvClassBound {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    (ℱ : Set (α → ℝ)) : ℝ≥0∞ :=
  ⨆ F : ℱ, ENNReal.ofReal (dvObjective P Q F.1)

/-- Definitional unfolding of `dvClassBound`. -/
theorem dvClassBound_def {α : Type*} [MeasurableSpace α] (P Q : Measure α) (ℱ : Set (α → ℝ)) :
    dvClassBound P Q ℱ = ⨆ F : ℱ, ENNReal.ofReal (dvObjective P Q F.1) :=
  (rfl)

/-- Restricted Donsker--Varadhan mutual information supremum $\hat{I}_{\mathcal{F}}(X; Y)$ over a
joint critic class $\mathcal{F} \subseteq (\alpha \times \beta \to \mathbb{R})$. -/
noncomputable def dvMIClassBound {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    (ℱ : Set (α × β → ℝ)) : ℝ≥0∞ :=
  dvClassBound (P.map fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y)) ℱ

/-- Definitional unfolding of `dvMIClassBound` via `dvClassBound`. -/
theorem dvMIClassBound_def {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (ℱ : Set (α × β → ℝ)) :
    dvMIClassBound X Y P ℱ =
      dvClassBound (P.map fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y)) ℱ :=
  (rfl)

/-- Over the empty critic class, `dvClassBound` is zero. -/
@[simp]
theorem dvClassBound_empty {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    dvClassBound P Q ∅ = 0 := by
  simp [dvClassBound]

/-- Over the empty critic class, `dvMIClassBound` is zero. -/
@[simp]
theorem dvMIClassBound_empty {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    dvMIClassBound X Y P ∅ = 0 := by
  simp [dvMIClassBound]

/-- Every member $F \in \mathcal{F}$ furnishes a lower bound on `dvClassBound P Q ℱ`. -/
theorem ofReal_dvObjective_le_dvClassBound {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    {ℱ : Set (α → ℝ)} {F : α → ℝ} (hF : F ∈ ℱ) :
    ENNReal.ofReal (dvObjective P Q F) ≤ dvClassBound P Q ℱ :=
  le_iSup (fun G : ℱ ↦ ENNReal.ofReal (dvObjective P Q G.1)) ⟨F, hF⟩

/-- Every member $F \in \mathcal{F}$ furnishes a lower bound on `dvMIClassBound X Y P ℱ`. -/
theorem ofReal_dvMIObj_le_dvMIClassBound {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    {ℱ : Set (α × β → ℝ)} {F : α × β → ℝ} (hF : F ∈ ℱ) :
    ENNReal.ofReal (dvMIObj X Y P F) ≤ dvMIClassBound X Y P ℱ :=
  ofReal_dvObjective_le_dvClassBound hF

/-- Enlarging the critic class $\mathcal{F}_1 \subseteq \mathcal{F}_2$ monotonically increases
`dvClassBound`. -/
theorem dvClassBound_mono {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    {ℱ₁ ℱ₂ : Set (α → ℝ)} (hsub : ℱ₁ ⊆ ℱ₂) :
    dvClassBound P Q ℱ₁ ≤ dvClassBound P Q ℱ₂ :=
  iSup_le fun F ↦ ofReal_dvObjective_le_dvClassBound (hsub F.2)

/-- Enlarging the joint critic class $\mathcal{F}_1 \subseteq \mathcal{F}_2$ monotonically
increases `dvMIClassBound`. -/
theorem dvMIClassBound_mono {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    {ℱ₁ ℱ₂ : Set (α × β → ℝ)} (hsub : ℱ₁ ⊆ ℱ₂) :
    dvMIClassBound X Y P ℱ₁ ≤ dvMIClassBound X Y P ℱ₂ :=
  dvClassBound_mono _ _ hsub

/-- Empirical partition-function average $\frac{1}{n} \sum_{i=0}^{n-1} e^{F(x_i)}$ over a
mini-batch `xs : Fin n → α`. -/
noncomputable def empPartFun {α : Type*} {n : ℕ} (F : α → ℝ) (xs : Fin n → α) : ℝ :=
  (∑ i : Fin n, exp (F (xs i))) / (n : ℝ)

/-- Definitional unfolding of `empPartFun`. -/
theorem empPartFun_def {α : Type*} {n : ℕ} (F : α → ℝ) (xs : Fin n → α) :
    empPartFun F xs = (∑ i : Fin n, exp (F (xs i))) / (n : ℝ) :=
  (rfl)

/-- For any positive batch size $n > 0$, the empirical partition function `empPartFun F xs` is
strictly positive. -/
theorem empPartFun_pos {α : Type*} {n : ℕ} (hn : 0 < n) (F : α → ℝ) (xs : Fin n → α) :
    0 < empPartFun F xs := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  rw [empPartFun_def]
  exact div_pos (Finset.sum_pos (fun i _ ↦ exp_pos (F (xs i))) Finset.univ_nonempty)
    (Nat.cast_pos.2 hn)

/-- On a nonempty mini-batch ($n > 0$), `empPartFun` of a constant critic $c$ equals $e^c$. -/
@[simp]
theorem empPartFun_const {α : Type*} {n : ℕ} (hn : 0 < n) (c : ℝ) (xs : Fin n → α) :
    empPartFun (fun _ ↦ c) xs = exp c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [empPartFun, mul_div_cancel_left₀ _ hn0]

/-- `empPartFun F` is continuous on `(Fin n → α)` whenever `F` is continuous. -/
theorem continuous_empPartFun {α : Type*} [TopologicalSpace α] {n : ℕ} {F : α → ℝ}
    (hF : Continuous F) :
    Continuous (empPartFun (n := n) F) := by
  unfold empPartFun
  fun_prop

/-- `empPartFun F` is product-measurable on `(Fin n → α)` whenever `F` is measurable. -/
theorem measurable_empPartFun {α : Type*} [MeasurableSpace α] {n : ℕ} {F : α → ℝ}
    (hF : Measurable F) :
    Measurable (empPartFun (n := n) F) := by
  unfold empPartFun
  fun_prop

/-- Empirical log-mean-exp functional $\log \bigl(\frac{1}{n} \sum_{i=0}^{n-1} e^{F(x_i)}\bigr)$
over a mini-batch `xs : Fin n → α`. -/
noncomputable def empLogMeanExp {α : Type*} {n : ℕ} (F : α → ℝ) (xs : Fin n → α) : ℝ :=
  log (empPartFun F xs)

/-- Definitional unfolding of `empLogMeanExp` as `log (empPartFun F xs)`. -/
theorem empLogMeanExp_def {α : Type*} {n : ℕ} (F : α → ℝ) (xs : Fin n → α) :
    empLogMeanExp F xs = log (empPartFun F xs) :=
  (rfl)

/-- On a nonempty mini-batch ($n > 0$), `empLogMeanExp` of a constant critic $c$ equals $c$. -/
@[simp]
theorem empLogMeanExp_const {α : Type*} {n : ℕ} (hn : 0 < n) (c : ℝ) (xs : Fin n → α) :
    empLogMeanExp (fun _ ↦ c) xs = c := by
  rw [empLogMeanExp_def, empPartFun_const hn, log_exp]

/-- `empLogMeanExp F` is product-measurable on `(Fin n → α)` whenever `F` is measurable. -/
theorem measurable_empLogMeanExp {α : Type*} [MeasurableSpace α] {n : ℕ} {F : α → ℝ}
    (hF : Measurable F) :
    Measurable (empLogMeanExp (n := n) F) :=
  (measurable_empPartFun hF).log

/-- Empirical mini-batch Donsker--Varadhan mutual information estimator
$\frac{1}{n} \sum_{i=0}^{n-1} F(z_i) - \log\bigl(\frac{1}{n} \sum_{i=0}^{n-1} e^{F(m_i)}\bigr)$
evaluated on a joint mini-batch `zs` and a marginal mini-batch `ms` of size `n`. -/
noncomputable def empDVEst {α β : Type*} {n : ℕ} (F : α × β → ℝ)
    (zs ms : Fin n → α × β) : ℝ :=
  (∑ i : Fin n, F (zs i)) / (n : ℝ) - empLogMeanExp F ms

/-- Definitional unfolding of `empDVEst`. -/
theorem empDVEst_def {α β : Type*} {n : ℕ} (F : α × β → ℝ) (zs ms : Fin n → α × β) :
    empDVEst F zs ms = (∑ i : Fin n, F (zs i)) / (n : ℝ) - empLogMeanExp F ms :=
  (rfl)

/-- On nonempty mini-batches ($n > 0$), the empirical Donsker--Varadhan estimator vanishes on
every constant critic $u \mapsto c$. -/
@[simp]
theorem empDVEst_const {α β : Type*} {n : ℕ} (hn : 0 < n) (c : ℝ)
    (zs ms : Fin n → α × β) :
    empDVEst (fun _ ↦ c) zs ms = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [empDVEst, mul_div_cancel_left₀ _ hn0, empLogMeanExp_const hn]

/-- Adding a constant $c$ to a critic $F$ leaves the empirical estimator `empDVEst` invariant on
every nonempty mini-batch ($n > 0$). -/
theorem empDVEst_add_const {α β : Type*} {n : ℕ} (hn : 0 < n) (F : α × β → ℝ) (c : ℝ)
    (zs ms : Fin n → α × β) :
    empDVEst (fun u ↦ F u + c) zs ms = empDVEst F zs ms := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hpart : empPartFun (fun u ↦ F u + c) ms = empPartFun F ms * exp c := by
    simp only [empPartFun_def, exp_add, ← Finset.sum_mul, div_mul_eq_mul_div]
  have hlog : empLogMeanExp (fun u ↦ F u + c) ms = empLogMeanExp F ms + c := by
    rw [empLogMeanExp_def, empLogMeanExp_def, hpart,
      log_mul (empPartFun_pos hn F ms).ne' (exp_pos c).ne', log_exp]
  rw [empDVEst_def, empDVEst_def, hlog, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn0]
  ring

end DonskerVaradhan

/-! ### 4. Multi-Objective Mutual Information Shaping Functional -/

section Objective

/-- Extended-real multi-objective rate-utility-privacy mutual information functional
$\gamma\,I(\phi(X); X) + \lambda\,I(\phi(X); L) - \mu\,I(\phi(X); S)$ in $[-\infty, +\infty]$ for a
deterministic encoder projection $\phi : \chi \to \zeta$ applied to voxel features
$X : \Omega \to \chi$ with public utility label $L : \Omega \to \mathcal{L}$ and sensitive
attribute $S : \Omega \to \mathcal{S}$ under $P$. -/
noncomputable def roboShapeObjective {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    (γ lam μ : ℝ) (X : Ω → χ) (L : Ω → ℒ) (S : Ω → 𝒮) (P : Measure Ω) (ϕ : χ → ζ) :
    EReal :=
  (γ : EReal) * (mutualInfoRV (ϕ ∘ X) X P : EReal) +
    (lam : EReal) * (mutualInfoRV (ϕ ∘ X) L P : EReal) -
    (μ : EReal) * (mutualInfoRV (ϕ ∘ X) S P : EReal)

/-- Definitional unfolding of `roboShapeObjective`. -/
theorem roboShapeObjective_def {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    (γ lam μ : ℝ) (X : Ω → χ) (L : Ω → ℒ) (S : Ω → 𝒮) (P : Measure Ω) (ϕ : χ → ζ) :
    roboShapeObjective γ lam μ X L S P ϕ =
      (γ : EReal) * (mutualInfoRV (ϕ ∘ X) X P : EReal) +
        (lam : EReal) * (mutualInfoRV (ϕ ∘ X) L P : EReal) -
        (μ : EReal) * (mutualInfoRV (ϕ ∘ X) S P : EReal) :=
  (rfl)

/-- Extended-real pure utility-privacy mutual information objective
$\lambda\,I(\phi(X); L) - \mu\,I(\phi(X); S)$ in $[-\infty, +\infty]$ obtained in the rate-agnostic
regime where no explicit compression-rate bonus is placed on $I(\phi(X); X)$. -/
noncomputable def utilityPrivacyObjective {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    (lam μ : ℝ) (X : Ω → χ) (L : Ω → ℒ) (S : Ω → 𝒮) (P : Measure Ω) (ϕ : χ → ζ) :
    EReal :=
  (lam : EReal) * (mutualInfoRV (ϕ ∘ X) L P : EReal) -
    (μ : EReal) * (mutualInfoRV (ϕ ∘ X) S P : EReal)

/-- Definitional unfolding of `utilityPrivacyObjective`. -/
theorem utilityPrivacyObjective_def {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    (lam μ : ℝ) (X : Ω → χ) (L : Ω → ℒ) (S : Ω → 𝒮) (P : Measure Ω) (ϕ : χ → ζ) :
    utilityPrivacyObjective lam μ X L S P ϕ =
      (lam : EReal) * (mutualInfoRV (ϕ ∘ X) L P : EReal) -
        (μ : EReal) * (mutualInfoRV (ϕ ∘ X) S P : EReal) :=
  (rfl)

/-- Setting the compression-rate weight $\gamma = 0$ in `roboShapeObjective` recovers
`utilityPrivacyObjective`. -/
@[simp, grind =]
theorem roboShapeObjective_zero_rate {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    (lam μ : ℝ) (X : Ω → χ) (L : Ω → ℒ) (S : Ω → 𝒮) (P : Measure Ω) (ϕ : χ → ζ) :
    roboShapeObjective 0 lam μ X L S P ϕ =
      utilityPrivacyObjective lam μ X L S P ϕ := by
  simp [roboShapeObjective, utilityPrivacyObjective]

/-- Decomposition of `roboShapeObjective` into the extended-real rate term
$\gamma\,I(\phi(X); X)$ plus `utilityPrivacyObjective`. -/
theorem roboShapeObjective_eq_rate_add_utilityPrivacy {Ω χ ζ ℒ 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ℒ]
    [MeasurableSpace 𝒮] (γ lam μ : ℝ) (X : Ω → χ) (L : Ω → ℒ) (S : Ω → 𝒮) (P : Measure Ω)
    (ϕ : χ → ζ) :
    roboShapeObjective γ lam μ X L S P ϕ =
      (γ : EReal) * (mutualInfoRV (ϕ ∘ X) X P : EReal) +
        utilityPrivacyObjective lam μ X L S P ϕ := by
  rw [roboShapeObjective_def, utilityPrivacyObjective_def, sub_eq_add_neg, sub_eq_add_neg,
    add_assoc]

/-- When the rate, utility, and privacy mutual information terms are all finite,
`roboShapeObjective` equals the real coercion of
$\gamma\,(I_P(\phi(X); X))_{\mathbb{R}} + \lambda\,(I_P(\phi(X); L))_{\mathbb{R}} -
\mu\,(I_P(\phi(X); S))_{\mathbb{R}}$. -/
theorem roboShapeObjective_eq_coe_of_ne_top {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    {γ lam μ : ℝ} {X : Ω → χ} {L : Ω → ℒ} {S : Ω → 𝒮} {P : Measure Ω} {ϕ : χ → ζ}
    (hX : mutualInfoRV (ϕ ∘ X) X P ≠ ∞) (hL : mutualInfoRV (ϕ ∘ X) L P ≠ ∞)
    (hS : mutualInfoRV (ϕ ∘ X) S P ≠ ∞) :
    roboShapeObjective γ lam μ X L S P ϕ =
      ((γ * (mutualInfoRV (ϕ ∘ X) X P).toReal +
        lam * (mutualInfoRV (ϕ ∘ X) L P).toReal -
        μ * (mutualInfoRV (ϕ ∘ X) S P).toReal : ℝ) : EReal) := by
  rw [roboShapeObjective_def, ← EReal.coe_ennreal_toReal hX, ← EReal.coe_ennreal_toReal hL,
    ← EReal.coe_ennreal_toReal hS]
  push_cast
  rfl

/-- When the utility and privacy mutual information terms are both finite,
`utilityPrivacyObjective` equals the real coercion of
$\lambda\,(I_P(\phi(X); L))_{\mathbb{R}} - \mu\,(I_P(\phi(X); S))_{\mathbb{R}}$. -/
theorem utilityPrivacyObjective_eq_coe_of_ne_top {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    {lam μ : ℝ} {X : Ω → χ} {L : Ω → ℒ} {S : Ω → 𝒮} {P : Measure Ω} {ϕ : χ → ζ}
    (hL : mutualInfoRV (ϕ ∘ X) L P ≠ ∞) (hS : mutualInfoRV (ϕ ∘ X) S P ≠ ∞) :
    utilityPrivacyObjective lam μ X L S P ϕ =
      ((lam * (mutualInfoRV (ϕ ∘ X) L P).toReal -
        μ * (mutualInfoRV (ϕ ∘ X) S P).toReal : ℝ) : EReal) := by
  rw [utilityPrivacyObjective_def, ← EReal.coe_ennreal_toReal hL,
    ← EReal.coe_ennreal_toReal hS]
  push_cast
  rfl

/-- Under any positive privacy weight $\mu > 0$ and finite task mutual information
$I_P(\phi(X); L) < \infty$, infinite sensitive mutual information leakage
$I_P(\phi(X); S) = \infty$ incurs a $-\infty$ (`⊥`) utility-privacy objective value. -/
theorem utilityPrivacyObjective_eq_bot_of_privacy_top {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    {lam μ : ℝ} {X : Ω → χ} {L : Ω → ℒ} {S : Ω → 𝒮} {P : Measure Ω} {ϕ : χ → ζ}
    (hL : mutualInfoRV (ϕ ∘ X) L P ≠ ∞) (hμ : 0 < μ)
    (hS : mutualInfoRV (ϕ ∘ X) S P = ∞) :
    utilityPrivacyObjective lam μ X L S P ϕ = ⊥ := by
  rw [utilityPrivacyObjective_def, ← EReal.coe_ennreal_toReal hL, ← EReal.coe_mul, hS,
    EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hμ]
  rfl

end Objective

end Papers.arxiv_2608_21380
