module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Geremew, V. S. T. Long,
   N. M. Nam, and A. Solano-Herrera, "Solving Regularized Multifacility Location
   Problems with Unknown Number of Centers via Difference-of-Convex Optimization",
   arXiv:2601.16576 (v1), https://arxiv.org/abs/2601.16576. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2601_16576/README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Papers.arxiv_2601_16576.MinkowskiGauge

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv

/-!
# Regularized Gauge Multifacility Location: Objective, Clustering, and Quadratic DC Component

Data-fidelity and quadratic fusion-penalty functionals, global and local optimal solution sets,
attractive demand sets and tie-broken natural cluster partitions, Hilbert-space subdifferential
calculus rules, and the smooth quadratic convex component `g_μ` with its exact Taylor expansion and
gradient (`arXiv:2601.16576v1`).

## Main declarations

* Objective and minimizer sets: `Papers.arxiv_2601_16576.dataFidelity`,
  `Papers.arxiv_2601_16576.fusionPenalty`,
  `Papers.arxiv_2601_16576.fusionPenalty_eq_quarter_sum_ne`,
  `Papers.arxiv_2601_16576.fusionPenalty_eq_add_erase`,
  `Papers.arxiv_2601_16576.objective`, `Papers.arxiv_2601_16576.optimalValue`,
  `Papers.arxiv_2601_16576.globalMinimizerSet`,
  `Papers.arxiv_2601_16576.localMinimizerSet`.
* Demand sets, attractive sets, and natural clusters:
  `Papers.arxiv_2601_16576.demandSet`, `Papers.arxiv_2601_16576.attractiveSet`,
  `Papers.arxiv_2601_16576.IsAttractive`, `Papers.arxiv_2601_16576.naturalCluster`,
  `Papers.arxiv_2601_16576.clusterIndexSet`,
  `Papers.arxiv_2601_16576.nearestCenterIndices`.
* Hilbert subdifferential calculus (`Optimization.hilbertSubdiff`):
  `Papers.arxiv_2601_16576.add_mem_hilbertSubdiff`,
  `Papers.arxiv_2601_16576.sum_mem_hilbertSubdiff`,
  `Papers.arxiv_2601_16576.smul_mem_hilbertSubdiff`,
  `Papers.arxiv_2601_16576.mem_hilbertSubdiff_of_hasGradientAt`,
  `Papers.arxiv_2601_16576.hilbertSubdiff_eq_singleton_of_hasGradientAt`.
* Quadratic DC convex part `g_μ` and gradient:
  `Papers.arxiv_2601_16576.dataCentroid`, `Papers.arxiv_2601_16576.dcaConvexPart1`,
  `Papers.arxiv_2601_16576.dcaConvexPart`, `Papers.arxiv_2601_16576.dcaConvexGrad`,
  `Papers.arxiv_2601_16576.dcaConvexPart_add_sub`,
  `Papers.arxiv_2601_16576.hasGradientAt_dcaConvexPart`,
  `Papers.arxiv_2601_16576.gradient_dcaConvexPart`.

## Source correspondence

* `\label{maxminn}`,
  `\label{solutionmapping}`: `Papers.arxiv_2601_16576.dataFidelity`,
  `Papers.arxiv_2601_16576.fusionPenalty`,
  `Papers.arxiv_2601_16576.fusionPenalty_eq_add_erase`,
  `Papers.arxiv_2601_16576.objective`, `Papers.arxiv_2601_16576.optimalValue`,
  `Papers.arxiv_2601_16576.globalMinimizerSet`.
* `\label{def1}`, `\label{def:A_l}`: `Papers.arxiv_2601_16576.attractiveSet`,
  `Papers.arxiv_2601_16576.IsAttractive`, `Papers.arxiv_2601_16576.naturalCluster`,
  `Papers.arxiv_2601_16576.naturalCluster_eq_sdiff_biUnion_naturalCluster`.
* `\label{deflocal}`: `Papers.arxiv_2601_16576.localMinimizerSet`,
  `Papers.arxiv_2601_16576.mem_localMinimizerSet_iff_isLocalMin`.
* `\label{def2}`, `\label{indexI}`: `Papers.arxiv_2601_16576.clusterIndexSet`,
  `Papers.arxiv_2601_16576.nearestCenterIndices`,
  `Papers.arxiv_2601_16576.mem_clusterIndexSet_iff_mem_nearestCenterIndices`.
* `\label{gmu}`, `\label{eq:grad_gmu_final}`: `Papers.arxiv_2601_16576.dcaConvexPart`,
  `Papers.arxiv_2601_16576.dataCentroid`, `Papers.arxiv_2601_16576.dcaConvexGrad`,
  `Papers.arxiv_2601_16576.hasGradientAt_dcaConvexPart`,
  `Papers.arxiv_2601_16576.gradient_dcaConvexPart`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_16576

open Set Filter Optimization
open scoped InnerProductSpace Pointwise Topology NNReal

/-! ### 1. Objective, minimizer sets, and clustering sets -/

section DataFidelity
variable {n k d : ℕ} [NeZero k]

/-- Minkowski-gauge data-fidelity term `D(X; A) = ∑ i, min_{ℓ} gauge F (X ℓ - A i)`. -/
noncomputable def dataFidelity (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) : ℝ :=
  ∑ i : Fin n, Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - A i))

theorem dataFidelity_def (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) :
    dataFidelity F A X =
      ∑ i : Fin n, Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - A i)) := by
  rfl

/-- `dataFidelity F A X` is always nonnegative. -/
theorem dataFidelity_nonneg (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) : 0 ≤ dataFidelity F A X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ gauge_nonneg _

/-- Continuity of `dataFidelity F A` for convex `F` with `0 ∈ interior F`. -/
theorem continuous_dataFidelity {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFconv : Convex ℝ F) (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    (A : EuclideanMatrix n d) : Continuous (dataFidelity F A (k := k)) := by
  have hg := continuous_gauge hFconv hF0
  exact continuous_finsetSum _ fun _ _ ↦ Continuous.finset_inf'_apply Finset.univ_nonempty
    fun ℓ _ ↦ hg.comp ((PiLp.continuous_apply 2 _ ℓ).sub continuous_const)

end DataFidelity

section FusionPenalty
variable {k d : ℕ}

/-- Pairwise quadratic fusion penalty `C(X) = (λ n / 2) ∑_{s < t} ‖X s - X t‖ ^ 2`. -/
noncomputable def fusionPenalty (lam : ℝ) (n : ℕ) (X : EuclideanMatrix k d) : ℝ :=
  (lam * (n : ℝ) / 2) *
    ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2), ‖X p.1 - X p.2‖ ^ 2

theorem fusionPenalty_def (lam : ℝ) (n : ℕ) (X : EuclideanMatrix k d) :
    fusionPenalty lam n X =
      (lam * (n : ℝ) / 2) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2), ‖X p.1 - X p.2‖ ^ 2 := by rfl

/-- For `0 ≤ lam`, `fusionPenalty lam n X` is nonnegative. -/
theorem fusionPenalty_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) (X : EuclideanMatrix k d) :
    0 ≤ fusionPenalty lam n X :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =] theorem fusionPenalty_zero_left (n : ℕ) (X : EuclideanMatrix k d) :
    fusionPenalty 0 n X = 0 := by simp [fusionPenalty]

@[simp, grind =] theorem fusionPenalty_zero_nat (lam : ℝ) (X : EuclideanMatrix k d) :
    fusionPenalty lam 0 X = 0 := by simp [fusionPenalty]

/-- Continuity of `fusionPenalty lam n` on `EuclideanMatrix k d`. -/
theorem continuous_fusionPenalty (lam : ℝ) (n : ℕ) :
    Continuous (fusionPenalty lam n (k := k) (d := d)) :=
  continuous_const.mul <| continuous_finsetSum _ fun p _ ↦
    (((PiLp.continuous_apply 2 _ p.1).sub (PiLp.continuous_apply 2 _ p.2)).norm).pow 2

/-- Ordered-pair rewriting of `fusionPenalty` over `p.1 ≠ p.2` with prefactor `lam * n / 4`. -/
theorem fusionPenalty_eq_quarter_sum_ne (lam : ℝ) (n : ℕ) (X : EuclideanMatrix k d) :
    fusionPenalty lam n X =
      (lam * (n : ℝ) / 4) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2), ‖X p.1 - X p.2‖ ^ 2 := by
  set Slt := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)
  set Sgt := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.2 < p.1)
  set Sne := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2)
  have hdisj : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : Sne = Slt ∪ Sgt := by
    ext p; simp only [Sne, Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, ne_iff_lt_or_gt]
  have hswap : ∑ p ∈ Sgt, ‖X p.1 - X p.2‖ ^ 2 = ∑ p ∈ Slt, ‖X p.1 - X p.2‖ ^ 2 :=
    Finset.sum_equiv (Equiv.prodComm (Fin k) (Fin k))
      (fun p ↦ by simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap])
      (fun p _ ↦ by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, norm_sub_rev])
  rw [fusionPenalty, show ∑ p ∈ Sne, ‖X p.1 - X p.2‖ ^ 2 = 2 * ∑ p ∈ Slt, ‖X p.1 - X p.2‖ ^ 2 by
    rw [hunion, Finset.sum_union hdisj, hswap, two_mul]]; ring

/-- Decomposition of `fusionPenalty lam n X` isolating all pairs incident to center `ℓ : Fin k`. -/
theorem fusionPenalty_eq_add_erase (lam : ℝ) (n : ℕ) (X : EuclideanMatrix k d) (ℓ : Fin k) :
    fusionPenalty lam n X =
      (lam * (n : ℝ) / 2) * ∑ j ∈ Finset.univ.erase ℓ, ‖X ℓ - X j‖ ^ 2 +
      (lam * (n : ℝ) / 2) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ p.1 ≠ ℓ ∧ p.2 ≠ ℓ),
          ‖X p.1 - X p.2‖ ^ 2 := by
  set Slt := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)
  set Sinc := Slt.filter (fun p : Fin k × Fin k ↦ p.1 = ℓ ∨ p.2 = ℓ)
  set Srem := Slt.filter (fun p : Fin k × Fin k ↦ ¬ (p.1 = ℓ ∨ p.2 = ℓ))
  have hsplit := (Finset.sum_filter_add_sum_filter_not Slt
    (fun p : Fin k × Fin k ↦ p.1 = ℓ ∨ p.2 = ℓ) (fun p ↦ ‖X p.1 - X p.2‖ ^ 2)).symm
  have hrem_eq : Srem = Finset.univ.filter
      (fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ p.1 ≠ ℓ ∧ p.2 ≠ ℓ) := by
    ext p; simp only [Srem, Slt, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
  let e1 : Fin k ↪ Fin k × Fin k := ⟨fun j ↦ (ℓ, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let e2 : Fin k ↪ Fin k × Fin k := ⟨fun j ↦ (j, ℓ), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  set J1 := Finset.univ.filter (fun j : Fin k ↦ ℓ < j)
  set J2 := Finset.univ.filter (fun j : Fin k ↦ j < ℓ)
  have hinc_eq : Sinc = J1.map e1 ∪ J2.map e2 := by
    ext ⟨a, b⟩
    simp only [Sinc, Slt, J1, J2, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨hab, h | h⟩
      · subst h; exact Or.inl ⟨b, hab, rfl⟩
      · subst h; exact Or.inr ⟨a, hab, rfl⟩
    · rintro (⟨j, hj, heq⟩ | ⟨j, hj, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hj, Or.inl rfl⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hj, Or.inr rfl⟩
  have hmap_disj : Disjoint (J1.map e1) (J2.map e2) := by
    rw [Finset.disjoint_left]; rintro _ hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨j1, hj1, heq1⟩
    rcases Finset.mem_map.mp hp2 with ⟨j2, _, heq2⟩
    exact lt_irrefl ℓ ((Finset.mem_filter.mp hj1).2.trans_eq (Prod.mk.inj (heq1.trans heq2.symm)).2)
  have hjdisj : Disjoint J1 J2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have herase : Finset.univ.erase ℓ = J1 ∪ J2 := by
    ext j; simp only [J1, J2, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true, Finset.mem_union, ne_iff_lt_or_gt, or_comm]
  have hinc_sum : ∑ p ∈ Sinc, ‖X p.1 - X p.2‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase ℓ, ‖X ℓ - X j‖ ^ 2 := by
    rw [hinc_eq, Finset.sum_union hmap_disj, Finset.sum_map, Finset.sum_map, herase,
      Finset.sum_union hjdisj]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖X j - X ℓ‖ ^ 2 = ‖X ℓ - X j‖ ^ 2; rw [norm_sub_rev]
  rw [fusionPenalty, hsplit]
  change (lam * (n : ℝ) / 2) * (∑ p ∈ Sinc, ‖X p.1 - X p.2‖ ^ 2 +
    ∑ p ∈ Srem, ‖X p.1 - X p.2‖ ^ 2) = _
  rw [hinc_sum, hrem_eq, mul_add]

end FusionPenalty

section Objective
variable {n k d : ℕ} [NeZero k]

/-- Regularized multifacility objective `f(X; A) = dataFidelity F A X + fusionPenalty lam n X`. -/
noncomputable def objective (F : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) : ℝ :=
  dataFidelity F A X + fusionPenalty lam n X

theorem objective_def (F : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) :
    objective F lam A X = dataFidelity F A X + fusionPenalty lam n X := by rfl

/-- For `0 ≤ lam`, `objective F lam A X` is nonnegative. -/
theorem objective_nonneg (F : Set (EuclideanSpace ℝ (Fin d)))
    {lam : ℝ} (hlam : 0 ≤ lam) (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) :
    0 ≤ objective F lam A X :=
  add_nonneg (dataFidelity_nonneg F A X) (fusionPenalty_nonneg hlam n X)

/-- Continuity of `objective F lam A` for convex `F` with `0 ∈ interior F`. -/
theorem continuous_objective {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFconv : Convex ℝ F) (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    (lam : ℝ) (A : EuclideanMatrix n d) : Continuous (objective F lam A (k := k)) :=
  (continuous_dataFidelity hFconv hF0 A).add (continuous_fusionPenalty lam n)

end Objective

section Minimizers
variable {n d : ℕ}

/-- Optimal value function `V(A) = inf_{X} objective F lam A X`. -/
noncomputable def optimalValue (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (k : ℕ) [NeZero k] (A : EuclideanMatrix n d) : ℝ :=
  sInf (Set.range (objective F lam A (k := k)))

theorem optimalValue_def (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (k : ℕ) [NeZero k] (A : EuclideanMatrix n d) :
    optimalValue F lam k A = sInf (Set.range (objective F lam A (k := k))) := by rfl

/-- For `0 ≤ lam`, the range of `objective F lam A` is bounded below. -/
theorem bddBelow_range_objective (F : Set (EuclideanSpace ℝ (Fin d)))
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) [NeZero k] (A : EuclideanMatrix n d) :
    BddBelow (Set.range (objective F lam A (k := k))) :=
  ⟨0, by rintro _ ⟨X, rfl⟩; exact objective_nonneg F hlam A X⟩

/-- For `0 ≤ lam`, `optimalValue F lam k A ≤ objective F lam A X` for all `X`. -/
theorem optimalValue_le_objective (F : Set (EuclideanSpace ℝ (Fin d)))
    {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} [NeZero k] (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) : optimalValue F lam k A ≤ objective F lam A X :=
  csInf_le (bddBelow_range_objective F hlam k A) ⟨X, rfl⟩

/-- For `0 ≤ lam`, `optimalValue F lam k A` is nonnegative. -/
theorem optimalValue_nonneg (F : Set (EuclideanSpace ℝ (Fin d)))
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) [NeZero k] (A : EuclideanMatrix n d) :
    0 ≤ optimalValue F lam k A := by
  refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨X, rfl⟩; exact objective_nonneg F hlam A X

/-- Greatest-lower-bound characterization of `optimalValue F lam k A` for `0 ≤ lam`. -/
theorem le_optimalValue_iff (F : Set (EuclideanSpace ℝ (Fin d)))
    {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} [NeZero k] (A : EuclideanMatrix n d) {c : ℝ} :
    c ≤ optimalValue F lam k A ↔ ∀ X : EuclideanMatrix k d, c ≤ objective F lam A X := by
  rw [optimalValue, le_csInf_iff (bddBelow_range_objective F hlam k A) (Set.range_nonempty _),
    forall_mem_range]

/-- Set `S(A)` of global optimal solutions attaining `optimalValue F lam k A`. -/
@[expose] def globalMinimizerSet (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (k : ℕ) [NeZero k] (A : EuclideanMatrix n d) : Set (EuclideanMatrix k d) :=
  {X | objective F lam A X = optimalValue F lam k A}

theorem globalMinimizerSet_def (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (k : ℕ) [NeZero k] (A : EuclideanMatrix n d) :
    globalMinimizerSet F lam k A = {X | objective F lam A X = optimalValue F lam k A} := by rfl
@[simp, grind =] theorem mem_globalMinimizerSet_iff {F : Set (EuclideanSpace ℝ (Fin d))} {lam : ℝ}
    {k : ℕ} [NeZero k] {A : EuclideanMatrix n d} {X : EuclideanMatrix k d} :
    X ∈ globalMinimizerSet F lam k A ↔ objective F lam A X = optimalValue F lam k A := by rfl

/-- For `0 ≤ lam`, `X ∈ globalMinimizerSet F lam k A` iff `X` minimizes `objective F lam A`. -/
theorem mem_globalMinimizerSet_iff_forall_le {F : Set (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} [NeZero k] {A : EuclideanMatrix n d}
    {X : EuclideanMatrix k d} :
    X ∈ globalMinimizerSet F lam k A ↔
      ∀ Y : EuclideanMatrix k d, objective F lam A X ≤ objective F lam A Y := by
  rw [mem_globalMinimizerSet_iff, le_antisymm_iff,
    and_iff_left (optimalValue_le_objective F hlam A X), le_optimalValue_iff F hlam A]

/-- For `0 ≤ lam`, `X ∈ globalMinimizerSet F lam k A` iff `IsMinOn` on `Set.univ` holds. -/
theorem mem_globalMinimizerSet_iff_isMinOn {F : Set (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} [NeZero k] {A : EuclideanMatrix n d}
    {X : EuclideanMatrix k d} :
    X ∈ globalMinimizerSet F lam k A ↔ IsMinOn (objective F lam A) Set.univ X := by
  rw [mem_globalMinimizerSet_iff_forall_le hlam, isMinOn_univ_iff]

/-- Set `S_loc` of local optimal solutions with respect to row-wise Euclidean neighborhoods. -/
def localMinimizerSet (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (k : ℕ) [NeZero k] (A : EuclideanMatrix n d) : Set (EuclideanMatrix k d) :=
  {Xbar | ∃ ε > 0, ∀ X : EuclideanMatrix k d,
    (∀ ℓ : Fin k, ‖X ℓ - Xbar ℓ‖ < ε) → objective F lam A Xbar ≤ objective F lam A X}

theorem localMinimizerSet_def (F : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (k : ℕ) [NeZero k] (A : EuclideanMatrix n d) :
    localMinimizerSet F lam k A =
      {Xbar | ∃ ε > 0, ∀ X : EuclideanMatrix k d,
        (∀ ℓ : Fin k, ‖X ℓ - Xbar ℓ‖ < ε) → objective F lam A Xbar ≤ objective F lam A X} := by rfl
@[simp, grind =] theorem mem_localMinimizerSet_iff {F : Set (EuclideanSpace ℝ (Fin d))} {lam : ℝ}
    {k : ℕ} [NeZero k] {A : EuclideanMatrix n d} {Xbar : EuclideanMatrix k d} :
    Xbar ∈ localMinimizerSet F lam k A ↔
      ∃ ε > 0, ∀ X : EuclideanMatrix k d,
        (∀ ℓ : Fin k, ‖X ℓ - Xbar ℓ‖ < ε) → objective F lam A Xbar ≤ objective F lam A X := by
  rfl

/-- Equivalence between `Xbar ∈ localMinimizerSet F lam k A` and topological `IsLocalMin`. -/
theorem mem_localMinimizerSet_iff_isLocalMin {F : Set (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} {k : ℕ} [NeZero k] {A : EuclideanMatrix n d} {Xbar : EuclideanMatrix k d} :
    Xbar ∈ localMinimizerSet F lam k A ↔ IsLocalMin (objective F lam A) Xbar := by
  rw [mem_localMinimizerSet_iff, IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
  refine ⟨fun ⟨ε, hε, hmin⟩ ↦ ⟨ε, hε, fun {X} hX ↦ hmin X fun ℓ ↦ ?_⟩, fun ⟨δ, hδ, hmin⟩ ↦ ?_⟩
  · rw [dist_eq_norm] at hX; exact (norm_row_le_norm (X - Xbar) ℓ).trans_lt hX
  · have hk_pos : 0 < Real.sqrt (k : ℝ) + 1 := by positivity
    set ε := δ / (Real.sqrt (k : ℝ) + 1)
    have hε_pos : 0 < ε := div_pos hδ hk_pos
    refine ⟨ε, hε_pos, fun X hX ↦ hmin ?_⟩
    have hsq : ‖X - Xbar‖ ^ 2 ≤ (Real.sqrt (k : ℝ) * ε) ^ 2 := by
      rw [norm_sq_euclideanMatrix, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ (fun ℓ : Fin k ↦ ‖(X - Xbar) ℓ‖ ^ 2) (ε ^ 2)
          fun ℓ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hX ℓ).le 2
    have hnorm : ‖X - Xbar‖ ≤ Real.sqrt (k : ℝ) * ε := by
      have hnn : 0 ≤ Real.sqrt (k : ℝ) * ε := by positivity
      nlinarith [sq_nonneg (‖X - Xbar‖ - Real.sqrt (k : ℝ) * ε), norm_nonneg (X - Xbar)]
    rw [dist_eq_norm]
    calc ‖X - Xbar‖ ≤ Real.sqrt (k : ℝ) * ε := hnorm
      _ < (Real.sqrt (k : ℝ) + 1) * ε := by nlinarith
      _ = δ := mul_div_cancel₀ δ hk_pos.ne'

/-- For `0 ≤ lam`, every global minimizer is a local minimizer. -/
theorem globalMinimizerSet_subset_localMinimizerSet (F : Set (EuclideanSpace ℝ (Fin d)))
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) [NeZero k] (A : EuclideanMatrix n d) :
    globalMinimizerSet F lam k A ⊆ localMinimizerSet F lam k A := by
  intro Xbar hXbar; rw [mem_localMinimizerSet_iff_isLocalMin]
  exact ((mem_globalMinimizerSet_iff_isMinOn hlam).mp hXbar).isLocalMin univ_mem

end Minimizers

section Clustering

/-- Set `{A 0, …, A (n - 1)}` of demand points represented by `A : EuclideanMatrix n d`. -/
def demandSet {n d : ℕ} (A : EuclideanMatrix n d) : Set (EuclideanSpace ℝ (Fin d)) := Set.range A

theorem demandSet_def {n d : ℕ} (A : EuclideanMatrix n d) : demandSet A = Set.range A := by rfl
@[simp, grind =] theorem mem_demandSet_iff {n d : ℕ} {A : EuclideanMatrix n d}
    {a : EuclideanSpace ℝ (Fin d)} : a ∈ demandSet A ↔ ∃ i : Fin n, A i = a := Set.mem_range

section Centers
variable {n k d : ℕ} [NeZero k]

/-- Attractive demand subset `A_ℓ(X)` of demand points closest to center `X ℓ` in `gauge F`. -/
def attractiveSet (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) (ℓ : Fin k) : Set (EuclideanSpace ℝ (Fin d)) :=
  {a ∈ demandSet A | gauge F (X ℓ - a) =
    Finset.univ.inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (X r - a))}

theorem attractiveSet_def (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) (ℓ : Fin k) :
    attractiveSet F A X ℓ =
      {a ∈ demandSet A | gauge F (X ℓ - a) =
        Finset.univ.inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (X r - a))} := by rfl
@[simp, grind =] theorem mem_attractiveSet_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {X : EuclideanMatrix k d} {ℓ : Fin k}
    {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ attractiveSet F A X ℓ ↔ a ∈ demandSet A ∧
      gauge F (X ℓ - a) =
        Finset.univ.inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (X r - a)) := by rfl

/-- Membership of `A i` in `attractiveSet F A X ℓ`. -/
theorem apply_mem_attractiveSet_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {X : EuclideanMatrix k d} {ℓ : Fin k} {i : Fin n} :
    A i ∈ attractiveSet F A X ℓ ↔
      gauge F (X ℓ - A i) =
        Finset.univ.inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (X r - A i)) := by
  simp only [mem_attractiveSet_iff, mem_demandSet_iff, exists_apply_eq_apply, true_and]

/-- Center `X ℓ` is attractive with respect to `A` if `attractiveSet F A X ℓ` is nonempty. -/
def IsAttractive (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) (ℓ : Fin k) : Prop := (attractiveSet F A X ℓ).Nonempty

theorem isAttractive_def (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) (ℓ : Fin k) :
    IsAttractive F A X ℓ = (attractiveSet F A X ℓ).Nonempty := by rfl
@[simp, grind =] theorem isAttractive_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {X : EuclideanMatrix k d} {ℓ : Fin k} :
    IsAttractive F A X ℓ ↔ (attractiveSet F A X ℓ).Nonempty := by rfl

/-- Natural cluster `A^ℓ` associated with `X`, assigning ties to the smallest center index. -/
def naturalCluster (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) (ℓ : Fin k) : Set (EuclideanSpace ℝ (Fin d)) :=
  attractiveSet F A X ℓ \ ⋃ (q : Fin k) (_ : q < ℓ), attractiveSet F A X q

theorem naturalCluster_def (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) (ℓ : Fin k) :
    naturalCluster F A X ℓ =
      attractiveSet F A X ℓ \ ⋃ (q : Fin k) (_ : q < ℓ), attractiveSet F A X q := by rfl

/-- Pointwise membership characterization of `naturalCluster F A X ℓ`. -/
theorem mem_naturalCluster_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {X : EuclideanMatrix k d} {ℓ : Fin k}
    {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ naturalCluster F A X ℓ ↔
      a ∈ attractiveSet F A X ℓ ∧ ∀ q : Fin k, q < ℓ → a ∉ attractiveSet F A X q := by
  simp only [naturalCluster, Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]

/-- Recursive presentation `A^ℓ = A_ℓ(X) \ ⋃_{q < ℓ} A^q` of the natural clusters. -/
theorem naturalCluster_eq_sdiff_biUnion_naturalCluster (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) (ℓ : Fin k) :
    naturalCluster F A X ℓ =
      attractiveSet F A X ℓ \ ⋃ (q : Fin k) (_ : q < ℓ), naturalCluster F A X q := by
  classical
  rw [naturalCluster_def]; congr 1; ext a; simp only [mem_iUnion, exists_prop]
  refine ⟨?_, fun ⟨q, hq_lt, haq⟩ ↦ ⟨q, hq_lt, (mem_naturalCluster_iff.mp haq).1⟩⟩
  rintro ⟨q, hq_lt, haq⟩
  let S : Finset (Fin k) := Finset.univ.filter (fun r : Fin k ↦ a ∈ attractiveSet F A X r)
  have hSne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, haq⟩⟩
  let q₀ : Fin k := S.min' hSne
  have hq₀_le : q₀ ≤ q := Finset.min'_le S q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, haq⟩)
  exact ⟨q₀, lt_of_le_of_lt hq₀_le hq_lt, mem_naturalCluster_iff.mpr
    ⟨(Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun r hr ha_r ↦
      hr.not_ge (Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, ha_r⟩))⟩⟩

/-- The natural clusters `naturalCluster F A X ℓ` are pairwise disjoint across `ℓ : Fin k`. -/
theorem pairwise_disjoint_naturalCluster (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) :
    Pairwise (Function.onFun Disjoint (naturalCluster F A X)) := by
  intro ℓ₁ ℓ₂ hne; rw [Function.onFun, Set.disjoint_left]; intro a h₁ h₂
  rw [mem_naturalCluster_iff] at h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.2 ℓ₁ hlt h₁.1
  · exact h₁.2 ℓ₂ hgt h₂.1

/-- The union of all natural clusters equals `demandSet A`. -/
theorem iUnion_naturalCluster_eq_demandSet (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) :
    (⋃ ℓ : Fin k, naturalCluster F A X ℓ) = demandSet A := by
  classical
  ext a; simp only [mem_iUnion]
  refine ⟨fun ⟨_, ha⟩ ↦ ((mem_naturalCluster_iff.mp ha).1).1, fun ha ↦ ?_⟩
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (X r - a))
  let S : Finset (Fin k) := Finset.univ.filter (fun s : Fin k ↦ a ∈ attractiveSet F A X s)
  have hSne : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨ha, hr.symm⟩⟩⟩
  exact ⟨S.min' hSne, mem_naturalCluster_iff.mpr
    ⟨(Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun q hq haq ↦
      hq.not_ge (Finset.min'_le S q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, haq⟩))⟩⟩

/-- Index set `I_ℓ(X) = {i : Fin n | A i ∈ attractiveSet F A X ℓ}` of points attracted to `ℓ`. -/
noncomputable def clusterIndexSet (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) (ℓ : Fin k) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i : Fin n ↦ A i ∈ attractiveSet F A X ℓ)

@[simp, grind =] theorem mem_clusterIndexSet_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {X : EuclideanMatrix k d} {ℓ : Fin k} {i : Fin n} :
    i ∈ clusterIndexSet F A X ℓ ↔ A i ∈ attractiveSet F A X ℓ := by
  classical simp [clusterIndexSet]
theorem clusterIndexSet_def (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) (ℓ : Fin k) :
    (clusterIndexSet F A X ℓ : Set (Fin n)) = {i : Fin n | A i ∈ attractiveSet F A X ℓ} := by
  ext i; simp

/-- The set image of `clusterIndexSet F A X ℓ` under `A` equals `attractiveSet F A X ℓ`. -/
theorem image_coe_clusterIndexSet_eq_attractiveSet (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) (ℓ : Fin k) :
    A '' (clusterIndexSet F A X ℓ : Set (Fin n)) = attractiveSet F A X ℓ := by
  ext a; simp only [mem_image, Finset.mem_coe, mem_clusterIndexSet_iff]
  refine ⟨fun ⟨i, hai, heq⟩ ↦ heq ▸ hai, fun ha ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_demandSet_iff.mp ha.1; exact ⟨i, ha, rfl⟩

/-- The `Finset.image` coercion of `clusterIndexSet F A X ℓ` equals `attractiveSet F A X ℓ`. -/
theorem coe_image_clusterIndexSet_eq_attractiveSet [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (F : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) (ℓ : Fin k) :
    ((clusterIndexSet F A X ℓ).image A : Set (EuclideanSpace ℝ (Fin d))) =
      attractiveSet F A X ℓ := by
  rw [Finset.coe_image, image_coe_clusterIndexSet_eq_attractiveSet]

/-- Index set `L_i(X) = {ℓ : Fin k | A i ∈ attractiveSet F A X ℓ}` of nearest centers to `A i`. -/
noncomputable def nearestCenterIndices (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) (i : Fin n) : Finset (Fin k) := by
  classical exact Finset.univ.filter (fun ℓ : Fin k ↦ A i ∈ attractiveSet F A X ℓ)

@[simp, grind =] theorem mem_nearestCenterIndices_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {X : EuclideanMatrix k d} {i : Fin n} {ℓ : Fin k} :
    ℓ ∈ nearestCenterIndices F A X i ↔ A i ∈ attractiveSet F A X ℓ := by
  classical simp [nearestCenterIndices]
theorem nearestCenterIndices_def (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) (i : Fin n) :
    (nearestCenterIndices F A X i : Set (Fin k)) = {ℓ : Fin k | A i ∈ attractiveSet F A X ℓ} := by
  ext ℓ; simp

/-- Duality equivalence `i ∈ I_ℓ(X) ↔ ℓ ∈ L_i(X)`. -/
theorem mem_clusterIndexSet_iff_mem_nearestCenterIndices {F : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanMatrix n d} {X : EuclideanMatrix k d} {ℓ : Fin k} {i : Fin n} :
    i ∈ clusterIndexSet F A X ℓ ↔ ℓ ∈ nearestCenterIndices F A X i := by
  rw [mem_clusterIndexSet_iff, mem_nearestCenterIndices_iff]

/-- Every demand point `A i` has at least one nearest center (`L_i(X)` is nonempty). -/
theorem nonempty_nearestCenterIndices (F : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) (i : Fin n) :
    (nearestCenterIndices F A X i).Nonempty := by
  obtain ⟨ℓ, _, hℓ⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r : Fin k ↦ gauge F (X r - A i))
  exact ⟨ℓ, mem_nearestCenterIndices_iff.mpr (apply_mem_attractiveSet_iff.mpr hℓ.symm)⟩

end Centers
end Clustering

/-! ### 2. Hilbert subdifferential calculus (`Optimization.hilbertSubdiff`) -/

section HilbertSubdifferential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sum inclusion `∂φ₁(x) + ∂φ₂(x) ⊆ ∂(φ₁ + φ₂)(x)` for `Optimization.hilbertSubdiff`. -/
theorem add_mem_hilbertSubdiff {φ₁ φ₂ : H → ℝ} {x v₁ v₂ : H}
    (hv₁ : v₁ ∈ hilbertSubdiff φ₁ x) (hv₂ : v₂ ∈ hilbertSubdiff φ₂ x) :
    v₁ + v₂ ∈ hilbertSubdiff (fun z ↦ φ₁ z + φ₂ z) x := by
  rw [mem_hilbertSubdiff_iff] at hv₁ hv₂ ⊢
  intro z; rw [inner_add_left]; linarith [hv₁ z, hv₂ z]

/-- Finite-sum inclusion `(∑ i ∈ s, v i) ∈ hilbertSubdiff (fun z ↦ ∑ i ∈ s, φ i z) x`. -/
theorem sum_mem_hilbertSubdiff {ι : Type*} (s : Finset ι) {φ : ι → H → ℝ} {x : H} {v : ι → H}
    (hv : ∀ i ∈ s, v i ∈ hilbertSubdiff (φ i) x) :
    (∑ i ∈ s, v i) ∈ hilbertSubdiff (fun z ↦ ∑ i ∈ s, φ i z) x := by
  rw [mem_hilbertSubdiff_iff]; intro z; rw [sum_inner]
  calc (∑ i ∈ s, φ i x) + ∑ i ∈ s, ⟪v i, z - x⟫_ℝ
      = ∑ i ∈ s, (φ i x + ⟪v i, z - x⟫_ℝ) := Finset.sum_add_distrib.symm
    _ ≤ ∑ i ∈ s, φ i z := Finset.sum_le_sum fun i hi ↦ mem_hilbertSubdiff_iff.mp (hv i hi) z

/-- Nonnegative scalar multiplication rule for `Optimization.hilbertSubdiff`. -/
theorem smul_mem_hilbertSubdiff {φ : H → ℝ} {x v : H} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ hilbertSubdiff φ x) : c • v ∈ hilbertSubdiff (fun z ↦ c * φ z) x := by
  rw [mem_hilbertSubdiff_iff] at hv ⊢
  intro z; rw [real_inner_smul_left]; nlinarith [hv z]

section Complete
variable [CompleteSpace H]

/-- If `φ` is convex on `Set.univ` and has gradient `g` at `x`, then `g ∈ hilbertSubdiff φ x`. -/
theorem mem_hilbertSubdiff_of_hasGradientAt {φ : H → ℝ} {g x : H}
    (hg : HasGradientAt φ g x) (hconv : ConvexOn ℝ Set.univ φ) : g ∈ hilbertSubdiff φ x := by
  rw [mem_hilbertSubdiff_iff]; intro z
  have hseg : ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ ↦ φ (AffineMap.lineMap x z t)) :=
    (hconv.comp_affineMap (AffineMap.lineMap x z)).subset (subset_univ _) (convex_Icc 0 1)
  have hderiv : HasDerivAt (fun t : ℝ ↦ φ (AffineMap.lineMap x z t)) ⟪g, z - x⟫_ℝ 0 := by
    have hd : HasFDerivAt φ (InnerProductSpace.toDual ℝ H g) (AffineMap.lineMap x z (0 : ℝ)) := by
      simpa only [AffineMap.lineMap_apply_zero] using hg.hasFDerivAt
    have hc := hd.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
    rwa [InnerProductSpace.toDual_apply_apply] at hc
  have hslope := hseg.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv
  rw [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, div_one] at hslope
  linarith

/-- For `φ` convex on `Set.univ` with gradient `g` at `x`, `hilbertSubdiff φ x = {g}`. -/
theorem hilbertSubdiff_eq_singleton_of_hasGradientAt {φ : H → ℝ} {g x : H}
    (hconv : ConvexOn ℝ Set.univ φ) (hg : HasGradientAt φ g x) : hilbertSubdiff φ x = {g} := by
  refine Subset.antisymm (fun v hv ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr (mem_hilbertSubdiff_of_hasGradientAt hg hconv))
  refine ext_inner_right ℝ fun w ↦ ?_
  have hmin : IsLocalMin (fun t : ℝ ↦ φ (x + t • w) - t * ⟪v, w⟫_ℝ) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hsub := mem_hilbertSubdiff_iff.mp hv (x + t • w)
    simp only [add_sub_cancel_left, real_inner_smul_right] at hsub
    simp only [zero_smul, add_zero, zero_mul, sub_zero]; linarith
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hline : HasDerivAt (fun t : ℝ ↦ φ (x + t • w)) ⟪g, w⟫_ℝ 0 := by
    have hd : HasFDerivAt φ (InnerProductSpace.toDual ℝ H g) (x + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hg.hasFDerivAt
    have hc := hd.comp_hasDerivAt 0 hpath
    rwa [InnerProductSpace.toDual_apply_apply] at hc
  have hlin : HasDerivAt (fun t : ℝ ↦ t * ⟪v, w⟫_ℝ) ⟪v, w⟫_ℝ 0 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const ⟪v, w⟫_ℝ
  linarith [hmin.hasDerivAt_eq_zero (hline.sub hlin)]

end Complete
end HilbertSubdifferential

/-! ### 3. Quadratic convex component `g_μ` and its gradient -/

section QuadraticConvexPart
variable {n k d : ℕ}

/-- Centroid `Ā = (1 / n) • ∑ i, A i` of the demand points `A : EuclideanMatrix n d`. -/
noncomputable def dataCentroid (A : EuclideanMatrix n d) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, A i

theorem dataCentroid_def (A : EuclideanMatrix n d) :
    dataCentroid A = (n : ℝ)⁻¹ • ∑ i : Fin n, A i := by rfl

/-- First quadratic term `g_μ^{(1)}(X) = (1 / (2 μ)) ∑ i, ∑ ℓ, ‖X ℓ - A i‖ ^ 2`. -/
noncomputable def dcaConvexPart1 (mu : ℝ) (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) : ℝ :=
  (1 / (2 * mu)) * ∑ i : Fin n, ∑ ℓ : Fin k, ‖X ℓ - A i‖ ^ 2

theorem dcaConvexPart1_def (mu : ℝ) (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) :
    dcaConvexPart1 mu A X = (1 / (2 * mu)) * ∑ i : Fin n, ∑ ℓ : Fin k, ‖X ℓ - A i‖ ^ 2 := by rfl

/-- Smoothed DC quadratic convex component `g_μ(X) = g_μ^{(1)}(X) + fusionPenalty lam n X`. -/
noncomputable def dcaConvexPart (lam mu : ℝ) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) : ℝ :=
  dcaConvexPart1 mu A X + fusionPenalty lam n X

theorem dcaConvexPart_def (lam mu : ℝ) (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) :
    dcaConvexPart lam mu A X =
      (1 / (2 * mu)) * ∑ i : Fin n, ∑ ℓ : Fin k, ‖X ℓ - A i‖ ^ 2 + fusionPenalty lam n X := by rfl

/-- Explicit row-wise gradient vector field `∇g_μ(X)` on `EuclideanMatrix k d`. -/
noncomputable def dcaConvexGrad (lam mu : ℝ) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) : EuclideanMatrix k d :=
  WithLp.toLp 2 fun p : Fin k ↦
    ((n : ℝ) / mu) • (X p - dataCentroid A) +
      (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (X p - X j)

theorem dcaConvexGrad_def (lam mu : ℝ) (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) :
    dcaConvexGrad lam mu A X =
      WithLp.toLp 2 fun p : Fin k ↦
        ((n : ℝ) / mu) • (X p - dataCentroid A) +
          (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (X p - X j) := by rfl

@[simp, grind =] theorem dcaConvexGrad_apply (lam mu : ℝ) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) (p : Fin k) :
    dcaConvexGrad lam mu A X p =
      ((n : ℝ) / mu) • (X p - dataCentroid A) +
        (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (X p - X j) := by rfl

private lemma sum_sub_dataCentroid (mu : ℝ) (A : EuclideanMatrix n d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((n : ℝ) / mu) • (x - dataCentroid A) = mu⁻¹ • ∑ i : Fin n, (x - A i) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hempty : IsEmpty (Fin 0) := Fin.isEmpty
    simp [dataCentroid]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n x, dataCentroid, smul_sub, smul_sub, smul_smul, smul_smul]
    congr 1
    · rw [div_eq_inv_mul]
    · congr 1; field_simp [hn']

private lemma dcaConvexPart1_add_sub (mu : ℝ) (A : EuclideanMatrix n d)
    (X H : EuclideanMatrix k d) :
    dcaConvexPart1 mu A (X + H) - dcaConvexPart1 mu A X =
      (∑ p : Fin k, ⟪((n : ℝ) / mu) • (X p - dataCentroid A), H p⟫_ℝ) +
        ((n : ℝ) / (2 * mu)) * ‖H‖ ^ 2 := by
  have hexp : ∀ (i : Fin n) (p : Fin k),
      ‖(X + H) p - A i‖ ^ 2 - ‖X p - A i‖ ^ 2 = 2 * ⟪X p - A i, H p⟫_ℝ + ‖H p‖ ^ 2 := fun i p ↦ by
    have hvec : (X + H) p - A i = (X p - A i) + H p := by change X p + H p - A i = _; abel
    rw [hvec, norm_add_sq_real]; ring
  rw [dcaConvexPart1_def, dcaConvexPart1_def, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, hexp, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i p ↦ 2 * ⟪X p - A i, H p⟫_ℝ),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← norm_sq_euclideanMatrix]
  have hlin : (1 / (2 * mu)) * ∑ p : Fin k, ∑ i : Fin n, 2 * ⟪X p - A i, H p⟫_ℝ =
      ∑ p : Fin k, ⟪((n : ℝ) / mu) • (X p - dataCentroid A), H p⟫_ℝ := by
    rcases eq_or_ne mu 0 with rfl | hmu
    · simp
    · have hrow : ∀ p : Fin k, ∑ i : Fin n, 2 * ⟪X p - A i, H p⟫_ℝ =
          2 * mu * ⟪((n : ℝ) / mu) • (X p - dataCentroid A), H p⟫_ℝ := by
        intro p
        rw [← Finset.mul_sum, ← sum_inner, sum_sub_dataCentroid mu A, real_inner_smul_left]
        field_simp [hmu]
      simp_rw [hrow, ← Finset.mul_sum]
      field_simp [hmu]
  rw [mul_add, hlin]; ring

private lemma fusionPenalty_add_sub (lam : ℝ) (n : ℕ) (X H : EuclideanMatrix k d) :
    fusionPenalty lam n (X + H) - fusionPenalty lam n X =
      (∑ p : Fin k, ⟪(lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (X p - X j), H p⟫_ℝ) +
        fusionPenalty lam n H := by
  set Sne := Finset.univ.filter (fun q : Fin k × Fin k ↦ q.1 ≠ q.2)
  have hexp : ∀ q : Fin k × Fin k,
      ‖(X + H) q.1 - (X + H) q.2‖ ^ 2 - ‖X q.1 - X q.2‖ ^ 2 =
        2 * ⟪X q.1 - X q.2, H q.1⟫_ℝ - 2 * ⟪X q.1 - X q.2, H q.2⟫_ℝ + ‖H q.1 - H q.2‖ ^ 2 := by
    intro q
    have hvec : (X + H) q.1 - (X + H) q.2 = (X q.1 - X q.2) + (H q.1 - H q.2) := by
      change (X q.1 + H q.1) - (X q.2 + H q.2) = _; abel
    rw [hvec, norm_add_sq_real, inner_sub_right]; ring
  have hswap : ∑ q ∈ Sne, 2 * ⟪X q.1 - X q.2, H q.2⟫_ℝ =
      -∑ q ∈ Sne, 2 * ⟪X q.1 - X q.2, H q.1⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_equiv (Equiv.prodComm (Fin k) (Fin k))
      (fun q ↦ by simp [Sne, ne_comm]) (fun q _ ↦ ?_)
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub (X q.1) (X q.2), inner_neg_left]; ring
  have hfiber : ∑ q ∈ Sne, ⟪X q.1 - X q.2, H q.1⟫_ℝ =
      ∑ p : Fin k, ∑ j ∈ Finset.univ.erase p, ⟪X p - X j, H p⟫_ℝ := by
    have hSne : Sne = (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin k × Fin k ↦ q.1 ≠ q.2) := by
      ext q; simp [Sne]
    rw [hSne, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [ne_comm]
  rw [fusionPenalty_eq_quarter_sum_ne lam n (X + H), fusionPenalty_eq_quarter_sum_ne lam n X,
    fusionPenalty_eq_quarter_sum_ne lam n H, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hswap, sub_neg_eq_add]
  have hlin : (lam * (n : ℝ) / 4) *
      (∑ x ∈ Sne, 2 * ⟪X x.1 - X x.2, H x.1⟫_ℝ + ∑ x ∈ Sne, 2 * ⟪X x.1 - X x.2, H x.1⟫_ℝ) =
      ∑ p : Fin k, ⟪(lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (X p - X j), H p⟫_ℝ := by
    have hpull : ∑ x ∈ Sne, 2 * ⟪X x.1 - X x.2, H x.1⟫_ℝ =
        2 * ∑ p : Fin k, ⟪∑ j ∈ Finset.univ.erase p, (X p - X j), H p⟫_ℝ := by
      rw [← Finset.mul_sum, hfiber]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ (sum_inner _ _ _).symm
    rw [hpull]
    simp_rw [real_inner_smul_left, ← Finset.mul_sum]
    ring
  rw [mul_add, hlin]

/-- Exact second-order Taylor expansion of `dcaConvexPart lam mu A` around `X`. -/
theorem dcaConvexPart_add_sub (lam mu : ℝ) (A : EuclideanMatrix n d) (X H : EuclideanMatrix k d) :
    dcaConvexPart lam mu A (X + H) - dcaConvexPart lam mu A X =
      ⟪dcaConvexGrad lam mu A X, H⟫_ℝ + ((n : ℝ) / (2 * mu)) * ‖H‖ ^ 2 +
        fusionPenalty lam n H := by
  have hsum : (∑ p : Fin k, ⟪((n : ℝ) / mu) • (X p - dataCentroid A), H p⟫_ℝ) +
      (∑ p : Fin k, ⟪(lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (X p - X j), H p⟫_ℝ) =
      ⟪dcaConvexGrad lam mu A X, H⟫_ℝ := by
    rw [inner_euclideanMatrix, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [dcaConvexGrad_apply, inner_add_left]
  calc dcaConvexPart lam mu A (X + H) - dcaConvexPart lam mu A X
      = (dcaConvexPart1 mu A (X + H) - dcaConvexPart1 mu A X) +
          (fusionPenalty lam n (X + H) - fusionPenalty lam n X) := by
        simp only [dcaConvexPart]; ring
    _ = ⟪dcaConvexGrad lam mu A X, H⟫_ℝ + ((n : ℝ) / (2 * mu)) * ‖H‖ ^ 2 +
          fusionPenalty lam n H := by
        rw [dcaConvexPart1_add_sub, fusionPenalty_add_sub, ← hsum]; ring

private lemma abs_fusionPenalty_le_norm_sq (lam : ℝ) (n : ℕ) (H : EuclideanMatrix k d) :
    |fusionPenalty lam n H| ≤ 2 * |lam| * (n : ℝ) * (k : ℝ) ^ 2 * ‖H‖ ^ 2 := by
  set Slt := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)
  have hpair : ∀ p ∈ Slt, ‖H p.1 - H p.2‖ ^ 2 ≤ 4 * ‖H‖ ^ 2 := fun p _ ↦ by
    have hle : ‖H p.1 - H p.2‖ ≤ 2 * ‖H‖ := by
      calc ‖H p.1 - H p.2‖ ≤ ‖H p.1‖ + ‖H p.2‖ := norm_sub_le _ _
        _ ≤ ‖H‖ + ‖H‖ := add_le_add (norm_row_le_norm H p.1) (norm_row_le_norm H p.2)
        _ = 2 * ‖H‖ := by ring
    nlinarith [norm_nonneg (H p.1 - H p.2), norm_nonneg H]
  have hsum : ∑ p ∈ Slt, ‖H p.1 - H p.2‖ ^ 2 ≤ (k : ℝ) ^ 2 * (4 * ‖H‖ ^ 2) := by
    calc ∑ p ∈ Slt, ‖H p.1 - H p.2‖ ^ 2
        ≤ ∑ _ ∈ Slt, (4 * ‖H‖ ^ 2) := Finset.sum_le_sum hpair
      _ = (Slt.card : ℝ) * (4 * ‖H‖ ^ 2) := by simp
      _ ≤ (k : ℝ) ^ 2 * (4 * ‖H‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : Slt.card ≤ k * k := (Finset.card_le_univ Slt).trans (by simp)
          exact_mod_cast (by nlinarith : Slt.card ≤ k ^ 2)
  have hsum_nn : 0 ≤ ∑ p ∈ Slt, ‖H p.1 - H p.2‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [fusionPenalty_def, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Nat.abs_cast, abs_of_nonneg hsum_nn]
  calc (|lam| * (n : ℝ) / 2) * ∑ p ∈ Slt, ‖H p.1 - H p.2‖ ^ 2
      ≤ (|lam| * (n : ℝ) / 2) * ((k : ℝ) ^ 2 * (4 * ‖H‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * |lam| * (n : ℝ) * (k : ℝ) ^ 2 * ‖H‖ ^ 2 := by ring

/-- Exact gradient formula `HasGradientAt (dcaConvexPart lam mu A) (dcaConvexGrad lam mu A X) X`. -/
theorem hasGradientAt_dcaConvexPart (lam mu : ℝ) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) :
    HasGradientAt (dcaConvexPart lam mu A) (dcaConvexGrad lam mu A X) X := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  set C : ℝ := |(n : ℝ) / (2 * mu)| + 2 * |lam| * (n : ℝ) * (k : ℝ) ^ 2
  have hC_pos : 0 < C + 1 := by
    have hnn : 0 ≤ 2 * |lam| * (n : ℝ) * (k : ℝ) ^ 2 := by positivity
    linarith [abs_nonneg ((n : ℝ) / (2 * mu))]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ Metric.eventually_nhds_iff.mpr
    ⟨c / (C + 1), div_pos hc hC_pos, fun {H} hH ↦ ?_⟩
  rw [dist_zero_right] at hH
  simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, dcaConvexPart_add_sub]
  have hcancel : ⟪dcaConvexGrad lam mu A X, H⟫_ℝ + ((n : ℝ) / (2 * mu)) * ‖H‖ ^ 2 +
      fusionPenalty lam n H - ⟪dcaConvexGrad lam mu A X, H⟫_ℝ =
      ((n : ℝ) / (2 * mu)) * ‖H‖ ^ 2 + fusionPenalty lam n H := by ring
  rw [hcancel]
  have hrem : |((n : ℝ) / (2 * mu)) * ‖H‖ ^ 2 + fusionPenalty lam n H| ≤ C * ‖H‖ ^ 2 := by
    calc |((n : ℝ) / (2 * mu)) * ‖H‖ ^ 2 + fusionPenalty lam n H|
        ≤ |((n : ℝ) / (2 * mu)) * ‖H‖ ^ 2| + |fusionPenalty lam n H| := abs_add_le _ _
      _ = |(n : ℝ) / (2 * mu)| * ‖H‖ ^ 2 + |fusionPenalty lam n H| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖H‖)]
      _ ≤ |(n : ℝ) / (2 * mu)| * ‖H‖ ^ 2 + 2 * |lam| * (n : ℝ) * (k : ℝ) ^ 2 * ‖H‖ ^ 2 :=
          add_le_add le_rfl (abs_fusionPenalty_le_norm_sq lam n H)
      _ = C * ‖H‖ ^ 2 := by ring
  have hCH : C * ‖H‖ ≤ c := by
    have hle : (C + 1) * ‖H‖ ≤ c := (lt_div_iff₀' hC_pos).mp hH |>.le
    nlinarith [norm_nonneg H]
  calc |((n : ℝ) / (2 * mu)) * ‖H‖ ^ 2 + fusionPenalty lam n H|
      ≤ C * ‖H‖ ^ 2 := hrem
    _ = (C * ‖H‖) * ‖H‖ := by ring
    _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right hCH (norm_nonneg H)

/-- Differentiability of `dcaConvexPart lam mu A` at every `X : EuclideanMatrix k d`. -/
theorem differentiableAt_dcaConvexPart (lam mu : ℝ) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) : DifferentiableAt ℝ (dcaConvexPart lam mu A) X :=
  (hasGradientAt_dcaConvexPart lam mu A X).differentiableAt

/-- Global differentiability of `dcaConvexPart lam mu A`. -/
theorem differentiable_dcaConvexPart (lam mu : ℝ) (A : EuclideanMatrix n d) :
    Differentiable ℝ (dcaConvexPart lam mu A (k := k)) :=
  fun X ↦ differentiableAt_dcaConvexPart lam mu A X

/-- Gradient evaluation `gradient (dcaConvexPart lam mu A) X = dcaConvexGrad lam mu A X`. -/
@[simp, grind =] theorem gradient_dcaConvexPart (lam mu : ℝ) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) :
    gradient (dcaConvexPart lam mu A) X = dcaConvexGrad lam mu A X :=
  (hasGradientAt_dcaConvexPart lam mu A X).gradient

end QuadraticConvexPart

end Papers.arxiv_2601_16576
