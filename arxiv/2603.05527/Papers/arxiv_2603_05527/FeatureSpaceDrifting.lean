module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "Drifting to Boltzmann:
   Million-Fold Acceleration in Boltzmann Sampling with Force-Guided Drifting", arXiv:2603.05527
   (v1), https://arxiv.org/abs/2603.05527. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05527.DriftingField
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Nat.Choose.Basic

/-!
# Feature-Space Drifting, Analytical Distance Jacobian, and Exact Feature-Space Forces

Formalizes Section 3.4 and Section 5.3 (`sec:feature-drift`, `sec:feature-space-results`) of
Pipi Hu, *Drifting to Boltzmann: Million-Fold Acceleration in Boltzmann Sampling with
Force-Guided Drifting* (`arXiv:2603.05527v1`). Remark 3.2 (`rem:metric`, `eq:metric-correction`)
is formalized separately in `Papers.«arxiv-2603.05527».MetricCorrection`.

## Main declarations

- `AtomPair`, `card_atomPair`, `pairwiseDistanceMap`, `pairwiseDistanceMap_translate`,
  `pairwiseDistanceMap_linearIsometry`: pairwise interatomic distance feature map (`eq:feature-map`)
  on `n`-atom configurations in `ℝ³`, cardinality `n.choose 2`, and invariance under translations
  and linear isometries (`O(3)`).
- `unitBondVector`, `distanceJacobianMatrix`, `distanceJacobianRowCLM`,
  `hasFDerivAt_pairwiseDistanceMap_coord`, `hasFDerivAt_pairwiseDistanceMap`,
  `card_support_distanceJacobian_row_le_six`, `card_support_distanceJacobian_row_eq_six`,
  `card_support_distanceJacobian_le_six_mul_choose`,
  `distanceJacobianMatrix_mulVec_translation_eq_zero`,
  `distanceJacobianMatrix_mulVec_rotation_eq_zero`, `molecularForce_comp_pairwiseDistanceMap`,
  `configOfEuclidean`, `molecularForce_comp_pairwiseDistanceMap_euclidean`: sparse analytical
  Jacobian (`eq:jacobian`), Fréchet differentiability off collision diagonals, row sparsity (`≤ 6`
  generally and `= 6` when all coordinates of the pair differ), translational and rotational zero
  modes, and the distance-potential force chain rule `F = Jᵀ *ᵥ G`.
- `exactFeatureForce`, `transpose_mulVec_exactFeatureForce_of_mem_range`,
  `mulVec_transpose_mulVec_exactFeatureForce`,
  `sum_sq_exactFeatureForce_le_of_transpose_mulVec_eq`,
  `exactFeatureForce_eq_of_transpose_mulVec_eq_of_sum_sq_eq`: exact feature-space force
  `G = J * (Jᵀ * J)⁺ *ᵥ F` (`eq:exact-G`) via the Moore–Penrose pseudoinverse, normal-equation
  recovery `Jᵀ *ᵥ G = F` on `range Jᵀ` and `J *ᵥ (Jᵀ *ᵥ G) = J *ᵥ F` for arbitrary `F`, and
  uniqueness of the Euclidean minimum-norm solution.
- `featureVectorGaussianKernel`, `featureSpaceKernel`, `featureSpaceAttraction`,
  `featureSpaceRepulsion`, `featureSpaceDriftingField`, `featureSpaceDriftingField_antisymm`,
  `featureSpaceDriftingField_self`, `featureSpaceForceInterpAttraction`,
  `meanFeatureForceNorm`, `featureScaleRatio`, `featureSpaceNormalizedForceInterpAttraction`,
  `featureSpaceNormalizedForceInterpDriftingField`, `featureForceAlignmentScore`,
  `featureSpaceForceAlignedLogits`, `batchMean`, `batchStd`, `batchStd_smul`,
  `featureSpaceStandardizedForceAlignedLogits`,
  `featureSpaceStandardizedForceAlignedLogits_smul`, `featureSpaceForceAlignedAttraction`,
  `featureSpaceForceAlignedDriftingField`, `featureSpaceAttraction_add_mem_convexHull`,
  `featureSpaceForceAlignedAttraction_add_mem_convexHull`, `featureSpaceDriftingLoss`,
  `featureSpaceDriftingLoss_eq_sum_norm_sq`,
  `exists_featureSpaceNormalizedForceInterp_not_realizable`: feature-space drifting fields,
  scale-normalized Force-Interpolated Drifting (`eq:feature-force-interp-norm`,
  `alg:feature-force-interp`), scale-invariant batch-standardized Force-Aligned Kernel
  (`eq:feature-force-kernel-norm`, `alg:feature-force-aligned`), stop-gradient loss
  simplification (`eq:feature-loss`), convex-hull manifold preservation, and counterexample
  showing Force-Interpolated Drifting can leave the manifold of valid distance vectors.

## Source correspondence

- `sec:feature-drift`, Eqs. (`eq:feature-map`), (`eq:jacobian`), (`eq:feature-attract`),
  (`eq:feature-repel`), (`eq:feature-loss`), (`eq:exact-G`), (`eq:feature-force-interp`),
  (`eq:scale-ratio`), (`eq:feature-force-interp-norm`), (`eq:feature-force-kernel-logits`),
  (`eq:feature-force-kernel-norm`), and Algorithms `alg:feature-force-interp`,
  `alg:feature-force-aligned`.
- `sec:feature-space-results`, item 2 (non-realizability of Force-Interpolated distance targets)
  and item 3 (convex-hull preservation of Force-Aligned Kernel attractions in distance feature
  space).

## Source notes

Remark `rem:metric` and Eq. (`eq:metric-correction`) are treated in
`Papers.«arxiv-2603.05527».MetricCorrection`.
-/

@[expose] public section

namespace Papers.arxiv_2603_05527

open scoped Matrix ComplexOrder

section FeatureMap

/-- Ordered pairs `(i, j)` of distinct atom indices with `i < j` in an `n`-atom system. -/
abbrev AtomPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- The number of distinct unordered atom pairs in an `n`-atom system equals `n.choose 2`
(`eq:feature-map`). -/
theorem card_atomPair (n : ℕ) : Fintype.card (AtomPair n) = n.choose 2 := by
  have heq :
      Fintype.card (AtomPair n) = Fintype.card (Σ j : Fin n, { i : Fin n // i < j }) :=
    Fintype.card_congr
      { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
        invFun := fun q ↦ ⟨(q.2.1, q.1), q.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Fintype.card_sigma]
  have hsub : ∀ j : Fin n, Fintype.card { i : Fin n // i < j } = j.val := by
    intro j
    rw [Fintype.card_subtype]
    have hfilter : Finset.univ.filter (fun i : Fin n ↦ i < j) =
        (Finset.range j.val).attachFin
          (fun m hm ↦ lt_trans (Finset.mem_range.mp hm) j.isLt) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_range]
      rfl
    rw [hfilter, Finset.card_attachFin, Finset.card_range]
  simp_rw [hsub]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id, Nat.choose_two_right]

/-- Pairwise interatomic distance feature map
`φ : (Fin n → EuclideanSpace ℝ (Fin 3)) → AtomPair n → ℝ` mapping an `n`-atom Cartesian
configuration `x` to all pairwise Euclidean distances `‖x i - x j‖` (`eq:feature-map`). -/
noncomputable def pairwiseDistanceMap {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n) : ℝ :=
  ‖x p.1.1 - x p.1.2‖

/-- Definitional unfolding lemma for `pairwiseDistanceMap`. -/
theorem pairwiseDistanceMap_def {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n) :
    pairwiseDistanceMap x p = ‖x p.1.1 - x p.1.2‖ := rfl

/-- Every coordinate of `pairwiseDistanceMap` is nonnegative. -/
theorem pairwiseDistanceMap_nonneg {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n) :
    0 ≤ pairwiseDistanceMap x p :=
  norm_nonneg _

/-- **Translation invariance** of `pairwiseDistanceMap` (`sec:feature-drift`): translating all atoms
by a common vector `t` preserves every pairwise distance. -/
theorem pairwiseDistanceMap_translate {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (t : EuclideanSpace ℝ (Fin 3)) :
    pairwiseDistanceMap (fun i ↦ x i + t) = pairwiseDistanceMap x := by
  ext p
  simp only [pairwiseDistanceMap_def, add_sub_add_right_eq_sub]

/-- **Orthogonal / linear-isometry invariance** of `pairwiseDistanceMap` (`sec:feature-drift`):
applying any linear isometry `R` of `ℝ³` (in particular any `O(3)` rotation or reflection) to every
atom preserves every pairwise distance. -/
theorem pairwiseDistanceMap_linearIsometry {n : ℕ}
    (R : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    pairwiseDistanceMap (fun i ↦ R (x i)) = pairwiseDistanceMap x := by
  ext p
  simp only [pairwiseDistanceMap_def, ← map_sub, LinearIsometry.norm_map]

/-- Combined rigid-body invariance of `pairwiseDistanceMap` under `x i ↦ R (x i) + t`. -/
theorem pairwiseDistanceMap_rigidBody {n : ℕ}
    (R : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (t : EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    pairwiseDistanceMap (fun i ↦ R (x i) + t) = pairwiseDistanceMap x := by
  rw [pairwiseDistanceMap_translate, pairwiseDistanceMap_linearIsometry]

end FeatureMap

section AnalyticalJacobian

/-- Unit bond direction vector `r̂_{ij} = ‖x i - x j‖⁻¹ • (x i - x j)` (`eq:jacobian`). -/
noncomputable def unitBondVector {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (i j : Fin n) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖x i - x j‖⁻¹ • (x i - x j)

/-- Definitional unfolding lemma for `unitBondVector`. -/
theorem unitBondVector_def {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (i j : Fin n) :
    unitBondVector x i j = ‖x i - x j‖⁻¹ • (x i - x j) := rfl

/-- Reversing the atom order negates the unit bond direction vector. -/
theorem unitBondVector_swap {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (i j : Fin n) :
    unitBondVector x j i = -unitBondVector x i j := by
  simp only [unitBondVector_def, ← neg_sub (x i) (x j), norm_neg, smul_neg]

/-- When `x i ≠ x j`, `unitBondVector x i j` has Euclidean norm `1`. -/
theorem norm_unitBondVector {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 3)} {i j : Fin n} (hij : x i ≠ x j) :
    ‖unitBondVector x i j‖ = 1 := by
  have hne : ‖x i - x j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij)
  rw [unitBondVector_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]

/-- Sparse analytical Jacobian matrix `J(x) = ∂φ/∂x ∈ ℝ^{P × (n × 3)}` of `pairwiseDistanceMap`
(`eq:jacobian`). -/
noncomputable def distanceJacobianMatrix {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    Matrix (AtomPair n) (Fin n × Fin 3) ℝ :=
  fun p c ↦
    if c.1 = p.1.1 then unitBondVector x p.1.1 p.1.2 c.2
    else if c.1 = p.1.2 then -unitBondVector x p.1.1 p.1.2 c.2
    else 0

/-- Definitional entry formula for `distanceJacobianMatrix`. -/
theorem distanceJacobianMatrix_apply {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n) (a : Fin n) (α : Fin 3) :
    distanceJacobianMatrix x p (a, α) =
      if a = p.1.1 then unitBondVector x p.1.1 p.1.2 α
      else if a = p.1.2 then -unitBondVector x p.1.1 p.1.2 α
      else 0 := rfl

/-- Entry of `distanceJacobianMatrix x` at the first atom `p.1.1` of pair `p`. -/
@[simp]
theorem distanceJacobianMatrix_apply_fst {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n) (α : Fin 3) :
    distanceJacobianMatrix x p (p.1.1, α) = unitBondVector x p.1.1 p.1.2 α := by
  simp [distanceJacobianMatrix_apply]

/-- Entry of `distanceJacobianMatrix x` at the second atom `p.1.2` of pair `p`. -/
@[simp]
theorem distanceJacobianMatrix_apply_snd {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n) (α : Fin 3) :
    distanceJacobianMatrix x p (p.1.2, α) = -unitBondVector x p.1.1 p.1.2 α := by
  simp [distanceJacobianMatrix_apply, p.2.ne']

/-- Entry of `distanceJacobianMatrix x` vanishes whenever atom `a` is not in pair `p`. -/
theorem distanceJacobianMatrix_apply_of_ne {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n) {a : Fin n}
    (ha₁ : a ≠ p.1.1) (ha₂ : a ≠ p.1.2) (α : Fin 3) :
    distanceJacobianMatrix x p (a, α) = 0 := by
  simp [distanceJacobianMatrix_apply, ha₁, ha₂]

/-- Continuous linear functional on `(Fin n → EuclideanSpace ℝ (Fin 3))` induced by row `p` of
`distanceJacobianMatrix x`. -/
noncomputable def distanceJacobianRowCLM {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n) :
    (Fin n → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  (innerSL ℝ (unitBondVector x p.1.1 p.1.2)).comp
    ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 3)) p.1.1) -
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 3)) p.1.2))

private lemma sum_atomPair_support {n : ℕ} (p : AtomPair n) (g : Fin n → ℝ)
    (hg : ∀ a : Fin n, a ≠ p.1.1 → a ≠ p.1.2 → g a = 0) :
    ∑ a : Fin n, g a = g p.1.1 + g p.1.2 := by
  rw [← Finset.sum_pair p.2.ne]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro a _ ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact hg a ha.1 ha.2

/-- Evaluation of `distanceJacobianRowCLM x p` as the matrix-row dot product against
`distanceJacobianMatrix x p`. -/
@[simp]
theorem distanceJacobianRowCLM_apply {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n)
    (v : Fin n → EuclideanSpace ℝ (Fin 3)) :
    distanceJacobianRowCLM x p v =
      ∑ c : Fin n × Fin 3, distanceJacobianMatrix x p c * v c.1 c.2 := by
  rw [distanceJacobianRowCLM, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
    PiLp.inner_apply, Fintype.sum_prod_type]
  have hrow :
      ∑ a : Fin n, ∑ α : Fin 3, distanceJacobianMatrix x p (a, α) * v a α =
        (∑ α : Fin 3, distanceJacobianMatrix x p (p.1.1, α) * v p.1.1 α) +
          ∑ α : Fin 3, distanceJacobianMatrix x p (p.1.2, α) * v p.1.2 α := by
    refine sum_atomPair_support p _ fun a ha₁ ha₂ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    rw [distanceJacobianMatrix_apply_of_ne x p ha₁ ha₂ α, zero_mul]
  rw [hrow]
  simp only [distanceJacobianMatrix_apply_fst, distanceJacobianMatrix_apply_snd,
    RCLike.inner_apply, conj_trivial, PiLp.sub_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- **Analytical Fréchet derivative of pairwise distances** (`eq:jacobian`): whenever atoms
`p.1.1` and `p.1.2` have distinct positions in `x`, `z ↦ pairwiseDistanceMap z p` is Fréchet
differentiable at `x` with derivative `distanceJacobianRowCLM x p`. -/
theorem hasFDerivAt_pairwiseDistanceMap_coord {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 3)} (p : AtomPair n) (hne : x p.1.1 ≠ x p.1.2) :
    HasFDerivAt (fun z ↦ pairwiseDistanceMap z p) (distanceJacobianRowCLM x p) x := by
  let π₁ : (Fin n → EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.proj (R := ℝ) p.1.1
  let π₂ : (Fin n → EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.proj (R := ℝ) p.1.2
  have hd : HasFDerivAt (fun z : Fin n → EuclideanSpace ℝ (Fin 3) ↦ z p.1.1 - z p.1.2)
      (π₁ - π₂) x :=
    π₁.hasFDerivAt.sub π₂.hasFDerivAt
  have hsq0 : HasFDerivAt (fun z : Fin n → EuclideanSpace ℝ (Fin 3) ↦ ‖z p.1.1 - z p.1.2‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (x p.1.1 - x p.1.2)).comp (π₁ - π₂)) x := hd.norm_sq
  have hsq : HasFDerivAt (fun z : Fin n → EuclideanSpace ℝ (Fin 3) ↦ ‖z p.1.1 - z p.1.2‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ (x p.1.1 - x p.1.2)).comp (π₁ - π₂)) x := by
    convert hsq0 using 1
    ext v
    simp [nsmul_eq_mul]
  have hsq_ne : ‖x p.1.1 - x p.1.2‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hsqrt := HasFDerivAt.sqrt hsq hsq_ne
  have hfn :
      (fun z : Fin n → EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖z p.1.1 - z p.1.2‖ ^ 2)) =
        fun z ↦ pairwiseDistanceMap z p := by
    ext z
    rw [pairwiseDistanceMap_def, Real.sqrt_sq (norm_nonneg _)]
  rw [hfn] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [distanceJacobianRowCLM, unitBondVector_def, π₁, π₂, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply, _root_.smul_apply,
    smul_eq_mul, inner_smul_left, RCLike.conj_to_real, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_ne : ‖x p.1.1 - x p.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  field_simp [hnorm_ne, h2ne]

/-- **Row sparsity of the distance Jacobian** (`sec:feature-drift`): each row `p` of
`distanceJacobianMatrix x` has at most `6` nonzero entries (`3` Cartesian coordinates for each of
the two atoms in pair `p`). -/
theorem card_support_distanceJacobian_row_le_six {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n) :
    (Finset.univ.filter fun c : Fin n × Fin 3 ↦ distanceJacobianMatrix x p c ≠ 0).card ≤ 6 := by
  have hsub :
      (Finset.univ.filter fun c : Fin n × Fin 3 ↦ distanceJacobianMatrix x p c ≠ 0) ⊆
        ({p.1.1, p.1.2} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro c hc
    have hne : distanceJacobianMatrix x p c ≠ 0 := (Finset.mem_filter.mp hc).2
    rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, Finset.mem_univ c.2⟩
    by_contra hnot
    push Not at hnot
    exact hne (distanceJacobianMatrix_apply_of_ne x p hnot.1 hnot.2 c.2)
  calc
    (Finset.univ.filter fun c : Fin n × Fin 3 ↦ distanceJacobianMatrix x p c ≠ 0).card
      ≤ (({p.1.1, p.1.2} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 3))).card :=
        Finset.card_le_card hsub
    _ = ({p.1.1, p.1.2} : Finset (Fin n)).card * Fintype.card (Fin 3) := by
        rw [Finset.card_product, Finset.card_univ]
    _ ≤ 2 * 3 := Nat.mul_le_mul Finset.card_le_two (by simp)
    _ = 6 := by norm_num

/-- **Exact generic row sparsity of the distance Jacobian** (`sec:feature-drift`): whenever
atoms `p.1.1` and `p.1.2` differ in all three Cartesian coordinates, row `p` of
`distanceJacobianMatrix x` has exact support cardinality `6`. -/
theorem card_support_distanceJacobian_row_eq_six {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (p : AtomPair n)
    (hcoord : ∀ α : Fin 3, x p.1.1 α ≠ x p.1.2 α) :
    (Finset.univ.filter fun c : Fin n × Fin 3 ↦ distanceJacobianMatrix x p c ≠ 0).card = 6 := by
  have hne_atoms : x p.1.1 ≠ x p.1.2 := fun h ↦
    hcoord 0 (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h)
  have hnorm_inv_ne : ‖x p.1.1 - x p.1.2‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_atoms))
  have hunit_ne : ∀ α : Fin 3, unitBondVector x p.1.1 p.1.2 α ≠ 0 := by
    intro α
    rw [unitBondVector_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    exact mul_ne_zero hnorm_inv_ne (sub_ne_zero.mpr (hcoord α))
  have heq :
      (Finset.univ.filter fun c : Fin n × Fin 3 ↦ distanceJacobianMatrix x p c ≠ 0) =
        ({p.1.1, p.1.2} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 3)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, and_true]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      exact hne (distanceJacobianMatrix_apply_of_ne x p hnot.1 hnot.2 c.2)
    · rintro (h1 | h2)
      · rw [show c = (p.1.1, c.2) from Prod.ext h1 rfl, distanceJacobianMatrix_apply_fst]
        exact hunit_ne c.2
      · rw [show c = (p.1.2, c.2) from Prod.ext h2 rfl, distanceJacobianMatrix_apply_snd]
        exact neg_ne_zero.mpr (hunit_ne c.2)
  rw [heq, Finset.card_product, Finset.card_pair p.2.ne, Finset.card_univ, Fintype.card_fin]

/-- **Global sparsity of the distance Jacobian** (`sec:feature-drift`): `distanceJacobianMatrix x`
has at most `6 * n.choose 2` nonzero entries across all `n.choose 2` rows. -/
theorem card_support_distanceJacobian_le_six_mul_choose {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    (Finset.univ.filter fun pc : AtomPair n × (Fin n × Fin 3) ↦
      distanceJacobianMatrix x pc.1 pc.2 ≠ 0).card ≤ 6 * n.choose 2 := by
  have hcard :
      (Finset.univ.filter fun pc : AtomPair n × (Fin n × Fin 3) ↦
        distanceJacobianMatrix x pc.1 pc.2 ≠ 0).card =
      ∑ p : AtomPair n,
        (Finset.univ.filter fun c : Fin n × Fin 3 ↦ distanceJacobianMatrix x p c ≠ 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_filter]
  rw [hcard]
  calc
    ∑ p : AtomPair n,
        (Finset.univ.filter fun c : Fin n × Fin 3 ↦ distanceJacobianMatrix x p c ≠ 0).card
      ≤ ∑ _p : AtomPair n, 6 :=
        Finset.sum_le_sum fun p _ ↦ card_support_distanceJacobian_row_le_six x p
    _ = Fintype.card (AtomPair n) * 6 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 6 * n.choose 2 := by rw [card_atomPair, Nat.mul_comm]

/-- **Translational zero modes of the distance Jacobian** (`sec:feature-drift`): any uniform
3D translation vector `(a, α) ↦ t α` lies in the kernel of `(distanceJacobianMatrix x).mulVec`. -/
theorem distanceJacobianMatrix_mulVec_translation_eq_zero {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (t : Fin 3 → ℝ) :
    (distanceJacobianMatrix x) *ᵥ (fun c : Fin n × Fin 3 ↦ t c.2) = 0 := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply]
  have hpair :
      (∑ a : Fin n, ∑ α : Fin 3, distanceJacobianMatrix x p (a, α) * t α) =
        (∑ α : Fin 3, distanceJacobianMatrix x p (p.1.1, α) * t α) +
          ∑ α : Fin 3, distanceJacobianMatrix x p (p.1.2, α) * t α := by
    refine sum_atomPair_support p _ fun a ha₁ ha₂ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    rw [distanceJacobianMatrix_apply_of_ne x p ha₁ ha₂ α, zero_mul]
  rw [hpair]
  simp only [distanceJacobianMatrix_apply_fst, distanceJacobianMatrix_apply_snd, neg_mul,
    Finset.sum_neg_distrib, add_neg_cancel]

/-- **Rotational zero modes of the distance Jacobian** (`sec:feature-drift`): for any
skew-symmetric `3 × 3` matrix `Ω` (`Ωᵀ = -Ω`), the infinitesimal rotation field
`(a, α) ↦ ∑ β, Ω α β * x a β` lies in the kernel of `(distanceJacobianMatrix x).mulVec`. -/
theorem distanceJacobianMatrix_mulVec_rotation_eq_zero {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) {Ω : Matrix (Fin 3) (Fin 3) ℝ} (hΩ : Ωᵀ = -Ω) :
    (distanceJacobianMatrix x) *ᵥ
      (fun c : Fin n × Fin 3 ↦ ∑ β : Fin 3, Ω c.2 β * x c.1 β) = 0 := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply]
  have hpair :
      (∑ a : Fin n, ∑ α : Fin 3,
        distanceJacobianMatrix x p (a, α) * ∑ β : Fin 3, Ω α β * x a β) =
      (∑ α : Fin 3, distanceJacobianMatrix x p (p.1.1, α) * ∑ β : Fin 3, Ω α β * x p.1.1 β) +
        ∑ α : Fin 3, distanceJacobianMatrix x p (p.1.2, α) * ∑ β : Fin 3, Ω α β * x p.1.2 β := by
    refine sum_atomPair_support p _ fun a ha₁ ha₂ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    rw [distanceJacobianMatrix_apply_of_ne x p ha₁ ha₂ α, zero_mul]
  rw [hpair]
  simp only [distanceJacobianMatrix_apply_fst, distanceJacobianMatrix_apply_snd,
    unitBondVector_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  set r : ℝ := ‖x p.1.1 - x p.1.2‖⁻¹
  have hrew :
      (∑ α : Fin 3,
        (r * ((x p.1.1).ofLp α - (x p.1.2).ofLp α) * ∑ β : Fin 3, Ω α β * (x p.1.1).ofLp β -
          r * ((x p.1.1).ofLp α - (x p.1.2).ofLp α) * ∑ β : Fin 3, Ω α β * (x p.1.2).ofLp β)) =
      r * ∑ α : Fin 3, ∑ β : Fin 3,
        Ω α β * (((x p.1.1).ofLp α - (x p.1.2).ofLp α) *
          ((x p.1.1).ofLp β - (x p.1.2).ofLp β)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun β _ ↦ ?_
    ring
  rw [hrew]
  have hskew :
      ∑ α : Fin 3, ∑ β : Fin 3,
        Ω α β * (((x p.1.1).ofLp α - (x p.1.2).ofLp α) *
          ((x p.1.1).ofLp β - (x p.1.2).ofLp β)) = 0 := by
    have hswap :
        ∑ α : Fin 3, ∑ β : Fin 3,
          Ω α β * (((x p.1.1).ofLp α - (x p.1.2).ofLp α) *
            ((x p.1.1).ofLp β - (x p.1.2).ofLp β)) =
        -(∑ α : Fin 3, ∑ β : Fin 3,
          Ω α β * (((x p.1.1).ofLp α - (x p.1.2).ofLp α) *
            ((x p.1.1).ofLp β - (x p.1.2).ofLp β))) := by
      calc
        ∑ α : Fin 3, ∑ β : Fin 3,
            Ω α β * (((x p.1.1).ofLp α - (x p.1.2).ofLp α) *
              ((x p.1.1).ofLp β - (x p.1.2).ofLp β))
          = ∑ α : Fin 3, ∑ β : Fin 3,
              Ω β α * (((x p.1.1).ofLp β - (x p.1.2).ofLp β) *
                ((x p.1.1).ofLp α - (x p.1.2).ofLp α)) :=
            Finset.sum_comm
        _ = ∑ α : Fin 3, ∑ β : Fin 3,
              -(Ω α β * (((x p.1.1).ofLp α - (x p.1.2).ofLp α) *
                ((x p.1.1).ofLp β - (x p.1.2).ofLp β))) := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
            have hΩαβ : Ω β α = -Ω α β := by
              have h := congrFun (congrFun hΩ α) β
              simpa using h
            rw [hΩαβ]
            ring
        _ = -(∑ α : Fin 3, ∑ β : Fin 3,
              Ω α β * (((x p.1.1).ofLp α - (x p.1.2).ofLp α) *
                ((x p.1.1).ofLp β - (x p.1.2).ofLp β))) := by
            simp only [Finset.sum_neg_distrib]
    linarith
  rw [hskew, mul_zero]

/-- **Fréchet derivative of the full pairwise distance map** (`eq:jacobian`): when all atom pairs
in `x` have distinct positions, `z ↦ WithLp.toLp 2 (pairwiseDistanceMap z)` is Fréchet
differentiable at `x` with derivative induced by `distanceJacobianRowCLM x`. -/
theorem hasFDerivAt_pairwiseDistanceMap {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 3)} (hdist : ∀ p : AtomPair n, x p.1.1 ≠ x p.1.2) :
    HasFDerivAt (fun z ↦ WithLp.toLp 2 (pairwiseDistanceMap z))
      ((EuclideanSpace.equiv (AtomPair n) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun p ↦ distanceJacobianRowCLM x p)) x := by
  have hpi : HasFDerivAt pairwiseDistanceMap
      (ContinuousLinearMap.pi fun p ↦ distanceJacobianRowCLM x p) x :=
    hasFDerivAt_pi.mpr fun p ↦ hasFDerivAt_pairwiseDistanceMap_coord p (hdist p)
  exact (EuclideanSpace.equiv (AtomPair n) ℝ).symm.hasFDerivAt.comp x hpi

/-- **Directional chain rule for distance-only potentials** (`sec:feature-drift`): for a potential
energy `E(x) = E_tilde(φ(x))` differentiable at `φ(x)` and a collision-free configuration `x`,
evaluating the negative Fréchet derivative `-fderiv E x` on any displacement `v` equals the inner
product with `J(x)ᵀ *ᵥ G`, where `G = -∇ E_tilde(φ(x))`. -/
theorem neg_fderiv_comp_pairwiseDistanceMap {n : ℕ}
    {E_tilde : EuclideanSpace ℝ (AtomPair n) → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hE : DifferentiableAt ℝ E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x)))
    (hdist : ∀ p : AtomPair n, x p.1.1 ≠ x p.1.2)
    (v : Fin n → EuclideanSpace ℝ (Fin 3)) :
    -fderiv ℝ (fun z ↦ E_tilde (WithLp.toLp 2 (pairwiseDistanceMap z))) x v =
      ∑ c : Fin n × Fin 3,
        ((distanceJacobianMatrix x)ᵀ *ᵥ
          (fun p ↦ -(gradient E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x))).ofLp p)) c *
        v c.1 c.2 := by
  have hcomp :
      HasFDerivAt (fun z ↦ E_tilde (WithLp.toLp 2 (pairwiseDistanceMap z)))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (AtomPair n))
            (gradient E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x)))).comp
          ((EuclideanSpace.equiv (AtomPair n) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun p ↦ distanceJacobianRowCLM x p))) x :=
    (hasGradientAt_iff_hasFDerivAt.mp hE.hasGradientAt).comp x
      (hasFDerivAt_pairwiseDistanceMap hdist)
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hpi_eval :
      ∀ p : AtomPair n,
        ((EuclideanSpace.equiv (AtomPair n) ℝ).symm
          ((ContinuousLinearMap.pi fun q ↦ distanceJacobianRowCLM x q) v)).ofLp p =
          ∑ c : Fin n × Fin 3, distanceJacobianMatrix x p c * v c.1 c.2 :=
    fun p ↦ distanceJacobianRowCLM_apply x p v
  simp_rw [hpi_eval]
  have hlhs :
      -(∑ p : AtomPair n,
          (∑ c : Fin n × Fin 3, distanceJacobianMatrix x p c * v c.1 c.2) *
            (gradient E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x))).ofLp p) =
        ∑ p : AtomPair n, ∑ c : Fin n × Fin 3,
          distanceJacobianMatrix x p c *
            (-(gradient E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x))).ofLp p) * v c.1 c.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]

/-- **Chain rule for Cartesian forces of a distance-only potential** (`sec:feature-drift`): when
`E(x) = E_tilde(φ(x))` with `E_tilde` differentiable at `φ(x)` and all pairs in `x` distinct, the
Cartesian force component `-fderiv E x` on coordinate basis vector `(a, α)` equals
`((distanceJacobianMatrix x)ᵀ *ᵥ G) (a, α)`, where `G = -∇ E_tilde(φ(x))`. -/
theorem molecularForce_comp_pairwiseDistanceMap {n : ℕ}
    {E_tilde : EuclideanSpace ℝ (AtomPair n) → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hE : DifferentiableAt ℝ E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x)))
    (hdist : ∀ p : AtomPair n, x p.1.1 ≠ x p.1.2)
    (a : Fin n) (α : Fin 3) :
    -fderiv ℝ (fun z ↦ E_tilde (WithLp.toLp 2 (pairwiseDistanceMap z))) x
        (Pi.single a (EuclideanSpace.single α (1 : ℝ))) =
      ((distanceJacobianMatrix x)ᵀ *ᵥ
        (fun p ↦ -(gradient E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x))).ofLp p)) (a, α) := by
  rw [neg_fderiv_comp_pairwiseDistanceMap hE hdist]
  rw [Finset.sum_eq_single (a, α)]
  · simp [Pi.single_eq_same, EuclideanSpace.single]
  · intro c _ hc
    have hzero : (Pi.single a (EuclideanSpace.single α (1 : ℝ)) :
        Fin n → EuclideanSpace ℝ (Fin 3)) c.1 c.2 = 0 := by
      by_cases h1 : c.1 = a
      · have h2 : c.2 ≠ α := fun h2 ↦ hc (Prod.ext h1 h2)
        subst h1
        simp [Pi.single_eq_same, EuclideanSpace.single, h2]
      · simp [Pi.single_eq_of_ne h1]
    rw [hzero, mul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Reshapes a flattened Cartesian coordinate vector `x : EuclideanSpace ℝ (Fin n × Fin 3)` into
an `n`-atom configuration `Fin n → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def configOfEuclidean {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n × Fin 3)) : Fin n → EuclideanSpace ℝ (Fin 3) :=
  fun a ↦ WithLp.toLp 2 (fun α ↦ x.ofLp (a, α))

/-- Definitional unfolding lemma for `configOfEuclidean`. -/
theorem configOfEuclidean_apply {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n × Fin 3)) (a : Fin n) (α : Fin 3) :
    configOfEuclidean x a α = x.ofLp (a, α) := rfl

private noncomputable def configOfEuclideanCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin 3) →L[ℝ] (Fin n → EuclideanSpace ℝ (Fin 3)) :=
  ContinuousLinearMap.pi fun a ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun α ↦
        (ContinuousLinearMap.proj (R := ℝ) (a, α)).comp
          (EuclideanSpace.equiv (Fin n × Fin 3) ℝ).toContinuousLinearMap)

private lemma configOfEuclideanCLM_apply {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n × Fin 3)) :
    configOfEuclideanCLM n x = configOfEuclidean x := by
  ext a α
  rfl

/-- **Euclidean chain rule `F = Jᵀ *ᵥ G`** (`sec:feature-drift`): on the Euclidean configuration
space `EuclideanSpace ℝ (Fin n × Fin 3)`, the `molecularForce` of a pairwise-distance potential
`E(x) = E_tilde(φ(x))` equals `(distanceJacobianMatrix x)ᵀ *ᵥ G`, where
`G = molecularForce E_tilde (φ(x))`. -/
theorem molecularForce_comp_pairwiseDistanceMap_euclidean {n : ℕ}
    {E_tilde : EuclideanSpace ℝ (AtomPair n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n × Fin 3)}
    (hE : DifferentiableAt ℝ E_tilde
      (WithLp.toLp 2 (pairwiseDistanceMap (configOfEuclidean x))))
    (hdist : ∀ p : AtomPair n, configOfEuclidean x p.1.1 ≠ configOfEuclidean x p.1.2) :
    (molecularForce
      (fun z : EuclideanSpace ℝ (Fin n × Fin 3) ↦
        E_tilde (WithLp.toLp 2 (pairwiseDistanceMap (configOfEuclidean z)))) x).ofLp =
      (distanceJacobianMatrix (configOfEuclidean x))ᵀ *ᵥ
        (molecularForce E_tilde
          (WithLp.toLp 2 (pairwiseDistanceMap (configOfEuclidean x)))).ofLp := by
  let x₀ := configOfEuclidean x
  let G : AtomPair n → ℝ :=
    fun p ↦ -(gradient E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x₀))).ofLp p
  have hcomp_cfg :
      HasFDerivAt (fun z ↦ E_tilde (WithLp.toLp 2 (pairwiseDistanceMap z)))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (AtomPair n))
            (gradient E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x₀)))).comp
          ((EuclideanSpace.equiv (AtomPair n) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun p ↦ distanceJacobianRowCLM x₀ p))) x₀ :=
    (hasGradientAt_iff_hasFDerivAt.mp hE.hasGradientAt).comp x₀
      (hasFDerivAt_pairwiseDistanceMap hdist)
  have hclm_fderiv :
      HasFDerivAt (configOfEuclidean (n := n)) (configOfEuclideanCLM n) x := by
    have hfn : (configOfEuclidean (n := n)) = configOfEuclideanCLM n := by
      ext z a α
      rfl
    rw [hfn]
    exact (configOfEuclideanCLM n).hasFDerivAt
  have hcomp :
      HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n × Fin 3) ↦
          E_tilde (WithLp.toLp 2 (pairwiseDistanceMap (configOfEuclidean z))))
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (AtomPair n))
            (gradient E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x₀)))).comp
          ((EuclideanSpace.equiv (AtomPair n) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun p ↦ distanceJacobianRowCLM x₀ p))).comp
          (configOfEuclideanCLM n)) x := by
    change HasFDerivAt
      ((fun z ↦ E_tilde (WithLp.toLp 2 (pairwiseDistanceMap z))) ∘ configOfEuclidean) _ x
    exact hcomp_cfg.comp x hclm_fderiv
  have hgrad :
      HasGradientAt
        (fun z : EuclideanSpace ℝ (Fin n × Fin 3) ↦
          E_tilde (WithLp.toLp 2 (pairwiseDistanceMap (configOfEuclidean z))))
        (WithLp.toLp 2 (-((distanceJacobianMatrix x₀)ᵀ *ᵥ G))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext w
    have hneg := neg_fderiv_comp_pairwiseDistanceMap hE hdist (configOfEuclidean w)
    rw [hcomp_cfg.fderiv] at hneg
    have hneg' :
        -((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (AtomPair n))
            (gradient E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x₀)))).comp
          ((EuclideanSpace.equiv (AtomPair n) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun p ↦ distanceJacobianRowCLM x₀ p)))
          (configOfEuclidean w) =
          ∑ c : Fin n × Fin 3, ((distanceJacobianMatrix x₀)ᵀ *ᵥ G) c * w.ofLp c := hneg
    have heval :
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (AtomPair n))
            (gradient E_tilde (WithLp.toLp 2 (pairwiseDistanceMap x₀)))).comp
          ((EuclideanSpace.equiv (AtomPair n) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun p ↦ distanceJacobianRowCLM x₀ p))).comp
          (configOfEuclideanCLM n) w =
          -(∑ c : Fin n × Fin 3, ((distanceJacobianMatrix x₀)ᵀ *ᵥ G) c * w.ofLp c) := by
      rw [ContinuousLinearMap.comp_apply, configOfEuclideanCLM_apply]
      linarith [hneg']
    rw [heval]
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Pi.neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  ext c
  rw [molecularForce_def, hgrad.gradient]
  simp only [PiLp.neg_apply, Pi.neg_apply, neg_neg, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, G]
  rfl

end AnalyticalJacobian

section ExactFeatureForce

/-- **Exact feature-space force** (`eq:exact-G`): given Jacobian `J : Matrix P D ℝ` and Cartesian
force `F : D → ℝ`, the minimum-norm feature-space force is `G = J * (Jᵀ * J)⁺ *ᵥ F`. -/
noncomputable def exactFeatureForce {P D : Type*} [Fintype P] [Fintype D]
    (J : Matrix P D ℝ) (F : D → ℝ) : P → ℝ :=
  (J * (Jᵀ * J).pinv) *ᵥ F

/-- Definitional unfolding lemma for `exactFeatureForce`. -/
theorem exactFeatureForce_def {P D : Type*} [Fintype P] [Fintype D]
    (J : Matrix P D ℝ) (F : D → ℝ) :
    exactFeatureForce J F = (J * (Jᵀ * J).pinv) *ᵥ F := rfl

private lemma gram_mul_pinv_mul_transpose {P D : Type*} [Fintype P] [Fintype D]
    (J : Matrix P D ℝ) :
    (Jᵀ * J) * (Jᵀ * J).pinv * Jᵀ = Jᵀ := by
  classical
  let M : Matrix D D ℝ := Jᵀ * J
  have hMH : Mᴴ = M := by
    simp [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hnorm : M * M * M.pinv = M := by
    have h := Matrix.conjTranspose_mul_self_mul_pinv M
    rwa [hMH] at h
  let Y : Matrix P D ℝ := J * (M * M.pinv) - J
  have hJY : Jᵀ * Y = 0 := by
    calc
      Jᵀ * Y = Jᵀ * (J * (M * M.pinv)) - Jᵀ * J := Matrix.mul_sub _ _ _
      _ = (Jᵀ * J) * (M * M.pinv) - M := by rw [← Matrix.mul_assoc]
      _ = M * M * M.pinv - M := by rw [← Matrix.mul_assoc]
      _ = 0 := sub_eq_zero.mpr hnorm
  have hMMpinvT : (M * M.pinv)ᵀ = M * M.pinv := by
    have hh := (Matrix.isHermitian_mul_pinv M).eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hYH : Yᴴ = (M * M.pinv - 1) * Jᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    calc
      Yᵀ = (J * (M * M.pinv))ᵀ - Jᵀ := Matrix.transpose_sub _ _
      _ = (M * M.pinv)ᵀ * Jᵀ - Jᵀ := by rw [Matrix.transpose_mul]
      _ = (M * M.pinv) * Jᵀ - (1 : Matrix D D ℝ) * Jᵀ := by rw [hMMpinvT, Matrix.one_mul]
      _ = (M * M.pinv - 1) * Jᵀ := (Matrix.sub_mul _ _ _).symm
  have hYHY : Yᴴ * Y = 0 := by
    rw [hYH, Matrix.mul_assoc, hJY, Matrix.mul_zero]
  have hY0 : Y = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hYHY
  have hJeq : J * (M * M.pinv) = J := sub_eq_zero.mp hY0
  calc
    (Jᵀ * J) * (Jᵀ * J).pinv * Jᵀ = (M * M.pinv) * Jᵀ := rfl
    _ = (M * M.pinv)ᵀ * Jᵀ := by rw [hMMpinvT]
    _ = (J * (M * M.pinv))ᵀ := (Matrix.transpose_mul _ _).symm
    _ = Jᵀ := congrArg Matrix.transpose hJeq

/-- **Exact chain-rule recovery** (`eq:exact-G`): whenever `F = Jᵀ *ᵥ G₀` lies in the range of
`Jᵀ`, the exact feature-space force `G = exactFeatureForce J F` satisfies `Jᵀ *ᵥ G = F`. -/
theorem transpose_mulVec_exactFeatureForce_of_mem_range {P D : Type*} [Fintype P] [Fintype D]
    (J : Matrix P D ℝ) {F : D → ℝ} {G₀ : P → ℝ}
    (hF : F = Jᵀ *ᵥ G₀) :
    Jᵀ *ᵥ exactFeatureForce J F = F := by
  subst hF
  rw [exactFeatureForce_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    gram_mul_pinv_mul_transpose]

private lemma sum_sq_eq_sum_sq_exactFeatureForce_add_sub {P D : Type*} [Fintype P] [Fintype D]
    (J : Matrix P D ℝ) {F : D → ℝ} {G' : P → ℝ}
    (hG' : Jᵀ *ᵥ G' = F) :
    ∑ p : P, G' p ^ 2 =
      ∑ p : P, exactFeatureForce J F p ^ 2 +
        ∑ p : P, (G' p - exactFeatureForce J F p) ^ 2 := by
  set G : P → ℝ := exactFeatureForce J F
  have hG : Jᵀ *ᵥ G = F :=
    transpose_mulVec_exactFeatureForce_of_mem_range J hG'.symm
  have hker : Jᵀ *ᵥ (G' - G) = 0 := by
    rw [Matrix.mulVec_sub, hG', hG, sub_self]
  have hpinvT : ((Jᵀ * J).pinv)ᵀ = (Jᵀ * J).pinv := by
    have hMT : (Jᵀ * J)ᵀ = Jᵀ * J := by
      simp [Matrix.transpose_mul]
    have hp := Matrix.pinv_conjTranspose (Jᵀ * J)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, hMT] at hp
    exact hp.symm
  have hadj : (J * (Jᵀ * J).pinv)ᵀ *ᵥ (G' - G) = 0 := by
    rw [Matrix.transpose_mul, hpinvT, ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  have horth : ∑ p : P, G p * (G' p - G p) = 0 := by
    change dotProduct G (G' - G) = 0
    rw [dotProduct_comm]
    dsimp only [G]
    rw [exactFeatureForce_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change ((J * (Jᵀ * J).pinv)ᵀ *ᵥ (G' - G)) ⬝ᵥ F = 0
    rw [hadj, zero_dotProduct]
  have hpyth :
      ∑ p : P, G' p ^ 2 =
        ∑ p : P, G p ^ 2 + 2 * (∑ p : P, G p * (G' p - G p)) + ∑ p : P, (G' p - G p) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hpyth, horth, mul_zero, add_zero]

/-- **Minimum-Euclidean-norm property of the exact feature-space force** (`eq:exact-G`):
among all `G' : P → ℝ` satisfying `Jᵀ *ᵥ G' = F`, `exactFeatureForce J F` minimizes the
squared Euclidean norm `∑ p, G' p ^ 2`. -/
theorem sum_sq_exactFeatureForce_le_of_transpose_mulVec_eq {P D : Type*} [Fintype P] [Fintype D]
    (J : Matrix P D ℝ) {F : D → ℝ} {G' : P → ℝ}
    (hG' : Jᵀ *ᵥ G' = F) :
    ∑ p : P, exactFeatureForce J F p ^ 2 ≤ ∑ p : P, G' p ^ 2 := by
  rw [sum_sq_eq_sum_sq_exactFeatureForce_add_sub J hG']
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)

/-- **Uniqueness of the minimum-norm feature-space force** (`eq:exact-G`): if `G'` satisfies
`Jᵀ *ᵥ G' = F` and attains the same squared Euclidean norm as `exactFeatureForce J F`, then
`G' = exactFeatureForce J F`. -/
theorem exactFeatureForce_eq_of_transpose_mulVec_eq_of_sum_sq_eq
    {P D : Type*} [Fintype P] [Fintype D]
    (J : Matrix P D ℝ) {F : D → ℝ} {G' : P → ℝ}
    (hG' : Jᵀ *ᵥ G' = F)
    (hnorm : ∑ p : P, G' p ^ 2 = ∑ p : P, exactFeatureForce J F p ^ 2) :
    G' = exactFeatureForce J F := by
  have hpyth := sum_sq_eq_sum_sq_exactFeatureForce_add_sub J hG'
  have hdiff_zero : ∑ p : P, (G' p - exactFeatureForce J F p) ^ 2 = 0 := by linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _).mp hdiff_zero
  ext p
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hterm p (Finset.mem_univ p)))

/-- **Normal-equation optimality of `exactFeatureForce` for arbitrary Cartesian forces**
(`eq:exact-G`): for any `J : Matrix P D ℝ` and `F : D → ℝ` (even when `F ∉ range Jᵀ`),
`G = exactFeatureForce J F` satisfies `J *ᵥ (Jᵀ *ᵥ G) = J *ᵥ F`. -/
theorem mulVec_transpose_mulVec_exactFeatureForce {P D : Type*} [Fintype P] [Fintype D]
    (J : Matrix P D ℝ) (F : D → ℝ) :
    J *ᵥ (Jᵀ *ᵥ exactFeatureForce J F) = J *ᵥ F := by
  classical
  have h1 : ((Jᵀ * J) * (Jᵀ * J).pinv * Jᵀ)ᵀ = Jᵀᵀ :=
    congrArg Matrix.transpose (gram_mul_pinv_mul_transpose J)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose] at h1
  have hh := (Matrix.isHermitian_mul_pinv (Jᵀ * J)).eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  rw [hh] at h1
  rw [exactFeatureForce_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc J Jᵀ,
    ← Matrix.mul_assoc Jᵀ J, h1]

end ExactFeatureForce

section FeatureSpaceDrifting

/-- Euclidean Gaussian kernel `exp(-‖u - v‖₂² / (2 * τ²))` on feature vectors `u, v : P → ℝ`
(`sec:feature-drift`). -/
noncomputable def featureVectorGaussianKernel {P : Type*} [Fintype P] (τ : ℝ)
    (u v : P → ℝ) : ℝ :=
  gaussianKernel τ (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Definitional unfolding lemma for `featureVectorGaussianKernel`. -/
theorem featureVectorGaussianKernel_def {P : Type*} [Fintype P] (τ : ℝ)
    (u v : P → ℝ) :
    featureVectorGaussianKernel τ u v =
      gaussianKernel τ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := rfl

/-- `featureVectorGaussianKernel` is strictly positive everywhere. -/
theorem featureVectorGaussianKernel_pos {P : Type*} [Fintype P] (τ : ℝ)
    (u v : P → ℝ) :
    0 < featureVectorGaussianKernel τ u v :=
  gaussianKernel_pos τ _ _

/-- Feature-space Gaussian kernel `k_φ(x, y) = exp(-‖φ(x) - φ(y)‖₂² / (2 * τ_φ²))` on molecular
configurations (`sec:feature-drift`). -/
noncomputable def featureSpaceKernel {n : ℕ} (τ : ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  featureVectorGaussianKernel τ (pairwiseDistanceMap x) (pairwiseDistanceMap y)

/-- Definitional unfolding lemma for `featureSpaceKernel`. -/
theorem featureSpaceKernel_def {n : ℕ} (τ : ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceKernel τ x y =
      featureVectorGaussianKernel τ (pairwiseDistanceMap x) (pairwiseDistanceMap y) := rfl

/-- Feature-space empirical attraction field
`V_φ^+(x) = ∑ j ∈ s, k̄_φ(x, y_j^+) • (φ(y_j^+) - φ(x))` (`eq:feature-attract`). -/
noncomputable def featureSpaceAttraction {n : ℕ} {ι : Type*} (τ : ℝ)
    (s : Finset ι) (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : AtomPair n → ℝ :=
  empiricalAttraction (featureVectorGaussianKernel τ) s
    (fun j ↦ pairwiseDistanceMap (yPos j)) (pairwiseDistanceMap x)

/-- Definitional unfolding lemma for `featureSpaceAttraction`. -/
theorem featureSpaceAttraction_def {n : ℕ} {ι : Type*} (τ : ℝ)
    (s : Finset ι) (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceAttraction τ s yPos x =
      empiricalAttraction (featureVectorGaussianKernel τ) s
        (fun j ↦ pairwiseDistanceMap (yPos j)) (pairwiseDistanceMap x) := rfl

/-- Feature-space empirical repulsion field
`V_φ^-(x) = ∑ j ∈ t, k̄_φ(x, y_j^-) • (φ(y_j^-) - φ(x))` (`eq:feature-repel`). -/
noncomputable def featureSpaceRepulsion {n : ℕ} {κ : Type*} (τ : ℝ)
    (t : Finset κ) (yNeg : κ → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : AtomPair n → ℝ :=
  empiricalRepulsion (featureVectorGaussianKernel τ) t
    (fun j ↦ pairwiseDistanceMap (yNeg j)) (pairwiseDistanceMap x)

/-- Definitional unfolding lemma for `featureSpaceRepulsion`. -/
theorem featureSpaceRepulsion_def {n : ℕ} {κ : Type*} (τ : ℝ)
    (t : Finset κ) (yNeg : κ → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceRepulsion τ t yNeg x =
      empiricalRepulsion (featureVectorGaussianKernel τ) t
        (fun j ↦ pairwiseDistanceMap (yNeg j)) (pairwiseDistanceMap x) := rfl

/-- Feature-space empirical drifting field `V_φ(x)` (`sec:feature-drift`). -/
noncomputable def featureSpaceDriftingField {n : ℕ} {ι κ : Type*} (τ : ℝ)
    (s : Finset ι) (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (t : Finset κ) (yNeg : κ → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : AtomPair n → ℝ :=
  empiricalDriftingField (featureVectorGaussianKernel τ) s
    (fun j ↦ pairwiseDistanceMap (yPos j)) t
    (fun j ↦ pairwiseDistanceMap (yNeg j)) (pairwiseDistanceMap x)

/-- Definitional unfolding lemma for `featureSpaceDriftingField`. -/
theorem featureSpaceDriftingField_def {n : ℕ} {ι κ : Type*} (τ : ℝ)
    (s : Finset ι) (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (t : Finset κ) (yNeg : κ → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceDriftingField τ s yPos t yNeg x =
      empiricalDriftingField (featureVectorGaussianKernel τ) s
        (fun j ↦ pairwiseDistanceMap (yPos j)) t
        (fun j ↦ pairwiseDistanceMap (yNeg j)) (pairwiseDistanceMap x) := rfl

/-- **Attraction–repulsion decomposition** for the feature-space drifting field
(`eq:feature-attract`, `eq:feature-repel`). -/
theorem featureSpaceDriftingField_eq_attraction_sub_repulsion {n : ℕ} {ι κ : Type*} (τ : ℝ)
    {s : Finset ι} {yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3)}
    {t : Finset κ} {yNeg : κ → Fin n → EuclideanSpace ℝ (Fin 3)}
    {x : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hs : s.Nonempty) (ht : t.Nonempty) :
    featureSpaceDriftingField τ s yPos t yNeg x =
      featureSpaceAttraction τ s yPos x - featureSpaceRepulsion τ t yNeg x := by
  have hZp :
      ∑ i ∈ s, featureVectorGaussianKernel τ (pairwiseDistanceMap x)
        (pairwiseDistanceMap (yPos i)) ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ featureVectorGaussianKernel_pos τ _ _) hs).ne'
  have hZq :
      ∑ j ∈ t, featureVectorGaussianKernel τ (pairwiseDistanceMap x)
        (pairwiseDistanceMap (yNeg j)) ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ featureVectorGaussianKernel_pos τ _ _) ht).ne'
  exact empiricalDriftingField_eq_attraction_sub_repulsion hZp hZq

/-- **Anti-symmetry** of the feature-space drifting field (`sec:feature-drift`). -/
theorem featureSpaceDriftingField_antisymm {n : ℕ} {ι κ : Type*} (τ : ℝ)
    (s : Finset ι) (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (t : Finset κ) (yNeg : κ → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceDriftingField τ s yPos t yNeg x =
      -featureSpaceDriftingField τ t yNeg s yPos x :=
  empiricalDriftingField_antisymm _ _ _ _ _ _

/-- **Self-equilibrium** of the feature-space drifting field when `yNeg = yPos`
(`sec:feature-drift`). -/
theorem featureSpaceDriftingField_self {n : ℕ} {ι : Type*} (τ : ℝ)
    (s : Finset ι) (y : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceDriftingField τ s y s y x = 0 :=
  empiricalDriftingField_self _ _ _ _

/-- Unnormalized feature-space Force-Interpolated attraction (`eq:feature-force-interp`):
`V_{φ,ω}^+(x) = ∑ j ∈ s, k̄_φ(x, y_j^+) • ((1 - ω) • (φ(y_j^+) - φ(x)) + (ω * τ_φ^2 / kBT) • G_j)`.
-/
noncomputable def featureSpaceForceInterpAttraction {n : ℕ} {ι : Type*}
    (τ ω kBT : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : AtomPair n → ℝ :=
  ∑ j ∈ s,
    empiricalNormalizedWeight (featureVectorGaussianKernel τ)
      (pairwiseDistanceMap x) s (fun i ↦ pairwiseDistanceMap (yPos i)) j •
      ((1 - ω) • (pairwiseDistanceMap (yPos j) - pairwiseDistanceMap x) +
        (ω * τ ^ 2 / kBT) • GPos j)

/-- Definitional unfolding lemma for `featureSpaceForceInterpAttraction`. -/
theorem featureSpaceForceInterpAttraction_def {n : ℕ} {ι : Type*}
    (τ ω kBT : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceForceInterpAttraction τ ω kBT s yPos GPos x =
      ∑ j ∈ s,
        empiricalNormalizedWeight (featureVectorGaussianKernel τ)
          (pairwiseDistanceMap x) s (fun i ↦ pairwiseDistanceMap (yPos i)) j •
          ((1 - ω) • (pairwiseDistanceMap (yPos j) - pairwiseDistanceMap x) +
            (ω * τ ^ 2 / kBT) • GPos j) := rfl

/-- At `ω = 0`, `featureSpaceForceInterpAttraction` reduces to `featureSpaceAttraction`. -/
@[simp]
theorem featureSpaceForceInterpAttraction_zero {n : ℕ} {ι : Type*}
    (τ kBT : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceForceInterpAttraction τ 0 kBT s yPos GPos x =
      featureSpaceAttraction τ s yPos x := by
  simp [featureSpaceForceInterpAttraction_def, featureSpaceAttraction_def, empiricalAttraction_def]

/-- Average Euclidean norm `‖G‖̄ = (s.card : ℝ)⁻¹ * ∑ j ∈ s, ‖G_j‖₂` of precomputed feature-space
force vectors over `s` (`sec:feature-drift`). -/
noncomputable def meanFeatureForceNorm {P ι : Type*} [Fintype P]
    (s : Finset ι) (G : ι → P → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ j ∈ s, ‖WithLp.toLp 2 (G j)‖

/-- Definitional unfolding lemma for `meanFeatureForceNorm`. -/
theorem meanFeatureForceNorm_def {P ι : Type*} [Fintype P]
    (s : Finset ι) (G : ι → P → ℝ) :
    meanFeatureForceNorm s G = (s.card : ℝ)⁻¹ * ∑ j ∈ s, ‖WithLp.toLp 2 (G j)‖ := rfl

/-- Dimensionless feature-space force-to-displacement scale ratio `ρ = τ_φ * ‖G‖̄ / kBT`
(`eq:scale-ratio`). -/
noncomputable def featureScaleRatio {P ι : Type*} [Fintype P]
    (τ kBT : ℝ) (s : Finset ι) (G : ι → P → ℝ) : ℝ :=
  τ * meanFeatureForceNorm s G / kBT

/-- Definitional unfolding lemma for `featureScaleRatio`. -/
theorem featureScaleRatio_def {P ι : Type*} [Fintype P]
    (τ kBT : ℝ) (s : Finset ι) (G : ι → P → ℝ) :
    featureScaleRatio τ kBT s G = τ * meanFeatureForceNorm s G / kBT := rfl

/-- Scale-normalized feature-space Force-Interpolated attraction (`eq:feature-force-interp-norm`):
rescales the force displacement by `τ_φ / meanForceNorm`. -/
noncomputable def featureSpaceNormalizedForceInterpAttraction {n : ℕ} {ι : Type*}
    (τ ω meanForceNorm : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : AtomPair n → ℝ :=
  ∑ j ∈ s,
    empiricalNormalizedWeight (featureVectorGaussianKernel τ)
      (pairwiseDistanceMap x) s (fun i ↦ pairwiseDistanceMap (yPos i)) j •
      ((1 - ω) • (pairwiseDistanceMap (yPos j) - pairwiseDistanceMap x) +
        (ω * (τ / meanForceNorm)) • GPos j)

/-- Definitional unfolding lemma for `featureSpaceNormalizedForceInterpAttraction`. -/
theorem featureSpaceNormalizedForceInterpAttraction_def {n : ℕ} {ι : Type*}
    (τ ω meanForceNorm : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceNormalizedForceInterpAttraction τ ω meanForceNorm s yPos GPos x =
      ∑ j ∈ s,
        empiricalNormalizedWeight (featureVectorGaussianKernel τ)
          (pairwiseDistanceMap x) s (fun i ↦ pairwiseDistanceMap (yPos i)) j •
          ((1 - ω) • (pairwiseDistanceMap (yPos j) - pairwiseDistanceMap x) +
            (ω * (τ / meanForceNorm)) • GPos j) := rfl

/-- Dividing the unnormalized force scale `τ ^ 2 / kBT` by `featureScaleRatio τ kBT s G` yields
the normalized force scale `τ / meanFeatureForceNorm s G`
(`eq:scale-ratio`, `eq:feature-force-interp-norm`). -/
theorem inv_scaleRatio_mul_sq_div_kBT {P ι : Type*} [Fintype P]
    {τ kBT : ℝ} {s : Finset ι} {G : ι → P → ℝ}
    (hτ : τ ≠ 0) (hkBT : kBT ≠ 0) (hmean : meanFeatureForceNorm s G ≠ 0) :
    (featureScaleRatio τ kBT s G)⁻¹ * (τ ^ 2 / kBT) = τ / meanFeatureForceNorm s G := by
  rw [featureScaleRatio_def]
  field_simp [hτ, hkBT, hmean]

/-- Feature-space force-displacement alignment scalar `A_j = G_j · (φ(y_j^+) - φ(x))`
(`eq:feature-force-kernel-norm`). -/
noncomputable def featureForceAlignmentScore {n : ℕ}
    (G_j : AtomPair n → ℝ) (y_j x : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ p : AtomPair n, G_j p * (pairwiseDistanceMap y_j p - pairwiseDistanceMap x p)

/-- Definitional unfolding lemma for `featureForceAlignmentScore`. -/
theorem featureForceAlignmentScore_def {n : ℕ}
    (G_j : AtomPair n → ℝ) (y_j x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureForceAlignmentScore G_j y_j x =
      ∑ p : AtomPair n, G_j p * (pairwiseDistanceMap y_j p - pairwiseDistanceMap x p) := rfl

/-- Unstandardized feature-space Force-Aligned Kernel logits (`eq:feature-force-kernel-logits`). -/
noncomputable def featureSpaceForceAlignedLogits {n : ℕ} {ι : Type*}
    (τ γ kBT : ℝ) (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (j : ι) : ℝ :=
  -‖WithLp.toLp 2 (pairwiseDistanceMap x) - WithLp.toLp 2 (pairwiseDistanceMap (yPos j))‖ ^ 2 /
      (2 * τ ^ 2) +
    γ * (featureForceAlignmentScore (GPos j) (yPos j) x / kBT)

/-- Definitional unfolding lemma for `featureSpaceForceAlignedLogits`. -/
theorem featureSpaceForceAlignedLogits_def {n : ℕ} {ι : Type*}
    (τ γ kBT : ℝ) (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (j : ι) :
    featureSpaceForceAlignedLogits τ γ kBT yPos GPos x j =
      -‖WithLp.toLp 2 (pairwiseDistanceMap x) - WithLp.toLp 2 (pairwiseDistanceMap (yPos j))‖ ^ 2 /
          (2 * τ ^ 2) +
        γ * (featureForceAlignmentScore (GPos j) (yPos j) x / kBT) := rfl

/-- Empirical batch mean `(s.card : ℝ)⁻¹ * ∑ j ∈ s, A j` of scalar scores over `s`. -/
noncomputable def batchMean {ι : Type*} (s : Finset ι) (A : ι → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ j ∈ s, A j

/-- Empirical batch standard deviation `√((s.card : ℝ)⁻¹ * ∑ j ∈ s, (A j - batchMean s A) ^ 2)`
over `s` (`eq:feature-force-kernel-norm`). -/
noncomputable def batchStd {ι : Type*} (s : Finset ι) (A : ι → ℝ) : ℝ :=
  Real.sqrt ((s.card : ℝ)⁻¹ * ∑ j ∈ s, (A j - batchMean s A) ^ 2)

/-- Positive-homogeneous scaling of `batchStd`: rescaling all scores by `c` scales `batchStd` by
`|c|` (`eq:feature-force-kernel-norm`). -/
theorem batchStd_smul {ι : Type*} (s : Finset ι) (c : ℝ) (A : ι → ℝ) :
    batchStd s (fun i ↦ c * A i) = |c| * batchStd s A := by
  have hmean : batchMean s (fun i ↦ c * A i) = c * batchMean s A := by
    simp only [batchMean, ← Finset.mul_sum]
    ring
  have hsum :
      (s.card : ℝ)⁻¹ * ∑ j ∈ s, (c * A j - batchMean s (fun i ↦ c * A i)) ^ 2 =
        c ^ 2 * ((s.card : ℝ)⁻¹ * ∑ j ∈ s, (A j - batchMean s A) ^ 2) := by
    rw [hmean]
    have hterm :
        ∑ j ∈ s, (c * A j - c * batchMean s A) ^ 2 =
          c ^ 2 * ∑ j ∈ s, (A j - batchMean s A) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hterm]
    ring
  rw [batchStd, hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, batchStd]

/-- Batch-standardized feature-space Force-Aligned Kernel logits (`eq:feature-force-kernel-norm`):
`ℓ_j^φ = -‖φ(x) - φ(y_j^+)‖₂² / (2 * τ_φ²) + γ * (A_j / std(A))`. -/
noncomputable def featureSpaceStandardizedForceAlignedLogits {n : ℕ} {ι : Type*}
    (τ γ : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (j : ι) : ℝ :=
  -‖WithLp.toLp 2 (pairwiseDistanceMap x) - WithLp.toLp 2 (pairwiseDistanceMap (yPos j))‖ ^ 2 /
      (2 * τ ^ 2) +
    γ * (featureForceAlignmentScore (GPos j) (yPos j) x /
      batchStd s (fun i ↦ featureForceAlignmentScore (GPos i) (yPos i) x))

/-- Definitional unfolding lemma for `featureSpaceStandardizedForceAlignedLogits`. -/
theorem featureSpaceStandardizedForceAlignedLogits_def {n : ℕ} {ι : Type*}
    (τ γ : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (j : ι) :
    featureSpaceStandardizedForceAlignedLogits τ γ s yPos GPos x j =
      -‖WithLp.toLp 2 (pairwiseDistanceMap x) - WithLp.toLp 2 (pairwiseDistanceMap (yPos j))‖ ^ 2 /
          (2 * τ ^ 2) +
        γ * (featureForceAlignmentScore (GPos j) (yPos j) x /
          batchStd s (fun i ↦ featureForceAlignmentScore (GPos i) (yPos i) x)) := rfl

/-- At `γ = 0`, softmax of `featureSpaceStandardizedForceAlignedLogits` recovers the standard
feature-space Gaussian weights. -/
theorem softmax_featureSpaceStandardizedForceAlignedLogits_zero {n : ℕ} {ι : Type*}
    (τ : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (j : ι) :
    s.softmax (featureSpaceStandardizedForceAlignedLogits τ 0 s yPos GPos x) j =
      empiricalNormalizedWeight (featureVectorGaussianKernel τ)
        (pairwiseDistanceMap x) s (fun i ↦ pairwiseDistanceMap (yPos i)) j := by
  rw [Finset.softmax_apply, empiricalNormalizedWeight_def]
  simp only [featureSpaceStandardizedForceAlignedLogits_def, zero_mul, add_zero,
    featureVectorGaussianKernel_def, gaussianKernel_def]

/-- **Scale invariance of batch-standardized Force-Aligned Kernel logits**
(`eq:feature-force-kernel-norm`): rescaling all feature-space forces by any `c > 0` leaves
`featureSpaceStandardizedForceAlignedLogits` unchanged. -/
theorem featureSpaceStandardizedForceAlignedLogits_smul {n : ℕ} {ι : Type*}
    (τ γ : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (j : ι) {c : ℝ} (hc : 0 < c) :
    featureSpaceStandardizedForceAlignedLogits τ γ s yPos (fun i p ↦ c * GPos i p) x j =
      featureSpaceStandardizedForceAlignedLogits τ γ s yPos GPos x j := by
  have halign : ∀ i : ι,
      featureForceAlignmentScore (fun p ↦ c * GPos i p) (yPos i) x =
        c * featureForceAlignmentScore (GPos i) (yPos i) x := by
    intro i
    simp only [featureForceAlignmentScore_def, mul_assoc, ← Finset.mul_sum]
  simp only [featureSpaceStandardizedForceAlignedLogits_def, halign]
  rw [batchStd_smul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

/-- Feature-space Force-Aligned Kernel attraction (`sec:feature-drift`):
`V_FA^φ(x) = ∑ j ∈ s, s.softmax logits j • (φ(y_j^+) - φ(x))`. -/
noncomputable def featureSpaceForceAlignedAttraction {n : ℕ} {ι : Type*}
    (s : Finset ι) (logits : ι → ℝ)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : AtomPair n → ℝ :=
  ∑ j ∈ s, s.softmax logits j • (pairwiseDistanceMap (yPos j) - pairwiseDistanceMap x)

/-- Definitional unfolding lemma for `featureSpaceForceAlignedAttraction`. -/
theorem featureSpaceForceAlignedAttraction_def {n : ℕ} {ι : Type*}
    (s : Finset ι) (logits : ι → ℝ)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceForceAlignedAttraction s logits yPos x =
      ∑ j ∈ s, s.softmax logits j • (pairwiseDistanceMap (yPos j) - pairwiseDistanceMap x) := rfl

/-- **Convex-hull preservation in distance feature space** (`sec:feature-space-results`):
for any nonempty finite batch `s` and probability simplex weights `w` on `s`, adding the
`w`-weighted displacement `∑ j ∈ s, w j • (φ(y_j^+) - φ(x))` to `φ(x)` yields a point inside the
convex hull of `{φ(y_j^+) | j ∈ s}`. -/
theorem featureSpaceAttraction_add_mem_convexHull {n : ℕ} {ι : Type*}
    {s : Finset ι} {w : ι → ℝ}
    (hw_nonneg : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j = 1)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    pairwiseDistanceMap x +
        ∑ j ∈ s, w j • (pairwiseDistanceMap (yPos j) - pairwiseDistanceMap x) ∈
      convexHull ℝ (s.image (fun j ↦ pairwiseDistanceMap (yPos j))) := by
  classical
  have hdisp :
      (∑ j ∈ s, w j • (pairwiseDistanceMap (yPos j) - pairwiseDistanceMap x)) =
        (∑ j ∈ s, w j • pairwiseDistanceMap (yPos j)) - pairwiseDistanceMap x := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  rw [hdisp, add_sub_cancel]
  have hcm :
      s.centerMass w (fun j ↦ pairwiseDistanceMap (yPos j)) ∈
        convexHull ℝ (s.image (fun j ↦ pairwiseDistanceMap (yPos j))) := by
    rw [Finset.coe_image]
    exact Finset.centerMass_mem_convexHull s hw_nonneg (by rw [hw_sum]; exact zero_lt_one)
      (fun j hj ↦ Set.mem_image_of_mem (fun i ↦ pairwiseDistanceMap (yPos i))
        (Finset.mem_coe.mpr hj))
  have hcm_eq :
      s.centerMass w (fun j ↦ pairwiseDistanceMap (yPos j)) =
        ∑ j ∈ s, w j • pairwiseDistanceMap (yPos j) := by
    rw [Finset.centerMass, hw_sum, inv_one, one_smul]
  rwa [← hcm_eq]

/-- **Convex-hull preservation for Force-Aligned Kernel attraction** (`sec:feature-space-results`):
for any nonempty finite batch `s` and arbitrary logits `logits : ι → ℝ`, the target
`φ(x) + V_FA^φ(x)` lies in the convex hull of the observed distance vectors
`{φ(y_j^+) | j ∈ s}`. -/
theorem featureSpaceForceAlignedAttraction_add_mem_convexHull {n : ℕ} {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (logits : ι → ℝ)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    pairwiseDistanceMap x + featureSpaceForceAlignedAttraction s logits yPos x ∈
      convexHull ℝ (s.image (fun j ↦ pairwiseDistanceMap (yPos j))) := by
  rw [featureSpaceForceAlignedAttraction_def]
  exact featureSpaceAttraction_add_mem_convexHull
    (fun j _ ↦ Finset.softmax_nonneg s logits j) (Finset.sum_softmax hs logits) yPos x

/-- Scale-normalized feature-space Force-Interpolated drifting field (`alg:feature-force-interp`,
line 12): `V_FI^φ(x) = V_{φ,ω}^+(x) - V_φ^-(x)`. -/
noncomputable def featureSpaceNormalizedForceInterpDriftingField {n : ℕ} {ι κ : Type*}
    (τ ω meanForceNorm : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (t : Finset κ) (yNeg : κ → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : AtomPair n → ℝ :=
  featureSpaceNormalizedForceInterpAttraction τ ω meanForceNorm s yPos GPos x -
    featureSpaceRepulsion τ t yNeg x

/-- Definitional unfolding lemma for `featureSpaceNormalizedForceInterpDriftingField`. -/
theorem featureSpaceNormalizedForceInterpDriftingField_def {n : ℕ} {ι κ : Type*}
    (τ ω meanForceNorm : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (t : Finset κ) (yNeg : κ → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceNormalizedForceInterpDriftingField τ ω meanForceNorm s yPos GPos t yNeg x =
      featureSpaceNormalizedForceInterpAttraction τ ω meanForceNorm s yPos GPos x -
        featureSpaceRepulsion τ t yNeg x := rfl

/-- Feature-space Force-Aligned Kernel drifting field (`alg:feature-force-aligned`, line 14):
`V_FA^φ(x) - V_φ^-(x)` using batch-standardized force-aligned logits. -/
noncomputable def featureSpaceForceAlignedDriftingField {n : ℕ} {ι κ : Type*}
    (τ γ : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (t : Finset κ) (yNeg : κ → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : AtomPair n → ℝ :=
  featureSpaceForceAlignedAttraction s
      (featureSpaceStandardizedForceAlignedLogits τ γ s yPos GPos x) yPos x -
    featureSpaceRepulsion τ t yNeg x

/-- Definitional unfolding lemma for `featureSpaceForceAlignedDriftingField`. -/
theorem featureSpaceForceAlignedDriftingField_def {n : ℕ} {ι κ : Type*}
    (τ γ : ℝ) (s : Finset ι)
    (yPos : ι → Fin n → EuclideanSpace ℝ (Fin 3))
    (GPos : ι → AtomPair n → ℝ)
    (t : Finset κ) (yNeg : κ → Fin n → EuclideanSpace ℝ (Fin 3))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    featureSpaceForceAlignedDriftingField τ γ s yPos GPos t yNeg x =
      featureSpaceForceAlignedAttraction s
          (featureSpaceStandardizedForceAlignedLogits τ γ s yPos GPos x) yPos x -
        featureSpaceRepulsion τ t yNeg x := rfl

/-- Feature-space self-play drifting loss (`eq:feature-loss`) over a finite noise batch `B`,
matching `empiricalDriftingLoss B (fun b ↦ WithLp.toLp 2 (pairwiseDistanceMap (f b)))`. -/
noncomputable def featureSpaceDriftingLoss {n : ℕ} {β : Type*}
    (B : Finset β) (f : β → Fin n → EuclideanSpace ℝ (Fin 3))
    (field : (AtomPair n → ℝ) → (AtomPair n → ℝ)) : ℝ :=
  empiricalDriftingLoss B (fun b ↦ WithLp.toLp 2 (pairwiseDistanceMap (f b)))
    (fun u ↦ WithLp.toLp 2 (field u.ofLp))

/-- Definitional unfolding lemma for `featureSpaceDriftingLoss`. -/
theorem featureSpaceDriftingLoss_def {n : ℕ} {β : Type*}
    (B : Finset β) (f : β → Fin n → EuclideanSpace ℝ (Fin 3))
    (field : (AtomPair n → ℝ) → (AtomPair n → ℝ)) :
    featureSpaceDriftingLoss B f field =
      empiricalDriftingLoss B (fun b ↦ WithLp.toLp 2 (pairwiseDistanceMap (f b)))
        (fun u ↦ WithLp.toLp 2 (field u.ofLp)) := rfl

/-- Simplification of `featureSpaceDriftingLoss` showing the stop-gradient residual equals
`‖field (φ (f b))‖₂²`. -/
theorem featureSpaceDriftingLoss_eq_sum_norm_sq {n : ℕ} {β : Type*}
    (B : Finset β) (f : β → Fin n → EuclideanSpace ℝ (Fin 3))
    (field : (AtomPair n → ℝ) → (AtomPair n → ℝ)) :
    featureSpaceDriftingLoss B f field =
      (B.card : ℝ)⁻¹ * ∑ b ∈ B, ‖WithLp.toLp 2 (field (pairwiseDistanceMap (f b)))‖ ^ 2 := by
  rw [featureSpaceDriftingLoss_def, empiricalDriftingLoss_eq_sum_norm_sq]

/-- **Feature-space Force-Interpolated Drifting can leave the manifold of valid distance
vectors** (`sec:feature-space-results`, Item 2): for `n = 2` atoms at unit separation,
`ω = 1`, `τ = 1`, `meanForceNorm = 1`, and compressive feature force `G = -2`, the target
`φ(x) + V_{φ,1}^+(x)` has negative distance entry `-1`, so it does not lie in
`Set.range (pairwiseDistanceMap (n := 2))`. -/
theorem exists_featureSpaceNormalizedForceInterp_not_realizable :
    ∃ (s : Finset (Fin 1)) (yPos : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 3))
      (GPos : Fin 1 → AtomPair 2 → ℝ) (x : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      s.Nonempty ∧
      (∀ j ∈ s, ∀ p : AtomPair 2, 0 < pairwiseDistanceMap (yPos j) p) ∧
      (pairwiseDistanceMap x +
        featureSpaceNormalizedForceInterpAttraction 1 1 1 s yPos GPos x) ∉
        Set.range (pairwiseDistanceMap (n := 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let x : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦ if i = 0 then 0 else e₀
  let yPos : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ x
  let GPos : Fin 1 → AtomPair 2 → ℝ := fun _ _ ↦ -2
  let p₀ : AtomPair 2 := ⟨(0, 1), by decide⟩
  have hp_eq : ∀ p : AtomPair 2, p = p₀ := by
    rintro ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
  have hx_p0 : pairwiseDistanceMap x p₀ = 1 := by
    simp [pairwiseDistanceMap_def, x, p₀, e₀, EuclideanSpace.single, PiLp.norm_single]
  refine ⟨Finset.univ, yPos, GPos, x, Finset.univ_nonempty, ?_, ?_⟩
  · intro j _ p
    rw [hp_eq p]
    simp only [yPos, hx_p0, zero_lt_one]
  · rintro ⟨z, hz⟩
    have hz_p0 : pairwiseDistanceMap z p₀ = -1 := by
      have hk_ne :
          featureVectorGaussianKernel 1 (pairwiseDistanceMap x) (pairwiseDistanceMap (yPos 0)) ≠
            0 :=
        (featureVectorGaussianKernel_pos 1 _ _).ne'
      have hattr :
          featureSpaceNormalizedForceInterpAttraction 1 1 1 Finset.univ yPos GPos x p₀ = -2 := by
        simp [featureSpaceNormalizedForceInterpAttraction_def, empiricalNormalizedWeight_def,
          GPos, hk_ne]
      have hval := congrFun hz p₀
      simp only [Pi.add_apply, hx_p0, hattr] at hval
      linarith
    have hnonneg : 0 ≤ pairwiseDistanceMap z p₀ := pairwiseDistanceMap_nonneg z p₀
    linarith

end FeatureSpaceDrifting

end Papers.arxiv_2603_05527
