module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahim Bendahi, Alexandre Duplessis,
   Arnaud Fickinger, "Towards Scalable Persistence-Based Topological Optimization",
   arXiv:2605.10996 (v1), https://arxiv.org/abs/2605.10996v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Nadaraya-Watson Gaussian Convolution Fields for Topological Optimization

This module formalizes the Nadaraya-Watson (NW) Gaussian convolution field and its variational,
approximation, smoothness, and Lipschitz regularity theory from Bendahi, Duplessis, and
Fickinger, "Towards Scalable Persistence-Based Topological Optimization" (`arXiv:2605.10996v1`).

Given finite anchor locations `x : ι → E` and anchor vectors `g : ι → E` in a real inner product
space `E` together with a bandwidth `σ : ℝ`, the NW field forms a normalized Gaussian barycentric
average `nwField x g σ z = ∑ i, nwWeight x σ z i • g i`. Because the weights are strictly positive
and sum to `1`, the field avoids exact kernel-matrix inversion while providing explicit local
regression optimality, gradient-perturbation non-expansiveness, anchor interpolation error bounds,
`C^∞` regularity, and global Lipschitz control scaling as `diam(range x) * M / σ ^ 2`.

## Main declarations

- **Gaussian affinities, normalized weights, and NW field**: `gaussianAffinity`, `nwPartition`,
  `nwWeight`, `nwField`, positivity and unit-simplex normalization (`gaussianAffinity_pos`,
  `gaussianAffinity_le_one`, `gaussianAffinity_self`, `nwPartition_pos`,
  `gaussianAffinity_le_nwPartition`, `nwWeight_pos`, `nwWeight_nonneg`, `nwWeight_le_one`,
  `nwWeight_lt_one`, `sum_nwWeight_eq_one`), and permutation invariance (`nwField_comp_equiv`).
- **Local kernel-regression variational characterization**: `nwRegressionObj`,
  `nwRegressionObj_eq_add`, `strictConvexOn_nwRegressionObj`, `isMinOn_nwField`,
  `isMinOn_nwRegressionObj_iff`, and `existsUnique_isMinOn_nwRegressionObj`.
- **Convex hull, norm bounds, and anchor-gradient stability**: `nwField_mem_convexHull`,
  `norm_nwField_le_sup`, `norm_nwField_le`, `norm_nwField_sub_le`, and
  `iSup_norm_nwField_sub_le`.
- **Anchor interpolation error bound**: `anchorMixing`, `anchorMixing_nonneg`, and
  `norm_nwField_at_anchor_sub_le`.
- **Smoothness, weight gradients, and global Lipschitz constant**: `contDiff_nwField`,
  `nwBarycenter`, `hasGradientAt_nwWeight`, `gradient_nwWeight`, `norm_gradient_nwWeight_le`,
  `opNorm_fderiv_nwField_le`, `lipschitzWith_nwField`, and `norm_nwField_sub_nwField_le`.
- **Euclidean specializations and two-cluster opposite-gradient witness**:
  `isMinOn_nwField_euclidean`, `norm_nwField_at_anchor_sub_le_euclidean`,
  `gradient_nwWeight_euclidean`, `lipschitzWith_nwField_euclidean`,
  `norm_nwField_sub_nwField_le_euclidean`, `twoClusterAnchors`, `twoClusterGrads`,
  `nwField_twoCluster_zero`, `nwField_twoCluster_vertical_pos`,
  `nwField_twoCluster_vertical_ne_zero`, `tendsto_nwField_twoCluster_vertical`,
  `diam_range_twoClusterAnchors`, `norm_nwField_twoCluster_at_anchor_sub_le`,
  `norm_nwField_twoCluster_at_anchor_sub_lt_concrete`, `norm_nwField_twoCluster_sub_le`, and
  `norm_nwField_twoCluster_sub_le_concrete`.

## Source correspondence

- `iclr2026_conference.tex` (`arXiv:2605.10996v1`):
  Section 4.2 (`\label{subsec:nw}`,
  convex-hull and uniform norm bounds,
  `C^\infty` regularity, and the two-cluster opposite-gradient
  configuration) and Appendix B.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2605_10996

/-! ### 1. Gaussian Affinities, Normalized Weights, and the NW Field -/

section AffinitiesAndWeights

variable {E : Type*} [NormedAddCommGroup E]

/-- Unnormalized Gaussian affinity `exp(-‖z - xᵢ‖^2 / (2 * σ^2))` centered at `xᵢ`. -/
def gaussianAffinity (xᵢ : E) (σ : ℝ) (z : E) : ℝ :=
  Real.exp (- ‖z - xᵢ‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `gaussianAffinity`. -/
theorem gaussianAffinity_def (xᵢ : E) (σ : ℝ) (z : E) :
    gaussianAffinity xᵢ σ z = Real.exp (- ‖z - xᵢ‖ ^ 2 / (2 * σ ^ 2)) :=
  rfl

/-- Unnormalized Gaussian affinities are strictly positive everywhere. -/
theorem gaussianAffinity_pos (xᵢ : E) (σ : ℝ) (z : E) : 0 < gaussianAffinity xᵢ σ z :=
  Real.exp_pos _

/-- Unnormalized Gaussian affinities are bounded above by `1`. -/
theorem gaussianAffinity_le_one (xᵢ : E) (σ : ℝ) (z : E) : gaussianAffinity xᵢ σ z ≤ 1 := by
  rw [gaussianAffinity_def, Real.exp_le_one_iff]
  have hnum : - ‖z - xᵢ‖ ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  have hden : 0 ≤ 2 * σ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  exact div_nonpos_of_nonpos_of_nonneg hnum hden

/-- Self-affinity at an anchor equals `1`. -/
@[simp, grind =]
theorem gaussianAffinity_self (xᵢ : E) (σ : ℝ) : gaussianAffinity xᵢ σ xᵢ = 1 := by
  simp [gaussianAffinity_def]

/-- Gaussian affinity is symmetric in its two spatial arguments. -/
theorem gaussianAffinity_comm (xᵢ : E) (σ : ℝ) (z : E) :
    gaussianAffinity xᵢ σ z = gaussianAffinity z σ xᵢ := by
  simp only [gaussianAffinity_def, norm_sub_rev]

variable {ι : Type*} [Fintype ι]

/-- Normalization partition function `Z(z) = ∑ i, gaussianAffinity (x i) σ z`. -/
def nwPartition (x : ι → E) (σ : ℝ) (z : E) : ℝ :=
  ∑ i : ι, gaussianAffinity (x i) σ z

/-- Definitional unfolding of `nwPartition`. -/
theorem nwPartition_def (x : ι → E) (σ : ℝ) (z : E) :
    nwPartition x σ z = ∑ i : ι, gaussianAffinity (x i) σ z :=
  rfl

/-- Each individual anchor affinity is bounded above by the partition sum `nwPartition`. -/
theorem gaussianAffinity_le_nwPartition (x : ι → E) (σ : ℝ) (z : E) (i : ι) :
    gaussianAffinity (x i) σ z ≤ nwPartition x σ z :=
  Finset.single_le_sum (fun j _ ↦ (gaussianAffinity_pos (x j) σ z).le) (Finset.mem_univ i)

/-- Normalized Nadaraya-Watson weight `w_i(z) = gaussianAffinity (x i) σ z / nwPartition x σ z`. -/
def nwWeight (x : ι → E) (σ : ℝ) (z : E) (i : ι) : ℝ :=
  gaussianAffinity (x i) σ z / nwPartition x σ z

/-- Definitional unfolding of `nwWeight`. -/
theorem nwWeight_def (x : ι → E) (σ : ℝ) (z : E) (i : ι) :
    nwWeight x σ z i = gaussianAffinity (x i) σ z / nwPartition x σ z :=
  rfl

/-- Normalized NW weights are everywhere nonnegative. -/
theorem nwWeight_nonneg (x : ι → E) (σ : ℝ) (z : E) (i : ι) : 0 ≤ nwWeight x σ z i :=
  div_nonneg (gaussianAffinity_pos (x i) σ z).le
    (Finset.sum_nonneg fun j _ ↦ (gaussianAffinity_pos (x j) σ z).le)

/-- Normalized NW weights never exceed `1`. -/
theorem nwWeight_le_one (x : ι → E) (σ : ℝ) (z : E) (i : ι) : nwWeight x σ z i ≤ 1 := by
  rw [nwWeight_def]
  have hpart : 0 ≤ nwPartition x σ z :=
    Finset.sum_nonneg fun j _ ↦ (gaussianAffinity_pos (x j) σ z).le
  exact div_le_one_of_le₀ (gaussianAffinity_le_nwPartition x σ z i) hpart

/-- Normalized NW weights are strictly less than `1` whenever at least two anchors exist. -/
theorem nwWeight_lt_one [Nontrivial ι] (x : ι → E) (σ : ℝ) (z : E) (i : ι) :
    nwWeight x σ z i < 1 := by
  classical
  obtain ⟨j, hij⟩ := exists_ne i
  have hpart_pos : 0 < nwPartition x σ z :=
    lt_of_lt_of_le (gaussianAffinity_pos (x i) σ z) (gaussianAffinity_le_nwPartition x σ z i)
  rw [nwWeight_def, div_lt_one hpart_pos, nwPartition_def, ← Finset.add_sum_erase _ _
    (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  have hj_le : gaussianAffinity (x j) σ z ≤ ∑ k ∈ Finset.univ.erase i, gaussianAffinity (x k) σ z :=
    Finset.single_le_sum (fun k _ ↦ (gaussianAffinity_pos (x k) σ z).le) hj_mem
  linarith [gaussianAffinity_pos (x j) σ z]

section NonemptyWeights

variable [Nonempty ι]

/-- On a nonempty anchor set, the partition function `nwPartition` is strictly positive. -/
theorem nwPartition_pos (x : ι → E) (σ : ℝ) (z : E) : 0 < nwPartition x σ z :=
  Finset.sum_pos (fun i _ ↦ gaussianAffinity_pos (x i) σ z) Finset.univ_nonempty

private theorem nwPartition_ne_zero (x : ι → E) (σ : ℝ) (z : E) : nwPartition x σ z ≠ 0 :=
  (nwPartition_pos x σ z).ne'

/-- On a nonempty anchor set, every normalized NW weight is strictly positive. -/
theorem nwWeight_pos (x : ι → E) (σ : ℝ) (z : E) (i : ι) : 0 < nwWeight x σ z i :=
  div_pos (gaussianAffinity_pos (x i) σ z) (nwPartition_pos x σ z)

/-- Normalized NW weights form a partition of unity across all anchors. -/
@[simp, grind =]
theorem sum_nwWeight_eq_one (x : ι → E) (σ : ℝ) (z : E) :
    ∑ i : ι, nwWeight x σ z i = 1 := by
  simp only [nwWeight_def, ← Finset.sum_div, ← nwPartition_def]
  exact div_self (nwPartition_ne_zero x σ z)

end NonemptyWeights

end AffinitiesAndWeights

section FieldDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Nadaraya-Watson Gaussian convolution field `∑ i, nwWeight x σ z i • g i`. -/
def nwField (x g : ι → E) (σ : ℝ) (z : E) : E :=
  ∑ i : ι, nwWeight x σ z i • g i

/-- Definitional unfolding of `nwField`. -/
theorem nwField_def (x g : ι → E) (σ : ℝ) (z : E) :
    nwField x g σ z = ∑ i : ι, nwWeight x σ z i • g i :=
  rfl

/-- Reindexing anchors and gradients by an equivalence leaves the NW field unchanged. -/
theorem nwField_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (x g : ι → E) (σ : ℝ) (z : E) :
    nwField (x ∘ e) (g ∘ e) σ z = nwField x g σ z := by
  have hpart : nwPartition (x ∘ e) σ z = nwPartition x σ z :=
    Fintype.sum_equiv e _ _ fun j ↦ rfl
  simp only [nwField_def, nwWeight_def, hpart]
  exact Fintype.sum_equiv e _ _ fun j ↦ rfl

/-- Linearity of `nwField` under subtraction of anchor gradient families. -/
theorem nwField_sub (x g g' : ι → E) (σ : ℝ) (z : E) :
    nwField x g σ z - nwField x g' σ z = nwField x (fun i ↦ g i - g' i) σ z := by
  simp only [nwField_def, ← Finset.sum_sub_distrib, smul_sub]

section NonemptyField

variable [Nonempty ι]

/-- A constant gradient field is reproduced identically by the NW convolution. -/
theorem nwField_const (x : ι → E) (c : E) (σ : ℝ) (z : E) :
    nwField x (fun _ ↦ c) σ z = c := by
  rw [nwField_def, ← Finset.sum_smul, sum_nwWeight_eq_one, one_smul]

private lemma sum_nwWeight_smul_sub (x u : ι → E) (σ : ℝ) (z : E) (v : E) :
    ∑ i : ι, nwWeight x σ z i • (v - u i) = v - ∑ i : ι, nwWeight x σ z i • u i := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_nwWeight_eq_one, one_smul]

private lemma norm_sum_nwWeight_smul_le (x u : ι → E) (σ : ℝ) (z : E) {B : ℝ}
    (hu : ∀ i, ‖u i‖ ≤ B) :
    ‖∑ i : ι, nwWeight x σ z i • u i‖ ≤ B := by
  calc
    ‖∑ i : ι, nwWeight x σ z i • u i‖
      ≤ ∑ i : ι, ‖nwWeight x σ z i • u i‖ := norm_sum_le _ _
    _ = ∑ i : ι, nwWeight x σ z i * ‖u i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (nwWeight_nonneg x σ z i)]
    _ ≤ ∑ i : ι, nwWeight x σ z i * B :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu i) (nwWeight_nonneg x σ z i)
    _ = B := by rw [← Finset.sum_mul, sum_nwWeight_eq_one, one_mul]

end NonemptyField

end FieldDefs

/-! ### 2. Local Kernel-Regression Variational Characterization -/

section Variational

variable {E : Type*} [NormedAddCommGroup E]
variable {ι : Type*} [Fintype ι]

/-- Weighted least-squares objective `∑ i, gaussianAffinity (x i) σ z * ‖v - g i‖^2`. -/
def nwRegressionObj (x g : ι → E) (σ : ℝ) (z v : E) : ℝ :=
  ∑ i : ι, gaussianAffinity (x i) σ z * ‖v - g i‖ ^ 2

/-- Definitional unfolding of `nwRegressionObj`. -/
theorem nwRegressionObj_def (x g : ι → E) (σ : ℝ) (z v : E) :
    nwRegressionObj x g σ z v = ∑ i : ι, gaussianAffinity (x i) σ z * ‖v - g i‖ ^ 2 :=
  rfl

variable [InnerProductSpace ℝ E] [Nonempty ι]

private lemma sum_gaussianAffinity_smul_nwField_sub (x g : ι → E) (σ : ℝ) (z : E) :
    ∑ i : ι, gaussianAffinity (x i) σ z • (nwField x g σ z - g i) = 0 := by
  have hwt : ∑ i : ι, nwWeight x σ z i • (nwField x g σ z - g i) = 0 := by
    rw [sum_nwWeight_smul_sub x g σ z (nwField x g σ z), ← nwField_def, sub_self]
  have hscale :
      ∑ i : ι, gaussianAffinity (x i) σ z • (nwField x g σ z - g i) =
        nwPartition x σ z • ∑ i : ι, nwWeight x σ z i • (nwField x g σ z - g i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, nwWeight_def, mul_div_cancel₀ _ (nwPartition_ne_zero x σ z)]
  rw [hscale, hwt, smul_zero]

/-- Exact quadratic expansion of `nwRegressionObj` around its minimizer `nwField x g σ z`. -/
theorem nwRegressionObj_eq_add (x g : ι → E) (σ : ℝ) (z v : E) :
    nwRegressionObj x g σ z v =
      nwRegressionObj x g σ z (nwField x g σ z) +
        nwPartition x σ z * ‖v - nwField x g σ z‖ ^ 2 := by
  set v₀ := nwField x g σ z
  have hterm : ∀ i : ι,
      gaussianAffinity (x i) σ z * ‖v - g i‖ ^ 2 =
        gaussianAffinity (x i) σ z * ‖v₀ - g i‖ ^ 2 +
          gaussianAffinity (x i) σ z * ‖v - v₀‖ ^ 2 +
          2 * ⟪v - v₀, gaussianAffinity (x i) σ z • (v₀ - g i)⟫_ℝ := by
    intro i
    have hsplit : v - g i = (v - v₀) + (v₀ - g i) := by abel
    rw [hsplit, norm_add_sq_real, inner_smul_right]
    ring
  have hzero :
      ∑ i : ι, 2 * ⟪v - v₀, gaussianAffinity (x i) σ z • (v₀ - g i)⟫_ℝ = 0 := by
    rw [← Finset.mul_sum, ← inner_sum, sum_gaussianAffinity_smul_nwField_sub,
      inner_zero_right, mul_zero]
  simp only [nwRegressionObj_def, hterm, Finset.sum_add_distrib, ← Finset.sum_mul, nwPartition_def]
  rw [hzero, add_zero]

private lemma norm_sq_convex_comb_identity (u w : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • w‖ ^ 2 + a * b * ‖u - w‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
  have ha : a ^ 2 + a * b = a := by linear_combination a * hab
  have hb : b ^ 2 + a * b = b := by linear_combination b * hab
  calc
    a ^ 2 * ‖u‖ ^ 2 + 2 * (a * (b * ⟪u, w⟫_ℝ)) + b ^ 2 * ‖w‖ ^ 2 +
        a * b * (‖u‖ ^ 2 - 2 * ⟪u, w⟫_ℝ + ‖w‖ ^ 2)
      = (a ^ 2 + a * b) * ‖u‖ ^ 2 + (b ^ 2 + a * b) * ‖w‖ ^ 2 := by ring
    _ = a * ‖u‖ ^ 2 + b * ‖w‖ ^ 2 := by rw [ha, hb]

/-- The local weighted least-squares objective `nwRegressionObj x g σ z` is strictly convex. -/
theorem strictConvexOn_nwRegressionObj (x g : ι → E) (σ : ℝ) (z : E) :
    StrictConvexOn ℝ Set.univ (nwRegressionObj x g σ z) := by
  refine ⟨convex_univ, fun u _ w _ huw a b ha hb hab ↦ ?_⟩
  set v₀ := nwField x g σ z
  set C := nwRegressionObj x g σ z v₀
  set Z := nwPartition x σ z
  have hZ : 0 < Z := nwPartition_pos x σ z
  have hdiff : u - v₀ - (w - v₀) = u - w := by abel
  have hcomb : (a • u + b • w) - v₀ = a • (u - v₀) + b • (w - v₀) := by
    calc
      (a • u + b • w) - v₀ = (a • u + b • w) - (a + b) • v₀ := by rw [hab, one_smul]
      _ = a • (u - v₀) + b • (w - v₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hid := norm_sq_convex_comb_identity (u - v₀) (w - v₀) hab
  rw [hdiff, ← hcomb] at hid
  have hpos : 0 < Z * (a * b * ‖u - w‖ ^ 2) :=
    mul_pos hZ (mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr huw)))
  rw [nwRegressionObj_eq_add x g σ z (a • u + b • w), nwRegressionObj_eq_add x g σ z u,
    nwRegressionObj_eq_add x g σ z w]
  change C + Z * ‖(a • u + b • w) - v₀‖ ^ 2 <
    a * (C + Z * ‖u - v₀‖ ^ 2) + b * (C + Z * ‖w - v₀‖ ^ 2)
  have hC : a * C + b * C = C := by linear_combination C * hab
  nlinarith [hid, hC, hpos]

/-- For every query point `z`, `nwField x g σ z` minimizes `nwRegressionObj x g σ z` globally. -/
theorem isMinOn_nwField (x g : ι → E) (σ : ℝ) (z : E) :
    IsMinOn (nwRegressionObj x g σ z) Set.univ (nwField x g σ z) := by
  intro v _
  rw [Set.mem_ofPred_eq, nwRegressionObj_eq_add x g σ z v]
  exact le_add_of_nonneg_right
    (mul_nonneg (nwPartition_pos x σ z).le (sq_nonneg _))

/-- A vector `v` minimizes `nwRegressionObj x g σ z` globally iff `v = nwField x g σ z`. -/
@[simp, grind =]
theorem isMinOn_nwRegressionObj_iff (x g : ι → E) (σ : ℝ) (z v : E) :
    IsMinOn (nwRegressionObj x g σ z) Set.univ v ↔ v = nwField x g σ z := by
  constructor
  · intro hv
    have hle : nwRegressionObj x g σ z v ≤ nwRegressionObj x g σ z (nwField x g σ z) :=
      hv (Set.mem_univ _)
    rw [nwRegressionObj_eq_add x g σ z v] at hle
    have hnonpos : nwPartition x σ z * ‖v - nwField x g σ z‖ ^ 2 ≤ 0 := by linarith
    have hsq_nonpos : ‖v - nwField x g σ z‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hnonpos (nwPartition_pos x σ z)
    have hnorm : ‖v - nwField x g σ z‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    exact isMinOn_nwField x g σ z

/-- `nwField x g σ z` is the unique global minimizer of `nwRegressionObj x g σ z`. -/
theorem existsUnique_isMinOn_nwRegressionObj (x g : ι → E) (σ : ℝ) (z : E) :
    ∃! v : E, IsMinOn (nwRegressionObj x g σ z) Set.univ v :=
  ⟨nwField x g σ z, isMinOn_nwField x g σ z, fun v hv ↦
    (isMinOn_nwRegressionObj_iff x g σ z v).mp hv⟩

end Variational

/-! ### 3. Convex Hull, Norm Bounds, and Anchor-Gradient Stability -/

section ConvexAndStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Every value of the NW field lies in the convex hull of the anchor gradient vectors. -/
theorem nwField_mem_convexHull (x g : ι → E) (σ : ℝ) (z : E) :
    nwField x g σ z ∈ convexHull ℝ (Set.range g) :=
  (convex_convexHull ℝ (Set.range g)).sum_mem
    (fun i _ ↦ nwWeight_nonneg x σ z i)
    (sum_nwWeight_eq_one x σ z)
    (fun i _ ↦ subset_convexHull ℝ (Set.range g) (Set.mem_range_self i))

/-- The norm of `nwField x g σ z` is bounded by the maximum norm among anchor gradients. -/
theorem norm_nwField_le_sup (x g : ι → E) (σ : ℝ) (z : E) :
    ‖nwField x g σ z‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i‖) :=
  norm_sum_nwWeight_smul_le x g σ z fun i ↦
    Finset.le_sup' (fun j ↦ ‖g j‖) (Finset.mem_univ i)

/-- Uniform norm bound: if `‖g i‖ ≤ M` for all `i`, then `‖nwField x g σ z‖ ≤ M`. -/
theorem norm_nwField_le (x g : ι → E) (σ : ℝ) (z : E) {M : ℝ} (hM : ∀ i, ‖g i‖ ≤ M) :
    ‖nwField x g σ z‖ ≤ M :=
  norm_sum_nwWeight_smul_le x g σ z hM

/-- Pointwise stability of the NW field with respect to anchor gradient perturbations. -/
theorem norm_nwField_sub_le (x g g' : ι → E) (σ : ℝ) (z : E) :
    ‖nwField x g σ z - nwField x g' σ z‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i - g' i‖) := by
  rw [nwField_sub]
  exact norm_nwField_le_sup x (fun i ↦ g i - g' i) σ z

/-- Uniform `ℓ^∞` stability of the NW field with respect to anchor gradient perturbations. -/
theorem iSup_norm_nwField_sub_le (x g g' : ι → E) (σ : ℝ) :
    (⨆ z : E, ‖nwField x g σ z - nwField x g' σ z‖) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i - g' i‖) :=
  ciSup_le (norm_nwField_sub_le x g g' σ)

end ConvexAndStability

/-! ### 4. Anchor Interpolation Error Bound -/

section AnchorError

variable {E : Type*} [NormedAddCommGroup E]
variable {ι : Type*} [Fintype ι]

/-- Cross-anchor Gaussian mixing quantity `ρ_i(σ) = ∑_{j ≠ i} exp(-‖x_i - x_j‖^2 / (2 * σ^2))`. -/
def anchorMixing (x : ι → E) (σ : ℝ) (i : ι) : ℝ := by
  classical
  exact ∑ j : ι, if j = i then 0 else Real.exp (- ‖x i - x j‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `anchorMixing`. -/
theorem anchorMixing_def (x : ι → E) (σ : ℝ) (i : ι) :
    anchorMixing x σ i =
      @Finset.sum ι ℝ _ Finset.univ
        (fun j ↦ @ite ℝ (j = i) (Classical.propDecidable (j = i)) 0
          (Real.exp (- ‖x i - x j‖ ^ 2 / (2 * σ ^ 2)))) :=
  rfl

/-- Cross-anchor mixing `anchorMixing x σ i` is always nonnegative. -/
theorem anchorMixing_nonneg (x : ι → E) (σ : ℝ) (i : ι) : 0 ≤ anchorMixing x σ i := by
  classical
  rw [anchorMixing_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- At anchor `x i`, the partition sum equals `1 + anchorMixing x σ i`. -/
theorem nwPartition_at_anchor (x : ι → E) (σ : ℝ) (i : ι) :
    nwPartition x σ (x i) = 1 + anchorMixing x σ i := by
  classical
  rw [nwPartition_def, anchorMixing_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), gaussianAffinity_self]
  simp only [↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, gaussianAffinity_comm (x j) σ (x i),
    gaussianAffinity_def, norm_sub_rev]

/-- Anchor interpolation error bound:
`‖nwField x g σ (x i) - g i‖ ≤ 2 * M * (anchorMixing x σ i / (1 + anchorMixing x σ i))`. -/
theorem norm_nwField_at_anchor_sub_le [NormedSpace ℝ E] [Nonempty ι]
    (x g : ι → E) (σ : ℝ) (i : ι) {M : ℝ} (hM : ∀ j, ‖g j‖ ≤ M) :
    ‖nwField x g σ (x i) - g i‖ ≤
      2 * M * (anchorMixing x σ i / (1 + anchorMixing x σ i)) := by
  classical
  set ρ := anchorMixing x σ i
  have hρ_nonneg : 0 ≤ ρ := anchorMixing_nonneg x σ i
  have hden_pos : 0 < 1 + ρ := by linarith
  have hpart : nwPartition x σ (x i) = 1 + ρ := nwPartition_at_anchor x σ i
  have hwi : nwWeight x σ (x i) i = 1 / (1 + ρ) := by
    rw [nwWeight_def, gaussianAffinity_self, hpart]
  have hwi_sub : nwWeight x σ (x i) i - 1 = - (ρ / (1 + ρ)) := by
    rw [hwi]
    field_simp
    ring
  have hfield_split :
      nwField x g σ (x i) - g i =
        (nwWeight x σ (x i) i - 1) • g i +
          ∑ j ∈ Finset.univ.erase i, nwWeight x σ (x i) j • g j := by
    rw [nwField_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    module
  have hsum_off :
      ∑ j ∈ Finset.univ.erase i, nwWeight x σ (x i) j = ρ / (1 + ρ) := by
    have hsum1 := sum_nwWeight_eq_one x σ (x i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hwi] at hsum1
    have hden_ne : 1 + ρ ≠ 0 := hden_pos.ne'
    calc
      ∑ j ∈ Finset.univ.erase i, nwWeight x σ (x i) j = 1 - 1 / (1 + ρ) := by linarith
      _ = ρ / (1 + ρ) := by field_simp; ring
  have hterm_norm :
      ∑ j ∈ Finset.univ.erase i, ‖nwWeight x σ (x i) j • g j‖ =
        ∑ j ∈ Finset.univ.erase i, nwWeight x σ (x i) j * ‖g j‖ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (nwWeight_nonneg x σ (x i) j)]
  have hfirst_norm : ‖(nwWeight x σ (x i) i - 1) • g i‖ = (ρ / (1 + ρ)) * ‖g i‖ := by
    rw [norm_smul, Real.norm_eq_abs, hwi_sub, abs_neg,
      abs_of_nonneg (div_nonneg hρ_nonneg hden_pos.le)]
  calc
    ‖nwField x g σ (x i) - g i‖
      ≤ ‖(nwWeight x σ (x i) i - 1) • g i‖ +
          ‖∑ j ∈ Finset.univ.erase i, nwWeight x σ (x i) j • g j‖ := by
        rw [hfield_split]
        exact norm_add_le _ _
    _ ≤ (ρ / (1 + ρ)) * ‖g i‖ +
          ∑ j ∈ Finset.univ.erase i, nwWeight x σ (x i) j * ‖g j‖ := by
        rw [← hfirst_norm, ← hterm_norm]
        exact add_le_add_right (norm_sum_le _ _) _
    _ ≤ (ρ / (1 + ρ)) * M +
          ∑ j ∈ Finset.univ.erase i, nwWeight x σ (x i) j * M := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left (hM i) (div_nonneg hρ_nonneg hden_pos.le))
          (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hM j) (nwWeight_nonneg x σ (x i) j))
    _ = 2 * M * (ρ / (1 + ρ)) := by
        rw [← Finset.sum_mul, hsum_off]
        ring

end AnchorError

/-! ### 5. Smoothness, Weight Gradients, and Global Lipschitz Regularity -/

section SmoothnessAndLipschitz

/-- Weighted barycenter of the anchor locations `∑ j, nwWeight x σ z j • x j`. -/
def nwBarycenter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (x : ι → E) (σ : ℝ) (z : E) : E :=
  ∑ j : ι, nwWeight x σ z j • x j

/-- Definitional unfolding of `nwBarycenter`. -/
theorem nwBarycenter_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (x : ι → E) (σ : ℝ) (z : E) :
    nwBarycenter x σ z = ∑ j : ι, nwWeight x σ z j • x j :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

private lemma contDiff_gaussianAffinity (xᵢ : E) (σ : ℝ) :
    ContDiff ℝ ⊤ (fun z : E ↦ gaussianAffinity xᵢ σ z) := by
  simp only [gaussianAffinity_def]
  have hsub : ContDiff ℝ ⊤ (fun z : E ↦ z - xᵢ) :=
    (contDiff_id (𝕜 := ℝ) (E := E)).sub (contDiff_const (𝕜 := ℝ) (E := E) (c := xᵢ))
  exact ((hsub.norm_sq ℝ).neg.div_const (2 * σ ^ 2)).exp

private lemma contDiff_nwPartition (x : ι → E) (σ : ℝ) :
    ContDiff ℝ ⊤ (fun z : E ↦ nwPartition x σ z) := by
  simp only [nwPartition_def]
  exact ContDiff.sum fun i _ ↦ contDiff_gaussianAffinity (x i) σ

variable [Nonempty ι]

private lemma contDiff_nwWeight (x : ι → E) (σ : ℝ) (i : ι) :
    ContDiff ℝ ⊤ (fun z : E ↦ nwWeight x σ z i) := by
  simp only [nwWeight_def]
  exact (contDiff_gaussianAffinity (x i) σ).div (contDiff_nwPartition x σ)
    (nwPartition_ne_zero x σ)

/-- The Nadaraya-Watson field `nwField x g σ` is `C^∞` smooth on all of `E`. -/
theorem contDiff_nwField (x g : ι → E) (σ : ℝ) :
    ContDiff ℝ ⊤ (nwField x g σ) := by
  have hfun : nwField x g σ = fun z ↦ ∑ i : ι, nwWeight x σ z i • g i := rfl
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ (contDiff_nwWeight x σ i).smul contDiff_const

private lemma norm_x_sub_nwBarycenter_le (x : ι → E) (σ : ℝ) (z : E) (i : ι) :
    ‖x i - nwBarycenter x σ z‖ ≤ Metric.diam (Set.range x) := by
  have hsub : x i - nwBarycenter x σ z = ∑ j : ι, nwWeight x σ z j • (x i - x j) := by
    rw [nwBarycenter_def, sum_nwWeight_smul_sub x x σ z (x i)]
  rw [hsub]
  refine norm_sum_nwWeight_smul_le x (fun j ↦ x i - x j) σ z fun j ↦ ?_
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (Set.finite_range x).isBounded
    (Set.mem_range_self i) (Set.mem_range_self j)

private lemma hasFDerivAt_gaussianAffinity (xᵢ : E) {σ : ℝ} (hσ : σ ≠ 0) (z : E) :
    HasFDerivAt (fun z ↦ gaussianAffinity xᵢ σ z)
      ((gaussianAffinity xᵢ σ z / σ ^ 2) • innerSL ℝ (xᵢ - z)) z := by
  have h1 : HasFDerivAt (fun z : E ↦ ‖z - xᵢ‖ ^ 2) (2 • innerSL ℝ (z - xᵢ)) z := by
    simpa using ((hasFDerivAt_id z).sub_const xᵢ).norm_sq
  have h2 : HasFDerivAt (fun z : E ↦ - ‖z - xᵢ‖ ^ 2 / (2 * σ ^ 2))
      ((- (1 / (2 * σ ^ 2))) • (2 • innerSL ℝ (z - xᵢ))) z := by
    have hfun : (fun z : E ↦ - ‖z - xᵢ‖ ^ 2 / (2 * σ ^ 2)) =
        fun z : E ↦ (- (1 / (2 * σ ^ 2))) * ‖z - xᵢ‖ ^ 2 := by
      ext y
      ring
    rw [hfun]
    exact h1.const_mul (- (1 / (2 * σ ^ 2)))
  have h3 : HasFDerivAt (fun z : E ↦ gaussianAffinity xᵢ σ z)
      (gaussianAffinity xᵢ σ z • ((- (1 / (2 * σ ^ 2))) • (2 • innerSL ℝ (z - xᵢ)))) z := by
    simpa [gaussianAffinity_def] using h2.exp
  convert h3 using 1
  ext u
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_sub_left]
  field_simp
  ring

private lemma hasFDerivAt_nwWeight (x : ι → E) {σ : ℝ} (hσ : σ ≠ 0) (z : E) (i : ι) :
    HasFDerivAt (fun z ↦ nwWeight x σ z i)
      ((nwWeight x σ z i / σ ^ 2) • innerSL ℝ (x i - nwBarycenter x σ z)) z := by
  have hnum := hasFDerivAt_gaussianAffinity (x i) hσ z
  have hden : HasFDerivAt (fun z ↦ nwPartition x σ z)
      (∑ j : ι, (gaussianAffinity (x j) σ z / σ ^ 2) • innerSL ℝ (x j - z)) z := by
    convert HasFDerivAt.sum fun j _ ↦ hasFDerivAt_gaussianAffinity (x j) hσ z using 1
    ext y
    simp [nwPartition_def]
  have hinv := (hasFDerivAt_inv (nwPartition_ne_zero x σ z)).comp z hden
  have hprod := hnum.mul hinv
  have hquot_fun :
      (fun z ↦ gaussianAffinity (x i) σ z) * (fun x ↦ x⁻¹) ∘ nwPartition x σ =
        fun y ↦ nwWeight x σ y i := by
    ext y
    simp only [Pi.mul_apply, Function.comp_apply, nwWeight_def, div_eq_mul_inv]
  rw [hquot_fun] at hprod
  convert hprod using 1
  ext u
  set Z := nwPartition x σ z
  set ϕi := gaussianAffinity (x i) σ z
  have hZ_ne : Z ≠ 0 := nwPartition_ne_zero x σ z
  have hZ_sum : ∑ j : ι, gaussianAffinity (x j) σ z = Z := rfl
  simp only [nwWeight_def, nwBarycenter_def, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply,
    inner_sub_left, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
  have hsum1 :
      ∑ j : ι, (gaussianAffinity (x j) σ z / σ ^ 2) * (⟪x j, u⟫_ℝ - ⟪z, u⟫_ℝ) =
        (∑ j : ι, (gaussianAffinity (x j) σ z / σ ^ 2) * ⟪x j, u⟫_ℝ) -
          (Z / σ ^ 2) * ⟪z, u⟫_ℝ := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hZ_sum]
  rw [hsum1]
  change ((ϕi / Z) / σ ^ 2) *
      (⟪x i, u⟫_ℝ - ∑ j : ι, (gaussianAffinity (x j) σ z / Z) * ⟪x j, u⟫_ℝ) =
    ϕi * ((∑ j : ι, (gaussianAffinity (x j) σ z / σ ^ 2) * ⟪x j, u⟫_ℝ -
        (Z / σ ^ 2) * ⟪z, u⟫_ℝ) * - (Z ^ 2)⁻¹) +
      Z⁻¹ * ((ϕi / σ ^ 2) * (⟪x i, u⟫_ℝ - ⟪z, u⟫_ℝ))
  have hsum2 :
      ∑ j : ι, (gaussianAffinity (x j) σ z / Z) * ⟪x j, u⟫_ℝ =
        (∑ j : ι, gaussianAffinity (x j) σ z * ⟪x j, u⟫_ℝ) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum3 :
      ∑ j : ι, (gaussianAffinity (x j) σ z / σ ^ 2) * ⟪x j, u⟫_ℝ =
        (∑ j : ι, gaussianAffinity (x j) σ z * ⟪x j, u⟫_ℝ) / σ ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum2, hsum3]
  field_simp
  ring

section Gradient

variable [CompleteSpace E]

/-- Fréchet/Riesz gradient characterization for each normalized NW weight `nwWeight x σ · i`. -/
theorem hasGradientAt_nwWeight (x : ι → E) {σ : ℝ} (hσ : σ ≠ 0) (z : E) (i : ι) :
    HasGradientAt (fun z ↦ nwWeight x σ z i)
      ((nwWeight x σ z i / σ ^ 2) • (x i - nwBarycenter x σ z)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual :
      InnerProductSpace.toDual ℝ E ((nwWeight x σ z i / σ ^ 2) • (x i - nwBarycenter x σ z)) =
        (nwWeight x σ z i / σ ^ 2) • innerSL ℝ (x i - nwBarycenter x σ z) := by
    ext u
    simp
  rw [hdual]
  exact hasFDerivAt_nwWeight x hσ z i

/-- Explicit gradient formula: `∇ w_i(z) = (w_i(z) / σ^2) • (x_i - nwBarycenter x σ z)`. -/
theorem gradient_nwWeight (x : ι → E) {σ : ℝ} (hσ : σ ≠ 0) (z : E) (i : ι) :
    gradient (fun z ↦ nwWeight x σ z i) z =
      (nwWeight x σ z i / σ ^ 2) • (x i - nwBarycenter x σ z) :=
  (hasGradientAt_nwWeight x hσ z i).gradient

/-- Pointwise gradient norm bound: `‖∇ w_i(z)‖ ≤ (diam(range x) / σ^2) * w_i(z)`. -/
theorem norm_gradient_nwWeight_le (x : ι → E) {σ : ℝ} (hσ : σ ≠ 0) (z : E) (i : ι) :
    ‖gradient (fun z ↦ nwWeight x σ z i) z‖ ≤
      (Metric.diam (Set.range x) / σ ^ 2) * nwWeight x σ z i := by
  rw [gradient_nwWeight x hσ z i, norm_smul,
    Real.norm_of_nonneg (div_nonneg (nwWeight_nonneg x σ z i) (sq_nonneg σ))]
  calc
    (nwWeight x σ z i / σ ^ 2) * ‖x i - nwBarycenter x σ z‖
      ≤ (nwWeight x σ z i / σ ^ 2) * Metric.diam (Set.range x) :=
        mul_le_mul_of_nonneg_left (norm_x_sub_nwBarycenter_le x σ z i)
          (div_nonneg (nwWeight_nonneg x σ z i) (sq_nonneg σ))
    _ = (Metric.diam (Set.range x) / σ ^ 2) * nwWeight x σ z i := by ring

end Gradient

/-- Global operator norm bound on the Fréchet derivative:
`‖fderiv ℝ (nwField x g σ) z‖ ≤ (diam(range x) / σ^2) * M`. -/
theorem opNorm_fderiv_nwField_le (x g : ι → E) {σ M : ℝ} (hσ : σ ≠ 0)
    (hM : ∀ i, ‖g i‖ ≤ M) (z : E) :
    ‖fderiv ℝ (nwField x g σ) z‖ ≤ (Metric.diam (Set.range x) / σ ^ 2) * M := by
  have hfd :
      HasFDerivAt (nwField x g σ)
        (∑ i : ι, ((nwWeight x σ z i / σ ^ 2) •
          innerSL ℝ (x i - nwBarycenter x σ z)).smulRight (g i)) z := by
    convert HasFDerivAt.sum fun i _ ↦ (hasFDerivAt_nwWeight x hσ z i).smul_const (g i) using 1
    ext y
    simp [nwField_def]
  rw [hfd.fderiv]
  calc
    ‖∑ i : ι, ((nwWeight x σ z i / σ ^ 2) •
        innerSL ℝ (x i - nwBarycenter x σ z)).smulRight (g i)‖
      ≤ ∑ i : ι, ‖((nwWeight x σ z i / σ ^ 2) •
          innerSL ℝ (x i - nwBarycenter x σ z)).smulRight (g i)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖(nwWeight x σ z i / σ ^ 2) •
          innerSL ℝ (x i - nwBarycenter x σ z)‖ * ‖g i‖ :=
        Finset.sum_congr rfl fun i _ ↦ ContinuousLinearMap.norm_smulRight_apply _ _
    _ ≤ ∑ i : ι, (nwWeight x σ z i / σ ^ 2) * ‖x i - nwBarycenter x σ z‖ * ‖g i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (nwWeight_nonneg x σ z i) (sq_nonneg σ))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (innerSL_apply_norm ℝ (x i - nwBarycenter x σ z)).le
            (div_nonneg (nwWeight_nonneg x σ z i) (sq_nonneg σ)))
          (norm_nonneg _)
    _ ≤ ∑ i : ι, (nwWeight x σ z i / σ ^ 2) * Metric.diam (Set.range x) * M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : (nwWeight x σ z i / σ ^ 2) * ‖x i - nwBarycenter x σ z‖ ≤
            (nwWeight x σ z i / σ ^ 2) * Metric.diam (Set.range x) :=
          mul_le_mul_of_nonneg_left (norm_x_sub_nwBarycenter_le x σ z i)
            (div_nonneg (nwWeight_nonneg x σ z i) (sq_nonneg σ))
        have h2 : 0 ≤ (nwWeight x σ z i / σ ^ 2) * Metric.diam (Set.range x) :=
          mul_nonneg (div_nonneg (nwWeight_nonneg x σ z i) (sq_nonneg σ)) Metric.diam_nonneg
        exact mul_le_mul h1 (hM i) (norm_nonneg _) h2
    _ = (Metric.diam (Set.range x) / σ ^ 2) * M := by
        have hrew :
            ∑ i : ι, (nwWeight x σ z i / σ ^ 2) * Metric.diam (Set.range x) * M =
              ((Metric.diam (Set.range x) / σ ^ 2) * M) * ∑ i : ι, nwWeight x σ z i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hrew, sum_nwWeight_eq_one, mul_one]

/-- Global Lipschitz continuity of `nwField x g σ` with constant `diam(range x) * M / σ^2`. -/
theorem lipschitzWith_nwField (x g : ι → E) {σ M : ℝ} (hσ : σ ≠ 0) (hM : ∀ i, ‖g i‖ ≤ M) :
    LipschitzWith (Real.toNNReal ((Metric.diam (Set.range x) * M) / σ ^ 2)) (nwField x g σ) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (Classical.arbitrary ι))
  have hnonneg : 0 ≤ (Metric.diam (Set.range x) * M) / σ ^ 2 :=
    div_nonneg (mul_nonneg Metric.diam_nonneg hM0) (sq_nonneg σ)
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_nwField x g σ).differentiable (by simp)) fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hnonneg]
  have heq : (Metric.diam (Set.range x) * M) / σ ^ 2 = (Metric.diam (Set.range x) / σ ^ 2) * M := by
    ring
  rw [heq]
  exact opNorm_fderiv_nwField_le x g hσ hM z

/-- Global Lipschitz inequality `‖nwField x g σ y - nwField x g σ z‖ ≤ L * ‖y - z‖`
with `L = (diam(range x) * M) / σ^2`. -/
theorem norm_nwField_sub_nwField_le (x g : ι → E) {σ M : ℝ} (hσ : σ ≠ 0)
    (hM : ∀ i, ‖g i‖ ≤ M) (y z : E) :
    ‖nwField x g σ y - nwField x g σ z‖ ≤
      ((Metric.diam (Set.range x) * M) / σ ^ 2) * ‖y - z‖ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (Classical.arbitrary ι))
  have hnonneg : 0 ≤ (Metric.diam (Set.range x) * M) / σ ^ 2 :=
    div_nonneg (mul_nonneg Metric.diam_nonneg hM0) (sq_nonneg σ)
  have hlip := (lipschitzWith_nwField x g hσ hM).dist_le_mul y z
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hnonneg] at hlip

end SmoothnessAndLipschitz

/-! ### 6. Euclidean Space Specializations -/

section EuclideanSpecialization

/-- Variational optimality of the NW field on `EuclideanSpace ℝ (Fin d)`. -/
theorem isMinOn_nwField_euclidean {d n : ℕ} [NeZero n]
    (x g : Fin n → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (nwRegressionObj x g σ z) Set.univ (nwField x g σ z) :=
  isMinOn_nwField x g σ z

/-- Anchor interpolation error bound on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_nwField_at_anchor_sub_le_euclidean {d n : ℕ} [NeZero n]
    (x g : Fin n → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (i : Fin n)
    {M : ℝ} (hM : ∀ j, ‖g j‖ ≤ M) :
    ‖nwField x g σ (x i) - g i‖ ≤
      2 * M * (anchorMixing x σ i / (1 + anchorMixing x σ i)) :=
  norm_nwField_at_anchor_sub_le x g σ i hM

/-- Coordinatewise gradient formula for NW weights on `EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_nwWeight_euclidean {d n : ℕ} [NeZero n]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin n) (k : Fin d) :
    (gradient (fun z ↦ nwWeight x σ z i) z) k =
      (nwWeight x σ z i / σ ^ 2) * (x i k - nwBarycenter x σ z k) := by
  rw [gradient_nwWeight x hσ z i, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- Global Lipschitz continuity for NW convolution fields on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_nwField_euclidean {d n : ℕ} [NeZero n]
    (x g : Fin n → EuclideanSpace ℝ (Fin d)) {σ M : ℝ} (hσ : σ ≠ 0)
    (hM : ∀ i, ‖g i‖ ≤ M) :
    LipschitzWith (Real.toNNReal ((Metric.diam (Set.range x) * M) / σ ^ 2)) (nwField x g σ) :=
  lipschitzWith_nwField x g hσ hM

/-- Global Lipschitz bound for NW convolution fields on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_nwField_sub_nwField_le_euclidean {d n : ℕ} [NeZero n]
    (x g : Fin n → EuclideanSpace ℝ (Fin d)) {σ M : ℝ} (hσ : σ ≠ 0)
    (hM : ∀ i, ‖g i‖ ≤ M) (y z : EuclideanSpace ℝ (Fin d)) :
    ‖nwField x g σ y - nwField x g σ z‖ ≤
      ((Metric.diam (Set.range x) * M) / σ ^ 2) * ‖y - z‖ :=
  norm_nwField_sub_nwField_le x g hσ hM y z

end EuclideanSpecialization

/-! ### 7. Two-Cluster Opposite-Gradient Non-Vacuity Witness -/

section TwoClusterWitness

/-- Constructor for points in `EuclideanSpace ℝ (Fin 2)` from planar coordinates. -/
def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

/-- First coordinate projection of `vec2 a b`. -/
@[simp, grind =]
theorem vec2_apply_zero (a b : ℝ) : vec2 a b 0 = a := by
  simp [vec2]

/-- Second coordinate projection of `vec2 a b`. -/
@[simp, grind =]
theorem vec2_apply_one (a b : ℝ) : vec2 a b 1 = b := by
  simp [vec2]

/-- Four-point two-cluster anchor configuration in `ℝ^2` with clusters
`{(-1, 1), (-3, 4)}` and `{(1, -1), (3, -4)}`. -/
def twoClusterAnchors : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 (-1) 1
  | 1 => vec2 (-3) 4
  | 2 => vec2 1 (-1)
  | 3 => vec2 3 (-4)

/-- Opposite unit horizontal anchor gradients `(1, 0)` on cluster `{0, 1}` and `(-1, 0)`
on cluster `{2, 3}`. -/
def twoClusterGrads : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 1 0
  | 1 => vec2 1 0
  | 2 => vec2 (-1) 0
  | 3 => vec2 (-1) 0

private lemma twoClusterGrads_norm_eq_one (i : Fin 4) : ‖twoClusterGrads i‖ = 1 := by
  have hsq : ‖twoClusterGrads i‖ ^ 2 = 1 ^ 2 := by
    fin_cases i <;>
      simp [twoClusterGrads, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma twoCluster_sq_dist_vertical (y a b : ℝ) :
    ‖vec2 0 y - vec2 a b‖ ^ 2 = a ^ 2 + (y - b) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, vec2_apply_zero, vec2_apply_one]
  ring

private lemma twoCluster_neg_two : twoClusterAnchors 2 = - twoClusterAnchors 0 := by
  ext k
  fin_cases k <;> simp [twoClusterAnchors]

private lemma twoCluster_neg_three : twoClusterAnchors 3 = - twoClusterAnchors 1 := by
  ext k
  fin_cases k <;> simp [twoClusterAnchors]

private lemma twoClusterGrads_neg_two : twoClusterGrads 2 = - twoClusterGrads 0 := by
  ext k
  fin_cases k <;> simp [twoClusterGrads]

private lemma twoClusterGrads_neg_three : twoClusterGrads 3 = - twoClusterGrads 1 := by
  ext k
  fin_cases k <;> simp [twoClusterGrads]

/-- Exact midpoint cancellation: at the origin `0 ∈ ℝ^2`, the two-cluster NW field vanishes
for every bandwidth `σ`. -/
theorem nwField_twoCluster_zero (σ : ℝ) :
    nwField twoClusterAnchors twoClusterGrads σ 0 = 0 := by
  have haff2 : gaussianAffinity (twoClusterAnchors 2) σ 0 =
      gaussianAffinity (twoClusterAnchors 0) σ 0 := by
    simp only [gaussianAffinity_def, zero_sub, norm_neg, twoCluster_neg_two]
  have haff3 : gaussianAffinity (twoClusterAnchors 3) σ 0 =
      gaussianAffinity (twoClusterAnchors 1) σ 0 := by
    simp only [gaussianAffinity_def, zero_sub, norm_neg, twoCluster_neg_three]
  have hw2 : nwWeight twoClusterAnchors σ 0 2 = nwWeight twoClusterAnchors σ 0 0 := by
    simp only [nwWeight_def, haff2]
  have hw3 : nwWeight twoClusterAnchors σ 0 3 = nwWeight twoClusterAnchors σ 0 1 := by
    simp only [nwWeight_def, haff3]
  rw [nwField_def, Fin.sum_univ_four, hw2, hw3, twoClusterGrads_neg_two, twoClusterGrads_neg_three]
  module

private lemma nwField_twoCluster_eq_smul (σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    nwField twoClusterAnchors twoClusterGrads σ z =
      ((gaussianAffinity (twoClusterAnchors 0) σ z - gaussianAffinity (twoClusterAnchors 2) σ z +
        (gaussianAffinity (twoClusterAnchors 1) σ z - gaussianAffinity (twoClusterAnchors 3) σ z)) /
        nwPartition twoClusterAnchors σ z) • vec2 1 0 := by
  have hg0 : twoClusterGrads 0 = vec2 1 0 := rfl
  have hg1 : twoClusterGrads 1 = vec2 1 0 := rfl
  have hg2 : twoClusterGrads 2 = - vec2 1 0 := twoClusterGrads_neg_two
  have hg3 : twoClusterGrads 3 = - vec2 1 0 := twoClusterGrads_neg_three
  rw [nwField_def, Fin.sum_univ_four, hg0, hg1, hg2, hg3]
  simp only [nwWeight_def, smul_neg, ← neg_smul, ← add_smul]
  congr 1
  ring

/-- Along the positive vertical axis `(0, y)` (`y > 0`), the two-cluster NW field has strictly
positive first coordinate. -/
theorem nwField_twoCluster_vertical_pos {σ y : ℝ} (hσ : σ ≠ 0) (hy : 0 < y) :
    0 < (nwField twoClusterAnchors twoClusterGrads σ (vec2 0 y)) 0 := by
  rw [nwField_twoCluster_eq_smul, PiLp.smul_apply, smul_eq_mul, vec2_apply_zero, mul_one]
  have hden : 0 < 2 * σ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hσ)
  have h02 : gaussianAffinity (twoClusterAnchors 2) σ (vec2 0 y) <
      gaussianAffinity (twoClusterAnchors 0) σ (vec2 0 y) := by
    simp only [gaussianAffinity_def, twoClusterAnchors, twoCluster_sq_dist_vertical]
    rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right hden]
    linarith
  have h13 : gaussianAffinity (twoClusterAnchors 3) σ (vec2 0 y) <
      gaussianAffinity (twoClusterAnchors 1) σ (vec2 0 y) := by
    simp only [gaussianAffinity_def, twoClusterAnchors, twoCluster_sq_dist_vertical]
    rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right hden]
    linarith
  exact div_pos (add_pos (sub_pos.mpr h02) (sub_pos.mpr h13))
    (nwPartition_pos twoClusterAnchors σ (vec2 0 y))

/-- Along the positive vertical axis `(0, y)` (`y > 0`), the two-cluster NW field does not
vanish. -/
theorem nwField_twoCluster_vertical_ne_zero {σ y : ℝ} (hσ : σ ≠ 0) (hy : 0 < y) :
    nwField twoClusterAnchors twoClusterGrads σ (vec2 0 y) ≠ 0 := by
  intro h0
  have hpos := nwField_twoCluster_vertical_pos hσ hy
  rw [h0, PiLp.zero_apply] at hpos
  exact lt_irrefl 0 hpos

private lemma tendsto_exp_linear_atTop {a b : ℝ} (ha : a < 0) :
    Filter.Tendsto (fun y : ℝ ↦ Real.exp (a * y + b)) Filter.atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  rw [Filter.tendsto_atBot]
  intro M
  rw [Filter.eventually_atTop]
  refine ⟨(M - b) / a, fun y hy ↦ ?_⟩
  have hmul : a * y ≤ a * ((M - b) / a) := mul_le_mul_of_nonpos_left hy ha.le
  have hcancel : a * ((M - b) / a) = M - b := mul_div_cancel₀ (M - b) ha.ne
  linarith

/-- Non-vanishing far-field along the vertical axis: as `y → +∞`, `nwField` at `(0, y)`
converges to the unit vector `(1, 0)`. -/
theorem tendsto_nwField_twoCluster_vertical {σ : ℝ} (hσ : σ ≠ 0) :
    Filter.Tendsto
      (fun y : ℝ ↦ nwField twoClusterAnchors twoClusterGrads σ (vec2 0 y))
      Filter.atTop (nhds (vec2 1 0)) := by
  have hden : 0 < 2 * σ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hσ)
  set ϕ : Fin 4 → ℝ → ℝ := fun i y ↦ gaussianAffinity (twoClusterAnchors i) σ (vec2 0 y)
  have hratio0 : (fun y : ℝ ↦ ϕ 0 y / ϕ 1 y) =
      fun y : ℝ ↦ Real.exp ((-6 / (2 * σ ^ 2)) * y + 23 / (2 * σ ^ 2)) := by
    ext y
    simp only [ϕ, gaussianAffinity_def, twoClusterAnchors, twoCluster_sq_dist_vertical,
      ← Real.exp_sub]
    congr 1
    ring
  have hratio2 : (fun y : ℝ ↦ ϕ 2 y / ϕ 1 y) =
      fun y : ℝ ↦ Real.exp ((-10 / (2 * σ ^ 2)) * y + 23 / (2 * σ ^ 2)) := by
    ext y
    simp only [ϕ, gaussianAffinity_def, twoClusterAnchors, twoCluster_sq_dist_vertical,
      ← Real.exp_sub]
    congr 1
    ring
  have hratio3 : (fun y : ℝ ↦ ϕ 3 y / ϕ 1 y) =
      fun y : ℝ ↦ Real.exp ((-16 / (2 * σ ^ 2)) * y + 0) := by
    ext y
    simp only [ϕ, gaussianAffinity_def, twoClusterAnchors, twoCluster_sq_dist_vertical,
      ← Real.exp_sub]
    congr 1
    ring
  have ht0 : Filter.Tendsto (fun y : ℝ ↦ ϕ 0 y / ϕ 1 y) Filter.atTop (nhds 0) := by
    rw [hratio0]
    exact tendsto_exp_linear_atTop (div_neg_of_neg_of_pos (by norm_num) hden)
  have ht2 : Filter.Tendsto (fun y : ℝ ↦ ϕ 2 y / ϕ 1 y) Filter.atTop (nhds 0) := by
    rw [hratio2]
    exact tendsto_exp_linear_atTop (div_neg_of_neg_of_pos (by norm_num) hden)
  have ht3 : Filter.Tendsto (fun y : ℝ ↦ ϕ 3 y / ϕ 1 y) Filter.atTop (nhds 0) := by
    rw [hratio3]
    exact tendsto_exp_linear_atTop (div_neg_of_neg_of_pos (by norm_num) hden)
  have hcoeff_eq :
      (fun y : ℝ ↦
        (ϕ 0 y - ϕ 2 y + (ϕ 1 y - ϕ 3 y)) / nwPartition twoClusterAnchors σ (vec2 0 y)) =
      fun y : ℝ ↦
        (ϕ 0 y / ϕ 1 y - ϕ 2 y / ϕ 1 y + (1 - ϕ 3 y / ϕ 1 y)) /
          (ϕ 0 y / ϕ 1 y + 1 + ϕ 2 y / ϕ 1 y + ϕ 3 y / ϕ 1 y) := by
    ext y
    have h1_ne : ϕ 1 y ≠ 0 := (gaussianAffinity_pos _ _ _).ne'
    have hpart : nwPartition twoClusterAnchors σ (vec2 0 y) =
        ϕ 0 y + ϕ 1 y + ϕ 2 y + ϕ 3 y := by
      simp only [nwPartition_def, Fin.sum_univ_four, ϕ]
    rw [hpart]
    field_simp
  have htcoeff :
      Filter.Tendsto
        (fun y : ℝ ↦
          (ϕ 0 y - ϕ 2 y + (ϕ 1 y - ϕ 3 y)) / nwPartition twoClusterAnchors σ (vec2 0 y))
        Filter.atTop (nhds 1) := by
    rw [hcoeff_eq]
    have hnum : Filter.Tendsto
        (fun y : ℝ ↦ ϕ 0 y / ϕ 1 y - ϕ 2 y / ϕ 1 y + (1 - ϕ 3 y / ϕ 1 y))
        Filter.atTop (nhds (0 - 0 + (1 - 0))) :=
      (ht0.sub ht2).add (tendsto_const_nhds.sub ht3)
    have hden' : Filter.Tendsto
        (fun y : ℝ ↦ ϕ 0 y / ϕ 1 y + 1 + ϕ 2 y / ϕ 1 y + ϕ 3 y / ϕ 1 y)
        Filter.atTop (nhds (0 + 1 + 0 + 0)) :=
      ((ht0.add tendsto_const_nhds).add ht2).add ht3
    convert hnum.div hden' (by norm_num) using 1
    norm_num
  have hfield_eq :
      (fun y : ℝ ↦ nwField twoClusterAnchors twoClusterGrads σ (vec2 0 y)) =
        fun y : ℝ ↦
          ((ϕ 0 y - ϕ 2 y + (ϕ 1 y - ϕ 3 y)) / nwPartition twoClusterAnchors σ (vec2 0 y)) •
            vec2 1 0 := by
    ext y k
    rw [nwField_twoCluster_eq_smul]
  rw [hfield_eq]
  simpa using htcoeff.smul_const (vec2 1 0)

/-- The diameter of the two-cluster anchor set equals `10`. -/
theorem diam_range_twoClusterAnchors :
    Metric.diam (Set.range twoClusterAnchors) = 10 := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun u hu v hv ↦ ?_
    rcases hu with ⟨i, rfl⟩
    rcases hv with ⟨j, rfl⟩
    rw [dist_eq_norm]
    have hsq : ‖twoClusterAnchors i - twoClusterAnchors j‖ ^ 2 ≤ 10 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      fin_cases i <;> fin_cases j <;> simp [twoClusterAnchors] <;> norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  · have hdist : dist (twoClusterAnchors 1) (twoClusterAnchors 3) = 10 := by
      rw [dist_eq_norm]
      have hsq : ‖twoClusterAnchors 1 - twoClusterAnchors 3‖ ^ 2 = 10 ^ 2 := by
        simp [twoClusterAnchors, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
      (Set.mem_range_self 1) (Set.mem_range_self 3)

/-- Anchor error bound for the two-cluster witness at anchor `1 = (-3, 4)`:
`‖nwField x g σ (x 1) - g 1‖ ≤ 6 * exp(-13 / (2 * σ^2))`. -/
theorem norm_nwField_twoCluster_at_anchor_sub_le (σ : ℝ) :
    ‖nwField twoClusterAnchors twoClusterGrads σ (twoClusterAnchors 1) -
        twoClusterGrads 1‖ ≤
      6 * Real.exp (- 13 / (2 * σ ^ 2)) := by
  have hbase := norm_nwField_at_anchor_sub_le twoClusterAnchors twoClusterGrads σ 1
    (M := 1) fun j ↦ (twoClusterGrads_norm_eq_one j).le
  have hmix : anchorMixing twoClusterAnchors σ 1 ≤ 3 * Real.exp (- 13 / (2 * σ ^ 2)) := by
    classical
    rw [anchorMixing_def]
    have hsum :
        (@Finset.sum (Fin 4) ℝ _ Finset.univ
          (fun j ↦ @ite ℝ (j = 1) (Classical.propDecidable (j = 1)) 0
            (Real.exp (- ‖twoClusterAnchors 1 - twoClusterAnchors j‖ ^ 2 / (2 * σ ^ 2))))) =
        Real.exp (- 13 / (2 * σ ^ 2)) + Real.exp (- 41 / (2 * σ ^ 2)) +
          Real.exp (- 100 / (2 * σ ^ 2)) := by
      rw [Fin.sum_univ_four]
      have hd10 : ‖twoClusterAnchors 1 - twoClusterAnchors 0‖ ^ 2 = 13 := by
        simp [twoClusterAnchors, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
      have hd12 : ‖twoClusterAnchors 1 - twoClusterAnchors 2‖ ^ 2 = 41 := by
        simp [twoClusterAnchors, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
      have hd13 : ‖twoClusterAnchors 1 - twoClusterAnchors 3‖ ^ 2 = 100 := by
        simp [twoClusterAnchors, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
      simp only [Fin.reduceEq, ↓reduceIte, hd10, hd12, hd13]
      ring
    rw [hsum]
    have hden : 0 ≤ 2 * σ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg σ)
    have he1 : Real.exp (- 41 / (2 * σ ^ 2)) ≤ Real.exp (- 13 / (2 * σ ^ 2)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) hden)
    have he2 : Real.exp (- 100 / (2 * σ ^ 2)) ≤ Real.exp (- 13 / (2 * σ ^ 2)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) hden)
    linarith
  have hfrac : anchorMixing twoClusterAnchors σ 1 / (1 + anchorMixing twoClusterAnchors σ 1) ≤
      anchorMixing twoClusterAnchors σ 1 :=
    div_le_self (anchorMixing_nonneg _ _ _)
      (le_add_of_nonneg_right (anchorMixing_nonneg _ _ _))
  linarith

/-- Concrete rational anchor error bound at bandwidth `σ = 7 / 20` (`0.35`):
the anchor approximation error at `(-3, 4)` is strictly less than `10 ^ (-15)`. -/
theorem norm_nwField_twoCluster_at_anchor_sub_lt_concrete :
    ‖nwField twoClusterAnchors twoClusterGrads (7 / 20) (twoClusterAnchors 1) -
        twoClusterGrads 1‖ <
      1 / 10 ^ 15 := by
  have h1 := norm_nwField_twoCluster_at_anchor_sub_le (7 / 20)
  have hexp_arg : (- 13 : ℝ) / (2 * (7 / 20 : ℝ) ^ 2) ≤ - 53 := by norm_num
  have hexp_le : Real.exp (- 13 / (2 * (7 / 20 : ℝ) ^ 2)) ≤ Real.exp (- 53) :=
    Real.exp_le_exp.mpr hexp_arg
  have hexp53 : Real.exp (- 53) < (1 / 2 : ℝ) ^ 53 := by
    have hgt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hinv : (Real.exp 1)⁻¹ < (1 / 2 : ℝ) := by
      rw [one_div]
      exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr hgt
    have hpow : ((Real.exp 1)⁻¹) ^ 53 < (1 / 2 : ℝ) ^ 53 :=
      pow_lt_pow_left₀ hinv (inv_nonneg.mpr (Real.exp_pos 1).le) (by norm_num)
    have hrew : Real.exp (- 53) = ((Real.exp 1)⁻¹) ^ 53 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      norm_num
    rwa [hrew]
  linarith

/-- Global Lipschitz bound on the two-cluster witness with explicit constant `10 / σ^2`. -/
theorem norm_nwField_twoCluster_sub_le {σ : ℝ} (hσ : σ ≠ 0)
    (y z : EuclideanSpace ℝ (Fin 2)) :
    ‖nwField twoClusterAnchors twoClusterGrads σ y -
        nwField twoClusterAnchors twoClusterGrads σ z‖ ≤
      (10 / σ ^ 2) * ‖y - z‖ := by
  have h := norm_nwField_sub_nwField_le_euclidean twoClusterAnchors twoClusterGrads hσ
    (M := 1) (fun j ↦ (twoClusterGrads_norm_eq_one j).le) y z
  rwa [diam_range_twoClusterAnchors, mul_one] at h

/-- Concrete rational global Lipschitz bound on the two-cluster witness at `σ = 7 / 20`:
`‖nwField x g (7 / 20) y - nwField x g (7 / 20) z‖ ≤ (4000 / 49) * ‖y - z‖`. -/
theorem norm_nwField_twoCluster_sub_le_concrete (y z : EuclideanSpace ℝ (Fin 2)) :
    ‖nwField twoClusterAnchors twoClusterGrads (7 / 20) y -
        nwField twoClusterAnchors twoClusterGrads (7 / 20) z‖ ≤
      (4000 / 49) * ‖y - z‖ := by
  have h := norm_nwField_twoCluster_sub_le (by norm_num : (7 / 20 : ℝ) ≠ 0) y z
  have hconst : (10 : ℝ) / (7 / 20 : ℝ) ^ 2 = 4000 / 49 := by norm_num
  rwa [hconst] at h

end TwoClusterWitness

end Papers.arxiv_2605_10996
