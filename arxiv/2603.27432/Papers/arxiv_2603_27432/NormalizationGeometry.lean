module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungbae Chun, "The Geometric Cost of
   Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks", arXiv:2603.27432
   (v1), https://arxiv.org/abs/2603.27432v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Normalization Geometry, Simplex Decomposition, Curvature Thresholds, and Sphere Homology

This module formalizes the geometric constraint results from Sungbae Chun, *"The Geometric Cost
of Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks"*
(`arXiv:2603.27432v1`, compiled labels `sec:normalization`, `sec:curvature`, and `app:homology`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Zero-sum hyperplane (`Section 2.2`)**: the all-ones vector `allOnesVec d` and the linear
   hyperplane `zeroSumHyperplane d = {x ∈ ℝ^d | ∑ i, x i = 0}` of dimension `d - 1` (`0 < d`).
2. **LayerNorm constraint sphere (`Section 2.2`, `Section 5.1`)**: unit-gain zero-bias `LayerNorm`
   maps vectors with positive coordinate variance into `layerNormSphere d`, whose linear span
   equals `zeroSumHyperplane d` of dimension `d - 1` (`2 ≤ d`).
3. **RMSNorm constraint sphere (`Section 2.2`, `Section 5.2`, `Appendix A`)**: unregularized
   `RMSNorm` maps nonzero vectors onto `rmsNormSphere d` of radius `√d`, whose linear span is all
   of `ℝ^d` (`0 < d`).
4. **Open probability simplex and smuggled bias (`Section 2.3`, `Appendix A`)**: the open simplex
   `openSimplex d ⊆ closedStdSimplex d` has full linear span `d`, affine direction `vectorSpan`
   equal to `zeroSumHyperplane d` of dimension `d - 1`, contains no antipodal pairs, and admits
   the centered decomposition `W *ᵥ x = W *ᵥ simplexCenter d x + smuggledBias W`.
5. **Curvature vs. flatness hypersurfaces (`Section 3`)**: curved hypersurfaces (`paraboloidSet`,
   `hyperboloidSet`, `saddleSet`) have full linear span `d`, while `gaussianBumpSet (k + 1) A α`
   exhibits a binary span jump from `k` at `A = 0` to `k + 1` whenever `A ≠ 0` (`0 < α`).
6. **Sphere homology and affine hyperplanes (`Appendix A`)**: the top reduced singular homology
   `H_{d-1}(S^{d-1}; ℤ)` is nontrivial (`1 ≤ d`), and no sphere `{x | ∑ i, (x i)^2 = r^2}`
   (`0 < r`) is contained in a proper affine subspace of `ℝ^d`.
-/

public section

namespace Papers.arxiv_2603_27432

section BasisHelpers

private def stdBasisVec (d : ℕ) (i : Fin d) : Fin d → ℝ :=
  Pi.single i 1

@[simp]
private lemma stdBasisVec_apply (d : ℕ) (i j : Fin d) :
    stdBasisVec d i j = if j = i then 1 else 0 := by
  simp [stdBasisVec, Pi.single_apply]

private lemma sum_stdBasisVec (d : ℕ) (i : Fin d) :
    ∑ j : Fin d, stdBasisVec d i j = 1 := by
  simp

private lemma sum_sq_stdBasisVec (d : ℕ) (i : Fin d) :
    ∑ j : Fin d, (stdBasisVec d i j) ^ 2 = 1 := by
  simp

private lemma sum_sq_smul_stdBasisVec (d : ℕ) (i : Fin d) (c : ℝ) :
    ∑ j : Fin d, (c * stdBasisVec d i j) ^ 2 = c ^ 2 := by
  calc
    ∑ j : Fin d, (c * stdBasisVec d i j) ^ 2
      = c ^ 2 * ∑ j : Fin d, (stdBasisVec d i j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = c ^ 2 := by rw [sum_sq_stdBasisVec, mul_one]

private lemma eq_sum_smul_stdBasisVec {d : ℕ} (x : Fin d → ℝ) :
    x = ∑ i : Fin d, x i • stdBasisVec d i := by
  ext j
  simp [Finset.sum_apply]

end BasisHelpers

/-! ### 1. All-Ones Vector and Zero-Sum Hyperplane -/

section ZeroSumHyperplane

/-- The all-ones vector `𝟏 ∈ ℝ^d` (`Section 2.2`). -/
def allOnesVec (d : ℕ) : Fin d → ℝ := fun _ ↦ 1

/-- Definitional expansion of `allOnesVec`. -/
lemma allOnesVec_def (d : ℕ) : allOnesVec d = fun _ ↦ 1 := by
  ext i
  simp [allOnesVec]

@[simp]
lemma allOnesVec_apply (d : ℕ) (i : Fin d) : allOnesVec d i = 1 := by
  simp [allOnesVec]

/-- Coordinate sum linear functional `x ↦ ∑ i, x i` on `Fin d → ℝ`. -/
noncomputable def coordSumLinearMap (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin d, x i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- Evaluation of `coordSumLinearMap`. -/
@[simp]
lemma coordSumLinearMap_apply (d : ℕ) (x : Fin d → ℝ) :
    coordSumLinearMap d x = ∑ i : Fin d, x i := by
  unfold coordSumLinearMap
  rfl

/-- The zero-sum linear hyperplane `{x ∈ ℝ^d | ∑ i, x i = 0}` (`Section 2.2`). -/
noncomputable def zeroSumHyperplane (d : ℕ) : Submodule ℝ (Fin d → ℝ) :=
  LinearMap.ker (coordSumLinearMap d)

@[simp]
lemma mem_zeroSumHyperplane_iff {d : ℕ} (x : Fin d → ℝ) :
    x ∈ zeroSumHyperplane d ↔ ∑ i : Fin d, x i = 0 :=
  Iff.rfl

/-- For `0 < d`, `zeroSumHyperplane d` has dimension `d - 1` (`Section 2.2`). -/
theorem finrank_zeroSumHyperplane {d : ℕ} (hd : 0 < d) :
    Module.finrank ℝ (zeroSumHyperplane d) = d - 1 := by
  have hrange : LinearMap.range (coordSumLinearMap d) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    exact ⟨r • stdBasisVec d ⟨0, hd⟩, by simp [coordSumLinearMap]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (coordSumLinearMap d)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  change 1 + Module.finrank ℝ (zeroSumHyperplane d) = d at hrk
  omega

end ZeroSumHyperplane

/-! ### 2. LayerNorm Geometry -/

section LayerNormGeometry

/-- Unit-gain, zero-bias `LayerNorm` without epsilon regularization (`Section 2.2`,
`Section 5.1`). -/
noncomputable def layerNormUnit {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  NeuralNetwork.layerNorm 0 1 0 x

/-- Definitional expansion of `layerNormUnit`. -/
lemma layerNormUnit_def {d : ℕ} (x : Fin d → ℝ) :
    layerNormUnit x =
      fun i ↦ (x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x) := by
  ext i
  simp [layerNormUnit, NeuralNetwork.layerNorm_apply]

@[simp]
lemma layerNormUnit_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    layerNormUnit x i =
      (x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x) := by
  simp [layerNormUnit, NeuralNetwork.layerNorm_apply]

/-- The `LayerNorm` constraint manifold `{x ∈ ℝ^d | ∑ i, x i = 0 ∧ ∑ i, (x i)^2 = d}`
(`Section 2.2`). -/
def layerNormSphere (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∑ i : Fin d, x i = 0 ∧ ∑ i : Fin d, (x i) ^ 2 = d}

lemma mem_layerNormSphere_iff {d : ℕ} (x : Fin d → ℝ) :
    x ∈ layerNormSphere d ↔ ∑ i : Fin d, x i = 0 ∧ ∑ i : Fin d, (x i) ^ 2 = d :=
  Iff.rfl

/-- Any vector with strictly positive coordinate variance is mapped by `layerNormUnit` into
`layerNormSphere d` (`Section 2.2`, `Section 5.1`). -/
theorem mem_layerNormSphere_of_coordVar_pos {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hv : 0 < NeuralNetwork.coordVar x) :
    layerNormUnit x ∈ layerNormSphere d := by
  refine ⟨NeuralNetwork.sum_layerNorm_unit_eq_zero hd 0 x, ?_⟩
  have hsq : ∑ i : Fin d, (layerNormUnit x i) ^ 2 =
      (∑ i : Fin d, (x i - NeuralNetwork.coordMean x) ^ 2) / NeuralNetwork.coordVar x := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [layerNormUnit_apply, div_pow, Real.sq_sqrt hv.le]
  rw [hsq, NeuralNetwork.sum_sq_sub_coordMean_eq, mul_div_cancel_right₀ _ hv.ne']

private lemma scaled_diff_mem_layerNormSphere {d : ℕ} (hd : 2 ≤ d) {i₀ i : Fin d}
    (hi : i ≠ i₀) :
    Real.sqrt ((d : ℝ) / 2) • (stdBasisVec d i - stdBasisVec d i₀) ∈ layerNormSphere d := by
  have hd_pos : 0 < (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  rw [mem_layerNormSphere_iff]
  refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, sum_stdBasisVec, sub_self, mul_zero]
  · calc
      ∑ j : Fin d,
          (Real.sqrt ((d : ℝ) / 2) * (stdBasisVec d i j - stdBasisVec d i₀ j)) ^ 2
        = ((d : ℝ) / 2) * ∑ j : Fin d, (stdBasisVec d i j - stdBasisVec d i₀ j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt hd_pos.le]
      _ = ((d : ℝ) / 2) * ∑ j : Fin d, (stdBasisVec d i j + stdBasisVec d i₀ j) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · simp [hji, hi]
          · by_cases hji₀ : j = i₀
            · simp [hji₀, hi.symm]
            · simp [hji, hji₀]
      _ = ((d : ℝ) / 2) * 2 := by
          rw [Finset.sum_add_distrib, sum_stdBasisVec, sum_stdBasisVec]
          norm_num
      _ = d := div_mul_cancel₀ _ two_ne_zero

/-- For `2 ≤ d`, the linear span of `layerNormSphere d` equals `zeroSumHyperplane d`
(`Section 2.2`, `Section 5.1`). -/
theorem span_layerNormSphere_eq_zeroSumHyperplane {d : ℕ} (hd : 2 ≤ d) :
    Submodule.span ℝ (layerNormSphere d) = zeroSumHyperplane d := by
  let S : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (layerNormSphere d)
  change S = zeroSumHyperplane d
  apply le_antisymm
  · rw [Submodule.span_le]
    exact fun _ hx ↦ hx.1
  · intro x hx
    rw [mem_zeroSumHyperplane_iff] at hx
    let i₀ : Fin d := ⟨0, by omega⟩
    have hd_pos : 0 < (d : ℝ) / 2 := by
      have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
      linarith
    have hc_ne : Real.sqrt ((d : ℝ) / 2) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hdiff_mem : ∀ i ∈ Finset.univ.erase i₀,
        stdBasisVec d i - stdBasisVec d i₀ ∈ S := by
      intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hv : Real.sqrt ((d : ℝ) / 2) • (stdBasisVec d i - stdBasisVec d i₀) ∈ S :=
        Submodule.subset_span (scaled_diff_mem_layerNormSphere hd hne)
      have hsmul := S.smul_mem (Real.sqrt ((d : ℝ) / 2))⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsmul
    have hx_eq : x = ∑ i ∈ Finset.univ.erase i₀,
        x i • (stdBasisVec d i - stdBasisVec d i₀) := by
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hj : j = i₀
      · have herase : ∀ i ∈ Finset.univ.erase i₀,
            x i * (stdBasisVec d i j - stdBasisVec d i₀ j) = -x i := by
          intro i hi
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [hj, hne.symm]
        rw [Finset.sum_congr rfl herase, Finset.sum_neg_distrib, hj]
        have hsum := Finset.add_sum_erase Finset.univ (fun i ↦ x i) (Finset.mem_univ i₀)
        linarith
      · have hmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro i _ hij
          simp [hij.symm, hj]
        · intro hnot
          exact (hnot hmem).elim
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i hi ↦ S.smul_mem _ (hdiff_mem i hi)

/-- For `2 ≤ d`, the linear span of `layerNormSphere d` has dimension `d - 1` (`Section 2.2`). -/
theorem finrank_span_layerNormSphere {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℝ (Submodule.span ℝ (layerNormSphere d)) = d - 1 := by
  rw [span_layerNormSphere_eq_zeroSumHyperplane hd, finrank_zeroSumHyperplane (by omega)]

end LayerNormGeometry

/-! ### 3. RMSNorm Geometry -/

section RMSNormGeometry

/-- Unregularized `RMSNorm` scaling onto the sphere of radius `√d` (`Section 2.2`,
`Section 5.2`). -/
noncomputable def rmsNorm {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  x i / Real.sqrt ((∑ j : Fin d, (x j) ^ 2) / d)

/-- Definitional expansion of `rmsNorm`. -/
lemma rmsNorm_def {d : ℕ} (x : Fin d → ℝ) :
    rmsNorm x = fun i ↦ x i / Real.sqrt ((∑ j : Fin d, (x j) ^ 2) / d) := by
  ext i
  simp [rmsNorm]

@[simp]
lemma rmsNorm_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    rmsNorm x i = x i / Real.sqrt ((∑ j : Fin d, (x j) ^ 2) / d) := by
  simp [rmsNorm]

/-- The `RMSNorm` constraint sphere `{x ∈ ℝ^d | ∑ i, (x i)^2 = d}` (`Section 2.2`,
`Appendix A`). -/
def rmsNormSphere (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∑ i : Fin d, (x i) ^ 2 = d}

@[simp]
lemma mem_rmsNormSphere_iff {d : ℕ} (x : Fin d → ℝ) :
    x ∈ rmsNormSphere d ↔ ∑ i : Fin d, (x i) ^ 2 = d :=
  Iff.rfl

/-- Every nonzero vector `x ∈ ℝ^d` (`0 < d`) is projected by `rmsNorm` into `rmsNormSphere d`
(`Section 2.2`). -/
theorem mem_rmsNormSphere_of_ne_zero {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ} (hx : x ≠ 0) :
    rmsNorm x ∈ rmsNormSphere d := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hsum_pos : 0 < ∑ j : Fin d, (x j) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i₀))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hrms_pos : 0 < (∑ j : Fin d, (x j) ^ 2) / d := div_pos hsum_pos hd_pos
  rw [mem_rmsNormSphere_iff]
  have hsq : ∑ i : Fin d, (rmsNorm x i) ^ 2 =
      (∑ i : Fin d, (x i) ^ 2) / ((∑ j : Fin d, (x j) ^ 2) / d) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rmsNorm_apply, div_pow, Real.sq_sqrt hrms_pos.le]
  rw [hsq]
  field_simp [hsum_pos.ne', hd_pos.ne']

/-- For `0 < d`, `rmsNormSphere d` spans all of `ℝ^d` (`Section 2.2`, `Appendix A`). -/
theorem span_rmsNormSphere_eq_top {d : ℕ} (hd : 0 < d) :
    Submodule.span ℝ (rmsNormSphere d) = ⊤ := by
  let S : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (rmsNormSphere d)
  change S = ⊤
  rw [eq_top_iff]
  intro x _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hbasis : ∀ i : Fin d, stdBasisVec d i ∈ S := by
    intro i
    have hmem : Real.sqrt d • stdBasisVec d i ∈ rmsNormSphere d := by
      rw [mem_rmsNormSphere_iff]
      have hsq := sum_sq_smul_stdBasisVec d i (Real.sqrt d)
      rwa [Real.sq_sqrt hd_pos.le] at hsq
    have hsp := S.smul_mem (Real.sqrt d)⁻¹ (Submodule.subset_span hmem)
    rwa [smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul] at hsp
  rw [eq_sum_smul_stdBasisVec x]
  exact Submodule.sum_mem _ fun i _ ↦ S.smul_mem _ (hbasis i)

/-- For `0 < d`, the linear span of `rmsNormSphere d` has full dimension `d` (`Section 2.2`,
`Section 5.2`). -/
theorem finrank_span_rmsNormSphere {d : ℕ} (hd : 0 < d) :
    Module.finrank ℝ (Submodule.span ℝ (rmsNormSphere d)) = d := by
  rw [span_rmsNormSphere_eq_top hd, finrank_top, Module.finrank_fin_fun]

end RMSNormGeometry

/-! ### 4. Standard Open Simplex and Smuggled Bias Decomposition -/

section OpenSimplexAndSmuggledBias

/-- The open probability simplex `Σ^{d-1} = {x ∈ ℝ^d | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}`
(`Section 2.3`, `Appendix A`). -/
def openSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i = 1}

/-- The closed probability simplex `{x ∈ ℝ^d | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}` (`Section 2.3`). -/
def closedStdSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i = 1}

lemma mem_openSimplex_iff {d : ℕ} (x : Fin d → ℝ) :
    x ∈ openSimplex d ↔ (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i = 1 :=
  Iff.rfl

lemma mem_closedStdSimplex_iff {d : ℕ} (x : Fin d → ℝ) :
    x ∈ closedStdSimplex d ↔ (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i = 1 :=
  Iff.rfl

/-- The open simplex is contained in the closed standard simplex (`Section 2.3`). -/
theorem openSimplex_subset_closedStdSimplex (d : ℕ) : openSimplex d ⊆ closedStdSimplex d :=
  fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2⟩

private lemma barycenter_mem_openSimplex {d : ℕ} (hd : 0 < d) :
    (1 / (d : ℝ)) • allOnesVec d ∈ openSimplex d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [mem_openSimplex_iff]
  refine ⟨fun _ ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]
    exact div_pos zero_lt_one hd_pos
  · simp [mul_inv_cancel₀ hd_pos.ne']

private lemma perturbed_basis_mem_openSimplex {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (1 / (2 * (d : ℝ))) • allOnesVec d + (1 / 2 : ℝ) • stdBasisVec d i ∈ openSimplex d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [mem_openSimplex_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]
    have h1 : 0 < 1 / (2 * (d : ℝ)) := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * stdBasisVec d i j := by
      by_cases hji : j = i <;> simp [hji]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      sum_stdBasisVec]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hd_ne]
    ring

/-- For `0 < d`, the linear span of `openSimplex d` is all of `ℝ^d` (`Section 2.3`,
`Section 5.3`). -/
theorem span_openSimplex_eq_top {d : ℕ} (hd : 0 < d) :
    Submodule.span ℝ (openSimplex d) = ⊤ := by
  let S : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (openSimplex d)
  change S = ⊤
  rw [eq_top_iff]
  intro x _
  have hb₀ : (1 / (d : ℝ)) • allOnesVec d ∈ S :=
    Submodule.subset_span (barycenter_mem_openSimplex hd)
  have hbasis : ∀ i : Fin d, stdBasisVec d i ∈ S := by
    intro i
    have hp : (1 / (2 * (d : ℝ))) • allOnesVec d + (1 / 2 : ℝ) • stdBasisVec d i ∈ S :=
      Submodule.subset_span (perturbed_basis_mem_openSimplex hd i)
    have hdiff := S.sub_mem hp (S.smul_mem (1 / 2 : ℝ) hb₀)
    have hvec : (1 / (2 * (d : ℝ))) • allOnesVec d + (1 / 2 : ℝ) • stdBasisVec d i -
        (1 / 2 : ℝ) • ((1 / (d : ℝ)) • allOnesVec d) = (1 / 2 : ℝ) • stdBasisVec d i := by
      ext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]
      ring
    rw [hvec] at hdiff
    have hscale := S.smul_mem (2 : ℝ) hdiff
    rwa [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at hscale
  rw [eq_sum_smul_stdBasisVec x]
  exact Submodule.sum_mem _ fun i _ ↦ S.smul_mem _ (hbasis i)

/-- For `0 < d`, the linear span of `openSimplex d` has full dimension `d` (`Section 2.3`). -/
theorem finrank_span_openSimplex {d : ℕ} (hd : 0 < d) :
    Module.finrank ℝ (Submodule.span ℝ (openSimplex d)) = d := by
  rw [span_openSimplex_eq_top hd, finrank_top, Module.finrank_fin_fun]

private lemma vectorSpan_openSimplex_eq_zeroSumHyperplane {d : ℕ} (hd : 0 < d) :
    vectorSpan ℝ (openSimplex d) = zeroSumHyperplane d := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [vsub_eq_sub, SetLike.mem_coe, mem_zeroSumHyperplane_iff]
    simp [Finset.sum_sub_distrib, hx.2, hy.2]
  · intro v hv
    rw [mem_zeroSumHyperplane_iff] at hv
    by_cases hv0 : v = 0
    · subst hv0
      exact Submodule.zero_mem _
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
      let M : ℝ := ∑ i : Fin d, |v i|
      have hM_pos : 0 < M :=
        lt_of_lt_of_le (abs_pos.mpr hi₀)
          (Finset.single_le_sum (fun i _ ↦ abs_nonneg (v i)) (Finset.mem_univ i₀))
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      let b₀ : Fin d → ℝ := (1 / (d : ℝ)) • allOnesVec d
      let t : ℝ := 1 / (2 * (d : ℝ) * M)
      have ht_pos : 0 < t := by positivity
      have hb₀_mem : b₀ ∈ openSimplex d := barycenter_mem_openSimplex hd
      have hbt_mem : b₀ + t • v ∈ openSimplex d := by
        rw [mem_openSimplex_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · have habs : |v i| ≤ M :=
            Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)
          have hbound : t * |v i| ≤ 1 / (2 * (d : ℝ)) := by
            calc
              t * |v i| ≤ t * M := mul_le_mul_of_nonneg_left habs ht_pos.le
              _ = 1 / (2 * (d : ℝ)) := by
                dsimp [t]
                field_simp [hd_pos.ne', hM_pos.ne']
          have hneg : -(1 / (2 * (d : ℝ))) ≤ t * v i := by
            have := neg_abs_le (v i)
            nlinarith
          simp only [b₀, Pi.add_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]
          have : 0 < 1 / (2 * (d : ℝ)) := by positivity
          have : 1 / (d : ℝ) = 2 * (1 / (2 * (d : ℝ))) := by ring
          linarith
        · simp [Finset.sum_add_distrib, hb₀_mem.2, ← Finset.mul_sum, hv]
      have hvsub : (b₀ + t • v) -ᵥ b₀ ∈ vectorSpan ℝ (openSimplex d) := by
        rw [vectorSpan_def]
        exact Submodule.subset_span ⟨b₀ + t • v, hbt_mem, b₀, hb₀_mem, rfl⟩
      rw [vsub_eq_sub, add_sub_cancel_left] at hvsub
      have hscale := Submodule.smul_mem (vectorSpan ℝ (openSimplex d)) t⁻¹ hvsub
      rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hscale

/-- For `0 < d`, the affine direction `vectorSpan ℝ (openSimplex d)` has dimension `d - 1`
(`Section 2.3`, `Appendix A`). -/
theorem finrank_vectorSpan_openSimplex {d : ℕ} (hd : 0 < d) :
    Module.finrank ℝ (vectorSpan ℝ (openSimplex d)) = d - 1 := by
  rw [vectorSpan_openSimplex_eq_zeroSumHyperplane hd, finrank_zeroSumHyperplane hd]

/-- No point `x ∈ openSimplex d` (`0 < d`) has its antipode `-x` in `openSimplex d`
(`Appendix A`). -/
theorem openSimplex_not_antipodal {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ} (hx : x ∈ openSimplex d) :
    -x ∉ openSimplex d := by
  intro hneg
  have hpos := hx.1 ⟨0, hd⟩
  have hneg0 := hneg.1 ⟨0, hd⟩
  simp only [Pi.neg_apply, Left.neg_pos_iff] at hneg0
  linarith

/-- Centering translation `x' = x - (1 / d) • 𝟏` shifting the probability hyperplane to the
origin (`Section 2.3`). -/
noncomputable def simplexCenter (d : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  x - (1 / (d : ℝ)) • allOnesVec d

/-- Definitional expansion of `simplexCenter`. -/
lemma simplexCenter_def (d : ℕ) (x : Fin d → ℝ) :
    simplexCenter d x = x - (1 / (d : ℝ)) • allOnesVec d := by
  ext i
  simp [simplexCenter]

@[simp]
lemma simplexCenter_apply (d : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    simplexCenter d x i = x i - 1 / (d : ℝ) := by
  simp [simplexCenter]

/-- The smuggled bias `b_smuggled = (1 / d) • W *ᵥ 𝟏` extracted from simplex inputs
(`Section 2.3`). -/
noncomputable def smuggledBias {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) : Fin m → ℝ :=
  (1 / (d : ℝ)) • W.mulVec (allOnesVec d)

/-- Definitional expansion of `smuggledBias`. -/
lemma smuggledBias_def {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    smuggledBias W = (1 / (d : ℝ)) • W.mulVec (allOnesVec d) := by
  ext i
  simp [smuggledBias]

@[simp]
lemma smuggledBias_apply {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
    smuggledBias W i = (1 / (d : ℝ)) * W.mulVec (allOnesVec d) i := by
  simp [smuggledBias]

/-- Any vector summing to `1` (`0 < d`) centers into `zeroSumHyperplane d` (`Section 2.3`). -/
theorem mem_zeroSumHyperplane_simplexCenter {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hx : ∑ i : Fin d, x i = 1) :
    simplexCenter d x ∈ zeroSumHyperplane d := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [mem_zeroSumHyperplane_iff]
  simp [Finset.sum_sub_distrib, hx, mul_inv_cancel₀ hd_ne]

/-- On unit-sum vectors (`0 < d`), `simplexCenter d x` lies in `zeroSumHyperplane d` and
`W *ᵥ x` decomposes as `W *ᵥ simplexCenter d x + smuggledBias W` (`Section 2.3`,
`Proposition 1`). -/
theorem simplex_mulVec_decomp {m d : ℕ} (hd : 0 < d) (W : Matrix (Fin m) (Fin d) ℝ)
    {x : Fin d → ℝ} (hx : ∑ i : Fin d, x i = 1) :
    simplexCenter d x ∈ zeroSumHyperplane d ∧
      W.mulVec x = W.mulVec (simplexCenter d x) + smuggledBias W := by
  refine ⟨mem_zeroSumHyperplane_simplexCenter hd hx, ?_⟩
  have hx_eq : x = simplexCenter d x + (1 / (d : ℝ)) • allOnesVec d :=
    (sub_add_cancel x ((1 / (d : ℝ)) • allOnesVec d)).symm
  conv_lhs => rw [hx_eq]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, smuggledBias_def]

end OpenSimplexAndSmuggledBias

/-! ### 5. Curvature vs. Flatness Hypersurfaces -/

section CurvatureHypersurfaces

private def graphHypersurface {k : ℕ} (f : (Fin k → ℝ) → ℝ) : Set (Fin (k + 1) → ℝ) :=
  {x | x (Fin.last k) = f (fun j ↦ x (Fin.castSucc j))}

private lemma snoc_mem_graphHypersurface {k : ℕ} (f : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) :
    Fin.snoc u (f u) ∈ graphHypersurface f := by
  simp [graphHypersurface]

private lemma span_graphHypersurface_eq_top_of_even {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (heven : ∀ j : Fin k, f (-stdBasisVec k j) = f (stdBasisVec k j))
    (hne : ∃ u₀ : Fin k → ℝ, f u₀ ≠ f 0) :
    Submodule.span ℝ (graphHypersurface f) = ⊤ := by
  let S : Submodule ℝ (Fin (k + 1) → ℝ) := Submodule.span ℝ (graphHypersurface f)
  change S = ⊤
  rw [eq_top_iff]
  intro x _
  have hcast_mem : ∀ j : Fin k, stdBasisVec (k + 1) (Fin.castSucc j) ∈ S := by
    intro j
    let e : Fin k → ℝ := stdBasisVec k j
    have hdiff := S.sub_mem (Submodule.subset_span (snoc_mem_graphHypersurface f e))
      (Submodule.subset_span (snoc_mem_graphHypersurface f (-e)))
    have hvec : Fin.snoc e (f e) - Fin.snoc (-e) (f (-e)) =
        (2 : ℝ) • stdBasisVec (k + 1) (Fin.castSucc j) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [e, heven j, (Fin.ne_of_lt (Fin.castSucc_lt_last j)).symm]
      · intro r
        simp only [Pi.sub_apply, Fin.snoc_castSucc, Pi.neg_apply, sub_neg_eq_add,
          Pi.smul_apply, smul_eq_mul, stdBasisVec_apply, Fin.castSucc_inj, e]
        by_cases hrj : r = j
        · simp only [hrj, ↓reduceIte]
          norm_num
        · simp [hrj]
    rw [hvec] at hdiff
    have hscale := S.smul_mem (1 / 2 : ℝ) hdiff
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hscale
  obtain ⟨u₀, hu₀⟩ := hne
  have hlast_mem : stdBasisVec (k + 1) (Fin.last k) ∈ S := by
    have hdiff := S.sub_mem (Submodule.subset_span (snoc_mem_graphHypersurface f u₀))
      (Submodule.subset_span (snoc_mem_graphHypersurface f 0))
    have hsum_cast : (∑ j : Fin k, u₀ j • stdBasisVec (k + 1) (Fin.castSucc j)) ∈ S :=
      Submodule.sum_mem _ fun j _ ↦ S.smul_mem _ (hcast_mem j)
    have hsub := S.sub_mem hdiff hsum_cast
    have hvec : Fin.snoc u₀ (f u₀) - Fin.snoc (0 : Fin k → ℝ) (f 0) -
        ∑ j : Fin k, u₀ j • stdBasisVec (k + 1) (Fin.castSucc j) =
        (f u₀ - f 0) • stdBasisVec (k + 1) (Fin.last k) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Finset.sum_apply, Fin.ne_of_gt (Fin.castSucc_lt_last _)]
      · intro r
        simp [Finset.sum_apply, Fin.ne_of_lt (Fin.castSucc_lt_last r)]
    rw [hvec] at hsub
    have hscale := S.smul_mem (f u₀ - f 0)⁻¹ hsub
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hu₀), one_smul] at hscale
  have hx_eq : x = (∑ j : Fin k, x (Fin.castSucc j) • stdBasisVec (k + 1) (Fin.castSucc j)) +
      x (Fin.last k) • stdBasisVec (k + 1) (Fin.last k) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Finset.sum_apply, Fin.ne_of_gt (Fin.castSucc_lt_last _)]
    · intro r
      simp [Finset.sum_apply, Fin.ne_of_lt (Fin.castSucc_lt_last r)]
  rw [hx_eq]
  exact S.add_mem (Submodule.sum_mem _ fun j _ ↦ S.smul_mem _ (hcast_mem j))
    (S.smul_mem _ hlast_mem)

/-- The paraboloid hypersurface `{x ∈ ℝ^d | x_{d-1} = ∑ j < d - 1, (x_j)^2}` (`Section 3`). -/
def paraboloidSet (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∃ hd : 0 < d,
    x ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)) =
      ∑ j : Fin (d - 1), (x ((Fin.castSucc j).cast (Nat.sub_add_cancel hd))) ^ 2}

/-- Definitional expansion of `paraboloidSet`. -/
lemma paraboloidSet_def (d : ℕ) :
    paraboloidSet d =
      {x | ∃ hd : 0 < d,
        x ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)) =
          ∑ j : Fin (d - 1), (x ((Fin.castSucc j).cast (Nat.sub_add_cancel hd))) ^ 2} := by
  unfold paraboloidSet
  rfl

/-- Membership characterization for `paraboloidSet`. -/
lemma mem_paraboloidSet_iff {d : ℕ} (x : Fin d → ℝ) :
    x ∈ paraboloidSet d ↔
      ∃ hd : 0 < d,
        x ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)) =
          ∑ j : Fin (d - 1), (x ((Fin.castSucc j).cast (Nat.sub_add_cancel hd))) ^ 2 := by
  unfold paraboloidSet
  exact Iff.rfl

/-- Membership characterization for `paraboloidSet (k + 1)`. -/
lemma mem_paraboloidSet_succ_iff {k : ℕ} (x : Fin (k + 1) → ℝ) :
    x ∈ paraboloidSet (k + 1) ↔
      x (Fin.last k) = ∑ j : Fin k, (x (Fin.castSucc j)) ^ 2 := by
  simp [mem_paraboloidSet_iff]

/-- For `2 ≤ d`, `paraboloidSet d` has full linear span dimension `d` (`Section 3`). -/
theorem finrank_span_paraboloidSet {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℝ (Submodule.span ℝ (paraboloidSet d)) = d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 0 < k := by omega
  have hset : paraboloidSet (k + 1) =
      graphHypersurface (fun u : Fin k → ℝ ↦ ∑ j : Fin k, (u j) ^ 2) := by
    ext x
    simp [paraboloidSet, graphHypersurface]
  rw [hset, span_graphHypersurface_eq_top_of_even]
  · rw [finrank_top, Module.finrank_fin_fun]
  · intro j
    simp
  · exact ⟨stdBasisVec k ⟨0, hk⟩, by simp⟩

/-- The upper sheet of the hyperboloid `{x ∈ ℝ^d | x_{d-1} = √(1 + ∑ j < d - 1, (x_j)^2)}`
(`Section 3`). -/
noncomputable def hyperboloidSet (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∃ hd : 0 < d,
    x ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)) =
      Real.sqrt (1 + ∑ j : Fin (d - 1), (x ((Fin.castSucc j).cast (Nat.sub_add_cancel hd))) ^ 2)}

/-- Definitional expansion of `hyperboloidSet`. -/
lemma hyperboloidSet_def (d : ℕ) :
    hyperboloidSet d =
      {x | ∃ hd : 0 < d,
        x ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)) =
          Real.sqrt
            (1 + ∑ j : Fin (d - 1), (x ((Fin.castSucc j).cast (Nat.sub_add_cancel hd))) ^ 2)} := by
  unfold hyperboloidSet
  rfl

/-- Membership characterization for `hyperboloidSet`. -/
lemma mem_hyperboloidSet_iff {d : ℕ} (x : Fin d → ℝ) :
    x ∈ hyperboloidSet d ↔
      ∃ hd : 0 < d,
        x ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)) =
          Real.sqrt
            (1 + ∑ j : Fin (d - 1), (x ((Fin.castSucc j).cast (Nat.sub_add_cancel hd))) ^ 2) := by
  unfold hyperboloidSet
  exact Iff.rfl

/-- Membership characterization for `hyperboloidSet (k + 1)`. -/
lemma mem_hyperboloidSet_succ_iff {k : ℕ} (x : Fin (k + 1) → ℝ) :
    x ∈ hyperboloidSet (k + 1) ↔
      x (Fin.last k) = Real.sqrt (1 + ∑ j : Fin k, (x (Fin.castSucc j)) ^ 2) := by
  simp [mem_hyperboloidSet_iff]

/-- For `2 ≤ d`, `hyperboloidSet d` has full linear span dimension `d` (`Section 3`). -/
theorem finrank_span_hyperboloidSet {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℝ (Submodule.span ℝ (hyperboloidSet d)) = d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 0 < k := by omega
  have hset : hyperboloidSet (k + 1) =
      graphHypersurface (fun u : Fin k → ℝ ↦ Real.sqrt (1 + ∑ j : Fin k, (u j) ^ 2)) := by
    ext x
    simp [hyperboloidSet, graphHypersurface]
  rw [hset, span_graphHypersurface_eq_top_of_even]
  · rw [finrank_top, Module.finrank_fin_fun]
  · intro j
    simp
  · refine ⟨stdBasisVec k ⟨0, hk⟩, ?_⟩
    simp only [sum_sq_stdBasisVec, Pi.zero_apply, ne_eq, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero, Real.sqrt_one]
    norm_num

/-- The hyperbolic saddle hypersurface `{x ∈ ℝ^5 | x_4 = x_0^2 + x_1^2 - x_2^2 - x_3^2}`
(`Section 3`). -/
def saddleSet : Set (Fin 5 → ℝ) :=
  {x | x 4 = (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2}

/-- Definitional expansion of `saddleSet`. -/
lemma saddleSet_def :
    saddleSet = {x : Fin 5 → ℝ | x 4 = (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2} := by
  unfold saddleSet
  rfl

/-- Membership characterization for `saddleSet`. -/
lemma mem_saddleSet_iff (x : Fin 5 → ℝ) :
    x ∈ saddleSet ↔ x 4 = (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2 := by
  unfold saddleSet
  exact Iff.rfl

/-- The saddle hypersurface `saddleSet` in `ℝ^5` has full linear span dimension `5`
(`Section 3`). -/
theorem finrank_span_saddleSet :
    Module.finrank ℝ (Submodule.span ℝ saddleSet) = 5 := by
  have hset : saddleSet = graphHypersurface
      (fun u : Fin 4 → ℝ ↦ (u 0) ^ 2 + (u 1) ^ 2 - (u 2) ^ 2 - (u 3) ^ 2) := by
    ext x
    rfl
  rw [hset, span_graphHypersurface_eq_top_of_even]
  · rw [finrank_top, Module.finrank_fin_fun]
  · intro j
    simp
  · exact ⟨stdBasisVec 4 0, by simp⟩

/-- The Gaussian-bump perturbation `{x ∈ ℝ^d | x_{d-1} = A * exp(-α * ∑ j < d - 1, (x_j)^2)}`
(`Section 3`). -/
noncomputable def gaussianBumpSet (d : ℕ) (A α : ℝ) : Set (Fin d → ℝ) :=
  {x | ∃ hd : 0 < d,
    x ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)) =
      A * Real.exp
        (-α * ∑ j : Fin (d - 1), (x ((Fin.castSucc j).cast (Nat.sub_add_cancel hd))) ^ 2)}

/-- Definitional expansion of `gaussianBumpSet`. -/
lemma gaussianBumpSet_def (d : ℕ) (A α : ℝ) :
    gaussianBumpSet d A α =
      {x | ∃ hd : 0 < d,
        x ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)) =
          A * Real.exp
            (-α * ∑ j : Fin (d - 1),
              (x ((Fin.castSucc j).cast (Nat.sub_add_cancel hd))) ^ 2)} := by
  unfold gaussianBumpSet
  rfl

/-- Membership characterization for `gaussianBumpSet`. -/
lemma mem_gaussianBumpSet_iff {d : ℕ} (A α : ℝ) (x : Fin d → ℝ) :
    x ∈ gaussianBumpSet d A α ↔
      ∃ hd : 0 < d,
        x ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)) =
          A * Real.exp
            (-α * ∑ j : Fin (d - 1),
              (x ((Fin.castSucc j).cast (Nat.sub_add_cancel hd))) ^ 2) := by
  unfold gaussianBumpSet
  exact Iff.rfl

/-- Membership characterization for `gaussianBumpSet (k + 1) A α`. -/
lemma mem_gaussianBumpSet_succ_iff {k : ℕ} (A α : ℝ) (x : Fin (k + 1) → ℝ) :
    x ∈ gaussianBumpSet (k + 1) A α ↔
      x (Fin.last k) = A * Real.exp (-α * ∑ j : Fin k, (x (Fin.castSucc j)) ^ 2) := by
  simp [mem_gaussianBumpSet_iff]

private def lastCoordProj (k : ℕ) : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x (Fin.last k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_ker_lastCoordProj (k : ℕ) :
    Module.finrank ℝ (LinearMap.ker (lastCoordProj k)) = k := by
  have hrange : LinearMap.range (lastCoordProj k) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    exact ⟨r • stdBasisVec (k + 1) (Fin.last k), by simp [lastCoordProj]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (lastCoordProj k)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  omega

/-- Binary curvature-vs-flatness threshold for `gaussianBumpSet (k + 1) A α` (`1 ≤ k`,
`0 < α`): the linear span dimension is `k` when `A = 0` and jumps to `k + 1` for every
`A ≠ 0` (`Section 3`). -/
theorem finrank_span_gaussianBumpSet {k : ℕ} (hk : 1 ≤ k) {A α : ℝ} (hα : 0 < α) :
    (A = 0 → Module.finrank ℝ (Submodule.span ℝ (gaussianBumpSet (k + 1) A α)) = k) ∧
      (A ≠ 0 → Module.finrank ℝ (Submodule.span ℝ (gaussianBumpSet (k + 1) A α)) = k + 1) := by
  refine ⟨fun hA0 ↦ ?_, fun hAne ↦ ?_⟩
  · subst hA0
    have hset : gaussianBumpSet (k + 1) 0 α = (LinearMap.ker (lastCoordProj k) : Set _) := by
      ext x
      simp [gaussianBumpSet, lastCoordProj]
    rw [hset, Submodule.span_eq, finrank_ker_lastCoordProj k]
  · have hset : gaussianBumpSet (k + 1) A α =
        graphHypersurface (fun u : Fin k → ℝ ↦ A * Real.exp (-α * ∑ j : Fin k, (u j) ^ 2)) := by
      ext x
      simp [gaussianBumpSet, graphHypersurface]
    rw [hset, span_graphHypersurface_eq_top_of_even]
    · rw [finrank_top, Module.finrank_fin_fun]
    · intro j
      simp
    · refine ⟨stdBasisVec k ⟨0, by omega⟩, ?_⟩
      simp only [sum_sq_stdBasisVec, mul_one, Pi.zero_apply, ne_eq,
        zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero, Real.exp_zero]
      intro heq
      have hexp : Real.exp (-α) = 1 := mul_left_cancel₀ hAne (heq.trans (mul_one A).symm)
      have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
      linarith

end CurvatureHypersurfaces

/-! ### 6. Appendix A Homology vs. Hyperplane Containment -/

section AppendixAHomology

/-- For `1 ≤ d`, the `(d - 1)`-st reduced singular homology group `H_{d-1}(S^{d-1}; ℤ)` is
nontrivial (`Appendix A`). -/
theorem sphere_reducedHomology_nontrivial {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d - 1)).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hsub : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
  rw [hsub]
  let iso := TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
    (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)
  refine ⟨⟨iso.inv (1 : ℤ), iso.inv (0 : ℤ), fun h ↦ ?_⟩⟩
  have hhom : iso.hom (iso.inv (1 : ℤ)) = iso.hom (iso.inv (0 : ℤ)) := congrArg iso.hom h
  have h1 : iso.hom (iso.inv (1 : ℤ)) = (1 : ℤ) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom iso.inv_hom_id) (1 : ℤ)
  have h0 : iso.hom (iso.inv (0 : ℤ)) = (0 : ℤ) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom iso.inv_hom_id) (0 : ℤ)
  rw [h1, h0] at hhom
  exact one_ne_zero hhom

/-- For `1 ≤ d`, the `(d - 1)`-st reduced singular homology group `H_{d-1}(S^{d-1}; ℤ)` is
nonempty (`Appendix A`). -/
theorem sphere_reducedHomology_nonempty {d : ℕ} (hd : 1 ≤ d) :
    Nonempty ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d - 1)).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  have := sphere_reducedHomology_nontrivial hd
  infer_instance

/-- No sphere `{x ∈ ℝ^d | ∑ i, (x i)^2 = r^2}` (`1 ≤ d`, `0 < r`) is contained in any proper
affine subspace of `ℝ^d` (`Appendix A`). -/
theorem sphere_not_subset_proper_affineHyperplane {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {H : AffineSubspace ℝ (Fin d → ℝ)}
    (hsub : ∀ x : Fin d → ℝ, ∑ i : Fin d, (x i) ^ 2 = r ^ 2 → x ∈ H) :
    H = ⊤ := by
  have hpos_mem : ∀ i : Fin d, r • stdBasisVec d i ∈ H :=
    fun i ↦ hsub _ (sum_sq_smul_stdBasisVec d i r)
  have hneg_mem : ∀ i : Fin d, -(r • stdBasisVec d i) ∈ H := fun i ↦ by
    refine hsub _ ?_
    simp
  have hdir_basis : ∀ i : Fin d, stdBasisVec d i ∈ H.direction := by
    intro i
    have hvsub := AffineSubspace.vsub_mem_direction (hpos_mem i) (hneg_mem i)
    have hvec : r • stdBasisVec d i -ᵥ -(r • stdBasisVec d i) = (2 * r) • stdBasisVec d i := by
      ext j
      by_cases hji : j = i <;> simp [hji, two_mul]
    rw [hvec] at hvsub
    have hscale := H.direction.smul_mem (2 * r)⁻¹ hvsub
    rwa [smul_smul, inv_mul_cancel₀ (by linarith), one_smul] at hscale
  have hdir_top : H.direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [eq_sum_smul_stdBasisVec v]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hdir_basis i)
  rw [eq_top_iff]
  intro y _
  have hdiff : y -ᵥ (r • stdBasisVec d ⟨0, hd⟩) ∈ H.direction := by
    rw [hdir_top]
    trivial
  simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdiff (hpos_mem ⟨0, hd⟩)

end AppendixAHomology

end Papers.arxiv_2603_27432

end
