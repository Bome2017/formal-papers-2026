module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanzhou Chen, Ashwin Pananjady, "Signal
   recovery in the polychromatic computed tomography model: Injectivity and complexity",
   arXiv:2609.23040 (v1), https://arxiv.org/abs/2609.23040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.MeasureTheory.Measure.Haar.Unique
public import Papers.arxiv_2609_23040.PronyAndStageRecovery
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Random Orthogonal Measurement Ensembles, Lemma 2, and Theorem 1 (Injectivity Threshold)

This module formalizes Lemma 2 (`\label{lem_2}`, Section 3.1) and Theorem 1
(`\label{thm:injectivity}`, Sections 2.1 and 3.1) of Xuanzhou Chen and Ashwin Pananjady,
*"Signal recovery in the polychromatic computed tomography model: Injectivity and complexity"*
(`arXiv:2609.23040v1`):

1. **Orthonormal columns of $R \in \mathrm{O}(d)$ and basis reconstruction**:
   Each orthogonal matrix `R : Matrix.orthogonalGroup (Fin d) ℝ` induces an orthonormal basis
   `orthogonalBasisOfMatrix R` of `EuclideanSpace ℝ (Fin d)` whose vectors `orthogonalColumn R ℓ`
   are the columns $r_1, \dots, r_d$ of `R`, satisfying the exact expansion
   $$x_j^* = \sum_{\ell=1}^d \langle r_\ell, x_j^* \rangle\, r_\ell.$$
2. **Surface measure zero of hyperplane slices on $\mathbb{S}^{d-1}$**:
   For every nonzero difference vector $\Delta_{jk} = x_j^* - x_k^* \neq 0$, the equatorial slice
   $\{r \in \mathbb{S}^{d-1} : \langle r, \Delta_{jk} \rangle = 0\}$ has measure zero under the
   surface measure `(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere`
   (`toSphere_volume_sphereOrthogonalSlice_eq_zero`).
3. **Lemma 2**:
   Under the uniform probability measure `uniformOrthogonalMeasure d` (normalized Haar measure
   `TauCeti.orthogonalGroupMeasure d`) on `Matrix.orthogonalGroup (Fin d) ℝ`, the first column
   $r_1$ pushes forward to the uniform surface measure on $\mathbb{S}^{d-1}$. By the union bound
   over all $\binom{W}{2}$ distinct pairs $j \neq k$, if $x_1^*, \dots, x_W^*$ are distinct, then
   $\langle r_1, x_1^* \rangle, \dots, \langle r_1, x_W^* \rangle$ are distinct with probability 1
   (`lemma_2_distinct_ae`, `lemma_2_distinct_prob_one`).
4. **Theorem 1**:
   Combining Lemma 1 and Lemma 2 with the orthonormal basis expansion
   $x_j^* = \sum_{\ell=1}^d \langle r_\ell, x_j^* \rangle r_\ell$, under the random measurement
   ensemble `\eqref{eq:measurement-ensemble}` of size $n = W d + W - 1$, the unknown signal vectors
   $(x_j^*)_{j=1}^W$ are uniquely recoverable from $(a_i, y_i)_{i=1}^n$ with probability 1
   (`theorem_1_injectivity_up_to_perm_ae`, `theorem_1_injectivity_up_to_perm_prob_one`,
   `theorem_1_injectivity_of_injective_spectrum_ae`,
   `theorem_1_injectivity_of_injective_spectrum_prob_one`, `unique_recovery_of_strictMono`,
   `theorem_1_injectivity_sorted_ae`), supplemented by a concrete equal-weights non-uniqueness
   counterexample (`equal_weights_theorem_1_counterexample`) and a concrete non-vacuity witness
   (`theorem_1_nonvacuity_witness`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_23040

open scoped RealInnerProductSpace BigOperators Matrix ENNReal Pointwise
open MeasureTheory MeasureTheory.Measure Metric Set

/-! ### Section 3.1: Columns of an Orthogonal Matrix as an Orthonormal Basis -/

/-- The orthonormal basis $r_1, \dots, r_d$ of `EuclideanSpace ℝ (Fin d)` formed by the columns of
an orthogonal matrix `R : Matrix.orthogonalGroup (Fin d) ℝ`. -/
def orthogonalBasisOfMatrix {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv R)

/-- The $\ell$-th column vector $r_\ell \in \mathbb{R}^d$ of an orthogonal matrix
`R : Matrix.orthogonalGroup (Fin d) ℝ`. -/
def orthogonalColumn {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) (ℓ : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  orthogonalBasisOfMatrix R ℓ

/-- Explicit formula for `orthogonalColumn R ℓ` as the action of `R` on the $\ell$-th standard
basis vector `EuclideanSpace.single ℓ 1`. -/
theorem orthogonalColumn_eq_toLinearIsometryEquiv_single {d : ℕ}
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ℓ : Fin d) :
    orthogonalColumn R ℓ =
      Matrix.UnitaryGroup.toLinearIsometryEquiv R (EuclideanSpace.single ℓ 1) := by
  simp [orthogonalColumn, orthogonalBasisOfMatrix]

/-- Every column $r_\ell$ of `R : Matrix.orthogonalGroup (Fin d) ℝ` has unit Euclidean norm. -/
@[simp]
theorem norm_orthogonalColumn {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) (ℓ : Fin d) :
    ‖orthogonalColumn R ℓ‖ = 1 :=
  (orthogonalBasisOfMatrix R).orthonormal.1 ℓ

/-- The $\ell$-th column of `R : Matrix.orthogonalGroup (Fin d) ℝ` viewed as an element of the
unit sphere $\mathbb{S}^{d-1} \subseteq \mathbb{R}^d$. -/
def orthogonalSphereColumn {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) (ℓ : Fin d) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨orthogonalColumn R ℓ, by simp⟩

/-- Coercion of `orthogonalSphereColumn R ℓ` to `EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem coe_orthogonalSphereColumn {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) (ℓ : Fin d) :
    (orthogonalSphereColumn R ℓ : EuclideanSpace ℝ (Fin d)) = orthogonalColumn R ℓ := rfl

/-- The map `R ↦ orthogonalSphereColumn R ℓ` is continuous. -/
theorem continuous_orthogonalSphereColumn {d : ℕ} (ℓ : Fin d) :
    Continuous (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦ orthogonalSphereColumn R ℓ) := by
  refine Continuous.subtype_mk ?_ _
  simp only [orthogonalColumn_eq_toLinearIsometryEquiv_single,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)

/-- **Orthonormal Basis Expansion (Proof of Theorem 1, Section 3.1, p. 5, line 245)**:
Since $r_1, \dots, r_d$ form an orthonormal basis of $\mathbb{R}^d$, every vector
$v \in \mathbb{R}^d$ satisfies $v = \sum_{\ell=1}^d \langle r_\ell, v \rangle\, r_\ell$. -/
theorem sum_inner_orthogonalColumn_smul {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∑ ℓ : Fin d, ⟪orthogonalColumn R ℓ, v⟫ • orthogonalColumn R ℓ = v :=
  (orthogonalBasisOfMatrix R).sum_repr' v

/-- Two vectors in `EuclideanSpace ℝ (Fin d)` are equal if and only if they have the same inner
products with all columns $r_1, \dots, r_d$ of `R`. -/
theorem eq_iff_forall_inner_orthogonalColumn_eq {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    u = v ↔ ∀ ℓ : Fin d, ⟪orthogonalColumn R ℓ, u⟫ = ⟪orthogonalColumn R ℓ, v⟫ := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    rw [← sum_inner_orthogonalColumn_smul R u, ← sum_inner_orthogonalColumn_smul R v]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [h ℓ]

/-! ### Section 3.2: Hyperplane Slices on the Unit Sphere Have Measure Zero -/

/-- The equatorial hyperplane slice $\{r \in \mathbb{S}^{d-1} : \langle r, \Delta \rangle = 0\}$
from the proof of Lemma 2 (Section 3.1, p. 5, line 237). -/
def sphereOrthogonalSlice {d : ℕ} (Δ : EuclideanSpace ℝ (Fin d)) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {r | ⟪(r : EuclideanSpace ℝ (Fin d)), Δ⟫ = 0}

/-- `sphereOrthogonalSlice Δ` is a closed (hence measurable) subset of $\mathbb{S}^{d-1}$. -/
theorem isClosed_sphereOrthogonalSlice {d : ℕ} (Δ : EuclideanSpace ℝ (Fin d)) :
    IsClosed (sphereOrthogonalSlice Δ) :=
  isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const

/-- `sphereOrthogonalSlice Δ` is measurable. -/
theorem measurableSet_sphereOrthogonalSlice {d : ℕ} (Δ : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (sphereOrthogonalSlice Δ) :=
  (isClosed_sphereOrthogonalSlice Δ).measurableSet

/-- **Key Measure-Zero Step of Lemma 2 (Section 3.1, p. 5, line 237)**:
For any nonzero vector $\Delta \neq 0$ in $\mathbb{R}^d$, the hyperplane intersection
$\{r \in \mathbb{S}^{d-1} : \langle r, \Delta \rangle = 0\}$ has measure zero under the surface
measure `(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere`. -/
theorem toSphere_volume_sphereOrthogonalSlice_eq_zero {d : ℕ}
    {Δ : EuclideanSpace ℝ (Fin d)} (hΔ : Δ ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere (sphereOrthogonalSlice Δ) = 0 := by
  let μE : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ Δ)ᗮ
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : Δ ∈ S := htop.symm ▸ Submodule.mem_top
    have hinner : ⟪Δ, Δ⟫ = 0 :=
      (Submodule.mem_orthogonal' (ℝ ∙ Δ) Δ).mp hmem Δ (Submodule.mem_span_singleton_self Δ)
    exact hΔ (inner_self_eq_zero.mp hinner)
  have hS_null : μE (S : Set _) = 0 :=
    addHaar_submodule μE S hS_ne_top
  have hcone_sub :
      Ioo (0 : ℝ) 1 • ((↑) '' sphereOrthogonalSlice Δ) ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro x ⟨t, _, y, ⟨r, hr, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hr1 : ⟪(r : EuclideanSpace ℝ (Fin d)), Δ⟫ = 0 := hr
    simp [inner_smul_left, inner_smul_right, hr1]
  change μE.toSphere (sphereOrthogonalSlice Δ) = 0
  rw [μE.toSphere_apply' (measurableSet_sphereOrthogonalSlice Δ),
    measure_mono_null hcone_sub hS_null, mul_zero]

/-- **Union Bound on the Unit Sphere (Proof of Lemma 2, Section 3.1, p. 5, lines 237–238)**:
If $x_1^*, \dots, x_W^* \in \mathbb{R}^d$ are distinct (`Function.Injective x`), then the set of
directions $r \in \mathbb{S}^{d-1}$ for which $\langle r, x_1^* \rangle, \dots,
\langle r, x_W^* \rangle$ fail to be distinct has surface measure zero. -/
theorem toSphere_volume_not_injective_inner_eq_zero {W d : ℕ}
    {x : Fin W → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
      {r : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ¬ Function.Injective (fun j : Fin W ↦ ⟪(r : EuclideanSpace ℝ (Fin d)), x j⟫)} = 0 := by
  have hsub :
      {r : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ¬ Function.Injective (fun j : Fin W ↦ ⟪(r : EuclideanSpace ℝ (Fin d)), x j⟫)} ⊆
      ⋃ j : Fin W, ⋃ k ∈ Finset.univ.erase j, sphereOrthogonalSlice (x j - x k) := by
    intro r hr
    simp only [mem_ofPred, Function.Injective, not_forall, exists_prop] at hr
    obtain ⟨j, k, hjk_eq, hjk_ne⟩ := hr
    refine mem_iUnion.mpr ⟨j, mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨Ne.symm hjk_ne,
      Finset.mem_univ k⟩, ?_⟩⟩
    change ⟪(r : EuclideanSpace ℝ (Fin d)), x j - x k⟫ = 0
    rw [inner_sub_right, sub_eq_zero]
    exact hjk_eq
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun j ↦ ?_
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hΔ : x j - x k ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hkj (hx heq).symm)
  exact toSphere_volume_sphereOrthogonalSlice_eq_zero hΔ

/-! ### Section 3.3: Distribution of the First Column and Lemma 2 -/

/-- Permutation orthogonal matrix exchanging column `ℓ` and the last column `Fin.last m` in
`Matrix.orthogonalGroup (Fin (m + 1)) ℝ`. -/
private def swapLastOrthogonal (m : ℕ) (ℓ : Fin (m + 1)) :
    Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
  ⟨(Equiv.swap ℓ (Fin.last m)).permMatrix ℝ,
    Matrix.permMatrix_mem_orthogonalGroup ℝ (Equiv.swap ℓ (Fin.last m))⟩

/-- Right-multiplying `R` by `swapLastOrthogonal m ℓ` moves column `ℓ` of `R` into the last column
`TauCeti.orthogonalGroupLastColumn m`. -/
private theorem orthogonalGroupLastColumn_mul_swapLastOrthogonal (m : ℕ) (ℓ : Fin (m + 1))
    (R : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    TauCeti.orthogonalGroupLastColumn m (R * swapLastOrthogonal m ℓ) =
      orthogonalSphereColumn R ℓ := by
  apply Subtype.ext
  rw [TauCeti.coe_orthogonalGroupLastColumn, coe_orthogonalSphereColumn,
    orthogonalColumn_eq_toLinearIsometryEquiv_single,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
  congr 1
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, ← (WithLp.ofLp_injective 2).eq_iff]
  ext i
  by_cases hi : i = ℓ
  · subst hi
    simp [swapLastOrthogonal]
  · have hne : Equiv.swap ℓ (Fin.last m) i ≠ Fin.last m := by
      intro h
      apply hi
      have h' := congrArg (Equiv.swap ℓ (Fin.last m)) h
      simpa using h'
    simp [swapLastOrthogonal, hi, hne]

/-- **Column Pushforward of the Haar Measure on $\mathrm{O}(m + 1)$**:
For every column index $\ell \in \mathrm{Fin}(m + 1)$ (in particular $\ell = 0$, the first column
$r_1$), pushing forward `TauCeti.orthogonalGroupMeasure (m + 1)` along
`R ↦ orthogonalSphereColumn R ℓ` yields `vol(O(m))` times the surface measure
`(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere`. -/
theorem map_orthogonalSphereColumn_orthogonalGroupMeasure (m : ℕ) (ℓ : Fin (m + 1)) :
    (TauCeti.orthogonalGroupMeasure (m + 1)).map (fun R ↦ orthogonalSphereColumn R ℓ) =
      TauCeti.orthogonalGroupMeasure m univ •
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  have : (TauCeti.orthogonalGroupMeasure (m + 1)).IsMulRightInvariant :=
    isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (TauCeti.orthogonalGroupMeasure (m + 1))
  have hcomp : (fun R : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦ orthogonalSphereColumn R ℓ) =
      TauCeti.orthogonalGroupLastColumn m ∘ (· * swapLastOrthogonal m ℓ) := by
    funext R
    exact (orthogonalGroupLastColumn_mul_swapLastOrthogonal m ℓ R).symm
  have hmap :
      (TauCeti.orthogonalGroupMeasure (m + 1)).map
        (TauCeti.orthogonalGroupLastColumn m ∘ (· * swapLastOrthogonal m ℓ)) =
      ((TauCeti.orthogonalGroupMeasure (m + 1)).map (· * swapLastOrthogonal m ℓ)).map
        (TauCeti.orthogonalGroupLastColumn m) :=
    (Measure.map_map (TauCeti.continuous_orthogonalGroupLastColumn m).measurable
      (measurable_mul_const (swapLastOrthogonal m ℓ))).symm
  rw [hcomp, hmap,
    map_mul_right_eq_self (TauCeti.orthogonalGroupMeasure (m + 1)) (swapLastOrthogonal m ℓ),
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure m]

/-- Normalized uniform probability measure on the orthogonal group
`Matrix.orthogonalGroup (Fin d) ℝ`. -/
def uniformOrthogonalMeasure (d : ℕ) : Measure (Matrix.orthogonalGroup (Fin d) ℝ) :=
  (TauCeti.orthogonalGroupMeasure d univ)⁻¹ • TauCeti.orthogonalGroupMeasure d

/-- `uniformOrthogonalMeasure d` is a probability measure on
`Matrix.orthogonalGroup (Fin d) ℝ`. -/
instance instIsProbabilityMeasureUniformOrthogonalMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformOrthogonalMeasure d) where
  measure_univ := by
    unfold uniformOrthogonalMeasure
    have hpos : 0 < TauCeti.orthogonalGroupVolume d := TauCeti.orthogonalGroupVolume_pos d
    have hne_zero : TauCeti.orthogonalGroupMeasure d univ ≠ 0 := by
      intro h0
      rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    have hne_top : TauCeti.orthogonalGroupMeasure d univ ≠ ⊤ := measure_ne_top _ univ
    simp [ENNReal.inv_mul_cancel hne_zero hne_top]

/-- Helper: if a set `s` in a probability space has `∀ᵐ a ∂μ, a ∈ s` (so `μ sᶜ = 0`) and `s` is
measurable, then `μ s = 1`, and any superset `t ⊇ s` also has `μ t = 1`. -/
private lemma prob_eq_one_of_measurable_subset {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s t : Set α}
    (hs_meas : MeasurableSet s) (hs_ae : ∀ᵐ a ∂μ, a ∈ s) (hst : s ⊆ t) :
    μ t = 1 := by
  have hsc : μ sᶜ = 0 := ae_iff.mp hs_ae
  have hsum := measure_add_measure_compl (μ := μ) hs_meas
  rw [hsc, add_zero, measure_univ] at hsum
  exact le_antisymm
    (by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ t))
    (hsum ▸ measure_mono hst)

/-- Measurability of the event that the first-column inner products
$\langle r_1(R), x_1^* \rangle, \dots, \langle r_1(R), x_W^* \rangle$ are distinct. -/
theorem measurableSet_distinct_first_column {W d : ℕ} [NeZero d]
    (x : Fin W → EuclideanSpace ℝ (Fin d)) :
    MeasurableSet
      {R : Matrix.orthogonalGroup (Fin d) ℝ |
        Function.Injective (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x j⟫)} := by
  have heq :
      {R : Matrix.orthogonalGroup (Fin d) ℝ |
        Function.Injective (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x j⟫)} =
      ((fun R ↦ orthogonalSphereColumn R 0) ⁻¹'
        (⋃ j : Fin W, ⋃ k ∈ Finset.univ.erase j, sphereOrthogonalSlice (x j - x k)))ᶜ := by
    ext R
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, sphereOrthogonalSlice, mem_ofPred, coe_orthogonalSphereColumn,
      inner_sub_right, sub_eq_zero, not_exists]
    constructor
    · intro hinj j k hne hjk
      exact hne (hinj hjk).symm
    · intro h j k hjk
      by_contra hne
      exact h j k (Ne.symm hne) hjk
  rw [heq]
  refine MeasurableSet.compl ?_
  refine (continuous_orthogonalSphereColumn 0).measurable ?_
  exact MeasurableSet.iUnion fun j ↦
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_sphereOrthogonalSlice (x j - x k)

/-- **Lemma 2 (`\label{lem_2}`, Almost-Everywhere Form under `orthogonalGroupMeasure`)**:
If $x_1^*, \dots, x_W^* \in \mathbb{R}^d$ (`d ≥ 1`) are distinct, then for Haar-almost every
orthogonal matrix $R \in \mathrm{O}(d)$, the first-column inner products
$\langle r_1(R), x_1^* \rangle, \dots, \langle r_1(R), x_W^* \rangle$ are distinct. -/
theorem lemma_2_distinct_ae_haar {W d : ℕ} [NeZero d]
    {x : Fin W → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    ∀ᵐ R : Matrix.orthogonalGroup (Fin d) ℝ ∂(TauCeti.orthogonalGroupMeasure d),
      Function.Injective (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x j⟫) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [ae_iff]
  let badSphere : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    {r | ¬ Function.Injective (fun j : Fin W ↦ ⟪(r : EuclideanSpace ℝ (Fin (m + 1))), x j⟫)}
  have hpre :
      {R : Matrix.orthogonalGroup (Fin (m + 1)) ℝ |
        ¬ Function.Injective (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x j⟫)} =
      (fun R ↦ orthogonalSphereColumn R 0) ⁻¹' badSphere := rfl
  have hmeas_bad : MeasurableSet badSphere := by
    have hbad_eq : badSphere =
        ⋃ j : Fin W, ⋃ k ∈ Finset.univ.erase j, sphereOrthogonalSlice (x j - x k) := by
      ext r
      simp only [badSphere, mem_ofPred, Function.Injective, not_forall, exists_prop,
        mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, sphereOrthogonalSlice,
        inner_sub_right, sub_eq_zero]
      constructor
      · rintro ⟨j, k, hjk, hne⟩
        exact ⟨j, k, Ne.symm hne, hjk⟩
      · rintro ⟨j, k, hne, hjk⟩
        exact ⟨j, k, hjk, Ne.symm hne⟩
    rw [hbad_eq]
    exact MeasurableSet.iUnion fun j ↦
      Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_sphereOrthogonalSlice (x j - x k)
  rw [hpre, ← Measure.map_apply (continuous_orthogonalSphereColumn 0).measurable hmeas_bad,
    map_orthogonalSphereColumn_orthogonalGroupMeasure m 0, smul_apply,
    toSphere_volume_not_injective_inner_eq_zero hx, smul_zero]

/-- **Lemma 2 (`\label{lem_2}`, Almost-Everywhere Form under `uniformOrthogonalMeasure`)**:
If $R$ is drawn from the uniform probability distribution `uniformOrthogonalMeasure d` on
$\mathrm{O}(d)$, then $\langle r_1(R), x_1^* \rangle, \dots, \langle r_1(R), x_W^* \rangle$ are
distinct almost surely. -/
theorem lemma_2_distinct_ae {W d : ℕ} [NeZero d]
    {x : Fin W → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    ∀ᵐ R : Matrix.orthogonalGroup (Fin d) ℝ ∂(uniformOrthogonalMeasure d),
      Function.Injective (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x j⟫) :=
  ae_smul_measure (lemma_2_distinct_ae_haar hx) _

/-- **Lemma 2 (`\label{lem_2}`, Probability-1 Form)**:
Under the uniform distribution `uniformOrthogonalMeasure d` on $\mathrm{O}(d)$, the event that
the scalars $\langle r_1(R), x_1^* \rangle, \dots, \langle r_1(R), x_W^* \rangle$ are distinct has
probability 1. -/
theorem lemma_2_distinct_prob_one {W d : ℕ} [NeZero d]
    {x : Fin W → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    uniformOrthogonalMeasure d
      {R : Matrix.orthogonalGroup (Fin d) ℝ |
        Function.Injective (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x j⟫)} = 1 :=
  prob_eq_one_of_measurable_subset (uniformOrthogonalMeasure d)
    (measurableSet_distinct_first_column x) (lemma_2_distinct_ae hx) Subset.rfl

/-! ### Section 3.4: Theorem 1 -/

/-- Random measurement ensemble `\eqref{eq:measurement-ensemble}` of size
`measurementCount W d = W d + W - 1` built from the columns $r_1, \dots, r_d$ of an orthogonal
matrix `R : Matrix.orthogonalGroup (Fin d) ℝ`. -/
def orthogonalMeasurementEnsemble (W : ℕ) {d : ℕ} [NeZero d]
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    Fin (measurementCount W d) → EuclideanSpace ℝ (Fin d) :=
  measurementEnsemble W (orthogonalColumn R)

/-- Constructive signal recovery map from the recovered inner-product matrix
$c_{\ell,j} = \langle r_\ell, x_j^* \rangle$:
$$x_j^* = \sum_{\ell=1}^d \langle r_\ell, x_j^* \rangle\, r_\ell$$
(Proof of Theorem 1, Section 3.1, p. 5, line 245). -/
def recoverSignalFromInnerProducts {W d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (c : Fin d → Fin W → ℝ) (j : Fin W) : EuclideanSpace ℝ (Fin d) :=
  ∑ ℓ : Fin d, c ℓ j • orthogonalColumn R ℓ

/-- Exact reconstruction of each signal vector $x_j^*$ from its column inner products
$\langle r_\ell(R), x_j^* \rangle$. -/
@[simp]
theorem recoverSignalFromInnerProducts_inner {W d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Fin W → EuclideanSpace ℝ (Fin d)) :
    recoverSignalFromInnerProducts R (fun ℓ j ↦ ⟪orthogonalColumn R ℓ, x j⟫) = x := by
  funext j
  rw [recoverSignalFromInnerProducts, sum_inner_orthogonalColumn_smul R (x j)]

/-- Deterministic bridge from Lemma 1 to full vector recovery: if the first-column projections
$\langle r_1(R), x_1^* \rangle, \dots, \langle r_1(R), x_W^* \rangle$ are distinct, then the
measurement ensemble `orthogonalMeasurementEnsemble W R` uniquely recovers the signal vectors
$(x_j^*)_{j=1}^W$ up to a weight-preserving permutation $\sigma \in S_W$ ($s \circ \sigma = s$). -/
theorem unique_recovery_up_to_perm_of_distinct_first_column {W d : ℕ} [NeZero d]
    {s : Fin W → ℝ} (hs : IsPositiveSpectrum s)
    (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (x x' : Fin W → EuclideanSpace ℝ (Fin d))
    (hdist : Function.Injective (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x j⟫))
    (hobs : polychromaticForward s (orthogonalMeasurementEnsemble W R) x' =
      polychromaticForward s (orthogonalMeasurementEnsemble W R) x) :
    ∃ σ : Equiv.Perm (Fin W),
      (∀ j : Fin W, s (σ j) = s j) ∧ (∀ j : Fin W, x' j = x (σ j)) := by
  obtain ⟨σ, hsσ, hinner⟩ :=
    lemma_1_innerProducts_unique_up_to_perm hs (orthogonalColumn R) x x' hdist hobs
  refine ⟨σ, hsσ, fun j ↦ ?_⟩
  exact (eq_iff_forall_inner_orthogonalColumn_eq R (x' j) (x (σ j))).mpr (fun ℓ ↦ hinner ℓ j)

/-- **Theorem 1 (`\label{thm:injectivity}`, Almost-Sure Recovery up to Weight-Preserving
Permutation)**:
Under the random measurement ensemble `\eqref{eq:measurement-ensemble}` of size
$n = W d + W - 1$ drawn from `uniformOrthogonalMeasure d` and observations $(y_i)_{i=1}^n$ from
the polychromatic CT model `\eqref{eq:model}`, with probability 1 the unknown vectors
$(x_j^*)_{j=1}^W$ are uniquely recoverable from $(a_i, y_i)_{i=1}^n$ up to a weight-preserving
permutation $\sigma \in S_W$ ($s \circ \sigma = s$), and in particular the set of signal vectors
$\{x_1^*, \dots, x_W^*\}$ is uniquely recovered. -/
theorem theorem_1_injectivity_up_to_perm_ae {W d : ℕ} [NeZero d]
    {s : Fin W → ℝ} (hs : IsPositiveSpectrum s)
    {x : Fin W → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    ∀ᵐ R : Matrix.orthogonalGroup (Fin d) ℝ ∂(uniformOrthogonalMeasure d),
      ∀ x' : Fin W → EuclideanSpace ℝ (Fin d),
        polychromaticForward s (orthogonalMeasurementEnsemble W R) x' =
          polychromaticForward s (orthogonalMeasurementEnsemble W R) x →
        (∃ σ : Equiv.Perm (Fin W),
          (∀ j : Fin W, s (σ j) = s j) ∧ (∀ j : Fin W, x' j = x (σ j))) ∧
        range x' = range x := by
  filter_upwards [lemma_2_distinct_ae hx] with R hdist x' hobs
  obtain ⟨σ, hsσ, hx'⟩ :=
    unique_recovery_up_to_perm_of_distinct_first_column hs R x x' hdist hobs
  refine ⟨⟨σ, hsσ, hx'⟩, ?_⟩
  ext v
  simp only [mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨σ j, (hx' j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨σ.symm j, by simp [hx' (σ.symm j)]⟩

/-- **Theorem 1 (`\label{thm:injectivity}`, Probability-1 Form up to Weight-Preserving
Permutation)**:
The probability under `uniformOrthogonalMeasure d` that the ensemble
`orthogonalMeasurementEnsemble W R` uniquely determines $(x_j^*)_{j=1}^W$ (up to weight-preserving
permutation $\sigma \in S_W$, and uniquely as the set $\{x_1^*, \dots, x_W^*\}$) is equal to 1. -/
theorem theorem_1_injectivity_up_to_perm_prob_one {W d : ℕ} [NeZero d]
    {s : Fin W → ℝ} (hs : IsPositiveSpectrum s)
    {x : Fin W → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    uniformOrthogonalMeasure d
      {R : Matrix.orthogonalGroup (Fin d) ℝ |
        ∀ x' : Fin W → EuclideanSpace ℝ (Fin d),
          polychromaticForward s (orthogonalMeasurementEnsemble W R) x' =
            polychromaticForward s (orthogonalMeasurementEnsemble W R) x →
          (∃ σ : Equiv.Perm (Fin W),
            (∀ j : Fin W, s (σ j) = s j) ∧ (∀ j : Fin W, x' j = x (σ j))) ∧
          range x' = range x} = 1 := by
  refine prob_eq_one_of_measurable_subset (uniformOrthogonalMeasure d)
    (measurableSet_distinct_first_column x) (lemma_2_distinct_ae hx) ?_
  intro R hdist x' hobs
  obtain ⟨σ, hsσ, hx'⟩ :=
    unique_recovery_up_to_perm_of_distinct_first_column hs R x x' hdist hobs
  refine ⟨⟨σ, hsσ, hx'⟩, ?_⟩
  ext v
  simp only [mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨σ j, (hx' j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨σ.symm j, by simp [hx' (σ.symm j)]⟩

/-- **Theorem 1 (`\label{thm:injectivity}`, Strict Ordered-Tuple Form under Distinct Spectral
Weights)**:
When the spectral sensitivity coefficients $s_1, \dots, s_W > 0$ are distinct
(`Function.Injective s`), under the random measurement ensemble `\eqref{eq:measurement-ensemble}`
of size $n = W d + W - 1$ the ordered tuple $(x_1^*, \dots, x_W^*)$ is strictly uniquely
recoverable (`x' = x`) with probability 1. -/
theorem theorem_1_injectivity_of_injective_spectrum_ae {W d : ℕ} [NeZero d]
    {s : Fin W → ℝ} (hs : IsPositiveSpectrum s) (hs_inj : Function.Injective s)
    {x : Fin W → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    ∀ᵐ R : Matrix.orthogonalGroup (Fin d) ℝ ∂(uniformOrthogonalMeasure d),
      ∀ x' : Fin W → EuclideanSpace ℝ (Fin d),
        polychromaticForward s (orthogonalMeasurementEnsemble W R) x' =
          polychromaticForward s (orthogonalMeasurementEnsemble W R) x →
        x' = x := by
  filter_upwards [theorem_1_injectivity_up_to_perm_ae hs hx] with R hR x' hobs
  obtain ⟨⟨σ, hsσ, hx'⟩, _⟩ := hR x' hobs
  funext j
  have hσj : σ j = j := hs_inj (hsσ j)
  rw [hx' j, hσj]

/-- Probability-1 form of Theorem 1 for distinct spectral weights. -/
theorem theorem_1_injectivity_of_injective_spectrum_prob_one {W d : ℕ} [NeZero d]
    {s : Fin W → ℝ} (hs : IsPositiveSpectrum s) (hs_inj : Function.Injective s)
    {x : Fin W → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    uniformOrthogonalMeasure d
      {R : Matrix.orthogonalGroup (Fin d) ℝ |
        ∀ x' : Fin W → EuclideanSpace ℝ (Fin d),
          polychromaticForward s (orthogonalMeasurementEnsemble W R) x' =
            polychromaticForward s (orthogonalMeasurementEnsemble W R) x →
          x' = x} = 1 := by
  refine prob_eq_one_of_measurable_subset (uniformOrthogonalMeasure d)
    (measurableSet_distinct_first_column x) (lemma_2_distinct_ae hx) ?_
  intro R hdist x' hobs
  obtain ⟨σ, hsσ, hx'⟩ :=
    unique_recovery_up_to_perm_of_distinct_first_column hs R x x' hdist hobs
  funext j
  have hσj : σ j = j := hs_inj (hsσ j)
  rw [hx' j, hσj]

/-- **Deterministic Recovery under Stage-1 Ordering**:
For every orthogonal matrix $R \in \mathrm{O}(d)$ and arbitrary positive spectral weights
$s_1, \dots, s_W > 0$, if both `x` and `x'` are ordered by their first-column projections
$\langle r_1(R), x_1 \rangle < \dots < \langle r_1(R), x_W \rangle$ (`StrictMono`) and produce the
same measurements on `orthogonalMeasurementEnsemble W R`, then `x' = x`. -/
theorem unique_recovery_of_strictMono {W d : ℕ} [NeZero d]
    {s : Fin W → ℝ} (hs : IsPositiveSpectrum s)
    (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (x x' : Fin W → EuclideanSpace ℝ (Fin d))
    (hmono : StrictMono (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x j⟫))
    (hmono' : StrictMono (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x' j⟫))
    (hobs : polychromaticForward s (orthogonalMeasurementEnsemble W R) x' =
      polychromaticForward s (orthogonalMeasurementEnsemble W R) x) :
    x' = x := by
  have hinner := lemma_1_of_strictMono hs (orthogonalColumn R) x x' hmono hmono' hobs
  funext j
  exact (eq_iff_forall_inner_orthogonalColumn_eq R (x' j) (x j)).mpr (fun ℓ ↦ hinner ℓ j)

/-- Helper: any strictly monotone function `f : Fin W → Fin W` satisfies `j ≤ f j`. -/
private lemma le_apply_of_strictMono_fin {W : ℕ} {f : Fin W → Fin W}
    (hf : StrictMono f) (j : Fin W) : j ≤ f j := by
  have hnat : ∀ n : ℕ, (hn : n < W) → n ≤ (f ⟨n, hn⟩).1 := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hlt : (⟨n, by omega⟩ : Fin W) < ⟨n + 1, hn⟩ := by simp [Fin.lt_def]
      have hflt : (f ⟨n, by omega⟩).1 < (f ⟨n + 1, hn⟩).1 := hf hlt
      have hle := ih (by omega)
      omega
  exact hnat j.1 j.2

/-- Helper: any strictly monotone permutation of `Fin W` is the identity. -/
private lemma perm_eq_refl_of_strictMono {W : ℕ} {σ : Equiv.Perm (Fin W)}
    (hσ : StrictMono σ) : σ = Equiv.refl (Fin W) := by
  have hσ_symm : StrictMono σ.symm := by
    intro i j hij
    rw [← hσ.lt_iff_lt]
    simpa using hij
  ext j
  refine le_antisymm ?_ (le_apply_of_strictMono_fin hσ j)
  have h := le_apply_of_strictMono_fin hσ_symm (σ j)
  simpa using h

/-- Helper: if two permutations `π₁, π₂ : Equiv.Perm (Fin W)` both render `f ∘ πᵢ` strictly
increasing, then `π₁ = π₂`. -/
private lemma perm_eq_of_strictMono_comp {W : ℕ} {f : Fin W → ℝ}
    {π₁ π₂ : Equiv.Perm (Fin W)}
    (h₁ : StrictMono (f ∘ π₁)) (h₂ : StrictMono (f ∘ π₂)) : π₁ = π₂ := by
  have hmono : StrictMono (π₁.trans π₂.symm) := by
    intro i j hij
    have hlt : (f ∘ π₂) ((π₁.trans π₂.symm) i) < (f ∘ π₂) ((π₁.trans π₂.symm) j) := by
      simpa [Function.comp_apply, Equiv.trans_apply] using h₁ hij
    exact h₂.lt_iff_lt.mp hlt
  have hrefl := perm_eq_refl_of_strictMono hmono
  exact Equiv.ext fun j ↦ by
    have hj := Equiv.congr_fun hrefl j
    have happly := congrArg π₂ hj
    simpa [Equiv.trans_apply] using happly

/-- **Theorem 1 (`\label{thm:injectivity}`, Almost-Sure Sorted Recovery)**:
For arbitrary positive spectral weights $s_1, \dots, s_W > 0$ and pairwise distinct signal vectors
$x_1^*, \dots, x_W^* \in \mathbb{R}^d$, for almost every $R \sim \mathrm{Unif}(\mathrm{O}(d))$
there exists a unique permutation $\pi \in S_W$ sorting the first-column projections
$\langle r_1(R), x^*_{\pi(1)} \rangle < \dots < \langle r_1(R), x^*_{\pi(W)} \rangle$, and every
candidate tuple `x'` sorted along $r_1(R)$ with matching observations satisfies `x' = x ∘ π`. -/
theorem theorem_1_injectivity_sorted_ae {W d : ℕ} [NeZero d]
    {s : Fin W → ℝ} (hs : IsPositiveSpectrum s)
    {x : Fin W → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    ∀ᵐ R : Matrix.orthogonalGroup (Fin d) ℝ ∂(uniformOrthogonalMeasure d),
      ∃! π : Equiv.Perm (Fin W),
        StrictMono (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x (π j)⟫) ∧
        ∀ x' : Fin W → EuclideanSpace ℝ (Fin d),
          StrictMono (fun j : Fin W ↦ ⟪orthogonalColumn R 0, x' j⟫) →
          polychromaticForward s (orthogonalMeasurementEnsemble W R) x' =
            polychromaticForward s (orthogonalMeasurementEnsemble W R) x →
          x' = x ∘ π := by
  filter_upwards [lemma_2_distinct_ae hx] with R hdist
  let f : Fin W → ℝ := fun j ↦ ⟪orthogonalColumn R 0, x j⟫
  let π : Equiv.Perm (Fin W) := Tuple.sort f
  have hπ_mono : StrictMono (f ∘ π) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hdist.comp π.injective)
  refine ⟨π, ⟨hπ_mono, ?_⟩, ?_⟩
  · intro x' hmono' hobs
    obtain ⟨σ, _, hx'⟩ :=
      unique_recovery_up_to_perm_of_distinct_first_column hs R x x' hdist hobs
    have hσ_mono : StrictMono (f ∘ σ) := by
      intro i j hij
      have hlt := hmono' hij
      simpa [f, hx'] using hlt
    have hσ_eq : σ = π := perm_eq_of_strictMono_comp hσ_mono hπ_mono
    funext j
    rw [hx' j, hσ_eq]
    rfl
  · rintro π' ⟨hπ'_mono, _⟩
    exact perm_eq_of_strictMono_comp (f := f) hπ'_mono hπ_mono

/-- **Equal-Weights Non-Uniqueness Counterexample for Theorem 1 (`W = 2, d = 2`)**:
With equal probability weights $s = (1/2, 1/2)$ and distinct signals $x_0 = 0$, $x_1 = e_0$, the
first-column projections under $R = I_2$ are distinct ($0 \ne 1$), yet swapping the two signals
produces a distinct ordered tuple `xSwap ≠ x` with identical polychromatic observations for every
orthogonal matrix $R \in \mathrm{O}(2)$. -/
theorem equal_weights_theorem_1_counterexample :
    let s : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
    let xSwap : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![EuclideanSpace.single 0 1, 0]
    IsProbabilitySpectrum s ∧
      Function.Injective x ∧
      Function.Injective
        (fun j : Fin 2 ↦ ⟪orthogonalColumn (1 : Matrix.orthogonalGroup (Fin 2) ℝ) 0, x j⟫) ∧
      xSwap ≠ x ∧
      ∀ R : Matrix.orthogonalGroup (Fin 2) ℝ,
        polychromaticForward s (orthogonalMeasurementEnsemble 2 R) xSwap =
          polychromaticForward s (orthogonalMeasurementEnsemble 2 R) x := by
  intro s x xSwap
  have he0_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 0 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun j ↦ by fin_cases j <;> norm_num [s], ?_⟩
    simp [s, Fin.sum_univ_two]
    norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (he0_ne hij).elim
    · exact (he0_ne hij.symm).elim
    · rfl
  · have hcol : orthogonalColumn (1 : Matrix.orthogonalGroup (Fin 2) ℝ) 0 =
        EuclideanSpace.single 0 1 := by
      simp [orthogonalColumn_eq_toLinearIsometryEquiv_single]
    intro i j hij
    dsimp only at hij
    rw [hcol] at hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp [x] at hij
    · simp [x] at hij
    · rfl
  · intro h
    exact he0_ne (congrFun h 0).symm
  · intro R
    ext i
    simp [polychromaticForward_apply, Fin.sum_univ_two, s, x, xSwap, add_comm]

/-- **Concrete Non-Vacuity Witness for Theorem 1 (`W = 2, d = 2`)**:
With distinct probability weights $s = (1/3, 2/3)$ and distinct signals $x_0 = 0$, $x_1 = e_0$,
the hypotheses of Theorem 1 hold and the random orthogonal ensemble uniquely recovers the ordered
signal tuple with probability 1 under `uniformOrthogonalMeasure 2`. -/
theorem theorem_1_nonvacuity_witness :
    let s : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
    IsProbabilitySpectrum s ∧
      Function.Injective s ∧
      Function.Injective x ∧
      uniformOrthogonalMeasure 2
        {R : Matrix.orthogonalGroup (Fin 2) ℝ |
          ∀ x' : Fin 2 → EuclideanSpace ℝ (Fin 2),
            polychromaticForward s (orthogonalMeasurementEnsemble 2 R) x' =
              polychromaticForward s (orthogonalMeasurementEnsemble 2 R) x →
            x' = x} = 1 := by
  intro s x
  have hs_prob : IsProbabilitySpectrum s := by
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [s], ?_⟩
    simp [s, Fin.sum_univ_two]
    norm_num
  have hs_inj : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp [s] at hij
      norm_num at hij
    · simp [s] at hij
      norm_num at hij
    · rfl
  have hx_inj : Function.Injective x := by
    have he0_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 0 1 := by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at h0
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (he0_ne hij).elim
    · exact (he0_ne hij.symm).elim
    · rfl
  exact ⟨hs_prob, hs_inj, hx_inj,
    theorem_1_injectivity_of_injective_spectrum_prob_one hs_prob.1 hs_inj hx_inj⟩

end Papers.arxiv_2609_23040

end
