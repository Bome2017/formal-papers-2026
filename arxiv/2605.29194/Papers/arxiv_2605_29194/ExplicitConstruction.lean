module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Berman, Tobias Blickhan, Benjamin
   Peherstorfer, "Stochastic Lifting for Generating Trajectories of Stochastic Physical
   Systems", arXiv:2605.29194 (v1), https://arxiv.org/abs/2605.29194. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_29194.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Explicit Gram-Matrix Affine Interpolating Map and Spherical Projection Limit

Formalization of Appendix B ("Explicit construction of an interpolating map", lines 783–804 and
`\label{appendix:AffineDecompMapA}`) of `arXiv:2605.29194v1`: `gramAffineInterpolant`, exact sample
interpolation, almost-sure Gram invertibility for `M ≤ d` spherical or standard Gaussian labels,
affine/smooth/Lipschitz regularity and orthonormal specialization, Poincaré's `W₁ ≤ √(2 / d)`
spherical-projection bound and weak convergence to `gaussianReal 0 1`, `gaussianPerturbationMap`,
and a concrete `n = 2, d = 3, M = 2` non-vacuity witness.

## Main declarations

* `Papers.arxiv_2605_29194.gramAffineInterpolant`,
  `Papers.arxiv_2605_29194.interpolatesStep_gramAffineInterpolant_of_isUnit_det`,
  `Papers.arxiv_2605_29194.interpolatesStep_gramAffineInterpolant`: explicit Gram-matrix affine
  interpolator and exact sample interpolation.
* `Papers.arxiv_2605_29194.ae_linearIndependent_uniformSphere`,
  `Papers.arxiv_2605_29194.ae_isUnit_det_gram_uniformSphere`,
  `Papers.arxiv_2605_29194.ae_interpolatesStep_gramAffineInterpolant_uniformSphere`,
  `Papers.arxiv_2605_29194.ae_linearIndependent_stdGaussian`,
  `Papers.arxiv_2605_29194.ae_isUnit_det_gram_stdGaussian`: almost-sure linear independence and
  Gram invertibility for `M ≤ d` spherical or standard Gaussian labels.
* `Papers.arxiv_2605_29194.continuous_gramAffineInterpolant_left`,
  `Papers.arxiv_2605_29194.differentiable_gramAffineInterpolant_left`,
  `Papers.arxiv_2605_29194.contDiff_gramAffineInterpolant_left`,
  `Papers.arxiv_2605_29194.lipschitzWith_gramAffineInterpolant_left`,
  `Papers.arxiv_2605_29194.lipschitzOnWith_gramAffineInterpolant_unitCube_sphere`: affine,
  smooth, and Lipschitz regularity bounds on `[0, 1]ⁿ`.
* `Papers.arxiv_2605_29194.wassersteinEDist_one_sphericalProjection_le`,
  `Papers.arxiv_2605_29194.tendsto_sphericalProjectionProbMeasure`,
  `Papers.arxiv_2605_29194.gaussianPerturbationMap`,
  `Papers.arxiv_2605_29194.gramAffineInterpolant_eq_gaussianPerturbationMap_of_orthonormal`,
  `Papers.arxiv_2605_29194.nonvacuity_gramAffineInterpolant`: Poincaré's `W₁ ≤ √(2 / d)`
  spherical-projection limit, Gaussian-perturbation specialization, and concrete non-vacuity
  witness.

## Source correspondence

* `main.tex` (`arXiv:2605.29194v1`):
  lines 783–804.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2605_29194

/-! ### Gram-matrix affine interpolant and exact sample interpolation -/

/-- Explicit Gram-matrix affine stochastic-lifting map
`F(x, ξ) = b(x) + ∑_{i, k} ((gram ℝ hatXi)⁻¹_{ik} ⟪hatXi k, ξ⟫_ℝ) • (hatXNext i - b(x))`. -/
noncomputable def gramAffineInterpolant {M n d : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) (hatXi : Fin M → LabelSpace d)
    (z : LiftedSpace n d) : StateSpace n :=
  b (fstLifted z) + ∑ i : Fin M, ∑ k : Fin M,
    ((Matrix.gram ℝ hatXi)⁻¹ i k * ⟪hatXi k, sndLifted z⟫_ℝ) • (hatXNext i - b (fstLifted z))

theorem gramAffineInterpolant_def {M n d : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) (hatXi : Fin M → LabelSpace d) :
    gramAffineInterpolant b hatXNext hatXi = fun z ↦
      b (fstLifted z) + ∑ i : Fin M, ∑ k : Fin M,
        ((Matrix.gram ℝ hatXi)⁻¹ i k * ⟪hatXi k, sndLifted z⟫_ℝ) •
          (hatXNext i - b (fstLifted z)) := by rfl

@[simp]
theorem gramAffineInterpolant_apply {M n d : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) (hatXi : Fin M → LabelSpace d) (z : LiftedSpace n d) :
    gramAffineInterpolant b hatXNext hatXi z =
      b (fstLifted z) + ∑ i : Fin M, ∑ k : Fin M,
        ((Matrix.gram ℝ hatXi)⁻¹ i k * ⟪hatXi k, sndLifted z⟫_ℝ) •
          (hatXNext i - b (fstLifted z)) := by rfl

/-- Exact single-step interpolation when `Matrix.gram ℝ hatXi` has unit determinant. -/
theorem interpolatesStep_gramAffineInterpolant_of_isUnit_det {M n d : ℕ}
    (b : StateSpace n → StateSpace n) (hatXCurr hatXNext : Fin M → StateSpace n)
    {hatXi : Fin M → LabelSpace d} (hG : IsUnit (Matrix.gram ℝ hatXi).det) :
    InterpolatesStep (gramAffineInterpolant b hatXNext hatXi) hatXCurr hatXNext hatXi := by
  rw [interpolatesStep_iff]; intro j
  simp only [gramAffineInterpolant_apply, fstLifted_mkLifted, sndLifted_mkLifted]
  have hsum_k : ∀ i : Fin M,
      (∑ k : Fin M, ((Matrix.gram ℝ hatXi)⁻¹ i k * ⟪hatXi k, hatXi j⟫_ℝ) •
        (hatXNext i - b (hatXCurr j))) =
        ((1 : Matrix (Fin M) (Fin M) ℝ) i j) • (hatXNext i - b (hatXCurr j)) := fun i ↦ by
    rw [← Finset.sum_smul]; congr 1
    calc ∑ k : Fin M, (Matrix.gram ℝ hatXi)⁻¹ i k * ⟪hatXi k, hatXi j⟫_ℝ
        = ((Matrix.gram ℝ hatXi)⁻¹ * Matrix.gram ℝ hatXi) i j := by
          simp only [Matrix.mul_apply, Matrix.gram_apply]
      _ = (1 : Matrix (Fin M) (Fin M) ℝ) i j := by rw [Matrix.nonsing_inv_mul _ hG]
  simp_rw [hsum_k]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, add_sub_cancel]

/-- Exact single-step interpolation whenever `hatXi` is linearly independent over `ℝ`. -/
theorem interpolatesStep_gramAffineInterpolant {M n d : ℕ}
    (b : StateSpace n → StateSpace n) (hatXCurr hatXNext : Fin M → StateSpace n)
    {hatXi : Fin M → LabelSpace d} (hli : LinearIndependent ℝ hatXi) :
    InterpolatesStep (gramAffineInterpolant b hatXNext hatXi) hatXCurr hatXNext hatXi :=
  interpolatesStep_gramAffineInterpolant_of_isUnit_det b hatXCurr hatXNext
    (isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli))

/-! ### Almost-sure Gram invertibility for `M ≤ d` spherical and Gaussian labels -/

/-- Any proper linear subspace `W ≠ ⊤` of `LabelSpace d` has `uniformSphereMeasure` zero. -/
theorem uniformSphereMeasure_submodule_eq_zero {d : ℕ}
    (W : Submodule ℝ (LabelSpace d)) (hW : W ≠ ⊤) :
    TauCeti.Probability.uniformSphereMeasure (LabelSpace d)
      {u : Metric.sphere (0 : LabelSpace d) 1 | (u : LabelSpace d) ∈ W} = 0 := by
  set s : Set (Metric.sphere (0 : LabelSpace d) 1) := {u | (u : LabelSpace d) ∈ W}
  have hs_closed : IsClosed s := W.isClosed_of_finiteDimensional.preimage continuous_subtype_val
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' s) ⊆ (W : Set (LabelSpace d)) := by
    rintro y ⟨r, -, _, ⟨u, hu, rfl⟩, rfl⟩; exact W.smul_mem r hu
  have hvol_zero : (volume : Measure (LabelSpace d)) (Ioo (0 : ℝ) 1 • ((↑) '' s)) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule volume W hW)
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply,
    Measure.toSphere_apply' volume hs_closed.measurableSet, hvol_zero, mul_zero, smul_zero]

/-- Any proper linear subspace `W ≠ ⊤` of `LabelSpace d` has standard Gaussian measure zero. -/
theorem stdGaussian_submodule_eq_zero {d : ℕ} (W : Submodule ℝ (LabelSpace d)) (hW : W ≠ ⊤) :
    ProbabilityTheory.stdGaussian (LabelSpace d) (W : Set (LabelSpace d)) = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous volume _ (Measure.addHaar_submodule volume W hW)

private lemma span_range_ne_top_of_lt {m d : ℕ} (hmd : m < d) (v : Fin m → LabelSpace d) :
    Submodule.span ℝ (Set.range v) ≠ ⊤ := by
  classical
  intro htop
  have hcard : (Set.range v).toFinset.card ≤ m := by
    rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
  have hle : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v)) ≤ m :=
    (finrank_span_le_card (Set.range v)).trans hcard
  rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hle; omega

private lemma isClosed_det_gram_eq_zero {α : Type*} [TopologicalSpace α] {M d : ℕ}
    {ι : α → LabelSpace d} (hι : Continuous ι) :
    IsClosed {v : Fin M → α | (Matrix.gram ℝ (fun i ↦ ι (v i))).det = 0} := by
  refine isClosed_eq (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)) continuous_const
  simp only [Matrix.gram_apply]
  exact (hι.comp (continuous_apply i)).inner (hι.comp (continuous_apply j))

private lemma pi_not_linearIndependent_eq_zero {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] {d : ℕ}
    (ν : Measure α) [SigmaFinite ν] {ι : α → LabelSpace d} (hι : Continuous ι)
    (hnull : ∀ W : Submodule ℝ (LabelSpace d), W ≠ ⊤ → ν {u : α | ι u ∈ W} = 0) :
    ∀ {m : ℕ}, m ≤ d →
      (Measure.pi fun _ : Fin m ↦ ν)
        {v : Fin m → α | ¬ LinearIndependent ℝ (fun i ↦ ι (v i))} = 0
  | 0, _ => by
      rw [show {v : Fin 0 → α | ¬ LinearIndependent ℝ (fun i ↦ ι (v i))} = ∅ by ext v; simp,
        measure_empty]
  | m + 1, hmd => by
      set B : Set (Fin (m + 1) → α) := {v | ¬ LinearIndependent ℝ (fun i ↦ ι (v i))}
      have hB_meas : MeasurableSet B := by
        have hB_eq : B = {v | (Matrix.gram ℝ (fun i ↦ ι (v i))).det = 0} := by
          ext v; simp [B, ← Matrix.det_gram_ne_zero_iff_linearIndependent]
        rw [hB_eq]; exact (isClosed_det_gram_eq_zero hι).measurableSet
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
      have hmp : MeasurePreserving e.symm (ν.prod (Measure.pi fun _ : Fin m ↦ ν))
          (Measure.pi fun _ : Fin (m + 1) ↦ ν) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
      rw [← hmp.measure_preimage hB_meas.nullMeasurableSet,
        Measure.prod_apply_symm (e.symm.measurable hB_meas)]
      have hih := pi_not_linearIndependent_eq_zero ν hι hnull (Nat.le_of_succ_le hmd)
      have hae : ∀ᵐ w : Fin m → α ∂(Measure.pi fun _ : Fin m ↦ ν),
          ν ((fun u : α ↦ (u, w)) ⁻¹' (e.symm ⁻¹' B)) = 0 := by
        rw [eventually_iff, MeasureTheory.mem_ae_iff]
        refine measure_mono_null (fun w hw ↦ ?_) hih
        intro hli; apply hw
        have hsub : (fun u : α ↦ (u, w)) ⁻¹' (e.symm ⁻¹' B) ⊆
            {u : α | ι u ∈ Submodule.span ℝ (Set.range (fun j : Fin m ↦ ι (w j)))} := by
          intro u hu; by_contra hnot_mem
          have hcons : (fun i ↦ ι (e.symm (u, w) i)) = Fin.cons (ι u) (fun j ↦ ι (w j)) := by
            ext i; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            exact Fin.cases (by simp) (fun j ↦ by simp) i
          exact hu (hcons ▸ linearIndependent_finCons.mpr ⟨hli, hnot_mem⟩)
        exact measure_mono_null hsub (hnull _ (span_range_ne_top_of_lt hmd _))
      exact (lintegral_congr_ae hae).trans lintegral_zero

private lemma ae_linearIndependent_of_hasLaw {α Ω : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure α} [SigmaFinite ν] {M d : ℕ} (hMd : M ≤ d)
    {ι : α → LabelSpace d} (hι : Continuous ι)
    (hnull : ∀ W : Submodule ℝ (LabelSpace d), W ≠ ⊤ → ν {u : α | ι u ∈ W} = 0)
    {hatXi : Fin M → Ω → α} (hindep : iIndepFun hatXi P) (hlaw : ∀ i, HasLaw (hatXi i) ν P) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun i ↦ ι (hatXi i ω)) := by
  have hpi := iIndepFun.hasLaw_pi hlaw hindep
  set bad : Set (Fin M → α) := {v | ¬ LinearIndependent ℝ (fun i ↦ ι (v i))}
  have hbad_meas : MeasurableSet bad := by
    have hbad_eq : bad = {v | (Matrix.gram ℝ (fun i ↦ ι (v i))).det = 0} := by
      ext v; simp [bad, ← Matrix.det_gram_ne_zero_iff_linearIndependent]
    rw [hbad_eq]; exact (isClosed_det_gram_eq_zero hι).measurableSet
  rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
  change P ((fun ω i ↦ hatXi i ω) ⁻¹' bad) = 0
  rw [← Measure.map_apply_of_aemeasurable hpi.aemeasurable hbad_meas, hpi.map_eq]
  exact pi_not_linearIndependent_eq_zero ν hι hnull hMd

/-- `M ≤ d` independent uniformly spherical vectors in `LabelSpace d` are a.s. linearly
independent. -/
theorem ae_linearIndependent_uniformSphere {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℕ} (hMd : M ≤ d) {hatXi : Fin M → Ω → Metric.sphere (0 : LabelSpace d) 1}
    (hindep : iIndepFun hatXi P)
    (hlaw : ∀ i, HasLaw (hatXi i) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun i ↦ (hatXi i ω : LabelSpace d)) :=
  ae_linearIndependent_of_hasLaw hMd continuous_subtype_val
    (fun W hW ↦ uniformSphereMeasure_submodule_eq_zero W hW) hindep hlaw

/-- When `M ≤ d`, the Gram matrix of `M` independent spherical labels a.s. has unit determinant. -/
theorem ae_isUnit_det_gram_uniformSphere {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℕ} (hMd : M ≤ d) {hatXi : Fin M → Ω → Metric.sphere (0 : LabelSpace d) 1}
    (hindep : iIndepFun hatXi P)
    (hlaw : ∀ i, HasLaw (hatXi i) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P) :
    ∀ᵐ ω ∂P, IsUnit (Matrix.gram ℝ (fun i ↦ (hatXi i ω : LabelSpace d))).det := by
  filter_upwards [ae_linearIndependent_uniformSphere hMd hindep hlaw] with ω hli
  exact isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli)

/-- Almost-sure exact single-step interpolation under `M ≤ d` independent spherical labels. -/
theorem ae_interpolatesStep_gramAffineInterpolant_uniformSphere
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M n d : ℕ} (hMd : M ≤ d)
    (b : StateSpace n → StateSpace n) (hatXCurr hatXNext : Fin M → StateSpace n)
    {hatXi : Fin M → Ω → Metric.sphere (0 : LabelSpace d) 1} (hindep : iIndepFun hatXi P)
    (hlaw : ∀ i, HasLaw (hatXi i) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P) :
    ∀ᵐ ω ∂P, InterpolatesStep
      (gramAffineInterpolant b hatXNext (fun i ↦ (hatXi i ω : LabelSpace d)))
      hatXCurr hatXNext (fun i ↦ (hatXi i ω : LabelSpace d)) := by
  filter_upwards [ae_linearIndependent_uniformSphere hMd hindep hlaw] with ω hli
  exact interpolatesStep_gramAffineInterpolant b hatXCurr hatXNext hli

/-- `M ≤ d` independent standard Gaussian vectors in `LabelSpace d` are a.s. linearly
independent. -/
theorem ae_linearIndependent_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℕ} (hMd : M ≤ d) {hatXi : Fin M → Ω → LabelSpace d} (hindep : iIndepFun hatXi P)
    (hlaw : ∀ i, HasLaw (hatXi i) (ProbabilityTheory.stdGaussian (LabelSpace d)) P) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun i ↦ hatXi i ω) :=
  ae_linearIndependent_of_hasLaw hMd continuous_id
    (fun W hW ↦ stdGaussian_submodule_eq_zero W hW) hindep hlaw

/-- When `M ≤ d`, the Gram matrix of `M` independent standard Gaussian labels a.s. has unit
determinant. -/
theorem ae_isUnit_det_gram_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℕ} (hMd : M ≤ d) {hatXi : Fin M → Ω → LabelSpace d} (hindep : iIndepFun hatXi P)
    (hlaw : ∀ i, HasLaw (hatXi i) (ProbabilityTheory.stdGaussian (LabelSpace d)) P) :
    ∀ᵐ ω ∂P, IsUnit (Matrix.gram ℝ (fun i ↦ hatXi i ω)).det := by
  filter_upwards [ae_linearIndependent_stdGaussian hMd hindep hlaw] with ω hli
  exact isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli)

/-! ### Affine slice in `ξ`, state regularity, Lipschitz bounds, and orthonormal case -/

/-- Continuous linear functional `ξ ↦ ∑_k (gram ℝ hatXi)⁻¹_{ik} ⟪hatXi k, ξ⟫_ℝ`. -/
noncomputable def gramWeight {M d : ℕ} (hatXi : Fin M → LabelSpace d) (i : Fin M) :
    LabelSpace d →L[ℝ] ℝ :=
  ∑ k : Fin M, (Matrix.gram ℝ hatXi)⁻¹ i k • innerSL ℝ (hatXi k)

@[simp]
theorem gramWeight_apply {M d : ℕ} (hatXi : Fin M → LabelSpace d) (i : Fin M) (ξ : LabelSpace d) :
    gramWeight hatXi i ξ = ∑ k : Fin M, (Matrix.gram ℝ hatXi)⁻¹ i k * ⟪hatXi k, ξ⟫_ℝ := by
  simp [gramWeight]

/-- Bundled `ℝ`-affine slice `ξ ↦ gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ)`. -/
noncomputable def gramAffineSlice {M n d : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) (hatXi : Fin M → LabelSpace d) (x : StateSpace n) :
    LabelSpace d →ᵃ[ℝ] StateSpace n where
  toFun ξ := gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ)
  linear := (∑ i : Fin M, (gramWeight hatXi i).smulRight (hatXNext i - b x)).toLinearMap
  map_vadd' ξ v := by
    simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, gramWeight_apply, Finset.sum_smul,
      gramAffineInterpolant_apply, fstLifted_mkLifted, sndLifted_mkLifted, inner_add_right,
      mul_add, add_smul, Finset.sum_add_distrib]
    abel

@[simp]
theorem gramAffineSlice_apply {M n d : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) (hatXi : Fin M → LabelSpace d) (x : StateSpace n)
    (ξ : LabelSpace d) :
    gramAffineSlice b hatXNext hatXi x ξ =
      gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ) := by rfl

/-- Decomposition `F(x, ξ) = (1 - ∑_i w_i(ξ)) • b(x) + ∑_i w_i(ξ) • hatXNext_i`. -/
theorem gramAffineInterpolant_mkLifted_eq_smul_add {M n d : ℕ}
    (b : StateSpace n → StateSpace n) (hatXNext : Fin M → StateSpace n)
    (hatXi : Fin M → LabelSpace d) (x : StateSpace n) (ξ : LabelSpace d) :
    gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ) =
      (1 - ∑ i : Fin M, gramWeight hatXi i ξ) • b x +
        ∑ i : Fin M, gramWeight hatXi i ξ • hatXNext i := by
  simp only [gramAffineInterpolant_apply, fstLifted_mkLifted, sndLifted_mkLifted,
    ← Finset.sum_smul, ← gramWeight_apply, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul]
  abel

/-- Continuity of `b` transfers to `x ↦ gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ)`. -/
theorem continuous_gramAffineInterpolant_left {M n d : ℕ} {b : StateSpace n → StateSpace n}
    (hb : Continuous b) (hatXNext : Fin M → StateSpace n) (hatXi : Fin M → LabelSpace d)
    (ξ : LabelSpace d) :
    Continuous (fun x ↦ gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ)) := by
  simp_rw [gramAffineInterpolant_mkLifted_eq_smul_add]
  exact ((continuous_const : Continuous fun _ : StateSpace n ↦
    (1 - ∑ i : Fin M, gramWeight hatXi i ξ : ℝ)).smul hb).add continuous_const

/-- Differentiability of `b` transfers to `x ↦ F(x, ξ)` for fixed `ξ`. -/
theorem differentiable_gramAffineInterpolant_left {M n d : ℕ} {b : StateSpace n → StateSpace n}
    (hb : Differentiable ℝ b) (hatXNext : Fin M → StateSpace n) (hatXi : Fin M → LabelSpace d)
    (ξ : LabelSpace d) :
    Differentiable ℝ (fun x ↦ gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ)) := by
  simp_rw [gramAffineInterpolant_mkLifted_eq_smul_add]
  exact (hb.const_smul (1 - ∑ i : Fin M, gramWeight hatXi i ξ : ℝ)).add (differentiable_const _)

/-- `C^m` smoothness of `b` transfers to `x ↦ F(x, ξ)` for fixed `ξ`. -/
theorem contDiff_gramAffineInterpolant_left {M n d : ℕ} {m : WithTop ℕ∞}
    {b : StateSpace n → StateSpace n} (hb : ContDiff ℝ m b) (hatXNext : Fin M → StateSpace n)
    (hatXi : Fin M → LabelSpace d) (ξ : LabelSpace d) :
    ContDiff ℝ m (fun x ↦ gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ)) := by
  simp_rw [gramAffineInterpolant_mkLifted_eq_smul_add]
  exact ((contDiff_const : ContDiff ℝ m fun _ : StateSpace n ↦
    (1 - ∑ i : Fin M, gramWeight hatXi i ξ : ℝ)).smul hb).add contDiff_const

/-- Global `K`-Lipschitz continuity of `b` transfers to `x ↦ F(x, ξ)` for fixed `ξ`. -/
theorem lipschitzWith_gramAffineInterpolant_left {M n d : ℕ} {K : ℝ≥0}
    {b : StateSpace n → StateSpace n} (hb : LipschitzWith K b) (hatXNext : Fin M → StateSpace n)
    (hatXi : Fin M → LabelSpace d) (ξ : LabelSpace d) :
    LipschitzWith (‖1 - ∑ i : Fin M, gramWeight hatXi i ξ‖₊ * K)
      (fun x ↦ gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ)) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [gramAffineInterpolant_mkLifted_eq_smul_add, gramAffineInterpolant_mkLifted_eq_smul_add,
    dist_add_right, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hb.dist_le_mul x₁ x₂)
    (norm_nonneg _)

/-- Joint Lipschitz constant for `gramAffineInterpolant` on `unitCube n × {‖ξ‖ ≤ R}`. -/
noncomputable def gramLipschitzConst {M n d : ℕ} (b : StateSpace n → StateSpace n) (K_b : ℝ≥0)
    (hatXNext : Fin M → StateSpace n) (hatXi : Fin M → LabelSpace d) (R : ℝ) : ℝ≥0 :=
  ((1 + (∑ i : Fin M, ‖gramWeight hatXi i‖) * max R 0) * (K_b : ℝ) +
    ∑ i : Fin M, ‖gramWeight hatXi i‖ * (‖hatXNext i - b 0‖ + (K_b : ℝ) * √(n : ℝ))).toNNReal

/-- Joint `LipschitzOnWith` regularity of `gramAffineInterpolant` on
`{z : LiftedSpace n d | fstLifted z ∈ unitCube n ∧ ‖sndLifted z‖ ≤ R}`. -/
theorem lipschitzOnWith_gramAffineInterpolant_unitCube_norm_le {M n d : ℕ} {K_b : ℝ≥0}
    {b : StateSpace n → StateSpace n} (hb : LipschitzOnWith K_b b (unitCube n))
    (hatXNext : Fin M → StateSpace n) (hatXi : Fin M → LabelSpace d) (R : ℝ) :
    LipschitzOnWith (gramLipschitzConst b K_b hatXNext hatXi R)
      (gramAffineInterpolant b hatXNext hatXi)
      {z : LiftedSpace n d | fstLifted z ∈ unitCube n ∧ ‖sndLifted z‖ ≤ R} := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  set x₁ := fstLifted z₁; set ξ₁ := sndLifted z₁; set x₂ := fstLifted z₂; set ξ₂ := sndLifted z₂
  have hξ₁_le : ‖ξ₁‖ ≤ max R 0 := hz₁.2.trans (le_max_left R 0)
  have hrow_nn : 0 ≤ ∑ i : Fin M, ‖gramWeight hatXi i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK_nn : 0 ≤ (1 + (∑ i : Fin M, ‖gramWeight hatXi i‖) * max R 0) * (K_b : ℝ) +
      ∑ i : Fin M, ‖gramWeight hatXi i‖ * (‖hatXNext i - b 0‖ + (K_b : ℝ) * √(n : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) K_b.coe_nonneg)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (by positivity))
  rw [gramLipschitzConst, Real.coe_toNNReal _ hK_nn]
  let F := gramAffineInterpolant b hatXNext hatXi
  have hsplit : F z₁ - F z₂ =
      (F (mkLifted x₁ ξ₁) - F (mkLifted x₂ ξ₁)) + (F (mkLifted x₂ ξ₁) - F (mkLifted x₂ ξ₂)) := by
    rw [← (mkLifted_fstLifted_sndLifted z₁).symm, ← (mkLifted_fstLifted_sndLifted z₂).symm]; abel
  have hterm1 : ‖F (mkLifted x₁ ξ₁) - F (mkLifted x₂ ξ₁)‖ ≤
      ((1 + (∑ i : Fin M, ‖gramWeight hatXi i‖) * max R 0) * (K_b : ℝ)) * ‖z₁ - z₂‖ := by
    have hdiff : F (mkLifted x₁ ξ₁) - F (mkLifted x₂ ξ₁) =
        (1 - ∑ i : Fin M, gramWeight hatXi i ξ₁) • (b x₁ - b x₂) := by
      simp only [F, gramAffineInterpolant_mkLifted_eq_smul_add, add_sub_add_right_eq_sub,
        ← smul_sub]
    have hw_bound : |1 - ∑ i : Fin M, gramWeight hatXi i ξ₁| ≤
        1 + (∑ i : Fin M, ‖gramWeight hatXi i‖) * max R 0 := by
      calc |1 - ∑ i : Fin M, gramWeight hatXi i ξ₁|
          ≤ 1 + ∑ i : Fin M, ‖gramWeight hatXi i ξ₁‖ := by
            have := (abs_sub (1 : ℝ) (∑ i : Fin M, gramWeight hatXi i ξ₁)).trans
              (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
            simpa [Real.norm_eq_abs] using this
        _ ≤ 1 + ∑ i : Fin M, ‖gramWeight hatXi i‖ * ‖ξ₁‖ := by
            gcongr with i; exact (gramWeight hatXi i).le_opNorm ξ₁
        _ ≤ 1 + (∑ i : Fin M, ‖gramWeight hatXi i‖) * max R 0 := by rw [← Finset.sum_mul]; gcongr
    have hbx : ‖b x₁ - b x₂‖ ≤ (K_b : ℝ) * ‖z₁ - z₂‖ := by
      have h1 := hb.dist_le_mul x₁ hz₁.1 x₂ hz₂.1
      rw [dist_eq_norm, dist_eq_norm, ← fstLifted_sub] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_fstLifted_le (z₁ - z₂)) K_b.coe_nonneg)
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hw_bound hbx (norm_nonneg _) (by positivity)
  have hterm2 : ‖F (mkLifted x₂ ξ₁) - F (mkLifted x₂ ξ₂)‖ ≤
      (∑ i : Fin M, ‖gramWeight hatXi i‖ *
        (‖hatXNext i - b 0‖ + (K_b : ℝ) * √(n : ℝ))) * ‖z₁ - z₂‖ := by
    have hdiff : F (mkLifted x₂ ξ₁) - F (mkLifted x₂ ξ₂) =
        ∑ i : Fin M, gramWeight hatXi i (ξ₁ - ξ₂) • (hatXNext i - b x₂) := by
      simp only [F, gramAffineInterpolant_apply, fstLifted_mkLifted, sndLifted_mkLifted,
        ← Finset.sum_smul, ← gramWeight_apply, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib, ← sub_smul, ← map_sub]
    have hbx₂ : ∀ i : Fin M,
        ‖hatXNext i - b x₂‖ ≤ ‖hatXNext i - b 0‖ + (K_b : ℝ) * √(n : ℝ) := fun i ↦ by
      have hb0 := hb.dist_le_mul 0 (zero_mem_unitCube n) x₂ hz₂.1
      rw [dist_eq_norm, dist_comm, dist_eq_norm] at hb0
      have hb0' := hb0.trans (mul_le_mul_of_nonneg_left
        (norm_sub_le_sqrt_of_mem_unitCube hz₂.1 (zero_mem_unitCube n)) K_b.coe_nonneg)
      linarith [norm_sub_le_norm_sub_add_norm_sub (hatXNext i) (b 0) (b x₂)]
    have hξ_le : ‖ξ₁ - ξ₂‖ ≤ ‖z₁ - z₂‖ := by
      simpa [ξ₁, ξ₂, ← sndLifted_sub] using norm_sndLifted_le (z₁ - z₂)
    rw [hdiff, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul]
    calc ‖gramWeight hatXi i (ξ₁ - ξ₂)‖ * ‖hatXNext i - b x₂‖
        ≤ (‖gramWeight hatXi i‖ * ‖ξ₁ - ξ₂‖) * (‖hatXNext i - b 0‖ + (K_b : ℝ) * √(n : ℝ)) :=
          mul_le_mul ((gramWeight hatXi i).le_opNorm _) (hbx₂ i) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖gramWeight hatXi i‖ * (‖hatXNext i - b 0‖ + (K_b : ℝ) * √(n : ℝ))) * ‖ξ₁ - ξ₂‖ := by
          ring
      _ ≤ (‖gramWeight hatXi i‖ * (‖hatXNext i - b 0‖ + (K_b : ℝ) * √(n : ℝ))) * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_left hξ_le (mul_nonneg (norm_nonneg _) (by positivity))
  rw [dist_eq_norm, dist_eq_norm (a := z₁), add_mul]; change ‖F z₁ - F z₂‖ ≤ _; rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Specialization of joint `LipschitzOnWith` regularity to `unitCube n × 𝕊^{d-1}`. -/
theorem lipschitzOnWith_gramAffineInterpolant_unitCube_sphere {M n d : ℕ} {K_b : ℝ≥0}
    {b : StateSpace n → StateSpace n} (hb : LipschitzOnWith K_b b (unitCube n))
    (hatXNext : Fin M → StateSpace n) (hatXi : Fin M → LabelSpace d) :
    LipschitzOnWith (gramLipschitzConst b K_b hatXNext hatXi 1)
      (gramAffineInterpolant b hatXNext hatXi)
      {z : LiftedSpace n d |
        fstLifted z ∈ unitCube n ∧ sndLifted z ∈ Metric.sphere (0 : LabelSpace d) 1} :=
  (lipschitzOnWith_gramAffineInterpolant_unitCube_norm_le hb hatXNext hatXi 1).mono fun z hz ↦
    ⟨hz.1, (norm_eq_of_mem_sphere ⟨sndLifted z, hz.2⟩).le⟩

/-- Orthonormal specialization of `gramAffineInterpolant` (`Matrix.gram ℝ hatXi = 1`). -/
theorem gramAffineInterpolant_of_orthonormal {M n d : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) {hatXi : Fin M → LabelSpace d} (horth : Orthonormal ℝ hatXi)
    (z : LiftedSpace n d) :
    gramAffineInterpolant b hatXNext hatXi z =
      b (fstLifted z) + ∑ i : Fin M, ⟪hatXi i, sndLifted z⟫_ℝ • (hatXNext i - b (fstLifted z)) := by
  have hG : Matrix.gram ℝ hatXi = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr horth
  simp only [gramAffineInterpolant_apply, hG, inv_one, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Pointwise `mkLifted` form of `gramAffineInterpolant_of_orthonormal`. -/
theorem gramAffineInterpolant_mkLifted_of_orthonormal {M n d : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) {hatXi : Fin M → LabelSpace d} (horth : Orthonormal ℝ hatXi)
    (x : StateSpace n) (ξ : LabelSpace d) :
    gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ) =
      b x + ∑ i : Fin M, ⟪hatXi i, ξ⟫_ℝ • (hatXNext i - b x) := by
  simpa using gramAffineInterpolant_of_orthonormal b hatXNext horth (mkLifted x ξ)

/-! ### Poincaré spherical projection limit and Gaussian perturbation model -/

private lemma nontrivial_and_pos_of_mem_sphere {d : ℕ}
    (v : Metric.sphere (0 : LabelSpace d) 1) : Nontrivial (LabelSpace d) ∧ 0 < d := by
  have hv_norm : ‖(v : LabelSpace d)‖ = 1 := norm_eq_of_mem_sphere v
  have hv_ne : (v : LabelSpace d) ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  refine ⟨⟨⟨(v : LabelSpace d), 0, hv_ne⟩⟩, ?_⟩
  by_contra hle; obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hle
  exact hv_ne (Subsingleton.elim _ _)

/-- Pushforward law of `ξ ↦ √d ⟪v, ξ⟫_ℝ` under `uniformSphereMeasure (LabelSpace d)`. -/
noncomputable def sphericalProjectionLaw {d : ℕ}
    (v : Metric.sphere (0 : LabelSpace d) 1) : Measure ℝ :=
  (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)).map
    (fun ξ : Metric.sphere (0 : LabelSpace d) 1 ↦
      √(d : ℝ) * ⟪(v : LabelSpace d), (ξ : LabelSpace d)⟫_ℝ)

theorem sphericalProjectionLaw_def {d : ℕ} (v : Metric.sphere (0 : LabelSpace d) 1) :
    sphericalProjectionLaw v = (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)).map
      (fun ξ : Metric.sphere (0 : LabelSpace d) 1 ↦
        √(d : ℝ) * ⟪(v : LabelSpace d), (ξ : LabelSpace d)⟫_ℝ) := by rfl

instance isProbabilityMeasure_sphericalProjectionLaw {d : ℕ}
    (v : Metric.sphere (0 : LabelSpace d) 1) :
    IsProbabilityMeasure (sphericalProjectionLaw v) := by
  have ⟨_, _⟩ := nontrivial_and_pos_of_mem_sphere v
  rw [sphericalProjectionLaw_def]
  exact Measure.isProbabilityMeasure_map_iff
    (continuous_const.mul (continuous_const.inner continuous_subtype_val)).measurable.aemeasurable
    |>.mpr inferInstance

/-- Bundled `ProbabilityMeasure ℝ` for `ξ ↦ √d ⟪v, ξ⟫_ℝ` under `uniformSphereMeasure`. -/
noncomputable def sphericalProjectionProbMeasure {d : ℕ}
    (v : Metric.sphere (0 : LabelSpace d) 1) : ProbabilityMeasure ℝ :=
  ⟨sphericalProjectionLaw v, isProbabilityMeasure_sphericalProjectionLaw v⟩

@[simp]
theorem sphericalProjectionProbMeasure_toMeasure {d : ℕ}
    (v : Metric.sphere (0 : LabelSpace d) 1) :
    (sphericalProjectionProbMeasure v : Measure ℝ) = sphericalProjectionLaw v := by rfl

private lemma integral_sq_gaussianReal_zero_one :
    ∫ u : ℝ, u ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
  have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hvar
  simpa [id_eq, ProbabilityTheory.integral_id_gaussianReal] using hvar

private lemma stdGaussian_norm_sq_moments {d : ℕ} (hd : 0 < d) :
    (∫ z : LabelSpace d, ‖z‖ ^ 2 ∂ProbabilityTheory.stdGaussian (LabelSpace d) = (d : ℝ)) ∧
    Integrable (fun z : LabelSpace d ↦ (‖z‖ ^ 2 - (d : ℝ)) ^ 2)
      (ProbabilityTheory.stdGaussian (LabelSpace d)) ∧
    (∫ z : LabelSpace d, (‖z‖ ^ 2 - (d : ℝ)) ^ 2
      ∂ProbabilityTheory.stdGaussian (LabelSpace d) = 2 * (d : ℝ)) := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hd_real.le
  have hlaw : HasLaw (fun z : LabelSpace d ↦ ‖z‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (d : ℝ))
      (ProbabilityTheory.stdGaussian (LabelSpace d)) :=
    ⟨(continuous_norm.pow 2).measurable.aemeasurable, by
      simp [TauCeti.Probability.stdGaussian_map_norm_sq (LabelSpace d)]⟩
  have hm1 : ∫ z : LabelSpace d, ‖z‖ ^ 2 ∂ProbabilityTheory.stdGaussian (LabelSpace d) = (d : ℝ) :=
    by simpa [Function.comp_def] using
      (hlaw.integral_comp (f := fun x : ℝ ↦ x) continuous_id.aestronglyMeasurable).trans
        (TauCeti.Probability.integral_id_chiSquaredMeasure hd_real.le)
  have hvar := TauCeti.Probability.variance_id_chiSquaredMeasure hd_real.le
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, TauCeti.Probability.integral_id_chiSquaredMeasure hd_real.le] at hvar
  have hm2 : ∫ z : LabelSpace d, (‖z‖ ^ 2 - (d : ℝ)) ^ 2
      ∂ProbabilityTheory.stdGaussian (LabelSpace d) = 2 * (d : ℝ) :=
    (hlaw.integral_comp ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable).trans
      hvar
  exact ⟨hm1, by by_contra hni; rw [integral_undef hni] at hm2; linarith, hm2⟩

private lemma spherical_amgm_bound {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (u : ℝ) :
    |(√d - r) * u| ≤ (r ^ 2 - d) ^ 2 / (2 * d * √(2 * d)) + (√(2 * d) / 2) * u ^ 2 := by
  set lam : ℝ := √(2 * d)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have ha_sq : (√d - r) ^ 2 ≤ (r ^ 2 - d) ^ 2 / d := by
    rw [le_div_iff₀ hd]
    have h1 : √d ^ 2 ≤ (√d + r) ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg d]) (le_add_of_nonneg_right hr)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (√d - r))
    rw [Real.sq_sqrt hd.le] at h2
    have hid : (√d - r) ^ 2 * (√d + r) ^ 2 = (r ^ 2 - d) ^ 2 := by
      calc (√d - r) ^ 2 * (√d + r) ^ 2 = (√d ^ 2 - r ^ 2) ^ 2 := by ring
        _ = (r ^ 2 - d) ^ 2 := by rw [Real.sq_sqrt hd.le]; ring
    linarith
  have hamgm : |(√d - r) * u| ≤ (√d - r) ^ 2 / (2 * lam) + (lam / 2) * u ^ 2 := by
    rw [abs_mul]
    have hdiv : 0 ≤ (|√d - r| - lam * |u|) ^ 2 / (2 * lam) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hexp : (|√d - r| - lam * |u|) ^ 2 / (2 * lam) =
        (√d - r) ^ 2 / (2 * lam) + (lam / 2) * u ^ 2 - |√d - r| * |u| := by
      field_simp; nlinarith [sq_abs (√d - r), sq_abs u]
    linarith
  have ha_div : (√d - r) ^ 2 / (2 * lam) ≤ (r ^ 2 - d) ^ 2 / (2 * d * lam) :=
    (div_le_div_of_nonneg_right ha_sq (by positivity)).trans_eq (by rw [div_div]; ring_nf)
  linarith

/-- Non-asymptotic Poincaré spherical-projection bound: `W₁ ≤ √(2 / d)`. -/
theorem wassersteinEDist_one_sphericalProjection_le {d : ℕ}
    (v : Metric.sphere (0 : LabelSpace d) 1) :
    TauCeti.wassersteinEDist 1
      ((TauCeti.Probability.uniformSphereMeasure (LabelSpace d)).map
        (fun ξ : Metric.sphere (0 : LabelSpace d) 1 ↦
          √(d : ℝ) * ⟪(v : LabelSpace d), (ξ : LabelSpace d)⟫_ℝ))
      (ProbabilityTheory.gaussianReal 0 1) ≤ ENNReal.ofReal √(2 / (d : ℝ)) := by
  obtain ⟨_, hd_pos⟩ := nontrivial_and_pos_of_mem_sphere v
  obtain ⟨hint_R2, hint_chi_int, hint_chi_var⟩ := stdGaussian_norm_sq_moments hd_pos
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hv_norm : ‖(v : LabelSpace d)‖ = 1 := norm_eq_of_mem_sphere v
  set P : Measure (LabelSpace d) := ProbabilityTheory.stdGaussian (LabelSpace d)
  let U : LabelSpace d → Metric.sphere (0 : LabelSpace d) 1 := TauCeti.sphereDirection v
  let gU : LabelSpace d → ℝ := fun z ↦ ⟪(v : LabelSpace d), (U z : LabelSpace d)⟫_ℝ
  let φ : Metric.sphere (0 : LabelSpace d) 1 → ℝ :=
    fun ξ ↦ √(d : ℝ) * ⟪(v : LabelSpace d), (ξ : LabelSpace d)⟫_ℝ
  let X : LabelSpace d → ℝ := fun z ↦ φ (U z)
  let Y : LabelSpace d → ℝ := fun z ↦ ⟪(v : LabelSpace d), z⟫_ℝ
  have hU_meas : Measurable U := TauCeti.measurable_sphereDirection v
  have hφ_meas : Measurable φ :=
    (continuous_const.mul (continuous_const.inner continuous_subtype_val)).measurable
  have hX_meas : Measurable X := hφ_meas.comp hU_meas
  have hY_meas : Measurable Y := (continuous_const.inner continuous_id).measurable
  have hmap_X : P.map X = (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)).map φ := by
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection v, Measure.map_map hφ_meas hU_meas]
    rfl
  have hY_law : HasLaw Y (ProbabilityTheory.gaussianReal 0 1) P := by
    refine ⟨hY_meas.aemeasurable, ?_⟩
    let L : StrongDual ℝ (LabelSpace d) := innerSL ℝ (v : LabelSpace d)
    change P.map L = _
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hv_norm, one_pow, Real.toNNReal_one]
  have hindep_UR : IndepFun U (fun z : LabelSpace d ↦ ‖z‖) P :=
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id P P).indepFun_sphereDirection_norm_stdGaussian v
  have hgU2_meas : Measurable (fun z : LabelSpace d ↦ gU z ^ 2) :=
    ((continuous_const.inner continuous_subtype_val).pow 2).measurable.comp hU_meas
  have hint_U2 : ∫ z : LabelSpace d, gU z ^ 2 ∂P = 1 / (d : ℝ) := by
    have hind_sq : IndepFun (fun z : LabelSpace d ↦ ‖z‖ ^ 2) (fun z ↦ gU z ^ 2) P :=
      hindep_UR.symm.comp (continuous_pow 2).measurable
        ((continuous_const.inner continuous_subtype_val).pow 2).measurable
    have hpt : (fun z : LabelSpace d ↦ ‖z‖ ^ 2 * gU z ^ 2) = fun z ↦ Y z ^ 2 := funext fun z ↦ by
      have hz := congrArg (fun w : LabelSpace d ↦ ⟪(v : LabelSpace d), w⟫_ℝ)
        (TauCeti.norm_smul_sphereDirection (e := v) z)
      simp only [real_inner_smul_right] at hz
      exact (mul_pow _ _ 2).symm.trans (by dsimp [gU, U, Y]; rw [hz])
    have hmul_int : (∫ z : LabelSpace d, ‖z‖ ^ 2 ∂P) * (∫ z : LabelSpace d, gU z ^ 2 ∂P) = 1 := by
      rw [← hind_sq.integral_fun_mul_eq_mul_integral
        (continuous_norm.pow 2).aestronglyMeasurable hgU2_meas.aestronglyMeasurable, hpt]
      exact (hY_law.integral_comp (continuous_pow 2).aestronglyMeasurable).trans
        integral_sq_gaussianReal_zero_one
    rw [hint_R2] at hmul_int; exact eq_div_of_mul_eq hd_real.ne' (by linarith)
  have hint_U2_int : Integrable (fun z : LabelSpace d ↦ gU z ^ 2) P := by
    refine Integrable.of_bound hgU2_meas.aestronglyMeasurable 1 (.of_forall fun z ↦ ?_)
    have hb : |gU z| ≤ 1 := by
      simpa [gU, hv_norm, norm_eq_of_mem_sphere (U z)] using
        abs_real_inner_le_norm (v : LabelSpace d) (U z)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [abs_nonneg (gU z)]
  set lam : ℝ := √(2 * (d : ℝ))
  let B : LabelSpace d → ℝ :=
    fun z ↦ (‖z‖ ^ 2 - (d : ℝ)) ^ 2 / (2 * (d : ℝ) * lam) + (lam / 2) * gU z ^ 2
  have hB_int : Integrable B P := (hint_chi_int.div_const _).add (hint_U2_int.const_mul _)
  have hpt_le : ∀ z : LabelSpace d, |X z - Y z| ≤ B z := fun z ↦ by
    have hz := congrArg (fun w : LabelSpace d ↦ ⟪(v : LabelSpace d), w⟫_ℝ)
      (TauCeti.norm_smul_sphereDirection (e := v) z)
    simp only [real_inner_smul_right] at hz
    rw [show X z - Y z = (√(d : ℝ) - ‖z‖) * gU z by dsimp [X, Y, φ, gU, U]; linarith]
    exact spherical_amgm_bound hd_real (norm_nonneg z) _
  have hint_B : ∫ z : LabelSpace d, B z ∂P = √(2 / (d : ℝ)) := by
    dsimp [B]
    rw [integral_add (hint_chi_int.div_const _) (hint_U2_int.const_mul _),
      integral_div, integral_const_mul, hint_chi_var, hint_U2]
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
    have hlam_sq : lam ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'; have hd_ne : (d : ℝ) ≠ 0 := hd_real.ne'
    have hval : 2 * (d : ℝ) / (2 * (d : ℝ) * lam) + lam / 2 * (1 / (d : ℝ)) = 2 / lam := by
      field_simp; nlinarith [hlam_sq]
    rw [hval, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / lam), div_pow, hlam_sq]
    congr 1; field_simp
  let diag : LabelSpace d → LabelSpace d × LabelSpace d := fun z ↦ (z, z)
  have hdiag_meas : Measurable diag := measurable_id.prodMk measurable_id
  have hcoupling : TauCeti.IsCoupling (P.map diag) P P :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id,
     by rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id⟩
  let cost : LabelSpace d × LabelSpace d → ℝ≥0∞ := fun q ↦ edist (X q.1) (Y q.2)
  have hcost_meas : Measurable cost :=
    measurable_edist.comp ((hX_meas.comp measurable_fst).prodMk (hY_meas.comp measurable_snd))
  rw [← hmap_X, ← hY_law.map_eq]
  calc TauCeti.wassersteinEDist 1 (P.map X) (P.map Y)
      ≤ eLpNorm cost 1 (P.map diag) := TauCeti.wassersteinEDist_map_le_eLpNorm hcoupling
          hX_meas.aestronglyMeasurable hY_meas.aestronglyMeasurable
    _ = ∫⁻ z : LabelSpace d, ENNReal.ofReal |X z - Y z| ∂P := by
        rw [eLpNorm_one_eq_lintegral_eNorm hcost_meas.aestronglyMeasurable]
        simp only [eNorm_eq_self]; rw [lintegral_map hcost_meas hdiag_meas]
        exact lintegral_congr fun z ↦ by simp [cost, diag, edist_dist, Real.dist_eq]
    _ ≤ ∫⁻ z : LabelSpace d, ENNReal.ofReal (B z) ∂P :=
        lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hpt_le z)
    _ = ENNReal.ofReal √(2 / (d : ℝ)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hB_int
          (.of_forall fun z ↦ (abs_nonneg _).trans (hpt_le z)), hint_B]

/-- Weak convergence (Poincaré spherical coordinate limit) of `√(d_i) ⟪v_i, ξ⟫_ℝ` to
`gaussianReal 0 1` as `d_i → ∞`. -/
theorem tendsto_sphericalProjectionProbMeasure {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    (hd : Tendsto d l atTop) (v : (i : ι) → Metric.sphere (0 : LabelSpace (d i)) 1) :
    Tendsto (fun i ↦ sphericalProjectionProbMeasure (v i)) l
      (𝓝 ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) := by
  let μ₀ : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩
  have h1 : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have hw_symm : ∀ i : ι, TauCeti.wassersteinEDist 1 (μ₀ : Measure ℝ)
      (sphericalProjectionProbMeasure (v i) : Measure ℝ) ≤ ENNReal.ofReal √(2 / (d i : ℝ)) :=
    fun i ↦ by
      rw [TauCeti.wassersteinEDist_comm measurable_edist, sphericalProjectionProbMeasure_toMeasure,
        sphericalProjectionLaw_def]
      exact wassersteinEDist_one_sphericalProjection_le (v i)
  let compSeq : ι → TauCeti.WassersteinComponent 1 μ₀ := fun i ↦
    TauCeti.WassersteinComponent.mk (sphericalProjectionProbMeasure (v i))
      (((hw_symm i).trans_lt ENNReal.ofReal_lt_top).ne)
  let compLim : TauCeti.WassersteinComponent 1 μ₀ :=
    TauCeti.WassersteinComponent.mk μ₀ (by simp [TauCeti.wassersteinEDist_self])
  have htend_real : Tendsto (fun i : ι ↦ √(2 / (d i : ℝ))) l (𝓝 0) := by
    have hdiv : Tendsto (fun i : ι ↦ (2 : ℝ) / (d i : ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hdiv; rwa [Real.sqrt_zero] at hsq
  have htend_comp : Tendsto compSeq l (𝓝 compLim) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [htend_real.eventually (gt_mem_nhds hε)] with i hi
    rw [TauCeti.WassersteinComponent.dist_def, TauCeti.WassersteinComponent.coe_mk,
      TauCeti.WassersteinComponent.coe_mk, TauCeti.wassersteinEDist_comm measurable_edist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hw_symm i)).trans_lt
      ((ENNReal.toReal_ofReal (Real.sqrt_nonneg _)).trans_lt hi)
  have hc := ((TauCeti.WassersteinComponent.continuous_toProbabilityMeasure
    (X := ℝ) (p := 1) (μ₀ := μ₀)).tendsto compLim).comp htend_comp
  dsimp only [Function.comp_def, compSeq, compLim] at hc
  rwa [TauCeti.WassersteinComponent.coe_mk,
    funext fun i ↦ TauCeti.WassersteinComponent.coe_mk _ _] at hc

/-- Sequence form of Poincaré's spherical coordinate limit for `d + 1 → ∞` along `ℕ`. -/
theorem tendsto_sphericalProjectionProbMeasure_nat
    (v : (d : ℕ) → Metric.sphere (0 : LabelSpace (d + 1)) 1) :
    Tendsto (fun d ↦ sphericalProjectionProbMeasure (v d)) atTop
      (𝓝 ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) :=
  tendsto_sphericalProjectionProbMeasure (tendsto_add_atTop_nat 1) v

/-- High-dimensional Gaussian perturbation model centered at `b x` with `1 / √d` scaling. -/
noncomputable def gaussianPerturbationMap {M n : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) (d : ℕ) (x : StateSpace n) (η : Fin M → ℝ) : StateSpace n :=
  b x + (1 / √(d : ℝ)) • ∑ i : Fin M, η i • (hatXNext i - b x)

theorem gaussianPerturbationMap_def {M n : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) (d : ℕ) (x : StateSpace n) :
    gaussianPerturbationMap b hatXNext d x =
      fun η ↦ b x + (1 / √(d : ℝ)) • ∑ i : Fin M, η i • (hatXNext i - b x) := by rfl

@[simp]
theorem gaussianPerturbationMap_apply {M n : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) (d : ℕ) (x : StateSpace n) (η : Fin M → ℝ) :
    gaussianPerturbationMap b hatXNext d x η =
      b x + (1 / √(d : ℝ)) • ∑ i : Fin M, η i • (hatXNext i - b x) := by rfl

/-- Exact algebraic link between `gramAffineInterpolant` for orthonormal labels (`0 < d`) and
`gaussianPerturbationMap` at `η_i = √d ⟪hatXi i, ξ⟫_ℝ`. -/
theorem gramAffineInterpolant_eq_gaussianPerturbationMap_of_orthonormal {M n d : ℕ}
    (hd : 0 < d) (b : StateSpace n → StateSpace n) (hatXNext : Fin M → StateSpace n)
    {hatXi : Fin M → LabelSpace d} (horth : Orthonormal ℝ hatXi)
    (x : StateSpace n) (ξ : LabelSpace d) :
    gramAffineInterpolant b hatXNext hatXi (mkLifted x ξ) =
      gaussianPerturbationMap b hatXNext d x (fun i ↦ √(d : ℝ) * ⟪hatXi i, ξ⟫_ℝ) := by
  have hsd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  rw [gramAffineInterpolant_mkLifted_of_orthonormal b hatXNext horth,
    gaussianPerturbationMap_apply, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]; congr 1; field_simp

private lemma hasLaw_eval_pi_gaussianReal {M : ℕ} (i : Fin M) :
    HasLaw (fun η : Fin M → ℝ ↦ η i) (ProbabilityTheory.gaussianReal 0 1)
      (Measure.pi fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1) :=
  ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1) i).map_eq⟩

/-- Under `Measure.pi (fun _ ↦ gaussianReal 0 1)`, the mean of `gaussianPerturbationMap` is
`b x`. -/
theorem integral_gaussianPerturbationMap {M n : ℕ} (b : StateSpace n → StateSpace n)
    (hatXNext : Fin M → StateSpace n) (d : ℕ) (x : StateSpace n) :
    ∫ η : Fin M → ℝ, gaussianPerturbationMap b hatXNext d x η
        ∂Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1) = b x := by
  set μ : Measure (Fin M → ℝ) := Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1)
  have hint_coord : ∀ i : Fin M, Integrable (fun η : Fin M → ℝ ↦ η i) μ := fun i ↦
    (hasLaw_eval_pi_gaussianReal i).integrable_comp
      ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl)
  have hzero_coord : ∀ i : Fin M, ∫ η : Fin M → ℝ, η i ∂μ = 0 := fun i ↦
    ((hasLaw_eval_pi_gaussianReal i).integral_comp
      (f := fun u : ℝ ↦ u) continuous_id.aestronglyMeasurable).trans
      ProbabilityTheory.integral_id_gaussianReal
  have hint_scaled : Integrable
      (fun η : Fin M → ℝ ↦ (1 / √(d : ℝ)) • ∑ i : Fin M, η i • (hatXNext i - b x)) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hint_coord i).smul_const _).smul (1 / √(d : ℝ))
  simp only [gaussianPerturbationMap_apply]
  rw [integral_add (integrable_const _) hint_scaled, integral_const, probReal_univ, one_smul,
    integral_smul, integral_finsetSum _ fun i _ ↦ (hint_coord i).smul_const _,
    Finset.sum_eq_zero fun i _ ↦ by rw [integral_smul_const, hzero_coord i, zero_smul],
    smul_zero, add_zero]

/-- Mean-squared deviation of `gaussianPerturbationMap` around `b x` under independent standard
Gaussian coordinates equals `(1 / d) * ∑_i ‖hatXNext i - b x‖²` for `0 < d`. -/
theorem integral_norm_sub_sq_gaussianPerturbationMap {M n d : ℕ} (hd : 0 < d)
    (b : StateSpace n → StateSpace n) (hatXNext : Fin M → StateSpace n) (x : StateSpace n) :
    ∫ η : Fin M → ℝ, ‖gaussianPerturbationMap b hatXNext d x η - b x‖ ^ 2
        ∂Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1) =
      (1 / (d : ℝ)) * ∑ i : Fin M, ‖hatXNext i - b x‖ ^ 2 := by
  set μ : Measure (Fin M → ℝ) := Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hint_sq : ∀ i : Fin M, Integrable (fun η : Fin M → ℝ ↦ η i ^ 2) μ := fun i ↦
    (hasLaw_eval_pi_gaussianReal i).integrable_comp
      (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hint_prod : ∀ i j : Fin M, Integrable (fun η : Fin M → ℝ ↦ η i * η j) μ := fun i j ↦ by
    refine Integrable.mono ((hint_sq i).add (hint_sq j))
      ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable (.of_forall fun η ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg (|η i| - |η j|), sq_abs (η i), sq_abs (η j)]
  have hcov : ∀ i j : Fin M, ∫ η : Fin M → ℝ, η i * η j ∂μ = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ← sq]
      exact ((hasLaw_eval_pi_gaussianReal i).integral_comp
        (continuous_pow 2).aestronglyMeasurable).trans integral_sq_gaussianReal_zero_one
    · simp only [hij, ↓reduceIte]
      have hind : IndepFun (fun ω : Fin M → ℝ ↦ ω i) (fun ω ↦ ω j) μ :=
        (iIndepFun_pi (μ := fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1)
          fun _ ↦ aemeasurable_id).indepFun hij
      rw [hind.integral_fun_mul_eq_mul_integral
        (continuous_apply i).aestronglyMeasurable (continuous_apply j).aestronglyMeasurable]
      have h0 : ∫ η : Fin M → ℝ, η i ∂μ = 0 :=
        ((hasLaw_eval_pi_gaussianReal i).integral_comp
          (f := fun u : ℝ ↦ u) continuous_id.aestronglyMeasurable).trans
          ProbabilityTheory.integral_id_gaussianReal
      rw [h0, zero_mul]
  have hnorm_expand : ∀ η : Fin M → ℝ,
      ‖gaussianPerturbationMap b hatXNext d x η - b x‖ ^ 2 =
        (1 / (d : ℝ)) * ∑ i : Fin M, ∑ j : Fin M,
          (η i * η j) * ⟪hatXNext i - b x, hatXNext j - b x⟫_ℝ := fun η ↦ by
    rw [gaussianPerturbationMap_apply, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, one_div, inv_pow, Real.sq_sqrt hd_pos.le, ← one_div]
    congr 1; rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hnorm_expand]; rw [integral_const_mul]; congr 1
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hint_prod i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint_prod i j).mul_const _]
  simp_rw [integral_mul_const, hcov i]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    real_inner_self_eq_norm_sq]

/-! ### Intended-domain non-vacuity witness -/

/-- Concrete `n = 2, d = 3, M = 2` non-orthonormal spherical interpolation witness on `[0, 1]²`. -/
theorem nonvacuity_gramAffineInterpolant :
    ∃ (b : StateSpace 2 → StateSpace 2) (hatXCurr hatXNext : Fin 2 → StateSpace 2)
      (hatXi : Fin 2 → LabelSpace 3) (K : ℝ≥0),
      (∀ i, hatXi i ∈ Metric.sphere (0 : LabelSpace 3) 1) ∧ Matrix.gram ℝ hatXi ≠ 1 ∧
      IsUnit (Matrix.gram ℝ hatXi).det ∧ LinearIndependent ℝ hatXi ∧ hatXCurr 0 = hatXCurr 1 ∧
      (∀ i, hatXCurr i ∈ unitCube 2) ∧ hatXNext 0 ≠ hatXNext 1 ∧ (∀ i, hatXNext i ∈ unitCube 2) ∧
      InterpolatesStep (gramAffineInterpolant b hatXNext hatXi) hatXCurr hatXNext hatXi ∧
      LipschitzOnWith K (gramAffineInterpolant b hatXNext hatXi)
        {z : LiftedSpace 2 3 |
          fstLifted z ∈ unitCube 2 ∧ sndLifted z ∈ Metric.sphere (0 : LabelSpace 3) 1} := by
  let e3_0 : LabelSpace 3 := EuclideanSpace.single 0 1
  let e3_1 : LabelSpace 3 := EuclideanSpace.single 1 1
  let e2_0 : StateSpace 2 := EuclideanSpace.single 0 1
  let e2_1 : StateSpace 2 := EuclideanSpace.single 1 1
  let b : StateSpace 2 → StateSpace 2 := fun x ↦ (1 / 2 : ℝ) • x
  let hatXCurr : Fin 2 → StateSpace 2 := fun _ ↦ (1 / 2 : ℝ) • e2_0
  let hatXNext : Fin 2 → StateSpace 2 := ![(1 / 4 : ℝ) • e2_0, (3 / 4 : ℝ) • e2_1]
  let hatXi : Fin 2 → LabelSpace 3 := ![e3_0, (3 / 5 : ℝ) • e3_0 + (4 / 5 : ℝ) • e3_1]
  have hb_lip : LipschitzOnWith (1 / 2 : ℝ≥0) b (unitCube 2) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      simp only [b, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]; norm_num
  have hxi_sph : ∀ i : Fin 2, hatXi i ∈ Metric.sphere (0 : LabelSpace 3) 1 := fun i ↦ by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖hatXi i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; (fin_cases i <;>
        simp [hatXi, e3_0, e3_1, Fin.sum_univ_three, EuclideanSpace.single, PiLp.single_apply]);
        norm_num
    nlinarith [norm_nonneg (hatXi i)]
  have hgram_ne_one : Matrix.gram ℝ hatXi ≠ 1 := fun h1 ↦ by
    have h01 := congr_fun (congr_fun h1 0) 1; rw [Matrix.gram_apply, PiLp.inner_apply] at h01
    simp [hatXi, e3_0, e3_1, EuclideanSpace.single, PiLp.single_apply] at h01
  have hli : LinearIndependent ℝ hatXi := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc1 := congr_arg (fun v : LabelSpace 3 ↦ v 1) hc
    have hc0 := congr_arg (fun v : LabelSpace 3 ↦ v 0) hc
    simp [Fin.sum_univ_two, hatXi, e3_0, e3_1, EuclideanSpace.single] at hc1 hc0
    have h1 : c 1 = 0 := by linarith
    have h0 : c 0 = 0 := by linarith
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hxcurr_cube : ∀ i : Fin 2, hatXCurr i ∈ unitCube 2 := fun _ ↦ by
    rw [mem_unitCube_iff]; intro k
    (fin_cases k <;> simp [hatXCurr, e2_0, EuclideanSpace.single]); norm_num
  have hxnext_ne : hatXNext 0 ≠ hatXNext 1 := fun heq ↦ by
    have h0 := congr_arg (fun v : StateSpace 2 ↦ v 0) heq
    simp [hatXNext, e2_0, e2_1, EuclideanSpace.single] at h0
  have hxnext_cube : ∀ i : Fin 2, hatXNext i ∈ unitCube 2 := fun i ↦ by
    rw [mem_unitCube_iff]; intro k
    (fin_cases i <;> fin_cases k <;> simp [hatXNext, e2_0, e2_1, EuclideanSpace.single]) <;>
      norm_num
  exact ⟨b, hatXCurr, hatXNext, hatXi, gramLipschitzConst b (1 / 2) hatXNext hatXi 1, hxi_sph,
    hgram_ne_one, isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli),
    hli, rfl, hxcurr_cube, hxnext_ne, hxnext_cube,
    interpolatesStep_gramAffineInterpolant b hatXCurr hatXNext hli,
    lipschitzOnWith_gramAffineInterpolant_unitCube_sphere hb_lip hatXNext hatXi⟩

end Papers.arxiv_2605_29194
