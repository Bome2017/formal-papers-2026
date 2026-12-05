module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.Defs
public import Papers.arxiv_2606_26482.OptimalCouplings
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.Probability.Moments.SecondMomentMatrix
import TauCeti.MeasureTheory.OptimalTransport.Duality.Certificate
import TauCeti.MeasureTheory.OptimalTransport.Duality.SchachermayerTeichmann
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Affine Transport Covariance Bounds and Dowson–Landau Lower Bound

This module formalizes Section 5's affine location-scale family statistics, Lemma 5.2
(Dowson–Landau lower bound and positive-definite equality characterization), and Remark 5.3
(diagonal / PSD-product tightness and spherical-invariance counterexample) of Luo and Zhang
(*Minkowski-Type Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to
Domain Adaptation*, `arXiv:2606.26482v1`), all proved under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 5
  (`\label{sec:lsm}`, lines 859–894):
  - Definition of `\mathcal{ALS}(\mu)` (in `Defs.lean`) and Lemma 5.2
    (`\label{pro:affine location-scale L2}`).
  - Remark 4 (diagonal / PSD-product tightness and literal spherical-invariance converse).
  See `README.md#formalization-notes` for the positive-definiteness and elliptical-law notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Ring Set TauCeti
open scoped ENNReal InnerProductSpace RealInnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Affine Mean, Covariance, and Dowson–Landau Lower Bound -/

section DowsonLandau

private lemma memLp_coord {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (i : ι) : MemLp (fun ω ↦ X ω i) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

private lemma continuous_affineMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) : Continuous (affineMap A b) := by
  rw [affineMap_def]; fun_prop

private lemma measurable_affineMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) : Measurable (affineMap A b) :=
  (continuous_affineMap A b).measurable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mean of an affine pushforward `μ.map (affineMap A b)`. -/
theorem integral_map_affineMap {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(μ.map (affineMap A b)) = A.toEuclideanLin (∫ x, x ∂μ) + b := by
  change ∫ x, id x ∂(μ.map (affineMap A b)) = _
  rw [integral_map (measurable_affineMap A b).aemeasurable aestronglyMeasurable_id]
  simp only [id_eq, affineMap_apply]
  have hL : Integrable (fun x ↦ A.toEuclideanLin x) μ :=
    A.toEuclideanLin.toContinuousLinearMap.integrable_comp hμ
  have hcomm : ∫ x, A.toEuclideanLin x ∂μ = A.toEuclideanLin (∫ x, x ∂μ) :=
    A.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hμ
  rw [integral_add hL (integrable_const b), hcomm, integral_const, probReal_univ, one_smul]

/-- Square-integrability of `id` is preserved under affine pushforwards. -/
theorem memLp_id_map_affineMap {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    MemLp id 2 (μ.map (affineMap A b)) := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_affineMap A b).aemeasurable).2 ?_
  have hL : MemLp (fun x ↦ A.toEuclideanLin x) 2 μ :=
    A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hμ
  change MemLp (fun x ↦ affineMap A b x) 2 μ
  simp_rw [affineMap_apply]
  exact hL.add (memLp_const b)

/-- Covariance matrix transformation law under affine pushforwards:
`covMatrix (μ.map (affineMap A b)) = A * covMatrix μ * Aᵀ`. -/
theorem covMatrix_map_affineMap {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (μ.map (affineMap A b)) = A * TauCeti.covMatrix μ * Aᵀ := by
  ext i j
  rw [TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) (measurable_affineMap A b).aemeasurable]
  have hfun (r : ι) : ((fun z : EuclideanSpace ℝ ι ↦ z r) ∘ affineMap A b) =
      fun x ↦ (∑ k, A r k * x k) + b r := funext fun x ↦ by
    simp [affineMap_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcomp (r k : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ A r k * x k) 2 μ :=
    (memLp_coord hμ k).const_mul (A r k)
  have hsum (r : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ ∑ k, A r k * x k) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ ↦ hcomp r k
  rw [hfun i, hfun j,
    covariance_add_const_left ((hsum i).integrable one_le_two) (b i),
    covariance_add_const_right ((hsum j).integrable one_le_two) (b j),
    covariance_fun_sum_left (fun k ↦ hcomp i k) (hsum j)]
  simp_rw [covariance_fun_sum_right (fun l ↦ hcomp j l) (hcomp i _),
    covariance_const_mul_left, covariance_const_mul_right, ← TauCeti.covMatrix_apply]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Positive definiteness is preserved under invertible matrix congruence `A * S * Aᵀ`. -/
theorem posDef_mul_mul_transpose {S : Matrix ι ι ℝ} (hS : S.PosDef) {A : Matrix ι ι ℝ}
    (hA : A.det ≠ 0) : (A * S * Aᵀ).PosDef := by
  have hunit : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det Aᵀ).2 (by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hA)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using (hunit.posDef_star_left_conjugate_iff (x := S)).2 hS

private lemma affineMap_pair_stats {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (A₀ A₁ : Matrix ι ι ℝ) (b₀ b₁ : EuclideanSpace ℝ ι) :
    MemLp id 2 (μ.map (affineMap A₀ b₀)) ∧
      MemLp id 2 (μ.map (affineMap A₁ b₁)) ∧
      ∫ x, x ∂(μ.map (affineMap A₀ b₀)) = A₀.toEuclideanLin (∫ x, x ∂μ) + b₀ ∧
      ∫ y, y ∂(μ.map (affineMap A₁ b₁)) = A₁.toEuclideanLin (∫ x, x ∂μ) + b₁ ∧
      TauCeti.covMatrix (μ.map (affineMap A₀ b₀)) = A₀ * TauCeti.covMatrix μ * A₀ᵀ ∧
      TauCeti.covMatrix (μ.map (affineMap A₁ b₁)) = A₁ * TauCeti.covMatrix μ * A₁ᵀ :=
  ⟨memLp_id_map_affineMap hμ A₀ b₀, memLp_id_map_affineMap hμ A₁ b₁,
    integral_map_affineMap (hμ.integrable one_le_two) A₀ b₀,
    integral_map_affineMap (hμ.integrable one_le_two) A₁ b₁,
    covMatrix_map_affineMap hμ A₀ b₀, covMatrix_map_affineMap hμ A₁ b₁⟩

/-- **Dowson–Landau / Gelbrich lower bound for affine location-scale pairs** (`pro:affine
location-scale L2`): `(W₂(μ₀, μ₁))² ≥ ‖m₀ - m₁‖² + tr(S₀ + S₁ - 2 (S₀^{1/2} S₁ S₀^{1/2})^{1/2})`. -/
theorem dowsonLandau_le_wassersteinDist_sq {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (A₀ A₁ : Matrix ι ι ℝ)
    (b₀ b₁ : EuclideanSpace ℝ ι) :
    TauCeti.gaussianWassersteinSq
        (A₀.toEuclideanLin (∫ x, x ∂μ) + b₀) (A₁.toEuclideanLin (∫ x, x ∂μ) + b₁)
        (A₀ * TauCeti.covMatrix μ * A₀ᵀ) (A₁ * TauCeti.covMatrix μ * A₁ᵀ) ≤
      (TauCeti.wassersteinEDist 2
        (μ.map (affineMap A₀ b₀)) (μ.map (affineMap A₁ b₁))).toReal ^ 2 := by
  obtain ⟨hμ₀, hμ₁, hm₀, hm₁, hS₀, hS₁⟩ := affineMap_pair_stats hμ A₀ A₁ b₀ b₁
  have h := gelbrich_le_wassersteinEDist_toReal_sq hμ₀ hμ₁
  rwa [hm₀, hm₁, hS₀, hS₁] at h

private lemma crossCovMatrix_graphPlan_affine {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (M : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) :
    crossCovMatrix (graphPlan (affineMap M c) μ) Prod.fst Prod.snd = TauCeti.covMatrix μ * Mᵀ := by
  have hg : Measurable (fun x : EuclideanSpace ℝ ι ↦ (x, affineMap M c x)) :=
    measurable_id.prodMk (measurable_affineMap M c)
  ext i j
  rw [crossCovMatrix_apply, graphPlan_def,
    covariance_map (by fun_prop) (by fun_prop) hg.aemeasurable]
  have hfun : ((fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2 j) ∘
      fun x ↦ (x, affineMap M c x)) = fun x ↦ (∑ k, M j k * x k) + c j := funext fun x ↦ by
    simp [affineMap_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcomp (k : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ M j k * x k) 2 μ :=
    (memLp_coord hμ k).const_mul (M j k)
  have hsum : MemLp (fun x : EuclideanSpace ℝ ι ↦ ∑ k, M j k * x k) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ ↦ hcomp k
  change cov[fun x ↦ x i, ((fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2 j) ∘
    fun x ↦ (x, affineMap M c x)); μ] = _
  rw [hfun, covariance_add_const_right (hsum.integrable one_le_two) (c j)]
  have hcoord_i : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 μ := memLp_coord hμ i
  rw [covariance_fun_sum_right hcomp hcoord_i]
  simp_rw [covariance_const_mul_right, ← TauCeti.covMatrix_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma crossCovMatrix_map_prodMap_affine_id
    {π : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ₀]
    (hπ : TauCeti.IsCoupling π μ₀ μ₁) (hμ₀ : MemLp id 2 μ₀) (hμ₁ : MemLp id 2 μ₁)
    (M : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) :
    crossCovMatrix (π.map (Prod.map (affineMap M c) id)) Prod.fst Prod.snd =
      M * crossCovMatrix π Prod.fst Prod.snd := by
  have _ : IsProbabilityMeasure π := ⟨by
    calc π Set.univ = π.fst Set.univ := (Measure.map_apply measurable_fst MeasurableSet.univ).symm
      _ = 1 := by rw [hπ.fst_eq, measure_univ]⟩
  have hTmeas := measurable_affineMap M c
  have h1 : MemLp (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2 π :=
    hμ₀.comp_measurePreserving hπ.measurePreserving_fst
  have h2 : MemLp (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2 π :=
    hμ₁.comp_measurePreserving hπ.measurePreserving_snd
  ext i j
  rw [crossCovMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) (hTmeas.prodMap measurable_id).aemeasurable]
  have hfun : ((fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 i) ∘
      Prod.map (affineMap M c) id) = fun z ↦ (∑ k, M i k * z.1 k) + c i := funext fun z ↦ by
    simp [affineMap_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcomp (k : ι) : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ M i k * z.1 k)
      2 π := (memLp_coord h1 k).const_mul (M i k)
  have hsum : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ∑ k, M i k * z.1 k)
      2 π := memLp_finsetSum Finset.univ fun k _ ↦ hcomp k
  change cov[((fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 i) ∘
      Prod.map (affineMap M c) id), fun z ↦ z.2 j; π] = _
  rw [hfun, covariance_add_const_left (hsum.integrable one_le_two) (c i)]
  have hcoord_j : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2 j) 2 π :=
    memLp_coord h2 j
  rw [covariance_fun_sum_left hcomp hcoord_j]
  simp_rw [covariance_const_mul_left, ← crossCovMatrix_apply]
  simp only [Matrix.mul_apply]

private lemma sqrt_mul_contraction_eq_of_mem_traceMaximizerSet {S₀ S₁ P : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef)
    (hP : P ∈ Matrix.traceMaximizerSet (CFC.sqrt S₁ * CFC.sqrt S₀)) :
    CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀) * P = CFC.sqrt S₀ * CFC.sqrt S₁ := by
  let X := CFC.sqrt S₁ * CFC.sqrt S₀
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := Matrix.exists_real_svd X
  have hact := (Matrix.mem_traceMaximizerSet_iff_of_svd hU hV hσ hX).1 hP |>.1
  have hsqrt_t (M : Matrix ι ι ℝ) : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq
  have hXtX : Xᵀ * X = CFC.sqrt S₀ * S₁ * CFC.sqrt S₀ := by
    calc Xᵀ * X = CFC.sqrt S₀ * (CFC.sqrt S₁ * CFC.sqrt S₁) * CFC.sqrt S₀ := by
          simp only [X, Matrix.transpose_mul, hsqrt_t S₁, hsqrt_t S₀, Matrix.mul_assoc]
      _ = CFC.sqrt S₀ * S₁ * CFC.sqrt S₀ := by
          rw [CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg]
  have hV_sq : (V * Matrix.diagonal σ * Vᵀ) ^ 2 = Xᵀ * X := by
    rw [sq, hX]
    calc (V * Matrix.diagonal σ * Vᵀ) * (V * Matrix.diagonal σ * Vᵀ)
        = V * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal σ * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by rw [hV, hU]
      _ = (U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
            Matrix.mul_assoc]
  have hW_psd : (V * Matrix.diagonal σ * Vᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hσ).mul_mul_conjTranspose_same V
  have hW : CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀) = V * Matrix.diagonal σ * Vᵀ := by
    rw [← hXtX, ← hV_sq]
    exact CFC.sqrt_sq _ (Matrix.nonneg_iff_posSemidef.2 hW_psd)
  have hdiag : Matrix.diagonal σ * (Vᵀ * P * U) = Matrix.diagonal σ := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.diagonal_apply]
    by_cases hi : σ i = 0
    · simp [hi]
    · have hipos : 0 < σ i := lt_of_le_of_ne (hσ i) (Ne.symm hi)
      rw [hact i j (Or.inl hipos)]
      split_ifs <;> simp
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  calc CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀) * P
      = (V * Matrix.diagonal σ * Vᵀ) * P * (U * Uᵀ) := by rw [hW, hUUt, Matrix.mul_one]
    _ = V * (Matrix.diagonal σ * (Vᵀ * P * U)) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal σ * Uᵀ := by rw [hdiag]
    _ = Xᵀ := by
        rw [hX, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = CFC.sqrt S₀ * CFC.sqrt S₁ := by
        simp only [X, Matrix.transpose_mul, hsqrt_t S₁, hsqrt_t S₀]

omit [DecidableEq ι] in
private lemma wassersteinEDist_toReal_sq_le_integral_of_isCoupling
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₀ : MemLp id 2 μ₀) (hμ₁ : MemLp id 2 μ₁)
    {π : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hπ : TauCeti.IsCoupling π μ₀ μ₁) :
    (TauCeti.wassersteinEDist 2 μ₀ μ₁).toReal ^ 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
  have hsub := (hμ₀.comp_measurePreserving hπ.measurePreserving_fst).sub
    (hμ₁.comp_measurePreserving hπ.measurePreserving_snd)
  have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have h1 := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top hπ
  have hlint : ∫⁻ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, edist z.1 z.2 ^ (2 : ℝ) ∂π =
      ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
    simpa only [ENNReal.rpow_two] using TauCeti.lintegral_edist_sq_eq_ofReal_integral hint
  have hpow_w : TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) =
      ENNReal.ofReal ((TauCeti.wassersteinEDist 2 μ₀ μ₁).toReal ^ 2) := by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (wassersteinEDist_two_ne_top_of_memLp hμ₀ hμ₁)]
  simp only [ENNReal.toReal_ofNat] at h1
  rw [hlint, hpow_w] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1

/-- **Sharp equality characterization in the Gelbrich bound**: for any two probability measures
`μ₀, μ₁` with finite second moments and `PosDef` source covariance, `W₂(μ₀, μ₁)²` attains the
Gelbrich lower bound if and only if the affine Gaussian map pushes `μ₀` forward to `μ₁`. -/
theorem gelbrich_eq_wassersteinEDist_toReal_sq_iff_map
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₀ : MemLp id 2 μ₀) (hμ₁ : MemLp id 2 μ₁) (hS₀ : (TauCeti.covMatrix μ₀).PosDef) :
    (TauCeti.wassersteinEDist 2 μ₀ μ₁).toReal ^ 2 =
        TauCeti.gaussianWassersteinSq (∫ x, x ∂μ₀) (∫ y, y ∂μ₁)
          (TauCeti.covMatrix μ₀) (TauCeti.covMatrix μ₁) ↔
      μ₀.map (TauCeti.Probability.affineGeometricMean
        (TauCeti.covMatrix μ₀) (TauCeti.covMatrix μ₁) (∫ x, x ∂μ₀) (∫ y, y ∂μ₁)) = μ₁ := by
  set m₀ := ∫ x, x ∂μ₀
  set m₁ := ∫ y, y ∂μ₁
  set S₀ := TauCeti.covMatrix μ₀
  set S₁ := TauCeti.covMatrix μ₁
  set M := geometricMean S₀⁻¹ʳ S₁
  set T := TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁
  have hS₁ : S₁.PosSemidef := TauCeti.posSemidef_covMatrix μ₁ hμ₁
  have hM_herm : M.IsHermitian := Matrix.isHermitian_geometricMean
  have hM_symm : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_herm.eq
  have hT_eq : T = affineMap M (m₁ - M.toEuclideanLin m₀) := funext fun x ↦ by
    dsimp only [T, M]
    rw [affineMap_apply, TauCeti.Probability.affineGeometricMean_sub, map_sub]
    abel
  constructor
  · intro heq
    have hc_lsc : LowerSemicontinuous (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        edist z.1 z.2 ^ (2 : ℝ)) :=
      (ENNReal.continuous_rpow_const.comp continuous_edist).lowerSemicontinuous
    obtain ⟨π, hπ_opt⟩ := TauCeti.exists_isOptimalCoupling μ₀ μ₁ hc_lsc
    have hπ := hπ_opt.toIsCoupling
    have hprob_π : IsProbabilityMeasure π := ⟨by
      calc π Set.univ = π.fst Set.univ := (Measure.map_apply measurable_fst MeasurableSet.univ).symm
        _ = 1 := by rw [hπ.fst_eq, measure_univ]⟩
    have hsub := (hμ₀.comp_measurePreserving hπ.measurePreserving_fst).sub
      (hμ₁.comp_measurePreserving hπ.measurePreserving_snd)
    have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖z.1 - z.2‖ ^ 2) π := (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
    have hlint : ∫⁻ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, edist z.1 z.2 ^ (2 : ℝ) ∂π =
        ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
      simpa only [ENNReal.rpow_two] using TauCeti.lintegral_edist_sq_eq_ofReal_integral hint
    have hopt_lint := hπ_opt.lintegral_edist_rpow_eq measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat] at hopt_lint
    have hpow_w : TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) =
        ENNReal.ofReal ((TauCeti.wassersteinEDist 2 μ₀ μ₁).toReal ^ 2) := by
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (wassersteinEDist_two_ne_top_of_memLp hμ₀ hμ₁)]
    have hcost_eq : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = TauCeti.gaussianWassersteinSq m₀ m₁ S₀ S₁ := by
      rw [hlint, hpow_w] at hopt_lint
      exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
        (sq_nonneg _)).mp hopt_lint).trans heq
    have htrC : (crossCovMatrix π Prod.fst Prod.snd).trace =
        (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)).trace :=
      (gelbrich_eq_integral_norm_sub_sq_iff hπ hμ₀ hμ₁).mp hcost_eq
    set C := crossCovMatrix π Prod.fst Prod.snd
    obtain ⟨P, hP_norm, hC_eq⟩ := exists_contraction_sqrt_of_posSemidef_fromBlocks
      (posSemidef_fromBlocks_covMatrix_of_isCoupling hπ hμ₀ hμ₁)
    have hP_max : P ∈ Matrix.traceMaximizerSet (CFC.sqrt S₁ * CFC.sqrt S₀) := by
      rw [Matrix.mem_traceMaximizerSet_iff]
      refine ⟨hP_norm, ?_⟩
      have htr1 : ((CFC.sqrt S₁ * CFC.sqrt S₀) * P).trace = C.trace := by
        dsimp only [C]
        rw [hC_eq]
        change (CFC.sqrt S₁ * CFC.sqrt S₀ * P).trace = (CFC.sqrt S₀ * P * CFC.sqrt S₁).trace
        rw [Matrix.mul_assoc (CFC.sqrt S₁), Matrix.trace_mul_comm (CFC.sqrt S₁), Matrix.mul_assoc]
      have hbr := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm
        (CFC.sqrt S₀) (CFC.sqrt S₁)
      have hS_t (M : Matrix ι ι ℝ) : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq
      rw [hS_t S₀, hS_t S₁,
        CFC.sqrt_mul_sqrt_self S₀ hS₀.posSemidef.nonneg,
        CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg] at hbr
      rw [htr1, htrC, hbr, ← Matrix.nuclearNorm_transpose, Matrix.transpose_mul,
        hS_t S₁, hS_t S₀]
    have hWP := sqrt_mul_contraction_eq_of_mem_traceMaximizerSet hS₁ hP_max
    have hQ_unit : IsUnit (CFC.sqrt S₀) := hS₀.isStrictlyPositive.isUnit_cfcSqrt S₀
    let _ : Invertible (CFC.sqrt S₀) := hQ_unit.invertible
    have hcancel : (CFC.sqrt S₀)⁻¹ * (CFC.sqrt S₀ * P * CFC.sqrt S₁) = P * CFC.sqrt S₁ := by
      simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have hMC : M * C = S₁ := by
      calc M * C
          = (CFC.sqrt S₀)⁻¹ * (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀) * P) *
              CFC.sqrt S₁ := by
            dsimp only [M, C]
            rw [hS₀.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt, hC_eq,
              show CFC.sqrt (covMatrix μ₀) * P * CFC.sqrt (covMatrix μ₁) =
                CFC.sqrt S₀ * P * CFC.sqrt S₁ from rfl,
              Matrix.mul_assoc ((CFC.sqrt S₀)⁻¹ * _), hcancel, ← Matrix.mul_assoc,
              Matrix.mul_assoc (CFC.sqrt S₀)⁻¹]
        _ = (CFC.sqrt S₀)⁻¹ * (CFC.sqrt S₀ * CFC.sqrt S₁) * CFC.sqrt S₁ := by rw [hWP]
        _ = CFC.sqrt S₁ * CFC.sqrt S₁ := by
            rw [← Matrix.mul_assoc (CFC.sqrt S₀)⁻¹, Matrix.inv_mul_of_invertible, Matrix.one_mul]
        _ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg
    let π' := π.map (Prod.map T id)
    have hTmeas := TauCeti.Probability.measurable_affineGeometricMean S₀ S₁ m₀ m₁
    have hπ' : TauCeti.IsCoupling π' (μ₀.map T) μ₁ := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst (hTmeas.prodMap measurable_id),
          show Prod.fst ∘ Prod.map T id = T ∘ Prod.fst from rfl,
          ← Measure.map_map hTmeas measurable_fst, ← Measure.fst, hπ.fst_eq]
      · rw [Measure.snd, Measure.map_map measurable_snd (hTmeas.prodMap measurable_id),
          show Prod.snd ∘ Prod.map T id = Prod.snd from rfl, ← Measure.snd, hπ.snd_eq]
    have hμT : MemLp id 2 (μ₀.map T) := by
      rw [hT_eq]; exact memLp_id_map_affineMap hμ₀ M (m₁ - M.toEuclideanLin m₀)
    have hmT : ∫ x, x ∂(μ₀.map T) = m₁ := by
      rw [hT_eq, integral_map_affineMap (hμ₀.integrable one_le_two) M (m₁ - M.toEuclideanLin m₀)]
      exact add_sub_cancel _ _
    have hST : TauCeti.covMatrix (μ₀.map T) = S₁ := by
      rw [hT_eq, covMatrix_map_affineMap hμ₀ M (m₁ - M.toEuclideanLin m₀),
        show Mᵀ = Mᴴ from (Matrix.conjTranspose_eq_transpose_of_trivial M).symm]
      exact hS₀.mul_mul_conjTranspose_geometricMean hS₁
    have hCT : crossCovMatrix π' Prod.fst Prod.snd = S₁ := by
      change crossCovMatrix (π.map (Prod.map T id)) Prod.fst Prod.snd = S₁
      rw [hT_eq, crossCovMatrix_map_prodMap_affine_id hπ hμ₀ hμ₁ M (m₁ - M.toEuclideanLin m₀),
        hMC]
    have hzero' : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π' = 0 := by
      rw [integral_norm_sub_sq_eq_of_isCoupling hπ' hμT hμ₁, hmT, hST, hCT, sub_self, norm_zero]
      ring
    have hsub' := (hμT.comp_measurePreserving hπ'.measurePreserving_fst).sub
      (hμ₁.comp_measurePreserving hπ'.measurePreserving_snd)
    have hint' : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖z.1 - z.2‖ ^ 2) π' :=
      (memLp_two_iff_integrable_sq_norm hsub'.aestronglyMeasurable).mp hsub'
    have hae' : ∀ᵐ z ∂π', z.1 = z.2 := by
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint').mp hzero'
      filter_upwards [hae0] with z hz
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    have hae : ∀ᵐ z ∂π, T z.1 = z.2 := by
      have hmp : MeasurePreserving (Prod.map T id) π π' :=
        ⟨hTmeas.prodMap measurable_id, rfl⟩
      filter_upwards [hmp.quasiMeasurePreserving.ae hae'] with z hz
      exact hz
    calc μ₀.map T = π.fst.map T := by rw [hπ.fst_eq]
      _ = (π.map Prod.fst).map T := by rw [Measure.fst]
      _ = π.map (T ∘ Prod.fst) := Measure.map_map hTmeas measurable_fst
      _ = π.map Prod.snd := Measure.map_congr hae
      _ = μ₁ := hπ.snd_eq
  · intro hmap
    have hT_law : HasLaw T μ₁ μ₀ :=
      ⟨(TauCeti.Probability.measurable_affineGeometricMean S₀ S₁ m₀ m₁).aemeasurable, hmap⟩
    have hπ : TauCeti.IsCoupling (graphPlan T μ₀) μ₀ μ₁ := isCoupling_graphPlan hT_law
    have hcc : crossCovMatrix (graphPlan T μ₀) Prod.fst Prod.snd = S₀ * M := by
      rw [hT_eq, crossCovMatrix_graphPlan_affine hμ₀ M (m₁ - M.toEuclideanLin m₀), hM_symm]
    have hcost : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂graphPlan T μ₀ =
        TauCeti.gaussianWassersteinSq m₀ m₁ S₀ S₁ := by
      rw [integral_norm_sub_sq_eq_of_isCoupling hπ hμ₀ hμ₁, hcc, Matrix.trace_mul_comm S₀ M,
        hS₀.trace_geometricMean_ringInverse_mul, TauCeti.gaussianWassersteinSq_def]
    exact le_antisymm ((wassersteinEDist_toReal_sq_le_integral_of_isCoupling hμ₀ hμ₁ hπ).trans_eq
      hcost) (gelbrich_le_wassersteinEDist_toReal_sq hμ₀ hμ₁)

/-- **Dowson–Landau equality characterization (`pro:affine location-scale L2`)**: when
`covMatrix μ` is positive definite and `A₀` is invertible, equality in the Dowson–Landau
lower bound holds if and only if the affine Gaussian transport map sends `μ₀` to `μ₁`. -/
theorem dowsonLandau_eq_iff_map {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef)
    {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.det ≠ 0) (A₁ : Matrix ι ι ℝ) (b₀ b₁ : EuclideanSpace ℝ ι) :
    ((TauCeti.wassersteinEDist 2
        (μ.map (affineMap A₀ b₀)) (μ.map (affineMap A₁ b₁))).toReal ^ 2 =
        TauCeti.gaussianWassersteinSq
          (A₀.toEuclideanLin (∫ x, x ∂μ) + b₀) (A₁.toEuclideanLin (∫ x, x ∂μ) + b₁)
          (A₀ * TauCeti.covMatrix μ * A₀ᵀ) (A₁ * TauCeti.covMatrix μ * A₁ᵀ)) ↔
      (μ.map (affineMap A₀ b₀)).map (TauCeti.Probability.affineGeometricMean
        (A₀ * TauCeti.covMatrix μ * A₀ᵀ) (A₁ * TauCeti.covMatrix μ * A₁ᵀ)
        (A₀.toEuclideanLin (∫ x, x ∂μ) + b₀) (A₁.toEuclideanLin (∫ x, x ∂μ) + b₁)) =
        μ.map (affineMap A₁ b₁) := by
  obtain ⟨hμ₀, hμ₁, hm₀, hm₁, hS₀, hS₁⟩ := affineMap_pair_stats hμ A₀ A₁ b₀ b₁
  have hS₀_pd : (TauCeti.covMatrix (μ.map (affineMap A₀ b₀))).PosDef := by
    rw [hS₀]; exact posDef_mul_mul_transpose hS hA₀
  have h := gelbrich_eq_wassersteinEDist_toReal_sq_iff_map hμ₀ hμ₁ hS₀_pd
  rwa [hm₀, hm₁, hS₀, hS₁] at h

/-- **Singular covariance counterexample to Lemma 5.2**: for `μ = (1/2) • (δ_{e₀} + δ_{-e₀})`
on `EuclideanSpace ℝ (Fin 2)`, `A₀ = 1`, and `A₁ = !![0, -1; 1, 0]` (`det = 1`), equality
`2 = 2` holds in the Dowson–Landau bound, yet `S₀` is singular and the formal transport map
(even with an arbitrary matrix replacing `S₀^{-1/2}`) pushes `μ₀` to `δ₀ ≠ μ₁`. -/
theorem erratum_dowsonLandau_singular_eq_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let μ₀ := μ.map (affineMap A₀ 0)
    let μ₁ := μ.map (affineMap A₁ 0)
    let m₀ := ∫ x, x ∂μ₀
    let m₁ := ∫ y, y ∂μ₁
    let S₀ := TauCeti.covMatrix μ₀
    let S₁ := TauCeti.covMatrix μ₁
    IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
      A₀.det ≠ 0 ∧ A₁.det ≠ 0 ∧
      ¬ (TauCeti.covMatrix μ).PosDef ∧ ¬ S₀.PosDef ∧
      (TauCeti.wassersteinEDist 2 μ₀ μ₁).toReal ^ 2 = 2 ∧
      TauCeti.gaussianWassersteinSq m₀ m₁ S₀ S₁ = 2 ∧
      μ₀.map (TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁) = Measure.dirac 0 ∧
      μ₀.map (TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁) ≠ μ₁ ∧
      (∀ B : Matrix (Fin 2) (Fin 2) ℝ,
        B * CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀) * B = 0) := by
  intro e₀ μ A₀ A₁ μ₀ μ₁ m₀ m₁ S₀ S₁
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hmem_μ : MemLp id 2 μ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr <|
    ((integrable_dirac (a := e₀) eNorm_lt_top).smul_measure hhalf_ne).add_measure
      ((integrable_dirac (a := -e₀) eNorm_lt_top).smul_measure hhalf_ne)
  have hmean_μ : ∫ x, x ∂μ = 0 := by
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
        from rfl,
      integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne)
        ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; module
  have hcov_μ : TauCeti.covMatrix μ = Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    ext i j; rw [TauCeti.covMatrix_apply, covariance]
    have hmi (k : Fin 2) : ∫ x, x k ∂μ = 0 := by
      have hk := ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
        (hmem_μ.integrable one_le_two)).symm
      simpa only [id_eq, EuclideanSpace.coe_proj, hmean_μ, PiLp.zero_apply] using hk.symm
    simp_rw [hmi, sub_zero]
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
        from rfl,
      integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne)
        ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    fin_cases i <;> fin_cases j <;> simp [e₀]; norm_num
  have hA₀_det : A₀.det ≠ 0 := by simp [A₀]
  have hA₁_det : A₁.det ≠ 0 := by norm_num [A₁, Matrix.det_fin_two]
  have hm₀ : m₀ = 0 := by
    dsimp only [m₀, μ₀]
    rw [integral_map_affineMap (hmem_μ.integrable one_le_two) A₀ 0, hmean_μ, map_zero, add_zero]
  have hm₁ : m₁ = 0 := by
    dsimp only [m₁, μ₁]
    rw [integral_map_affineMap (hmem_μ.integrable one_le_two) A₁ 0, hmean_μ, map_zero, add_zero]
  have hS₀ : S₀ = Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    dsimp only [S₀, μ₀]
    rw [covMatrix_map_affineMap hmem_μ A₀ 0, hcov_μ]
    simp [A₀]
  have hS₁ : S₁ = Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by
    dsimp only [S₁, μ₁]
    rw [covMatrix_map_affineMap hmem_μ A₁ 0, hcov_μ]
    ext i j
    simp only [A₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num
  have hS₀_psd : S₀.PosSemidef := by
    rw [hS₀]; exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₀_sq : S₀ ^ 2 = S₀ := by
    rw [sq, hS₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hsqrt_S₀ : CFC.sqrt S₀ = S₀ := by
    conv_lhs => rw [← hS₀_sq]
    exact CFC.sqrt_sq S₀ (Matrix.nonneg_iff_posSemidef.2 hS₀_psd)
  have hsand : CFC.sqrt S₀ * S₁ * CFC.sqrt S₀ = 0 := by
    rw [hsqrt_S₀, hS₀, hS₁]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hsqrt_sand : CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀) = 0 := by
    rw [hsand, CFC.sqrt_zero]
  have hbw : TauCeti.gaussianWassersteinSq m₀ m₁ S₀ S₁ = 2 := by
    rw [hm₀, hm₁, TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_add, hsqrt_sand, Matrix.trace_zero, mul_zero, sub_zero, hS₀, hS₁,
      Matrix.trace_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hμ₀_eq : μ₀ = μ := by
    have hid : affineMap A₀ (0 : EuclideanSpace ℝ (Fin 2)) = id := funext fun x ↦ by
      ext i; simp [A₀, affineMap_apply]
    dsimp only [μ₀]; rw [hid, Measure.map_id]
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hAe₀ : affineMap A₁ 0 e₀ = e₁ := by
    ext i; fin_cases i <;> simp [A₁, e₀, e₁, affineMap_apply, Matrix.toLpLin_apply]
  have hAne₀ : affineMap A₁ 0 (-e₀) = -e₁ := by
    ext i; fin_cases i <;> simp [A₁, e₀, e₁, affineMap_apply, Matrix.toLpLin_apply]
  have hμ₁_eq : μ₁ = (1 / 2 : ℝ≥0∞) • Measure.dirac e₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₁) := by
    have hm := measurable_affineMap A₁ (0 : EuclideanSpace ℝ (Fin 2))
    dsimp only [μ₁, μ]
    rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, Measure.map_dirac, Measure.map_dirac, hAe₀, hAne₀]
  have hμ₀_prob : IsProbabilityMeasure μ₀ := hμ₀_eq ▸ hprob_μ
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_affineMap A₁ 0).aemeasurable).2 hprob_μ
  have hw_eq : (TauCeti.wassersteinEDist 2 μ₀ μ₁).toReal ^ 2 = 2 := by
    have hge := dowsonLandau_le_wassersteinDist_sq hmem_μ A₀ A₁ 0 0
    have hm₀' : A₀.toEuclideanLin (∫ x, x ∂μ) + 0 = m₀ :=
      (integral_map_affineMap (hmem_μ.integrable one_le_two) A₀ 0).symm
    have hm₁' : A₁.toEuclideanLin (∫ x, x ∂μ) + 0 = m₁ :=
      (integral_map_affineMap (hmem_μ.integrable one_le_two) A₁ 0).symm
    have hS₀' : A₀ * TauCeti.covMatrix μ * A₀ᵀ = S₀ :=
      (covMatrix_map_affineMap hmem_μ A₀ 0).symm
    have hS₁' : A₁ * TauCeti.covMatrix μ * A₁ᵀ = S₁ :=
      (covMatrix_map_affineMap hmem_μ A₁ 0).symm
    rw [hm₀', hm₁', hS₀', hS₁'] at hge
    have hlow : 2 ≤ (TauCeti.wassersteinEDist 2 μ₀ μ₁).toReal ^ 2 := by
      have h1 : TauCeti.gaussianWassersteinSq m₀ m₁ S₀ S₁ = 2 := hbw
      linarith
    have hπ : TauCeti.IsCoupling (μ₀.prod μ₁) μ₀ μ₁ := TauCeti.isCoupling_prod μ₀ μ₁
    have hdist_pt (x y : EuclideanSpace ℝ (Fin 2)) (hx : x = e₀ ∨ x = -e₀)
        (hy : y = e₁ ∨ y = -e₁) : ‖x - y‖ ^ 2 = 2 := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [e₀, e₁]; norm_num
    have hint_prod : ∫ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖z.1 - z.2‖ ^ 2 ∂(μ₀.prod μ₁) = 2 := by
      have hμ₀_mem := memLp_id_map_affineMap hmem_μ A₀ 0
      have hμ₁_mem := memLp_id_map_affineMap hmem_μ A₁ 0
      have hsub := (hμ₀_mem.comp_measurePreserving hπ.measurePreserving_fst).sub
        (hμ₁_mem.comp_measurePreserving hπ.measurePreserving_snd)
      have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖z.1 - z.2‖ ^ 2) (μ₀.prod μ₁) :=
        (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
      rw [integral_prod _ hint]
      have hinner (x : EuclideanSpace ℝ (Fin 2)) (hx : x = e₀ ∨ x = -e₀) :
          ∫ y, ‖x - y‖ ^ 2 ∂μ₁ = 2 := by
        rw [hμ₁_eq, integral_add_measure
            ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne)
            ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
          hdist_pt x e₁ hx (Or.inl rfl), hdist_pt x (-e₁) hx (Or.inr rfl)]
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
        norm_num
      rw [hμ₀_eq, integral_add_measure
          ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne)
          ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        hinner e₀ (Or.inl rfl), hinner (-e₀) (Or.inr rfl)]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
      norm_num
    have hup := (wassersteinEDist_toReal_sq_le_integral_of_isCoupling
      (memLp_id_map_affineMap hmem_μ A₀ 0) (memLp_id_map_affineMap hmem_μ A₁ 0) hπ).trans_eq
      hint_prod
    exact le_antisymm hup hlow
  have hgm_zero : TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁ = fun _ ↦ 0 := by
    funext x
    have hnu : ¬ IsUnit S₀ := by
      rw [Matrix.isUnit_iff_isUnit_det, hS₀, Matrix.det_diagonal, Fin.prod_univ_two]
      simp
    rw [TauCeti.Probability.affineGeometricMean_sub, Ring.inverse_non_unit _ hnu,
      TauCeti.zero_geometricMean, map_zero, LinearMap.zero_apply, zero_add, hm₁]
  have hmap_dirac : μ₀.map (TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁) =
      Measure.dirac 0 := by
    rw [hgm_zero, Measure.map_const, measure_univ, one_smul]
  have hne_dirac : Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) ≠ μ₁ := by
    intro heq
    have h0 : Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) {0} = 1 := by simp
    have h1 : μ₁ {0} = 0 := by
      have he1 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₁ := fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [e₁] at this
      have hne1 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ -e₁ := fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [e₁] at this
      rw [hμ₁_eq]
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), he1, hne1]
    rw [heq, h1] at h0
    norm_num at h0
  refine ⟨hprob_μ, hmem_μ, hA₀_det, hA₁_det,
    fun h ↦ by have := h.det_pos; simp [hcov_μ, Matrix.det_diagonal, Fin.prod_univ_two] at this,
    fun h ↦ by have := h.det_pos; simp [hS₀, Matrix.det_diagonal, Fin.prod_univ_two] at this,
    hw_eq, hbw, hmap_dirac, by rw [hmap_dirac]; exact hne_dirac,
    fun B ↦ by rw [hsqrt_sand, Matrix.mul_zero, Matrix.zero_mul]⟩

end DowsonLandau

/-! ### 2. Remark 5.3 Tightness and Counterexample to Spherical-Invariance Converse -/

section Remark53

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Remark 5.3 (tightness when `A₀ᵀ * A₁` is PSD)**: for any `μ ∈ P₂(ℝⁿ)` and matrices
`A₀, A₁` with `(A₀ᵀ * A₁).PosSemidef` (equivalently `A₀ᵀ * A₁ = A₁ᵀ * A₀` and PSD), the
Dowson–Landau lower bound is attained. -/
theorem dowsonLandau_eq_of_transpose_mul_posSemidef {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {A₀ A₁ : Matrix ι ι ℝ}
    (hA : (A₀ᵀ * A₁).PosSemidef) (b₀ b₁ : EuclideanSpace ℝ ι) :
    let μ₀ := μ.map (affineMap A₀ b₀)
    let μ₁ := μ.map (affineMap A₁ b₁)
    let m₀ := A₀.toEuclideanLin (∫ x, x ∂μ) + b₀
    let m₁ := A₁.toEuclideanLin (∫ x, x ∂μ) + b₁
    let S₀ := A₀ * TauCeti.covMatrix μ * A₀ᵀ
    let S₁ := A₁ * TauCeti.covMatrix μ * A₁ᵀ
    (TauCeti.wassersteinEDist 2 μ₀ μ₁).toReal ^ 2 =
      TauCeti.gaussianWassersteinSq m₀ m₁ S₀ S₁ := by
  intro μ₀ μ₁ m₀ m₁ S₀ S₁
  obtain ⟨hμ₀, hμ₁, hm₀, hm₁, hS₀, hS₁⟩ := affineMap_pair_stats hμ A₀ A₁ b₀ b₁
  let S := TauCeti.covMatrix μ
  have hS : S.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ
  have hS_symm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun x ↦ (affineMap A₀ b₀ x, affineMap A₁ b₁ x)
  have hg : Measurable g := (measurable_affineMap A₀ b₀).prodMk (measurable_affineMap A₁ b₁)
  let π := μ.map g
  have hπ : TauCeti.IsCoupling π μ₀ μ₁ := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hg]; rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hg]; rfl
  have hC : crossCovMatrix π Prod.fst Prod.snd = A₀ * S * A₁ᵀ := by
    ext i j
    rw [crossCovMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hg.aemeasurable]
    have hfun (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (r : ι) :
        (fun x : EuclideanSpace ℝ ι ↦ (affineMap A b x) r) =
          fun x ↦ (∑ k, A r k * x k) + b r := funext fun x ↦ by
      simp [affineMap_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hcomp (A : Matrix ι ι ℝ) (r k : ι) :
        MemLp (fun x : EuclideanSpace ℝ ι ↦ A r k * x k) 2 μ :=
      (memLp_coord hμ k).const_mul (A r k)
    have hsum (A : Matrix ι ι ℝ) (r : ι) :
        MemLp (fun x : EuclideanSpace ℝ ι ↦ ∑ k, A r k * x k) 2 μ :=
      memLp_finsetSum Finset.univ fun k _ ↦ hcomp A r k
    change cov[fun x ↦ (affineMap A₀ b₀ x) i, fun x ↦ (affineMap A₁ b₁ x) j; μ] = _
    rw [hfun A₀ b₀ i, hfun A₁ b₁ j,
      covariance_add_const_left ((hsum A₀ i).integrable one_le_two) (b₀ i),
      covariance_add_const_right ((hsum A₁ j).integrable one_le_two) (b₁ j),
      covariance_fun_sum_left (fun k ↦ hcomp A₀ i k) (hsum A₁ j)]
    simp_rw [covariance_fun_sum_right (fun l ↦ hcomp A₁ j l) (hcomp A₀ i _),
      covariance_const_mul_left, covariance_const_mul_right, ← TauCeti.covMatrix_apply]
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, S]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have htr_eq : (crossCovMatrix π Prod.fst Prod.snd).trace =
      (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)).trace := by
    let L := A₀ * CFC.sqrt S
    let M := A₁ * CFC.sqrt S
    have hL : L * Lᵀ = S₀ := by
      calc L * Lᵀ = A₀ * (CFC.sqrt S * (CFC.sqrt S)ᵀ) * A₀ᵀ := by
            simp only [L, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = A₀ * S * A₀ᵀ := by
            rw [hS_symm, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    have hM : M * Mᵀ = S₁ := by
      calc M * Mᵀ = A₁ * (CFC.sqrt S * (CFC.sqrt S)ᵀ) * A₁ᵀ := by
            simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = A₁ * S * A₁ᵀ := by
            rw [hS_symm, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    have hLM_psd : (Lᵀ * M).PosSemidef := by
      have hrew : Lᵀ * M = CFC.sqrt S * (A₀ᵀ * A₁) * (CFC.sqrt S)ᴴ := by
        simp only [L, M, Matrix.transpose_mul, hS_symm,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
      rw [hrew]
      exact hA.mul_mul_conjTranspose_same (CFC.sqrt S)
    have hbr := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm L M
    rw [hL, hM, Matrix.nuclearNorm_of_posSemidef hLM_psd] at hbr
    have hS_t : Sᵀ = S := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (TauCeti.isHermitian_covMatrix μ).eq
    have htr_LM : (Lᵀ * M).trace = (A₀ * S * A₁ᵀ).trace := by
      calc (Lᵀ * M).trace
          = (CFC.sqrt S * (A₀ᵀ * A₁) * CFC.sqrt S).trace := by
            simp only [L, M, Matrix.transpose_mul, hS_symm, Matrix.mul_assoc]
        _ = (CFC.sqrt S * CFC.sqrt S * (A₀ᵀ * A₁)).trace :=
            Matrix.trace_mul_cycle (CFC.sqrt S) (A₀ᵀ * A₁) (CFC.sqrt S)
        _ = (S * (A₀ᵀ * A₁)).trace := by rw [CFC.sqrt_mul_sqrt_self S hS.nonneg]
        _ = (A₀ᵀ * A₁ * S).trace := Matrix.trace_mul_comm S _
        _ = (A₁ * S * A₀ᵀ).trace := by
            rw [Matrix.mul_assoc A₀ᵀ, Matrix.trace_mul_comm]
        _ = ((A₁ * S * A₀ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (A₀ * S * A₁ᵀ).trace := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS_t,
              Matrix.mul_assoc]
    rw [hC, ← htr_LM, hbr]
  have hcost : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = TauCeti.gaussianWassersteinSq m₀ m₁ S₀ S₁ := by
    rw [integral_norm_sub_sq_eq_of_isCoupling hπ hμ₀ hμ₁, hm₀, hm₁, hS₀, hS₁, htr_eq,
      TauCeti.gaussianWassersteinSq_def]
  exact le_antisymm
    ((wassersteinEDist_toReal_sq_le_integral_of_isCoupling hμ₀ hμ₁ hπ).trans_eq hcost)
    (dowsonLandau_le_wassersteinDist_sq hμ A₀ A₁ b₀ b₁)

/-- **Remark 5.3 (diagonal specialization)**: the Dowson–Landau lower bound is tight for
all nonnegative diagonal scalings `diagonal d₀, diagonal d₁`. -/
theorem dowsonLandau_eq_of_diagonal {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {d₀ d₁ : ι → ℝ} (hd₀ : ∀ i, 0 ≤ d₀ i)
    (hd₁ : ∀ i, 0 ≤ d₁ i) (b₀ b₁ : EuclideanSpace ℝ ι) :
    let A₀ := Matrix.diagonal d₀
    let A₁ := Matrix.diagonal d₁
    let μ₀ := μ.map (affineMap A₀ b₀)
    let μ₁ := μ.map (affineMap A₁ b₁)
    let m₀ := A₀.toEuclideanLin (∫ x, x ∂μ) + b₀
    let m₁ := A₁.toEuclideanLin (∫ x, x ∂μ) + b₁
    let S₀ := A₀ * TauCeti.covMatrix μ * A₀ᵀ
    let S₁ := A₁ * TauCeti.covMatrix μ * A₁ᵀ
    (TauCeti.wassersteinEDist 2 μ₀ μ₁).toReal ^ 2 =
      TauCeti.gaussianWassersteinSq m₀ m₁ S₀ S₁ := by
  refine dowsonLandau_eq_of_transpose_mul_posSemidef hμ ?_ b₀ b₁
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  exact Matrix.PosSemidef.diagonal fun i ↦ mul_nonneg (hd₀ i) (hd₁ i)

/-- **Covariance of an orthogonally invariant law**: if a finite-second-moment measure `ν` on
`EuclideanSpace ℝ ι` is invariant under all linear isometries (`O(n)`), then its covariance matrix
is a scalar multiple of the identity (`TauCeti.covarianceBilin_eq_smul_innerSL`). -/
theorem covMatrix_eq_smul_one_of_isometryInvariant {ν : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure ν] (hν_mem : MemLp id 2 ν)
    (hν : ∀ f : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι, ν.map f = ν) :
    TauCeti.covMatrix ν = ((∫ x, ‖x‖ ^ 2 ∂ν) / Fintype.card ι) • (1 : Matrix ι ι ℝ) := by
  ext i j
  have hcov := TauCeti.covarianceBilin_eq_covMatrix ν hν_mem
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hsmul := congrArg (fun B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ ↦
    B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
    (TauCeti.covarianceBilin_eq_smul_innerSL hν)
  have hinner : ⟪EuclideanSpace.single i (1 : ℝ),
      (TauCeti.covMatrix ν).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      TauCeti.covMatrix ν i j := by
    simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply, Matrix.toLpLin_apply]
  have hbasis : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      (1 : Matrix ι ι ℝ) i j := by
    simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply, eq_comm]
  rw [hcov, hinner, smul_apply, smul_apply, innerSL_apply_apply, hbasis,
    finrank_euclideanSpace] at hsmul
  simpa only [Matrix.smul_apply, smul_eq_mul] using hsmul

/-- **Counterexample to the literal spherical-invariance converse in Remark 5.3**: the anisotropic
Gaussian `μ = N(0, diag(4, 1))` on `EuclideanSpace ℝ (Fin 2)` satisfies exact tightness of the
Dowson–Landau lower bound for every pair of positive-definite matrices `A₀, A₁` (and arbitrary
shifts), yet `μ` is not a shift of any `O(2)`-invariant distribution. -/
theorem erratum_remark53_elliptical_not_spherical :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 (Matrix.diagonal (![4, 1] : Fin 2 → ℝ))
    IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
      (∀ A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ, A₀.PosDef → A₁.PosDef →
        ∀ b₀ b₁ : EuclideanSpace ℝ (Fin 2),
          let μ₀ := μ.map (affineMap A₀ b₀)
          let μ₁ := μ.map (affineMap A₁ b₁)
          (TauCeti.wassersteinEDist 2 μ₀ μ₁).toReal ^ 2 =
            TauCeti.gaussianWassersteinSq (∫ x, x ∂μ₀) (∫ y, y ∂μ₁)
              (TauCeti.covMatrix μ₀) (TauCeti.covMatrix μ₁)) ∧
      ¬ ∃ (c : EuclideanSpace ℝ (Fin 2)) (ν : Measure (EuclideanSpace ℝ (Fin 2))),
          (∀ f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ν.map f = ν) ∧
          μ = ν.map (fun x ↦ x + c) := by
  intro μ
  have hS_psd : (Matrix.diagonal (![4, 1] : Fin 2 → ℝ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hmem : MemLp id 2 μ := IsGaussian.memLp_two_id
  refine ⟨hprob, hmem, fun A₀ A₁ _ _ b₀ b₁ ↦ ?_, ?_⟩
  · intro μ₀ μ₁
    have hmap (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
        μ.map (affineMap A b) = multivariateGaussian b
          (A * Matrix.diagonal (![4, 1] : Fin 2 → ℝ) * Aᵀ) := by
      have h := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) hS_psd A b
      simpa only [map_zero, zero_add, affineMap_def] using h
    have hS_img (A : Matrix (Fin 2) (Fin 2) ℝ) :
        (A * Matrix.diagonal (![4, 1] : Fin 2 → ℝ) * Aᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_psd.mul_mul_conjTranspose_same A
    have hμ₀_eq : μ₀ = multivariateGaussian b₀ (A₀ * Matrix.diagonal ![4, 1] * A₀ᵀ) := hmap A₀ b₀
    have hμ₁_eq : μ₁ = multivariateGaussian b₁ (A₁ * Matrix.diagonal ![4, 1] * A₁ᵀ) := hmap A₁ b₁
    rw [hμ₀_eq, hμ₁_eq, integral_id_multivariateGaussian, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian _ (hS_img A₀),
      TauCeti.Probability.covMatrix_multivariateGaussian _ (hS_img A₁)]
    exact wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
      (hS_img A₀) (hS_img A₁) b₀ b₁
  · rintro ⟨c, ν, hν_iso, hμ_eq⟩
    have hshift (s : EuclideanSpace ℝ (Fin 2)) :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + s) = affineMap 1 s := funext fun x ↦ by
      simp [affineMap_apply]
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      have h1 : μ Set.univ = 1 := measure_univ
      rw [hμ_eq, hshift c, Measure.map_apply (measurable_affineMap 1 c) MeasurableSet.univ,
        Set.preimage_univ] at h1
      exact h1⟩
    have hν_eq : ν = μ.map (affineMap 1 (-c)) := by
      rw [hμ_eq, hshift c, Measure.map_map (measurable_affineMap 1 (-c)) (measurable_affineMap 1 c)]
      have hcomp : (affineMap (1 : Matrix (Fin 2) (Fin 2) ℝ) (-c) ∘ affineMap 1 c) = id :=
        funext fun x ↦ by simp [affineMap_apply]
      rw [hcomp, Measure.map_id]
    have hν_mem : MemLp id 2 ν := by
      rw [hν_eq]; exact memLp_id_map_affineMap hmem 1 (-c)
    have hcov_shift : TauCeti.covMatrix μ = TauCeti.covMatrix ν := by
      rw [hμ_eq, hshift c, covMatrix_map_affineMap hν_mem 1 c]
      simp
    have hcov_ν := covMatrix_eq_smul_one_of_isometryInvariant hν_mem hν_iso
    have hcov_μ : TauCeti.covMatrix μ = Matrix.diagonal (![4, 1] : Fin 2 → ℝ) :=
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_psd
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0)
      (hcov_μ.symm.trans (hcov_shift.trans hcov_ν))
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1)
      (hcov_μ.symm.trans (hcov_shift.trans hcov_ν))
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
    linarith

end Remark53

end Papers.arxiv_2606_26482

end
