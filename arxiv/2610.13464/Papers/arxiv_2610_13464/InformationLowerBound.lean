module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Sheelo, Tal Golan, Ari Pakman,
   "Gaussian BROJA Partial Information Decomposition in Closed Form", arXiv:2610.13464 (v1),
   https://arxiv.org/abs/2610.13464. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2610_13464.BrojaDefinitions
public import Papers.arxiv_2610_13464.PosteriorError
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Gaussian Mutual-Information Lower Bound and Exact Joint Gaussian Mutual Information

This module formalizes the information-theoretic Gaussian bounds from Appendix A and Appendix B.1
of `arXiv:2610.13464v1`:

1. **Singular posterior-error covariance implies infinite KL divergence and mutual information**:
   `klDiv_multivariateGaussian_eq_top_of_not_posDef` and
   `mutualInfoBase_eq_top_of_not_posDef_avgPostCov`.
2. **Log-determinant tangent inequality and Lemma 2 (`lem:info-lower-bound`)**:
   `log_det_sub_log_det_le_trace_inv_mul_sub` and
   `mutualInfoBase_ge_of_hasLaw_multivariateGaussian`.
3. **Exact jointly Gaussian posterior covariance and mutual information (`eq:gaussian-mi`)**:
   `avgPostCov_and_mutualInfoBase_of_joint_multivariateGaussian`.

## Main declarations

* `klDiv_multivariateGaussian_eq_top_of_not_posDef`,
  `mutualInfoBase_eq_top_of_not_posDef_avgPostCov`.
* `log_det_sub_log_det_le_trace_inv_mul_sub`,
  `mutualInfoBase_ge_of_hasLaw_multivariateGaussian` (Lemma 2, `lem:info-lower-bound`).
* `avgPostCov_and_mutualInfoBase_of_joint_multivariateGaussian` (`eq:gaussian-mi`).

## Source correspondence

Formalizes Appendix A (`eq:gaussian-mi`), Appendix B.1 (Lemma 2 `lem:info-lower-bound` and
Equation `eq:posterior-error-information-bound`), and the singular-error infinite-information step
used in Appendix C.1 (`supp:proof-broja-lower-bound`) of Ohad Sheelo, Tal Golan, and Ari Pakman,
"Gaussian BROJA Partial Information Decomposition in Closed Form" (`arXiv:2610.13464v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2610_13464

section InformationLowerBound

/-- If a square-integrable probability measure `Q` on `EuclideanSpace ℝ ιM` has a singular
covariance matrix (`¬ (TauCeti.covMatrix Q).PosDef`), then `Q` is not absolutely continuous with
respect to any nondegenerate multivariate Gaussian measure, so `klDiv Q (N(μ_M, S_M)) = ⊤`. -/
theorem klDiv_multivariateGaussian_eq_top_of_not_posDef {ιM : Type*} [Fintype ιM] [DecidableEq ιM]
    {Q : Measure (EuclideanSpace ℝ ιM)} [IsProbabilityMeasure Q]
    (hQ : MemLp id 2 Q) (hnot : ¬ (TauCeti.covMatrix Q).PosDef)
    (μ_M : EuclideanSpace ℝ ιM) {S_M : Matrix ιM ιM ℝ} (hS : S_M.PosDef) :
    klDiv Q (multivariateGaussian μ_M S_M) = ⊤ := by
  refine klDiv_of_not_ac fun hac ↦ ?_
  have hpsd : (TauCeti.covMatrix Q).PosSemidef := TauCeti.posSemidef_covMatrix Q hQ
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hnot
  push Not at hnot
  obtain ⟨x, hx0, hxle⟩ := hnot (TauCeti.isHermitian_covMatrix Q)
  let v : EuclideanSpace ℝ ιM := WithLp.toLp 2 x
  have hv0 : v ≠ 0 :=
    fun hv ↦ hx0 (by ext i; simpa [v] using congr_fun (congrArg WithLp.ofLp hv) i)
  have hquad_eq : ⟪v, (TauCeti.covMatrix Q).toEuclideanLin v⟫ =
      star x ⬝ᵥ (TauCeti.covMatrix Q *ᵥ x) := by
    simp only [v, PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply,
      conj_trivial, star_trivial, dotProduct, mul_comm]
  have hv_eq : ⟪v, (TauCeti.covMatrix Q).toEuclideanLin v⟫ = 0 :=
    le_antisymm (hquad_eq ▸ hxle) (hquad_eq ▸ hpsd.dotProduct_mulVec_nonneg x)
  let m : EuclideanSpace ℝ ιM := ∫ y, y ∂Q
  have h_int_sq : ∫ y, ⟪v, y - m⟫ ^ 2 ∂Q = 0 := by
    rw [← hv_eq, ← TauCeti.covarianceBilin_eq_covMatrix Q hQ v v, covarianceBilin_apply hQ v v]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [id_eq]; ring
  have hint_sq : Integrable (fun y ↦ ⟪v, y - m⟫ ^ 2) Q :=
    ((innerSL ℝ v).comp_memLp' (hQ.sub (memLp_const m))).integrable_sq
  have hae_zero : ∀ᵐ y ∂Q, ⟪v, y - m⟫ = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun y ↦ sq_nonneg ⟪v, y - m⟫) hint_sq).1 h_int_sq] with y hy
    exact sq_eq_zero_iff.mp hy
  let K : Submodule ℝ (EuclideanSpace ℝ ιM) :=
    LinearMap.ker (innerSL ℝ v : EuclideanSpace ℝ ιM →ₗ[ℝ] ℝ)
  let H : AffineSubspace ℝ (EuclideanSpace ℝ ιM) := AffineSubspace.mk' m K
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hmem : m + v ∈ H := htop ▸ AffineSubspace.mem_top ℝ _ _
    simp only [H, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left] at hmem
    have hvv : ⟪v, v⟫ = 0 := hmem
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hvv
    exact hv0 hvv
  have hgauss_H : multivariateGaussian μ_M S_M (H : Set (EuclideanSpace ℝ ιM)) = 0 :=
    (InformationTheory.multivariateGaussian_absolutelyContinuous_volume μ_M hS)
      (Measure.addHaar_affineSubspace volume H hH_ne_top)
  have hQ_H : Q (H : Set (EuclideanSpace ℝ ιM)) = 1 := by
    have hcompl : Q (H : Set (EuclideanSpace ℝ ιM))ᶜ = 0 := by
      rw [Set.compl_def, ← ae_iff]
      filter_upwards [hae_zero] with y hy
      dsimp only [H]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
      exact hy
    have hadd := measure_add_measure_compl H.isClosed_of_finiteDimensional.measurableSet (μ := Q)
    rwa [hcompl, add_zero, measure_univ] at hadd
  exact one_ne_zero (hQ_H ▸ hac hgauss_H)

/-- If `M ~ N(μ_M, S_M)` with `S_M ≻ 0` and the average posterior-error covariance
`avgPostCov M Z P` is singular (`¬ (avgPostCov M Z P).PosDef`), then `I_b(M; Z) = ⊤` for every
base `b > 1`. -/
theorem mutualInfoBase_eq_top_of_not_posDef_avgPostCov
    {b : ℝ} (hb : 1 < b) {Ω αZ ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace αZ]
    [Fintype ιM] [DecidableEq ιM]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} {μ_M : EuclideanSpace ℝ ιM} {S_M : Matrix ιM ιM ℝ}
    (hM : HasLaw M (multivariateGaussian μ_M S_M) P) (hS : S_M.PosDef)
    {Z : Ω → αZ} (hZ : Measurable Z) (hnot : ¬ (avgPostCov M Z P).PosDef) :
    mutualInfoBase b M Z P = ⊤ := by
  have hM_mem : MemLp M 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM.aemeasurable).1
      (hM.map_eq ▸ IsGaussian.memLp_two_id)
  have hpsd : (avgPostCov M Z P).PosSemidef := posSemidef_avgPostCov hM_mem Z
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hnot
  push Not at hnot
  obtain ⟨v, hv0, hvle⟩ := hnot (isHermitian_avgPostCov M Z P)
  have hv_zero : v ⬝ᵥ (avgPostCov M Z P *ᵥ v) = 0 := by
    have hv_nonneg := hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial] at hvle hv_nonneg
    exact le_antisymm hvle hv_nonneg
  let ρ := P.map (fun ω ↦ (Z ω, M ω))
  have hprob_fst : IsProbabilityMeasure ρ.fst := by
    rw [Measure.fst_map_prodMk₀ hZ.aemeasurable hM.aemeasurable]
    exact ⟨by rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsnd : ρ.snd = multivariateGaussian μ_M S_M :=
    (Measure.snd_map_prodMk₀ hZ.aemeasurable hM.aemeasurable).trans hM.map_eq
  let qf : αZ → ℝ := fun a ↦ v ⬝ᵥ (TauCeti.covMatrix (ρ.condKernel a) *ᵥ v)
  have hqf_eq : ∀ a, qf a = ∑ i, ∑ j, v i * TauCeti.covMatrix (ρ.condKernel a) i j * v j :=
    fun a ↦ by
      simp only [qf, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have hqf_int : Integrable qf ρ.fst := by
    rw [funext hqf_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((integrable_covMatrix_condKernel hM_mem hZ i j).const_mul (v i)).mul_const (v j)
  have hqf_integral : ∫ a, qf a ∂ρ.fst = 0 := by
    rw [← hv_zero, funext hqf_eq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((integrable_covMatrix_condKernel hM_mem hZ i j).const_mul (v i)).mul_const (v j)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦
      ((integrable_covMatrix_condKernel hM_mem hZ i j).const_mul (v i)).mul_const (v j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_const_mul,
      ← avgPostCov_eq_integral_covMatrix_condKernel hM_mem hZ i j]
    ring
  have hqf_nonneg : ∀ᵐ a ∂ρ.fst, 0 ≤ qf a := by
    filter_upwards [ae_memLp_two_condKernel hM_mem hZ] with a ha_mem
    have hprob : IsProbabilityMeasure (ρ.condKernel a) := inferInstance
    simpa [qf, star_trivial] using
      (TauCeti.posSemidef_covMatrix (ρ.condKernel a) ha_mem).dotProduct_mulVec_nonneg v
  have hae_zero : ∀ᵐ a ∂ρ.fst, qf a = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hqf_nonneg hqf_int).1 hqf_integral
  have hae_top : ∀ᵐ a ∂ρ.fst,
      klDiv (ρ.condKernel a) (multivariateGaussian μ_M S_M) = ⊤ := by
    filter_upwards [ae_memLp_two_condKernel hM_mem hZ, hae_zero] with a ha_mem ha0
    have hprob : IsProbabilityMeasure (ρ.condKernel a) := inferInstance
    refine klDiv_multivariateGaussian_eq_top_of_not_posDef ha_mem (fun hpd ↦ ?_) μ_M hS
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv0
    rw [star_trivial] at hpos
    exact hpos.ne' ha0
  have hmi_top : InformationTheory.mutualInfoRV M Z P = ⊤ := by
    rw [InformationTheory.mutualInfoRV_comm hM.aemeasurable hZ.aemeasurable,
      InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
    change klDiv ρ (ρ.fst.prod ρ.snd) = ⊤
    have h1 : ρ = ρ.fst ⊗ₘ ρ.condKernel := (ρ.disintegrate ρ.condKernel).symm
    have h2 : ρ.fst.prod ρ.snd = ρ.fst ⊗ₘ Kernel.const αZ (multivariateGaussian μ_M S_M) := by
      rw [hsnd, Measure.compProd_const]
    rw [congr_arg₂ klDiv h1 h2, TauCeti.klDiv_compProd_right (μ := ρ.fst) (κ := ρ.condKernel)
      (η := Kernel.const αZ (multivariateGaussian μ_M S_M))]
    simp_rw [Kernel.const_apply]
    rw [lintegral_congr_ae hae_top, lintegral_const, measure_univ, mul_one]
  rw [mutualInfoBase_def, hmi_top, EReal.coe_ennreal_top]
  exact EReal.coe_mul_top_of_pos (inv_pos.mpr (Real.log_pos hb))

/-- **Log-determinant tangent inequality**: for positive-definite real matrices `A` and `B`,
`log (det A) - log (det B) ≤ tr(B⁻¹ A) - d`. -/
theorem log_det_sub_log_det_le_trace_inv_mul_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log A.det - Real.log B.det ≤ (B⁻¹ * A).trace - (Fintype.card ι : ℝ) := by
  let R : Matrix ι ι ℝ := CFC.sqrt B⁻¹
  have hBinv : B⁻¹.PosDef := hB.inv
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B⁻¹)).isHermitian
  have hRR : R * R = B⁻¹ := CFC.sqrt_mul_sqrt_self B⁻¹ hBinv.posSemidef.nonneg
  have hR_det : R.det ≠ 0 := fun h0 ↦
    lt_irrefl 0 (by simpa [← hRR, Matrix.det_mul, h0] using hBinv.det_pos)
  have hR_unit : IsUnit R :=
    (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hR_det)
  let C : Matrix ι ι ℝ := R * A * R
  have hC : C.PosDef := by
    have hC_eq : C = star R * A * R := by rw [Matrix.star_eq_conjTranspose, hR_herm.eq]
    exact hC_eq ▸ (Matrix.IsUnit.posDef_star_left_conjugate_iff hR_unit).2 hA
  have hC_det : C.det = A.det / B.det := by
    calc C.det = (R * R).det * A.det := by simp [C, Matrix.det_mul]; ring
      _ = A.det / B.det := by
        rw [hRR, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_mul_eq_div]
  have hC_trace : C.trace = (B⁻¹ * A).trace := by
    calc C.trace = (R * (R * A)).trace := by dsimp only [C]; rw [Matrix.trace_mul_comm]
      _ = (B⁻¹ * A).trace := by rw [← Matrix.mul_assoc, hRR]
  let μ := hC.isHermitian.eigenvalues
  have hdet_prod : C.det = ∏ i, μ i := by simpa [μ] using hC.isHermitian.det_eq_prod_eigenvalues
  have htrace_sum : C.trace = ∑ i, μ i := by
    simpa [μ] using hC.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
  rw [← Real.log_div hA.det_pos.ne' hB.det_pos.ne', ← hC_det, hdet_prod,
    Real.log_prod (s := Finset.univ) (f := μ) fun i _ ↦ (hC.eigenvalues_pos i).ne',
    ← hC_trace, htrace_sum]
  calc ∑ i, Real.log (μ i)
      ≤ ∑ i, (μ i - 1) :=
        Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hC.eigenvalues_pos i)
    _ = (∑ i, μ i) - (Fintype.card ι : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **Information lower bound from posterior-error covariance (`lem:info-lower-bound`)**:
if `M ~ N(μ_M, S_M)` with `S_M ≻ 0` and `avgPostCov M Z P ≻ 0`, then
`I_b(M; Z) ≥ (1/2) log_b (det S_M / det Γ̄_Z)` (`eq:posterior-error-information-bound`). -/
theorem mutualInfoBase_ge_of_hasLaw_multivariateGaussian
    {b : ℝ} (hb : 1 < b) {Ω αZ ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace αZ]
    [Fintype ιM] [DecidableEq ιM]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} {μ_M : EuclideanSpace ℝ ιM} {S_M : Matrix ιM ιM ℝ}
    (hM : HasLaw M (multivariateGaussian μ_M S_M) P) (hS : S_M.PosDef)
    {Z : Ω → αZ} (hZ : Measurable Z) (hΓ : (avgPostCov M Z P).PosDef) :
    (((2 : ℝ)⁻¹ * Real.logb b (S_M.det / (avgPostCov M Z P).det) : ℝ) : EReal) ≤
      mutualInfoBase b M Z P := by
  let Γ_bar := avgPostCov M Z P
  let c : ℝ := 2⁻¹ * Real.log (S_M.det / Γ_bar.det)
  have hlogb_eq : (2 : ℝ)⁻¹ * Real.logb b (S_M.det / Γ_bar.det) = (Real.log b)⁻¹ * c := by
    rw [Real.logb]; ring
  rw [hlogb_eq, EReal.coe_mul, mutualInfoBase_def]
  refine mul_le_mul_of_nonneg_left ?_
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.log_pos hb).le))
  by_cases hc : c ≤ 0
  · exact (EReal.coe_nonpos.mpr hc).trans (EReal.coe_ennreal_nonneg _)
  push Not at hc
  rw [← max_eq_left hc.le, ← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hM_mem : MemLp M 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM.aemeasurable).1
      (hM.map_eq ▸ IsGaussian.memLp_two_id)
  have hM_mean : ∫ ω, M ω ∂P = μ_M :=
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hM
  have hM_cov : TauCeti.covMatrix (P.map M) = S_M :=
    hM.map_eq ▸ TauCeti.Probability.covMatrix_multivariateGaussian μ_M hS.posSemidef
  let ρ := P.map (fun ω ↦ (Z ω, M ω))
  have hfst : ρ.fst = P.map Z := Measure.fst_map_prodMk₀ hZ.aemeasurable hM.aemeasurable
  have hprob_fst : IsProbabilityMeasure ρ.fst := by
    rw [hfst]
    exact ⟨by rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsnd : ρ.snd = multivariateGaussian μ_M S_M :=
    (Measure.snd_map_prodMk₀ hZ.aemeasurable hM.aemeasurable).trans hM.map_eq
  have hmi_eq : InformationTheory.mutualInfoRV M Z P =
      ∫⁻ a, klDiv (ρ.condKernel a) (multivariateGaussian μ_M S_M) ∂ρ.fst := by
    rw [InformationTheory.mutualInfoRV_comm hM.aemeasurable hZ.aemeasurable,
      InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
    change klDiv ρ (ρ.fst.prod ρ.snd) = _
    have h1 : ρ = ρ.fst ⊗ₘ ρ.condKernel := (ρ.disintegrate ρ.condKernel).symm
    have h2 : ρ.fst.prod ρ.snd = ρ.fst ⊗ₘ Kernel.const αZ (multivariateGaussian μ_M S_M) := by
      rw [hsnd, Measure.compProd_const]
    exact (congr_arg₂ klDiv h1 h2).trans
      (TauCeti.klDiv_compProd_right (μ := ρ.fst) (κ := ρ.condKernel)
        (η := Kernel.const αZ (multivariateGaussian μ_M S_M)))
  rw [hmi_eq]
  by_cases h_ae_pd : ∀ᵐ a ∂ρ.fst, (TauCeti.covMatrix (ρ.condKernel a)).PosDef
  · let m_a : αZ → EuclideanSpace ℝ ιM := fun a ↦ ∫ y, y ∂(ρ.condKernel a)
    let C_a : αZ → Matrix ιM ιM ℝ := fun a ↦ TauCeti.covMatrix (ρ.condKernel a)
    let g : αZ → ℝ := fun a ↦
      2⁻¹ * (Real.log (S_M.det / Γ_bar.det) + (S_M⁻¹ * C_a a).trace +
        ⟪μ_M - m_a a, S_M⁻¹.toEuclideanLin (μ_M - m_a a)⟫ - (Γ_bar⁻¹ * C_a a).trace)
    obtain ⟨hm_a_asm, hcm_ae⟩ := condMean_ae_eq_integral_condKernel hM_mem hZ
    have hC_int : ∀ i j, Integrable (fun a ↦ C_a a i j) ρ.fst := fun i j ↦
      integrable_covMatrix_condKernel hM_mem hZ i j
    have hcm_mem : MemLp (condMean M Z P) 2 P := by
      rw [condMean_def]
      exact hM_mem.condExp (m := MeasurableSpace.comap Z inferInstance) one_le_two
    have hquad_P := integrable_inner_toEuclideanLin S_M⁻¹
      ((memLp_const μ_M).sub hcm_mem) ((memLp_const μ_M).sub hcm_mem)
    have hquad_asm : AEStronglyMeasurable
        (fun a ↦ ⟪μ_M - m_a a, S_M⁻¹.toEuclideanLin (μ_M - m_a a)⟫) ρ.fst :=
      (aestronglyMeasurable_const.sub hm_a_asm).inner
        (S_M⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.sub hm_a_asm))
    have hquad_int : Integrable
        (fun a ↦ ⟪μ_M - m_a a, S_M⁻¹.toEuclideanLin (μ_M - m_a a)⟫) ρ.fst := by
      rw [hfst]
      refine (integrable_map_measure (hfst ▸ hquad_asm) hZ.aemeasurable).2 ?_
      refine hquad_P.congr ?_
      filter_upwards [hcm_ae] with ω hω
      dsimp only [m_a, ρ, Function.comp_apply, Pi.sub_apply]
      rw [hω, real_inner_comm]
    have htr_int : ∀ B : Matrix ιM ιM ℝ, Integrable (fun a ↦ (B * C_a a).trace) ρ.fst :=
      fun B ↦ by
        simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (hC_int j i).const_mul (B i j)
    have htr_eq : ∀ B : Matrix ιM ιM ℝ,
        ∫ a, (B * C_a a).trace ∂ρ.fst = (B * Γ_bar).trace := fun B ↦ by
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hC_int j i).const_mul (B i j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hC_int j i).const_mul (B i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, ← avgPostCov_eq_integral_covMatrix_condKernel hM_mem hZ j i]
    have hg_int : Integrable g ρ.fst :=
      ((((integrable_const _).add (htr_int S_M⁻¹)).add hquad_int).sub
        (htr_int Γ_bar⁻¹)).const_mul _
    have hg_integral : ∫ a, g a ∂ρ.fst = c := by
      have htr2_eq : ∫ a, (Γ_bar⁻¹ * C_a a).trace ∂ρ.fst = (Fintype.card ιM : ℝ) := by
        rw [htr_eq Γ_bar⁻¹,
          Matrix.nonsing_inv_mul Γ_bar (isUnit_iff_ne_zero.mpr hΓ.det_pos.ne'), Matrix.trace_one]
      have hquad_eq : ∫ a, ⟪μ_M - m_a a, S_M⁻¹.toEuclideanLin (μ_M - m_a a)⟫ ∂ρ.fst =
          ∫ ω, ⟪S_M⁻¹.toEuclideanLin (condMean M Z P ω - μ_M), condMean M Z P ω - μ_M⟫ ∂P := by
        rw [hfst, integral_map hZ.aemeasurable (hfst ▸ hquad_asm)]
        refine integral_congr_ae ?_
        filter_upwards [hcm_ae] with ω hω
        have hneg : μ_M - m_a (Z ω) = -(condMean M Z P ω - μ_M) := by rw [hω]; abel
        rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
      have htot_tr := trace_mul_avgPostCov_add_integral_condMean hM_mem hZ hS.inv.isHermitian
      rw [hM_mean, hM_cov, Matrix.nonsing_inv_mul S_M (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
        Matrix.trace_one] at htot_tr
      dsimp only [g, c]
      rw [integral_const_mul,
        integral_sub (f := fun a ↦ Real.log (S_M.det / Γ_bar.det) + (S_M⁻¹ * C_a a).trace +
          ⟪μ_M - m_a a, S_M⁻¹.toEuclideanLin (μ_M - m_a a)⟫)
          (((integrable_const _).add (htr_int S_M⁻¹)).add hquad_int) (htr_int Γ_bar⁻¹),
        integral_add (f := fun a ↦ Real.log (S_M.det / Γ_bar.det) + (S_M⁻¹ * C_a a).trace)
          ((integrable_const _).add (htr_int S_M⁻¹)) hquad_int,
        integral_add (integrable_const _) (htr_int S_M⁻¹), integral_const, probReal_univ, one_smul,
        htr_eq S_M⁻¹, hquad_eq, htr2_eq]
      dsimp only [Γ_bar]
      linarith
    have hpt_ae : ∀ᵐ a ∂ρ.fst,
        ENNReal.ofReal (g a) ≤ klDiv (ρ.condKernel a) (multivariateGaussian μ_M S_M) := by
      filter_upwards [ae_memLp_two_condKernel hM_mem hZ, h_ae_pd] with a ha_mem ha_pd
      have hprob : IsProbabilityMeasure (ρ.condKernel a) := inferInstance
      have hgauss_le := InformationTheory.klDiv_multivariateGaussian_covMatrix_le_klDiv
        ha_mem ha_pd μ_M hS
      rw [InformationTheory.klDiv_multivariateGaussian (m_a a) μ_M ha_pd hS] at hgauss_le
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hgauss_le
      have htan := log_det_sub_log_det_le_trace_inv_mul_sub ha_pd hΓ
      have hlog1 := Real.log_div hS.det_pos.ne' hΓ.det_pos.ne'
      have hlog2 := Real.log_div hS.det_pos.ne' ha_pd.det_pos.ne'
      dsimp only [g, C_a, m_a]
      linarith
    rw [← hg_integral]
    exact TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
      (lintegral_mono_ae hpt_ae)
  · have hmeas_kl :
        Measurable fun a ↦ klDiv (ρ.condKernel a) (multivariateGaussian μ_M S_M) :=
      Kernel.measurable_klDiv ρ.condKernel (Kernel.const αZ (multivariateGaussian μ_M S_M))
    let T : Set αZ := {a | klDiv (ρ.condKernel a) (multivariateGaussian μ_M S_M) = ⊤}
    have hT_ne_zero : ρ.fst T ≠ 0 := by
      intro hT0
      have hae_ne_top : ∀ᵐ a ∂ρ.fst,
          klDiv (ρ.condKernel a) (multivariateGaussian μ_M S_M) ≠ ⊤ :=
        ae_iff.2 (by simpa [T] using hT0)
      apply h_ae_pd
      filter_upwards [ae_memLp_two_condKernel hM_mem hZ, hae_ne_top] with a ha_mem ha_top
      by_contra hpd
      have hprob : IsProbabilityMeasure (ρ.condKernel a) := inferInstance
      exact ha_top (klDiv_multivariateGaussian_eq_top_of_not_posDef ha_mem hpd μ_M hS)
    rw [lintegral_eq_top_of_measure_eq_top_ne_zero hmeas_kl.aemeasurable hT_ne_zero]
    exact le_top

/-- **Jointly Gaussian conditional covariance and mutual information (`eq:gaussian-mi`)**:
if `(M, A) ~ N(μ, S)` with `S ≻ 0`, then `Γ_A = S.gaussianCondCov ≻ 0`,
`avgPostCov M A P = Γ_A`, and `I_b(M; A) = (1/2) log_b (det S_M / det Γ_A)`. -/
theorem avgPostCov_and_mutualInfoBase_of_joint_multivariateGaussian
    (b : ℝ) {Ω ιM ιA : Type*} [MeasurableSpace Ω]
    [Fintype ιM] [Fintype ιA] [DecidableEq ιM] [DecidableEq ιA]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} {A : Ω → EuclideanSpace ℝ ιA}
    (hA : Measurable A)
    (μ : EuclideanSpace ℝ (ιM ⊕ ιA)) (S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ)
    (hS : S.PosDef)
    (hMA : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (M ω, A ω))
      (multivariateGaussian μ S) P) :
    let S_M := S.submatrix Sum.inl Sum.inl
    let Γ_A := S.gaussianCondCov
    Γ_A.PosDef ∧
      avgPostCov M A P = Γ_A ∧
      mutualInfoBase b M A P =
        (((2 : ℝ)⁻¹ * Real.logb b (S_M.det / Γ_A.det) : ℝ) : EReal) := by
  intro S_M Γ_A
  have hΓ : Γ_A.PosDef := hS.gaussianCondCov
  let X : Ω → EuclideanSpace ℝ (ιM ⊕ ιA) := fun ω ↦ EuclideanSpace.sumEquivProd.symm (M ω, A ω)
  have hM_eq : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1) = M := by ext ω i; simp [X]
  have hA_eq : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) = A := by ext ω i; simp [X]
  have hM_ae : AEMeasurable M P :=
    hM_eq ▸ EuclideanSpace.sumEquivProd.continuous.fst.measurable.comp_aemeasurable
      hMA.aemeasurable
  have hM_law : HasLaw M (multivariateGaussian (EuclideanSpace.sumEquivProd μ).1 S_M) P := by
    refine ⟨hM_ae, ?_⟩
    have hcomp : M = (fun x : EuclideanSpace ℝ (ιM ⊕ ιA) ↦
        WithLp.toLp 2 fun k ↦ x (Sum.inl k)) ∘ X := by ext ω i; simp [X]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hMA.aemeasurable,
      hMA.map_eq, TauCeti.Probability.map_comp_multivariateGaussian μ hS.posSemidef Sum.inl]
    rfl
  have hA_law : HasLaw A (multivariateGaussian (EuclideanSpace.sumEquivProd μ).2
      (S.submatrix Sum.inr Sum.inr)) P := by
    refine ⟨hA.aemeasurable, ?_⟩
    have hcomp : A = (fun x : EuclideanSpace ℝ (ιM ⊕ ιA) ↦
        WithLp.toLp 2 fun k ↦ x (Sum.inr k)) ∘ X := by ext ω i; simp [X]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hMA.aemeasurable,
      hMA.map_eq, TauCeti.Probability.map_comp_multivariateGaussian μ hS.posSemidef Sum.inr]
    rfl
  have hM_mem : MemLp M 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM_ae).1
      (hM_law.map_eq ▸ IsGaussian.memLp_two_id)
  have hA_mem : MemLp A 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hA.aemeasurable).1
      (hA_law.map_eq ▸ IsGaussian.memLp_two_id)
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian X μ hMA hS.posSemidef
  rw [hM_eq, hA_eq] at hcd
  have hcm_ae : condMean M A P =ᵐ[P] fun ω ↦ μ.gaussianCondMean S (A ω) := by
    rw [condMean_def]
    refine (condExp_ae_eq_integral_condDistrib' hA (hM_mem.integrable one_le_two)).trans ?_
    filter_upwards [ae_of_ae_map hA.aemeasurable hcd] with ω hω
    rw [hω, EuclideanSpace.gaussianCondKernel_apply, integral_id_multivariateGaussian]
  have hjoint_AM : P.map (fun ω ↦ (A ω, M ω)) = (P.map A) ⊗ₘ μ.gaussianCondKernel S := by
    have hcomp : (fun ω ↦ (A ω, M ω)) =
        (fun x : EuclideanSpace ℝ (ιM ⊕ ιA) ↦
          ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) ∘ X := by
      ext ω i <;> simp [X]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hMA.aemeasurable,
      hMA.map_eq, EuclideanSpace.map_snd_fst_multivariateGaussian μ hS.posSemidef, hA_law.map_eq]
  have hcov_eq : avgPostCov M A P = Γ_A := by
    ext i j
    rw [avgPostCov_apply]
    have hae : (fun ω ↦ (M ω i - condMean M A P ω i) * (M ω j - condMean M A P ω j)) =ᵐ[P]
        fun ω ↦ (M ω i - μ.gaussianCondMean S (A ω) i) *
          (M ω j - μ.gaussianCondMean S (A ω) j) := by
      filter_upwards [hcm_ae] with ω hω; rw [hω]
    let g : EuclideanSpace ℝ ιA × EuclideanSpace ℝ ιM → ℝ :=
      fun p ↦ (p.2 i - μ.gaussianCondMean S p.1 i) * (p.2 j - μ.gaussianCondMean S p.1 j)
    have hg_cont : Continuous g := by
      have hcm_cont : Continuous (fun a : EuclideanSpace ℝ ιA ↦ μ.gaussianCondMean S a) := by
        rw [funext fun a ↦ μ.gaussianCondMean_def S a]; fun_prop
      fun_prop
    have hg_int : Integrable g ((P.map A) ⊗ₘ μ.gaussianCondKernel S) := by
      rw [← hjoint_AM]
      exact (integrable_map_measure hg_cont.aestronglyMeasurable
        (hA.aemeasurable.prodMk hM_ae)).2
        (((memLp_coord_sub_condMean hM_mem A i).integrable_mul
          (memLp_coord_sub_condMean hM_mem A j)).congr hae)
    rw [integral_congr_ae hae,
      ← integral_map (hA.aemeasurable.prodMk hM_ae) hg_cont.aestronglyMeasurable,
      hjoint_AM, Measure.integral_compProd hg_int]
    have h_inner : ∀ a, ∫ y, g (a, y) ∂(μ.gaussianCondKernel S a) = Γ_A i j := fun a ↦ by
      rw [EuclideanSpace.gaussianCondKernel_apply]
      have hcov_mat : TauCeti.covMatrix (multivariateGaussian (μ.gaussianCondMean S a) Γ_A) i j =
          Γ_A i j :=
        congr_fun (congr_fun
          (TauCeti.Probability.covMatrix_multivariateGaussian _ hΓ.posSemidef) i) j
      rw [TauCeti.covMatrix_apply, covariance,
        TauCeti.Probability.integral_eval_multivariateGaussian _ _ i,
        TauCeti.Probability.integral_eval_multivariateGaussian _ _ j] at hcov_mat
      exact hcov_mat
    simp_rw [h_inner]
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨hΓ, hcov_eq, ?_⟩
  have hS_M : S_M.PosDef := hS.submatrix Sum.inl_injective
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := hS.submatrix Sum.inr_injective
  let μ₁ := (EuclideanSpace.sumEquivProd μ).1
  let μ₂ := (EuclideanSpace.sumEquivProd μ).2
  let S₁₂ := S.submatrix Sum.inl Sum.inr
  let S₂₁ := S.submatrix Sum.inr Sum.inl
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  let K : Matrix ιM ιA ℝ := S₁₂ * S₂₂⁻¹
  have hmi_eq : InformationTheory.mutualInfoRV M A P =
      ∫⁻ a, klDiv (μ.gaussianCondKernel S a) (multivariateGaussian μ₁ S_M) ∂(P.map A) := by
    rw [InformationTheory.mutualInfoRV_comm hM_ae hA.aemeasurable,
      InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def,
      Measure.fst_map_prodMk₀ hA.aemeasurable hM_ae,
      Measure.snd_map_prodMk₀ hA.aemeasurable hM_ae, hM_law.map_eq, hjoint_AM,
      ← Measure.compProd_const]
    exact TauCeti.klDiv_compProd_right
  let h : EuclideanSpace ℝ ιA → ℝ := fun a ↦
    2⁻¹ * (Real.log (S_M.det / Γ_A.det) - (Fintype.card ιM : ℝ) + (S_M⁻¹ * Γ_A).trace +
      ⟪μ₁ - μ.gaussianCondMean S a, S_M⁻¹.toEuclideanLin (μ₁ - μ.gaussianCondMean S a)⟫)
  have hh_nonneg : ∀ a, 0 ≤ h a := fun a ↦ by
    dsimp only [h]
    rw [← InformationTheory.toReal_klDiv_multivariateGaussian
      (μ.gaussianCondMean S a) μ₁ hΓ hS_M]
    exact ENNReal.toReal_nonneg
  have hkl_ae : ∀ a, klDiv (μ.gaussianCondKernel S a) (multivariateGaussian μ₁ S_M) =
      ENNReal.ofReal (h a) := fun a ↦ by
    rw [EuclideanSpace.gaussianCondKernel_apply]
    exact InformationTheory.klDiv_multivariateGaussian (μ.gaussianCondMean S a) μ₁ hΓ hS_M
  have hquad_eq : ∀ a, ⟪μ₁ - μ.gaussianCondMean S a,
      S_M⁻¹.toEuclideanLin (μ₁ - μ.gaussianCondMean S a)⟫ =
      ⟪(Kᵀ * S_M⁻¹ * K).toEuclideanLin (a - μ₂), a - μ₂⟫ := fun a ↦ by
    have hdiff : μ.gaussianCondMean S a - μ₁ = K.toEuclideanLin (a - μ₂) := by
      rw [μ.gaussianCondMean_of_posDef hS₂₂ a]
      change μ₁ + K.toEuclideanLin (a - μ₂) - μ₁ = K.toEuclideanLin (a - μ₂); abel
    have hneg : μ₁ - μ.gaussianCondMean S a = -(K.toEuclideanLin (a - μ₂)) := by
      rw [← hdiff]; abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg,
      ← Matrix.conjTranspose_eq_transpose_of_trivial K,
      Matrix.inner_toEuclideanLin_toEuclideanLin K S_M⁻¹ (a - μ₂), real_inner_comm]
  have hA_map_mem : MemLp id 2 (P.map A) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hA.aemeasurable).2 hA_mem
  have hquad_int : Integrable
      (fun a ↦ ⟪(Kᵀ * S_M⁻¹ * K).toEuclideanLin (a - μ₂), a - μ₂⟫) (P.map A) :=
    integrable_inner_toEuclideanLin (Kᵀ * S_M⁻¹ * K)
      (hA_map_mem.sub (memLp_const μ₂)) (hA_map_mem.sub (memLp_const μ₂))
  have hh_int : Integrable h (P.map A) := by
    simp_rw [h, hquad_eq]; exact ((integrable_const _).add hquad_int).const_mul _
  have hh_integral : ∫ a, h a ∂(P.map A) = 2⁻¹ * Real.log (S_M.det / Γ_A.det) := by
    have hA_mean : ∫ a, a ∂(P.map A) = μ₂ := hA_law.map_eq ▸ integral_id_multivariateGaussian
    have hA_cov : TauCeti.covMatrix (P.map A) = S₂₂ :=
      hA_law.map_eq ▸ TauCeti.Probability.covMatrix_multivariateGaussian μ₂ hS₂₂.posSemidef
    have h_tr_quad : ∫ a, ⟪(Kᵀ * S_M⁻¹ * K).toEuclideanLin (a - μ₂), a - μ₂⟫ ∂(P.map A) =
        ((Kᵀ * S_M⁻¹ * K) * S₂₂).trace := by
      have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
        (P.map A) hA_map_mem (Kᵀ * S_M⁻¹ * K)
      rwa [hA_mean, hA_cov] at htr
    have h_tr_simp : ((Kᵀ * S_M⁻¹ * K) * S₂₂).trace =
        (Fintype.card ιM : ℝ) - (S_M⁻¹ * Γ_A).trace := by
      have hKT : Kᵀ = S₂₂⁻¹ * S₂₁ := by
        have h12T : S₁₂ᵀ = S₂₁ := by
          ext i j
          rw [Matrix.transpose_apply]
          exact hS.isHermitian.apply (Sum.inr i) (Sum.inl j)
        rw [Matrix.transpose_mul, h12T, ← Matrix.conjTranspose_eq_transpose_of_trivial S₂₂⁻¹,
          hS₂₂.inv.isHermitian.eq]
      have hinv22 : S₂₂⁻¹ * S₂₂ = 1 :=
        Matrix.nonsing_inv_mul S₂₂ (isUnit_iff_ne_zero.mpr hS₂₂.det_pos.ne')
      have hinvM : S_M⁻¹ * S_M = 1 :=
        Matrix.nonsing_inv_mul S_M (isUnit_iff_ne_zero.mpr hS_M.det_pos.ne')
      have hΓ_def : Γ_A = S_M - S₁₂ * S₂₂⁻¹ * S₂₁ := Matrix.gaussianCondCov_of_posDef hS₂₂
      calc ((Kᵀ * S_M⁻¹ * K) * S₂₂).trace
          = ((S₂₂⁻¹ * S₂₁ * S_M⁻¹ * (S₁₂ * S₂₂⁻¹)) * S₂₂).trace := by rw [hKT]
        _ = (S₂₂⁻¹ * S₂₁ * S_M⁻¹ * S₁₂ * (S₂₂⁻¹ * S₂₂)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (S₂₂⁻¹ * S₂₁ * (S_M⁻¹ * S₁₂)).trace := by
            rw [hinv22, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ((S_M⁻¹ * S₁₂) * (S₂₂⁻¹ * S₂₁)).trace := Matrix.trace_mul_comm _ _
        _ = (S_M⁻¹ * (S₁₂ * S₂₂⁻¹ * S₂₁)).trace := by simp only [Matrix.mul_assoc]
        _ = (S_M⁻¹ * (S_M - Γ_A)).trace := by
            have hsub : S₁₂ * S₂₂⁻¹ * S₂₁ = S_M - Γ_A := by rw [hΓ_def]; abel
            rw [hsub]
        _ = (1 : Matrix ιM ιM ℝ).trace - (S_M⁻¹ * Γ_A).trace := by
            rw [Matrix.mul_sub, Matrix.trace_sub, hinvM]
        _ = (Fintype.card ιM : ℝ) - (S_M⁻¹ * Γ_A).trace := by rw [Matrix.trace_one]
    simp_rw [h, hquad_eq]
    rw [integral_const_mul, integral_add (integrable_const _) hquad_int,
      integral_const, probReal_univ, one_smul, h_tr_quad, h_tr_simp]
    ring
  have hmi_enn : InformationTheory.mutualInfoRV M A P =
      ENNReal.ofReal (2⁻¹ * Real.log (S_M.det / Γ_A.det)) := by
    rw [hmi_eq]; simp_rw [hkl_ae]
    rw [← ofReal_integral_eq_lintegral_ofReal hh_int (Eventually.of_forall hh_nonneg),
      hh_integral]
  have hmi_nonneg : 0 ≤ 2⁻¹ * Real.log (S_M.det / Γ_A.det) :=
    hh_integral ▸ integral_nonneg hh_nonneg
  rw [mutualInfoBase_def, hmi_enn, EReal.coe_ennreal_ofReal, max_eq_left hmi_nonneg,
    ← EReal.coe_mul, Real.logb]
  congr 1; ring

end InformationLowerBound

end Papers.arxiv_2610_13464
