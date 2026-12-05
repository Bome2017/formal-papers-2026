module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomaan A. Kherani, Urbashi Mitra,
   "MaxModShift: Model Privacy via Designed Shifts", arXiv:2608.09328 (v1),
   https://arxiv.org/abs/2608.09328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import Papers.arxiv_2608_09328.SystemModel

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Fisher Information Matrix Singularity, Convex Loss Bounds, and Dynamic Shift Design

This module formalizes the Fisher Information Matrix (FIM) theory, strong-convexity loss lower
bounds, and state-dependent dynamic shift invariance for the `MaxModShift` model-privacy scheme:

1. **Measure-theoretic Slepian–Bangs Fisher Information for `receivedSignalLaw`**:
   using exponential tilting of `channelNoiseLaw` and quadratic-mean score regularity, we construct
   `channelScoreOp`, prove `hasLinearScoreOpAt_receivedSignalLaw`, establish squared Hellinger
   Lipschitness in the mean, prove `hasLinearScoreOpAt_receivedSignalLaw_comp`, and evaluate
   `InformationTheory.fisherMatrix` (`fisherMatrix_receivedSignalLaw`).
2. **Static-shift FIM and singularity characterization**:
   we define `modShiftFIM`, prove `hasLinearScoreOpAt_eveStaticSignal`, identify the FIM via
   `fisherMatrix_eveStaticSignal_eq_modShiftFIM`, compute `det_modShiftFIM`, and prove
   `modShiftFIM_singular_iff` (`det = 0 ↔ ⟪γ, u⟫_ℝ = -1`).
3. **Strong-convexity loss lower bound and non-stationary witness**:
   we prove `strongConvex_loss_lower_bound`, `strongConvex_eve_loss_gap_at_minimizer`, and
   `exists_strongConvex_nonminimizer_loss_decrease`.
4. **Dynamic-shift FIM invariance and KKT/scale-invariance bridges**:
   we construct `eveDynamicScoreOp`, prove `hasLinearScoreOpAt_eveDynamicSignal` and
   `fisherMatrix_eveDynamicSignal`, prove `jacobianMatrix_shiftedDiff_eq_shiftMatrix_iff` and
   `modShiftFIM_dynamic_eq_of_pde`, and establish `vecMul_jacobianMatrix_eq_zero_of_constraints`
   and `jacobianMatrix_mulVec_eq_zero_of_smul_invariant`.

## Main declarations

* `Papers.arxiv_2608_09328.channelScoreOp`, `hasLinearScoreOpAt_receivedSignalLaw`,
  `hasLinearScoreOpAt_receivedSignalLaw_comp`, `fisherMatrix_receivedSignalLaw`.
* `Papers.arxiv_2608_09328.modShiftFIM`, `eveStaticScoreOp`,
  `hasLinearScoreOpAt_eveStaticSignal`, `fisherMatrix_eveStaticSignal_eq_modShiftFIM`,
  `det_modShiftFIM`, `modShiftFIM_singular_iff`, `not_posDef_modShiftFIM_iff`.
* `Papers.arxiv_2608_09328.strongConvex_loss_lower_bound`,
  `strongConvex_eve_loss_gap_at_minimizer`, `exists_strongConvex_nonminimizer_loss_decrease`.
* `Papers.arxiv_2608_09328.eveDynamicScoreOp`, `hasLinearScoreOpAt_eveDynamicSignal`,
  `fisherMatrix_eveDynamicSignal`, `jacobianMatrix_shiftedDiff_eq_shiftMatrix_iff`,
  `modShiftFIM_dynamic_eq_of_pde`, `dynamic_modShiftFIM_singular_iff_of_pde`,
  `vecMul_jacobianMatrix_eq_zero_of_constraints`,
  `jacobianMatrix_mulVec_eq_zero_of_smul_invariant`.

## Source correspondence

* `main.tex` (`arXiv:2608.09328v1`):
  - `\label{shiftdes}`, `\label{fimblock}` (Section IV, Proposition 1, lines 181–191):
    `channelScoreOp`, `hasLinearScoreOpAt_receivedSignalLaw`, `fisherMatrix_receivedSignalLaw`,
    `modShiftFIM`, `eveStaticScoreOp`, `hasLinearScoreOpAt_eveStaticSignal`,
    `fisherMatrix_eveStaticSignal_eq_modShiftFIM`, `det_modShiftFIM`, `modShiftFIM_singular_iff`,
    `not_posDef_modShiftFIM_iff`, `modShiftFIM_mulVec_self_of_inner_eq_neg_one`.
  - Section IV convex loss motivation (lines 195–202): `strongConvex_loss_lower_bound`,
    `strongConvex_eve_loss_gap_at_minimizer`, `exists_strongConvex_nonminimizer_loss_decrease`.
  - `\label{h}`, `\label{pde}` (Section IV, Proposition 2, lines 204–213):
    `hasLinearScoreOpAt_receivedSignalLaw_comp`, `eveDynamicScoreOp`,
    `hasLinearScoreOpAt_eveDynamicSignal`, `fisherMatrix_eveDynamicSignal`,
    `jacobianMatrix_shiftedDiff_eq_shiftMatrix_iff`, `modShiftFIM_dynamic_eq_of_pde`,
    `dynamic_modShiftFIM_singular_iff_of_pde`, `vecMul_jacobianMatrix_eq_zero_of_constraints`,
    `jacobianMatrix_mulVec_eq_zero_of_smul_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory PaperLib.Optimization.FirstOrder
open scoped ComplexOrder ENNReal Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2608_09328

/-! ### Part 1: Measure-Theoretic Slepian–Bangs Score and FIM for `receivedSignalLaw` -/

section ChannelScoreAndFIM

theorem channelScoreFun_memLp {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ_E h_E : ℝ)
    (i : Fin d) :
    MemLp (fun z : Fin d → ℂ ↦ (2 * h_E ^ 2 / σ_E ^ 2) * ((z i).re - μ i)) 2
      (receivedSignalLaw μ σ_E h_E) := by
  have hcoord : MemLp (fun z : Fin d → ℂ ↦ (z i).re) 2 (receivedSignalLaw μ σ_E h_E) := by
    have hz := TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      (realToComplexVec μ) (channelNoiseCov d σ_E h_E) i 2 (by simp)
    have hcomp := (Complex.reCLM : ℂ →L[ℝ] ℝ).comp_memLp' hz
    change MemLp (fun z : Fin d → ℂ ↦ (z i).re) 2
      (TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
        (channelNoiseCov d σ_E h_E))
    simpa only [Function.comp_def, Complex.reCLM_apply] using hcomp
  exact (hcoord.sub (memLp_const (μ i))).const_mul _

/-- Coordinatewise score element in `Lp ℝ 2 (receivedSignalLaw μ σ_E h_E)` representing
`z ↦ (2 h_E² / σ_E²) ((z i).re - μ i)` for the `i`-th real mean parameter. -/
def channelScoreCoord {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ_E h_E : ℝ) (i : Fin d) :
    Lp ℝ 2 (receivedSignalLaw μ σ_E h_E) :=
  (channelScoreFun_memLp μ σ_E h_E i).toLp
    (fun z : Fin d → ℂ ↦ (2 * h_E ^ 2 / σ_E ^ 2) * ((z i).re - μ i))

/-- Definitional formula for `channelScoreCoord`. -/
theorem channelScoreCoord_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ_E h_E : ℝ) (i : Fin d) :
    channelScoreCoord μ σ_E h_E i =
      (channelScoreFun_memLp μ σ_E h_E i).toLp
        (fun z : Fin d → ℂ ↦ (2 * h_E ^ 2 / σ_E ^ 2) * ((z i).re - μ i)) := rfl

/-- Almost-everywhere evaluation of `channelScoreCoord μ σ_E h_E i`. -/
theorem channelScoreCoord_ae_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ_E h_E : ℝ) (i : Fin d) :
    (channelScoreCoord μ σ_E h_E i : (Fin d → ℂ) → ℝ) =ᵐ[receivedSignalLaw μ σ_E h_E]
      fun z : Fin d → ℂ ↦ (2 * h_E ^ 2 / σ_E ^ 2) * ((z i).re - μ i) :=
  (channelScoreFun_memLp μ σ_E h_E i).coeFn_toLp

/-- Continuous linear score operator `channelScoreOp μ σ_E h_E` on coordinate space `Fin d → ℝ`
mapping a tangent vector `w` to `z ↦ (2 h_E² / σ_E²) ∑ i, w i ((z i).re - μ i)` in
`Lp ℝ 2 (receivedSignalLaw μ σ_E h_E)`. -/
def channelScoreOp {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ_E h_E : ℝ) :
    (Fin d → ℝ) →L[ℝ] Lp ℝ 2 (receivedSignalLaw μ σ_E h_E) :=
  ∑ i : Fin d, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (channelScoreCoord μ σ_E h_E i)

/-- Definitional formula for `channelScoreOp`. -/
theorem channelScoreOp_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ_E h_E : ℝ) :
    channelScoreOp μ σ_E h_E =
      ∑ i : Fin d, (ContinuousLinearMap.proj (R := ℝ) i).smulRight
        (channelScoreCoord μ σ_E h_E i) := rfl

/-- Coordinate basis evaluation `channelScoreOp μ σ_E h_E (Pi.single i 1) =
channelScoreCoord μ σ_E h_E i`. -/
@[simp]
theorem channelScoreOp_single {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ_E h_E : ℝ) (i : Fin d) :
    channelScoreOp μ σ_E h_E (Pi.single i 1) = channelScoreCoord μ σ_E h_E i := by
  simp [channelScoreOp_def, Pi.single_apply]

/-- Almost-everywhere pointwise evaluation of `channelScoreOp μ σ_E h_E w`. -/
theorem channelScoreOp_ae_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ_E h_E : ℝ)
    (w : Fin d → ℝ) :
    (channelScoreOp μ σ_E h_E w : (Fin d → ℂ) → ℝ) =ᵐ[receivedSignalLaw μ σ_E h_E]
      fun z : Fin d → ℂ ↦ (2 * h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, w i * ((z i).re - μ i) := by
  let S_i : Fin d → Lp ℝ 2 (receivedSignalLaw μ σ_E h_E) :=
    fun i ↦ w i • channelScoreCoord μ σ_E h_E i
  have hsum_lp : channelScoreOp μ σ_E h_E w = ∑ i : Fin d, S_i i := by
    simp [channelScoreOp_def, S_i]
  have hae_sum : ∀ s : Finset (Fin d),
      ((∑ i ∈ s, S_i i : Lp ℝ 2 (receivedSignalLaw μ σ_E h_E)) : (Fin d → ℂ) → ℝ) =ᵐ[
        receivedSignalLaw μ σ_E h_E] fun z ↦ ∑ i ∈ s, S_i i z := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 (receivedSignalLaw μ σ_E h_E)
    | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      filter_upwards [Lp.coeFn_add (S_i a) (∑ i ∈ s, S_i i), ih] with z hadd hih
      rw [hadd, Pi.add_apply, hih]
  have hae_coord : ∀ i : Fin d,
      (S_i i : (Fin d → ℂ) → ℝ) =ᵐ[receivedSignalLaw μ σ_E h_E]
        fun z ↦ w i * ((2 * h_E ^ 2 / σ_E ^ 2) * ((z i).re - μ i)) := fun i ↦ by
    filter_upwards [Lp.coeFn_smul (w i) (channelScoreCoord μ σ_E h_E i),
      channelScoreCoord_ae_eq μ σ_E h_E i] with z hsmul hc
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hc]
  have hae_all : ∀ᵐ z ∂receivedSignalLaw μ σ_E h_E,
      ∀ i : Fin d, S_i i z = w i * ((2 * h_E ^ 2 / σ_E ^ 2) * ((z i).re - μ i)) :=
    ae_all_iff.mpr hae_coord
  rw [hsum_lp]
  filter_upwards [hae_sum Finset.univ, hae_all] with z hsum hall
  rw [hsum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hall i]; ring

private lemma receivedSignalLaw_integrableExpSet_score {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ_E h_E : ℝ) (v : Fin d → ℝ) :
    integrableExpSet
        (fun z : Fin d → ℂ ↦ (2 * h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, v i * ((z i).re - μ i))
        (receivedSignalLaw μ σ_E h_E) = Set.univ := by
  let q : Fin d → ℂ := fun i ↦ (((2 * h_E ^ 2 / σ_E ^ 2) * v i : ℝ) : ℂ)
  let c : ℝ := (2 * h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, v i * μ i
  have hfun :
      (fun z : Fin d → ℂ ↦ (2 * h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, v i * ((z i).re - μ i)) =
        fun z : Fin d → ℂ ↦ (star q ⬝ᵥ z).re - c := by
    ext z
    simp only [q, c, dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun]
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have hlin : Integrable (fun z : Fin d → ℂ ↦ Real.exp (t * (star q ⬝ᵥ z).re))
      (receivedSignalLaw μ σ_E h_E) := by
    have huniv := TauCeti.Probability.integrableExpSet_re_dotProduct_properComplexGaussianMeasure
      (realToComplexVec μ) q (channelNoiseCov d σ_E h_E)
    have ht : t ∈ integrableExpSet (fun z ↦ (star q ⬝ᵥ z).re) (receivedSignalLaw μ σ_E h_E) := by
      rw [receivedSignalLaw_def, huniv]
      trivial
    exact ht
  have hcongr : (fun z : Fin d → ℂ ↦ Real.exp (t * ((star q ⬝ᵥ z).re - c))) =
      fun z ↦ Real.exp (-(t * c)) * Real.exp (t * (star q ⬝ᵥ z).re) := by
    ext z
    rw [← Real.exp_add]
    congr 1; ring
  rw [hcongr]
  exact hlin.const_mul _

private lemma channelNoiseCov_inv_mulVec {d : ℕ} {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0)
    (y : Fin d → ℂ) :
    (channelNoiseCov d σ_E h_E)⁻¹ *ᵥ y = ((h_E ^ 2 / σ_E ^ 2 : ℝ) : ℂ) • y := by
  have hinv : (channelNoiseCov d σ_E h_E)⁻¹ =
      ((h_E ^ 2 / σ_E ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [channelNoiseCov_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hmul : ((σ_E ^ 2 / h_E ^ 2 : ℝ) : ℂ) * ((h_E ^ 2 / σ_E ^ 2 : ℝ) : ℂ) = 1 := by
      norm_cast; field_simp [hσ, hh]
    rw [hmul, one_smul]
  rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma receivedSignalLaw_eq_tilted {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) (v : Fin d → ℝ) (t : ℝ) :
    receivedSignalLaw (μ + t • WithLp.toLp 2 v) σ_E h_E =
      (receivedSignalLaw μ σ_E h_E).tilted
        (fun z ↦ t * ((2 * h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, v i * ((z i).re - μ i))) := by
  have hC : (channelNoiseCov d σ_E h_E).PosDef := posDef_channelNoiseCov d hσ hh
  let Pμ := receivedSignalLaw μ σ_E h_E
  let Pν := receivedSignalLaw (μ + t • WithLp.toLp 2 v) σ_E h_E
  let X : (Fin d → ℂ) → ℝ :=
    fun z ↦ (2 * h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, v i * ((z i).re - μ i)
  have hPμ_dens : Pμ =
      volume.withDensity (TauCeti.Probability.properComplexGaussianPDF
        (realToComplexVec μ) (channelNoiseCov d σ_E h_E)) :=
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity (realToComplexVec μ) hC
  have hPν_dens : Pν =
      volume.withDensity (TauCeti.Probability.properComplexGaussianPDF
        (realToComplexVec (μ + t • WithLp.toLp 2 v)) (channelNoiseCov d σ_E h_E)) :=
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity
      (realToComplexVec (μ + t • WithLp.toLp 2 v)) hC
  let Z : ℝ := ∫ z, Real.exp (t * X z) ∂Pμ
  have h_tilt_dens : Pμ.tilted (fun z ↦ t * X z) =
      volume.withDensity (fun z ↦
        ENNReal.ofReal (TauCeti.Probability.properComplexGaussianPDFReal
            (realToComplexVec μ) (channelNoiseCov d σ_E h_E) z *
          (Real.exp (t * X z) / Z))) := by
    change (Pμ.withDensity fun z ↦ ENNReal.ofReal (Real.exp (t * X z) / Z)) = _
    rw [hPμ_dens, ← withDensity_mul volume
      (TauCeti.Probability.measurable_properComplexGaussianPDF _ _) (by fun_prop)]
    refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal, ← ENNReal.ofReal_mul
      (TauCeti.Probability.properComplexGaussianPDFReal_nonneg _ _ _)]
  have hratio : ∀ z : Fin d → ℂ,
      TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec (μ + t • WithLp.toLp 2 v)) (channelNoiseCov d σ_E h_E) z /
        TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec μ) (channelNoiseCov d σ_E h_E) z =
        Real.exp (t * X z - (t ^ 2 * (h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, v i ^ 2)) := by
    intro z
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ z hC,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ z hC]
    have hden_pos : 0 < Real.pi ^ Fintype.card (Fin d) * (channelNoiseCov d σ_E h_E).det.re := by
      have hd : 0 < (channelNoiseCov d σ_E h_E).det.re := (Complex.pos_iff.mp hC.det_pos).1
      positivity
    rw [div_div_div_cancel_right₀ hden_pos.ne', ← Real.exp_sub]
    congr 1
    rw [channelNoiseCov_inv_mulVec hσ hh, channelNoiseCov_inv_mulVec hσ hh]
    have hquad1 : (star (z - realToComplexVec (μ + t • WithLp.toLp 2 v)) ⬝ᵥ
          ((h_E ^ 2 / σ_E ^ 2 : ℝ) : ℂ) • (z - realToComplexVec (μ + t • WithLp.toLp 2 v))).re =
        (h_E ^ 2 / σ_E ^ 2) *
          ∑ i : Fin d, (((z i).re - (μ i + t * v i)) ^ 2 + (z i).im ^ 2) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Pi.sub_apply,
        realToComplexVec_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (μ + t • WithLp.toLp 2 v).ofLp i = μ.ofLp i + t * v i := rfl
      rw [hi]; ring
    have hquad0 : (star (z - realToComplexVec μ) ⬝ᵥ
          ((h_E ^ 2 / σ_E ^ 2 : ℝ) : ℂ) • (z - realToComplexVec μ)).re =
        (h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, (((z i).re - μ i) ^ 2 + (z i).im ^ 2) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Pi.sub_apply,
        realToComplexVec_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hquad1, hquad0]
    dsimp [X]
    calc -((h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, (((z i).re - (μ i + t * v i)) ^ 2 + (z i).im ^ 2)) -
          -((h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, (((z i).re - μ i) ^ 2 + (z i).im ^ 2))
        = (h_E ^ 2 / σ_E ^ 2) *
            (∑ i : Fin d, (((z i).re - μ i) ^ 2 + (z i).im ^ 2) -
              ∑ i : Fin d, (((z i).re - (μ i + t * v i)) ^ 2 + (z i).im ^ 2)) := by ring
      _ = (h_E ^ 2 / σ_E ^ 2) *
            ∑ i : Fin d, (((z i).re - μ i) ^ 2 - ((z i).re - (μ i + t * v i)) ^ 2) := by
          congr 1; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = ∑ i : Fin d, (t * ((2 * h_E ^ 2 / σ_E ^ 2) * (v i * ((z i).re - μ i))) -
            t ^ 2 * (h_E ^ 2 / σ_E ^ 2) * v i ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = t * ((2 * h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, v i * ((z i).re - μ i)) -
            t ^ 2 * (h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, v i ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  let c₀ : ℝ := t ^ 2 * (h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, v i ^ 2
  have hZ_eq : Z = Real.exp c₀ := by
    have h_pν_eq : ∀ z, TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec (μ + t • WithLp.toLp 2 v)) (channelNoiseCov d σ_E h_E) z =
        TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec μ) (channelNoiseCov d σ_E h_E) z *
          Real.exp (t * X z - c₀) := fun z ↦ by
      have hp0 := TauCeti.Probability.properComplexGaussianPDFReal_pos (realToComplexVec μ) z hC
      have hr := hratio z
      rw [div_eq_iff hp0.ne'] at hr
      rw [hr]
      change Real.exp (t * X z - c₀) * _ = _
      ring
    have hint1 : ∫ z, TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec (μ + t • WithLp.toLp 2 v)) (channelNoiseCov d σ_E h_E) z = 1 :=
      TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one _ hC
    have hint2 : ∫ z, TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec μ) (channelNoiseCov d σ_E h_E) z * Real.exp (t * X z - c₀) =
        Real.exp (-c₀) * Z := by
      have hsub : (fun z ↦ TauCeti.Probability.properComplexGaussianPDFReal
            (realToComplexVec μ) (channelNoiseCov d σ_E h_E) z * Real.exp (t * X z - c₀)) =
          fun z ↦ Real.exp (-c₀) * (TauCeti.Probability.properComplexGaussianPDFReal
            (realToComplexVec μ) (channelNoiseCov d σ_E h_E) z * Real.exp (t * X z)) := by
        ext z; rw [sub_eq_add_neg, Real.exp_add]; ring
      rw [hsub, integral_const_mul]
      congr 1
      dsimp [Z]
      rw [hPμ_dens, integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_properComplexGaussianPDF _ _)
        (ae_of_all _ fun z ↦ (TauCeti.Probability.properComplexGaussianPDF_ne_top _ _ z).lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp [smul_eq_mul]
    simp_rw [h_pν_eq] at hint1
    rw [hint2] at hint1
    have hmul : Real.exp c₀ * (Real.exp (-c₀) * Z) = Real.exp c₀ * 1 :=
      congrArg (Real.exp c₀ * ·) hint1
    calc Z = Real.exp c₀ * (Real.exp (-c₀) * Z) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp c₀ * 1 := hmul
      _ = Real.exp c₀ := mul_one _
  change Pν = Pμ.tilted (fun z ↦ t * X z)
  rw [hPν_dens, h_tilt_dens]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
  have hp0 := TauCeti.Probability.properComplexGaussianPDFReal_pos (realToComplexVec μ) z hC
  have hr := hratio z
  rw [div_eq_iff hp0.ne'] at hr
  have hval : TauCeti.Probability.properComplexGaussianPDFReal
        (realToComplexVec (μ + t • WithLp.toLp 2 v)) (channelNoiseCov d σ_E h_E) z =
      TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec μ) (channelNoiseCov d σ_E h_E) z *
        (Real.exp (t * X z) / Z) := by
    rw [hr, hZ_eq, sub_eq_add_neg, Real.exp_add, Real.exp_neg]; ring
  exact congrArg ENNReal.ofReal hval

end ChannelScoreAndFIM

/-! ### Part 2: Static-Shift FIM and Exact Singularity Characterization (Proposition 1) -/

section StaticShiftFIM

/-- Closed-form Fisher Information Matrix of Eve's shifted signal model:
`J(δ) = (2 h_E² / σ_E²) • (Sᵀ S)` where `S = I_d + u γᵀ`. -/
def modShiftFIM {d : ℕ} (σ_E h_E : ℝ) (u γ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 * h_E ^ 2 / σ_E ^ 2) • ((shiftMatrix u γ)ᵀ * shiftMatrix u γ)

/-- Definitional formula for `modShiftFIM`. -/
theorem modShiftFIM_def {d : ℕ} (σ_E h_E : ℝ) (u γ : EuclideanSpace ℝ (Fin d)) :
    modShiftFIM σ_E h_E u γ =
      (2 * h_E ^ 2 / σ_E ^ 2) • ((shiftMatrix u γ)ᵀ * shiftMatrix u γ) := rfl

/-- Symmetry of `modShiftFIM`. -/
theorem isSymm_modShiftFIM {d : ℕ} (σ_E h_E : ℝ) (u γ : EuclideanSpace ℝ (Fin d)) :
    (modShiftFIM σ_E h_E u γ).IsSymm := by
  rw [Matrix.IsSymm, modShiftFIM_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive semidefiniteness of `modShiftFIM` for all `σ_E, h_E, u, γ`. -/
theorem posSemidef_modShiftFIM {d : ℕ} (σ_E h_E : ℝ) (u γ : EuclideanSpace ℝ (Fin d)) :
    (modShiftFIM σ_E h_E u γ).PosSemidef := by
  rw [modShiftFIM_def]
  have hpsd : ((shiftMatrix u γ)ᵀ * shiftMatrix u γ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (shiftMatrix u γ)
  exact hpsd.smul (by positivity)

/-- Exact determinant formula for `modShiftFIM`:
`(modShiftFIM σ_E h_E u γ).det = (2 h_E² / σ_E²) ^ d * (1 + ⟪γ, u⟫_ℝ) ^ 2`. -/
theorem det_modShiftFIM {d : ℕ} (σ_E h_E : ℝ) (u γ : EuclideanSpace ℝ (Fin d)) :
    (modShiftFIM σ_E h_E u γ).det = (2 * h_E ^ 2 / σ_E ^ 2) ^ d * (1 + ⟪γ, u⟫_ℝ) ^ 2 := by
  rw [modShiftFIM_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose,
    det_shiftMatrix]
  ring

/-- **Singularity characterization**: when `σ_E ≠ 0` and `h_E ≠ 0`,
`modShiftFIM σ_E h_E u γ` is singular (`det = 0`) if and only if `⟪γ, u⟫_ℝ = -1`. -/
theorem modShiftFIM_singular_iff {d : ℕ} {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0)
    (u γ : EuclideanSpace ℝ (Fin d)) :
    (modShiftFIM σ_E h_E u γ).det = 0 ↔ ⟪γ, u⟫_ℝ = -1 := by
  have hc_pos : 0 < (2 * h_E ^ 2 / σ_E ^ 2) ^ d := by
    positivity [sq_pos_of_ne_zero hσ, sq_pos_of_ne_zero hh]
  rw [det_modShiftFIM, mul_eq_zero, or_iff_right hc_pos.ne', sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- **Positive-definiteness negation characterization**: when `σ_E ≠ 0` and `h_E ≠ 0`,
`¬ (modShiftFIM σ_E h_E u γ).PosDef ↔ ⟪γ, u⟫_ℝ = -1`. -/
theorem not_posDef_modShiftFIM_iff {d : ℕ} {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0)
    (u γ : EuclideanSpace ℝ (Fin d)) :
    ¬ (modShiftFIM σ_E h_E u γ).PosDef ↔ ⟪γ, u⟫_ℝ = -1 := by
  rw [(posSemidef_modShiftFIM σ_E h_E u γ).posDef_iff_det_ne_zero, not_not,
    modShiftFIM_singular_iff hσ hh]

/-- When `⟪γ, u⟫_ℝ = -1`, `u.ofLp` lies in the nullspace of `modShiftFIM σ_E h_E u γ` and carries
zero directional Fisher information. -/
theorem modShiftFIM_mulVec_self_of_inner_eq_neg_one {d : ℕ} (σ_E h_E : ℝ)
    {u γ : EuclideanSpace ℝ (Fin d)} (hγu : ⟪γ, u⟫_ℝ = -1) :
    modShiftFIM σ_E h_E u γ *ᵥ u.ofLp = 0 ∧
      u.ofLp ⬝ᵥ (modShiftFIM σ_E h_E u γ *ᵥ u.ofLp) = 0 := by
  have hSu : shiftMatrix u γ *ᵥ u.ofLp = 0 := by
    have hmul := toEuclideanLin_shiftMatrix_apply u γ u
    rw [shiftedDiff_self_of_inner_eq_neg_one hγu] at hmul
    have h0 : (Matrix.toEuclideanLin (shiftMatrix u γ) u).ofLp = 0 := by rw [hmul]; rfl
    exact h0
  have hmul0 : modShiftFIM σ_E h_E u γ *ᵥ u.ofLp = 0 := by
    rw [modShiftFIM_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hSu, Matrix.mulVec_zero,
      smul_zero]
  exact ⟨hmul0, by rw [hmul0, dotProduct_zero]⟩

end StaticShiftFIM

/-! ### Part 3: Strong-Convexity Loss Lower Bound and Non-Minimizer Witness -/

section StrongConvexLoss

/-- **Strong-convexity quadratic tangent lower bound**: if `F` is `μ`-strongly convex on `Set.univ`
and admits gradient `g` everywhere, then `F y ≥ F x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2`. -/
theorem strongConvex_loss_lower_bound {d : ℕ} {μ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : StrongConvexOn Set.univ μ F) (hg : ∀ z, HasGradientAt F (g z) z)
    (x y : EuclideanSpace ℝ (Fin d)) :
    F x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ F y :=
  (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hg z)).mp hF
    x (Set.mem_univ x) y (Set.mem_univ y)

/-- **Strongly convex loss lower bound at Bob's global minimizer `w_star`**: when `0 ≤ μ`, Bob's
gradient vanishes at `w_star`, so Eve's loss gap satisfies
`F w_Eve - F w_star ≥ (μ / 2) * ‖w_Eve - w_star‖ ^ 2`. -/
theorem strongConvex_eve_loss_gap_at_minimizer {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : StrongConvexOn Set.univ μ F) (hg : ∀ z, HasGradientAt F (g z) z)
    {w_star : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn F Set.univ w_star)
    (w_Eve : EuclideanSpace ℝ (Fin d)) :
    (μ / 2) * ‖w_Eve - w_star‖ ^ 2 ≤ F w_Eve - F w_star := by
  have hconv : ConvexOn ℝ Set.univ F := hF.convexOn (fun r ↦ by positivity)
  have hg0 : g w_star = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hconv hg w_star).mp hmin
  have hbound := strongConvex_loss_lower_bound hF hg w_star w_Eve
  rw [hg0, inner_zero_left, add_zero] at hbound
  linarith

/-- **Non-minimizer loss-decrease witness**: at a non-stationary point `x` (`g x ≠ 0`) of a
strongly convex loss `F`, increasing `‖y - x‖ ^ 2` need not increase `F y - F x` because of the
linear inner-product term `⟪g x, y - x⟫_ℝ`. Explicitly, on `EuclideanSpace ℝ (Fin d)` with
`[NeZero d]`, `F(z) = (1 / 2) * ‖z‖ ^ 2` is `1`-strongly convex, yet at `x = e₀` there exist `y₁`
and `y₂` with `‖y₁ - x‖ ^ 2 < ‖y₂ - x‖ ^ 2` while `F y₂ < F x < F y₁`. -/
theorem exists_strongConvex_nonminimizer_loss_decrease (d : ℕ) [NeZero d] :
    ∃ (F : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (x y₁ y₂ : EuclideanSpace ℝ (Fin d)),
      StrongConvexOn Set.univ 1 F ∧
      (∀ z, HasGradientAt F (g z) z) ∧
      g x ≠ 0 ∧
      ‖y₁ - x‖ ^ 2 < ‖y₂ - x‖ ^ 2 ∧
      F y₂ < F x ∧ F x < F y₁ := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := id
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 := he₀_norm
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hg : ∀ z, HasGradientAt F (g z) z := fun z ↦ by
    have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
        (innerSL ℝ z) z := by
      have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2)
          ((2 : ℕ) • innerSL ℝ z) z :=
        (hasFDerivAt_id z).norm_sq
      have hhalf := hsq.const_mul (1 / 2 : ℝ)
      convert hhalf using 1
      ext v; simp
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd
  have hF : StrongConvexOn Set.univ 1 F := by
    rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hg z)]
    intro a _ b _
    have hnorm : ‖b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b - a⟫_ℝ + ‖b - a‖ ^ 2 := by
      have hba : b = a + (b - a) := by abel
      conv_lhs => rw [hba]
      rw [norm_add_sq_real]
    dsimp [F, g]; linarith
  let x : EuclideanSpace ℝ (Fin d) := e₀
  let y₁ : EuclideanSpace ℝ (Fin d) := (3 / 2 : ℝ) • e₀
  let y₂ : EuclideanSpace ℝ (Fin d) := (0 : EuclideanSpace ℝ (Fin d))
  have hy1_dist : ‖y₁ - x‖ ^ 2 = (1 / 4 : ℝ) := by
    have hsub : y₁ - x = (1 / 2 : ℝ) • e₀ := by
      dsimp [y₁, x]; rw [sub_eq_add_neg, ← neg_one_smul ℝ e₀, ← add_smul]; norm_num
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm]; norm_num
  have hy2_dist : ‖y₂ - x‖ ^ 2 = 1 := by simp [y₂, x, he₀_norm]
  have hFx : F x = 1 / 2 := by simp [F, x, he₀_norm]
  have hFy1 : F y₁ = 9 / 8 := by
    simp [F, y₁, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2), he₀_norm]
    norm_num
  have hFy2 : F y₂ = 0 := by simp [F, y₂]
  refine ⟨F, g, x, y₁, y₂, hF, hg, he₀_ne, ?_, ?_, ?_⟩ <;> linarith

end StrongConvexLoss

/-! ### Part 4: Score-Operator Bridges for Static and Dynamic Shift Models (Propositions 1–2) -/

section ScoreBridges

private lemma tilted_zero_mul_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (X : α → ℝ) : μ.tilted (fun z ↦ 0 * X z) = μ := by
  simp_rw [zero_mul]
  exact tilted_const μ 0

/-- **Slepian–Bangs linear score operator** for the equalized complex Gaussian received-signal model
`x ↦ receivedSignalLaw (WithLp.toLp 2 x) σ_E h_E` at `μ.ofLp` whenever `σ_E ≠ 0` and `h_E ≠ 0`. -/
theorem hasLinearScoreOpAt_receivedSignalLaw {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) :
    InformationTheory.HasLinearScoreOpAt
      (fun x : Fin d → ℝ ↦ receivedSignalLaw (WithLp.toLp 2 x) σ_E h_E) μ.ofLp
      (channelScoreOp μ σ_E h_E) := by
  rw [InformationTheory.hasLinearScoreOpAt_iff]
  intro v
  let Pμ := receivedSignalLaw μ σ_E h_E
  let X : (Fin d → ℂ) → ℝ :=
    fun z ↦ (2 * h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, v i * ((z i).re - μ i)
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet X Pμ) := by
    rw [receivedSignalLaw_integrableExpSet_score μ σ_E h_E v, interior_univ]
    trivial
  have hscore := InformationTheory.hasScoreAt_tilted_mul (μ := Pμ) (X := X) (θ₀ := 0) h0_mem
  have hP0_eq : Pμ.tilted (0 * X ·) = Pμ := tilted_zero_mul_eq Pμ X
  have hcgf_deriv : deriv (cgf X Pμ) 0 = 0 := by
    have hit := integral_tilted_mul_self h0_mem
    have hit0 : ∫ z, X z ∂(Pμ.tilted (0 * X ·)) = ∫ z, X z ∂Pμ := by rw [hP0_eq]
    rw [hit0] at hit
    have hmean : ∫ z, X z ∂Pμ = 0 := by
      dsimp [X, Pμ, receivedSignalLaw_def]
      rw [integral_const_mul]
      have hcoord_int : ∀ i : Fin d, Integrable (fun z : Fin d → ℂ ↦ (z i).re)
          (TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
            (channelNoiseCov d σ_E h_E)) := fun i ↦
        (Complex.reCLM : ℂ →L[ℝ] ℝ).integrable_comp
          ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ i 1
            (by simp)).integrable le_rfl)
      have hterm_int : ∀ i : Fin d, Integrable (fun z : Fin d → ℂ ↦ v i * ((z i).re - μ i))
          (TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
            (channelNoiseCov d σ_E h_E)) := fun i ↦
        ((hcoord_int i).sub (integrable_const _)).const_mul _
      rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
      have hzero : ∀ i : Fin d,
          ∫ z : Fin d → ℂ, v i * ((z i).re - μ i)
            ∂TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
              (channelNoiseCov d σ_E h_E) = 0 := fun i ↦ by
        rw [integral_const_mul]
        have hid := TauCeti.Probability.integral_id_properComplexGaussianMeasure
          (realToComplexVec μ) (channelNoiseCov d σ_E h_E)
        have hid_int : Integrable id
            (TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
              (channelNoiseCov d σ_E h_E)) :=
          (ProbabilityTheory.IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
        have hre_id : ∫ z : Fin d → ℂ, (z i).re
            ∂TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
              (channelNoiseCov d σ_E h_E) = μ i := by
          let L : (Fin d → ℂ) →L[ℝ] ℝ :=
            (Complex.reCLM : ℂ →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℝ] ℂ)
          have h1 := L.integral_comp_comm hid_int
          have hL_id : ∫ x : Fin d → ℂ, L (id x)
              ∂TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
                (channelNoiseCov d σ_E h_E) =
              ∫ z : Fin d → ℂ, (z i).re
                ∂TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
                  (channelNoiseCov d σ_E h_E) := rfl
          have hL_rhs : L (∫ x : Fin d → ℂ, id x
              ∂TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
                (channelNoiseCov d σ_E h_E)) = μ i := by
            change ((∫ z : Fin d → ℂ, z
              ∂TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
                (channelNoiseCov d σ_E h_E)) i).re = μ i
            rw [hid]; rfl
          rw [hL_id, hL_rhs] at h1; exact h1
        rw [integral_sub (hcoord_int i) (integrable_const _), hre_id, integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_self, mul_zero]
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
    rw [← hit, hmean]
  have hscore_ae : ((InformationTheory.tiltedScore X Pμ h0_mem : (Fin d → ℂ) → ℝ) =ᵐ[Pμ]
      (channelScoreOp μ σ_E h_E v : (Fin d → ℂ) → ℝ)) := by
    have hae1 : (InformationTheory.tiltedScore X Pμ h0_mem : (Fin d → ℂ) → ℝ) =ᵐ[Pμ]
        fun z ↦ X z - deriv (cgf X Pμ) 0 := by
      simpa [hP0_eq] using InformationTheory.tiltedScore_ae_eq h0_mem
    have hae2 := channelScoreOp_ae_eq μ σ_E h_E v
    filter_upwards [hae1, hae2] with z h1 h2
    rw [h1, hcgf_deriv, sub_zero, h2]
  have hprob_ev : ∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (Pμ.tilted (fun z ↦ t * X z)) := by
    simpa [zero_add] using hscore.eventually_isProbabilityMeasure
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq Pμ
      (Pμ.tilted (fun z ↦ t * X z)) t (channelScoreOp μ σ_E h_E v)) (𝓝[≠] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq
        (Pμ.tilted (0 * X ·)) (Pμ.tilted (fun z ↦ t * X z)) t
        (InformationTheory.tiltedScore X Pμ h0_mem)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [zero_add] using hscore.tendsto_dqmRemainderSq
    have hcongr_fn : ∀ (Q : Measure (Fin d → ℂ)) (hQ : Q = Pμ) (u_Q : Lp ℝ 2 Q)
        (u_P : Lp ℝ 2 Pμ) (hae : (u_Q : (Fin d → ℂ) → ℝ) =ᵐ[Pμ] (u_P : (Fin d → ℂ) → ℝ)),
        Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq Q
          (Pμ.tilted (fun z ↦ t * X z)) t u_Q) (𝓝[≠] 0) (𝓝 0) →
        Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq Pμ
          (Pμ.tilted (fun z ↦ t * X z)) t u_P) (𝓝[≠] 0) (𝓝 0) := by
      rintro _ rfl u_Q u_P hae ht
      have hu : u_Q = u_P := Lp.ext hae
      rwa [← hu]
    exact hcongr_fn (Pμ.tilted (0 * X ·)) hP0_eq (InformationTheory.tiltedScore X Pμ h0_mem)
      (channelScoreOp μ σ_E h_E v) hscore_ae ht0
  have hpath : ∀ t : ℝ, receivedSignalLaw (WithLp.toLp 2 (μ.ofLp + t • v)) σ_E h_E =
      Pμ.tilted (fun z ↦ t * X z) := fun t ↦ by
    have hvec : WithLp.toLp 2 (μ.ofLp + t • v) = μ + t • WithLp.toLp 2 v := rfl
    rw [hvec]; exact receivedSignalLaw_eq_tilted μ hσ hh v t
  rw [InformationTheory.hasDirectionalScoreAt_iff]
  refine ⟨inferInstance, ?_, ?_⟩
  · filter_upwards [hprob_ev] with t ht
    change IsProbabilityMeasure (receivedSignalLaw (WithLp.toLp 2 (μ.ofLp + t • v)) σ_E h_E)
    rw [hpath t]; exact ht
  · refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    have h_dqm_eq : MeasureTheory.dqmRemainderSq Pμ (Pμ.tilted (fun z ↦ t * X z)) t
          (channelScoreOp μ σ_E h_E v) =
        MeasureTheory.dqmRemainderSq (receivedSignalLaw (WithLp.toLp 2 μ.ofLp) σ_E h_E)
          (receivedSignalLaw (WithLp.toLp 2 (μ.ofLp + t • v)) σ_E h_E) t
          (channelScoreOp μ σ_E h_E v) := by
      rw [hpath t]
    exact congrArg (t⁻¹ ^ 2 * ·) h_dqm_eq

private lemma gaussian_quad_re {d : ℕ} {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0)
    (m : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℂ) :
    (star (z - realToComplexVec m) ⬝ᵥ
      (channelNoiseCov d σ_E h_E)⁻¹ *ᵥ (z - realToComplexVec m)).re =
      (h_E ^ 2 / σ_E ^ 2) * ∑ i : Fin d, (((z i).re - m i) ^ 2 + (z i).im ^ 2) := by
  rw [channelNoiseCov_inv_mulVec hσ hh]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Pi.sub_apply, realToComplexVec_apply,
    Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    zero_mul, sub_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- **Exact squared Hellinger distance** between two equalized complex Gaussian laws with the same
positive-definite covariance `(σ_E² / h_E²) I_d` and means `μ₁, μ₂`:
`sqHellingerDist (receivedSignalLaw μ₁ σ_E h_E) (receivedSignalLaw μ₂ σ_E h_E) =
  1 - exp (- h_E² ‖μ₁ - μ₂‖² / (4 σ_E²))`. -/
theorem sqHellingerDist_receivedSignalLaw {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d))
    {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) :
    InformationTheory.sqHellingerDist
        (receivedSignalLaw μ₁ σ_E h_E) (receivedSignalLaw μ₂ σ_E h_E) =
      1 - Real.exp (-(h_E ^ 2 / (4 * σ_E ^ 2)) * ‖μ₁ - μ₂‖ ^ 2) := by
  have hC : (channelNoiseCov d σ_E h_E).PosDef := posDef_channelNoiseCov d hσ hh
  let P₁ := receivedSignalLaw μ₁ σ_E h_E
  let P₂ := receivedSignalLaw μ₂ σ_E h_E
  let μmid : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (μ₁ + μ₂)
  have hP₁_ac : P₁ ≪ volume := by
    change receivedSignalLaw μ₁ σ_E h_E ≪ volume
    rw [receivedSignalLaw_def, TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hC]
    exact withDensity_absolutelyContinuous _ _
  have hP₂_ac : P₂ ≪ volume := by
    change receivedSignalLaw μ₂ σ_E h_E ≪ volume
    rw [receivedSignalLaw_def, TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hC]
    exact withDensity_absolutelyContinuous _ _
  have hrn₁ : P₁.rnDeriv volume =ᵐ[volume]
      TauCeti.Probability.properComplexGaussianPDF
        (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E) :=
    TauCeti.Probability.rnDeriv_properComplexGaussianMeasure (realToComplexVec μ₁) hC
  have hrn₂ : P₂.rnDeriv volume =ᵐ[volume]
      TauCeti.Probability.properComplexGaussianPDF
        (realToComplexVec μ₂) (channelNoiseCov d σ_E h_E) :=
    TauCeti.Probability.rnDeriv_properComplexGaussianMeasure (realToComplexVec μ₂) hC
  rw [InformationTheory.sqHellingerDist_eq_integral_of_ac hP₁_ac hP₂_ac]
  have hmid_eq : ∀ z : Fin d → ℂ,
      √(TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E) z *
        TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec μ₂) (channelNoiseCov d σ_E h_E) z) =
        Real.exp (-(h_E ^ 2 / (4 * σ_E ^ 2)) * ‖μ₁ - μ₂‖ ^ 2) *
          TauCeti.Probability.properComplexGaussianPDFReal
            (realToComplexVec μmid) (channelNoiseCov d σ_E h_E) z := by
    intro z
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ z hC,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ z hC,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ z hC]
    have hden_pos : 0 < Real.pi ^ Fintype.card (Fin d) * (channelNoiseCov d σ_E h_E).det.re := by
      have hd : 0 < (channelNoiseCov d σ_E h_E).det.re := (Complex.pos_iff.mp hC.det_pos).1
      positivity
    rw [div_mul_div_comm, ← sq, Real.sqrt_div (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
      Real.sqrt_sq hden_pos.le, ← Real.exp_add, ← mul_div_assoc, ← Real.exp_add]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_nat_mul]
    congr 1
    rw [gaussian_quad_re hσ hh μ₁ z, gaussian_quad_re hσ hh μ₂ z, gaussian_quad_re hσ hh μmid z,
      PiLp.norm_sq_eq_of_L2]
    simp only [μmid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    norm_num; ring
  have h_ae : (fun z : Fin d → ℂ ↦
        (√((P₁.rnDeriv volume z).toReal) - √((P₂.rnDeriv volume z).toReal)) ^ 2) =ᵐ[volume]
      fun z ↦ TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E) z +
        TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec μ₂) (channelNoiseCov d σ_E h_E) z -
        2 * √(TauCeti.Probability.properComplexGaussianPDFReal
            (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E) z *
          TauCeti.Probability.properComplexGaussianPDFReal
            (realToComplexVec μ₂) (channelNoiseCov d σ_E h_E) z) := by
    filter_upwards [hrn₁, hrn₂] with z hz1 hz2
    rw [hz1, hz2, TauCeti.Probability.toReal_properComplexGaussianPDF,
      TauCeti.Probability.toReal_properComplexGaussianPDF]
    have hp1 := TauCeti.Probability.properComplexGaussianPDFReal_nonneg (realToComplexVec μ₁)
      (channelNoiseCov d σ_E h_E) z
    have hp2 := TauCeti.Probability.properComplexGaussianPDFReal_nonneg (realToComplexVec μ₂)
      (channelNoiseCov d σ_E h_E) z
    rw [sub_sq, Real.sq_sqrt hp1, Real.sq_sqrt hp2, mul_assoc, ← Real.sqrt_mul hp1]; ring
  have hint1 := TauCeti.Probability.integrable_properComplexGaussianPDFReal
    (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E)
  have hint2 := TauCeti.Probability.integrable_properComplexGaussianPDFReal
    (realToComplexVec μ₂) (channelNoiseCov d σ_E h_E)
  have hint_mid := TauCeti.Probability.integrable_properComplexGaussianPDFReal
    (realToComplexVec μmid) (channelNoiseCov d σ_E h_E)
  have hint_prod : Integrable (fun z : Fin d → ℂ ↦
      √(TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E) z *
        TauCeti.Probability.properComplexGaussianPDFReal
          (realToComplexVec μ₂) (channelNoiseCov d σ_E h_E) z)) volume := by
    simp_rw [hmid_eq]; exact hint_mid.const_mul _
  have hint_main : ∫ z : Fin d → ℂ,
        (√((P₁.rnDeriv volume z).toReal) - √((P₂.rnDeriv volume z).toReal)) ^ 2 ∂volume =
      2 - 2 * Real.exp (-(h_E ^ 2 / (4 * σ_E ^ 2)) * ‖μ₁ - μ₂‖ ^ 2) := by
    let f₁ := TauCeti.Probability.properComplexGaussianPDFReal
      (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E)
    let f₂ := TauCeti.Probability.properComplexGaussianPDFReal
      (realToComplexVec μ₂) (channelNoiseCov d σ_E h_E)
    let f_prod : (Fin d → ℂ) → ℝ := fun z ↦ √(f₁ z * f₂ z)
    calc ∫ z : Fin d → ℂ,
          (√((P₁.rnDeriv volume z).toReal) - √((P₂.rnDeriv volume z).toReal)) ^ 2 ∂volume
        = ∫ z : Fin d → ℂ, (f₁ + f₂) z - (fun w ↦ 2 * f_prod w) z ∂volume :=
          integral_congr_ae h_ae
      _ = ∫ z : Fin d → ℂ, (f₁ + f₂) z ∂volume -
            ∫ z : Fin d → ℂ, 2 * f_prod z ∂volume :=
          integral_sub (hint1.add hint2) (hint_prod.const_mul 2)
      _ = (∫ z : Fin d → ℂ, f₁ z ∂volume + ∫ z : Fin d → ℂ, f₂ z ∂volume) -
            2 * ∫ z : Fin d → ℂ, f_prod z ∂volume := by
          have hadd : ∫ z : Fin d → ℂ, (f₁ + f₂) z ∂volume =
              ∫ z : Fin d → ℂ, f₁ z ∂volume + ∫ z : Fin d → ℂ, f₂ z ∂volume :=
            integral_add hint1 hint2
          rw [hadd, integral_const_mul]
      _ = 2 - 2 * Real.exp (-(h_E ^ 2 / (4 * σ_E ^ 2)) * ‖μ₁ - μ₂‖ ^ 2) := by
          rw [TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one _ hC,
            TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one _ hC]
          have hfp : ∫ z : Fin d → ℂ, f_prod z ∂volume =
              Real.exp (-(h_E ^ 2 / (4 * σ_E ^ 2)) * ‖μ₁ - μ₂‖ ^ 2) := by
            dsimp [f_prod, f₁, f₂]
            simp_rw [hmid_eq]
            rw [integral_const_mul,
              TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one _ hC, mul_one]
          rw [hfp]; ring
  rw [hint_main]
  ring

/-- Quadratic Lipschitz bound for the squared Hellinger distance of `receivedSignalLaw`:
`sqHellingerDist (receivedSignalLaw μ₁ σ_E h_E) (receivedSignalLaw μ₂ σ_E h_E) ≤
  (h_E² / (4 σ_E²)) ‖μ₁ - μ₂‖²`. -/
theorem sqHellingerDist_receivedSignalLaw_le {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d))
    {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) :
    InformationTheory.sqHellingerDist
        (receivedSignalLaw μ₁ σ_E h_E) (receivedSignalLaw μ₂ σ_E h_E) ≤
      (h_E ^ 2 / (4 * σ_E ^ 2)) * ‖μ₁ - μ₂‖ ^ 2 := by
  rw [sqHellingerDist_receivedSignalLaw μ₁ μ₂ hσ hh]
  set x : ℝ := (h_E ^ 2 / (4 * σ_E ^ 2)) * ‖μ₁ - μ₂‖ ^ 2
  have hle : 1 - Real.exp (-x) ≤ x := by linarith [Real.one_sub_le_exp_neg x]
  simpa [x, neg_mul] using hle

private lemma integrable_sqrt_sub_sq_channel {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d))
    {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) :
    Integrable (fun z : Fin d → ℂ ↦
      (√((receivedSignalLaw μ₁ σ_E h_E).rnDeriv volume z |>.toReal) -
        √((receivedSignalLaw μ₂ σ_E h_E).rnDeriv volume z |>.toReal)) ^ 2) volume := by
  have hC := posDef_channelNoiseCov d hσ hh
  let g1 := TauCeti.Probability.properComplexGaussianPDFReal
    (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E)
  let g2 := TauCeti.Probability.properComplexGaussianPDFReal
    (realToComplexVec μ₂) (channelNoiseCov d σ_E h_E)
  have hint1 := TauCeti.Probability.integrable_properComplexGaussianPDFReal
    (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E)
  have hint2 := TauCeti.Probability.integrable_properComplexGaussianPDFReal
    (realToComplexVec μ₂) (channelNoiseCov d σ_E h_E)
  refine ((hint1.add hint2).const_mul 2).mono' ?_ ?_
  · have hm1 : Measurable fun z ↦
        √((receivedSignalLaw μ₁ σ_E h_E).rnDeriv volume z |>.toReal) :=
      Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have hm2 : Measurable fun z ↦
        √((receivedSignalLaw μ₂ σ_E h_E).rnDeriv volume z |>.toReal) :=
      Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
    exact ((hm1.sub hm2).pow_const 2).aestronglyMeasurable
  · filter_upwards [TauCeti.Probability.rnDeriv_properComplexGaussianMeasure
        (realToComplexVec μ₁) hC,
      TauCeti.Probability.rnDeriv_properComplexGaussianMeasure
        (realToComplexVec μ₂) hC] with z hz1 hz2
    have heq : √((receivedSignalLaw μ₁ σ_E h_E).rnDeriv volume z |>.toReal) -
          √((receivedSignalLaw μ₂ σ_E h_E).rnDeriv volume z |>.toReal) =
        √(g1 z) - √(g2 z) := by
      change √((TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ₁)
            (channelNoiseCov d σ_E h_E)).rnDeriv volume z |>.toReal) -
          √((TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ₂)
            (channelNoiseCov d σ_E h_E)).rnDeriv volume z |>.toReal) = _
      rw [hz1, hz2, TauCeti.Probability.toReal_properComplexGaussianPDF,
        TauCeti.Probability.toReal_properComplexGaussianPDF]
    rw [Real.norm_of_nonneg (sq_nonneg _), heq]
    have hg1 : 0 ≤ g1 z := TauCeti.Probability.properComplexGaussianPDFReal_nonneg _ _ _
    have hg2 : 0 ≤ g2 z := TauCeti.Probability.properComplexGaussianPDFReal_nonneg _ _ _
    change (√(g1 z) - √(g2 z)) ^ 2 ≤ 2 * (g1 z + g2 z)
    nlinarith [sq_nonneg (√(g1 z) + √(g2 z)), Real.sq_sqrt hg1, Real.sq_sqrt hg2]

private lemma integrable_dqm_channel {d : ℕ} (μ₁ μ₀ : EuclideanSpace ℝ (Fin d))
    {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) (t : ℝ)
    (u : Lp ℝ 2 (receivedSignalLaw μ₀ σ_E h_E)) :
    Integrable (fun z : Fin d → ℂ ↦
      (√((receivedSignalLaw μ₁ σ_E h_E).rnDeriv volume z |>.toReal) -
        √((receivedSignalLaw μ₀ σ_E h_E).rnDeriv volume z |>.toReal) -
        (t / 2) * u z *
          √((receivedSignalLaw μ₀ σ_E h_E).rnDeriv volume z |>.toReal)) ^ 2) volume := by
  have hC := posDef_channelNoiseCov d hσ hh
  let P₀ := receivedSignalLaw μ₀ σ_E h_E
  let g1 := TauCeti.Probability.properComplexGaussianPDFReal
    (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E)
  let g0 := TauCeti.Probability.properComplexGaussianPDFReal
    (realToComplexVec μ₀) (channelNoiseCov d σ_E h_E)
  have hint1 := TauCeti.Probability.integrable_properComplexGaussianPDFReal
    (realToComplexVec μ₁) (channelNoiseCov d σ_E h_E)
  have hint0 := TauCeti.Probability.integrable_properComplexGaussianPDFReal
    (realToComplexVec μ₀) (channelNoiseCov d σ_E h_E)
  have h_int_u : Integrable (fun z ↦ (P₀.rnDeriv volume z).toReal * (u z) ^ 2) volume := by
    have hae_p0 := TauCeti.Probability.rnDeriv_properComplexGaussianMeasure
      (realToComplexVec μ₀) hC
    have hu2 : Integrable (fun z ↦ (u z) ^ 2) P₀ := (Lp.memLp u).integrable_sq
    rw [show P₀ = volume.withDensity (TauCeti.Probability.properComplexGaussianPDF
        (realToComplexVec μ₀) (channelNoiseCov d σ_E h_E)) from
      TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hC] at hu2
    have hu2' := (integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_properComplexGaussianPDF _ _)
      (ae_of_all _ fun z ↦ (TauCeti.Probability.properComplexGaussianPDF_ne_top _ _ z).lt_top)
      (g := fun z ↦ (u z) ^ 2)).mp hu2
    refine hu2'.congr ?_
    filter_upwards [hae_p0] with z hz
    change ((TauCeti.Probability.properComplexGaussianPDF (realToComplexVec μ₀)
        (channelNoiseCov d σ_E h_E) z).toReal) * (u z) ^ 2 = _
    have hrn : (TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ₀)
        (channelNoiseCov d σ_E h_E)).rnDeriv volume z =
      TauCeti.Probability.properComplexGaussianPDF (realToComplexVec μ₀)
        (channelNoiseCov d σ_E h_E) z := hz
    change _ = (P₀.rnDeriv volume z).toReal * (u z) ^ 2
    rw [show P₀.rnDeriv volume z =
      (TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ₀)
        (channelNoiseCov d σ_E h_E)).rnDeriv volume z from rfl, hrn]
  have hdom := ((hint1.const_mul 3).add (hint0.const_mul 3)).add
    (h_int_u.const_mul (3 * (t / 2) ^ 2))
  refine hdom.mono' ?_ ?_
  · have hm1 : Measurable fun z ↦
        √((receivedSignalLaw μ₁ σ_E h_E).rnDeriv volume z |>.toReal) :=
      Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have hm0 : Measurable fun z ↦ √(P₀.rnDeriv volume z |>.toReal) :=
      Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
    exact (((hm1.sub hm0).sub
      ((measurable_const.mul u.1.measurable).mul hm0)).pow_const 2).aestronglyMeasurable
  · filter_upwards [TauCeti.Probability.rnDeriv_properComplexGaussianMeasure
        (realToComplexVec μ₁) hC,
      TauCeti.Probability.rnDeriv_properComplexGaussianMeasure
        (realToComplexVec μ₀) hC] with z hz1 hz0
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hq1 : (√((receivedSignalLaw μ₁ σ_E h_E).rnDeriv volume z |>.toReal)) ^ 2 = g1 z := by
      change (√((TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ₁)
            (channelNoiseCov d σ_E h_E)).rnDeriv volume z |>.toReal)) ^ 2 = g1 z
      rw [hz1, TauCeti.Probability.toReal_properComplexGaussianPDF,
        Real.sq_sqrt (TauCeti.Probability.properComplexGaussianPDFReal_nonneg _ _ _)]
    have hp0_sq : (√(P₀.rnDeriv volume z |>.toReal)) ^ 2 = (P₀.rnDeriv volume z).toReal :=
      Real.sq_sqrt ENNReal.toReal_nonneg
    have hp0_eq : (P₀.rnDeriv volume z).toReal = g0 z := by
      change ((TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ₀)
            (channelNoiseCov d σ_E h_E)).rnDeriv volume z).toReal = g0 z
      rw [hz0, TauCeti.Probability.toReal_properComplexGaussianPDF]
    set q := √((receivedSignalLaw μ₁ σ_E h_E).rnDeriv volume z |>.toReal)
    set p := √(P₀.rnDeriv volume z |>.toReal)
    set c := (t / 2) * u z * p
    have hc2 : c ^ 2 = (t / 2) ^ 2 * ((P₀.rnDeriv volume z).toReal * (u z) ^ 2) := by
      calc c ^ 2 = (t / 2) ^ 2 * (u z) ^ 2 * p ^ 2 := by ring
        _ = (t / 2) ^ 2 * ((P₀.rnDeriv volume z).toReal * (u z) ^ 2) := by rw [hp0_sq]; ring
    change (q - p - c) ^ 2 ≤
      3 * g1 z + 3 * g0 z + 3 * (t / 2) ^ 2 * ((P₀.rnDeriv volume z).toReal * (u z) ^ 2)
    nlinarith [sq_nonneg (q + p), sq_nonneg (q + c), sq_nonneg (p - c), hq1, hp0_sq, hp0_eq, hc2]

/-- **Nonlinear Fréchet chain rule for `receivedSignalLaw`**: if
`φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)` is Fréchet-differentiable at `θ` (`HasFDerivAt φ D θ`),
then `x ↦ receivedSignalLaw (φ x) σ_E h_E` admits continuous linear score operator
`(channelScoreOp (φ θ) σ_E h_E).comp` composed with `(EuclideanSpace.equiv (Fin d) ℝ)` and `D`
at `θ`. -/
theorem hasLinearScoreOpAt_receivedSignalLaw_comp {d : ℕ}
    {φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)}
    {D : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)} {θ : Fin d → ℝ}
    (hφ : HasFDerivAt φ D θ) {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) :
    InformationTheory.HasLinearScoreOpAt
      (fun x : Fin d → ℝ ↦ receivedSignalLaw (φ x) σ_E h_E) θ
      ((channelScoreOp (φ θ) σ_E h_E).comp
        ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp D)) := by
  have hC : (channelNoiseCov d σ_E h_E).PosDef := posDef_channelNoiseCov d hσ hh
  let A : (Fin d → ℝ) →L[ℝ] Fin d → ℝ :=
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp D
  have hlin := hasLinearScoreOpAt_receivedSignalLaw (φ θ) hσ hh
  rw [InformationTheory.hasLinearScoreOpAt_iff]
  intro v
  rw [InformationTheory.hasDirectionalScoreAt_iff]
  refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  let P₀ : Measure (Fin d → ℂ) := receivedSignalLaw (φ θ) σ_E h_E
  let Q_lin : ℝ → Measure (Fin d → ℂ) :=
    fun t ↦ receivedSignalLaw (WithLp.toLp 2 ((φ θ).ofLp + t • A v)) σ_E h_E
  let Q_nonlin : ℝ → Measure (Fin d → ℂ) := fun t ↦ receivedSignalLaw (φ (θ + t • v)) σ_E h_E
  let u : Lp ℝ 2 P₀ := channelScoreOp (φ θ) σ_E h_E (A v)
  have h_lin_dir := (InformationTheory.hasLinearScoreOpAt_iff.mp hlin) (A v)
  have h_lin_tend : Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ (Q_lin t) t u)
      (𝓝[≠] 0) (𝓝 0) :=
    (InformationTheory.hasDirectionalScoreAt_iff.mp h_lin_dir).2.2
  have h_hell_tend : Tendsto
      (fun t : ℝ ↦ t⁻¹ ^ 2 * InformationTheory.sqHellingerDist (Q_nonlin t) (Q_lin t))
      (𝓝[≠] 0) (𝓝 0) := by
    have hpath : HasDerivAt (fun t : ℝ ↦ φ (θ + t • v)) (D v) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
      have hφ0 : HasFDerivAt φ D (θ + (0 : ℝ) • v) := by simpa using hφ
      simpa [Function.comp_def] using (hφ0.comp 0 hline.hasFDerivAt).hasDerivAt
    have hlittle : Tendsto
        (fun t : ℝ ↦ ‖t⁻¹ • (φ (θ + t • v) - φ θ - t • D v)‖) (𝓝[≠] 0) (𝓝 0) := by
      have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (θ + t • v) - φ θ)) (𝓝[≠] 0) (𝓝 (D v)) := by
        simpa only [zero_add, zero_smul, add_zero] using hpath.tendsto_slope_zero
      have hsub : Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (θ + t • v) - φ θ) - D v) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [sub_self] using hsl.sub (tendsto_const_nhds (x := D v))
      have hnorm : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (φ (θ + t • v) - φ θ) - D v‖)
          (𝓝[≠] 0) (𝓝 0) := by
        simpa only [norm_zero] using hsub.norm
      refine hnorm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h1 : t⁻¹ • (φ (θ + t • v) - φ θ) - D v =
          t⁻¹ • (φ (θ + t • v) - φ θ - t • D v) := by
        rw [smul_sub t⁻¹ (φ (θ + t • v) - φ θ) (t • D v), smul_smul, inv_mul_cancel₀ ht,
          one_smul]
      rw [h1]
    have hupper : Tendsto (fun t : ℝ ↦ (h_E ^ 2 / (4 * σ_E ^ 2)) *
          ‖t⁻¹ • (φ (θ + t • v) - φ θ - t • D v)‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using
        (hlittle.pow 2).const_mul (h_E ^ 2 / (4 * σ_E ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦
        mul_nonneg (sq_nonneg _) (InformationTheory.sqHellingerDist_nonneg _ _)) ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    have hdiff_eq : φ (θ + t • v) - WithLp.toLp 2 ((φ θ).ofLp + t • A v) =
        φ (θ + t • v) - φ θ - t • D v := by
      ext i
      change (φ (θ + t • v) i - ((φ θ).ofLp i + t * (D v) i)) =
        (φ (θ + t • v) i - φ θ i) - t * (D v) i
      ring
    have hle := sqHellingerDist_receivedSignalLaw_le
      (φ (θ + t • v)) (WithLp.toLp 2 ((φ θ).ofLp + t • A v)) hσ hh
    rw [hdiff_eq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg t⁻¹)
    refine hmul.trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hbound : ∀ t : ℝ, MeasureTheory.dqmRemainderSq P₀ (Q_nonlin t) t u ≤
      4 * InformationTheory.sqHellingerDist (Q_nonlin t) (Q_lin t) +
        2 * MeasureTheory.dqmRemainderSq P₀ (Q_lin t) t u := fun t ↦ by
    have hP₀_ac : P₀ ≪ volume := by
      change receivedSignalLaw (φ θ) σ_E h_E ≪ volume
      rw [receivedSignalLaw_def,
        TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hC]
      exact withDensity_absolutelyContinuous _ _
    have hQ1_ac : Q_nonlin t ≪ volume := by
      change receivedSignalLaw (φ (θ + t • v)) σ_E h_E ≪ volume
      rw [receivedSignalLaw_def,
        TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hC]
      exact withDensity_absolutelyContinuous _ _
    have hQ2_ac : Q_lin t ≪ volume := by
      change receivedSignalLaw (WithLp.toLp 2 ((φ θ).ofLp + t • A v)) σ_E h_E ≪ volume
      rw [receivedSignalLaw_def,
        TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hC]
      exact withDensity_absolutelyContinuous _ _
    rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hP₀_ac hQ1_ac t u,
      MeasureTheory.dqmRemainderSq_eq_integral_of_ac hP₀_ac hQ2_ac t u,
      InformationTheory.sqHellingerDist_eq_integral_of_ac hQ1_ac hQ2_ac]
    have hint1 := integrable_sqrt_sub_sq_channel
      (φ (θ + t • v)) (WithLp.toLp 2 ((φ θ).ofLp + t • A v)) hσ hh
    have hint2 := integrable_dqm_channel
      (WithLp.toLp 2 ((φ θ).ofLp + t • A v)) (φ θ) hσ hh t u
    have hint0 := integrable_dqm_channel (φ (θ + t • v)) (φ θ) hσ hh t u
    let g1 : (Fin d → ℂ) → ℝ := fun z ↦
      (√((Q_nonlin t).rnDeriv volume z |>.toReal) - √((Q_lin t).rnDeriv volume z |>.toReal)) ^ 2
    let g2 : (Fin d → ℂ) → ℝ := fun z ↦
      (√((Q_lin t).rnDeriv volume z |>.toReal) - √(P₀.rnDeriv volume z |>.toReal) -
        (t / 2) * u z * √(P₀.rnDeriv volume z |>.toReal)) ^ 2
    have hpt : ∀ z : Fin d → ℂ,
        (√((Q_nonlin t).rnDeriv volume z |>.toReal) - √(P₀.rnDeriv volume z |>.toReal) -
          (t / 2) * u z * √(P₀.rnDeriv volume z |>.toReal)) ^ 2 ≤
          2 * g1 z + 2 * g2 z := fun z ↦ by
      set a := √((Q_nonlin t).rnDeriv volume z |>.toReal) - √((Q_lin t).rnDeriv volume z |>.toReal)
      set b := √((Q_lin t).rnDeriv volume z |>.toReal) - √(P₀.rnDeriv volume z |>.toReal) -
        (t / 2) * u z * √(P₀.rnDeriv volume z |>.toReal)
      have heq : √((Q_nonlin t).rnDeriv volume z |>.toReal) - √(P₀.rnDeriv volume z |>.toReal) -
          (t / 2) * u z * √(P₀.rnDeriv volume z |>.toReal) = a + b := by dsimp [a, b]; ring
      rw [heq]; change (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2; nlinarith [sq_nonneg (a - b)]
    have hint_le : ∫ z : Fin d → ℂ, (√((Q_nonlin t).rnDeriv volume z |>.toReal) -
          √(P₀.rnDeriv volume z |>.toReal) -
          (t / 2) * u z * √(P₀.rnDeriv volume z |>.toReal)) ^ 2 ∂volume ≤
        ∫ z : Fin d → ℂ, 2 * g1 z + 2 * g2 z ∂volume :=
      integral_mono hint0 ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
    have hint_add : ∫ z : Fin d → ℂ, 2 * g1 z + 2 * g2 z ∂volume =
        2 * ∫ z : Fin d → ℂ, g1 z ∂volume + 2 * ∫ z : Fin d → ℂ, g2 z ∂volume := by
      calc ∫ z : Fin d → ℂ, 2 * g1 z + 2 * g2 z ∂volume
          = ∫ z : Fin d → ℂ, (fun w ↦ 2 * g1 w) z + (fun w ↦ 2 * g2 w) z ∂volume := rfl
        _ = ∫ z : Fin d → ℂ, 2 * g1 z ∂volume + ∫ z : Fin d → ℂ, 2 * g2 z ∂volume :=
            integral_add (hint1.const_mul 2) (hint2.const_mul 2)
        _ = 2 * ∫ z : Fin d → ℂ, g1 z ∂volume + 2 * ∫ z : Fin d → ℂ, g2 z ∂volume := by
            rw [integral_const_mul, integral_const_mul]
    have hle' := hint_le.trans_eq hint_add
    change ∫ z : Fin d → ℂ, (√((Q_nonlin t).rnDeriv volume z |>.toReal) -
          √(P₀.rnDeriv volume z |>.toReal) -
          (t / 2) * u z * √(P₀.rnDeriv volume z |>.toReal)) ^ 2 ∂volume ≤
        4 * (1 / 2 * ∫ z : Fin d → ℂ, g1 z ∂volume) +
          2 * ∫ z : Fin d → ℂ, g2 z ∂volume
    linarith
  have hsum_lim : Tendsto (fun t : ℝ ↦
      4 * (t⁻¹ ^ 2 * InformationTheory.sqHellingerDist (Q_nonlin t) (Q_lin t)) +
        2 * (t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ (Q_lin t) t u))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (h_hell_tend.const_mul 4).add (h_lin_tend.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _))
    (Eventually.of_forall fun t ↦ by
      calc t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ (Q_nonlin t) t u
          ≤ t⁻¹ ^ 2 * (4 * InformationTheory.sqHellingerDist (Q_nonlin t) (Q_lin t) +
              2 * MeasureTheory.dqmRemainderSq P₀ (Q_lin t) t u) :=
            mul_le_mul_of_nonneg_left (hbound t) (sq_nonneg _)
        _ = 4 * (t⁻¹ ^ 2 * InformationTheory.sqHellingerDist (Q_nonlin t) (Q_lin t)) +
              2 * (t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ (Q_lin t) t u) := by ring)

private lemma variance_re_dotProduct_channel {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {σ_E h_E : ℝ} (hC : (channelNoiseCov d σ_E h_E).PosSemidef) (q : Fin d → ℂ) :
    ProbabilityTheory.variance (fun z : Fin d → ℂ ↦ (star q ⬝ᵥ z).re)
        (receivedSignalLaw μ σ_E h_E) =
      (star q ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ q).re / 2 := by
  have hmap := TauCeti.Probability.map_re_dotProduct_properComplexGaussianMeasure
    (realToComplexVec μ) q hC
  have hcov_nn : 0 ≤ (star q ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ q).re / 2 := by
    have h0 := hC.dotProduct_mulVec_nonneg q
    rw [Complex.nonneg_iff] at h0; linarith
  have hvar_id : ProbabilityTheory.variance (id : ℝ → ℝ)
      (gaussianReal (star q ⬝ᵥ realToComplexVec μ).re
        ((star q ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ q).re / 2).toNNReal) =
      (star q ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ q).re / 2 := by
    rw [variance_id_gaussianReal]; exact Real.coe_toNNReal _ hcov_nn
  change ProbabilityTheory.variance (fun z : Fin d → ℂ ↦ (star q ⬝ᵥ z).re)
      (TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
        (channelNoiseCov d σ_E h_E)) = _
  rw [← hvar_id, ← hmap]
  have hm : Measurable (fun z : Fin d → ℂ ↦ (star q ⬝ᵥ z).re) := by fun_prop
  exact (variance_map aemeasurable_id hm.aemeasurable).symm

/-- Real-coordinate covariance identity under `receivedSignalLaw μ σ_E h_E`:
`∫ z, ((z i).re - μ i) * ((z j).re - μ j) ∂(receivedSignalLaw μ σ_E h_E) =
  δ_{ij} (σ_E² / (2 h_E²))`. -/
theorem integral_re_sub_mul_re_sub_receivedSignalLaw {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ_E h_E : ℝ) (i j : Fin d) :
    ∫ z : Fin d → ℂ, ((z i).re - μ i) * ((z j).re - μ j) ∂(receivedSignalLaw μ σ_E h_E) =
      if i = j then σ_E ^ 2 / (2 * h_E ^ 2) else 0 := by
  have hC : (channelNoiseCov d σ_E h_E).PosSemidef := posSemidef_channelNoiseCov d σ_E h_E
  let Pμ := receivedSignalLaw μ σ_E h_E
  let e_i : Fin d → ℂ := Pi.single i 1
  let e_j : Fin d → ℂ := Pi.single j 1
  let L_i : (Fin d → ℂ) →L[ℝ] ℝ :=
    (Complex.reCLM : ℂ →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℝ] ℂ)
  let L_j : (Fin d → ℂ) →L[ℝ] ℝ :=
    (Complex.reCLM : ℂ →L[ℝ] ℝ).comp (ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℝ] ℂ)
  have hLi_re : ∀ z : Fin d → ℂ, L_i z = (star e_i ⬝ᵥ z).re := fun z ↦ by
    simp [L_i, e_i, dotProduct, Pi.single_apply, Complex.reCLM_apply]
  have hLj_re : ∀ z : Fin d → ℂ, L_j z = (star e_j ⬝ᵥ z).re := fun z ↦ by
    simp [L_j, e_j, dotProduct, Pi.single_apply, Complex.reCLM_apply]
  have hcov : covariance L_i L_j Pμ =
      (Complex.re ((star e_i ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_j)) / 2) := by
    have hLij : (fun z : Fin d → ℂ ↦ L_i z + L_j z) =
        fun z ↦ (star (e_i + e_j) ⬝ᵥ z).re := by
      ext z; rw [hLi_re, hLj_re]; simp [dotProduct, star_add, add_mul, Finset.sum_add_distrib]
    have hvar_add := hLij ▸ variance_re_dotProduct_channel μ hC (e_i + e_j)
    have hvar_i : ProbabilityTheory.variance L_i Pμ =
        ((star e_i ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_i).re / 2) := by
      have hfun_i : (L_i : (Fin d → ℂ) → ℝ) = fun z ↦ (star e_i ⬝ᵥ z).re := funext hLi_re
      change ProbabilityTheory.variance (L_i : (Fin d → ℂ) → ℝ) (receivedSignalLaw μ σ_E h_E) = _
      rw [hfun_i]; exact variance_re_dotProduct_channel μ hC e_i
    have hvar_j : ProbabilityTheory.variance L_j Pμ =
        ((star e_j ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_j).re / 2) := by
      have hfun_j : (L_j : (Fin d → ℂ) → ℝ) = fun z ↦ (star e_j ⬝ᵥ z).re := funext hLj_re
      change ProbabilityTheory.variance (L_j : (Fin d → ℂ) → ℝ) (receivedSignalLaw μ σ_E h_E) = _
      rw [hfun_j]; exact variance_re_dotProduct_channel μ hC e_j
    have hi_lp : MemLp L_i 2 Pμ :=
      (Complex.reCLM : ℂ →L[ℝ] ℝ).comp_memLp'
        (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ i 2 (by simp))
    have hj_lp : MemLp L_j 2 Pμ :=
      (Complex.reCLM : ℂ →L[ℝ] ℝ).comp_memLp'
        (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ j 2 (by simp))
    have hpol := variance_add hi_lp hj_lp
    have hcross : (star (e_i + e_j) ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ (e_i + e_j)).re =
        (star e_i ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_i).re +
          (star e_j ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_j).re +
          2 * (star e_i ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_j).re := by
      have hsymm : (star e_j ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_i).re =
          (star e_i ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_j).re := by
        have hstar : star (star e_i ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_j) =
            star e_j ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_i := by
          rw [hC.isHermitian.star_dotProduct_mulVec_comm]
        rw [← Complex.conj_re (star e_i ⬝ᵥ channelNoiseCov d σ_E h_E *ᵥ e_j), ← Complex.star_def,
          hstar]
      simp only [star_add, add_dotProduct, Matrix.mulVec_add, dotProduct_add, Complex.add_re]
      linarith
    have hvar_add' : ProbabilityTheory.variance ((L_i : (Fin d → ℂ) → ℝ) + (L_j : (Fin d → ℂ) → ℝ))
        Pμ = ProbabilityTheory.variance (fun z : Fin d → ℂ ↦ L_i z + L_j z) Pμ := rfl
    rw [hvar_add', hvar_add, hvar_i, hvar_j, hcross] at hpol; linarith
  have hid_int : Integrable id (TauCeti.Probability.properComplexGaussianMeasure
      (realToComplexVec μ) (channelNoiseCov d σ_E h_E)) :=
    (ProbabilityTheory.IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
  have hid := TauCeti.Probability.integral_id_properComplexGaussianMeasure
    (realToComplexVec μ) (channelNoiseCov d σ_E h_E)
  have hmean_i : ∫ z : Fin d → ℂ, L_i z ∂Pμ = μ i := by
    have h1 := L_i.integral_comp_comm hid_int
    change ∫ z : Fin d → ℂ, L_i z ∂Pμ =
      L_i (∫ z : Fin d → ℂ, z ∂TauCeti.Probability.properComplexGaussianMeasure
        (realToComplexVec μ) (channelNoiseCov d σ_E h_E)) at h1
    rw [h1, hid]; rfl
  have hmean_j : ∫ z : Fin d → ℂ, L_j z ∂Pμ = μ j := by
    have h1 := L_j.integral_comp_comm hid_int
    change ∫ z : Fin d → ℂ, L_j z ∂Pμ =
      L_j (∫ z : Fin d → ℂ, z ∂TauCeti.Probability.properComplexGaussianMeasure
        (realToComplexVec μ) (channelNoiseCov d σ_E h_E)) at h1
    rw [h1, hid]; rfl
  change ∫ z : Fin d → ℂ, (L_i z - μ i) * (L_j z - μ j) ∂Pμ = _
  rw [← hmean_i, ← hmean_j]
  change covariance L_i L_j Pμ = _
  rw [hcov]
  simp only [channelNoiseCov_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Pi.star_apply, RCLike.star_def, e_i, e_j, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    have hsum_i : (∑ x : Fin d, (starRingEnd ℂ) (if x = i then (1 : ℂ) else 0) *
        (((σ_E ^ 2 / h_E ^ 2 : ℝ) : ℂ) * if x = i then 1 else 0)) =
        ((σ_E ^ 2 / h_E ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [hxi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_i, Complex.ofReal_re]; ring
  · have hsum0 : (∑ x : Fin d, (starRingEnd ℂ) (if x = i then (1 : ℂ) else 0) *
        (((σ_E ^ 2 / h_E ^ 2 : ℝ) : ℂ) * if x = j then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxi : x = i
      · subst hxi; simp [hij]
      · simp [hxi]
    rw [hsum0, Complex.zero_re, zero_div]

/-- **Slepian–Bangs Fisher Information Matrix** for the uncoded equalized complex Gaussian channel:
`fisherMatrix (channelScoreOp μ σ_E h_E) = (2 * h_E² / σ_E²) • 1` whenever `σ_E ≠ 0` and
`h_E ≠ 0`. -/
theorem fisherMatrix_receivedSignalLaw {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) :
    InformationTheory.fisherMatrix (channelScoreOp μ σ_E h_E) =
      (2 * h_E ^ 2 / σ_E ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rw [InformationTheory.fisherMatrix_apply_eq_integral, channelScoreOp_single,
    channelScoreOp_single]
  have hae : (fun z : Fin d → ℂ ↦
        (channelScoreCoord μ σ_E h_E i : (Fin d → ℂ) → ℝ) z *
          (channelScoreCoord μ σ_E h_E j : (Fin d → ℂ) → ℝ) z) =ᵐ[receivedSignalLaw μ σ_E h_E]
      fun z ↦ (2 * h_E ^ 2 / σ_E ^ 2) ^ 2 * (((z i).re - μ i) * ((z j).re - μ j)) := by
    filter_upwards [channelScoreCoord_ae_eq μ σ_E h_E i,
      channelScoreCoord_ae_eq μ σ_E h_E j] with z hi hj
    rw [hi, hj]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_re_sub_mul_re_sub_receivedSignalLaw μ σ_E h_E i j]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · field_simp [hσ, hh]
  · simp

/-- Continuous linear score operator for the static-shift signal model
`x ↦ receivedSignalLaw (shiftedDiff u γ (WithLp.toLp 2 x)) σ_E h_E` at `δ.ofLp`. -/
def eveStaticScoreOp {d : ℕ} (σ_E h_E : ℝ) (u γ δ : EuclideanSpace ℝ (Fin d)) :
    (Fin d → ℝ) →L[ℝ] Lp ℝ 2 (receivedSignalLaw (shiftedDiff u γ δ) σ_E h_E) :=
  (channelScoreOp (shiftedDiff u γ δ) σ_E h_E).comp
    (Matrix.mulVecLin (shiftMatrix u γ)).toContinuousLinearMap

/-- Definitional formula for `eveStaticScoreOp`. -/
theorem eveStaticScoreOp_def {d : ℕ} (σ_E h_E : ℝ) (u γ δ : EuclideanSpace ℝ (Fin d)) :
    eveStaticScoreOp σ_E h_E u γ δ =
      (channelScoreOp (shiftedDiff u γ δ) σ_E h_E).comp
        (Matrix.mulVecLin (shiftMatrix u γ)).toContinuousLinearMap := rfl

/-- Measure-theoretic quadratic-mean score regularity of Eve's static-shift signal model:
`x ↦ receivedSignalLaw (shiftedDiff u γ (WithLp.toLp 2 x)) σ_E h_E` admits `eveStaticScoreOp` at
`δ.ofLp` whenever `σ_E ≠ 0` and `h_E ≠ 0`. -/
theorem hasLinearScoreOpAt_eveStaticSignal {d : ℕ} {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0)
    (u γ δ : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.HasLinearScoreOpAt
      (fun x : Fin d → ℝ ↦ receivedSignalLaw (shiftedDiff u γ (WithLp.toLp 2 x)) σ_E h_E)
      δ.ofLp (eveStaticScoreOp σ_E h_E u γ δ) := by
  let A : (Fin d → ℝ) →L[ℝ] Fin d → ℝ :=
    (Matrix.mulVecLin (shiftMatrix u γ)).toContinuousLinearMap
  let eTo : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  let eFrom : EuclideanSpace ℝ (Fin d) →L[ℝ] Fin d → ℝ :=
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun x ↦ shiftedDiff u γ (eTo x)
  let D : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) := eTo.comp A
  have hφ_fderiv : HasFDerivAt φ D δ.ofLp := by
    let T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (Matrix.toEuclideanLin (shiftMatrix u γ)).toContinuousLinearMap.comp eTo
    have hT_eq : ∀ x : Fin d → ℝ, φ x = T x := fun x ↦ by
      simp only [φ, T, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
      exact (toEuclideanLin_shiftMatrix_apply u γ (eTo x)).symm
    have hD_eq : T = D := by
      ext x i
      have h1 : (T x).ofLp i = (shiftedDiff u γ (eTo x)).ofLp i :=
        congrFun (congrArg WithLp.ofLp (hT_eq x).symm) i
      have h2 : (D x).ofLp i = (shiftMatrix u γ *ᵥ x) i := rfl
      have h3 : (shiftedDiff u γ (eTo x)).ofLp i = (shiftMatrix u γ *ᵥ x) i := by
        have hmul := congrFun (congrArg WithLp.ofLp
          (toEuclideanLin_shiftMatrix_apply u γ (eTo x))) i
        exact hmul.symm.trans rfl
      exact h1.trans (h3.trans h2.symm)
    have hfd := T.hasFDerivAt (x := δ.ofLp)
    rw [hD_eq] at hfd
    exact hfd.congr_of_eventuallyEq (Eventually.of_forall hT_eq)
  have hmain := hasLinearScoreOpAt_receivedSignalLaw_comp hφ_fderiv hσ hh
  rw [InformationTheory.hasLinearScoreOpAt_iff] at hmain ⊢
  intro v
  exact hmain v

/-- **Static-shift Fisher Information Matrix identity**:
`fisherMatrix (eveStaticScoreOp σ_E h_E u γ δ) = modShiftFIM σ_E h_E u γ =
  (2 h_E² / σ_E²) • (Sᵀ S)`. -/
theorem fisherMatrix_eveStaticSignal_eq_modShiftFIM {d : ℕ} {σ_E h_E : ℝ}
    (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) (u γ δ : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.fisherMatrix (eveStaticScoreOp σ_E h_E u γ δ) = modShiftFIM σ_E h_E u γ := by
  rw [eveStaticScoreOp_def, InformationTheory.fisherMatrix_comp_mulVecLin,
    fisherMatrix_receivedSignalLaw (shiftedDiff u γ δ) hσ hh, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, modShiftFIM_def]

/-- Continuous linear score operator for Eve's state-dependent shifted signal model
`x ↦ receivedSignalLaw (shiftedDiff u (h (WithLp.toLp 2 x)) (WithLp.toLp 2 x)) σ_E h_E`
at `δ.ofLp`, constructed from `channelScoreOp` and the Fréchet derivative of
`z ↦ shiftedDiff u (h z) z`. -/
def eveDynamicScoreOp {d : ℕ} (σ_E h_E : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ : EuclideanSpace ℝ (Fin d)) :
    (Fin d → ℝ) →L[ℝ] Lp ℝ 2 (receivedSignalLaw (shiftedDiff u (h δ) δ) σ_E h_E) :=
  (channelScoreOp (shiftedDiff u (h δ) δ) σ_E h_E).comp
    (Matrix.mulVecLin (jacobianMatrix (fun x ↦ shiftedDiff u (h x) x) δ)).toContinuousLinearMap

/-- Definitional formula for `eveDynamicScoreOp`. -/
theorem eveDynamicScoreOp_def {d : ℕ} (σ_E h_E : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ : EuclideanSpace ℝ (Fin d)) :
    eveDynamicScoreOp σ_E h_E u h δ =
      (channelScoreOp (shiftedDiff u (h δ) δ) σ_E h_E).comp
        (Matrix.mulVecLin
          (jacobianMatrix (fun x ↦ shiftedDiff u (h x) x) δ)).toContinuousLinearMap := rfl

/-- Measure-theoretic quadratic-mean score regularity of Eve's dynamic-shift signal model
`x ↦ receivedSignalLaw (shiftedDiff u (h (WithLp.toLp 2 x)) (WithLp.toLp 2 x)) σ_E h_E`
at `δ.ofLp` whenever `h` is Fréchet-differentiable at `δ`, `σ_E ≠ 0`, and `h_E ≠ 0`. -/
theorem hasLinearScoreOpAt_eveDynamicSignal {d : ℕ} {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0)
    (u : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ h δ) :
    InformationTheory.HasLinearScoreOpAt
      (fun x : Fin d → ℝ ↦
        receivedSignalLaw (shiftedDiff u (h (WithLp.toLp 2 x)) (WithLp.toLp 2 x)) σ_E h_E)
      δ.ofLp (eveDynamicScoreOp σ_E h_E u h δ) := by
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ shiftedDiff u (h x) x
  have hψ_diff : DifferentiableAt ℝ ψ δ := by
    have hinner : DifferentiableAt ℝ (fun x ↦ ⟪h x, x⟫_ℝ) δ := hdiff.inner ℝ differentiableAt_id
    exact differentiableAt_id.add (hinner.smul_const u)
  let eTo : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  let eFrom : EuclideanSpace ℝ (Fin d) →L[ℝ] Fin d → ℝ :=
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun x ↦ ψ (eTo x)
  have hφ_fderiv : HasFDerivAt φ ((fderiv ℝ ψ δ).comp eTo) δ.ofLp := by
    have heTo_δ : eTo δ.ofLp = δ := rfl
    have h1 := hψ_diff.hasFDerivAt
    rw [← heTo_δ] at h1
    exact h1.comp δ.ofLp eTo.hasFDerivAt
  have hcomp_lin :
      (eFrom.comp ((fderiv ℝ ψ δ).comp eTo)) =
        (Matrix.mulVecLin (jacobianMatrix ψ δ)).toContinuousLinearMap := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, eFrom, eTo]
    exact (congrFun (jacobianMatrix_mulVec ψ δ (eTo v)) i).symm
  have hmain := hasLinearScoreOpAt_receivedSignalLaw_comp hφ_fderiv hσ hh
  have heq_op : (channelScoreOp (φ δ.ofLp) σ_E h_E).comp
      (eFrom.comp ((fderiv ℝ ψ δ).comp eTo)) =
      eveDynamicScoreOp σ_E h_E u h δ := by
    rw [eveDynamicScoreOp_def, ← hcomp_lin]; rfl
  rw [← heq_op]; exact hmain

/-- General dynamic-shift Fisher Information Matrix identity: for any Fréchet-differentiable shift
map `h` at `δ`, `fisherMatrix (eveDynamicScoreOp σ_E h_E u h δ) = (2 h_E² / σ_E²) • (Jᵀ J)` where
`J = jacobianMatrix (fun x ↦ shiftedDiff u (h x) x) δ`. -/
theorem fisherMatrix_eveDynamicSignal {d : ℕ} {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0)
    (u : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u h δ) =
      (2 * h_E ^ 2 / σ_E ^ 2) •
        ((jacobianMatrix (fun x ↦ shiftedDiff u (h x) x) δ)ᵀ *
          jacobianMatrix (fun x ↦ shiftedDiff u (h x) x) δ) := by
  rw [eveDynamicScoreOp_def, InformationTheory.fisherMatrix_comp_mulVecLin,
    fisherMatrix_receivedSignalLaw (shiftedDiff u (h δ) δ) hσ hh, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]

/-- Exact characterization of when the dynamic-shift Jacobian equals the static shift matrix
`shiftMatrix u (h δ)`: when `u ≠ 0` and `h` is differentiable at `δ`,
`jacobianMatrix (fun x ↦ shiftedDiff u (h x) x) δ = shiftMatrix u (h δ) ↔
  Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0`. -/
theorem jacobianMatrix_shiftedDiff_eq_shiftMatrix_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ h δ) :
    jacobianMatrix (fun x ↦ shiftedDiff u (h x) x) δ = shiftMatrix u (h δ) ↔
      Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0 := by
  rw [jacobianMatrix_shiftedDiff u hdiff]
  constructor
  · intro heq
    have hzero : Matrix.replicateCol Unit u.ofLp *
        Matrix.replicateRow Unit (Matrix.vecMul δ.ofLp (jacobianMatrix h δ)) = 0 := by
      simpa using sub_eq_zero.mpr heq
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u i₀ ≠ 0 := by
      by_contra hno; push Not at hno; exact hu (PiLp.ext hno)
    ext j
    have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i₀ j) hzero
    simp only [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.zero_apply,
      mul_eq_zero] at hij
    exact hij.resolve_left hi₀
  · intro hvec; rw [hvec]; simp

/-- **Dynamic-shift FIM invariance**: if `h` is Fréchet-differentiable at `δ` and satisfies the
radial Jacobian orthogonality condition `Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0`
(`δᵀ ∇ h(δ) = 0`), then Eve's dynamic-shift Fisher Information Matrix at `δ` is unchanged and equals
`modShiftFIM σ_E h_E u (h δ)`. -/
theorem modShiftFIM_dynamic_eq_of_pde {d : ℕ} {σ_E h_E : ℝ} (hσ : σ_E ≠ 0) (hh : h_E ≠ 0)
    (u : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ h δ)
    (hpde : Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0) :
    InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u h δ) =
      modShiftFIM σ_E h_E u (h δ) := by
  rw [fisherMatrix_eveDynamicSignal hσ hh u h δ, jacobianMatrix_shiftedDiff u hdiff, hpde]
  simp [modShiftFIM_def]

/-- **Dynamic-shift FIM singularity characterization**: under
`Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0`, for `σ_E ≠ 0` and `h_E ≠ 0`, the dynamic-shift FIM
`fisherMatrix (eveDynamicScoreOp σ_E h_E u h δ)` is singular if and only if `⟪h δ, u⟫_ℝ = -1`. -/
theorem dynamic_modShiftFIM_singular_iff_of_pde {d : ℕ} {σ_E h_E : ℝ}
    (hσ : σ_E ≠ 0) (hh : h_E ≠ 0) (u : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ h δ)
    (hpde : Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0) :
    (InformationTheory.fisherMatrix (eveDynamicScoreOp σ_E h_E u h δ)).det = 0 ↔
      ⟪h δ, u⟫_ℝ = -1 := by
  rw [modShiftFIM_dynamic_eq_of_pde hσ hh u hdiff hpde, modShiftFIM_singular_iff hσ hh]

/-- **Lagrange-multiplier / manifold-tangent bridge**: if `h` is differentiable at `δ`, locally
maps into the intersection of a hyperplane `⟪h x, u⟫_ℝ = c₁` and a sphere `‖h x‖ ^ 2 = c₂` near
`δ`, and `δ` lies in `span {u, h δ}` (as at any KKT stationarity point of `max ⟪h, δ⟫_ℝ` subject
to `⟪h, u⟫_ℝ = c₁` and `‖h‖² = c₂`), then `Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0`. -/
theorem vecMul_jacobianMatrix_eq_zero_of_constraints {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ h δ)
    {c₁ c₂ : ℝ}
    (hlin : (fun x ↦ ⟪h x, u⟫_ℝ) =ᶠ[𝓝 δ] fun _ ↦ c₁)
    (hsph : (fun x ↦ ‖h x‖ ^ 2) =ᶠ[𝓝 δ] fun _ ↦ c₂)
    (hspan : δ ∈ Submodule.span ℝ ({u, h δ} : Set (EuclideanSpace ℝ (Fin d)))) :
    Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0 := by
  have hu_orth : ∀ v : EuclideanSpace ℝ (Fin d), ⟪u, fderiv ℝ h δ v⟫_ℝ = 0 := fun v ↦ by
    have hfd : HasFDerivAt (fun x ↦ ⟪h x, u⟫_ℝ) ((innerSL ℝ u).comp (fderiv ℝ h δ)) δ := by
      have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪u, y⟫_ℝ) (innerSL ℝ u)
          (h δ) :=
        (innerSL ℝ u).hasFDerivAt
      have hcomp := hinner.comp δ hdiff.hasFDerivAt
      simpa only [Function.comp_def, real_inner_comm] using hcomp
    have hfd_const : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ c₁)
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) δ :=
      hasFDerivAt_const c₁ δ
    have heq := (hfd.congr_of_eventuallyEq hlin.symm).unique hfd_const
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) heq
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] using hv
  have hh_orth : ∀ v : EuclideanSpace ℝ (Fin d), ⟪h δ, fderiv ℝ h δ v⟫_ℝ = 0 := fun v ↦ by
    have h1 := hdiff.hasFDerivAt.inner ℝ hdiff.hasFDerivAt
    have hsph' : (fun x ↦ ⟪h x, h x⟫_ℝ) =ᶠ[𝓝 δ] fun _ ↦ c₂ := by
      filter_upwards [hsph] with x hx
      rw [real_inner_self_eq_norm_sq, hx]
    have hfd_const : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ c₂)
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) δ :=
      hasFDerivAt_const c₂ δ
    have heq := (h1.congr_of_eventuallyEq hsph'.symm).unique hfd_const
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply, real_inner_comm] at hv
    linarith
  rw [vecMul_jacobianMatrix_eq_zero_iff]
  intro v
  rw [Submodule.mem_span_pair] at hspan
  rcases hspan with ⟨a, b, hab⟩
  have hcon : ⟪a • u + b • h δ, fderiv ℝ h δ v⟫_ℝ = 0 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, hu_orth v, hh_orth v]; simp
  rwa [hab] at hcon

/-- **Euler degree-0 homogeneity identity**: if `h` is differentiable at `δ` and positively
0-homogeneous near `1` (`h (c • δ) = h δ` for `c` in a neighborhood of `1`), then
`(jacobianMatrix h δ) *ᵥ δ.ofLp = 0`. -/
theorem jacobianMatrix_mulVec_eq_zero_of_smul_invariant {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ h δ)
    (hscale : (fun c : ℝ ↦ h (c • δ)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ h δ) :
    (jacobianMatrix h δ).mulVec δ.ofLp = 0 := by
  have hline : HasDerivAt (fun c : ℝ ↦ c • δ) δ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const δ
  have hcomp : HasDerivAt (fun c : ℝ ↦ h (c • δ)) (fderiv ℝ h δ δ) 1 := by
    have h1 := hdiff.hasFDerivAt
    rw [← one_smul ℝ δ] at h1
    have hc := (h1.comp 1 hline.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def, one_smul] using hc
  have hconst : HasDerivAt (fun _ : ℝ ↦ h δ) 0 1 := hasDerivAt_const 1 (h δ)
  have hf0 : fderiv ℝ h δ δ = 0 := (hcomp.congr_of_eventuallyEq hscale.symm).unique hconst
  rw [jacobianMatrix_mulVec, hf0]; rfl

end ScoreBridges

end Papers.arxiv_2608_09328

end
