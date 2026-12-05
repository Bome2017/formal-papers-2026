module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoer Shen, "A statistical theory for
   blind denoising: minimax estimation of the noise level from a single sample",
   arXiv:2609.33008, https://arxiv.org/abs/2609.33008v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Convolution
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Talagrand
public import Papers.arxiv_2609_33008.Likelihood
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
public import TauCeti.Probability.Moments.Covariance

import PaperLib.InformationTheory.Renyi.Hellinger
import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import PaperLib.Probability.LogSobolev.BakryEmery
import PaperLib.Probability.LogSobolev.Herbst
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Strongly Log-Concave MLE Localization and Minimax Risk Upper Bound

This module formalizes Rényi separation, uniform likelihood-ratio control, high-probability
localization, and the minimax risk upper bound for constrained MLEs over $\alpha$-strongly
log-concave signal laws $\mathcal{P}_{\mathrm{SLC}}(\alpha)$ in `arXiv:2609.33008`
(Section 3.2 and Appendix C.3–C.5).

## Main declarations

* `Papers.arxiv_2609_33008.obsLaw_logConcaveMeasure_eq`,
  `Papers.arxiv_2609_33008.obsLaw_eq_logConcaveMeasure_gaussianConvPotential`: Gaussian
  convolution representation and modulus `(α⁻¹ + lam⁻¹)⁻¹` for `obsLaw P lam`.
* `Papers.arxiv_2609_33008.memLp_id_obsLaw`, `Papers.arxiv_2609_33008.integral_obsLaw`,
  `Papers.arxiv_2609_33008.covMatrix_obsLaw`, `Papers.arxiv_2609_33008.slc_covMatrix_le`,
  `Papers.arxiv_2609_33008.slc_covMatrix_posSemidef_sub`,
  `Papers.arxiv_2609_33008.gaussianWassersteinSq_obsLaw_ge`,
  `Papers.arxiv_2609_33008.slc_renyi_separation`: moments, `covMatrix P ⪯ α⁻¹ I_d`,
  Gelbrich separation, and Rényi separation (Eq. C.1).
* `Papers.arxiv_2609_33008.slc_fixed_lr_bound`,
  `Papers.arxiv_2609_33008.posteriorQuadError_le_integral_norm_sub_sq`,
  `Papers.arxiv_2609_33008.abs_deriv_negLogLikelihood_le_of_slc`,
  `Papers.arxiv_2609_33008.obsLaw_norm_sub_mean_concentration_of_slc`,
  `Papers.arxiv_2609_33008.slc_uniform_lr_bound`: likelihood-ratio, posterior-error, score,
  Herbst concentration, and `ε_t`-net bounds (Eqs. C.2–C.7).
* `Papers.arxiv_2609_33008.slc_mle_localization_of_isConstrainedMLE`,
  `Papers.arxiv_2609_33008.slc_mle_localization`,
  `Papers.arxiv_2609_33008.slc_mle_mse_upper_bound_of_isConstrainedMLE`,
  `Papers.arxiv_2609_33008.slc_mle_mse_upper_bound`: constrained MLE localization (Eqs. C.8–C.10)
  and minimax-rate upper bound.

## Source correspondence

* `arXiv:2609.33008`, `sections/03_main_results.tex` and
  `appendix/03_strong_log_concavity.tex` (`\label{app:slc-renyi}`, Eqs. C.1–C.10).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_33008

open Filter InformationTheory MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Matrix MatrixOrder

/-! ### 1. Gaussian convolution strong log-concavity and Rényi separation (`app:slc-renyi`) -/

section RenyiSeparation

/-- Identification of `obsLaw (logConcaveMeasure V) lam` with `logConcaveMeasure
(gaussianConvPotential V lam⁻¹)` and its strong convexity modulus `(α⁻¹ + lam⁻¹)⁻¹`. -/
theorem obsLaw_logConcaveMeasure_eq {d : ℕ} {α : ℝ} (hα : 0 < α)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : StrongConvexOn Set.univ α V)
    {lam : ℝ} (hlam : 0 < lam) :
    obsLaw (MeasureTheory.logConcaveMeasure V) lam =
        MeasureTheory.logConcaveMeasure (MeasureTheory.gaussianConvPotential V lam⁻¹) ∧
      StrongConvexOn Set.univ (α⁻¹ + lam⁻¹)⁻¹ (MeasureTheory.gaussianConvPotential V lam⁻¹) := by
  have ha : 0 < lam⁻¹ := inv_pos.mpr hlam
  refine ⟨?_, hV.gaussianConvPotential hα ha⟩
  rw [obsLaw_def, noiseLaw_def]
  exact hV.logConcaveMeasure_conv_multivariateGaussian hα ha

/-- For `P ∈ P_SLC(α)` and `lam > 0`, `obsLaw P lam` is a strongly log-concave measure with
potential `gaussianConvPotential V lam⁻¹` and strong-convexity modulus `(α⁻¹ + lam⁻¹)⁻¹`. -/
theorem obsLaw_eq_logConcaveMeasure_gaussianConvPotential {d : ℕ} {α : ℝ} (hα : 0 < α)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 V ∧ StrongConvexOn Set.univ α V ∧
        P = MeasureTheory.logConcaveMeasure V ∧
        obsLaw P lam =
          MeasureTheory.logConcaveMeasure (MeasureTheory.gaussianConvPotential V lam⁻¹) ∧
        StrongConvexOn Set.univ (α⁻¹ + lam⁻¹)⁻¹
          (MeasureTheory.gaussianConvPotential V lam⁻¹) := by
  obtain ⟨V, hVc2, hV, rfl⟩ := strongConvexOn_of_slc hP
  obtain ⟨hobs, hsc⟩ := obsLaw_logConcaveMeasure_eq hα hV hlam
  exact ⟨V, hVc2, hV, rfl, hobs, hsc⟩

private lemma strongConvexOn_gaussianConvPotential_slcScale {d : ℕ} {α lamMin lamMax lam : ℝ}
    (hα : 0 < α) (hmin : 0 < lamMin) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : StrongConvexOn Set.univ α V) (hlam : lam ∈ precisionSet lamMin lamMax) :
    StrongConvexOn Set.univ (slcScale α lamMin)⁻¹
      (MeasureTheory.gaussianConvPotential V lam⁻¹) := by
  have hlam_pos : 0 < lam := hmin.trans_le (mem_precisionSet_iff.mp hlam).1
  refine (hV.gaussianConvPotential hα (inv_pos.mpr hlam_pos)).mono ?_
  rw [slcScale_apply]
  exact inv_anti₀ (by positivity) (by linarith [inv_anti₀ hmin (mem_precisionSet_iff.mp hlam).1])

/-- Any noisy observation marginal `obsLaw P lam` (`0 < lam`) inherits `MemLp id 2` from `P`. -/
theorem memLp_id_obsLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P)
    {lam : ℝ} (hlam : 0 < lam) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 (obsLaw P lam) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  rw [obsLaw_eq_map_prod P hlam]
  refine (memLp_map_measure_iff aestronglyMeasurable_id
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × _ ↦
      p.1 + Real.sqrt lam⁻¹ • p.2).measurable.aemeasurable).mpr ?_
  exact (hP2.comp_fst γ).add
    (((IsGaussian.memLp_two_id (μ := γ)).comp_snd P).const_smul (Real.sqrt lam⁻¹))

/-- The mean of `obsLaw P lam` equals `signalMean P`. -/
theorem integral_obsLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ y, y ∂(obsLaw P lam) = signalMean P := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  rw [obsLaw_eq_map_prod P hlam]
  change ∫ y, id y ∂((P.prod γ).map fun p ↦ p.1 + Real.sqrt lam⁻¹ • p.2) = signalMean P
  rw [integral_map (by fun_prop) aestronglyMeasurable_id]
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × _ ↦ p.1) (P.prod γ) :=
    (hP2.comp_fst γ).integrable one_le_two
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × _ ↦ Real.sqrt lam⁻¹ • p.2)
      (P.prod γ) :=
    (((IsGaussian.memLp_two_id (μ := γ)).comp_snd P).const_smul (Real.sqrt lam⁻¹)).integrable
      one_le_two
  change ∫ p, p.1 + Real.sqrt lam⁻¹ • p.2 ∂(P.prod γ) = signalMean P
  rw [integral_add h1 h2, integral_fun_fst (fun x ↦ x), probReal_univ, one_smul,
    integral_fun_snd (fun z ↦ Real.sqrt lam⁻¹ • z), probReal_univ, one_smul, integral_smul,
    ProbabilityTheory.integral_id_stdGaussian, smul_zero, add_zero, signalMean_def]

private lemma memLp_coord_of_memLp_id {d : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hQ : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 Q) (k : Fin d) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) 2 Q := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    hQ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)

/-- Covariance matrix identity `covMatrix (obsLaw P lam) = covMatrix P + lam⁻¹ • 1`. -/
theorem covMatrix_obsLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P)
    {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.covMatrix (obsLaw P lam) =
      TauCeti.covMatrix P + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + Real.sqrt lam⁻¹ • p.2
  have hP_k := memLp_coord_of_memLp_id hP2
  have hγ_k := memLp_coord_of_memLp_id (IsGaussian.memLp_two_id (μ := γ))
  have hγ_cov : TauCeti.covMatrix γ = 1 := by
    dsimp [γ]; rw [← ProbabilityTheory.multivariateGaussian_zero_one]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  ext i j
  rw [TauCeti.covMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    obsLaw_eq_map_prod P hlam]
  change cov[fun y : EuclideanSpace ℝ (Fin d) ↦ y i,
    fun y : EuclideanSpace ℝ (Fin d) ↦ y j; (P.prod γ).map f] = _
  rw [covariance_map_fun (by fun_prop) (by fun_prop)
    (by simp only [f]; fun_prop : Continuous f).aemeasurable]
  have hsplit (k : Fin d) : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (f p) k) = (fun p ↦ p.1 k) + (fun p ↦ Real.sqrt lam⁻¹ * p.2 k) :=
    funext fun p ↦ by simp [f]
  have hX₁ := (hP_k i).comp_fst γ
  have hY₁ := (hP_k j).comp_fst γ
  have hX₂ := ((hγ_k i).comp_snd P).const_mul (Real.sqrt lam⁻¹)
  have hY₂ := ((hγ_k j).comp_snd P).const_mul (Real.sqrt lam⁻¹)
  rw [hsplit i, hsplit j, covariance_add_left hX₁ hX₂ (hY₁.add hY₂),
    covariance_add_right hX₁ hY₁ hY₂, covariance_add_right hX₂ hY₁ hY₂]
  have h12 : cov[fun p ↦ p.1 i, fun p ↦ Real.sqrt lam⁻¹ * p.2 j; P.prod γ] = 0 :=
    covariance_fst_snd_prod (hP_k i) ((hγ_k j).const_mul _)
  have h21 : cov[fun p ↦ Real.sqrt lam⁻¹ * p.2 i, fun p ↦ p.1 j; P.prod γ] = 0 := by
    rw [covariance_comm]; exact covariance_fst_snd_prod (hP_k j) ((hγ_k i).const_mul _)
  have h11 : cov[fun p ↦ p.1 i, fun p ↦ p.1 j; P.prod γ] = TauCeti.covMatrix P i j := by
    conv_rhs => rw [TauCeti.covMatrix_apply, ← (by simp : (P.prod γ).map Prod.fst = P),
      covariance_map_fun (by fun_prop) (by fun_prop) measurable_fst.aemeasurable]
  have h22 : cov[fun p ↦ Real.sqrt lam⁻¹ * p.2 i,
      fun p ↦ Real.sqrt lam⁻¹ * p.2 j; P.prod γ] =
      lam⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    rw [covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc,
      Real.mul_self_sqrt (inv_pos.mpr hlam).le]
    conv_rhs => rw [← hγ_cov, TauCeti.covMatrix_apply,
      ← (by simp : (P.prod γ).map Prod.snd = γ),
      covariance_map_fun (by fun_prop) (by fun_prop) measurable_snd.aemeasurable]
  rw [h11, h12, h21, h22, add_zero, zero_add]

/-- Covariance operator bound `0 ⪯ covMatrix P ⪯ α⁻¹ I_d` for `α`-strongly log-concave `P`. -/
theorem slc_covMatrix_le {d : ℕ} {α : ℝ} (hα : 0 < α)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P) :
    (TauCeti.covMatrix P).PosSemidef ∧
      ∀ v : Fin d → ℝ,
        star v ⬝ᵥ (TauCeti.covMatrix P *ᵥ v) ≤ α⁻¹ * (star v ⬝ᵥ v) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  have hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P :=
    memLp_id_of_slc hα hP ENNReal.ofNat_ne_top
  refine ⟨TauCeti.posSemidef_covMatrix P hP2, fun v ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hquad : star v ⬝ᵥ (TauCeti.covMatrix P *ᵥ v) =
      ⟪w, (TauCeti.covMatrix P).toEuclideanLin w⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, star_trivial, w]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm : star v ⬝ᵥ v = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, star_trivial, w]
  rw [hquad, hnorm, ← TauCeti.covarianceBilin_eq_covMatrix P hP2 w w,
    ProbabilityTheory.covarianceBilin_self hP2 w,
    show (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪w, u⟫) = fun u ↦ ⟪u, w⟫ from
      funext fun u ↦ real_inner_comm u w, ← div_eq_inv_mul]
  exact variance_inner_le_of_slc hα hP w

/-- Loewner matrix inequality `covMatrix P ⪯ α⁻¹ I_d`, i.e., `(α⁻¹ • 1 - covMatrix P).PosSemidef`,
for `α`-strongly log-concave `P` (Lemma `\label{lem:slc-moments}`). -/
theorem slc_covMatrix_posSemidef_sub {d : ℕ} {α : ℝ} (hα : 0 < α)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P) :
    (α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - TauCeti.covMatrix P).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (star_trivial α⁻¹)).sub (TauCeti.isHermitian_covMatrix P),
    fun v ↦ ?_⟩
  have hle := (slc_covMatrix_le hα hP).2 v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  exact sub_nonneg.mpr hle

private lemma slc_covMatrix_eigenvalues {d : ℕ} {α : ℝ} (hα : 0 < α)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P) (i : Fin d) :
    0 ≤ (TauCeti.isHermitian_covMatrix P).eigenvalues i ∧
      (TauCeti.isHermitian_covMatrix P).eigenvalues i ≤ α⁻¹ := by
  obtain ⟨hpsd, hle⟩ := slc_covMatrix_le hα hP
  have hS := TauCeti.isHermitian_covMatrix P
  refine ⟨hpsd.eigenvalues_nonneg i, ?_⟩
  have hbound := hle (hS.eigenvectorBasis i : Fin d → ℝ)
  have hdot : star (hS.eigenvectorBasis i : Fin d → ℝ) ⬝ᵥ (hS.eigenvectorBasis i : Fin d → ℝ) =
      1 := by
    have hnorm : ‖hS.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hS.eigenvectorBasis.orthonormal.1 i]; ring
    rw [← real_inner_self_eq_norm_sq] at hnorm
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      star_trivial] using hnorm
  rw [hS.eigenvalues_eq i, RCLike.re_to_real]; rw [hdot, mul_one] at hbound; exact hbound

private lemma spectral_conj_mul {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (hU : star U * U = 1) (f g : Fin d → ℝ) :
    (U * Matrix.diagonal f * star U) * (U * Matrix.diagonal g * star U) =
      U * Matrix.diagonal (fun i ↦ f i * g i) * star U := by
  calc (U * Matrix.diagonal f * star U) * (U * Matrix.diagonal g * star U)
      = U * (Matrix.diagonal f * (star U * U) * Matrix.diagonal g) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal f * Matrix.diagonal g) * star U := by rw [hU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i ↦ f i * g i) * star U := by rw [Matrix.diagonal_mul_diagonal]

private lemma cfc_sqrt_spectral_conj {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (hU : star U * U = 1) {f : Fin d → ℝ} (hf : ∀ i, 0 ≤ f i) :
    CFC.sqrt (U * Matrix.diagonal f * star U) =
      U * Matrix.diagonal (fun i ↦ Real.sqrt (f i)) * star U := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [spectral_conj_mul U hU, show (fun i ↦ Real.sqrt (f i) * Real.sqrt (f i)) = f from
      funext fun i ↦ Real.mul_self_sqrt (hf i)]
  · rw [Matrix.nonneg_iff_posSemidef]
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (f i)).mul_mul_conjTranspose_same U

/-- Commuting Bures–Wasserstein lower bound between `obsLaw P lamStar` and `obsLaw P lam`:
`d * (lam⁻¹ - lamStar⁻¹)^2 / (4 * slcScale α lamMin) ≤ W_2^2(Gaussian approx)` (Gelbrich). -/
theorem gaussianWassersteinSq_obsLaw_ge {d : ℕ} {α lamMin lamMax : ℝ}
    (hα : 0 < α) (hmin : 0 < lamMin)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P)
    {lamStar lam : ℝ} (hStar : lamStar ∈ precisionSet lamMin lamMax)
    (hlam : lam ∈ precisionSet lamMin lamMax) :
    (d : ℝ) * (lam⁻¹ - lamStar⁻¹) ^ 2 / (4 * slcScale α lamMin) ≤
      TauCeti.gaussianWassersteinSq
        (∫ y, y ∂obsLaw P lamStar) (∫ y, y ∂obsLaw P lam)
        (TauCeti.covMatrix (obsLaw P lamStar)) (TauCeti.covMatrix (obsLaw P lam)) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  have hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P :=
    memLp_id_of_slc hα hP ENNReal.ofNat_ne_top
  have hStar_pos : 0 < lamStar := hmin.trans_le (mem_precisionSet_iff.mp hStar).1
  have hlam_pos : 0 < lam := hmin.trans_le (mem_precisionSet_iff.mp hlam).1
  rw [integral_obsLaw P hP2 hStar_pos, integral_obsLaw P hP2 hlam_pos,
    covMatrix_obsLaw P hP2 hStar_pos, covMatrix_obsLaw P hP2 hlam_pos]
  let S₀ := TauCeti.covMatrix P
  let hS₀ := TauCeti.isHermitian_covMatrix P
  let U : Matrix (Fin d) (Fin d) ℝ := hS₀.eigenvectorUnitary
  let τ := hS₀.eigenvalues
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hS₀.eigenvectorUnitary
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self hS₀.eigenvectorUnitary
  have hspec : S₀ = U * Matrix.diagonal τ * star U := by
    simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp, U, τ] using
      hS₀.spectral_theorem
  have hτ_bounds : ∀ i : Fin d, 0 ≤ τ i ∧ τ i ≤ α⁻¹ := slc_covMatrix_eigenvalues hα hP
  let f₁ : Fin d → ℝ := fun i ↦ τ i + lamStar⁻¹
  let f₂ : Fin d → ℝ := fun i ↦ τ i + lam⁻¹
  have hf₁_nn : ∀ i, 0 ≤ f₁ i := fun i ↦ add_nonneg (hτ_bounds i).1 (inv_pos.mpr hStar_pos).le
  have hf₂_nn : ∀ i, 0 ≤ f₂ i := fun i ↦ add_nonneg (hτ_bounds i).1 (inv_pos.mpr hlam_pos).le
  have hS_spec (c : ℝ) : S₀ + c • (1 : Matrix (Fin d) (Fin d) ℝ) =
      U * Matrix.diagonal (fun i ↦ τ i + c) * star U := by
    have hdiag : Matrix.diagonal τ + c • (1 : Matrix (Fin d) (Fin d) ℝ) =
        Matrix.diagonal (fun i ↦ τ i + c) := by ext i j; by_cases hij : i = j <;> simp [hij]
    calc S₀ + c • (1 : Matrix (Fin d) (Fin d) ℝ)
        = U * (Matrix.diagonal τ + c • 1) * star U := by
          rw [hspec]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hU_mul]
      _ = U * Matrix.diagonal (fun i ↦ τ i + c) * star U := by rw [hdiag]
  have hS₁ := hS_spec lamStar⁻¹
  have hS₂ := hS_spec lam⁻¹
  have hsqrt1 : CFC.sqrt (S₀ + lamStar⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      U * Matrix.diagonal (fun i ↦ Real.sqrt (f₁ i)) * star U := by
    rw [hS₁]; exact cfc_sqrt_spectral_conj U hU_star_mul hf₁_nn
  have hsqrt_prod : CFC.sqrt (CFC.sqrt (S₀ + lamStar⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      (S₀ + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      CFC.sqrt (S₀ + lamStar⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      U * Matrix.diagonal (fun i ↦ Real.sqrt (f₁ i * f₂ i)) * star U := by
    rw [hsqrt1, hS₂, spectral_conj_mul U hU_star_mul, spectral_conj_mul U hU_star_mul,
      show (fun i ↦ Real.sqrt (f₁ i) * f₂ i * Real.sqrt (f₁ i)) = fun i ↦ f₁ i * f₂ i from
        funext fun i ↦ by rw [mul_right_comm, Real.mul_self_sqrt (hf₁_nn i)]]
    exact cfc_sqrt_spectral_conj U hU_star_mul fun i ↦ mul_nonneg (hf₁_nn i) (hf₂_nn i)
  let g : Fin d → ℝ := fun i ↦ Real.sqrt (f₁ i) - Real.sqrt (f₂ i)
  have htr (f : Fin d → ℝ) : (U * Matrix.diagonal f * star U).trace = ∑ i : Fin d, f i := by
    rw [Matrix.trace_mul_cycle, hU_star_mul, Matrix.one_mul, Matrix.trace_diagonal]
  have hgw_eq : TauCeti.gaussianWassersteinSq (signalMean P) (signalMean P)
      (S₀ + lamStar⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
      (S₀ + lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) = ∑ i : Fin d, g i ^ 2 := by
    rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      hsqrt_prod, hS₁, hS₂, htr, htr, htr, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [g]; rw [sub_sq, Real.sq_sqrt (hf₁_nn i), Real.sq_sqrt (hf₂_nn i),
      Real.sqrt_mul (hf₁_nn i)]; ring
  rw [hgw_eq]
  have hs_pos : 0 < slcScale α lamMin := by rw [slcScale_apply]; positivity
  have hterm (i : Fin d) : (lam⁻¹ - lamStar⁻¹) ^ 2 / (4 * slcScale α lamMin) ≤ g i ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hf₁_le : f₁ i ≤ slcScale α lamMin := by
      dsimp [f₁]; rw [slcScale_apply]
      exact add_le_add (hτ_bounds i).2 (inv_anti₀ hmin (mem_precisionSet_iff.mp hStar).1)
    have hf₂_le : f₂ i ≤ slcScale α lamMin := by
      dsimp [f₂]; rw [slcScale_apply]
      exact add_le_add (hτ_bounds i).2 (inv_anti₀ hmin (mem_precisionSet_iff.mp hlam).1)
    have hprod' : g i * (Real.sqrt (f₁ i) + Real.sqrt (f₂ i)) = lamStar⁻¹ - lam⁻¹ := by
      rw [show g i * (Real.sqrt (f₁ i) + Real.sqrt (f₂ i)) =
          Real.sqrt (f₁ i) ^ 2 - Real.sqrt (f₂ i) ^ 2 by dsimp [g]; ring,
        Real.sq_sqrt (hf₁_nn i), Real.sq_sqrt (hf₂_nn i)]; dsimp [f₁, f₂]; ring
    have hsum_le : (Real.sqrt (f₁ i) + Real.sqrt (f₂ i)) ^ 2 ≤ 4 * slcScale α lamMin := by
      nlinarith [sq_nonneg (Real.sqrt (f₁ i) - Real.sqrt (f₂ i)),
        Real.sq_sqrt (hf₁_nn i), Real.sq_sqrt (hf₂_nn i)]
    calc (lam⁻¹ - lamStar⁻¹) ^ 2 = (g i * (Real.sqrt (f₁ i) + Real.sqrt (f₂ i))) ^ 2 := by
          rw [hprod', ← neg_sub lam⁻¹ lamStar⁻¹, neg_sq]
      _ ≤ g i ^ 2 * (4 * slcScale α lamMin) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
  calc (d : ℝ) * (lam⁻¹ - lamStar⁻¹) ^ 2 / (4 * slcScale α lamMin)
      = ∑ _i : Fin d, (lam⁻¹ - lamStar⁻¹) ^ 2 / (4 * slcScale α lamMin) := by
        simp [mul_div_assoc']
    _ ≤ ∑ i : Fin d, g i ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i

/-- **Rényi separation for noisy marginals** (Eq. C.1):
`d * (lam - lamStar)^2 / (16 * lamMax^4 * slcScale α lamMin^2) ≤ D_{1/2}(P_{lamStar} ‖ P_{lam})`.
-/
theorem slc_renyi_separation {d : ℕ} {α lamMin lamMax : ℝ}
    (hα : 0 < α) (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P)
    {lamStar lam : ℝ} (hStar : lamStar ∈ precisionSet lamMin lamMax)
    (hlam : lam ∈ precisionSet lamMin lamMax) :
    (d : ℝ) * (lam - lamStar) ^ 2 / (16 * lamMax ^ 4 * slcScale α lamMin ^ 2) ≤
      (InformationTheory.renyiDiv (1 / 2) (obsLaw P lamStar) (obsLaw P lam)).toReal := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  have hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P :=
    memLp_id_of_slc hα hP ENNReal.ofNat_ne_top
  have hStar_pos : 0 < lamStar := hmin.trans_le (mem_precisionSet_iff.mp hStar).1
  have hlam_pos : 0 < lam := hmin.trans_le (mem_precisionSet_iff.mp hlam).1
  have hmax_pos : 0 < lamMax := hmin.trans_le hle
  obtain ⟨V, _, hV, rfl⟩ := strongConvexOn_of_slc hP
  let s := slcScale α lamMin
  have hs_pos : 0 < s := by dsimp [s]; rw [slcScale_apply]; positivity
  have htal := (strongConvexOn_gaussianConvPotential_slcScale hα hmin hV
    hStar).wassersteinEDist_toReal_sq_le_renyiDiv_half (inv_pos.mpr hs_pos)
    (strongConvexOn_gaussianConvPotential_slcScale hα hmin hV hlam)
  rw [← (obsLaw_logConcaveMeasure_eq hα hV hStar_pos).1,
    ← (obsLaw_logConcaveMeasure_eq hα hV hlam_pos).1,
    show (4 : ℝ) / s⁻¹ = 4 * s by field_simp [hs_pos.ne']] at htal
  have hcomb := ((gaussianWassersteinSq_obsLaw_ge hα hmin hP hStar hlam).trans
    (MeasureTheory.gelbrich_le_wassersteinEDist_toReal_sq
      (memLp_id_obsLaw _ hP2 hStar_pos) (memLp_id_obsLaw _ hP2 hlam_pos))).trans htal
  have hinv_le : (d : ℝ) * (lam⁻¹ - lamStar⁻¹) ^ 2 / (16 * s ^ 2) ≤
      (InformationTheory.renyiDiv (1 / 2)
        (obsLaw (MeasureTheory.logConcaveMeasure V) lamStar)
        (obsLaw (MeasureTheory.logConcaveMeasure V) lam)).toReal := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 4 * s)).mp hcomb,
      show (16 * s ^ 2) = 4 * s * (4 * s) by ring]
  have hdiff_inv : (lam - lamStar) ^ 2 / lamMax ^ 4 ≤ (lam⁻¹ - lamStar⁻¹) ^ 2 := by
    rw [show lam⁻¹ - lamStar⁻¹ = (lamStar - lam) / (lam * lamStar) by
        field_simp [hlam_pos.ne', hStar_pos.ne'],
      div_pow, show (lamStar - lam) ^ 2 = (lam - lamStar) ^ 2 by ring]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    have hprod_le : lam * lamStar ≤ lamMax ^ 2 := by
      rw [sq]
      exact mul_le_mul (mem_precisionSet_iff.mp hlam).2 (mem_precisionSet_iff.mp hStar).2
        hStar_pos.le hmax_pos.le
    exact (pow_le_pow_left₀ (mul_nonneg hlam_pos.le hStar_pos.le) hprod_le 2).trans_eq (by ring)
  calc (d : ℝ) * (lam - lamStar) ^ 2 / (16 * lamMax ^ 4 * s ^ 2)
      = (d : ℝ) * ((lam - lamStar) ^ 2 / lamMax ^ 4) / (16 * s ^ 2) := by ring
    _ ≤ (d : ℝ) * (lam⁻¹ - lamStar⁻¹) ^ 2 / (16 * s ^ 2) := by gcongr
    _ ≤ _ := hinv_le

end RenyiSeparation

/-! ### 2. Uniform likelihood-ratio control (`app:slc-lr`) -/

section LikelihoodRatioControl

private lemma integrable_sqrt_obsDensity_mul {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂) :
    Integrable (fun y ↦ Real.sqrt (obsDensity P lam₁ y * obsDensity P lam₂ y)) volume := by
  have hcont : Continuous fun y ↦ Real.sqrt (obsDensity P lam₁ y * obsDensity P lam₂ y) :=
    Real.continuous_sqrt.comp
      ((continuous_obsDensity P h1.le).mul (continuous_obsDensity P h2.le))
  refine (((integrable_obsDensity P h1).add (integrable_obsDensity P h2)).div_const 2).mono'
    hcont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hp1 := obsDensity_nonneg P h1.le y
  have hp2 := obsDensity_nonneg P h2.le y
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (Real.sqrt (obsDensity P lam₁ y) - Real.sqrt (obsDensity P lam₂ y)),
    Real.sq_sqrt hp1, Real.sq_sqrt hp2, Real.sqrt_mul hp1 (obsDensity P lam₂ y)]

private lemma hellingerAffinity_obsLaw_eq_exp_neg_half_renyiDiv {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {lamStar lam : ℝ} (hStar : 0 < lamStar) (hlam : 0 < lam) :
    InformationTheory.hellingerAffinity (obsLaw P lamStar) (obsLaw P lam) =
      Real.exp (-((InformationTheory.renyiDiv (1 / 2)
        (obsLaw P lamStar) (obsLaw P lam)).toReal) / 2) := by
  let μ := obsLaw P lamStar
  let ν := obsLaw P lam
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_obsLaw P lamStar
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_obsLaw P lam
  have hH_eq : InformationTheory.hellingerAffinity μ ν =
      ∫ y, Real.sqrt (obsDensity P lamStar y * obsDensity P lam y) ∂volume := by
    rw [InformationTheory.hellingerAffinity_eq_integral_of_ac
      (obsLaw_absolutelyContinuous_volume P hStar) (obsLaw_absolutelyContinuous_volume P hlam)]
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_obsLaw_volume P hStar, rnDeriv_obsLaw_volume P hlam] with y hy1 hy2
    rw [hy1, hy2, ENNReal.toReal_ofReal (obsDensity_nonneg P hStar.le y),
      ENNReal.toReal_ofReal (obsDensity_nonneg P hlam.le y)]
  have hH_pos : 0 < InformationTheory.hellingerAffinity μ ν := by
    rw [hH_eq]
    exact integral_pos_of_integrable_nonneg_ne_zero
      (Real.continuous_sqrt.comp ((continuous_obsDensity P hStar.le).mul
        (continuous_obsDensity P hlam.le)))
      (integrable_sqrt_obsDensity_mul P hStar hlam) (fun _ ↦ Real.sqrt_nonneg _) (x := 0)
      (Real.sqrt_pos.mpr (mul_pos (obsDensity_pos P hStar 0) (obsDensity_pos P hlam 0))).ne'
  have hmul2 : ∀ x : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := fun x ↦ by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  have hrenyi_eq : InformationTheory.renyiDiv (1 / 2) μ ν =
      ENNReal.ofReal (-2 * Real.log (InformationTheory.hellingerAffinity μ ν)) := by
    rw [InformationTheory.renyiDiv_half,
      InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
      ENNReal.log_ofReal_of_pos hH_pos, ← EReal.coe_neg, EReal.real_coe_toENNReal, hmul2]
    congr 1; ring
  rw [hrenyi_eq, ENNReal.toReal_ofReal
      (by linarith [Real.log_nonpos hH_pos.le (InformationTheory.hellingerAffinity_le_one μ ν)]),
    show -(-2 * Real.log (InformationTheory.hellingerAffinity μ ν)) / 2 =
      Real.log (InformationTheory.hellingerAffinity μ ν) by ring, Real.exp_log hH_pos]

/-- **Fixed-candidate likelihood-ratio tail bound** (Eq. C.2):
`P_{lamStar}(ℓ(lam | Y) - ℓ(lamStar | Y) ≤ u) ≤
exp(u / 2 - d(lam - lamStar)^2 / (32 lamMax^4 s^2))`. -/
theorem slc_fixed_lr_bound {d : ℕ} {α lamMin lamMax : ℝ}
    (hα : 0 < α) (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P)
    {lamStar lam : ℝ} (hStar : lamStar ∈ precisionSet lamMin lamMax)
    (hlam : lam ∈ precisionSet lamMin lamMax) (u : ℝ) :
    (obsLaw P lamStar).real
        {y | negLogLikelihood P lam y - negLogLikelihood P lamStar y ≤ u} ≤
      Real.exp (u / 2 -
        (d : ℝ) * (lam - lamStar) ^ 2 / (32 * lamMax ^ 4 * slcScale α lamMin ^ 2)) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  have hStar_pos : 0 < lamStar := hmin.trans_le (mem_precisionSet_iff.mp hStar).1
  have hlam_pos : 0 < lam := hmin.trans_le (mem_precisionSet_iff.mp hlam).1
  let μ := obsLaw P lamStar
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | negLogLikelihood P lam y - negLogLikelihood P lamStar y ≤ u}
  have hS_meas : MeasurableSet S := measurableSet_le
    ((continuous_negLogLikelihood_right P hlam_pos).measurable.sub
      (continuous_negLogLikelihood_right P hStar_pos).measurable) measurable_const
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ Real.sqrt (obsDensity P lam y / obsDensity P lamStar y)
  have hprod_sqrt (y : EuclideanSpace ℝ (Fin d)) :
      obsDensity P lamStar y * g y = Real.sqrt (obsDensity P lamStar y * obsDensity P lam y) := by
    have hp1 := obsDensity_pos P hStar_pos y
    calc obsDensity P lamStar y * g y
        = Real.sqrt (obsDensity P lamStar y ^ 2) * g y := by rw [Real.sqrt_sq hp1.le]
      _ = Real.sqrt (obsDensity P lamStar y ^ 2 *
            (obsDensity P lam y / obsDensity P lamStar y)) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (obsDensity P lamStar y * obsDensity P lam y) := by
          congr 1; field_simp [hp1.ne']
  have hμ_dens : μ = volume.withDensity fun y ↦ ENNReal.ofReal (obsDensity P lamStar y) :=
    obsLaw_eq_withDensity P hStar_pos
  have hg_int : Integrable g μ := by
    rw [hμ_dens, integrable_withDensity_iff
      (continuous_obsDensity P hStar_pos.le).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_sqrt_obsDensity_mul P hStar_pos hlam_pos).congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (obsDensity_pos P hStar_pos y).le, mul_comm (g y), hprod_sqrt y]
  have hint_g : ∫ y, g y ∂μ =
      InformationTheory.hellingerAffinity (obsLaw P lamStar) (obsLaw P lam) := by
    rw [hμ_dens, integral_withDensity_eq_integral_toReal_smul
        (continuous_obsDensity P hStar_pos.le).measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      InformationTheory.hellingerAffinity_eq_integral_of_ac
        (obsLaw_absolutelyContinuous_volume P hStar_pos)
        (obsLaw_absolutelyContinuous_volume P hlam_pos)]
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_obsLaw_volume P hStar_pos, rnDeriv_obsLaw_volume P hlam_pos] with
      y hy1 hy2
    rw [hy1, hy2, ENNReal.toReal_ofReal (obsDensity_pos P hStar_pos y).le,
      ENNReal.toReal_ofReal (obsDensity_nonneg P hlam_pos.le y), smul_eq_mul, hprod_sqrt y]
  have hmarkov : Real.exp (-u / 2) * μ.real S ≤ ∫ y, g y ∂μ := by
    calc Real.exp (-u / 2) * μ.real S
        = ∫ _y in S, Real.exp (-u / 2) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in S, g y ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (C := Real.exp (-u / 2)))
            hg_int.integrableOn hS_meas fun y hy ↦ ?_
          have hp1 := obsDensity_pos P hStar_pos y
          have hp2 := obsDensity_pos P hlam_pos y
          have hlog_le : Real.log (obsDensity P lamStar y / obsDensity P lam y) ≤ u := by
            simp only [S, mem_ofPred_eq, negLogLikelihood_apply] at hy
            rw [Real.log_div hp1.ne' hp2.ne']; linarith
          have hratio : Real.exp (-u) ≤ obsDensity P lam y / obsDensity P lamStar y := by
            rw [Real.exp_neg, ← inv_div (obsDensity P lamStar y) (obsDensity P lam y)]
            exact inv_anti₀ (div_pos hp1 hp2)
              ((Real.log_le_iff_le_exp (div_pos hp1 hp2)).mp hlog_le)
          calc Real.exp (-u / 2) = Real.sqrt (Real.exp (-u)) := by
                rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
            _ ≤ g y := Real.sqrt_le_sqrt hratio
      _ ≤ ∫ y, g y ∂μ := setIntegral_le_integral hg_int (.of_forall fun _ ↦ Real.sqrt_nonneg _)
  rw [hint_g, hellingerAffinity_obsLaw_eq_exp_neg_half_renyiDiv P hStar_pos hlam_pos] at hmarkov
  have h1 := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (u / 2)).le
  rw [← mul_assoc, ← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero, one_mul,
    ← Real.exp_add] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hsep := div_le_div_of_nonneg_right (slc_renyi_separation hα hmin hle hP hStar hlam)
    zero_le_two
  rw [div_div, show 16 * lamMax ^ 4 * slcScale α lamMin ^ 2 * 2 =
    32 * lamMax ^ 4 * slcScale α lamMin ^ 2 by ring] at hsep
  linarith

/-- **Posterior quadratic error bound** (Eq. C.3):
`posteriorQuadError P lam y ≤ ∫ x, ‖x - y‖^2 ∂P` for `0 ≤ lam`. -/
theorem posteriorQuadError_le_integral_norm_sub_sq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P) {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin d)) :
    posteriorQuadError P lam y ≤ ∫ x, ‖x - y‖ ^ 2 ∂P := by
  let U : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - y‖ ^ 2
  let w : EuclideanSpace ℝ (Fin d) → ℝ := posteriorKernel lam y
  have hZ : 0 < posteriorPartition P lam y := posteriorPartition_pos P hlam y
  rw [posteriorQuadError_def, integral_posteriorLaw P hlam y U, smul_eq_mul, inv_mul_le_iff₀ hZ,
    posteriorPartition_def]
  have hintU : Integrable U P := (hP2.sub (memLp_const y)).norm.integrable_sq
  have hw_le (x) : w x ≤ 1 := by
    simp only [w, posteriorKernel_apply, Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x - y‖]
  have hw_nn (x) : 0 ≤ w x := by simp only [w, posteriorKernel_apply]; exact (Real.exp_pos _).le
  have hintw : Integrable w P := Integrable.of_bound
    (by dsimp [w]; simp_rw [posteriorKernel_apply]; fun_prop :
      Continuous fun x ↦ w x).aestronglyMeasurable 1
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hw_nn x)]; exact hw_le x)
  have hintUw : Integrable (fun x ↦ U x * w x) P := hintU.mono'
    (by dsimp [U, w]; simp_rw [posteriorKernel_apply]; fun_prop :
      Continuous fun x ↦ U x * w x).aestronglyMeasurable
    (.of_forall fun x ↦ by
      dsimp only [U]; rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
      exact mul_le_of_le_one_right (sq_nonneg _) (hw_le x))
  let G₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ U p.1 * w p.1 + U p.2 * w p.2
  let G₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ U p.1 * w p.2 + U p.2 * w p.1
  have hG₁ : Integrable G₁ (P.prod P) := (hintUw.comp_fst P).add (hintUw.comp_snd P)
  have hG₂ : Integrable G₂ (P.prod P) :=
    (hintU.mul_prod hintw).add ((hintw.mul_prod hintU).congr (.of_forall fun _ ↦ mul_comm _ _))
  have hnonpos : ∫ p, ((U p.1 - U p.2) * (w p.1 - w p.2)) ∂(P.prod P) ≤ 0 := by
    refine integral_nonpos fun p ↦ ?_
    rcases le_total (U p.1) (U p.2) with h12 | h21
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h12) (sub_nonneg.mpr (by
        dsimp [w]; simp only [posteriorKernel_apply, Real.exp_le_exp]; nlinarith [h12]))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h21) (sub_nonpos.mpr (by
        dsimp [w]; simp only [posteriorKernel_apply, Real.exp_le_exp]; nlinarith [h21]))
  rw [show (fun p ↦ (U p.1 - U p.2) * (w p.1 - w p.2)) = fun p ↦ G₁ p - G₂ p from
      funext fun p ↦ by simp only [G₁, G₂]; ring, integral_sub hG₁ hG₂] at hnonpos
  have hI₁ : ∫ p, G₁ p ∂(P.prod P) = 2 * ∫ x, U x * w x ∂P := by
    dsimp only [G₁]
    rw [integral_add (hintUw.comp_fst P) (hintUw.comp_snd P),
      integral_fun_fst (fun x ↦ U x * w x), integral_fun_snd (fun x ↦ U x * w x),
      probReal_univ, one_smul]; ring
  have hI₂ : ∫ p, G₂ p ∂(P.prod P) = 2 * ((∫ x, U x ∂P) * ∫ x, w x ∂P) := by
    dsimp only [G₂]
    rw [integral_add (hintU.mul_prod hintw)
        ((hintw.mul_prod hintU).congr (.of_forall fun _ ↦ mul_comm _ _)),
      integral_prod_mul U w,
      show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ U p.2 * w p.1) =
        fun p ↦ w p.1 * U p.2 from funext fun p ↦ mul_comm _ _, integral_prod_mul w U]; ring
  have hL : ∫ a, posteriorKernel lam y a • U a ∂P = ∫ x, U x * w x ∂P :=
    integral_congr_ae (.of_forall fun x ↦ by simp only [w, smul_eq_mul, mul_comm])
  have hP_w : ∫ x, Real.exp (-(lam / 2) * ‖x - y‖ ^ 2) ∂P = ∫ x, w x ∂P :=
    integral_congr_ae (.of_forall fun x ↦ (posteriorKernel_apply lam y x).symm)
  rw [hL, hP_w]; linarith

/-- **Likelihood derivative bound** (Eq. C.4):
`|∂_λ ℓ(λ | y)| ≤ 2⁻¹ * (d * slcScale α lamMin + ‖y - signalMean P‖^2)` for `λ ∈ Λ`. -/
theorem abs_deriv_negLogLikelihood_le_of_slc {d : ℕ} {α lamMin lamMax : ℝ}
    (hα : 0 < α) (hmin : 0 < lamMin)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P)
    {lam : ℝ} (hlam : lam ∈ precisionSet lamMin lamMax) (y : EuclideanSpace ℝ (Fin d)) :
    |deriv (fun u ↦ negLogLikelihood P u y) lam| ≤
      2⁻¹ * ((d : ℝ) * slcScale α lamMin + ‖y - signalMean P‖ ^ 2) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  have hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P :=
    memLp_id_of_slc hα hP ENNReal.ofNat_ne_top
  have hlam_pos : 0 < lam := hmin.trans_le (mem_precisionSet_iff.mp hlam).1
  have hderiv : deriv (fun u ↦ negLogLikelihood P u y) lam =
      2⁻¹ * (-(d : ℝ) / lam + posteriorQuadError P lam y) := by
    linarith [two_mul_deriv_negLogLikelihood P hlam_pos y]
  have hD_nn : 0 ≤ posteriorQuadError P lam y := by
    rw [posteriorQuadError_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hint_id : ∫ x, ‖x - y‖ ^ 2 ∂P =
      ∫ x, ‖x - signalMean P‖ ^ 2 ∂P + ‖y - signalMean P‖ ^ 2 := by
    have h1 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P hP2 y
    have h2 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P hP2
      (signalMean P)
    rw [← signalMean_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h2
    rw [h1, ← signalMean_def, ← h2, norm_sub_rev (signalMean P) y, add_comm]
  have hD_le : posteriorQuadError P lam y ≤ (d : ℝ) / α + ‖y - signalMean P‖ ^ 2 :=
    (posteriorQuadError_le_integral_norm_sub_sq P hP2 hlam_pos.le y).trans
      (by rw [hint_id]; linarith [integral_norm_sub_mean_sq_le_of_slc hα hP])
  have hlam_le : (d : ℝ) / lam ≤ (d : ℝ) / lamMin :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg d) hmin (mem_precisionSet_iff.mp hlam).1
  rw [hderiv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
  rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) hlam_pos.le),
    abs_of_nonneg hD_nn, show (d : ℝ) * slcScale α lamMin + ‖y - signalMean P‖ ^ 2 =
      (d : ℝ) / lamMin + ((d : ℝ) / α + ‖y - signalMean P‖ ^ 2) by rw [slcScale_apply]; ring]
  exact add_le_add hlam_le hD_le

/-- **Herbst concentration of `‖Y - μ_P‖^2` under `P_{lamStar}`** (Eq. C.5):
`P_{lamStar}(4 * slcScale α lamMin * (d + t) < ‖Y - signalMean P‖^2) ≤ exp(-t)` for `0 ≤ t`. -/
theorem obsLaw_norm_sub_mean_concentration_of_slc {d : ℕ} {α lamMin lamMax : ℝ}
    (hα : 0 < α) (hmin : 0 < lamMin)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P)
    {lamStar : ℝ} (hStar : lamStar ∈ precisionSet lamMin lamMax) {t : ℝ} (ht : 0 ≤ t) :
    (obsLaw P lamStar).real
        {y | 4 * slcScale α lamMin * ((d : ℝ) + t) < ‖y - signalMean P‖ ^ 2} ≤
      Real.exp (-t) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  have hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P :=
    memLp_id_of_slc hα hP ENNReal.ofNat_ne_top
  have hStar_pos : 0 < lamStar := hmin.trans_le (mem_precisionSet_iff.mp hStar).1
  obtain ⟨V, _, hV, rfl⟩ := strongConvexOn_of_slc hP
  let μ := obsLaw (MeasureTheory.logConcaveMeasure V) lamStar
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_obsLaw _ lamStar
  let s := slcScale α lamMin
  have hs_pos : 0 < s := by dsimp [s]; rw [slcScale_apply]; positivity
  have hLSI_raw : μ.LogSobolevInequality (1 / s⁻¹) := by
    rw [show μ = obsLaw (MeasureTheory.logConcaveMeasure V) lamStar from rfl,
      (obsLaw_logConcaveMeasure_eq hα hV hStar_pos).1,
      show ∀ W : EuclideanSpace ℝ (Fin d) → ℝ,
        MeasureTheory.logConcaveMeasure W = (volume : Measure _).tilted (fun x ↦ -W x) from
        fun W ↦ by
          rw [MeasureTheory.logConcaveMeasure_def, Measure.tilted]
          congr 1 with x
          rw [MeasureTheory.logConcaveDensity_apply, MeasureTheory.logConcavePartition_def,
            div_eq_inv_mul]]
    exact MeasureTheory.Measure.logSobolevInequality_tilted_of_strongConvexOn
      (strongConvexOn_gaussianConvPotential_slcScale hα hmin hV hStar) (inv_pos.mpr hs_pos)
  rw [one_div, inv_inv] at hLSI_raw
  let C₀ : ℝ≥0 := ⟨s, hs_pos.le⟩
  have hLSI : μ.LogSobolevInequality C₀ := hLSI_raw
  let m := signalMean (MeasureTheory.logConcaveMeasure V)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y - m‖
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    exact (abs_norm_sub_norm_le _ _).trans_eq (by congr 1; abel)
  have hf_mem2 : MemLp f 2 μ :=
    ((memLp_id_obsLaw (MeasureTheory.logConcaveMeasure V) hP2 hStar_pos).sub
      (memLp_const m)).norm
  have hint_sq_le : ∫ y, f y ^ 2 ∂μ ≤ (d : ℝ) * s := by
    calc ∫ y, f y ^ 2 ∂μ = ∫ x, ‖x - m‖ ^ 2 ∂(MeasureTheory.logConcaveMeasure V) +
          lamStar⁻¹ * (d : ℝ) :=
        integral_norm_sub_sq_obsLaw (MeasureTheory.logConcaveMeasure V) hP2 m hStar_pos
      _ ≤ (d : ℝ) / α + lamMin⁻¹ * (d : ℝ) := add_le_add
          (integral_norm_sub_mean_sq_le_of_slc hα hP)
          (mul_le_mul_of_nonneg_right (inv_anti₀ hmin (mem_precisionSet_iff.mp hStar).1)
            (Nat.cast_nonneg d))
      _ = (d : ℝ) * s := by dsimp [s]; rw [slcScale_apply]; ring
  have hint_le_sqrt : ∫ y, f y ∂μ ≤ Real.sqrt ((d : ℝ) * s) := by
    have hvar := variance_nonneg f μ
    rw [variance_eq_sub hf_mem2] at hvar
    simp only [Pi.pow_apply] at hvar
    exact Real.le_sqrt_of_sq_le (by linarith)
  let ε := Real.sqrt (2 * s * t)
  have htail := hLSI.measureReal_sub_integral_ge_le_of_lipschitzWith hf_lip
    (Real.sqrt_nonneg (2 * s * t))
  have hsub : {y | 4 * s * ((d : ℝ) + t) < ‖y - m‖ ^ 2} ⊆ {y | ε ≤ f y - ∫ z, f z ∂μ} := by
    intro y hy
    change 4 * s * ((d : ℝ) + t) < f y ^ 2 at hy
    have hsum_sq : (Real.sqrt ((d : ℝ) * s) + ε) ^ 2 ≤ 4 * s * ((d : ℝ) + t) := by
      nlinarith [sq_nonneg (Real.sqrt ((d : ℝ) * s) - ε),
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hs_pos.le),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * s * t),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hs_pos.le, mul_nonneg hs_pos.le ht]
    have hlt_f : Real.sqrt ((d : ℝ) * s) + ε < f y :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hsum_sq.trans_lt hy)
    change ε ≤ f y - ∫ z, f z ∂μ; linarith [hint_le_sqrt]
  refine (measureReal_mono hsub).trans (htail.trans (Real.exp_le_exp.mpr ?_))
  rw [NNReal.coe_one, one_pow, mul_one, show (C₀ : ℝ) = s from rfl,
    show ε ^ 2 = 2 * s * t from Real.sq_sqrt (by positivity)]
  field_simp [hs_pos.ne']; exact le_rfl

/-- **Uniform likelihood-ratio control over `precisionSet lamMin lamMax`** (Eqs. C.6–C.7). -/
theorem slc_uniform_lr_bound {d : ℕ} {α lamMin lamMax : ℝ}
    (hα : 0 < α) (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsStrongLogConcavePrior α P)
    {lamStar : ℝ} (hStar : lamStar ∈ precisionSet lamMin lamMax)
    {t r : ℝ} (ht : 1 ≤ t) (hr : 0 ≤ r) :
    let L_t : ℝ := (5 / 2 : ℝ) * slcScale α lamMin * ((d : ℝ) + t)
    let eps_t : ℝ := L_t⁻¹
    let N_t : ℕ := Nat.floor (precisionWidth lamMin lamMax / eps_t) + 1
    (N_t : ℝ) ≤ 1 + precisionWidth lamMin lamMax * L_t ∧
      (obsLaw P lamStar).real
          {y | ∃ lam ∈ precisionSet lamMin lamMax,
            r + eps_t ≤ |lam - lamStar| ∧
              negLogLikelihood P lam y - negLogLikelihood P lamStar y ≤ 0} ≤
        Real.exp (-t) +
          (N_t : ℝ) *
            Real.exp (1 / 2 -
              (d : ℝ) * r ^ 2 / (32 * lamMax ^ 4 * slcScale α lamMin ^ 2)) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  let s := slcScale α lamMin
  have hs_pos : 0 < s := by dsimp [s]; rw [slcScale_apply]; positivity
  let L_t : ℝ := (5 / 2 : ℝ) * s * ((d : ℝ) + t)
  have hL_pos : 0 < L_t := by dsimp [L_t]; positivity
  let eps_t : ℝ := L_t⁻¹
  have heps_pos : 0 < eps_t := inv_pos.mpr hL_pos
  let Δ := precisionWidth lamMin lamMax
  have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; rw [precisionWidth_apply]; linarith
  let M : ℕ := Nat.floor (Δ / eps_t)
  let N_t : ℕ := M + 1
  have hN_le : (N_t : ℝ) ≤ 1 + Δ * L_t := by
    have hfl : (M : ℝ) ≤ Δ * L_t := by
      simpa [M, eps_t] using Nat.floor_le (div_nonneg hΔ_nn heps_pos.le)
    push_cast [N_t]; linarith
  refine ⟨hN_le, ?_⟩
  let gridPt : Fin N_t → ℝ := fun j ↦ lamMin + (j : ℝ) * eps_t
  have hgrid_mem (j : Fin N_t) : gridPt j ∈ precisionSet lamMin lamMax := by
    rw [mem_precisionSet_iff]
    have hmul_le : (j : ℝ) * eps_t ≤ Δ :=
      (mul_le_mul_of_nonneg_right ((show (j : ℝ) ≤ M from by
          exact_mod_cast Nat.le_of_lt_succ j.isLt).trans
        (Nat.floor_le (div_nonneg hΔ_nn heps_pos.le))) heps_pos.le).trans_eq
        (div_mul_cancel₀ Δ heps_pos.ne')
    dsimp [gridPt, Δ] at hmul_le ⊢; rw [precisionWidth_apply] at hmul_le
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) heps_pos.le), by linarith⟩
  let G_t : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ‖y - signalMean P‖ ^ 2 ≤ 4 * s * ((d : ℝ) + t)}
  let E_net : Fin N_t → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦
    {y | negLogLikelihood P (gridPt j) y - negLogLikelihood P lamStar y ≤ 1}
  let J : Finset (Fin N_t) := Finset.univ.filter (fun j ↦ r ≤ |gridPt j - lamStar|)
  have hsub : {y | ∃ lam ∈ precisionSet lamMin lamMax, r + eps_t ≤ |lam - lamStar| ∧
        negLogLikelihood P lam y - negLogLikelihood P lamStar y ≤ 0} ⊆
      G_tᶜ ∪ ⋃ j ∈ J, E_net j := by
    intro y hy
    by_cases hyG : y ∈ G_t
    · right
      rcases hy with ⟨lam, hlam, hsep, hlr⟩
      have hlam_ge : 0 ≤ lam - lamMin := sub_nonneg.mpr (mem_precisionSet_iff.mp hlam).1
      have hlam_le_Δ : lam - lamMin ≤ Δ := by
        dsimp [Δ]; rw [precisionWidth_apply]; linarith [(mem_precisionSet_iff.mp hlam).2]
      let k : ℕ := Nat.floor ((lam - lamMin) / eps_t)
      let j : Fin N_t := ⟨k, Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right hlam_le_Δ heps_pos.le))⟩
      have hdist_grid : |lam - gridPt j| ≤ eps_t := by
        have hk_le := (le_div_iff₀ heps_pos).mp (Nat.floor_le (div_nonneg hlam_ge heps_pos.le))
        have hlt_k1 := (div_lt_iff₀ heps_pos).mp (Nat.lt_floor_add_one ((lam - lamMin) / eps_t))
        rw [show lam - gridPt j = (lam - lamMin) - (k : ℝ) * eps_t by dsimp [gridPt, j]; ring,
          abs_of_nonneg (by linarith)]
        linarith
      have hj_sep : r ≤ |gridPt j - lamStar| := by
        have htri := abs_add_le (lam - gridPt j) (gridPt j - lamStar)
        rw [sub_add_sub_cancel] at htri; linarith
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc lamMin lamMax)
        (f := fun v ↦ negLogLikelihood P v y) (C := L_t)
        (fun v hv ↦ (hasDerivAt_negLogLikelihood P (hmin.trans_le hv.1) y).differentiableAt)
        (fun v hv ↦ by
          rw [Real.norm_eq_abs]
          have h1 := abs_deriv_negLogLikelihood_le_of_slc hα hmin hP
            (mem_precisionSet_iff.mpr hv) y
          have h3 : (d : ℝ) * s ≤ s * ((d : ℝ) + t) := by nlinarith [hs_pos]
          dsimp [L_t]; linarith [show ‖y - signalMean P‖ ^ 2 ≤ 4 * s * ((d : ℝ) + t) from hyG])
        (convex_Icc lamMin lamMax) (mem_precisionSet_iff.mp hlam)
        (mem_precisionSet_iff.mp (hgrid_mem j))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (gridPt j) lam] at hmvt
      have hlip_y : |negLogLikelihood P (gridPt j) y - negLogLikelihood P lam y| ≤ 1 :=
        hmvt.trans ((mul_le_mul_of_nonneg_left hdist_grid hL_pos.le).trans_eq
          (mul_inv_cancel₀ hL_pos.ne'))
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_sep⟩,
        by change negLogLikelihood P (gridPt j) y - negLogLikelihood P lamStar y ≤ 1
           linarith [(abs_le.mp hlip_y).2, hlr]⟩
    · left; exact hyG
  have hcompl : (obsLaw P lamStar).real G_tᶜ ≤ Real.exp (-t) := by
    rw [show G_tᶜ = {y | 4 * s * ((d : ℝ) + t) < ‖y - signalMean P‖ ^ 2} by ext y; simp [G_t]]
    exact obsLaw_norm_sub_mean_concentration_of_slc hα hmin hP hStar (zero_le_one.trans ht)
  have hunion : (obsLaw P lamStar).real (⋃ j ∈ J, E_net j) ≤
      (N_t : ℝ) * Real.exp (1 / 2 - (d : ℝ) * r ^ 2 / (32 * lamMax ^ 4 * s ^ 2)) := by
    have hsum_le : ∑ j ∈ J, (obsLaw P lamStar).real (E_net j) ≤
        ∑ _j ∈ J, Real.exp (1 / 2 - (d : ℝ) * r ^ 2 / (32 * lamMax ^ 4 * s ^ 2)) :=
      Finset.sum_le_sum fun j hj ↦ (slc_fixed_lr_bound hα hmin hle hP hStar
        (hgrid_mem j) 1).trans (Real.exp_le_exp.mpr <| by
          have hsq : r ^ 2 ≤ (gridPt j - lamStar) ^ 2 := by
            rw [← sq_abs (gridPt j - lamStar)]
            exact pow_le_pow_left₀ hr (Finset.mem_filter.mp hj).2 2
          gcongr)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    exact (measureReal_biUnion_finset_le J E_net).trans (hsum_le.trans
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin N_t))
        (Real.exp_pos _).le))
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hcompl hunion))

end LikelihoodRatioControl

/-! ### 3. High-probability MLE localization and MSE upper bound (`app:slc-mle`, `thm:slc`) -/

section MLELocalizationAndRisk

private lemma half_le_log_two_mul_nat {d : ℕ} (hd : 1 ≤ d) :
    (1 / 2 : ℝ) ≤ Real.log (2 * (d : ℝ)) := by
  have h2_le : (2 : ℝ) ≤ 2 * (d : ℝ) := by linarith [show (1 : ℝ) ≤ d from by exact_mod_cast hd]
  exact (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
    (Real.log_le_log zero_lt_two h2_le)

private lemma estimator_sub_sq_le_width_sq {d : ℕ}
    {lamMin lamMax lamStar : ℝ} (hStar : lamStar ∈ precisionSet lamMin lamMax)
    {est : EuclideanSpace ℝ (Fin d) → ℝ} (hest : ∀ y, est y ∈ precisionSet lamMin lamMax)
    (y : EuclideanSpace ℝ (Fin d)) :
    (est y - lamStar) ^ 2 ≤ precisionWidth lamMin lamMax ^ 2 := by
  rw [← sq_abs]
  have hy := mem_precisionSet_iff.mp (hest y)
  have hs := mem_precisionSet_iff.mp hStar
  refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2 <;>
    · rw [precisionWidth_apply]; linarith

/-- **High-probability constrained-MLE localization** (Eqs. C.8–C.10):
for any constrained MLE `est` (`IsConstrainedMLE P lamMin lamMax est`) in the nontrivial regime
`s^2 * log(2d) / d ≤ Δ_Λ^2`,
`P_{lamStar}(C_loc * s * √(log(2d) / d) < |est Y - lamStar|) ≤ 2 * (2d)^(-3)`. -/
theorem slc_mle_localization_of_isConstrainedMLE :
    ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin ≤ lamMax →
    ∃ C_loc > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsStrongLogConcavePrior α P →
      ∀ {est : EuclideanSpace ℝ (Fin d) → ℝ}, IsConstrainedMLE P lamMin lamMax est →
      slcScale α lamMin ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ) ≤
          precisionWidth lamMin lamMax ^ 2 →
        ∀ {lamStar : ℝ}, lamStar ∈ precisionSet lamMin lamMax →
          (obsLaw P lamStar).real
              {y | C_loc * slcScale α lamMin * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ)) <
                |est y - lamStar|} ≤
            2 * (2 * (d : ℝ)) ^ (-3 : ℝ) := by
  intro lamMin lamMax hmin hle
  have hmax_pos : 0 < lamMax := hmin.trans_le hle
  let K : ℝ := 1 + 35 * lamMax ^ 2
  have hK_ge : 1 ≤ K := by dsimp [K]; linarith [sq_nonneg lamMax]
  let B : ℝ := 2 * Real.log K + 2
  let A : ℝ := 32 * lamMax ^ 4 * (B + 4)
  have hA_pos : 0 < A := mul_pos (by positivity) (by dsimp [B]; linarith [Real.log_nonneg hK_ge])
  let C_loc : ℝ := Real.sqrt A + Real.sqrt 2 * lamMin ^ 2
  refine ⟨C_loc, by dsimp [C_loc]; positivity, ?_⟩
  intro d hd α hα P hP est hest hreg lamStar hStar
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  let s := slcScale α lamMin
  have hs_pos : 0 < s := by dsimp [s]; rw [slcScale_apply]; positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d_pos : (0 : ℝ) < 2 * d := by positivity
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (d : ℝ)) := half_le_log_two_mul_nat hd
  have hlog_pos : 0 < Real.log (2 * (d : ℝ)) := by linarith
  let t : ℝ := 3 * Real.log (2 * (d : ℝ))
  have ht_ge : 1 ≤ t := by dsimp [t]; linarith
  let r_t : ℝ := Real.sqrt A * s * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ))
  obtain ⟨hN_le, hunif⟩ :=
    slc_uniform_lr_bound hα hmin hle hP hStar ht_ge (by positivity : 0 ≤ r_t)
  let L_t : ℝ := (5 / 2 : ℝ) * s * ((d : ℝ) + t)
  let eps_t : ℝ := L_t⁻¹
  let N_t : ℕ := Nat.floor (precisionWidth lamMin lamMax / eps_t) + 1
  have hΔ_le : precisionWidth lamMin lamMax ≤ lamMax := by rw [precisionWidth_apply]; linarith
  have hs_le_2lamd : s ≤ 2 * lamMax * (d : ℝ) := by
    have hs2_le : s ^ 2 * (1 / 2 : ℝ) ≤ lamMax ^ 2 * (d : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hlog_ge (sq_nonneg s)).trans
        (((div_le_iff₀ hd_pos).mp hreg).trans (mul_le_mul
          (pow_le_pow_left₀ (by rw [precisionWidth_apply]; linarith) hΔ_le 2)
          (by nlinarith [hd_ge]) hd_pos.le (sq_nonneg lamMax)))
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by nlinarith [sq_nonneg (lamMax * (d : ℝ))])
  have hLt_le : L_t ≤ 35 * lamMax * (d : ℝ) ^ 2 := by
    have hdt_le : (d : ℝ) + t ≤ 7 * (d : ℝ) := by
      dsimp [t]; linarith [Real.log_le_sub_one_of_pos h2d_pos]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hs_le_2lamd (by norm_num)) hdt_le
      (by positivity) (by positivity)).trans_eq (by ring)
  have hN_bound : (N_t : ℝ) ≤ K * (2 * (d : ℝ)) ^ 2 := by
    calc (N_t : ℝ) ≤ 1 + precisionWidth lamMin lamMax * L_t := hN_le
      _ ≤ 1 + lamMax * (35 * lamMax * (d : ℝ) ^ 2) := by gcongr
      _ ≤ (2 * (d : ℝ)) ^ 2 + 35 * lamMax ^ 2 * (2 * (d : ℝ)) ^ 2 := by
          nlinarith [hd_ge, sq_nonneg lamMax]
      _ = K * (2 * (d : ℝ)) ^ 2 := by dsimp [K]; ring
  have hlogN_le : Real.log (N_t : ℝ) ≤ B * Real.log (2 * (d : ℝ)) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) hN_bound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
    have hlogK_le : Real.log K ≤ (2 * Real.log K) * Real.log (2 * (d : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg zero_le_two (Real.log_nonneg hK_ge))
      linarith
    dsimp [B]; linarith
  have hrt_exp : (N_t : ℝ) * Real.exp (1 / 2 -
      (d : ℝ) * r_t ^ 2 / (32 * lamMax ^ 4 * s ^ 2)) ≤ Real.exp (-t) := by
    rw [← Real.exp_log (Nat.cast_pos.mpr (Nat.succ_pos _)), ← Real.exp_add, Real.exp_le_exp]
    have hdiv_eq : (d : ℝ) * r_t ^ 2 / (32 * lamMax ^ 4 * s ^ 2) =
        (B + 4) * Real.log (2 * (d : ℝ)) := by
      have hr2 : r_t ^ 2 = A * s ^ 2 * (Real.log (2 * (d : ℝ)) / (d : ℝ)) := by
        dsimp [r_t]; rw [mul_pow, mul_pow, Real.sq_sqrt hA_pos.le,
          Real.sq_sqrt (div_nonneg hlog_pos.le hd_pos.le)]
      rw [hr2]; dsimp [A]; field_simp [hd_pos.ne', hmax_pos.ne', hs_pos.ne']
    rw [hdiv_eq]; dsimp [t]; linarith [hlogN_le, hlog_ge]
  have heps_le : eps_t ≤ Real.sqrt 2 * lamMin ^ 2 * s *
      Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ)) := by
    have hinv_s : s⁻¹ ≤ lamMin := by
      rw [inv_le_comm₀ hs_pos hmin]; dsimp [s]; rw [slcScale_apply]; linarith [inv_pos.mpr hα]
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith [hd_ge])).trans_eq (Real.sqrt_sq hd_pos.le)
    have h1_le_sq : 1 ≤ Real.sqrt (2 * Real.log (2 * (d : ℝ))) :=
      Real.one_le_sqrt.mpr (by linarith [hlog_ge])
    have hd_inv_le : 1 / (d : ℝ) ≤
        Real.sqrt 2 * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ)) := by
      calc 1 / (d : ℝ) ≤ 1 / Real.sqrt (d : ℝ) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd_pos) hsqrt_le
        _ ≤ Real.sqrt (2 * Real.log (2 * (d : ℝ))) / Real.sqrt (d : ℝ) :=
            div_le_div_of_nonneg_right h1_le_sq (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ)) := by
            rw [Real.sqrt_mul zero_le_two, mul_div_assoc, Real.sqrt_div hlog_pos.le (d : ℝ)]
    calc eps_t ≤ 1 / (s * (d : ℝ)) := by
            rw [show eps_t = 1 / L_t by simp [eps_t]]
            exact one_div_le_one_div_of_le (mul_pos hs_pos hd_pos) (by dsimp [L_t]; nlinarith)
      _ = s * (s⁻¹) ^ 2 * (1 / (d : ℝ)) := by field_simp [hs_pos.ne']
      _ ≤ s * lamMin ^ 2 * (Real.sqrt 2 * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le)
            hinv_s 2) hs_pos.le) hd_inv_le (by positivity) (by positivity)
      _ = Real.sqrt 2 * lamMin ^ 2 * s * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ)) := by ring
  have hcomb_le : r_t + eps_t ≤ C_loc * s * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ)) := by
    linarith [heps_le, show C_loc * s * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ)) = r_t +
      Real.sqrt 2 * lamMin ^ 2 * s * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ)) by
      dsimp [r_t, C_loc]; ring]
  obtain ⟨hadm, hopt⟩ := isConstrainedMLE_iff.mp hest
  obtain ⟨_, hest_icc⟩ := isAdmissibleEstimator_iff.mp hadm
  have hsub_mle :
      {y | C_loc * s * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ)) <
          |est y - lamStar|} ⊆
        {y | ∃ lam ∈ precisionSet lamMin lamMax, r_t + eps_t ≤ |lam - lamStar| ∧
            negLogLikelihood P lam y - negLogLikelihood P lamStar y ≤ 0} := fun y hy ↦
    ⟨est y, mem_precisionSet_iff.mpr (hest_icc y), hcomb_le.trans hy.out.le,
      by linarith [hopt y lamStar hStar]⟩
  refine (measureReal_mono hsub_mle).trans (hunif.trans ?_)
  rw [Real.rpow_def_of_pos h2d_pos, show Real.log (2 * (d : ℝ)) * (-3 : ℝ) = -t by
    dsimp [t]; ring]
  linarith [hrt_exp]

/-- **High-probability MLE localization** (Eqs. C.8–C.10):
in the nontrivial regime `s^2 * log(2d) / d ≤ Δ_Λ^2`,
`P_{lamStar}(C_loc * s * √(log(2d) / d) < |mleEstimator - lamStar|) ≤ 2 * (2d)^(-3)`. -/
theorem slc_mle_localization :
    ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin ≤ lamMax →
    ∃ C_loc > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsStrongLogConcavePrior α P →
      slcScale α lamMin ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ) ≤
          precisionWidth lamMin lamMax ^ 2 →
        ∀ {lamStar : ℝ}, lamStar ∈ precisionSet lamMin lamMax →
          (obsLaw P lamStar).real
              {y | C_loc * slcScale α lamMin * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ)) <
                |mleEstimator P lamMin lamMax y - lamStar|} ≤
            2 * (2 * (d : ℝ)) ^ (-3 : ℝ) := by
  intro lamMin lamMax hmin hle
  obtain ⟨C_loc, hC_pos, hloc⟩ := slc_mle_localization_of_isConstrainedMLE hmin hle
  refine ⟨C_loc, hC_pos, fun {d} hd {α} hα {P} hP hreg {lamStar} hStar ↦ ?_⟩
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  exact hloc hd hα hP (isConstrainedMLE_mleEstimator P hmin hle) hreg hStar

/-- **Constrained MLE minimax-rate upper bound for strongly log-concave priors**
(Theorem `\label{thm:slc}`): for any constrained MLE `est`,
`sup_{λ ∈ Λ} E_{λ, P}[(est(Y) - λ)^2] ≲_Λ min{Δ_Λ^2, (1 + α⁻¹)^2 log(2d) / d}`. -/
theorem slc_mle_mse_upper_bound_of_isConstrainedMLE :
    ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin ≤ lamMax →
    ∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsStrongLogConcavePrior α P →
      ∀ {est : EuclideanSpace ℝ (Fin d) → ℝ}, IsConstrainedMLE P lamMin lamMax est →
      estimatorSupRisk P lamMin lamMax est ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C * ((1 + α⁻¹) ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ))) := by
  intro lamMin lamMax hmin hle
  obtain ⟨C_loc, _, hloc⟩ := slc_mle_localization_of_isConstrainedMLE hmin hle
  let M₀ : ℝ := max 1 lamMin⁻¹
  let C : ℝ := (C_loc ^ 2 + lamMax ^ 2 * lamMin ^ 2 / 2 + 1) * M₀ ^ 2
  have hM₀_ge : 1 ≤ M₀ := le_max_left 1 lamMin⁻¹
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro d hd α hα P hP est hest
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  obtain ⟨hadm, _⟩ := isConstrainedMLE_iff.mp hest
  obtain ⟨hest_meas, hest_icc⟩ := isAdmissibleEstimator_iff.mp hadm
  have hest_mem : ∀ y, est y ∈ precisionSet lamMin lamMax :=
    fun y ↦ mem_precisionSet_iff.mpr (hest_icc y)
  have hsup_le_width := estimatorSupRisk_le_precisionWidth_sq P hle hest_mem
  refine le_min hsup_le_width ?_
  let s := slcScale α lamMin
  have hs_pos : 0 < s := by dsimp [s]; rw [slcScale_apply]; positivity
  have hs2_le : s ^ 2 ≤ M₀ ^ 2 * (1 + α⁻¹) ^ 2 := by
    have hs_le : s ≤ M₀ * (1 + α⁻¹) := by
      dsimp [s]; rw [slcScale_apply]
      nlinarith [hM₀_ge, le_max_right (1 : ℝ) lamMin⁻¹, inv_pos.mpr hα]
    exact (pow_le_pow_left₀ hs_pos.le hs_le 2).trans_eq (by ring)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (d : ℝ)) := half_le_log_two_mul_nat hd
  have hlog_pos : 0 < Real.log (2 * (d : ℝ)) := by linarith
  by_cases hreg : precisionWidth lamMin lamMax ^ 2 < s ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)
  · have hM₀2_le_C : M₀ ^ 2 ≤ C := le_mul_of_one_le_left (sq_nonneg M₀)
      (by linarith [sq_nonneg C_loc, mul_nonneg (sq_nonneg lamMax) (sq_nonneg lamMin)])
    calc estimatorSupRisk P lamMin lamMax est
        ≤ s ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ) := hsup_le_width.trans hreg.le
      _ ≤ M₀ ^ 2 * ((1 + α⁻¹) ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)) := by
          rw [show M₀ ^ 2 * ((1 + α⁻¹) ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)) =
            (M₀ ^ 2 * (1 + α⁻¹) ^ 2) * Real.log (2 * (d : ℝ)) / (d : ℝ) by ring]; gcongr
      _ ≤ C * ((1 + α⁻¹) ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hM₀2_le_C (by positivity)
  · push Not at hreg
    rw [estimatorSupRisk_def]
    refine csSup_le (Nonempty.image _ ⟨lamMin, mem_precisionSet_iff.mpr ⟨le_rfl, hle⟩⟩) ?_
    rintro _ ⟨lamStar, hStar, rfl⟩
    let δ : ℝ := C_loc * s * Real.sqrt (Real.log (2 * (d : ℝ)) / (d : ℝ))
    let E : Set (EuclideanSpace ℝ (Fin d)) := {y | δ < |est y - lamStar|}
    have hE_meas : MeasurableSet E := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hest_meas.sub_const lamStar))
    let μ := obsLaw P lamStar
    have _ : IsProbabilityMeasure μ := isProbabilityMeasure_obsLaw P lamStar
    let Δ := precisionWidth lamMin lamMax
    have hint : Integrable (fun y ↦ (est y - lamStar) ^ 2) μ :=
      Integrable.of_bound ((hest_meas.sub_const lamStar).pow_const 2).aestronglyMeasurable
        (Δ ^ 2) (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact estimator_sub_sq_le_width_sq hStar hest_mem y)
    have hE_int : ∫ y in E, (est y - lamStar) ^ 2 ∂μ ≤ μ.real E * Δ ^ 2 :=
      (setIntegral_mono_on hint.integrableOn (integrableOn_const (C := Δ ^ 2)) hE_meas
        fun y _ ↦ estimator_sub_sq_le_width_sq hStar hest_mem y).trans_eq
        (by rw [setIntegral_const, smul_eq_mul])
    have hEc_int : ∫ y in Eᶜ, (est y - lamStar) ^ 2 ∂μ ≤ μ.real Eᶜ * δ ^ 2 :=
      (setIntegral_mono_on hint.integrableOn (integrableOn_const (C := δ ^ 2))
        hE_meas.compl fun y hy ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hy) 2).trans_eq
        (by rw [setIntegral_const, smul_eq_mul])
    have hrpow_le : (2 * (d : ℝ)) ^ (-3 : ℝ) ≤ 1 / (8 * (d : ℝ)) := by
      rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * d),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ((d : ℝ) - 1)])
    have hterm1 : μ.real E * Δ ^ 2 ≤
        (lamMax ^ 2 * lamMin ^ 2 / 2) * (s ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)) := by
      have hμE_le : μ.real E ≤ 1 / (4 * (d : ℝ)) :=
        (hloc hd hα hP hest hreg hStar).trans
          ((mul_le_mul_of_nonneg_left hrpow_le zero_le_two).trans_eq (by ring))
      have hΔ2_le : Δ ^ 2 ≤ lamMax ^ 2 := pow_le_pow_left₀
        (by dsimp [Δ]; rw [precisionWidth_apply]; linarith)
        (by dsimp [Δ]; rw [precisionWidth_apply]; linarith) 2
      have h1_le_ms : 1 ≤ lamMin * s := (mul_inv_cancel₀ hmin.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (by dsimp [s]; rw [slcScale_apply]; linarith [inv_pos.mpr hα])
          hmin.le)
      calc μ.real E * Δ ^ 2 ≤ (1 / (4 * (d : ℝ))) * lamMax ^ 2 :=
            mul_le_mul hμE_le hΔ2_le (sq_nonneg _) (by positivity)
        _ ≤ (lamMax ^ 2 / 4) *
              ((lamMin ^ 2 * s ^ 2) * (2 * Real.log (2 * (d : ℝ))) / (d : ℝ)) := by
            rw [show (1 / (4 * (d : ℝ))) * lamMax ^ 2 = (lamMax ^ 2 / 4) * (1 / (d : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (by nlinarith [show 1 ≤ lamMin ^ 2 * s ^ 2 by nlinarith, hlog_ge]) hd_pos.le)
              (by positivity)
        _ = (lamMax ^ 2 * lamMin ^ 2 / 2) * (s ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)) := by ring
    have hterm2 : μ.real Eᶜ * δ ^ 2 ≤ C_loc ^ 2 * (s ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)) := by
      rw [show δ ^ 2 = C_loc ^ 2 * (s ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)) by
        dsimp [δ]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hd_pos.le)]; ring]
      exact mul_le_of_le_one_left (by positivity)
        ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
    calc estimatorMSE P lamStar est
        = (∫ y in E, (est y - lamStar) ^ 2 ∂μ) + (∫ y in Eᶜ, (est y - lamStar) ^ 2 ∂μ) := by
          rw [estimatorMSE_def, integral_add_compl hE_meas hint]
      _ ≤ μ.real E * Δ ^ 2 + μ.real Eᶜ * δ ^ 2 := add_le_add hE_int hEc_int
      _ ≤ (C_loc ^ 2 + lamMax ^ 2 * lamMin ^ 2 / 2 + 1) *
            (s ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)) := by
          linarith [hterm1, hterm2, show (0 : ℝ) ≤ s ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ) from
            by positivity]
      _ ≤ (C_loc ^ 2 + lamMax ^ 2 * lamMin ^ 2 / 2 + 1) *
            (M₀ ^ 2 * (1 + α⁻¹) ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)) := by gcongr
      _ = C * ((1 + α⁻¹) ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ)) := by dsimp [C]; ring

/-- **Constrained MLE minimax-rate upper bound for strongly log-concave priors**
(Theorem `\label{thm:slc}`):
`sup_{λ ∈ Λ} E_{λ, P}[(λ̂_{MLE, P}(Y) - λ)^2] ≲_Λ min{Δ_Λ^2, (1 + α⁻¹)^2 log(2d) / d}`. -/
theorem slc_mle_mse_upper_bound :
    ∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin ≤ lamMax →
    ∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsStrongLogConcavePrior α P →
      estimatorSupRisk P lamMin lamMax (mleEstimator P lamMin lamMax) ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C * ((1 + α⁻¹) ^ 2 * Real.log (2 * (d : ℝ)) / (d : ℝ))) := by
  intro lamMin lamMax hmin hle
  obtain ⟨C, hC_pos, hmse⟩ := slc_mle_mse_upper_bound_of_isConstrainedMLE hmin hle
  refine ⟨C, hC_pos, fun {d} hd {α} hα {P} hP ↦ ?_⟩
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_slc hα hP
  exact hmse hd hα hP (isConstrainedMLE_mleEstimator P hmin hle)

end MLELocalizationAndRisk

end Papers.arxiv_2609_33008

end
