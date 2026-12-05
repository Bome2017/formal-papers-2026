module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Forouhesh, "Contextual
   Deconvolution for Variance-Stable Demand Sensing: Kernel-Modulated Operators in Promotional
   Retail", arXiv:2607.25664 (v1), https://arxiv.org/abs/2607.25664v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2607_25664.Identifiability
public import Papers.arxiv_2607_25664.Operators
public import Papers.arxiv_2607_25664.Profiling

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Two-Stage Error Propagation and Temporal Variance Ratio

Formalization of two-stage kernel estimation error propagation into the profiled Lasso and
baseline error bound, the centering projector, temporal standard deviation, temporal variance,
and temporal variance-ratio inflation bounds, together with a concrete non-degenerate
intended-domain joint witness from Mohammad Forouhesh, *Contextual Deconvolution for
Variance-Stable Demand Sensing: Kernel-Modulated Operators in Promotional Retail*
(`arXiv:2607.25664v1`).

## Main declarations

* **Two-stage error propagation**:
  `Papers.arxiv_2607_25664.l2_opNorm_contextModulatedOp_sub_le`,
  `Papers.arxiv_2607_25664.norm_le_sqrt_card_mul_linf`,
  `Papers.arxiv_2607_25664.norm_contextModulatedOp_sub_mulVec_le`,
  `Papers.arxiv_2607_25664.twoStage_error_propagation_of_opNorm`,
  `Papers.arxiv_2607_25664.twoStage_error_propagation`.
* **Centering projector, temporal variance, and variance ratio**:
  `Papers.arxiv_2607_25664.centeringProj`,
  `Papers.arxiv_2607_25664.centeringProj_def`,
  `Papers.arxiv_2607_25664.centeringProj_apply`,
  `Papers.arxiv_2607_25664.centeringProj_isHermitian`,
  `Papers.arxiv_2607_25664.centeringProj_transpose`,
  `Papers.arxiv_2607_25664.centeringProj_mul_self`,
  `Papers.arxiv_2607_25664.norm_centeringProj_mulVec_le`,
  `Papers.arxiv_2607_25664.temporalStd`,
  `Papers.arxiv_2607_25664.temporalStd_def`,
  `Papers.arxiv_2607_25664.temporalStd_nonneg`,
  `Papers.arxiv_2607_25664.temporalStd_add_le`,
  `Papers.arxiv_2607_25664.temporalStd_neg`,
  `Papers.arxiv_2607_25664.temporalStd_sub_le`,
  `Papers.arxiv_2607_25664.temporalStd_le_norm_div_sqrt`,
  `Papers.arxiv_2607_25664.temporalVar`,
  `Papers.arxiv_2607_25664.temporalVar_def`,
  `Papers.arxiv_2607_25664.temporalVar_nonneg`,
  `Papers.arxiv_2607_25664.varianceRatio`,
  `Papers.arxiv_2607_25664.varianceRatio_def`,
  `Papers.arxiv_2607_25664.temporal_vr_bound`,
  `Papers.arxiv_2607_25664.twoStage_temporal_vr_bound`.
* **Variational lower bound and intended-domain non-vacuity witness**:
  `Papers.arxiv_2607_25664.inner_sq_le_mul_norm_profileProjSqrt_sq`,
  `Papers.arxiv_2607_25664.exists_intended_domain_cd_witness`.

## Source correspondence

Read against `arXiv:2607.25664v1` (`sections/appendix.tex`):
* Theorem `\ref{thm:twostage}` and Equations `\eqref{eq:A5prime}`–`\eqref{eq:E-def}`:
  `Papers.arxiv_2607_25664.l2_opNorm_contextModulatedOp_sub_le`,
  `Papers.arxiv_2607_25664.norm_le_sqrt_card_mul_linf`,
  `Papers.arxiv_2607_25664.norm_contextModulatedOp_sub_mulVec_le`,
  `Papers.arxiv_2607_25664.twoStage_error_propagation_of_opNorm`,
  `Papers.arxiv_2607_25664.twoStage_error_propagation`.
* Temporal centering projector, temporal variance, and Corollary `\ref{cor:vr}`
  (`\eqref{eq:vr-final}`):
  `Papers.arxiv_2607_25664.centeringProj`,
  `Papers.arxiv_2607_25664.temporalStd`,
  `Papers.arxiv_2607_25664.temporalVar`,
  `Papers.arxiv_2607_25664.varianceRatio`,
  `Papers.arxiv_2607_25664.temporal_vr_bound`,
  `Papers.arxiv_2607_25664.twoStage_temporal_vr_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25664

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Part A — Two-stage error propagation -/

section TwoStageErrorPropagation

private lemma isProbabilityMeasure_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ} {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P) : IsProbabilityMeasure P := ⟨by
  rw [← Set.preimage_univ (f := xi),
    ← Measure.map_apply_of_aemeasurable hxi.aemeasurable MeasurableSet.univ,
    hxi.map_eq, measure_univ]⟩

private lemma l2_opNorm_sub_comm {T : ℕ} (A B : Matrix (Fin T) (Fin T) ℝ) :
    ‖A - B‖ = ‖B - A‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def, map_sub, map_sub, norm_sub_rev]

private lemma l2_opNorm_nonneg_mat {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    0 ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  exact norm_nonneg _

/-- Spectral norm bound on the context-modulated operator perturbation
`‖A(phiHat) - A(phiStar)‖₂ ≤ √(K * (n + 1)) * ‖phiHat - phiStar‖₂`. -/
theorem l2_opNorm_contextModulatedOp_sub_le {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phiHat phiStar : Fin K → ℕ → ℝ) (hf : ∀ m t, f m t ∈ Set.Icc (0 : ℝ) 1) :
    ‖contextModulatedOp n f phiHat - contextModulatedOp n f phiStar‖ ≤
      √((K * (n + 1) : ℕ) : ℝ) *
        √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2) := by
  rw [contextModulatedOp_sub]
  exact l2_opNorm_contextModulatedOp_le_l2 n f (fun m k ↦ phiHat m k - phiStar m k) hf

/-- Euclidean norm bound by support cardinality and sup-norm: for `x` supported on `S`,
`‖x‖₂ ≤ √|S| * ‖x‖_∞`. -/
theorem norm_le_sqrt_card_mul_linf {T : ℕ} (S : Finset (Fin T))
    (x : EuclideanSpace ℝ (Fin T)) (hx : ∀ j : Fin T, j ∉ S → x j = 0) :
    ‖x‖ ≤ √(S.card : ℝ) * ‖x.ofLp‖ := by
  refine (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsub : (∑ j : Fin T, ‖x j‖ ^ 2) = ∑ j ∈ S, ‖x j‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
    simp [hx j hj]
  rw [hsub]
  calc ∑ j ∈ S, ‖x j‖ ^ 2
      ≤ ∑ _j ∈ S, ‖x.ofLp‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm x.ofLp j)
    _ = (S.card : ℝ) * ‖x.ofLp‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Perturbation action bound for context-modulated operators on sparse vectors:
`‖(A(phiHat) - A(phiStar)) xSpecStar‖₂ ≤`
`√(K * (n + 1)) * ‖phiHat - phiStar‖₂ * √|S| * ‖xSpecStar‖_∞`. -/
theorem norm_contextModulatedOp_sub_mulVec_le {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phiHat phiStar : Fin K → ℕ → ℝ) (hf : ∀ m t, f m t ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset (Fin T)) (xSpecStar : EuclideanSpace ℝ (Fin T))
    (hx : ∀ j : Fin T, j ∉ S → xSpecStar j = 0) :
    ‖(contextModulatedOp n f phiHat - contextModulatedOp n f phiStar).toEuclideanLin
        xSpecStar‖ ≤
      √((K * (n + 1) : ℕ) : ℝ) *
        √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2) *
        √(S.card : ℝ) * ‖xSpecStar.ofLp‖ := by
  have h1 := l2_opNorm_contextModulatedOp_sub_le n f phiHat phiStar hf
  have h2 := norm_le_sqrt_card_mul_linf S xSpecStar hx
  have hmul : ‖(contextModulatedOp n f phiHat - contextModulatedOp n f phiStar).toEuclideanLin
      xSpecStar‖ ≤
      ‖contextModulatedOp n f phiHat - contextModulatedOp n f phiStar‖ * ‖xSpecStar‖ :=
    Matrix.l2_opNorm_mulVec (contextModulatedOp n f phiHat - contextModulatedOp n f phiStar)
      xSpecStar
  have hprod : ‖contextModulatedOp n f phiHat - contextModulatedOp n f phiStar‖ * ‖xSpecStar‖ ≤
      (√((K * (n + 1) : ℕ) : ℝ) *
        √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2)) *
        (√(S.card : ℝ) * ‖xSpecStar.ofLp‖) :=
    mul_le_mul h1 h2 (norm_nonneg xSpecStar) (by positivity)
  refine hmul.trans (hprod.trans_eq ?_)
  ring

/-- General two-stage error propagation for an estimated operator `A_hat` approximating `A_star`:
when `‖A_hat - A_star‖₂ ≤ epsPhi`, `‖A_hat‖₂ ≤ rhoAHat`, `AssumptionA` holds for `A_hat`, and the
strengthened regularization level `(4 / gamma) * (2 * sigma * √(log T) + √lamSmooth * epsL +
epsPhi * √|S| * ‖xSpecStar‖_∞) ≤ lam1` is satisfied, with probability at least `1 - 3 / T` the
profiled Lasso recovers the support, `ℓ₂` support error, and signs under `β`-min, and the joint
estimator `(xBaseHat, xSpecHat)` is unique and satisfies the four-term baseline error bound. -/
theorem twoStage_error_propagation_of_opNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T m : ℕ} (A_hat A_star : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    (xBaseStar xSpecStar : EuclideanSpace ℝ (Fin T)) (S : Finset (Fin T))
    (lamSmooth lam1 sigma epsL gamma kappa epsPhi rhoAHat : ℝ)
    (hA_hat : AssumptionA A_hat L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa)
    (hepsPhi : ‖A_hat - A_star‖ ≤ epsPhi) (hrhoAHat : ‖A_hat‖ ≤ rhoAHat)
    (ha5' : (4 / gamma) * (2 * sigma * √(Real.log (T : ℝ)) + √lamSmooth * epsL +
      epsPhi * √(S.card : ℝ) * ‖xSpecStar.ofLp‖) ≤ lam1)
    {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P) :
    1 - 3 / (T : ℝ) ≤ P.real {ω |
      (∃! xSpecHat, IsMinOn (profiledLassoObjective ((profileProjSqrt L
        hA_hat.smooth_pos.le).toEuclideanLin (xBaseStar + A_star.toEuclideanLin xSpecStar +
        sigma • xi ω)) (profiledDesign A_hat L hA_hat.smooth_pos.le) lam1) Set.univ xSpecHat) ∧
      (∀ xSpecHat, IsMinOn (profiledLassoObjective ((profileProjSqrt L
          hA_hat.smooth_pos.le).toEuclideanLin (xBaseStar + A_star.toEuclideanLin xSpecStar +
          sigma • xi ω)) (profiledDesign A_hat L hA_hat.smooth_pos.le) lam1)
          Set.univ xSpecHat →
        (∀ j : Fin T, j ∉ S → xSpecHat j = 0) ∧
        ‖restrictSupport S xSpecHat - restrictSupport S xSpecStar‖ ≤
          2 * lam1 * √(S.card : ℝ) / kappa ∧
        ((∀ j ∈ S, 2 * lam1 * √(S.card : ℝ) / kappa < |xSpecStar j|) →
          ∀ j : Fin T, Real.sign (xSpecHat j) = Real.sign (xSpecStar j))) ∧
      (∃! p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T), IsMinOn
        (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦ cdObjective
          (xBaseStar + A_star.toEuclideanLin xSpecStar + sigma • xi ω)
          A_hat L lamSmooth lam1 q.1 q.2)
        Set.univ p) ∧
      (∀ xBaseHat xSpecHat, IsMinOn (fun q : EuclideanSpace ℝ (Fin T) ×
          EuclideanSpace ℝ (Fin T) ↦ cdObjective (xBaseStar + A_star.toEuclideanLin xSpecStar +
            sigma • xi ω) A_hat L lamSmooth lam1 q.1 q.2) Set.univ (xBaseHat, xSpecHat) →
        ‖xBaseHat - xBaseStar‖ ≤ √lamSmooth * epsL +
          (epsPhi * √(S.card : ℝ) * ‖xSpecStar.ofLp‖) +
          rhoAHat * (2 * lam1 * √(S.card : ℝ) / kappa) +
          sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ))))} := by
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_stdGaussian hxi
  have hSmooth : 0 ≤ lamSmooth := hA_hat.smooth_pos.le
  let M_hat : Matrix (Fin T) (Fin T) ℝ := profiledDesign A_hat L hSmooth
  let Psqrt : Matrix (Fin T) (Fin T) ℝ := profileProjSqrt L hSmooth
  let Smat : Matrix (Fin T) (Fin T) ℝ := smootherMatrix L lamSmooth
  have hprob := effectiveNoise_and_smoother_prob_bound L M_hat hA_hat.a2_colNorm hSmooth
    hA_hat.sigma_nonneg hxi
  refine hprob.trans
    (measureReal_mono (fun ω ⟨hnoise_corr, hsmoother_norm⟩ ↦ ?_) (measure_ne_top P _))
  simp only [Set.mem_ofPred_eq]
  let eps : EuclideanSpace ℝ (Fin T) := sigma • xi ω
  let deltaAx : EuclideanSpace ℝ (Fin T) := (A_star - A_hat).toEuclideanLin xSpecStar
  let b : EuclideanSpace ℝ (Fin T) := xBaseStar + A_star.toEuclideanLin xSpecStar + eps
  have hdeltaAx_eq :
      deltaAx = A_star.toEuclideanLin xSpecStar - A_hat.toEuclideanLin xSpecStar := by
    ext i
    simp [deltaAx]
  have hb_eq : b = xBaseStar + A_hat.toEuclideanLin xSpecStar + (deltaAx + eps) := by
    dsimp [b]
    rw [hdeltaAx_eq]
    abel
  have hdeltaAx_norm : ‖deltaAx‖ ≤ epsPhi * √(S.card : ℝ) * ‖xSpecStar.ofLp‖ := by
    have hnorm_sub : ‖A_star - A_hat‖ ≤ epsPhi := (l2_opNorm_sub_comm A_star A_hat).trans_le hepsPhi
    have hmul : ‖deltaAx‖ ≤ ‖A_star - A_hat‖ * ‖xSpecStar‖ :=
      Matrix.l2_opNorm_mulVec (A_star - A_hat) xSpecStar
    have hprod : ‖A_star - A_hat‖ * ‖xSpecStar‖ ≤
        epsPhi * (√(S.card : ℝ) * ‖xSpecStar.ofLp‖) :=
      mul_le_mul hnorm_sub (norm_le_sqrt_card_mul_linf S xSpecStar hA_hat.support_sub)
        (norm_nonneg xSpecStar) ((l2_opNorm_nonneg_mat _).trans hnorm_sub)
    refine hmul.trans (hprod.trans_eq ?_)
    ring
  let w : EuclideanSpace ℝ (Fin T) :=
    Psqrt.toEuclideanLin (deltaAx + eps) + Psqrt.toEuclideanLin xBaseStar
  have hy_eq : Psqrt.toEuclideanLin b = M_hat.toEuclideanLin xSpecStar + w := by
    rw [hb_eq]
    exact effectiveNoise_decomp xBaseStar xSpecStar (deltaAx + eps) A_hat L hSmooth
  have hw_bound : ∀ j : Fin T, |inner ℝ (designColumn M_hat j) w| ≤ gamma * lam1 / 4 := fun j ↦ by
    have hgamma_pos : 0 < gamma := hA_hat.gamma_mem.1
    have ha5 := ha5'
    rw [← le_div_iff₀' (by positivity : 0 < 4 / gamma)] at ha5
    have h3 : 2 * sigma * √(Real.log (T : ℝ)) + √lamSmooth * epsL +
        epsPhi * √(S.card : ℝ) * ‖xSpecStar.ofLp‖ ≤ gamma * lam1 / 4 :=
      ha5.trans_eq (by field_simp [hgamma_pos.ne'])
    have h2 : |inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin xBaseStar)| ≤
        √lamSmooth * epsL :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hA_hat.a2_colNorm j)
        (smoothingBias_norm_le L hSmooth xBaseStar hA_hat.a1_smooth) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
    have h1 : |inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin deltaAx)| ≤
        epsPhi * √(S.card : ℝ) * ‖xSpecStar.ofLp‖ :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hA_hat.a2_colNorm j)
        ((norm_profileProjSqrt_mulVec_le L hSmooth deltaAx).trans hdeltaAx_norm)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    rw [show inner ℝ (designColumn M_hat j) w =
        inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin deltaAx) +
          inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin eps) +
          inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin xBaseStar) from by
        dsimp [w]
        rw [map_add, inner_add_right, inner_add_right]]
    have habs1 := abs_add_le
      (inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin deltaAx) +
        inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin eps))
      (inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin xBaseStar))
    have habs2 := abs_add_le
      (inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin deltaAx))
      (inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin eps))
    calc |inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin deltaAx) +
            inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin eps) +
            inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin xBaseStar)|
        ≤ |inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin deltaAx) +
            inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin eps)| +
            |inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin xBaseStar)| := habs1
      _ ≤ (|inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin deltaAx)| +
            |inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin eps)|) +
            |inner ℝ (designColumn M_hat j) (Psqrt.toEuclideanLin xBaseStar)| :=
          add_le_add habs2 le_rfl
      _ ≤ (epsPhi * √(S.card : ℝ) * ‖xSpecStar.ofLp‖ +
            2 * sigma * √(Real.log (T : ℝ))) + √lamSmooth * epsL :=
          add_le_add (add_le_add h1 (hnoise_corr j)) h2
      _ = 2 * sigma * √(Real.log (T : ℝ)) + √lamSmooth * epsL +
            epsPhi * √(S.card : ℝ) * ‖xSpecStar.ofLp‖ := by ring
      _ ≤ gamma * lam1 / 4 := h3
  obtain ⟨huniq_spec, hrec_spec⟩ := lasso_primal_dual_recovery M_hat xSpecStar w S hA_hat.sparse_pos
    hA_hat.gamma_mem hA_hat.kappa_pos hA_hat.support_sub hA_hat.a3_incoherence hA_hat.quadForm_le
    hw_bound
  rw [← hy_eq] at huniq_spec hrec_spec
  refine ⟨huniq_spec, hrec_spec, ?_, ?_⟩
  · obtain ⟨xSpecHat, hxSpecHat_min, hxSpecHat_uniq⟩ := huniq_spec
    let xBaseHat : EuclideanSpace ℝ (Fin T) :=
      Smat.toEuclideanLin (b - A_hat.toEuclideanLin xSpecHat)
    refine ⟨(xBaseHat, xSpecHat), (isMinOn_cdObjective_iff_profiled b A_hat L hSmooth lam1 xBaseHat
      xSpecHat).mpr ⟨hxSpecHat_min, rfl⟩, fun ⟨xBase', xSpec'⟩ hmin' ↦ ?_⟩
    obtain ⟨hxSpec'_min, hxBase'_eq⟩ :=
      (isMinOn_cdObjective_iff_profiled b A_hat L hSmooth lam1 xBase' xSpec').mp hmin'
    have hxSpec_eq : xSpec' = xSpecHat := hxSpecHat_uniq xSpec' hxSpec'_min
    exact Prod.ext (by rw [hxBase'_eq, hxSpec_eq]) hxSpec_eq
  · intro xBaseHat xSpecHat hmin
    obtain ⟨hxSpecHat_min, hxBaseHat_eq⟩ :=
      (isMinOn_cdObjective_iff_profiled b A_hat L hSmooth lam1 xBaseHat xSpecHat).mp hmin
    obtain ⟨hsupp_hat, hl2_hat, _⟩ := hrec_spec xSpecHat hxSpecHat_min
    have hdecomp : xBaseHat - xBaseStar =
        -((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) +
          Smat.toEuclideanLin deltaAx +
          Smat.toEuclideanLin (A_hat.toEuclideanLin (xSpecStar - xSpecHat)) +
          Smat.toEuclideanLin eps := by
      have hP_eq : -((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) =
          Smat.toEuclideanLin xBaseStar - xBaseStar := by
        rw [profileProjMatrix_def]
        change -((1 - Smat).toEuclideanLin xBaseStar) = Smat.toEuclideanLin xBaseStar - xBaseStar
        rw [map_sub, LinearMap.sub_apply,
          show (1 : Matrix (Fin T) (Fin T) ℝ).toEuclideanLin xBaseStar = xBaseStar from by
            ext i; simp]
        abel
      rw [hxBaseHat_eq, show b - A_hat.toEuclideanLin xSpecHat =
        xBaseStar + deltaAx + A_hat.toEuclideanLin (xSpecStar - xSpecHat) + eps from by
        rw [hb_eq, map_sub]
        abel]
      simp only [map_add]
      rw [hP_eq]
      abel
    have hterm1 : ‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar)‖ ≤
        √lamSmooth * epsL := by
      rw [norm_neg]
      exact (norm_profileProjMatrix_mulVec_le L hSmooth xBaseStar).trans
        (smoothingBias_norm_le L hSmooth xBaseStar hA_hat.a1_smooth)
    have hterm2 : ‖Smat.toEuclideanLin deltaAx‖ ≤ epsPhi * √(S.card : ℝ) * ‖xSpecStar.ofLp‖ :=
      (norm_smootherMatrix_mulVec_le L hSmooth deltaAx).trans hdeltaAx_norm
    have hterm3 : ‖Smat.toEuclideanLin (A_hat.toEuclideanLin (xSpecStar - xSpecHat))‖ ≤
        rhoAHat * (2 * lam1 * √(S.card : ℝ) / kappa) := by
      have hpad : padSupport S (restrictSupport S (xSpecStar - xSpecHat)) =
          xSpecStar - xSpecHat := padSupport_restrictSupport S fun j hj ↦ by
        simp [hA_hat.support_sub j hj, hsupp_hat j hj]
      have h3 : ‖xSpecStar - xSpecHat‖ ≤ 2 * lam1 * √(S.card : ℝ) / kappa := by
        rw [show ‖xSpecStar - xSpecHat‖ =
          ‖restrictSupport S xSpecHat - restrictSupport S xSpecStar‖ from by
          conv_lhs => rw [← hpad, norm_padSupport]
          rw [show restrictSupport S (xSpecStar - xSpecHat) =
            -(restrictSupport S xSpecHat - restrictSupport S xSpecStar) by ext i; simp, norm_neg]]
        exact hl2_hat
      have hsm : ‖Smat.toEuclideanLin (A_hat.toEuclideanLin (xSpecStar - xSpecHat))‖ ≤
          ‖A_hat.toEuclideanLin (xSpecStar - xSpecHat)‖ :=
        norm_smootherMatrix_mulVec_le L hSmooth _
      have hop : ‖A_hat.toEuclideanLin (xSpecStar - xSpecHat)‖ ≤
          ‖A_hat‖ * ‖xSpecStar - xSpecHat‖ :=
        Matrix.l2_opNorm_mulVec A_hat (xSpecStar - xSpecHat)
      have hmul : ‖A_hat‖ * ‖xSpecStar - xSpecHat‖ ≤
          rhoAHat * (2 * lam1 * √(S.card : ℝ) / kappa) :=
        mul_le_mul hrhoAHat h3 (norm_nonneg _) ((l2_opNorm_nonneg_mat A_hat).trans hrhoAHat)
      exact hsm.trans (hop.trans hmul)
    have hterm4 : ‖Smat.toEuclideanLin eps‖ ≤
        sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ))) :=
      hsmoother_norm
    rw [hdecomp]
    have htri1 : ‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) +
        Smat.toEuclideanLin deltaAx +
        Smat.toEuclideanLin (A_hat.toEuclideanLin (xSpecStar - xSpecHat)) +
        Smat.toEuclideanLin eps‖ ≤
        ‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) +
          Smat.toEuclideanLin deltaAx +
          Smat.toEuclideanLin (A_hat.toEuclideanLin (xSpecStar - xSpecHat))‖ +
          ‖Smat.toEuclideanLin eps‖ := norm_add_le _ _
    have htri2 : ‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) +
        Smat.toEuclideanLin deltaAx +
        Smat.toEuclideanLin (A_hat.toEuclideanLin (xSpecStar - xSpecHat))‖ ≤
        ‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) +
          Smat.toEuclideanLin deltaAx‖ +
          ‖Smat.toEuclideanLin (A_hat.toEuclideanLin (xSpecStar - xSpecHat))‖ := norm_add_le _ _
    have htri3 : ‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) +
        Smat.toEuclideanLin deltaAx‖ ≤
        ‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar)‖ +
          ‖Smat.toEuclideanLin deltaAx‖ := norm_add_le _ _
    exact htri1.trans (add_le_add (htri2.trans (add_le_add (htri3.trans
      (add_le_add hterm1 hterm2)) hterm3)) hterm4)

/-- Two-stage error propagation for context-modulated operators: specializing
`twoStage_error_propagation_of_opNorm` to `A_hat = contextModulatedOp n f phiHat` and
`A_star = contextModulatedOp n f phiStar` with `f m t ∈ [0, 1]`. -/
theorem twoStage_error_propagation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K T m : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ) (phiHat phiStar : Fin K → ℕ → ℝ)
    (hf : ∀ m t, f m t ∈ Set.Icc (0 : ℝ) 1) (L : Matrix (Fin m) (Fin T) ℝ)
    (xBaseStar xSpecStar : EuclideanSpace ℝ (Fin T)) (S : Finset (Fin T))
    (lamSmooth lam1 sigma epsL gamma kappa : ℝ)
    (hA_hat : AssumptionA (contextModulatedOp n f phiHat)
      L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa)
    (ha5' : (4 / gamma) * (2 * sigma * √(Real.log (T : ℝ)) + √lamSmooth * epsL +
      √((K * (n + 1) : ℕ) : ℝ) *
        √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2) *
        √(S.card : ℝ) * ‖xSpecStar.ofLp‖) ≤ lam1)
    {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P) :
    1 - 3 / (T : ℝ) ≤ P.real {ω |
      (∃! xSpecHat, IsMinOn (profiledLassoObjective ((profileProjSqrt L
        hA_hat.smooth_pos.le).toEuclideanLin (xBaseStar + (contextModulatedOp n f
          phiStar).toEuclideanLin xSpecStar + sigma • xi ω))
        (profiledDesign (contextModulatedOp n f phiHat) L hA_hat.smooth_pos.le) lam1)
        Set.univ xSpecHat) ∧
      (∀ xSpecHat, IsMinOn (profiledLassoObjective ((profileProjSqrt L
          hA_hat.smooth_pos.le).toEuclideanLin (xBaseStar + (contextModulatedOp n f
            phiStar).toEuclideanLin xSpecStar + sigma • xi ω))
          (profiledDesign (contextModulatedOp n f phiHat) L hA_hat.smooth_pos.le) lam1)
          Set.univ xSpecHat →
        (∀ j : Fin T, j ∉ S → xSpecHat j = 0) ∧
        ‖restrictSupport S xSpecHat - restrictSupport S xSpecStar‖ ≤
          2 * lam1 * √(S.card : ℝ) / kappa ∧
        ((∀ j ∈ S, 2 * lam1 * √(S.card : ℝ) / kappa < |xSpecStar j|) →
          ∀ j : Fin T, Real.sign (xSpecHat j) = Real.sign (xSpecStar j))) ∧
      (∃! p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T), IsMinOn
        (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦ cdObjective
          (xBaseStar + (contextModulatedOp n f phiStar).toEuclideanLin xSpecStar +
            sigma • xi ω)
          (contextModulatedOp n f phiHat) L lamSmooth lam1 q.1 q.2)
        Set.univ p) ∧
      (∀ xBaseHat xSpecHat, IsMinOn (fun q : EuclideanSpace ℝ (Fin T) ×
          EuclideanSpace ℝ (Fin T) ↦ cdObjective (xBaseStar + (contextModulatedOp n f
            phiStar).toEuclideanLin xSpecStar + sigma • xi ω)
          (contextModulatedOp n f phiHat) L lamSmooth lam1 q.1 q.2)
          Set.univ (xBaseHat, xSpecHat) →
        ‖xBaseHat - xBaseStar‖ ≤ √lamSmooth * epsL +
          √((K * (n + 1) : ℕ) : ℝ) *
            √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2) *
            √(S.card : ℝ) * ‖xSpecStar.ofLp‖ +
          (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phiHat m k|) *
            (2 * lam1 * √(S.card : ℝ) / kappa) +
          sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ))))} :=
  twoStage_error_propagation_of_opNorm (contextModulatedOp n f phiHat)
    (contextModulatedOp n f phiStar) L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa
    (√((K * (n + 1) : ℕ) : ℝ) *
      √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2))
    (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phiHat m k|)
    hA_hat (l2_opNorm_contextModulatedOp_sub_le n f phiHat phiStar hf)
    (l2_opNorm_contextModulatedOp_le_l1 n f phiHat hf) ha5' hxi

end TwoStageErrorPropagation

/-! ### Part B — Centering projector, temporal variance, and variance ratio -/

section TemporalVarianceRatio

/-- Temporal centering projector `Pi_c = I - (1 / T) 1 1ᵀ`. -/
noncomputable def centeringProj (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  1 - ((1 : ℝ) / (T : ℝ)) • Matrix.of (fun _ _ : Fin T ↦ (1 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2607_25664.centeringProj`. -/
theorem centeringProj_def (T : ℕ) :
    centeringProj T = 1 - ((1 : ℝ) / (T : ℝ)) • Matrix.of (fun _ _ : Fin T ↦ (1 : ℝ)) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2607_25664.centeringProj`. -/
@[simp, grind =]
theorem centeringProj_apply (T : ℕ) (i j : Fin T) :
    centeringProj T i j = (if i = j then (1 : ℝ) else 0) - (T : ℝ)⁻¹ := by
  simp [centeringProj_def, Matrix.one_apply]

/-- `centeringProj T` is Hermitian. -/
theorem centeringProj_isHermitian (T : ℕ) : (centeringProj T).IsHermitian := by
  ext i j
  simp [centeringProj_apply, eq_comm]

/-- Transpose of `centeringProj T` equals itself. -/
theorem centeringProj_transpose (T : ℕ) : (centeringProj T)ᵀ = centeringProj T := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact centeringProj_isHermitian T

/-- For `1 ≤ T`, `centeringProj T` is idempotent: `Pi_c * Pi_c = Pi_c`. -/
@[simp]
theorem centeringProj_mul_self {T : ℕ} (hT : 1 ≤ T) :
    centeringProj T * centeringProj T = centeringProj T := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  rw [Matrix.mul_apply]
  simp only [centeringProj_apply]
  have hsum1 :
      (∑ k : Fin T, ((if i = k then (1 : ℝ) else 0) - (T : ℝ)⁻¹) *
        ((if k = j then (1 : ℝ) else 0) - (T : ℝ)⁻¹)) =
      (∑ k : Fin T, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) -
      (∑ k : Fin T, (T : ℝ)⁻¹ * (if i = k then (1 : ℝ) else 0)) -
      (∑ k : Fin T, (T : ℝ)⁻¹ * (if k = j then (1 : ℝ) else 0)) +
      (∑ _k : Fin T, (T : ℝ)⁻¹ * (T : ℝ)⁻¹) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have ha : (∑ k : Fin T, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) =
      if i = j then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hb : (∑ k : Fin T, (T : ℝ)⁻¹ * (if i = k then (1 : ℝ) else 0)) = (T : ℝ)⁻¹ := by
    rw [← Finset.mul_sum]
    simp
  have hc : (∑ k : Fin T, (T : ℝ)⁻¹ * (if k = j then (1 : ℝ) else 0)) = (T : ℝ)⁻¹ := by
    rw [← Finset.mul_sum]
    simp
  have hd : (∑ _k : Fin T, (T : ℝ)⁻¹ * (T : ℝ)⁻¹) = (T : ℝ)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]
  rw [hsum1, ha, hb, hc, hd]
  ring

private lemma norm_toLp_mulVec_sq_local {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 = x ⬝ᵥ ((Mᵀ * M) *ᵥ x) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 : (∑ i : Fin m, (WithLp.toLp 2 (M *ᵥ x)).ofLp i ^ 2) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    simp [dotProduct, sq]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
    Matrix.mulVec_mulVec]

/-- Contraction bound `‖Pi_c v‖₂ ≤ ‖v‖₂` for `1 ≤ T`. -/
theorem norm_centeringProj_mulVec_le {T : ℕ} (hT : 1 ≤ T) (v : EuclideanSpace ℝ (Fin T)) :
    ‖(centeringProj T).toEuclideanLin v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have htoLp : (centeringProj T).toEuclideanLin v = WithLp.toLp 2 (centeringProj T *ᵥ v.ofLp) := rfl
  rw [htoLp, norm_toLp_mulVec_sq_local, centeringProj_transpose T, centeringProj_mul_self hT,
    EuclideanSpace.real_norm_sq_eq]
  have hdot : v.ofLp ⬝ᵥ (centeringProj T *ᵥ v.ofLp) =
      (∑ i : Fin T, v.ofLp i ^ 2) - (T : ℝ)⁻¹ * (∑ i : Fin T, v.ofLp i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, centeringProj_apply]
    have hrow : ∀ i : Fin T,
        (∑ j : Fin T, ((if i = j then (1 : ℝ) else 0) - (T : ℝ)⁻¹) * v.ofLp j) =
        v.ofLp i - (T : ℝ)⁻¹ * ∑ j : Fin T, v.ofLp j := by
      intro i
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
      simp
    simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]
    have hsum1 : (∑ i : Fin T, v.ofLp i * v.ofLp i) = ∑ i : Fin T, v.ofLp i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq (v.ofLp i)).symm
    have hsum2 : (∑ i : Fin T, v.ofLp i * ((T : ℝ)⁻¹ * ∑ j : Fin T, v.ofLp j)) =
        (T : ℝ)⁻¹ * (∑ i : Fin T, v.ofLp i) ^ 2 := by
      rw [← Finset.sum_mul]
      ring
    rw [hsum1, hsum2]
  rw [hdot]
  have hnonneg : 0 ≤ (T : ℝ)⁻¹ * (∑ i : Fin T, v.ofLp i) ^ 2 := by positivity
  linarith

/-- Empirical temporal standard deviation `sd_T(z) = T^{-1/2} * ‖Pi_c z‖₂`. -/
noncomputable def temporalStd (T : ℕ) (z : EuclideanSpace ℝ (Fin T)) : ℝ :=
  (1 / √(T : ℝ)) * ‖(centeringProj T).toEuclideanLin z‖

/-- Definitional unfolding of `Papers.arxiv_2607_25664.temporalStd`. -/
theorem temporalStd_def (T : ℕ) (z : EuclideanSpace ℝ (Fin T)) :
    temporalStd T z = (1 / √(T : ℝ)) * ‖(centeringProj T).toEuclideanLin z‖ :=
  rfl

/-- Temporal standard deviation is nonnegative. -/
theorem temporalStd_nonneg (T : ℕ) (z : EuclideanSpace ℝ (Fin T)) :
    0 ≤ temporalStd T z := by
  rw [temporalStd_def]
  positivity

/-- Subadditivity of `temporalStd`: `sd_T(x + y) ≤ sd_T(x) + sd_T(y)`. -/
theorem temporalStd_add_le (T : ℕ) (x y : EuclideanSpace ℝ (Fin T)) :
    temporalStd T (x + y) ≤ temporalStd T x + temporalStd T y := by
  simp only [temporalStd_def, map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

/-- Negation invariance of `temporalStd`: `sd_T(-z) = sd_T(z)`. -/
@[simp]
theorem temporalStd_neg (T : ℕ) (z : EuclideanSpace ℝ (Fin T)) :
    temporalStd T (-z) = temporalStd T z := by
  simp [temporalStd_def]

/-- Triangle inequality for differences: `sd_T(x - y) ≤ sd_T(x) + sd_T(y)`. -/
theorem temporalStd_sub_le (T : ℕ) (x y : EuclideanSpace ℝ (Fin T)) :
    temporalStd T (x - y) ≤ temporalStd T x + temporalStd T y := by
  rw [sub_eq_add_neg]
  exact (temporalStd_add_le T x (-y)).trans_eq (by rw [temporalStd_neg])

/-- Euclidean norm bound `sd_T(z) ≤ ‖z‖₂ / √T` for `1 ≤ T`. -/
theorem temporalStd_le_norm_div_sqrt {T : ℕ} (hT : 1 ≤ T) (z : EuclideanSpace ℝ (Fin T)) :
    temporalStd T z ≤ ‖z‖ / √(T : ℝ) := by
  rw [temporalStd_def, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_centeringProj_mulVec_le hT z) (Real.sqrt_nonneg _)

/-- Empirical temporal variance `V(z) = sd_T(z)^2`. -/
noncomputable def temporalVar (T : ℕ) (z : EuclideanSpace ℝ (Fin T)) : ℝ :=
  temporalStd T z ^ 2

/-- Definitional unfolding of `Papers.arxiv_2607_25664.temporalVar`. -/
theorem temporalVar_def (T : ℕ) (z : EuclideanSpace ℝ (Fin T)) :
    temporalVar T z = temporalStd T z ^ 2 :=
  rfl

/-- Temporal variance is nonnegative. -/
theorem temporalVar_nonneg (T : ℕ) (z : EuclideanSpace ℝ (Fin T)) :
    0 ≤ temporalVar T z :=
  sq_nonneg _

/-- Temporal variance ratio `VR(z; b) = V(z) / V(b) - 1`. -/
noncomputable def varianceRatio (T : ℕ) (z b : EuclideanSpace ℝ (Fin T)) : ℝ :=
  temporalVar T z / temporalVar T b - 1

/-- Definitional unfolding of `Papers.arxiv_2607_25664.varianceRatio`. -/
theorem varianceRatio_def (T : ℕ) (z b : EuclideanSpace ℝ (Fin T)) :
    varianceRatio T z b = temporalVar T z / temporalVar T b - 1 :=
  rfl

/-- Deterministic temporal variance-ratio bound: whenever `1 ≤ T`, `0 ≤ E`,
`‖xBaseHat - xBaseStar‖₂ ≤ E`, and `0 < temporalVar T b`, we have
`√(1 + VR(xBaseHat; b)) ≤ sd_T(xBaseStar) / sd_T(b) + E / (√T * sd_T(b))`, and when
`sd_T(xBaseStar) / sd_T(b) ≤ 1` we obtain `VR(xBaseHat; b) ≤ 2 * E_T + E_T^2`. -/
theorem temporal_vr_bound {T : ℕ} (hT : 1 ≤ T)
    (xBaseHat xBaseStar b : EuclideanSpace ℝ (Fin T)) {E : ℝ} (hE : 0 ≤ E)
    (hErr : ‖xBaseHat - xBaseStar‖ ≤ E) (hb : 0 < temporalVar T b) :
    √(1 + varianceRatio T xBaseHat b) ≤
        temporalStd T xBaseStar / temporalStd T b + E / (√(T : ℝ) * temporalStd T b) ∧
      (temporalStd T xBaseStar / temporalStd T b ≤ 1 →
        varianceRatio T xBaseHat b ≤
          2 * (E / (√(T : ℝ) * temporalStd T b)) + (E / (√(T : ℝ) * temporalStd T b)) ^ 2) := by
  have hsd_b_pos : 0 < temporalStd T b := by
    rcases lt_or_ge 0 (temporalStd T b) with h | h
    · exact h
    · exfalso
      have h0 : temporalStd T b = 0 := le_antisymm h (temporalStd_nonneg T b)
      rw [temporalVar_def, h0, zero_pow two_ne_zero] at hb
      exact lt_irrefl 0 hb
  have hT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have h1vr : 1 + varianceRatio T xBaseHat b = (temporalStd T xBaseHat / temporalStd T b) ^ 2 := by
    rw [varianceRatio_def, temporalVar_def, temporalVar_def, add_sub_cancel, div_pow]
  have hsqrt_vr : √(1 + varianceRatio T xBaseHat b) = temporalStd T xBaseHat / temporalStd T b := by
    rw [h1vr, Real.sqrt_sq (div_nonneg (temporalStd_nonneg T xBaseHat) hsd_b_pos.le)]
  have hsd_hat_le : temporalStd T xBaseHat ≤ temporalStd T xBaseStar + E / √(T : ℝ) := by
    have h1 : temporalStd T xBaseHat ≤
        temporalStd T xBaseStar + temporalStd T (xBaseHat - xBaseStar) := by
      have hsum := temporalStd_add_le T xBaseStar (xBaseHat - xBaseStar)
      rwa [add_sub_cancel] at hsum
    have h2 : temporalStd T xBaseStar + temporalStd T (xBaseHat - xBaseStar) ≤
        temporalStd T xBaseStar + ‖xBaseHat - xBaseStar‖ / √(T : ℝ) :=
      add_le_add le_rfl (temporalStd_le_norm_div_sqrt hT (xBaseHat - xBaseStar))
    have h3 : temporalStd T xBaseStar + ‖xBaseHat - xBaseStar‖ / √(T : ℝ) ≤
        temporalStd T xBaseStar + E / √(T : ℝ) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hErr hT_pos.le)
    exact h1.trans (h2.trans h3)
  have hfirst : √(1 + varianceRatio T xBaseHat b) ≤
      temporalStd T xBaseStar / temporalStd T b + E / (√(T : ℝ) * temporalStd T b) := by
    rw [hsqrt_vr, ← div_div, ← add_div]
    exact div_le_div_of_nonneg_right hsd_hat_le hsd_b_pos.le
  refine ⟨hfirst, fun hr ↦ ?_⟩
  set ET : ℝ := E / (√(T : ℝ) * temporalStd T b)
  have hET_nonneg : 0 ≤ ET := div_nonneg hE (mul_nonneg hT_pos.le hsd_b_pos.le)
  have hsd_ratio_le : temporalStd T xBaseHat / temporalStd T b ≤ 1 + ET := by
    rw [← hsqrt_vr]
    exact hfirst.trans (add_le_add hr le_rfl)
  have h1ET_nn : 0 ≤ 1 + ET := add_nonneg zero_le_one hET_nonneg
  have hsq : (temporalStd T xBaseHat / temporalStd T b) ^ 2 ≤ (1 + ET) ^ 2 :=
    (sq_le_sq₀ (div_nonneg (temporalStd_nonneg T xBaseHat) hsd_b_pos.le) h1ET_nn).mpr
      hsd_ratio_le
  rw [← h1vr] at hsq
  have hexp : (1 + ET) ^ 2 = 1 + (2 * ET + ET ^ 2) := by ring
  rw [hexp] at hsq
  exact le_of_add_le_add_left hsq

/-- Probabilistic temporal variance-ratio bound on the high-probability event of
`twoStage_error_propagation`: with probability at least `1 - 3 / T` (for `1 ≤ T`), all recovery
and baseline error conclusions hold and, on any realization with `0 < temporalVar T (b ω)`, both
temporal variance-ratio bounds hold with `E` from `twoStage_error_propagation`. -/
theorem twoStage_temporal_vr_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K T m : ℕ} (hT : 1 ≤ T) (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phiHat phiStar : Fin K → ℕ → ℝ) (hf : ∀ m t, f m t ∈ Set.Icc (0 : ℝ) 1)
    (L : Matrix (Fin m) (Fin T) ℝ) (xBaseStar xSpecStar : EuclideanSpace ℝ (Fin T))
    (S : Finset (Fin T)) (lamSmooth lam1 sigma epsL gamma kappa : ℝ)
    (hA_hat : AssumptionA (contextModulatedOp n f phiHat)
      L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa)
    (ha5' : (4 / gamma) * (2 * sigma * √(Real.log (T : ℝ)) + √lamSmooth * epsL +
      √((K * (n + 1) : ℕ) : ℝ) *
        √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2) *
        √(S.card : ℝ) * ‖xSpecStar.ofLp‖) ≤ lam1)
    {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P) :
    1 - 3 / (T : ℝ) ≤ P.real {ω |
      (∃! xSpecHat, IsMinOn (profiledLassoObjective ((profileProjSqrt L
        hA_hat.smooth_pos.le).toEuclideanLin (xBaseStar + (contextModulatedOp n f
          phiStar).toEuclideanLin xSpecStar + sigma • xi ω))
        (profiledDesign (contextModulatedOp n f phiHat) L hA_hat.smooth_pos.le) lam1)
        Set.univ xSpecHat) ∧
      (∀ xSpecHat, IsMinOn (profiledLassoObjective ((profileProjSqrt L
          hA_hat.smooth_pos.le).toEuclideanLin (xBaseStar + (contextModulatedOp n f
            phiStar).toEuclideanLin xSpecStar + sigma • xi ω))
          (profiledDesign (contextModulatedOp n f phiHat) L hA_hat.smooth_pos.le) lam1)
          Set.univ xSpecHat →
        (∀ j : Fin T, j ∉ S → xSpecHat j = 0) ∧
        ‖restrictSupport S xSpecHat - restrictSupport S xSpecStar‖ ≤
          2 * lam1 * √(S.card : ℝ) / kappa ∧
        ((∀ j ∈ S, 2 * lam1 * √(S.card : ℝ) / kappa < |xSpecStar j|) →
          ∀ j : Fin T, Real.sign (xSpecHat j) = Real.sign (xSpecStar j))) ∧
      (∃! p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T), IsMinOn
        (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦ cdObjective
          (xBaseStar + (contextModulatedOp n f phiStar).toEuclideanLin xSpecStar +
            sigma • xi ω)
          (contextModulatedOp n f phiHat) L lamSmooth lam1 q.1 q.2)
        Set.univ p) ∧
      (∀ xBaseHat xSpecHat, IsMinOn (fun q : EuclideanSpace ℝ (Fin T) ×
          EuclideanSpace ℝ (Fin T) ↦ cdObjective (xBaseStar + (contextModulatedOp n f
            phiStar).toEuclideanLin xSpecStar + sigma • xi ω)
          (contextModulatedOp n f phiHat) L lamSmooth lam1 q.1 q.2)
          Set.univ (xBaseHat, xSpecHat) →
        ‖xBaseHat - xBaseStar‖ ≤ √lamSmooth * epsL +
          √((K * (n + 1) : ℕ) : ℝ) *
            √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2) *
            √(S.card : ℝ) * ‖xSpecStar.ofLp‖ +
          (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phiHat m k|) *
            (2 * lam1 * √(S.card : ℝ) / kappa) +
          sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ)))) ∧
      (∀ xBaseHat xSpecHat, IsMinOn (fun q : EuclideanSpace ℝ (Fin T) ×
          EuclideanSpace ℝ (Fin T) ↦ cdObjective (xBaseStar + (contextModulatedOp n f
            phiStar).toEuclideanLin xSpecStar + sigma • xi ω)
          (contextModulatedOp n f phiHat) L lamSmooth lam1 q.1 q.2)
          Set.univ (xBaseHat, xSpecHat) →
        0 < temporalVar T (xBaseStar + (contextModulatedOp n f phiStar).toEuclideanLin
          xSpecStar + sigma • xi ω) →
        √(1 + varianceRatio T xBaseHat (xBaseStar + (contextModulatedOp n f
            phiStar).toEuclideanLin xSpecStar + sigma • xi ω)) ≤
          temporalStd T xBaseStar / temporalStd T (xBaseStar + (contextModulatedOp n f
            phiStar).toEuclideanLin xSpecStar + sigma • xi ω) +
          (√lamSmooth * epsL +
            √((K * (n + 1) : ℕ) : ℝ) *
              √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2) *
              √(S.card : ℝ) * ‖xSpecStar.ofLp‖ +
            (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phiHat m k|) *
              (2 * lam1 * √(S.card : ℝ) / kappa) +
            sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ)))) /
          (√(T : ℝ) * temporalStd T (xBaseStar + (contextModulatedOp n f
            phiStar).toEuclideanLin xSpecStar + sigma • xi ω)) ∧
        (temporalStd T xBaseStar / temporalStd T (xBaseStar + (contextModulatedOp n f
            phiStar).toEuclideanLin xSpecStar + sigma • xi ω) ≤ 1 →
          varianceRatio T xBaseHat (xBaseStar + (contextModulatedOp n f
              phiStar).toEuclideanLin xSpecStar + sigma • xi ω) ≤
            2 * ((√lamSmooth * epsL +
              √((K * (n + 1) : ℕ) : ℝ) *
                √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2) *
                √(S.card : ℝ) * ‖xSpecStar.ofLp‖ +
              (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phiHat m k|) *
                (2 * lam1 * √(S.card : ℝ) / kappa) +
              sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ)))) /
            (√(T : ℝ) * temporalStd T (xBaseStar + (contextModulatedOp n f
              phiStar).toEuclideanLin xSpecStar + sigma • xi ω))) +
            ((√lamSmooth * epsL +
              √((K * (n + 1) : ℕ) : ℝ) *
                √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), (phiHat m k - phiStar m k) ^ 2) *
                √(S.card : ℝ) * ‖xSpecStar.ofLp‖ +
              (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phiHat m k|) *
                (2 * lam1 * √(S.card : ℝ) / kappa) +
              sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ)))) /
            (√(T : ℝ) * temporalStd T (xBaseStar + (contextModulatedOp n f
              phiStar).toEuclideanLin xSpecStar + sigma • xi ω))) ^ 2))} := by
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_stdGaussian hxi
  have hprob := twoStage_error_propagation n f phiHat phiStar hf L xBaseStar xSpecStar S
    lamSmooth lam1 sigma epsL gamma kappa hA_hat ha5' hxi
  refine hprob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2, fun xBaseHat xSpecHat hmin hb_pos ↦ ?_⟩
  have hErr := hω.2.2.2 xBaseHat xSpecHat hmin
  exact temporal_vr_bound hT xBaseHat xBaseStar
    (xBaseStar + (contextModulatedOp n f phiStar).toEuclideanLin xSpecStar + sigma • xi ω)
    ((norm_nonneg _).trans hErr) hErr hb_pos

end TemporalVarianceRatio

/-! ### Part C — Variational lower bound and intended-domain non-vacuity witness -/

section IntendedDomainWitness

/-- Variational lower bound for the profiling projection quadratic form: for `0 < lamSmooth`,
`⟪z, L v⟫² ≤ (‖Lᵀ z‖₂² + ‖z‖₂² / lamSmooth) * ‖P^{1/2} v‖₂²`. -/
theorem inner_sq_le_mul_norm_profileProjSqrt_sq {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 < lamSmooth) (v : EuclideanSpace ℝ (Fin T))
    (z : EuclideanSpace ℝ (Fin m)) :
    inner ℝ z (L.toEuclideanLin v) ^ 2 ≤
      (‖Lᵀ.toEuclideanLin z‖ ^ 2 + ‖z‖ ^ 2 / lamSmooth) *
        ‖(profileProjSqrt L hSmooth.le).toEuclideanLin v‖ ^ 2 := by
  let w : EuclideanSpace ℝ (Fin T) := (smootherMatrix L lamSmooth).toEuclideanLin v
  have hquad : ‖v - w‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin w‖ ^ 2 =
      ‖(profileProjSqrt L hSmooth.le).toEuclideanLin v‖ ^ 2 := by
    have hcd := cdObjective_eq_profiledLassoObjective_add v 0 L hSmooth.le 0 w 0
    simp only [cdObjective_def, cdSmoothPart_def, map_zero, add_zero, zero_mul,
      profiledLassoObjective_def, profiledDesign_def, sub_zero,
      sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, w] at hcd
    exact hcd
  have hadj : inner ℝ z (L.toEuclideanLin (v - w)) = inner ℝ (Lᵀ.toEuclideanLin z) (v - w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (L *ᵥ (v - w).ofLp) ⬝ᵥ z.ofLp = (v - w).ofLp ⬝ᵥ (Lᵀ *ᵥ z.ofLp)
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hinner_split : inner ℝ z (L.toEuclideanLin v) =
      inner ℝ (Lᵀ.toEuclideanLin z) (v - w) + inner ℝ z (L.toEuclideanLin w) := by
    rw [← hadj, ← inner_add_right, ← map_add, sub_add_cancel]
  have hcs1 : |inner ℝ (Lᵀ.toEuclideanLin z) (v - w)| ≤ ‖Lᵀ.toEuclideanLin z‖ * ‖v - w‖ :=
    abs_real_inner_le_norm _ _
  have hcs2 : |inner ℝ z (L.toEuclideanLin w)| ≤
      (‖z‖ / √lamSmooth) * (√lamSmooth * ‖L.toEuclideanLin w‖) := by
    have hsqrt_ne : √lamSmooth ≠ 0 := (Real.sqrt_pos.mpr hSmooth).ne'
    calc |inner ℝ z (L.toEuclideanLin w)|
        ≤ ‖z‖ * ‖L.toEuclideanLin w‖ := abs_real_inner_le_norm _ _
      _ = (‖z‖ / √lamSmooth) * (√lamSmooth * ‖L.toEuclideanLin w‖) := by
          field_simp [hsqrt_ne]
  have habs_le : |inner ℝ z (L.toEuclideanLin v)| ≤
      ‖Lᵀ.toEuclideanLin z‖ * ‖v - w‖ +
        (‖z‖ / √lamSmooth) * (√lamSmooth * ‖L.toEuclideanLin w‖) := by
    rw [hinner_split]
    exact (abs_add_le _ _).trans (add_le_add hcs1 hcs2)
  have hsq_le : inner ℝ z (L.toEuclideanLin v) ^ 2 ≤
      (‖Lᵀ.toEuclideanLin z‖ * ‖v - w‖ +
        (‖z‖ / √lamSmooth) * (√lamSmooth * ‖L.toEuclideanLin w‖)) ^ 2 := by
    rw [← sq_abs (inner ℝ z (L.toEuclideanLin v))]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs_le
  have h2d : (‖Lᵀ.toEuclideanLin z‖ * ‖v - w‖ +
      (‖z‖ / √lamSmooth) * (√lamSmooth * ‖L.toEuclideanLin w‖)) ^ 2 ≤
      (‖Lᵀ.toEuclideanLin z‖ ^ 2 + (‖z‖ / √lamSmooth) ^ 2) *
        (‖v - w‖ ^ 2 + (√lamSmooth * ‖L.toEuclideanLin w‖) ^ 2) := by
    nlinarith [sq_nonneg (‖Lᵀ.toEuclideanLin z‖ * (√lamSmooth * ‖L.toEuclideanLin w‖) -
      (‖z‖ / √lamSmooth) * ‖v - w‖)]
  have h1_eq : ‖Lᵀ.toEuclideanLin z‖ ^ 2 + (‖z‖ / √lamSmooth) ^ 2 =
      ‖Lᵀ.toEuclideanLin z‖ ^ 2 + ‖z‖ ^ 2 / lamSmooth := by
    rw [div_pow, Real.sq_sqrt hSmooth.le]
  have h2_eq : ‖v - w‖ ^ 2 + (√lamSmooth * ‖L.toEuclideanLin w‖) ^ 2 =
      ‖(profileProjSqrt L hSmooth.le).toEuclideanLin v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hSmooth.le]
    exact hquad
  exact hsq_le.trans (h2d.trans_eq (by rw [h1_eq, h2_eq]))

/-- Joint non-vacuity witness on a non-degenerate intended-domain configuration (`T = 4`, `K = 1`,
`n = 1`, second-difference smoother `secondDiffMatrix 4`, strictly distinct 2-lag carryover kernels,
non-constant affine baseline, sparse shock `500` on `S = {0}`, standard Gaussian law, and strictly
positive temporal variance with `r^* ≤ 1`). -/
theorem exists_intended_domain_cd_witness :
    ∃ (f : Fin 1 → Fin 4 → ℝ) (phiHat phiStar : Fin 1 → ℕ → ℝ)
      (xBaseStar xSpecStar : EuclideanSpace ℝ (Fin 4)) (S : Finset (Fin 4))
      (lamSmooth lam1 sigma epsL gamma kappa : ℝ),
      (phiHat ≠ phiStar ∧ (∀ m t, f m t ∈ Set.Icc (0 : ℝ) 1)) ∧
      AssumptionA (contextModulatedOp 1 f phiHat) (secondDiffMatrix 4)
        xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa ∧
      (4 / gamma) * (2 * sigma * √(Real.log (4 : ℝ)) + √lamSmooth * epsL +
        √((1 * (1 + 1) : ℕ) : ℝ) *
          √(∑ m : Fin 1, ∑ k ∈ Finset.range (1 + 1), (phiHat m k - phiStar m k) ^ 2) *
          √(S.card : ℝ) * ‖xSpecStar.ofLp‖) ≤ lam1 ∧
      (∀ j ∈ S, 2 * lam1 * √(S.card : ℝ) / kappa < |xSpecStar j|) ∧
      (HasLaw (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
        (stdGaussian (EuclideanSpace ℝ (Fin 4))) (stdGaussian (EuclideanSpace ℝ (Fin 4))) ∧
        0 < 1 - 3 / (4 : ℝ)) ∧
      (0 < temporalVar 4
          (xBaseStar + (contextModulatedOp 1 f phiStar).toEuclideanLin xSpecStar) ∧
        temporalStd 4 xBaseStar /
          temporalStd 4
            (xBaseStar + (contextModulatedOp 1 f phiStar).toEuclideanLin xSpecStar) ≤ 1) := by
  let f : Fin 1 → Fin 4 → ℝ := fun _ t ↦ if t = 0 then 1 else 0
  let phiStar : Fin 1 → ℕ → ℝ := fun _ k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 / 8 else 0
  let phiHat : Fin 1 → ℕ → ℝ :=
    fun _ k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 / 8 + 1 / 16384 else 0
  let xBaseStar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun t : Fin 4 ↦ (t : ℝ)
  let xSpecStar : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) (500 : ℝ)
  let S : Finset (Fin 4) := {0}
  let lamSmooth : ℝ := 1
  let lam1 : ℝ := 1 / 2
  let sigma : ℝ := 1 / 100
  let epsL : ℝ := 0
  let gamma : ℝ := 1
  let kappa : ℝ := 1 / 448
  let L : Matrix (Fin 2) (Fin 4) ℝ := secondDiffMatrix 4
  let A_hat : Matrix (Fin 4) (Fin 4) ℝ := contextModulatedOp 1 f phiHat
  let A_star : Matrix (Fin 4) (Fin 4) ℝ := contextModulatedOp 1 f phiStar
  have hSmooth : 0 < lamSmooth := zero_lt_one
  have hGamma : gamma ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hphi_ne : phiHat ≠ phiStar := by
    intro heq
    have hval := congrFun (congrFun heq 0) 1
    dsimp [phiHat, phiStar] at hval
    norm_num at hval
  have hf_mem : ∀ m t, f m t ∈ Set.Icc (0 : ℝ) 1 := by
    intro m t
    dsimp [f]
    split_ifs <;> norm_num
  have hSupp : ∀ j : Fin 4, j ∉ S → xSpecStar j = 0 := by
    intro j hj
    have hj0 : j ≠ 0 := by simpa [S] using hj
    simp [xSpecStar, hj0]
  have hA1 : ‖L.toEuclideanLin xBaseStar‖ ≤ epsL := by
    have hLx : L.toEuclideanLin xBaseStar = 0 := by
      ext i
      have haff := congrFun (secondDiffMatrix_mulVec_affine 4 0 1) i
      simpa [L, xBaseStar] using haff
    rw [hLx, norm_zero]
  have hcol_hat0 : designColumn A_hat 0 =
      WithLp.toLp 2 ![1 / 2, 1 / 8 + 1 / 16384, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [designColumn_apply, A_hat, contextModulatedOp_apply, f, phiHat]
  have hcol_hat_ne : ∀ j : Fin 4, j ≠ 0 → designColumn A_hat j = 0 := by
    intro j hj
    ext i
    simp [designColumn_apply, A_hat, contextModulatedOp_apply, f, hj]
  have hA2 : ∀ j : Fin 4, ‖designColumn (profiledDesign A_hat L hSmooth.le) j‖ ≤ 1 := by
    refine colNorm_profiledDesign_le A_hat L hSmooth.le fun j ↦ ?_
    by_cases hj : j = 0
    · subst hj
      refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
      rw [hcol_hat0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      norm_num
    · rw [hcol_hat_ne j hj, norm_zero]
      exact zero_le_one
  let M_hat : Matrix (Fin 4) (Fin 4) ℝ := profiledDesign A_hat L hSmooth.le
  have hM_col : ∀ j : Fin 4, designColumn M_hat j =
      (profileProjSqrt L hSmooth.le).toEuclideanLin (designColumn A_hat j) := by
    intro j
    ext i
    simp [M_hat, profiledDesign_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hM_col_ne : ∀ j : Fin 4, j ≠ 0 → designColumn M_hat j = 0 := by
    intro j hj
    rw [hM_col j, hcol_hat_ne j hj, map_zero]
  let M_S : Matrix (Fin 4) S ℝ := supportSubmatrix M_hat S
  have hA3 : ∀ j : Fin 4, j ∉ S →
      ∑ i : S, |((M_Sᵀ * M_S)⁻¹ *ᵥ (M_Sᵀ *ᵥ (designColumn M_hat j).ofLp)) i| ≤ 1 - gamma := by
    intro j hj
    have hj0 : j ≠ 0 := by simpa [S] using hj
    have hzero : M_Sᵀ *ᵥ (designColumn M_hat j).ofLp = 0 := by
      ext i
      simp [M_S, Matrix.mulVec, dotProduct, hM_col_ne j hj0]
    rw [hzero, Matrix.mulVec_zero]
    simp [gamma]
  have hA4 : ∀ u : S → ℝ, kappa * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((M_Sᵀ * M_S) *ᵥ u) := by
    intro u
    let i0 : S := ⟨0, Finset.mem_singleton_self 0⟩
    have hS_uniq : ∀ i : S, i = i0 := fun i ↦ Subtype.ext (Finset.mem_singleton.mp i.2)
    have hsum_S : ∀ g : S → ℝ, (∑ i : S, g i) = g i0 := fun g ↦ Finset.sum_eq_single i0
      (fun i _ hi ↦ False.elim (hi (hS_uniq i))) (fun hi ↦ False.elim (hi (Finset.mem_univ i0)))
    have hGram_entry : (M_Sᵀ * M_S) i0 i0 = ‖designColumn M_hat 0‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [M_S, i0, Matrix.mul_apply, sq]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hLz : ‖Lᵀ.toEuclideanLin z‖ ^ 2 = 6 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      have h0 : (Lᵀ.toEuclideanLin z) 0 = 1 := by
        simp [L, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, secondDiffMatrix_apply]
      have h1 : (Lᵀ.toEuclideanLin z) 1 = -2 := by
        simp [L, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, secondDiffMatrix_apply]
      have h2 : (Lᵀ.toEuclideanLin z) 2 = 1 := by
        simp [L, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, secondDiffMatrix_apply]
      have h3 : (Lᵀ.toEuclideanLin z) 3 = 0 := by
        simp [L, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, secondDiffMatrix_apply]
      rw [h0, h1, h2, h3]
      norm_num
    have hz_norm : ‖z‖ ^ 2 / lamSmooth = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [z, lamSmooth]
    have hinner_val : inner ℝ z (L.toEuclideanLin (designColumn A_hat 0)) = 1 / 4 - 1 / 8192 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simp only [dotProduct, Fin.sum_univ_two]
      have hL0 : (L.toEuclideanLin (designColumn A_hat 0)) 0 = 1 / 4 - 1 / 8192 := by
        change (secondDiffMatrix 4 *ᵥ (designColumn A_hat 0).ofLp) ⟨0, by omega⟩ = _
        rw [secondDiffMatrix_mulVec_apply, hcol_hat0]
        norm_num
      have hL1 : (L.toEuclideanLin (designColumn A_hat 0)) 1 = 1 / 8 + 1 / 16384 := by
        change (secondDiffMatrix 4 *ᵥ (designColumn A_hat 0).ofLp) ⟨1, by omega⟩ = _
        rw [secondDiffMatrix_mulVec_apply, hcol_hat0]
        norm_num
      change z 0 * (L.toEuclideanLin (designColumn A_hat 0)) 0 +
          z 1 * (L.toEuclideanLin (designColumn A_hat 0)) 1 = _
      rw [hL0, hL1]
      simp [z]
    have hvar := inner_sq_le_mul_norm_profileProjSqrt_sq L hSmooth (designColumn A_hat 0) z
    rw [hLz, hz_norm, hinner_val, ← hM_col 0] at hvar
    have hkappa_le : kappa ≤ ‖designColumn M_hat 0‖ ^ 2 := by
      dsimp [kappa]
      linarith
    have hu_sq : u ⬝ᵥ u = u i0 * u i0 := hsum_S fun i ↦ u i * u i
    have hquad_eq : u ⬝ᵥ ((M_Sᵀ * M_S) *ᵥ u) = ‖designColumn M_hat 0‖ ^ 2 * (u i0 * u i0) := by
      change ∑ a : S, u a * ∑ b : S, (M_Sᵀ * M_S) a b * u b = _
      rw [hsum_S fun a ↦ u a * ∑ b : S, (M_Sᵀ * M_S) a b * u b,
        hsum_S fun b ↦ (M_Sᵀ * M_S) i0 b * u b, hGram_entry]
      ring
    rw [hu_sq, hquad_eq]
    exact mul_le_mul_of_nonneg_right hkappa_le (mul_self_nonneg (u i0))
  have hphi_diff_sum :
      (∑ m : Fin 1, ∑ k ∈ Finset.range (1 + 1), (phiHat m k - phiStar m k) ^ 2) =
        (1 / 16384 : ℝ) ^ 2 := by
    rw [Fin.sum_univ_one, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [phiHat, phiStar]
    norm_num
  have hsqrt_phi :
      √(∑ m : Fin 1, ∑ k ∈ Finset.range (1 + 1), (phiHat m k - phiStar m k) ^ 2) = 1 / 16384 := by
    rw [hphi_diff_sum, Real.sqrt_sq (by norm_num)]
  have hxSpec_linf : ‖xSpecStar.ofLp‖ = 500 := by
    have hle : ‖xSpecStar.ofLp‖ ≤ 500 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> simp [xSpecStar]
    have hge : (500 : ℝ) ≤ ‖xSpecStar.ofLp‖ := by
      have h0 := norm_le_pi_norm xSpecStar.ofLp 0
      simpa [xSpecStar] using h0
    exact le_antisymm hle hge
  have hsqrt2_le : √(2 : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlog4_le : √(Real.log (4 : ℝ)) ≤ 2 :=
    Real.sqrt_le_iff.mpr
      ⟨by norm_num, by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]⟩
  have hcard : √(S.card : ℝ) = 1 := by simp [S]
  have htwo : ((1 * (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
  have ha5' : (4 / gamma) * (2 * sigma * √(Real.log (4 : ℝ)) + √lamSmooth * epsL +
      √((1 * (1 + 1) : ℕ) : ℝ) *
        √(∑ m : Fin 1, ∑ k ∈ Finset.range (1 + 1), (phiHat m k - phiStar m k) ^ 2) *
        √(S.card : ℝ) * ‖xSpecStar.ofLp‖) ≤ lam1 := by
    rw [hsqrt_phi, hxSpec_linf, hcard, htwo]
    dsimp [gamma, sigma, lamSmooth, epsL, lam1]
    rw [Real.sqrt_one]
    nlinarith
  have ha5 : (4 / gamma) * (2 * sigma * √(Real.log (4 : ℝ)) + √lamSmooth * epsL) ≤ lam1 := by
    have hnonneg : 0 ≤ √((1 * (1 + 1) : ℕ) : ℝ) *
        √(∑ m : Fin 1, ∑ k ∈ Finset.range (1 + 1), (phiHat m k - phiStar m k) ^ 2) *
        √(S.card : ℝ) * ‖xSpecStar.ofLp‖ := by positivity
    nlinarith [show 0 < 4 / gamma by dsimp [gamma]; norm_num]
  have hAssump : AssumptionA A_hat L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa :=
    AssumptionA.of_quadForm A_hat L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa
      hSmooth (by dsimp [lam1]; norm_num) (by dsimp [sigma]; norm_num) hGamma
      (by dsimp [kappa]; norm_num) hSupp hA1 hA2 hA3 hA4 ha5
  have hbeta : ∀ j ∈ S, 2 * lam1 * √(S.card : ℝ) / kappa < |xSpecStar j| := by
    intro j hj
    rcases Finset.mem_singleton.mp hj with rfl
    rw [hcard]
    have hval : |xSpecStar 0| = 500 := by simp [xSpecStar]
    rw [hval]
    dsimp [lam1, kappa]
    norm_num
  have hLaw : HasLaw (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (stdGaussian (EuclideanSpace ℝ (Fin 4))) (stdGaussian (EuclideanSpace ℝ (Fin 4))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hprob_pos : (0 : ℝ) < 1 - 3 / (4 : ℝ) := by norm_num
  let b0 : EuclideanSpace ℝ (Fin 4) := xBaseStar + A_star.toEuclideanLin xSpecStar
  have hb0_eq : b0 = WithLp.toLp 2 ![250, 127 / 2, 2, 3] := by
    ext i
    fin_cases i <;>
      simp [b0, xBaseStar, A_star, contextModulatedOp_apply, f, phiStar, xSpecStar,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hcp_base : (centeringProj 4).toEuclideanLin xBaseStar =
      WithLp.toLp 2 ![-3 / 2, -1 / 2, 1 / 2, 3 / 2] := by
    ext i
    fin_cases i <;>
      simp [xBaseStar, Matrix.mulVec, dotProduct, centeringProj_apply, Fin.sum_univ_four] <;>
      norm_num
  have hcp_b0 : (centeringProj 4).toEuclideanLin b0 =
      WithLp.toLp 2 ![1363 / 8, -129 / 8, -621 / 8, -613 / 8] := by
    ext i
    rw [hb0_eq]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, centeringProj_apply, Fin.sum_univ_four] <;> norm_num
  have hvar_base : temporalVar 4 xBaseStar = 5 / 4 := by
    rw [temporalVar_def, temporalStd_def, hcp_base, mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    norm_num
  have hvar_b0 : temporalVar 4 b0 = 658955 / 64 := by
    rw [temporalVar_def, temporalStd_def, hcp_b0, mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    norm_num
  have hb0_var_pos : 0 < temporalVar 4 b0 := by
    rw [hvar_b0]
    norm_num
  have hr_le : temporalStd 4 xBaseStar / temporalStd 4 b0 ≤ 1 := by
    have hsd_b0_pos : 0 < temporalStd 4 b0 := by
      by_contra! hle
      have : temporalVar 4 b0 ≤ 0 := by rw [temporalVar_def]; nlinarith [temporalStd_nonneg 4 b0]
      linarith
    refine (div_le_one hsd_b0_pos).mpr ?_
    refine (sq_le_sq₀ (temporalStd_nonneg 4 xBaseStar) hsd_b0_pos.le).mp ?_
    rw [← temporalVar_def, ← temporalVar_def, hvar_base, hvar_b0]
    norm_num
  exact ⟨f, phiHat, phiStar, xBaseStar, xSpecStar, S, lamSmooth, lam1, sigma, epsL, gamma, kappa,
    ⟨hphi_ne, hf_mem⟩, hAssump, ha5', hbeta, ⟨hLaw, hprob_pos⟩, ⟨hb0_var_pos, hr_le⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2607_25664

end
