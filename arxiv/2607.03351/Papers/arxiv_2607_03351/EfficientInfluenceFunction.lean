module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_03351.Basic
public import Papers.arxiv_2607_03351.SemiparametricPaths
public import Papers.arxiv_2607_03351.TiltedPaths

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Efficient Influence Function of the AutoDML Functional

This module formalizes Theorem 1 of Appendix B of *Outcome-adapted Automatic
Debiased Machine Learning* (`arXiv:2607.03351v1`), proving that the doubly robust AutoDML
estimating function $\varphi_P(X,Y) = M(\gamma_P)(X) + \alpha_P(X)(Y - \gamma_P(X)) - \psi(P)$ is
the efficient influence function for the AutoDML functional along linearly tilted DQM paths in
$L^2(P)$.

## Main declarations

- `Papers.arxiv_2607_03351.autoDMLFunctionalTotal`: totalized wrapper for `autoDMLFunctional`
  agreeing with `autoDMLFunctional M Q` on every finite measure `Q`.
- `Papers.arxiv_2607_03351.memLp_autoDMLEstimatingFn`,
  `Papers.arxiv_2607_03351.autoDMLEstimatingFnLp`,
  `Papers.arxiv_2607_03351.autoDMLEstimatingFnLp_mem_zeroMeanL2`: canonical `Lp ℝ 2 P`
  representative of $\varphi_P$ and its zero-mean property.
- `Papers.arxiv_2607_03351.tiltedPathCollection`,
  `Papers.arxiv_2607_03351.pathTangentSet_tiltedPathCollection_of_boundedTiltModel_subset`,
  `Papers.arxiv_2607_03351.pathTangentSet_tiltedPathCollection`: the collection of bounded
  linearly tilted paths and its tangent set `boundedZeroMeanScores P`.
- `Papers.arxiv_2607_03351.tendsto_autoDMLFunctional_tiltedPath`,
  `Papers.arxiv_2607_03351.hasDerivAt_autoDMLFunctional_tiltedPath`: pathwise derivative of the
  AutoDML functional along linearly tilted paths.
- `Papers.arxiv_2607_03351.thm_eif_of_boundedTiltModel_subset`,
  `Papers.arxiv_2607_03351.thm_eif`: Theorem 1 of Appendix B.

## Source correspondence

- `\label{thm-eif}`: `autoDMLEstimatingFnLp`, `tiltedPathCollection`,
  `pathTangentSet_tiltedPathCollection`, `tendsto_autoDMLFunctional_tiltedPath`,
  `hasDerivAt_autoDMLFunctional_tiltedPath`, `thm_eif_of_boundedTiltModel_subset`, `thm_eif`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_03351

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace

section EfficientInfluenceFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Totalized version of `autoDMLFunctional` returning `0` on infinite measures so that
`Measure (𝒳 × ℝ) → ℝ` pathwise-differentiability predicates apply without extra hypotheses. -/
@[expose] def autoDMLFunctionalTotal (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (Q : Measure (𝒳 × ℝ)) : ℝ := by
  classical exact if h : IsFiniteMeasure Q then @autoDMLFunctional _ _ M Q h else 0

theorem autoDMLFunctionalTotal_def (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (Q : Measure (𝒳 × ℝ)) :
    autoDMLFunctionalTotal M Q =
      by classical exact if h : IsFiniteMeasure Q then @autoDMLFunctional _ _ M Q h else 0 := rfl

@[simp]
theorem autoDMLFunctionalTotal_eq (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (Q : Measure (𝒳 × ℝ))
    [hQ : IsFiniteMeasure Q] :
    autoDMLFunctionalTotal M Q = autoDMLFunctional M Q := by
  classical rw [autoDMLFunctionalTotal_def, dite_eq_left hQ]

private lemma memLp_comp_fst {P : Measure (𝒳 × ℝ)} {f : 𝒳 → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (marginalX P)) :
    MemLp (fun p : 𝒳 × ℝ ↦ f p.1) 2 P := by
  have hasm : AEStronglyMeasurable f (P.map Prod.fst) := hfm.aestronglyMeasurable
  exact (memLp_map_measure_iff hasm measurable_fst.aemeasurable).mp (by rwa [← marginalX_def])

private lemma integrable_M_comp_fst {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} [IsFiniteMeasure P]
    (hP_cal : P ∈ calP) {ν : 𝒳 → ℝ} (hνm : Measurable ν) (hν : MemLp ν 2 (marginalX P)) :
    Integrable (fun p : 𝒳 × ℝ ↦ M ν p.1) P :=
  (memLp_comp_fst (hM.measurable_map _ hνm) (hM.memLp_apply hP_cal hνm hν)).integrable one_le_two

private lemma memLp_mul_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f s : Ω → ℝ} (hf : MemLp f 2 P) (hsm : Measurable s) {B : ℝ}
    (hs_bdd : ∀ x, |s x| ≤ B) : MemLp (fun x ↦ f x * s x) 2 P :=
  hf.of_le_mul (hf.aestronglyMeasurable.mul hsm.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hs_bdd x) (abs_nonneg _))

private lemma eventually_abs_mul_le_half {B : ℝ} (hB0 : 0 ≤ B) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| * B ≤ 1 / 2 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (scoreRadius_pos B)] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  exact abs_mul_le_half_of_lt_scoreRadius hB0 hε

/-- Square-integrability of the AutoDML estimating function
$\varphi_P(x, y) = M(\gamma_P)(x) + \alpha_P(x)(y - \gamma_P(x)) - \psi(P)$ when
$\alpha_P(X)(Y - \gamma_P(X)) \in L^2(P)$. -/
theorem memLp_autoDMLEstimatingFn {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_cal : P ∈ calP) (hP : P ∈ l2OutcomeModel 𝒳)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1)) 2 P) :
    MemLp (estimatingFn M (regressionFn P) (rieszRep M hP_cal inferInstance)
      (autoDMLFunctional M P)) 2 P := by
  have hMγ : MemLp (fun p : 𝒳 × ℝ ↦ M (regressionFn P) p.1) 2 P :=
    memLp_comp_fst (hM.measurable_map _ (measurable_regressionFn P))
      (hM.memLp_apply hP_cal (measurable_regressionFn P) (memLp_regressionFn hP.2))
  have heq : estimatingFn M (regressionFn P) (rieszRep M hP_cal inferInstance)
        (autoDMLFunctional M P) =
      fun p ↦ M (regressionFn P) p.1 +
        rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1) -
        autoDMLFunctional M P := by
    ext p; exact estimatingFn_apply _ _ _ _ _ _
  rw [heq]
  exact (hMγ.add hprod).sub (memLp_const _)

/-- Canonical `Lp ℝ 2 P` element of the AutoDML efficient influence function $\varphi_P$. -/
@[expose] def autoDMLEstimatingFnLp {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_cal : P ∈ calP) (hP : P ∈ l2OutcomeModel 𝒳)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1)) 2 P) : Lp ℝ 2 P :=
  (memLp_autoDMLEstimatingFn M hP_cal hP hprod).toLp
    (estimatingFn M (regressionFn P) (rieszRep M hP_cal inferInstance) (autoDMLFunctional M P))

theorem autoDMLEstimatingFnLp_ae_eq {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_cal : P ∈ calP) (hP : P ∈ l2OutcomeModel 𝒳)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1)) 2 P) :
    (autoDMLEstimatingFnLp M hP_cal hP hprod : 𝒳 × ℝ → ℝ) =ᵐ[P]
      estimatingFn M (regressionFn P) (rieszRep M hP_cal inferInstance)
        (autoDMLFunctional M P) :=
  (memLp_autoDMLEstimatingFn M hP_cal hP hprod).coeFn_toLp

theorem autoDMLEstimatingFnLp_mem_zeroMeanL2 {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hP_cal : P ∈ calP) (hP : P ∈ l2OutcomeModel 𝒳)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1)) 2 P) :
    autoDMLEstimatingFnLp M hP_cal hP hprod ∈ zeroMeanL2 P := by
  rw [mem_zeroMeanL2_iff, integral_congr_ae (autoDMLEstimatingFnLp_ae_eq M hP_cal hP hprod)]
  exact doubleRobustness M hP_cal hP.2 (measurable_regressionFn P) (memLp_regressionFn hP.2)
    (measurable_rieszRep M hP_cal inferInstance) (memLp_rieszRep M hP_cal inferInstance)
    (Or.inl EventuallyEq.rfl)

/-- Collection of linearly tilted DQM paths generated by `boundedZeroMeanScores P`. -/
@[expose] def tiltedPathCollection (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] :
    Set (ℝ → Measure (𝒳 × ℝ)) :=
  (fun s ↦ tiltedPath P (boundedScoreRep P s)) '' boundedZeroMeanScores P

theorem tiltedPathCollection_def (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] :
    tiltedPathCollection P =
      (fun s ↦ tiltedPath P (boundedScoreRep P s)) '' boundedZeroMeanScores P := rfl

/-- The tangent set of `tiltedPathCollection P` inside any model `calP` containing
`boundedTiltModel P` equals `boundedZeroMeanScores P`. -/
theorem pathTangentSet_tiltedPathCollection_of_boundedTiltModel_subset
    {calP : Set (Measure (𝒳 × ℝ))} {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hcalP : boundedTiltModel P ⊆ calP) :
    pathTangentSet calP (tiltedPathCollection P) P = boundedZeroMeanScores P := by
  ext s
  rw [mem_pathTangentSet_iff]
  constructor
  · rintro ⟨P_path, ⟨s₀, hs₀, rfl⟩, hdqm⟩
    have hs₀_dqm :=
      (tiltedPath_hasModelDQMScoreAt_boundedTiltModel (measurable_boundedScoreRep P s₀)
        ENNReal.toReal_nonneg (abs_boundedScoreRep_le P s₀)
        (integral_boundedScoreRep_eq_zero hs₀) (memLp_boundedScoreRep hs₀.2)).mono hcalP
    rw [toLp_boundedScoreRep hs₀.2] at hs₀_dqm
    have heq := (hasModelDQMScoreAt_iff.mp hdqm).2.unique (hasModelDQMScoreAt_iff.mp hs₀_dqm).2
    rwa [heq]
  · intro hs
    refine ⟨tiltedPath P (boundedScoreRep P s), ⟨s, hs, rfl⟩, ?_⟩
    have hdqm :=
      (tiltedPath_hasModelDQMScoreAt_boundedTiltModel (measurable_boundedScoreRep P s)
        ENNReal.toReal_nonneg (abs_boundedScoreRep_le P s)
        (integral_boundedScoreRep_eq_zero hs) (memLp_boundedScoreRep hs.2)).mono hcalP
    rwa [toLp_boundedScoreRep hs.2] at hdqm

/-- The tangent set of `tiltedPathCollection P` inside `calP` with `l2OutcomeModel 𝒳 ⊆ calP`
equals `boundedZeroMeanScores P`. -/
theorem pathTangentSet_tiltedPathCollection {calP : Set (Measure (𝒳 × ℝ))}
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP : P ∈ l2OutcomeModel 𝒳)
    (hcalP : l2OutcomeModel 𝒳 ⊆ calP) :
    pathTangentSet calP (tiltedPathCollection P) P = boundedZeroMeanScores P :=
  pathTangentSet_tiltedPathCollection_of_boundedTiltModel_subset
    ((boundedTiltModel_subset_l2OutcomeModel hP).trans hcalP)

private def regressionFnTotal (Q : Measure (𝒳 × ℝ)) (x : 𝒳) : ℝ := by
  classical exact if h : IsFiniteMeasure Q then @regressionFn _ _ Q h x else 0

private lemma regressionFnTotal_eq (Q : Measure (𝒳 × ℝ)) [hQ : IsFiniteMeasure Q] :
    regressionFnTotal Q = regressionFn Q := by
  classical ext x; exact dite_eq_left hQ

private lemma tilted_regression_diff_ae_eq {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP : P ∈ l2OutcomeModel 𝒳) {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B ε : ℝ}
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) (hεB : |ε| * B ≤ 1 / 2) :
    (fun p : 𝒳 × ℝ ↦
        @regressionFn _ _ (tiltedPath P s ε)
          (isFiniteMeasure_tiltedPath hsm hs_bdd hs_mean hεB) p.1 - regressionFn P p.1) =ᵐ[P]
      fun p ↦ ε * P[fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] p /
        P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by
  have hprob_ε := isProbabilityMeasure_tiltedPath hsm hs_bdd hs_mean hεB
  have hw_meas : Measurable (fun p : 𝒳 × ℝ ↦ 1 + ε * s p) :=
    measurable_const.add (measurable_const.mul hsm)
  have hw_bd : ∀ᵐ p ∂P, ‖1 + ε * s p‖ ≤ (2 : ℝ) := ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg (by linarith [(tiltedPath_density_bounds hs_bdd hεB p).1])]
    exact (tiltedPath_density_bounds hs_bdd hεB p).2
  have hγ_int : Integrable (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) P :=
    integrable_regressionFn_comp_fst hP
  have hγ_sm :
      StronglyMeasurable[‹MeasurableSpace 𝒳›.comap Prod.fst]
        (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) :=
    (measurable_regressionFn P).stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
  have hγw_int : Integrable (fun p : 𝒳 × ℝ ↦ regressionFn P p.1 * (1 + ε * s p)) P :=
    hγ_int.mul_bdd hw_meas.aestronglyMeasurable hw_bd
  have hYw_int : Integrable (fun p : 𝒳 × ℝ ↦ p.2 * (1 + ε * s p)) P :=
    (hP.2.integrable one_le_two).mul_bdd hw_meas.aestronglyMeasurable hw_bd
  have hw_int : Integrable (fun p : 𝒳 × ℝ ↦ 1 + ε * s p) P :=
    Integrable.of_bound hw_meas.aestronglyMeasurable 2 hw_bd
  have hres_int : Integrable (fun p : 𝒳 × ℝ ↦ p.2 - regressionFn P p.1) P :=
    (hP.2.integrable one_le_two).sub hγ_int
  have hress_int : Integrable (fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) * s p) P :=
    hres_int.mul_bdd hsm.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)
  have hpull_γ :
      P[fun p : 𝒳 × ℝ ↦ regressionFn P p.1 * (1 + ε * s p) |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
        fun p ↦ regressionFn P p.1 *
          P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p :=
    condExp_mul_of_stronglyMeasurable_left hγ_sm hγw_int hw_int
  have hsub_eq :
      (fun p : 𝒳 × ℝ ↦ p.2 * (1 + ε * s p) - regressionFn P p.1 * (1 + ε * s p)) =
        (fun p ↦ p.2 - regressionFn P p.1) +
          ε • (fun p ↦ (p.2 - regressionFn P p.1) * s p) := by
    ext p; simp [Pi.smul_apply, smul_eq_mul]; ring
  have hce_diff :
      P[fun p : 𝒳 × ℝ ↦ p.2 * (1 + ε * s p) - regressionFn P p.1 * (1 + ε * s p) |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
        fun p ↦ ε * P[fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by
    rw [hsub_eq]
    filter_upwards [condExp_add hres_int (hress_int.smul ε) (‹MeasurableSpace 𝒳›.comap Prod.fst),
      condExp_snd_sub_regressionFn_ae_zero hP,
      condExp_smul ε (fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) * s p)
        (‹MeasurableSpace 𝒳›.comap Prod.fst)] with p ha hz hs
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at ha hz hs ⊢
    rw [ha, hz, zero_add, hs]
  filter_upwards [(condExp_snd_tiltedPath_ae_eq hP hsm hs_bdd hs_mean hεB).2,
    condExp_tiltedDensity_ge_half hsm hs_bdd hεB, hpull_γ,
    condExp_sub hYw_int hγw_int (‹MeasurableSpace 𝒳›.comap Prod.fst), hce_diff]
    with p hp hge hpg hsub hdiff
  have hpos :
      0 < P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by linarith
  have hsub' :
      P[fun q : 𝒳 × ℝ ↦ q.2 * (1 + ε * s q) | ‹MeasurableSpace 𝒳›.comap Prod.fst] p -
        regressionFn P p.1 *
          P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p =
      ε * P[fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q |
        ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by
    have hsubp :
        P[fun q : 𝒳 × ℝ ↦ q.2 * (1 + ε * s q) - regressionFn P q.1 * (1 + ε * s q) |
            ‹MeasurableSpace 𝒳›.comap Prod.fst] p =
          P[fun q : 𝒳 × ℝ ↦ q.2 * (1 + ε * s q) | ‹MeasurableSpace 𝒳›.comap Prod.fst] p -
            P[fun q : 𝒳 × ℝ ↦ regressionFn P q.1 * (1 + ε * s q) |
              ‹MeasurableSpace 𝒳›.comap Prod.fst] p := hsub
    rw [← hpg, ← hsubp]
    exact hdiff
  rw [hp]
  field_simp [hpos.ne']
  linarith [hsub']

private lemma tilted_deriv1_tendsto {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_cal : P ∈ calP) (hP : P ∈ l2OutcomeModel 𝒳)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1)) 2 P)
    {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B : ℝ} (hB0 : 0 ≤ B)
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ * (∫ p : 𝒳 × ℝ, M (regressionFnTotal (tiltedPath P s ε)) p.1 ∂P -
          ∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ∂P))
      (𝓝[≠] 0)
      (𝓝 (∫ p : 𝒳 × ℝ,
        rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1) * s p ∂P)) := by
  let N : 𝒳 × ℝ → ℝ :=
    P[fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst]
  let S_bar : 𝒳 × ℝ → ℝ := P[s | ‹MeasurableSpace 𝒳›.comap Prod.fst]
  have hS_bd : ∀ᵐ p ∂P, |S_bar p| ≤ B :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hs_bdd)
  have hs_int : Integrable s P :=
    Integrable.of_bound hsm.aestronglyMeasurable B
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)
  have hN_int : Integrable (fun p : 𝒳 × ℝ ↦ rieszRep M hP_cal inferInstance p.1 * N p) P := by
    have hα_lp := memLp_comp_fst (measurable_rieszRep M hP_cal inferInstance)
      (memLp_rieszRep M hP_cal inferInstance)
    have hγ_lp := memLp_comp_fst (measurable_regressionFn P) (memLp_regressionFn hP.2)
    exact hα_lp.integrable_mul ((memLp_mul_bounded (hP.2.sub hγ_lp) hsm hs_bdd).condExp one_le_two)
  have h_eq_lim : ∫ p : 𝒳 × ℝ, rieszRep M hP_cal inferInstance p.1 * N p ∂P =
      ∫ p : 𝒳 × ℝ,
        rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1) * s p ∂P := by
    have hα_sm : StronglyMeasurable[‹MeasurableSpace 𝒳›.comap Prod.fst]
        (fun p : 𝒳 × ℝ ↦ rieszRep M hP_cal inferInstance p.1) :=
      (measurable_rieszRep M hP_cal inferInstance).stronglyMeasurable.comp_measurable
        (comap_measurable Prod.fst)
    have hprods_int : Integrable (fun p : 𝒳 × ℝ ↦
        rieszRep M hP_cal inferInstance p.1 * ((p.2 - regressionFn P p.1) * s p)) P :=
      ((hprod.integrable one_le_two).mul_bdd hsm.aestronglyMeasurable
        (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)).congr
        (ae_of_all _ fun p ↦ by ring)
    have hres_s_int : Integrable (fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) * s p) P :=
      ((hP.2.integrable one_le_two).sub (integrable_regressionFn_comp_fst hP)).mul_bdd
        hsm.aestronglyMeasurable (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)
    have hpull := condExp_mul_of_stronglyMeasurable_left hα_sm hprods_int hres_s_int
    have hint_pull :
        ∫ p : 𝒳 × ℝ, rieszRep M hP_cal inferInstance p.1 * N p ∂P =
          ∫ p : 𝒳 × ℝ, P[fun q : 𝒳 × ℝ ↦
            rieszRep M hP_cal inferInstance q.1 * ((q.2 - regressionFn P q.1) * s q) |
              ‹MeasurableSpace 𝒳›.comap Prod.fst] p ∂P := by
      have hpull' : P[fun q : 𝒳 × ℝ ↦
            rieszRep M hP_cal inferInstance q.1 * ((q.2 - regressionFn P q.1) * s q) |
              ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
          fun p ↦ rieszRep M hP_cal inferInstance p.1 * N p := hpull
      exact integral_congr_ae hpull'.symm
    rw [hint_pull, integral_condExp measurable_fst.comap_le]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)
  rw [← h_eq_lim]
  have h_rew : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ε⁻¹ * (∫ p : 𝒳 × ℝ, M (regressionFnTotal (tiltedPath P s ε)) p.1 ∂P -
        ∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ∂P) =
      ∫ p : 𝒳 × ℝ, rieszRep M hP_cal inferInstance p.1 * N p / (1 + ε * S_bar p) ∂P := by
    filter_upwards [nhdsWithin_le_nhds (eventually_abs_mul_le_half hB0),
      self_mem_nhdsWithin] with ε hεB hε_ne
    let P_ε := tiltedPath P s ε
    have hprob_ε := isProbabilityMeasure_tiltedPath hsm hs_bdd hs_mean hεB
    have hγε_lp := memLp_regressionFn_tiltedPath hP hsm hs_bdd hs_mean hεB
    have hMε_int := integrable_M_comp_fst M hP_cal (measurable_regressionFn P_ε) hγε_lp
    have hMP_int :=
      integrable_M_comp_fst M hP_cal (measurable_regressionFn P) (memLp_regressionFn hP.2)
    have hlin := hM.linear_ae hP_cal (measurable_regressionFn P_ε) hγε_lp
      (measurable_regressionFn P) (memLp_regressionFn hP.2) 1 (-1)
    rw [show (1 : ℝ) • regressionFn P_ε + (-1 : ℝ) • regressionFn P =
      regressionFn P_ε - regressionFn P from by ext x; simp [sub_eq_add_neg]] at hlin
    have hsub_int : ∫ p : 𝒳 × ℝ, M (regressionFn P_ε) p.1 ∂P -
        ∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ∂P =
        ∫ p : 𝒳 × ℝ, M (regressionFn P_ε - regressionFn P) p.1 ∂P := by
      rw [← integral_sub hMε_int hMP_int]
      refine integral_congr_ae ?_
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hlin] with p hp
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul] at hp; linarith
    have hriesz := rieszRep_spec M hP_cal inferInstance
      ((measurable_regressionFn P_ε).sub (measurable_regressionFn P))
      (hγε_lp.sub (memLp_regressionFn hP.2))
    have hD_eq :
        P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
          fun p ↦ 1 + ε * S_bar p := by
      have hmX : ‹MeasurableSpace 𝒳›.comap (Prod.fst : 𝒳 × ℝ → 𝒳) ≤
          (inferInstance : MeasurableSpace (𝒳 × ℝ)) := measurable_fst.comap_le
      rw [show (fun q : 𝒳 × ℝ ↦ 1 + ε * s q) = (fun _ ↦ (1 : ℝ)) + ε • s from rfl]
      filter_upwards [condExp_add (integrable_const (1 : ℝ)) (hs_int.smul ε)
          (‹MeasurableSpace 𝒳›.comap Prod.fst),
        condExp_smul ε s (‹MeasurableSpace 𝒳›.comap Prod.fst)] with p ha hs
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, condExp_const hmX] at ha hs ⊢
      rw [ha, hs]
    rw [regressionFnTotal_eq P_ε, hsub_int, hriesz]
    have hcon : (fun p : 𝒳 × ℝ ↦ rieszRep M hP_cal inferInstance p.1 *
        (regressionFn P_ε - regressionFn P) p.1) =ᵐ[P]
        fun p ↦ ε * (rieszRep M hP_cal inferInstance p.1 * N p / (1 + ε * S_bar p)) := by
      filter_upwards [tilted_regression_diff_ae_eq hP hsm hs_bdd hs_mean hεB, hD_eq] with p h1 h2
      dsimp only [Pi.sub_apply]; rw [h1, h2]; ring
    rw [integral_congr_ae hcon, integral_const_mul]
    have hε0 : ε ≠ 0 := hε_ne
    field_simp [hε0]
  refine (tendsto_congr' h_rew).mpr ?_
  have hN_meas : Measurable N :=
    ((stronglyMeasurable_condExp (f := fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q)
      (m := ‹MeasurableSpace 𝒳›.comap Prod.fst) (μ := P)).mono
      measurable_fst.comap_le).measurable
  have hS_meas : Measurable S_bar :=
    ((stronglyMeasurable_condExp (f := s)
      (m := ‹MeasurableSpace 𝒳›.comap Prod.fst) (μ := P)).mono
      measurable_fst.comap_le).measurable
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : 𝒳 × ℝ ↦ 2 * |rieszRep M hP_cal inferInstance p.1 * N p|) ?_ ?_
    (hN_int.abs.const_mul 2) ?_
  · refine Eventually.of_forall fun ε ↦ Measurable.aestronglyMeasurable ?_
    exact (((measurable_rieszRep M hP_cal inferInstance).comp measurable_fst).mul hN_meas).div
      (measurable_const.add (measurable_const.mul hS_meas))
  · filter_upwards [nhdsWithin_le_nhds (eventually_abs_mul_le_half hB0)] with ε hεB
    filter_upwards [hS_bd] with p hpS
    have hbd_p := (tiltedPath_density_bounds (s := fun _ : 𝒳 × ℝ ↦ S_bar p)
      (fun _ ↦ hpS) hεB p).1
    have hden_pos : 0 < 1 + ε * S_bar p := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    nlinarith [abs_nonneg (rieszRep M hP_cal inferInstance p.1 * N p)]
  · refine ae_of_all _ fun p ↦ ?_
    have hlim_den : Tendsto (fun ε : ℝ ↦ 1 + ε * S_bar p) (𝓝[≠] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ ↦ 1 + ε * S_bar p) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hdiv := (tendsto_const_nhds (x := rieszRep M hP_cal inferInstance p.1 * N p)).div
      hlim_den one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl

private lemma tilted_deriv2_tendsto {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_cal : P ∈ calP) (hP : P ∈ l2OutcomeModel 𝒳) {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s)
    {B : ℝ} (hB0 : 0 ≤ B) (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) :
    Tendsto (fun ε : ℝ ↦
        ∫ p : 𝒳 × ℝ, s p * M (regressionFnTotal (tiltedPath P s ε)) p.1 ∂P)
      (𝓝[≠] 0) (𝓝 (∫ p : 𝒳 × ℝ, s p * M (regressionFn P) p.1 ∂P)) := by
  obtain ⟨κ, hκ0, hκ⟩ := hM.exists_msq_bound P hP_cal
  let res2 : ℝ := ∫ p : 𝒳 × ℝ, (p.2 - regressionFn P p.1) ^ 2 ∂P
  have hres2_nonneg : 0 ≤ res2 := integral_nonneg fun _ ↦ sq_nonneg _
  let C : ℝ := 2 * B ^ 2 * √κ * √res2
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun ε : ℝ ↦ |ε| * C) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (eventually_abs_mul_le_half hB0)] with ε hεB
    let P_ε := tiltedPath P s ε
    have hprob_ε := isProbabilityMeasure_tiltedPath hsm hs_bdd hs_mean hεB
    have hγε_lp := memLp_regressionFn_tiltedPath hP hsm hs_bdd hs_mean hεB
    have hs_lp : MemLp s 2 P :=
      (memLp_top_of_bound hsm.aestronglyMeasurable B
        (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)).mono_exponent le_top
    have hMε_lp := memLp_comp_fst (hM.measurable_map _ (measurable_regressionFn P_ε))
      (hM.memLp_apply hP_cal (measurable_regressionFn P_ε) hγε_lp)
    have hMP_lp := memLp_comp_fst (hM.measurable_map _ (measurable_regressionFn P))
      (hM.memLp_apply hP_cal (measurable_regressionFn P) (memLp_regressionFn hP.2))
    have hlin := hM.linear_ae hP_cal (measurable_regressionFn P_ε) hγε_lp
      (measurable_regressionFn P) (memLp_regressionFn hP.2) 1 (-1)
    rw [show (1 : ℝ) • regressionFn P_ε + (-1 : ℝ) • regressionFn P =
      regressionFn P_ε - regressionFn P from by ext x; simp [sub_eq_add_neg]] at hlin
    have hMdiff_lp_x : MemLp (M (regressionFn P_ε - regressionFn P)) 2 (marginalX P) :=
      (hκ _ ((measurable_regressionFn P_ε).sub (measurable_regressionFn P))
        (hγε_lp.sub (memLp_regressionFn hP.2))).1
    have hMdiff_lp := memLp_comp_fst
      (hM.measurable_map _ ((measurable_regressionFn P_ε).sub (measurable_regressionFn P)))
      hMdiff_lp_x
    have hint_diff :
        ∫ p : 𝒳 × ℝ, s p * M (regressionFn P_ε) p.1 ∂P -
          ∫ p : 𝒳 × ℝ, s p * M (regressionFn P) p.1 ∂P =
        ∫ p : 𝒳 × ℝ, s p * M (regressionFn P_ε - regressionFn P) p.1 ∂P := by
      have hI1 : Integrable (fun p : 𝒳 × ℝ ↦ s p * M (regressionFn P_ε) p.1) P :=
        hs_lp.integrable_mul hMε_lp
      have hI2 : Integrable (fun p : 𝒳 × ℝ ↦ s p * M (regressionFn P) p.1) P :=
        hs_lp.integrable_mul hMP_lp
      rw [← integral_sub hI1 hI2]
      refine integral_congr_ae ?_
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hlin] with p hp
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul] at hp
      rw [hp]; ring
    have hcs : |∫ p : 𝒳 × ℝ, s p * M (regressionFn P_ε - regressionFn P) p.1 ∂P| ≤
        ‖hs_lp.toLp s‖ * ‖hMdiff_lp.toLp _‖ := by
      have heq_in : ∫ p : 𝒳 × ℝ, s p * M (regressionFn P_ε - regressionFn P) p.1 ∂P =
          ⟪hMdiff_lp.toLp _, hs_lp.toLp s⟫_ℝ := by
        rw [← integral_mul_eq_real_inner]
        refine integral_congr_ae ?_
        filter_upwards [hs_lp.coeFn_toLp, hMdiff_lp.coeFn_toLp] with p h1 h2
        rw [h1, h2]
      rw [heq_in, mul_comm (‖hs_lp.toLp s‖)]
      exact abs_real_inner_le_norm _ _
    have hs_norm_le : ‖hs_lp.toLp s‖ ≤ B := by
      have hsq : ‖hs_lp.toLp s‖ ^ 2 ≤ B ^ 2 := by
        rw [norm_sq_eq_integral_sq, integral_congr_ae (hs_lp.coeFn_toLp.mono fun _ hp ↦ by rw [hp])]
        calc ∫ p : 𝒳 × ℝ, s p ^ 2 ∂P ≤ ∫ _ : 𝒳 × ℝ, B ^ 2 ∂P :=
              integral_mono hs_lp.integrable_sq (integrable_const _) fun p ↦ by
                rw [← sq_abs (s p)]; exact pow_le_pow_left₀ (abs_nonneg _) (hs_bdd p) 2
          _ = B ^ 2 := by simp [probReal_univ]
      exact (sq_le_sq₀ (norm_nonneg _) hB0).mp hsq
    have hdiff_sq_le : ‖hMdiff_lp.toLp _‖ ^ 2 ≤ 4 * ε ^ 2 * κ * B ^ 2 * res2 := by
      rw [norm_sq_eq_integral_sq,
        integral_congr_ae (hMdiff_lp.coeFn_toLp.mono fun _ hp ↦ by rw [hp])]
      have hasm_Md : AEStronglyMeasurable (M (regressionFn P_ε - regressionFn P))
          (P.map Prod.fst) :=
        (hM.measurable_map _ ((measurable_regressionFn P_ε).sub
          (measurable_regressionFn P))).aestronglyMeasurable
      have hmap1 : ∫ p : 𝒳 × ℝ, M (regressionFn P_ε - regressionFn P) p.1 ^ 2 ∂P =
          ∫ x : 𝒳, M (regressionFn P_ε - regressionFn P) x ^ 2 ∂(marginalX P) := by
        rw [marginalX_def]; exact (integral_map measurable_fst.aemeasurable (hasm_Md.pow 2)).symm
      have hasm_d : AEStronglyMeasurable (regressionFn P_ε - regressionFn P) (P.map Prod.fst) :=
        ((measurable_regressionFn P_ε).sub (measurable_regressionFn P)).aestronglyMeasurable
      have hmap2 : ∫ x : 𝒳, (regressionFn P_ε x - regressionFn P x) ^ 2 ∂(marginalX P) =
          ∫ p : 𝒳 × ℝ, (regressionFn P_ε p.1 - regressionFn P p.1) ^ 2 ∂P := by
        rw [marginalX_def]; exact integral_map measurable_fst.aemeasurable (hasm_d.pow 2)
      have hmsq := (hκ _ ((measurable_regressionFn P_ε).sub (measurable_regressionFn P))
        (hγε_lp.sub (memLp_regressionFn hP.2))).2
      have hγP_lp := memLp_comp_fst (measurable_regressionFn P) (memLp_regressionFn hP.2)
      have hγεP_lp := memLp_comp_fst (measurable_regressionFn P_ε) hγε_lp
      have hress_lp := memLp_mul_bounded (hP.2.sub hγP_lp) hsm hs_bdd
      have hN_lp : MemLp (P[fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q |
          ‹MeasurableSpace 𝒳›.comap Prod.fst]) 2 P := hress_lp.condExp one_le_two
      have hdiff_le_N :
          ∫ p : 𝒳 × ℝ, (regressionFn P_ε p.1 - regressionFn P p.1) ^ 2 ∂P ≤
            4 * ε ^ 2 * ∫ p : 𝒳 × ℝ,
              P[fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q |
                ‹MeasurableSpace 𝒳›.comap Prod.fst] p ^ 2 ∂P := by
        rw [← integral_const_mul]
        refine integral_mono_ae (hγεP_lp.sub hγP_lp).integrable_sq
          (hN_lp.integrable_sq.const_mul (4 * ε ^ 2)) ?_
        filter_upwards [tilted_regression_diff_ae_eq hP hsm hs_bdd hs_mean hεB,
          condExp_tiltedDensity_ge_half hsm hs_bdd hεB] with p h1 hge
        rw [h1, div_pow, mul_pow]
        set D := P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p
        have hD2 : (1 / 4 : ℝ) ≤ D ^ 2 := by nlinarith
        calc ε ^ 2 * P[fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q |
                ‹MeasurableSpace 𝒳›.comap Prod.fst] p ^ 2 / D ^ 2
            ≤ ε ^ 2 * P[fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q |
                ‹MeasurableSpace 𝒳›.comap Prod.fst] p ^ 2 / (1 / 4) := by gcongr
          _ = 4 * ε ^ 2 * P[fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q |
                ‹MeasurableSpace 𝒳›.comap Prod.fst] p ^ 2 := by ring
      have hjensen :
          ∫ p : 𝒳 × ℝ, P[fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q |
              ‹MeasurableSpace 𝒳›.comap Prod.fst] p ^ 2 ∂P ≤
            ∫ p : 𝒳 × ℝ, ((p.2 - regressionFn P p.1) * s p) ^ 2 ∂P := by
        have hnorm2 := integral_norm_condExp_rpow_le
          (m := ‹MeasurableSpace 𝒳›.comap Prod.fst) (μ := P)
          (f := fun q : 𝒳 × ℝ ↦ (q.2 - regressionFn P q.1) * s q) (p := 2)
          one_le_two (by simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, Pi.sub_apply] using
            hress_lp.integrable_sq)
        simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hnorm2
      have hres_s_le :
          ∫ p : 𝒳 × ℝ, ((p.2 - regressionFn P p.1) * s p) ^ 2 ∂P ≤ B ^ 2 * res2 := by
        rw [← integral_const_mul]
        refine integral_mono hress_lp.integrable_sq
          ((hP.2.sub hγP_lp).integrable_sq.const_mul (B ^ 2)) fun p ↦ ?_
        have hsp2 : s p ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs (s p)]; exact pow_le_pow_left₀ (abs_nonneg _) (hs_bdd p) 2
        calc ((p.2 - regressionFn P p.1) * s p) ^ 2
            = (p.2 - regressionFn P p.1) ^ 2 * s p ^ 2 := by ring
          _ ≤ B ^ 2 * (p.2 - regressionFn P p.1) ^ 2 := by
              nlinarith [sq_nonneg (p.2 - regressionFn P p.1)]
      have hbd_N : ∫ p : 𝒳 × ℝ, (regressionFn P_ε p.1 - regressionFn P p.1) ^ 2 ∂P ≤
          4 * ε ^ 2 * (B ^ 2 * res2) :=
        hdiff_le_N.trans (mul_le_mul_of_nonneg_left (hjensen.trans hres_s_le) (by positivity))
      calc ∫ p : 𝒳 × ℝ, M (regressionFn P_ε - regressionFn P) p.1 ^ 2 ∂P
          = ∫ x : 𝒳, M (regressionFn P_ε - regressionFn P) x ^ 2 ∂(marginalX P) := hmap1
        _ ≤ κ * ∫ x : 𝒳, (regressionFn P_ε x - regressionFn P x) ^ 2 ∂(marginalX P) := hmsq
        _ = κ * ∫ p : 𝒳 × ℝ, (regressionFn P_ε p.1 - regressionFn P p.1) ^ 2 ∂P := by rw [hmap2]
        _ ≤ κ * (4 * ε ^ 2 * (B ^ 2 * res2)) := mul_le_mul_of_nonneg_left hbd_N hκ0
        _ = 4 * ε ^ 2 * κ * B ^ 2 * res2 := by ring
    have hMdiff_norm_le : ‖hMdiff_lp.toLp _‖ ≤ 2 * |ε| * B * √κ * √res2 := by
      have hsq_rhs : (2 * |ε| * B * √κ * √res2) ^ 2 = 4 * ε ^ 2 * κ * B ^ 2 * res2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hκ0,
          Real.sq_sqrt hres2_nonneg]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hdiff_sq_le.trans_eq hsq_rhs.symm)
    rw [regressionFnTotal_eq P_ε, Real.norm_eq_abs, hint_diff]
    calc |∫ p : 𝒳 × ℝ, s p * M (regressionFn P_ε - regressionFn P) p.1 ∂P|
        ≤ ‖hs_lp.toLp s‖ * ‖hMdiff_lp.toLp _‖ := hcs
      _ ≤ B * (2 * |ε| * B * √κ * √res2) := mul_le_mul hs_norm_le hMdiff_norm_le (norm_nonneg _) hB0
      _ = |ε| * C := by dsimp only [C]; ring
  · exact ((by fun_prop : Continuous fun ε : ℝ ↦ |ε| * C).tendsto 0 |> fun h ↦ by
      simpa using h.mono_left nhdsWithin_le_nhds)

/-- Pathwise derivative identity along any bounded mean-zero tilted path `tiltedPath P s`:
$\frac{\partial}{\partial \varepsilon} \psi(P_\varepsilon)\big|_{\varepsilon = 0} =
\int s \varphi_P \dd P$. -/
theorem tendsto_autoDMLFunctional_tiltedPath {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hP_cal : P ∈ calP) (hP : P ∈ l2OutcomeModel 𝒳)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1)) 2 P)
    {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B : ℝ} (hB0 : 0 ≤ B)
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ * (autoDMLFunctionalTotal M (tiltedPath P s ε) - autoDMLFunctionalTotal M P))
      (𝓝[≠] 0)
      (𝓝 (∫ p : 𝒳 × ℝ, s p *
        estimatingFn M (regressionFn P) (rieszRep M hP_cal inferInstance)
          (autoDMLFunctional M P) p ∂P)) := by
  have h_split : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ε⁻¹ * (autoDMLFunctionalTotal M (tiltedPath P s ε) - autoDMLFunctionalTotal M P) =
        ε⁻¹ * (∫ p : 𝒳 × ℝ, M (regressionFnTotal (tiltedPath P s ε)) p.1 ∂P -
          ∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ∂P) +
        ∫ p : 𝒳 × ℝ, s p * M (regressionFnTotal (tiltedPath P s ε)) p.1 ∂P := by
    filter_upwards [nhdsWithin_le_nhds (eventually_abs_mul_le_half hB0),
      self_mem_nhdsWithin] with ε hεB hε_ne
    let P_ε := tiltedPath P s ε
    have hprob_ε := isProbabilityMeasure_tiltedPath hsm hs_bdd hs_mean hεB
    have hγε_lp := memLp_regressionFn_tiltedPath hP hsm hs_bdd hs_mean hεB
    have hMε_int := integrable_M_comp_fst M hP_cal (measurable_regressionFn P_ε) hγε_lp
    have hsMε_int : Integrable (fun p : 𝒳 × ℝ ↦ s p * M (regressionFn P_ε) p.1) P :=
      hMε_int.bdd_mul hsm.aestronglyMeasurable
        (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)
    have hw_meas : Measurable (fun p : 𝒳 × ℝ ↦ 1 + ε * s p) :=
      measurable_const.add (measurable_const.mul hsm)
    have hψ_exp : autoDMLFunctional M P_ε =
        ∫ p : 𝒳 × ℝ, M (regressionFn P_ε) p.1 ∂P +
          ε * ∫ p : 𝒳 × ℝ, s p * M (regressionFn P_ε) p.1 ∂P := by
      rw [autoDMLFunctional_def]
      change ∫ p : 𝒳 × ℝ, M (regressionFn P_ε) p.1 ∂(tiltedPath P s ε) = _
      rw [tiltedPath_def, integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have h_integrand : (fun p : 𝒳 × ℝ ↦
          (ENNReal.ofReal (1 + ε * s p)).toReal • M (regressionFn P_ε) p.1) =
          fun p ↦ M (regressionFn P_ε) p.1 + ε * (s p * M (regressionFn P_ε) p.1) := by
        ext p
        rw [ENNReal.toReal_ofReal (by linarith [(tiltedPath_density_bounds hs_bdd hεB p).1]),
          smul_eq_mul]; ring
      rw [h_integrand, integral_add hMε_int (hsMε_int.const_mul ε), integral_const_mul]
    rw [autoDMLFunctionalTotal_eq, autoDMLFunctionalTotal_eq, regressionFnTotal_eq P_ε,
      hψ_exp, autoDMLFunctional_def]
    have hε0 : ε ≠ 0 := hε_ne
    field_simp [hε0]; ring
  have hs_int : Integrable s P := Integrable.of_bound hsm.aestronglyMeasurable B
    (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)
  have hMP_int :=
    integrable_M_comp_fst M hP_cal (measurable_regressionFn P) (memLp_regressionFn hP.2)
  have hsMP_int : Integrable (fun p : 𝒳 × ℝ ↦ s p * M (regressionFn P) p.1) P :=
    hMP_int.bdd_mul hsm.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)
  have hsres_int : Integrable (fun p : 𝒳 × ℝ ↦
      rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1) * s p) P :=
    ((hprod.integrable one_le_two).mul_bdd hsm.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)).congr
      (ae_of_all _ fun p ↦ by ring)
  have h1 : Integrable (fun p : 𝒳 × ℝ ↦
      rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1) * s p +
        s p * M (regressionFn P) p.1) P := hsres_int.add hsMP_int
  have h_target :
      ∫ p : 𝒳 × ℝ, rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1) * s p ∂P +
        ∫ p : 𝒳 × ℝ, s p * M (regressionFn P) p.1 ∂P =
      ∫ p : 𝒳 × ℝ, s p *
        estimatingFn M (regressionFn P) (rieszRep M hP_cal inferInstance)
          (autoDMLFunctional M P) p ∂P := by
    have h_rew : (fun p : 𝒳 × ℝ ↦ s p *
        estimatingFn M (regressionFn P) (rieszRep M hP_cal inferInstance)
          (autoDMLFunctional M P) p) =
        fun p ↦ (rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1) * s p +
          s p * M (regressionFn P) p.1) - autoDMLFunctional M P * s p := by
      ext ⟨x, y⟩; simp only [estimatingFn_apply]; ring
    rw [h_rew, integral_sub h1 (hs_int.const_mul (autoDMLFunctional M P)),
      integral_add hsres_int hsMP_int, integral_const_mul, hs_mean, mul_zero, sub_zero]
  rw [← h_target]
  exact (tendsto_congr' h_split).mpr
    ((tilted_deriv1_tendsto M hP_cal hP hprod hsm hB0 hs_bdd hs_mean).add
      (tilted_deriv2_tendsto M hP_cal hP hsm hB0 hs_bdd hs_mean))

theorem hasDerivAt_autoDMLFunctional_tiltedPath {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hP_cal : P ∈ calP) (hP : P ∈ l2OutcomeModel 𝒳)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1)) 2 P)
    {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B : ℝ} (hB0 : 0 ≤ B)
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) :
    HasDerivAt (fun ε : ℝ ↦ autoDMLFunctionalTotal M (tiltedPath P s ε))
      (∫ p : 𝒳 × ℝ, s p *
        estimatingFn M (regressionFn P) (rieszRep M hP_cal inferInstance)
          (autoDMLFunctional M P) p ∂P)
      0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (tendsto_autoDMLFunctional_tiltedPath M hP_cal hP hprod hsm hB0 hs_bdd hs_mean).congr
    fun ε ↦ ?_
  simp [slope, tiltedPath_zero]

/-- **Theorem 1 of Appendix B**, general neighborhood version: assuming only
`boundedTiltModel P ⊆ calP` for `P ∈ l2OutcomeModel 𝒳` with
$\mathbb{E}_P[\alpha_P(X)^2 (Y - \gamma_P(X))^2] < \infty$, the estimating function
$\varphi_P(X,Y) = M(\gamma_P)(X) + \alpha_P(X)(Y - \gamma_P(X)) - \psi(P)$ is the efficient
influence function for `autoDMLFunctionalTotal M` at `P` relative to `boundedZeroMeanScores P`
(realized by `tiltedPathCollection P`), whose closed linear span equals `zeroMeanL2 P`. -/
theorem thm_eif_of_boundedTiltModel_subset {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hP : P ∈ l2OutcomeModel 𝒳) (hcalP : boundedTiltModel P ⊆ calP)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M (hcalP (self_mem_boundedTiltModel P)) inferInstance p.1 *
        (p.2 - regressionFn P p.1)) 2 P) :
    IsEfficientInfluenceFunctionAt calP (tiltedPathCollection P)
        (autoDMLFunctionalTotal M) P
        (autoDMLEstimatingFnLp M (hcalP (self_mem_boundedTiltModel P)) hP hprod) ∧
      pathTangentSet calP (tiltedPathCollection P) P = boundedZeroMeanScores P ∧
      (Submodule.span ℝ (pathTangentSet calP (tiltedPathCollection P) P)).topologicalClosure =
        zeroMeanL2 P := by
  let hP_cal : P ∈ calP := hcalP (self_mem_boundedTiltModel P)
  let φ := autoDMLEstimatingFnLp M hP_cal hP hprod
  have htan : pathTangentSet calP (tiltedPathCollection P) P = boundedZeroMeanScores P :=
    pathTangentSet_tiltedPathCollection_of_boundedTiltModel_subset hcalP
  have hclosure : (Submodule.span ℝ
      (pathTangentSet calP (tiltedPathCollection P) P)).topologicalClosure = zeroMeanL2 P := by
    rw [htan]; exact topologicalClosure_span_boundedZeroMeanScores_eq_zeroMeanL2 P
  rw [isEfficientInfluenceFunctionAt_iff, isInfluenceFunctionAt_iff]
  refine ⟨⟨⟨autoDMLEstimatingFnLp_mem_zeroMeanL2 M hP_cal hP hprod, ?_⟩, ?_⟩, htan, hclosure⟩
  · rintro P_path ⟨s₀, hs₀, rfl⟩ s hdqm
    have hs₀_dqm :=
      (tiltedPath_hasModelDQMScoreAt_boundedTiltModel (measurable_boundedScoreRep P s₀)
        ENNReal.toReal_nonneg (abs_boundedScoreRep_le P s₀)
        (integral_boundedScoreRep_eq_zero hs₀) (memLp_boundedScoreRep hs₀.2)).mono hcalP
    rw [toLp_boundedScoreRep hs₀.2] at hs₀_dqm
    have hs_eq : s = s₀ :=
      (hasModelDQMScoreAt_iff.mp hdqm).2.unique (hasModelDQMScoreAt_iff.mp hs₀_dqm).2
    have hderiv := hasDerivAt_autoDMLFunctional_tiltedPath M hP_cal hP hprod
      (measurable_boundedScoreRep P s₀) ENNReal.toReal_nonneg (abs_boundedScoreRep_le P s₀)
      (integral_boundedScoreRep_eq_zero hs₀)
    have hint_eq : ∫ p : 𝒳 × ℝ, boundedScoreRep P s₀ p *
        estimatingFn M (regressionFn P) (rieszRep M hP_cal inferInstance)
          (autoDMLFunctional M P) p ∂P =
        ∫ p : 𝒳 × ℝ, (s : 𝒳 × ℝ → ℝ) p * (φ : 𝒳 × ℝ → ℝ) p ∂P :=
      integral_congr_ae (by
        filter_upwards [boundedScoreRep_ae_eq hs₀.2,
          autoDMLEstimatingFnLp_ae_eq M hP_cal hP hprod] with p hp1 hp2
        rw [hp1, ← hs_eq, hp2])
    rwa [hint_eq] at hderiv
  · rw [hclosure]; exact autoDMLEstimatingFnLp_mem_zeroMeanL2 M hP_cal hP hprod

/-- **Theorem 1 of Appendix B**: for an AutoDML operator `M` on `calP` with
`l2OutcomeModel 𝒳 ⊆ calP` and `P ∈ l2OutcomeModel 𝒳` satisfying
$\mathbb{E}_P[\alpha_P(X)^2 (Y - \gamma_P(X))^2] < \infty$, the estimating function
$\varphi_P(X,Y) = M(\gamma_P)(X) + \alpha_P(X)(Y - \gamma_P(X)) - \psi(P)$ is the efficient
influence function for `autoDMLFunctionalTotal M` at `P` relative to `boundedZeroMeanScores P`. -/
theorem thm_eif {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP : P ∈ l2OutcomeModel 𝒳) (hcalP : l2OutcomeModel 𝒳 ⊆ calP)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M (hcalP hP) inferInstance p.1 * (p.2 - regressionFn P p.1)) 2 P) :
    IsEfficientInfluenceFunctionAt calP (tiltedPathCollection P)
        (autoDMLFunctionalTotal M) P
        (autoDMLEstimatingFnLp M (hcalP hP) hP hprod) ∧
      pathTangentSet calP (tiltedPathCollection P) P = boundedZeroMeanScores P ∧
      (Submodule.span ℝ (pathTangentSet calP (tiltedPathCollection P) P)).topologicalClosure =
        zeroMeanL2 P :=
  thm_eif_of_boundedTiltModel_subset M hP
    ((boundedTiltModel_subset_l2OutcomeModel hP).trans hcalP) hprod

end EfficientInfluenceFunction

end Papers.arxiv_2607_03351
