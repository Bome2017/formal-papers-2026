module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhexiao Lin, Peter J. Bickel, Peng Ding,
   "Introducing the b-value: combining unbiased and biased estimators from a sensitivity
   analysis perspective", arXiv:2602.16310 (v1), https://arxiv.org/abs/2602.16310v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16310.MultivariateBasic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder

/-!
# Multivariate Generic Soft-Thresholding Confidence Regions and Erratum Counterexamples

Formalizes Theorem `prop:CI_multi_ST` and equation `eq:P_multi_ST` (`Combine.tex:804-835`,
Appendix proof `Combine.tex:2006-2105`) of `arXiv:2602.16310v1`, plus two analytic counterexamples
for the unsubstantiated symmetry, monotonicity, and vertex-attainment claims in `Combine.tex:822,
2087-2097`.

## Main declarations

- `multiSTCoverageProb`, `multiSTCoverageProb_def`, `measureReal_multiSTEstimator_eq`: explicit
  integral coverage formula (`eq:P_multi_ST`) and exact law identity under `multiBivariateLaw`.
- `multiSTCoverageProb_zero_eq_multiPTCoverageProb`, `multiSTCoverageProb_neg`,
  `continuous_multiSTCoverageProb`, `multiSTCoverageProb_zero_left`,
  `strictMonoOn_multiSTCoverageProb_left`, `quadForm_multiSTEstimator_le_max`: analytic properties,
  global reflection symmetry $p(-\bm{t}) = p(\bm{t})$, and convex-hull quadratic-form bound.
- `multiSTRadius`, `multiSTRadius_def`, `sInf_coverage_multiSTEstimator_eq`, `prop_CI_multi_ST`:
  repaired Theorem `prop:CI_multi_ST` characterizing $\hat{M}_{\rm ST}$ as the unique nonnegative
  solution of the hyperrectangle-infimum coverage equation, yielding the minimal valid ellipsoid.
- `multiST_vertex_attainment_counterexample`: analytic $d = 1$ counterexample ($\Sigma_0 = \Sigma_1
  = \Sigma = I_1$, $q = 1$, $M = 2$, $h_1^*(r) = e^{-c_0(r-1)}$) refuting vertex attainment.
- `multiST_canonical_signflip_and_monotonicity_counterexample`: analytic $d = 2$ counterexample
  ($\Sigma_0 = \Sigma_1 = I_2$, $\Sigma = A_\varepsilon^2$, canonical $h_q^*(r) = \sqrt{q / r}$)
  refuting both coordinatewise sign-flip invariance and coordinatewise $|u|$-monotonicity.

## Source correspondence

Corresponds to Section 4.3 (`prop:CI_multi_ST`, `eq:P_multi_ST`, `Combine.tex:804-835`) and
Appendix proof (`Combine.tex:2006-2105`) of `arXiv:2602.16310v1`.

## Formalization Notes

In `Combine.tex:819-831` and `2087-2097`, `prop:CI_multi_ST` asserts coordinatewise sign-flip
invariance, coordinatewise monotonicity, and vertex attainment over `{-1, 1}^d`. As shown by
`multiST_vertex_attainment_counterexample` ($d = 1$) and
`multiST_canonical_signflip_and_monotonicity_counterexample` ($d = 2$ canonical weight), all three
claims fail in general; `prop_CI_multi_ST` formalizes the repaired hyperrectangle-infimum statement.
-/

public section

namespace Papers.arxiv_2602_16310

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

variable {d : ℕ}

/-! ### Explicit Coverage Formula (`eq:P_multi_ST`) -/

/-- Explicit coverage probability formula for the multivariate generic soft-thresholding estimator
(Theorem `prop:CI_multi_ST`, equation `eq:P_multi_ST`, `Combine.tex:825-830`). -/
noncomputable def multiSTCoverageProb (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ) (hStar : ℝ → ℝ) (M : ℝ) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  noncentralChiSqCdf d M
      (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
        (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t))‖ ^ 2) *
    noncentralChiSqCdf d q
      (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2) +
  ∫ u in {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2},
    noncentralChiSqCdf d M
      (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
        (S₁⁻¹.toEuclideanLin
          ((CFC.sqrt S).toEuclideanLin t -
            (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
    TauCeti.Probability.multivariateGaussianPDFReal
      ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)) 1 u

/-- Defining equation for `multiSTCoverageProb`. -/
theorem multiSTCoverageProb_def (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ) (hStar : ℝ → ℝ) (M : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    multiSTCoverageProb S₀ S₁ S q hStar M t =
      noncentralChiSqCdf d M
          (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
            (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t))‖ ^ 2) *
        noncentralChiSqCdf d q
          (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2) +
      ∫ u in {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2},
        noncentralChiSqCdf d M
          (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
            (S₁⁻¹.toEuclideanLin
              ((CFC.sqrt S).toEuclideanLin t -
                (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
        TauCeti.Probability.multivariateGaussianPDFReal
          ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)) 1 u := by rfl

private theorem matrix_inv_one : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

/-- Taking $h_q^* \equiv 0$ reduces `multiSTCoverageProb` identically to
`multiPTCoverageProb`. -/
theorem multiSTCoverageProb_zero_eq_multiPTCoverageProb (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (q M : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    multiSTCoverageProb S₀ S₁ S q (fun _ ↦ 0) M t = multiPTCoverageProb S₀ S₁ S q M t := by
  simp only [multiSTCoverageProb_def, multiPTCoverageProb_def, sub_zero, one_smul]

/-- Global reflection symmetry $p(-\bm{t}) = p(\bm{t})$ of `multiSTCoverageProb` in any
dimension $d$. -/
theorem multiSTCoverageProb_neg (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ) (hStar : ℝ → ℝ) (M : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    multiSTCoverageProb S₀ S₁ S q hStar M (-t) = multiSTCoverageProb S₀ S₁ S q hStar M t := by
  unfold multiSTCoverageProb
  congr 1
  · simp only [map_neg, norm_neg]
  · set E : Set (EuclideanSpace ℝ (Fin d)) := {u | q < ‖u‖ ^ 2}
    have hE : MeasurableSet E :=
      measurableSet_lt (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ q)
        (g := fun u ↦ ‖u‖ ^ 2) measurable_const (by fun_prop)
    have hpre : (fun u : EuclideanSpace ℝ (Fin d) ↦ -u) ⁻¹' E = E := by ext u; simp [E]
    have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ -u) volume volume :=
      Measure.measurePreserving_neg volume
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
      noncentralChiSqCdf d M
        (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
          (S₁⁻¹.toEuclideanLin
            ((CFC.sqrt S).toEuclideanLin (-t) -
              (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
      TauCeti.Probability.multivariateGaussianPDFReal
        ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (-t))) 1 u
    have hneg_int := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding F E
    rw [hpre] at hneg_int
    change ∫ u in E, F u = _
    rw [← hneg_int]
    refine setIntegral_congr_fun hE fun u _ ↦ ?_
    dsimp only [F]
    have hvec : (CFC.sqrt S).toEuclideanLin (-t) -
          (1 - hStar (‖-u‖ ^ 2)) • (CFC.sqrt (S₀ + S₁)).toEuclideanLin (-u) =
        -((CFC.sqrt S).toEuclideanLin t -
          (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt (S₀ + S₁)).toEuclideanLin u) := by
      simp only [map_neg, norm_neg, smul_neg, sub_neg_eq_add]; abel
    have hpdf : TauCeti.Probability.multivariateGaussianPDFReal
          ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (-t))) 1 (-u) =
        TauCeti.Probability.multivariateGaussianPDFReal
          ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)) 1 u := by
      set m := (CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)
      rw [show (CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (-t)) = -m by
        simp [m]]
      simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, matrix_inv_one,
        toEuclideanLin_one_apply]
      congr 2; rw [show -u - -m = -(u - m) by abel, inner_neg_neg]
    rw [hvec, map_neg, map_neg, norm_neg, hpdf]

/-- Exact coverage probability identity (`eq:P_multi_ST`): under `multiBivariateLaw τ Δ S₀ S₁`,
the coverage probability of the soft-thresholding ellipsoid equals
`multiSTCoverageProb S₀ S₁ S q hStar M ((CFC.sqrt S)⁻¹.toEuclideanLin Δ)`. -/
theorem measureReal_multiSTEstimator_eq {τ Δ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    (q : ℝ) {hStar : ℝ → ℝ} (hh : Measurable hStar) (M : ℝ) :
    (multiBivariateLaw τ Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (multiSTEstimator x.1 x.2 S₀ S₁ q hStar - τ) ≤ M} =
      multiSTCoverageProb S₀ S₁ S q hStar M ((CFC.sqrt S)⁻¹.toEuclideanLin Δ) := by
  set P := precisionSum S₀ S₁
  set Q := S₀ + S₁
  have hP : P.PosDef := posDef_precisionSum h₀ h₁
  have hQ : Q.PosDef := posDef_add_cov h₀ h₁
  let Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ((CFC.sqrt P).toEuclideanLin (multiPWEstimator p.1 p.2 S₀ S₁ - τ),
      (CFC.sqrt Q)⁻¹.toEuclideanLin (p.2 - p.1))
  let mZ : EuclideanSpace ℝ (Fin d) := (CFC.sqrt P)⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)
  let mU : EuclideanSpace ℝ (Fin d) := (CFC.sqrt Q)⁻¹.toEuclideanLin Δ
  let shift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ (1 - hStar (‖u‖ ^ 2)) •
      (CFC.sqrt P)⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin ((CFC.sqrt Q).toEuclideanLin u))
  have hshift_meas : Measurable shift :=
    (measurable_const.sub (hh.comp (by fun_prop))).smul (by fun_prop)
  have hlaw := hasLaw_multiStdPW_diff_pair (τ := τ) (Δ := Δ) h₀ h₁
  let A₁ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {z | ‖z‖ ^ 2 ≤ M} ×ˢ {u | ‖u‖ ^ 2 ≤ q}
  let A₂ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | q < ‖p.2‖ ^ 2 ∧ ‖p.1 - shift p.2‖ ^ 2 ≤ M}
  have hA₁ : MeasurableSet A₁ :=
    (measurableSet_le (by fun_prop) measurable_const).prod
      (measurableSet_le (by fun_prop) measurable_const)
  have hA₂ : MeasurableSet A₂ :=
    (measurableSet_lt (f := fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q)
      (g := fun p ↦ ‖p.2‖ ^ 2) measurable_const (by fun_prop)).inter
      (measurableSet_le
        (((measurable_fst.sub (hshift_meas.comp measurable_snd)).norm).pow_const 2)
        measurable_const)
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ hp1 hp2 ↦ not_lt_of_ge hp1.2 hp2.1
  have hpre : {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      quadForm P (multiSTEstimator x.1 x.2 S₀ S₁ q hStar - τ) ≤ M} = Ψ ⁻¹' (A₁ ∪ A₂) := by
    ext ⟨t₀, t₁⟩
    simp only [mem_ofPred_eq, mem_preimage, mem_union, A₁, A₂, mem_prod, Ψ,
      quadForm_eq_norm_sq_sqrt hP.posSemidef, multiSTEstimator_eq_pw_sub]
    set u := (CFC.sqrt Q)⁻¹.toEuclideanLin (t₁ - t₀)
    by_cases hq : ‖u‖ ^ 2 ≤ q
    · simp only [hq, ↓reduceIte, zero_smul, sub_zero, not_lt.mpr hq, false_and, or_false, and_true]
    · have hlt : q < ‖u‖ ^ 2 := lt_of_not_ge hq
      have hshift_eq : (CFC.sqrt P).toEuclideanLin
            ((1 - hStar (‖u‖ ^ 2)) • (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀)) = shift u := by
        dsimp only [shift, u]
        rw [map_smul, sqrt_toEuclideanLin_inv_sqrt hQ, multiPWWeight_def,
          ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← toEuclideanLin_mul_apply,
          ← show P = precisionSum S₀ S₁ from rfl, sqrt_mul_inv hP]
      have hsub : multiPWEstimator t₀ t₁ S₀ S₁ -
            (1 - hStar (‖u‖ ^ 2)) • (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀) - τ =
          (multiPWEstimator t₀ t₁ S₀ S₁ - τ) -
            (1 - hStar (‖u‖ ^ 2)) • (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀) := by abel
      rw [ite_eq_right hq, hsub, map_sub, hshift_eq]
      simp only [hq, hlt, true_and, and_false, false_or]
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (hA₁.union hA₂),
    hlaw.map_eq, ← measureReal_def, measureReal_union hdisj hA₂]
  have h1 : ((multivariateGaussian mZ (1 : Matrix (Fin d) (Fin d) ℝ)).prod
      (multivariateGaussian mU (1 : Matrix (Fin d) (Fin d) ℝ))).real A₁ =
      noncentralChiSqCdf d M (‖mZ‖ ^ 2) * noncentralChiSqCdf d q (‖mU‖ ^ 2) := by
    rw [measureReal_prod_prod, measureReal_stdGaussian_norm_sq_le,
      measureReal_stdGaussian_norm_sq_le]
  have hE : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2} :=
    measurableSet_lt (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ q)
      (g := fun u ↦ ‖u‖ ^ 2) measurable_const (by fun_prop)
  have h2 := measureReal_prod_stdGaussian_shift_sq_le mZ mU hE hshift_meas M
  rw [h1, show ((multivariateGaussian mZ 1).prod (multivariateGaussian mU 1)).real A₂ = _ from h2,
    multiSTCoverageProb, sqrt_toEuclideanLin_inv_sqrt hS]
  congr 1
  refine setIntegral_congr_fun hE fun u _ ↦ ?_
  have hdiff : mZ - shift u = (CFC.sqrt P)⁻¹.toEuclideanLin
      (S₁⁻¹.toEuclideanLin (Δ - (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt Q).toEuclideanLin u)) := by
    simp only [mZ, shift, map_sub, map_smul]
  rw [hdiff]

/-! ### Analytic Properties and Repaired Theorem `prop:CI_multi_ST` -/

private theorem measurable_multiSTIntegrand {d : ℕ} (hd : 0 < d)
    (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ) {hStar : ℝ → ℝ} (hh : Measurable hStar)
    (M : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      noncentralChiSqCdf d M
        (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
          (S₁⁻¹.toEuclideanLin
            ((CFC.sqrt S).toEuclideanLin t -
              (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
      TauCeti.Probability.multivariateGaussianPDFReal
        ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)) 1 u) := by
  have hlin : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin v)‖ ^ 2) := by
    fun_prop
  have hsub : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (CFC.sqrt S).toEuclideanLin t -
        (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt (S₀ + S₁)).toEuclideanLin u) :=
    measurable_const.sub ((measurable_const.sub (hh.comp (by fun_prop))).smul (by fun_prop))
  exact ((continuous_noncentralChiSqCdf hd).measurable.comp
    (measurable_const.prodMk (hlin.comp hsub))).mul
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ 1)

private theorem integrableOn_multiSTIntegrand {d : ℕ} (hd : 0 < d)
    (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) {hStar : ℝ → ℝ} (hh : Measurable hStar)
    (M : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      noncentralChiSqCdf d M
        (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
          (S₁⁻¹.toEuclideanLin
            ((CFC.sqrt S).toEuclideanLin t -
              (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
      TauCeti.Probability.multivariateGaussianPDFReal
        ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)) 1 u)
      {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2} volume := by
  set mU := (CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)
  refine (integrable_multivariateGaussianPDFReal mU Matrix.PosDef.one).integrableOn.mono'
    (measurable_multiSTIntegrand hd S₀ S₁ S hh M t).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (noncentralChiSqCdf_nonneg _ _ _)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (noncentralChiSqCdf_le_one _ _ _)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg mU 1 u)

/-- Joint continuity of `multiSTCoverageProb S₀ S₁ S q hStar` in `(M, t)`. -/
theorem continuous_multiSTCoverageProb {d : ℕ} (hd : 0 < d)
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (q : ℝ) {hStar : ℝ → ℝ} (hh : Measurable hStar) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      multiSTCoverageProb S₀ S₁ S q hStar p.1 p.2) := by
  have hterm1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      noncentralChiSqCdf d p.1
          (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
            (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2))‖ ^ 2) *
        noncentralChiSqCdf d q
          (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2)‖ ^ 2)) :=
    ((continuous_noncentralChiSqCdf hd).comp (continuous_fst.prodMk (by fun_prop))).mul
      ((continuous_noncentralChiSqCdf hd).comp (continuous_const.prodMk (by fun_prop)))
  have hterm2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ u in {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2},
        noncentralChiSqCdf d p.1
          (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
            (S₁⁻¹.toEuclideanLin
              ((CFC.sqrt S).toEuclideanLin p.2 -
                (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
        TauCeti.Probability.multivariateGaussianPDFReal
          ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2)) 1 u) := by
    rw [continuous_iff_continuousAt]
    intro ⟨M₀, t₀⟩
    let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (((CFC.sqrt (S₀ + S₁))⁻¹ * CFC.sqrt S).toEuclideanLin).toContinuousLinearMap
    have hB_apply : ∀ t, B t =
        (CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t) := fun t ↦ by
      simp [B]
    set R : ℝ := ‖B t₀‖ + ‖B‖ + 1
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0
          ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) u
    have hbound_int : IntegrableOn bound {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2} volume :=
      ((integrable_multivariateGaussianPDFReal 0 (Matrix.PosDef.one.smul two_pos)).const_mul
        _).integrableOn
    refine MeasureTheory.continuousAt_of_dominated (bound := bound)
      (Eventually.of_forall fun p ↦
        (measurable_multiSTIntegrand hd S₀ S₁ S hh p.1 p.2).aestronglyMeasurable)
      ?_ hbound_int (ae_of_all _ fun u ↦ ?_)
    · filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds
        ⟨trivial, Metric.mem_ball_self zero_lt_one⟩] with p hp
      refine ae_of_all _ fun u ↦ ?_
      have hBt : ‖B p.2‖ ≤ R := by
        have h1 : ‖p.2 - t₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
        calc
          ‖B p.2‖ = ‖B t₀ + B (p.2 - t₀)‖ := by rw [← map_add, add_sub_cancel]
          _ ≤ ‖B t₀‖ + ‖B (p.2 - t₀)‖ := norm_add_le _ _
          _ ≤ ‖B t₀‖ + ‖B‖ * ‖p.2 - t₀‖ := by gcongr; exact B.le_opNorm _
          _ ≤ ‖B t₀‖ + ‖B‖ * 1 := by gcongr
          _ ≤ R := by dsimp only [R]; linarith
      rw [← hB_apply p.2, Real.norm_of_nonneg (mul_nonneg (noncentralChiSqCdf_nonneg _ _ _)
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _))]
      calc
        noncentralChiSqCdf d p.1 _ *
            TauCeti.Probability.multivariateGaussianPDFReal (B p.2) 1 u
          ≤ 1 * TauCeti.Probability.multivariateGaussianPDFReal (B p.2) 1 u :=
            mul_le_mul_of_nonneg_right (noncentralChiSqCdf_le_one _ _ _)
              (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
        _ ≤ bound u := by rw [one_mul]; exact multivariateGaussianPDFReal_le_of_norm_le hBt u
    · have hpdf : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          TauCeti.Probability.multivariateGaussianPDFReal
            ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2)) 1 u) := by
        simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]; fun_prop
      exact (((continuous_noncentralChiSqCdf hd).comp
        (continuous_fst.prodMk (by fun_prop))).mul hpdf).continuousAt
  exact hterm1.add hterm2

/-- At $M = 0$ and $d > 0$, `multiSTCoverageProb` vanishes. -/
@[simp]
theorem multiSTCoverageProb_zero_left {d : ℕ} (hd : 0 < d)
    (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) (hStar : ℝ → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    multiSTCoverageProb S₀ S₁ S q hStar 0 t = 0 := by
  simp [multiSTCoverageProb, noncentralChiSqCdf_zero_left hd]

/-- For $d > 0$, $M \mapsto \text{multiSTCoverageProb } S_0\ S_1\ S\ q\ h_q^*\ M\ t$ is strictly
increasing on $[0, \infty)$. -/
theorem strictMonoOn_multiSTCoverageProb_left {d : ℕ} (hd : 0 < d)
    (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) {hStar : ℝ → ℝ} (hh : Measurable hStar)
    (t : EuclideanSpace ℝ (Fin d)) :
    StrictMonoOn (fun M ↦ multiSTCoverageProb S₀ S₁ S q hStar M t) (Ici 0) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  unfold multiSTCoverageProb
  set l₁ := ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
    (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t))‖ ^ 2
  set l₂ := ‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2
  have h1 : noncentralChiSqCdf d M₁ l₁ * noncentralChiSqCdf d q l₂ ≤
      noncentralChiSqCdf d M₂ l₁ * noncentralChiSqCdf d q l₂ :=
    mul_le_mul_of_nonneg_right (strictMonoOn_noncentralChiSqCdf_left hd l₁ hM₁ hM₂ hlt).le
      (noncentralChiSqCdf_nonneg _ _ _)
  set E : Set (EuclideanSpace ℝ (Fin d)) := {u | q < ‖u‖ ^ 2}
  set mU := (CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)
  let f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun M u ↦
    noncentralChiSqCdf d M
      (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
        (S₁⁻¹.toEuclideanLin
          ((CFC.sqrt S).toEuclideanLin t -
            (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
    TauCeti.Probability.multivariateGaussianPDFReal mU 1 u
  have hf_int : ∀ M, IntegrableOn (f M) E volume :=
    fun M ↦ integrableOn_multiSTIntegrand hd S₀ S₁ S q hh M t
  have hdiff_pos : ∀ u, 0 < f M₂ u - f M₁ u := fun u ↦
    sub_pos.mpr (mul_lt_mul_of_pos_right (strictMonoOn_noncentralChiSqCdf_left hd _ hM₁ hM₂ hlt)
      (TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) mU u))
  have hE_ne : E.Nonempty := by
    let u₀ : EuclideanSpace ℝ (Fin d) :=
      (√(max q 0) + 1) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    refine ⟨u₀, ?_⟩
    have hnorm : ‖u₀‖ = √(max q 0) + 1 := by
      simp [u₀, norm_smul, abs_of_pos (show 0 < √(max q 0) + 1 by positivity)]
    have hsq : q < (√(max q 0) + 1) ^ 2 := by
      nlinarith [le_max_left q 0, Real.sqrt_nonneg (max q 0), Real.sq_sqrt (le_max_right q 0)]
    simpa [E, hnorm] using hsq
  have hE_pos : 0 < volume E := (isOpen_lt continuous_const (by fun_prop)).measure_pos volume hE_ne
  have hsupp : Function.support (fun u ↦ f M₂ u - f M₁ u) ∩ E = E := by
    ext u; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
    intro _; exact (hdiff_pos u).ne'
  have hint_pos : 0 < ∫ u in E, (f M₂ u - f M₁ u) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun u ↦ (hdiff_pos u).le) ((hf_int M₂).sub (hf_int M₁)), hsupp]
    exact hE_pos
  have h2 : ∫ u in E, f M₁ u < ∫ u in E, f M₂ u := by
    rw [integral_sub (hf_int M₂) (hf_int M₁)] at hint_pos; linarith
  exact add_lt_add_of_le_of_lt h1 h2

/-- Convex-hull quadratic-form bound: whenever $h_q^*(r) \in [0, 1]$ on $(q, \infty)$, the error
$\hat\tau_{\rm ST} - \tau$ is a convex combination of $\hat\tau_{\rm PW} - \tau$ and
$\hat\tau_0 - \tau$, so its Mahalanobis norm squared is bounded by the maximum of the two. -/
theorem quadForm_multiSTEstimator_le_max {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (q : ℝ) {hStar : ℝ → ℝ}
    (hh_range : ∀ r, q < r → 0 ≤ hStar r ∧ hStar r ≤ 1)
    (τ t₀ t₁ : EuclideanSpace ℝ (Fin d)) :
    quadForm (precisionSum S₀ S₁) (multiSTEstimator t₀ t₁ S₀ S₁ q hStar - τ) ≤
      max (quadForm (precisionSum S₀ S₁) (multiPWEstimator t₀ t₁ S₀ S₁ - τ))
        (quadForm (precisionSum S₀ S₁) (t₀ - τ)) := by
  have hP := (posDef_precisionSum h₀ h₁).posSemidef
  set A := (CFC.sqrt (precisionSum S₀ S₁)).toEuclideanLin
  set r := ‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2
  set θ : ℝ := if r ≤ q then (1 : ℝ) else hStar r
  have hθ : 0 ≤ θ ∧ θ ≤ 1 := by
    dsimp only [θ]; split_ifs with h
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hh_range r (lt_of_not_ge h)
  have hconv : multiSTEstimator t₀ t₁ S₀ S₁ q hStar - τ =
      (1 - θ) • (t₀ - τ) + θ • (multiPWEstimator t₀ t₁ S₀ S₁ - τ) := by
    rw [multiSTEstimator_def, multiPWEstimator_def]
    simp only [smul_sub, smul_add, sub_smul, one_smul]; abel
  rw [quadForm_eq_norm_sq_sqrt hP, quadForm_eq_norm_sq_sqrt hP, quadForm_eq_norm_sq_sqrt hP]
  set u := A (t₀ - τ); set v := A (multiPWEstimator t₀ t₁ S₀ S₁ - τ)
  have hnorm_le : ‖A (multiSTEstimator t₀ t₁ S₀ S₁ q hStar - τ)‖ ≤ max ‖v‖ ‖u‖ := by
    rw [hconv, map_add, map_smul, map_smul]
    calc ‖(1 - θ) • u + θ • v‖
      _ ≤ ‖(1 - θ) • u‖ + ‖θ • v‖ := norm_add_le _ _
      _ = (1 - θ) * ‖u‖ + θ * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2),
            Real.norm_of_nonneg hθ.1]
      _ ≤ (1 - θ) * max ‖v‖ ‖u‖ + θ * max ‖v‖ ‖u‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hθ.2))
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ.1)
      _ = max ‖v‖ ‖u‖ := by ring
  rcases le_total ‖v‖ ‖u‖ with hle | hle
  · rw [max_eq_right hle] at hnorm_le
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (le_max_right _ _)
  · rw [max_eq_left hle] at hnorm_le
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (le_max_left _ _)

/-- Minimal valid ellipsoidal radius $\hat{M}_{\rm ST}$ for the multivariate generic
soft-thresholding estimator (`Combine.tex:814`). -/
noncomputable def multiSTRadius (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (q : ℝ) (hStar : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  sInf {M : ℝ | 0 ≤ M ∧ 1 - ζ ≤
    sInf ((multiSTCoverageProb S₀ S₁ S q hStar M) ''
      {t : EuclideanSpace ℝ (Fin d) | ∀ j, |t j| ≤ b j})}

/-- Defining equation for `multiSTRadius`. -/
theorem multiSTRadius_def (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (q : ℝ) (hStar : ℝ → ℝ) (ζ : ℝ) :
    multiSTRadius S₀ S₁ S b q hStar ζ =
      sInf {M : ℝ | 0 ≤ M ∧ 1 - ζ ≤
        sInf ((multiSTCoverageProb S₀ S₁ S q hStar M) ''
          {t : EuclideanSpace ℝ (Fin d) | ∀ j, |t j| ≤ b j})} := by rfl

/-- Worst-case soft-thresholding coverage over `inBiasBox S b` equals the infimum of
`multiSTCoverageProb` over the standardized hyperrectangle $|t_j| \le b_j$, independently of
$\tau$. -/
theorem sInf_coverage_multiSTEstimator_eq {τ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    (b : EuclideanSpace ℝ (Fin d)) (q : ℝ) {hStar : ℝ → ℝ} (hh : Measurable hStar) (M : ℝ) :
    sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
      p = (multiBivariateLaw τ Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (multiSTEstimator x.1 x.2 S₀ S₁ q hStar - τ) ≤ M}} =
      sInf ((multiSTCoverageProb S₀ S₁ S q hStar M) ''
        {t : EuclideanSpace ℝ (Fin d) | ∀ j, |t j| ≤ b j}) := by
  congr 1; ext p; simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨Δ, hΔ, rfl⟩
    exact ⟨(CFC.sqrt S)⁻¹.toEuclideanLin Δ, inBiasBox_def _ _ _ ▸ hΔ,
      (measureReal_multiSTEstimator_eq h₀ h₁ hS q hh M).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(CFC.sqrt S).toEuclideanLin t, (inBiasBox_sqrt_iff hS b t).mpr ht, ?_⟩
    rw [measureReal_multiSTEstimator_eq h₀ h₁ hS q hh M, inv_sqrt_toEuclideanLin_sqrt hS]

/-- Repaired Theorem `prop:CI_multi_ST`: $\hat{M}_{\rm ST}$ is the unique nonnegative solution to
the worst-case hyperrectangle coverage equation
$\inf_{|\Sigma^{-1/2}\Delta| \le b} \mathrm{P}_\Delta((\hat\tau_{\rm ST} - \tau)^\top
(\Sigma_0^{-1} + \Sigma_1^{-1}) (\hat\tau_{\rm ST} - \tau) \le M) = 1 - \zeta$,
and yields the minimal valid ellipsoidal confidence region. -/
theorem prop_CI_multi_ST {d : ℕ} (hd : 0 < d) {τ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j) (q : ℝ)
    {hStar : ℝ → ℝ} (hh : Measurable hStar)
    (hh_range : ∀ r, q < r → 0 ≤ hStar r ∧ hStar r ≤ 1)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    0 < multiSTRadius S₀ S₁ S b q hStar ζ ∧
    sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
      p = (multiBivariateLaw τ Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (multiSTEstimator x.1 x.2 S₀ S₁ q hStar - τ) ≤
            multiSTRadius S₀ S₁ S b q hStar ζ}} = 1 - ζ ∧
    (∀ M : ℝ, (0 ≤ M ∧
      sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
        p = (multiBivariateLaw τ Δ S₀ S₁).real
          {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            quadForm (precisionSum S₀ S₁)
              (multiSTEstimator x.1 x.2 S₀ S₁ q hStar - τ) ≤ M}} = 1 - ζ) ↔
      M = multiSTRadius S₀ S₁ S b q hStar ζ) ∧
    IsValidMultiCI τ S₀ S₁ S b ζ
      (fun t₀ t₁ ↦ multiSTEstimator t₀ t₁ S₀ S₁ q hStar)
      (fun b' ζ' _ _ ↦ {h : EuclideanSpace ℝ (Fin d) |
        quadForm (precisionSum S₀ S₁) h ≤ multiSTRadius S₀ S₁ S b' q hStar ζ'}) ∧
    (∀ M : ℝ,
      IsValidMultiCI τ S₀ S₁ S b ζ
        (fun t₀ t₁ ↦ multiSTEstimator t₀ t₁ S₀ S₁ q hStar)
        (fun _ _ _ _ ↦ {h : EuclideanSpace ℝ (Fin d) | quadForm (precisionSum S₀ S₁) h ≤ M}) ↔
      multiSTRadius S₀ S₁ S b q hStar ζ ≤ M) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := {t | ∀ j, |t j| ≤ b j}
  have hK : IsCompact K := isCompact_stdBiasBox b
  have hKne : K.Nonempty := ⟨0, fun j ↦ by simpa using hb j⟩
  let g : ℝ → ℝ := fun M ↦ sInf {p : ℝ | ∃ t ∈ K, p = multiSTCoverageProb S₀ S₁ S q hStar M t}
  have hg_img : ∀ M, sInf ((multiSTCoverageProb S₀ S₁ S q hStar M) '' K) = g M := fun M ↦ by
    congr 1; ext p; simp [mem_image, eq_comm]
  have hg_eq : ∀ (τ' : EuclideanSpace ℝ (Fin d)) (M : ℝ),
      sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
        p = (multiBivariateLaw τ' Δ S₀ S₁).real
          {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            quadForm (precisionSum S₀ S₁)
              (multiSTEstimator x.1 x.2 S₀ S₁ q hStar - τ') ≤ M}} = g M :=
    fun τ' M ↦ (sInf_coverage_multiSTEstimator_eq h₀ h₁ hS b q hh M).trans (hg_img M)
  have hrad_eq : multiSTRadius S₀ S₁ S b q hStar ζ = sInf {M : ℝ | 0 ≤ M ∧ 1 - ζ ≤ g M} := by
    unfold multiSTRadius; congr 1; ext M
    change 0 ≤ M ∧ 1 - ζ ≤ sInf ((multiSTCoverageProb S₀ S₁ S q hStar M) '' K) ↔
      0 ≤ M ∧ 1 - ζ ≤ g M
    rw [hg_img M]
  have hg_cont : Continuous g :=
    continuous_sInf_compact hK hKne (continuous_multiSTCoverageProb hd q hh)
  have hg_zero_of : ∀ M, (∀ t, multiSTCoverageProb S₀ S₁ S q hStar M t = 0) → g M = 0 :=
    fun M h0 ↦ by
      have hset : {p : ℝ | ∃ t ∈ K, p = multiSTCoverageProb S₀ S₁ S q hStar M t} = {0} := by
        ext p; simp only [mem_ofPred_eq, mem_singleton_iff, h0]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨0, fun j ↦ by simpa using hb j, h⟩⟩
      rw [show g M = sInf _ from rfl, hset, csInf_singleton]
  have hg0 : g 0 = 0 := hg_zero_of 0 (multiSTCoverageProb_zero_left hd S₀ S₁ S q hStar)
  have hg_mono : StrictMonoOn g (Ici 0) := by
    intro M₁ hM₁ M₂ hM₂ hlt
    have hcont : ∀ M, ContinuousOn (multiSTCoverageProb S₀ S₁ S q hStar M) K := fun M ↦
      ((continuous_multiSTCoverageProb hd q hh).comp
        (continuous_const.prodMk continuous_id)).continuousOn
    rcases hK.exists_isMinOn hKne (hcont M₂) with ⟨t₂, ht₂, hmin₂⟩
    have hgM₂ : g M₂ = multiSTCoverageProb S₀ S₁ S q hStar M₂ t₂ :=
      le_antisymm (csInf_le ⟨_, by rintro _ ⟨_, hu, rfl⟩; exact hmin₂ hu⟩ ⟨t₂, ht₂, rfl⟩)
        (le_csInf ⟨_, t₂, ht₂, rfl⟩ (by rintro _ ⟨_, hu, rfl⟩; exact hmin₂ hu))
    rcases hK.exists_isMinOn hKne (hcont M₁) with ⟨t₁, _, hmin₁⟩
    have hle₁ : g M₁ ≤ multiSTCoverageProb S₀ S₁ S q hStar M₁ t₂ :=
      csInf_le ⟨_, by rintro _ ⟨_, hu, rfl⟩; exact hmin₁ hu⟩ ⟨t₂, ht₂, rfl⟩
    exact hle₁.trans_lt
      (hgM₂ ▸ strictMonoOn_multiSTCoverageProb_left hd S₀ S₁ S q hh t₂ hM₁ hM₂ hlt)
  have hg_top : Tendsto g atTop (𝓝 1) := by
    let ν : Measure ℝ :=
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S₀).map (quadForm (precisionSum S₀ S₁))
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_quadForm (precisionSum S₀ S₁)).measurable.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure d
        (multiPWMaxNoncentrality S₀ S₁ S b)) :=
      TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (Nat.cast_nonneg d) _
    let lb : ℝ → ℝ := fun M ↦
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure d
        (multiPWMaxNoncentrality S₀ S₁ S b)) M + cdf ν M - 1
    have hlb_tendsto : Tendsto lb atTop (𝓝 1) := by
      have h3 := ((tendsto_cdf_atTop (TauCeti.Probability.noncentralChiSquaredMeasure d
        (multiPWMaxNoncentrality S₀ S₁ S b))).add (tendsto_cdf_atTop ν)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      simpa only [lb, show (1 : ℝ) + 1 - 1 = 1 by norm_num] using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlb_tendsto tendsto_const_nhds (fun M ↦ ?_)
      (fun M ↦ ?_)
    · rw [← hg_eq 0 M]
      refine le_csInf ⟨_, 0, inBiasBox_zero hb, rfl⟩ ?_
      rintro _ ⟨Δ, hΔ, rfl⟩
      exact coverage_ge_union_bound (τ := 0)
        (est := fun t₀ t₁ ↦ multiSTEstimator t₀ t₁ S₀ S₁ q hStar) h₀ h₁ hS hb hΔ
        (fun t₀ t₁ ↦ quadForm_multiSTEstimator_le_max h₀ h₁ q hh_range 0 t₀ t₁) M
    · rw [← hg_eq 0 M]
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨0, inBiasBox_zero hb, rfl⟩) ?_
      · rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg
      · rw [measureReal_def]
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top
          (prob_le_one (μ := multiBivariateLaw 0 0 S₀ S₁))
  rcases sInf_Ici_eq_unique_root hg_cont hg_mono hg0 hg_top (sub_pos.mpr hζ1) (by linarith) with
    ⟨hpos, heq, huniq, hge_iff⟩
  rw [← hrad_eq] at hpos heq huniq hge_iff
  have hvalid_iff : ∀ M : ℝ,
      IsValidMultiCI τ S₀ S₁ S b ζ (fun t₀ t₁ ↦ multiSTEstimator t₀ t₁ S₀ S₁ q hStar)
        (fun _ _ _ _ ↦ {h : EuclideanSpace ℝ (Fin d) | quadForm (precisionSum S₀ S₁) h ≤ M}) ↔
      multiSTRadius S₀ S₁ S b q hStar ζ ≤ M := fun M ↦ by
    rw [IsValidMultiCI_def]; simp only [mem_ofPred_eq]; rw [hg_eq τ]
    refine ⟨fun hle ↦ ?_, fun hle ↦ ((hge_iff M).mpr hle).2⟩
    by_cases hM0 : 0 ≤ M
    · exact (hge_iff M).mp ⟨hM0, hle⟩
    · exfalso; push Not at hM0
      have hzero : g M = 0 := hg_zero_of M fun t ↦ by
        simp [multiSTCoverageProb, noncentralChiSqCdf_def,
          TauCeti.Probability.cdf_noncentralChiSquaredMeasure_of_neg _ hM0]
      linarith
  refine ⟨hpos, (hg_eq τ _).trans heq, fun M ↦ (by rw [hg_eq τ]; exact huniq M), ?_, hvalid_iff⟩
  rw [IsValidMultiCI_def]; simp only [mem_ofPred_eq]; rw [hg_eq τ, heq]

/-! ### Shared Identity-Covariance Algebraic Helpers for Erratum #1 Counterexamples -/

private theorem precisionSum_one_one :
    precisionSum (1 : Matrix (Fin d) (Fin d) ℝ) 1 = (1 + 1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [precisionSum_def, matrix_inv_one]

private theorem sqrt_one_matrix : CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h := sqrt_smul_one (d := d) zero_le_one
  rwa [one_smul, Real.sqrt_one, one_smul] at h

private theorem sqrt_one_apply (v : EuclideanSpace ℝ (Fin d)) :
    (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = v := by
  rw [sqrt_one_matrix, toEuclideanLin_one_apply]

private theorem inv_sqrt_one_apply (v : EuclideanSpace ℝ (Fin d)) :
    (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin v = v := by
  rw [sqrt_one_matrix, matrix_inv_one, toEuclideanLin_one_apply]

private theorem sqrt_two_one_apply (v : EuclideanSpace ℝ (Fin d)) :
    (CFC.sqrt (1 + 1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = √2 • v := by
  rw [show (1 + 1 : Matrix (Fin d) (Fin d) ℝ) = (2 : ℝ) • 1 by rw [two_smul],
    sqrt_smul_one (by norm_num), map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]

private theorem inv_sqrt_two_one_apply (v : EuclideanSpace ℝ (Fin d)) :
    (CFC.sqrt (1 + 1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin v = (√2)⁻¹ • v := by
  rw [show (1 + 1 : Matrix (Fin d) (Fin d) ℝ) = (2 : ℝ) • 1 by rw [two_smul],
    sqrt_smul_one (by norm_num), inv_smul_one (Real.sqrt_pos.mpr two_pos).ne',
    map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]

private theorem norm_sq_inv_sqrt_two_one (v : EuclideanSpace ℝ (Fin d)) :
    ‖(CFC.sqrt (1 + 1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 / 2 := by
  rw [inv_sqrt_two_one_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    mul_pow, inv_pow, Real.sq_sqrt (by norm_num), inv_mul_eq_div]

/-! ### Erratum #1 Counterexample 1A: Failure of Vertex Attainment ($d = 1$) -/

private theorem integrable_stdNormalPdf_aux : Integrable stdNormalPdf := by
  rw [show stdNormalPdf = gaussianPDFReal 0 1 from funext stdNormalPdf_def]
  exact integrable_gaussianPDFReal 0 1

private theorem noncentralChiSqCdf_one_eq_foldedNormalProb {M : ℝ} (hM : 0 ≤ M) (μ : ℝ) :
    noncentralChiSqCdf 1 M (μ ^ 2) = foldedNormalProb (√M) μ := by
  let m : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ μ
  have hnorm : ‖m‖ ^ 2 = μ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [m]
  rw [← hnorm, ← measureReal_stdGaussian_norm_sq_le m M]
  have hmap : (multivariateGaussian m (1 : Matrix (Fin 1) (Fin 1) ℝ)).map
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) = gaussianReal μ 1 := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
    have hm : (fun i : Fin 1 ↦ (gaussianReal (m i) 1 : Measure ℝ)) =
        fun _ : Fin 1 ↦ gaussianReal μ 1 := funext fun i ↦ by simp [m]
    rw [hm]
    exact (MeasureTheory.measurePreserving_funUnique (gaussianReal μ 1) (Fin 1)).map_eq
  have hpre : {z : EuclideanSpace ℝ (Fin 1) | ‖z‖ ^ 2 ≤ M} =
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ⁻¹' {x : ℝ | |x| ≤ √M} := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, EuclideanSpace.real_norm_sq_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    conv_lhs => rw [← sq_abs (z 0), ← Real.sq_sqrt hM]
    exact sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg M)
  rw [hpre, ← map_measureReal_apply (by fun_prop)
    (measurableSet_le continuous_abs.measurable measurable_const), hmap,
    measureReal_abs_le_gaussianReal_one μ (Real.sqrt_nonneg M)]

private theorem multivariateGaussianPDFReal_one_eq_stdNormalPdf (m u : ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 fun _ : Fin 1 ↦ m) 1 (WithLp.toLp 2 fun _ : Fin 1 ↦ u) =
      stdNormalPdf (u - m) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, stdNormalPdf_def, gaussianPDFReal]
  dsimp only
  rw [matrix_inv_one, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
    sub_zero, NNReal.coe_one]
  congr 1
  rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow]

private theorem setIntegral_fin1_eq {s : Set ℝ} (hs : MeasurableSet s)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ u in {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ s}, f u =
      ∫ x in s, f (WithLp.toLp 2 fun _ ↦ x) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 1))).symm
  have hpre : e.symm ⁻¹' {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ s} = s := by ext x; simp [e]
  have h := hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding f
    {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ s}
  rw [hpre] at h; rw [← h]
  refine setIntegral_congr_fun hs fun x _ ↦ ?_
  have he : e.symm x = WithLp.toLp 2 fun _ : Fin 1 ↦ x := by ext j; fin_cases j; simp [e]
  rw [he]

private theorem multiSTCoverageProb_dim1_one_eq (q : ℝ) (hStar : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (t : ℝ) :
    multiSTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 q hStar M (WithLp.toLp 2 fun _ ↦ t) =
      foldedNormalProb (√M) (t / √2) * noncentralChiSqCdf 1 q ((t / √2) ^ 2) +
      ∫ u in {u : ℝ | q < u ^ 2},
        foldedNormalProb (√M) (t / √2 - (1 - hStar (u ^ 2)) * u) * stdNormalPdf (u - t / √2) := by
  set I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  unfold multiSTCoverageProb
  rw [precisionSum_one_one, matrix_inv_one, toEuclideanLin_one_apply, sqrt_one_apply]
  have hsq : ‖(CFC.sqrt (I₁ + I₁))⁻¹.toEuclideanLin (WithLp.toLp 2 fun _ ↦ t)‖ ^ 2 =
      (t / √2) ^ 2 := by
    rw [norm_sq_inv_sqrt_two_one, EuclideanSpace.real_norm_sq_eq]
    simp [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq, noncentralChiSqCdf_one_eq_foldedNormalProb hM]
  congr 1
  have hset : {u : EuclideanSpace ℝ (Fin 1) | q < ‖u‖ ^ 2} =
      {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ {x : ℝ | q < x ^ 2}} := by
    ext u; simp [EuclideanSpace.real_norm_sq_eq]
  rw [hset, setIntegral_fin1_eq (measurableSet_lt measurable_const (by fun_prop))]
  refine setIntegral_congr_fun (measurableSet_lt measurable_const (by fun_prop)) fun u _ ↦ ?_
  have hunorm : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ u)‖ ^ 2 = u ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp
  have hmean : (CFC.sqrt (I₁ + I₁))⁻¹.toEuclideanLin (WithLp.toLp 2 fun _ ↦ t) =
      WithLp.toLp 2 fun _ : Fin 1 ↦ t / √2 := by
    ext j; fin_cases j; rw [inv_sqrt_two_one_apply]; simp [div_eq_inv_mul]
  have hshift : ‖(CFC.sqrt (I₁ + I₁))⁻¹.toEuclideanLin
      (I₁.toEuclideanLin ((WithLp.toLp 2 fun _ ↦ t) -
        (1 - hStar (‖(WithLp.toLp 2 fun _ : Fin 1 ↦ u)‖ ^ 2)) •
          (CFC.sqrt (I₁ + I₁)).toEuclideanLin (WithLp.toLp 2 fun _ ↦ u)))‖ ^ 2 =
      (t / √2 - (1 - hStar (u ^ 2)) * u) ^ 2 := by
    rw [toEuclideanLin_one_apply, hunorm, sqrt_two_one_apply, inv_sqrt_two_one_apply,
      EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    congr 1; have hne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'; field_simp
  rw [hshift, hmean, noncentralChiSqCdf_one_eq_foldedNormalProb hM,
    multivariateGaussianPDFReal_one_eq_stdNormalPdf]

private theorem integral_foldedNormalProb_shift_eq {M : ℝ} (hM : 0 ≤ M) (θ : ℝ) :
    ∫ u : ℝ, foldedNormalProb (√M) (θ - u) * stdNormalPdf (u - θ) =
      foldedNormalProb (√(M / 2)) 0 := by
  let Δ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ √2 * θ
  have hpt := measureReal_multiPTEstimator_eq (τ := 0) (Δ := Δ)
    (S₀ := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (S₁ := 1) (S := 1)
    Matrix.PosDef.one Matrix.PosDef.one Matrix.PosDef.one (-1) M
  have hEST : ∀ t₀ t₁ : EuclideanSpace ℝ (Fin 1),
      multiPTEstimator t₀ t₁ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (-1) = t₀ := fun t₀ t₁ ↦ by
    have hnot : ¬ ‖(CFC.sqrt (1 + 1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin
        (t₁ - t₀)‖ ^ 2 ≤ -1 := by
      push Not; linarith [sq_nonneg
        ‖(CFC.sqrt (1 + 1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin (t₁ - t₀)‖]
    rw [multiPTEstimator_def, ite_eq_right hnot, add_zero]
  have hLHS : (multiBivariateLaw 0 Δ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1).real
      {x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        quadForm (precisionSum 1 1) (multiPTEstimator x.1 x.2 1 1 (-1) - 0) ≤ M} =
      foldedNormalProb (√(M / 2)) 0 := by
    have hset : {x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        quadForm (precisionSum 1 1) (multiPTEstimator x.1 x.2 1 1 (-1) - 0) ≤ M} =
        Prod.fst ⁻¹' {v : EuclideanSpace ℝ (Fin 1) | ‖v‖ ^ 2 ≤ M / 2} := by
      ext ⟨t₀, t₁⟩
      simp only [mem_ofPred_eq, mem_preimage, hEST, sub_zero, precisionSum_one_one]
      rw [quadForm_eq_norm_sq_sqrt (Matrix.PosDef.one.add Matrix.PosDef.one).posSemidef,
        sqrt_two_one_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        mul_pow, Real.sq_sqrt (by norm_num)]
      constructor <;> intro h <;> linarith
    rw [hset, multiBivariateLaw_def,
      ← map_measureReal_apply measurable_fst (measurableSet_le (by fun_prop) measurable_const),
      MeasureTheory.measurePreserving_fst.map_eq, measureReal_stdGaussian_norm_sq_le,
      show ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = (0 : ℝ) ^ 2 by simp,
      noncentralChiSqCdf_one_eq_foldedNormalProb (by linarith)]
  rw [hLHS, inv_sqrt_one_apply, ← multiSTCoverageProb_zero_eq_multiPTCoverageProb,
    multiSTCoverageProb_dim1_one_eq (-1) (fun _ ↦ 0) hM (√2 * θ)] at hpt
  have hdiv : √2 * θ / √2 = θ := by
    have hne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'; field_simp
  have hneg : noncentralChiSqCdf 1 (-1) (θ ^ 2) = 0 := by
    rw [noncentralChiSqCdf_def]
    exact TauCeti.Probability.cdf_noncentralChiSquaredMeasure_of_neg _ (by norm_num)
  have huniv : {u : ℝ | (-1 : ℝ) < u ^ 2} = univ := by
    ext u; simp only [mem_ofPred_eq, mem_univ, iff_true]; linarith [sq_nonneg u]
  rw [hdiv, hneg, mul_zero, zero_add, huniv, Measure.restrict_univ] at hpt
  simpa only [sub_zero, one_mul] using hpt.symm

private theorem hasDerivAt_stdNormalPdf (x : ℝ) :
    HasDerivAt stdNormalPdf (-x * stdNormalPdf x) x := by
  have heq : stdNormalPdf = fun y ↦ (√(2 * π))⁻¹ * Real.exp (-(y ^ 2) / 2) := funext fun y ↦ by
    rw [stdNormalPdf_def, gaussianPDFReal]; simp
  rw [heq]
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-x) x :=
    ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2) / 2)) (Real.exp (-(x ^ 2) / 2) * (-x)) x :=
    (Real.hasDerivAt_exp _).comp x h1
  exact (h2.const_mul (√(2 * π))⁻¹).congr_deriv (by ring)

private theorem strictAntiOn_mul_stdNormalPdf :
    StrictAntiOn (fun x : ℝ ↦ x * stdNormalPdf x) (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    (continuous_id.mul continuous_stdNormalPdf).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  have hd : HasDerivAt (fun y : ℝ ↦ y * stdNormalPdf y) ((1 - x ^ 2) * stdNormalPdf x) x :=
    ((hasDerivAt_id x).mul (hasDerivAt_stdNormalPdf x)).congr_deriv (by simp; ring)
  rw [hd.deriv]
  exact mul_neg_of_neg_of_pos (by nlinarith) (stdNormalPdf_pos x)

private theorem strictMonoOn_deriv_foldedNormalProb {L : ℝ} (hL : 0 < L) :
    StrictMonoOn (fun m : ℝ ↦ stdNormalPdf (L + m) - stdNormalPdf (L - m)) (Ici (L + 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (L + 1))
    ((continuous_stdNormalPdf.comp (continuous_const.add continuous_id)).sub
      (continuous_stdNormalPdf.comp (continuous_const.sub continuous_id))).continuousOn
    fun m hm ↦ ?_
  rw [interior_Ici, mem_Ioi] at hm
  have h1 : HasDerivAt (fun y : ℝ ↦ stdNormalPdf (L + y)) (-(L + m) * stdNormalPdf (L + m)) m :=
    ((hasDerivAt_stdNormalPdf (L + m)).comp m ((hasDerivAt_id m).const_add L)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ stdNormalPdf (L - y)) ((L - m) * stdNormalPdf (L - m)) m :=
    ((hasDerivAt_stdNormalPdf (L - m)).comp m ((hasDerivAt_id m).const_sub L)).congr_deriv (by ring)
  have hd : HasDerivAt (fun y : ℝ ↦ stdNormalPdf (L + y) - stdNormalPdf (L - y))
      (-(L + m) * stdNormalPdf (L + m) - (L - m) * stdNormalPdf (L - m)) m := h1.sub h2
  rw [hd.deriv]
  have hneg : stdNormalPdf (L - m) = stdNormalPdf (m - L) := by
    rw [← stdNormalPdf_neg]; congr 1; ring
  have hlt := strictAntiOn_mul_stdNormalPdf
    (show (1 : ℝ) ≤ m - L by linarith) (show (1 : ℝ) ≤ m + L by linarith) (by linarith)
  rw [hneg, add_comm L m]; linarith

private theorem foldedNormalProb_convex_diff_lt {L : ℝ} (hL : 0 < L) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    foldedNormalProb L (L + 2) - foldedNormalProb L (L + 2 + u) <
      foldedNormalProb L (L + 2 - u) - foldedNormalProb L (L + 2) := by
  set θ := L + 2
  let f : ℝ → ℝ := fun s ↦ foldedNormalProb L (θ - s) + foldedNormalProb L (θ + s)
  have hf_mono : StrictMonoOn f (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      ((continuous_foldedNormalProb.comp
        (continuous_const.prodMk (continuous_const.sub continuous_id))).add
        (continuous_foldedNormalProb.comp
          (continuous_const.prodMk (continuous_const.add continuous_id)))).continuousOn
      fun s hs ↦ ?_
    rw [interior_Icc, mem_Ioo] at hs
    have h1 : HasDerivAt (fun y : ℝ ↦ foldedNormalProb L (θ - y))
        (-(stdNormalPdf (L + (θ - s)) - stdNormalPdf (L - (θ - s)))) s :=
      ((hasDerivAt_foldedNormalProb_right L (θ - s)).comp s
        ((hasDerivAt_id s).const_sub θ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ foldedNormalProb L (θ + y))
        (stdNormalPdf (L + (θ + s)) - stdNormalPdf (L - (θ + s))) s :=
      ((hasDerivAt_foldedNormalProb_right L (θ + s)).comp s
        ((hasDerivAt_id s).const_add θ)).congr_deriv (by ring)
    have hd : HasDerivAt f
        (-(stdNormalPdf (L + (θ - s)) - stdNormalPdf (L - (θ - s))) +
          (stdNormalPdf (L + (θ + s)) - stdNormalPdf (L - (θ + s)))) s := h1.add h2
    rw [hd.deriv]
    have hlt := strictMonoOn_deriv_foldedNormalProb hL
      (show L + 1 ≤ θ - s by dsimp only [θ]; linarith [hs.2])
      (show L + 1 ≤ θ + s by dsimp only [θ]; linarith [hs.1]) (by linarith [hs.1])
    linarith
  have hlt := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨hu0.le, hu1⟩ hu0
  dsimp only [f] at hlt; simp only [sub_zero, add_zero] at hlt; linarith

private theorem multiPTCoverageProb_dim1_lt_limit {M : ℝ} (hM : 0 < M) :
    multiPTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 M
        (WithLp.toLp 2 fun _ ↦ √2 * (√M + 2)) <
      foldedNormalProb (√(M / 2)) 0 := by
  set L := √M
  have hL : 0 < L := Real.sqrt_pos.mpr hM
  set θ := L + 2
  have hdiv : √2 * θ / √2 = θ := by
    have hne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'; field_simp
  rw [← multiSTCoverageProb_zero_eq_multiPTCoverageProb,
    multiSTCoverageProb_dim1_one_eq 1 (fun _ ↦ 0) hM.le (√2 * θ), hdiv]
  simp only [sub_zero, one_mul]
  let g : ℝ → ℝ := fun u ↦ foldedNormalProb L (θ - u) * stdNormalPdf (u - θ)
  have hpdf_int : Integrable (fun u : ℝ ↦ stdNormalPdf (u - θ)) :=
    integrable_stdNormalPdf_aux.comp_sub_right θ
  have hg_int : Integrable g := hpdf_int.mono'
    ((continuous_foldedNormalProb.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))).mul
      (continuous_stdNormalPdf.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (foldedNormalProb_nonneg hL.le _)
        (stdNormalPdf_pos _).le)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (foldedNormalProb_lt_one L (θ - u)).le (stdNormalPdf_pos _).le)
  have hsplit : ∫ u : ℝ, g u =
      (∫ u in Icc (-1 : ℝ) 1, g u) + ∫ u in {u : ℝ | (1 : ℝ) < u ^ 2}, g u := by
    have hunion : Icc (-1 : ℝ) 1 ∪ {u : ℝ | (1 : ℝ) < u ^ 2} = univ := by
      ext u; simp only [mem_union, mem_Icc, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h : u ^ 2 ≤ 1
      · exact Or.inl (abs_le.mp (by nlinarith [sq_abs u, abs_nonneg u]))
      · exact Or.inr (lt_of_not_ge h)
    have hdisj : Disjoint (Icc (-1 : ℝ) 1) {u : ℝ | (1 : ℝ) < u ^ 2} :=
      Set.disjoint_left.mpr fun u h1 h2 ↦ by
        have habs : |u| ≤ 1 := abs_le.mpr h1
        exact not_lt_of_ge (show u ^ 2 ≤ 1 by nlinarith [sq_abs u, abs_nonneg u]) h2
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj (measurableSet_lt measurable_const (by fun_prop))
        hg_int.integrableOn hg_int.integrableOn]
  have hterm1 : noncentralChiSqCdf 1 1 (θ ^ 2) = ∫ u in Icc (-1 : ℝ) 1, stdNormalPdf (u - θ) := by
    rw [noncentralChiSqCdf_one_eq_foldedNormalProb zero_le_one, Real.sqrt_one,
      ← measureReal_abs_le_gaussianReal_one θ zero_le_one,
      show {x : ℝ | |x| ≤ 1} = Icc (-1 : ℝ) 1 by ext x; simp [abs_le],
      measureReal_def, gaussianReal_apply_eq_integral θ one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
        fun x _ ↦ gaussianPDFReal_nonneg θ 1 x)]
    exact setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by
      rw [stdNormalPdf_def, gaussianPDFReal, gaussianPDFReal]; simp
  let h : ℝ → ℝ := fun u ↦
    (foldedNormalProb L θ - foldedNormalProb L (θ - u)) * stdNormalPdf (u - θ)
  have hconst_int : IntegrableOn (fun u : ℝ ↦ foldedNormalProb L θ * stdNormalPdf (u - θ))
      (Icc (-1 : ℝ) 1) volume := (hpdf_int.const_mul _).integrableOn
  have hh_int : IntegrableOn h (Icc (-1 : ℝ) 1) volume :=
    (hconst_int.sub hg_int.integrableOn).congr_fun
      (fun u _ ↦ by dsimp only [Pi.sub_apply, h, g]; ring) measurableSet_Icc
  have hdiff_eq :
      foldedNormalProb L θ * noncentralChiSqCdf 1 1 (θ ^ 2) +
        (∫ u in {u : ℝ | (1 : ℝ) < u ^ 2}, g u) - foldedNormalProb (√(M / 2)) 0 =
      ∫ u in Icc (-1 : ℝ) 1, h u := by
    rw [← integral_foldedNormalProb_shift_eq hM.le θ, hsplit, hterm1, ← integral_const_mul]
    have hsub : (∫ u in Icc (-1 : ℝ) 1, foldedNormalProb L θ * stdNormalPdf (u - θ)) -
        ∫ u in Icc (-1 : ℝ) 1, g u = ∫ u in Icc (-1 : ℝ) 1, h u := by
      rw [← integral_sub hconst_int hg_int.integrableOn]
      exact setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by dsimp only [h, g]; ring
    linarith
  suffices hneg : ∫ u in Icc (-1 : ℝ) 1, h u < 0 by linarith
  have hpre_Ioo : (fun u : ℝ ↦ -u) ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hpos_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume :=
    hh_int.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))
  have hneg_int : IntegrableOn (fun u ↦ h (-u)) (Ioo (0 : ℝ) 1) volume := by
    rw [← hpre_Ioo]
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
      (hh_int.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))))
  have hpair : ∫ u in Icc (-1 : ℝ) 1, h u = ∫ u in Ioo (0 : ℝ) 1, (h u + h (-u)) := by
    have hdisj : Disjoint (Icc (-1 : ℝ) 0) (Ioc (0 : ℝ) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    rw [← Icc_union_Ioc_eq_Icc (b := (0 : ℝ)) (by norm_num) (by norm_num),
      setIntegral_union hdisj measurableSet_Ioc
        (hh_int.mono_set (Icc_subset_Icc_right (by norm_num)))
        (hh_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))),
      integral_Icc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      ← hpre_Ioo, ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding,
      hpre_Ioo, add_comm, ← integral_add hpos_int hneg_int]
  rw [hpair]
  have hpt_neg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < -(h u + h (-u)) := fun u ⟨hu0, hu1⟩ ↦ by
    have hA_gt_B := foldedNormalProb_convex_diff_lt hL hu0 hu1.le
    have hB_pos : 0 < foldedNormalProb L θ - foldedNormalProb L (θ + u) :=
      sub_pos.mpr (strictAntiOn_foldedNormalProb_Ici hL
        (show (0 : ℝ) ≤ θ by dsimp only [θ]; linarith)
        (show (0 : ℝ) ≤ θ + u by dsimp only [θ]; linarith) (by linarith))
    have hpdf_lt : stdNormalPdf (-u - θ) < stdNormalPdf (u - θ) := by
      refine stdNormalPdf_lt_of_abs_lt ?_
      rw [abs_of_neg (show u - θ < 0 by dsimp only [θ]; linarith),
        abs_of_neg (show -u - θ < 0 by dsimp only [θ]; linarith)]
      linarith
    have hprod_lt := mul_lt_mul hA_gt_B hpdf_lt.le (stdNormalPdf_pos _) (by linarith)
    dsimp only [h]; rw [sub_neg_eq_add]; linarith
  have hpos_neg : 0 < ∫ u in Ioo (0 : ℝ) 1, -(h u + h (-u)) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun u hu ↦ (hpt_neg u hu).le))
      (hpos_int.add hneg_int).neg]
    have hsupp : Function.support (fun u ↦ -(h u + h (-u))) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext u; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      exact fun hu ↦ (hpt_neg u hu).ne'
    rw [hsupp, Real.volume_Ioo]; simp
  rw [integral_neg] at hpos_neg; linarith

private theorem tendsto_multiSTCoverageProb_exp_atTop {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    Tendsto (fun c : ℝ ↦ multiSTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1
        (fun r ↦ Real.exp (-c * (r - 1))) M (WithLp.toLp 2 fun _ ↦ t))
      atTop (𝓝 (multiPTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 M
        (WithLp.toLp 2 fun _ ↦ t))) := by
  rw [← multiSTCoverageProb_zero_eq_multiPTCoverageProb,
    multiSTCoverageProb_dim1_one_eq 1 (fun _ ↦ 0) hM t]
  have heq : (fun c : ℝ ↦ multiSTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1
        (fun r ↦ Real.exp (-c * (r - 1))) M (WithLp.toLp 2 fun _ ↦ t)) =
      fun c ↦ foldedNormalProb (√M) (t / √2) * noncentralChiSqCdf 1 1 ((t / √2) ^ 2) +
        ∫ u in {u : ℝ | (1 : ℝ) < u ^ 2},
          foldedNormalProb (√M) (t / √2 - (1 - Real.exp (-c * (u ^ 2 - 1))) * u) *
            stdNormalPdf (u - t / √2) :=
    funext fun c ↦ multiSTCoverageProb_dim1_one_eq 1 (fun r ↦ Real.exp (-c * (r - 1))) hM t
  rw [heq]
  refine tendsto_const_nhds.add ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun u : ℝ ↦ stdNormalPdf (u - t / √2))
    (Eventually.of_forall fun c ↦
      ((continuous_foldedNormalProb.comp (continuous_const.prodMk (by fun_prop))).mul
        (continuous_stdNormalPdf.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (Eventually.of_forall fun c ↦ ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (foldedNormalProb_nonneg (Real.sqrt_nonneg M) _)
        (stdNormalPdf_pos _).le)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (foldedNormalProb_lt_one (√M) _).le (stdNormalPdf_pos _).le)
    (integrable_stdNormalPdf_aux.comp_sub_right (t / √2)).integrableOn ?_
  rw [ae_restrict_iff' (measurableSet_lt measurable_const (by fun_prop))]
  refine ae_of_all _ fun u hu ↦ ?_
  have hexp : Tendsto (fun c : ℝ ↦ Real.exp (-c * (u ^ 2 - 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (by
      simpa [neg_mul] using Tendsto.atTop_mul_const (sub_pos.mpr hu) tendsto_id)
  have harg : Tendsto (fun c : ℝ ↦ t / √2 - (1 - Real.exp (-c * (u ^ 2 - 1))) * u)
      atTop (𝓝 (t / √2 - (1 - 0) * u)) :=
    tendsto_const_nhds.sub (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).mul tendsto_const_nhds)
  exact (((continuous_foldedNormalProb.comp
    (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp harg).mul
    tendsto_const_nhds)

private theorem tendsto_mul_exp_neg_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ ↦ Real.exp (-c * (w ^ 2 - 1)) * w) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun w : ℝ ↦ 2 / (c * w))
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
        exact mul_nonneg (Real.exp_pos _).le hw) ?_
    (tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hc tendsto_id))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with w hw
  have hsq : w ^ 2 / 2 ≤ w ^ 2 - 1 := by nlinarith
  have hexp_ge : c * (w ^ 2 / 2) ≤ Real.exp (c * (w ^ 2 - 1)) := by
    have h1 := Real.add_one_le_exp (c * (w ^ 2 - 1))
    have h2 : c * (w ^ 2 / 2) ≤ c * (w ^ 2 - 1) := mul_le_mul_of_nonneg_left hsq hc.le
    linarith
  rw [show -c * (w ^ 2 - 1) = -(c * (w ^ 2 - 1)) by ring, Real.exp_neg, inv_mul_eq_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith

private theorem tendsto_multiSTCoverageProb_exp_bias_atTop {c : ℝ} (hc : 0 < c)
    {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun b : ℝ ↦ multiSTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1
        (fun r ↦ Real.exp (-c * (r - 1))) M (WithLp.toLp 2 fun _ ↦ b))
      atTop (𝓝 (foldedNormalProb (√(M / 2)) 0)) := by
  have heq : (fun b : ℝ ↦ multiSTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1
        (fun r ↦ Real.exp (-c * (r - 1))) M (WithLp.toLp 2 fun _ ↦ b)) =
      fun b ↦ foldedNormalProb (√M) (b / √2) * noncentralChiSqCdf 1 1 ((b / √2) ^ 2) +
        ∫ v : ℝ, ({u : ℝ | (1 : ℝ) < u ^ 2}.indicator
          (fun u ↦ foldedNormalProb (√M) (b / √2 - (1 - Real.exp (-c * (u ^ 2 - 1))) * u))
          (v + b / √2)) * stdNormalPdf v := funext fun b ↦ by
    rw [multiSTCoverageProb_dim1_one_eq 1 (fun r ↦ Real.exp (-c * (r - 1))) hM b]
    congr 1
    rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop)),
      ← MeasureTheory.integral_add_right_eq_self _ (b / √2)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    by_cases hv : (1 : ℝ) < (v + b / √2) ^ 2
    · simp only [Set.indicator_of_mem (show v + b / √2 ∈ {u : ℝ | (1 : ℝ) < u ^ 2} from hv),
        add_sub_cancel_right]
    · simp only [Set.indicator_of_notMem (show v + b / √2 ∉ {u : ℝ | (1 : ℝ) < u ^ 2} from hv),
        zero_mul]
  rw [heq]
  have hθ : Tendsto (fun b : ℝ ↦ b / √2) atTop atTop :=
    Tendsto.atTop_div_const (Real.sqrt_pos.mpr two_pos) tendsto_id
  have hterm1 : Tendsto (fun b : ℝ ↦
      foldedNormalProb (√M) (b / √2) * noncentralChiSqCdf 1 1 ((b / √2) ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun b : ℝ ↦ noncentralChiSqCdf 1 1 ((b / √2) ^ 2)) atTop (𝓝 0) := by
      rw [show (fun b : ℝ ↦ noncentralChiSqCdf 1 1 ((b / √2) ^ 2)) =
          fun b ↦ foldedNormalProb 1 (b / √2) from funext fun b ↦ by
        rw [noncentralChiSqCdf_one_eq_foldedNormalProb zero_le_one, Real.sqrt_one]]
      exact (tendsto_foldedNormalProb_right_atTop 1).comp hθ
    simpa using ((tendsto_foldedNormalProb_right_atTop (√M)).comp hθ).mul h2
  have hterm2 : Tendsto (fun b : ℝ ↦
      ∫ v : ℝ, ({u : ℝ | (1 : ℝ) < u ^ 2}.indicator
        (fun u ↦ foldedNormalProb (√M) (b / √2 - (1 - Real.exp (-c * (u ^ 2 - 1))) * u))
        (v + b / √2)) * stdNormalPdf v)
      atTop (𝓝 (foldedNormalProb (√(M / 2)) 0)) := by
    rw [← show ∫ v : ℝ, foldedNormalProb (√M) (-v) * stdNormalPdf v =
        foldedNormalProb (√(M / 2)) 0 by simpa using integral_foldedNormalProb_shift_eq hM 0]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := stdNormalPdf)
      (Eventually.of_forall fun b ↦
        ((((continuous_foldedNormalProb.comp
          (continuous_const.prodMk (by fun_prop))).measurable.indicator
          (measurableSet_lt measurable_const (by fun_prop))).comp (by fun_prop)).mul
          continuous_stdNormalPdf.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun b ↦ ae_of_all _ fun v ↦ by
        by_cases hv : (1 : ℝ) < (v + b / √2) ^ 2
        · simp only [Set.indicator_of_mem (show v + b / √2 ∈ {u : ℝ | (1 : ℝ) < u ^ 2} from hv)]
          rw [Real.norm_of_nonneg (mul_nonneg (foldedNormalProb_nonneg (Real.sqrt_nonneg M) _)
            (stdNormalPdf_pos v).le)]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (foldedNormalProb_lt_one (√M) _).le (stdNormalPdf_pos v).le
        · simp only [Set.indicator_of_notMem
            (show v + b / √2 ∉ {u : ℝ | (1 : ℝ) < u ^ 2} from hv), zero_mul, norm_zero]
          exact (stdNormalPdf_pos v).le)
      integrable_stdNormalPdf_aux (ae_of_all _ fun v ↦ ?_)
    have hw : Tendsto (fun b : ℝ ↦ v + b / √2) atTop atTop :=
      tendsto_atTop_add_const_left atTop v hθ
    have harg : Tendsto (fun b : ℝ ↦
        b / √2 - (1 - Real.exp (-c * ((v + b / √2) ^ 2 - 1))) * (v + b / √2))
        atTop (𝓝 (-v)) := by
      rw [show (fun b : ℝ ↦ b / √2 - (1 - Real.exp (-c * ((v + b / √2) ^ 2 - 1))) * (v + b / √2)) =
          fun b ↦ -v + Real.exp (-c * ((v + b / √2) ^ 2 - 1)) * (v + b / √2) from
        funext fun b ↦ by ring]
      simpa using tendsto_const_nhds.add ((tendsto_mul_exp_neg_sq_atTop hc).comp hw)
    have hlim_v : Tendsto (fun b : ℝ ↦
        foldedNormalProb (√M)
          (b / √2 - (1 - Real.exp (-c * ((v + b / √2) ^ 2 - 1))) * (v + b / √2)) *
          stdNormalPdf v) atTop (𝓝 (foldedNormalProb (√M) (-v) * stdNormalPdf v)) :=
      (((continuous_foldedNormalProb.comp
        (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp harg).mul
        tendsto_const_nhds)
    refine hlim_v.congr' ?_
    filter_upwards [hw.eventually_gt_atTop (1 : ℝ)] with b hb
    rw [Set.indicator_of_mem (show v + b / √2 ∈ {u : ℝ | (1 : ℝ) < u ^ 2} by
      change (1 : ℝ) < (v + b / √2) ^ 2; nlinarith)]
  simpa using hterm1.add hterm2

/-- Erratum #1 Counterexample 1A (failure of vertex attainment in Theorem `prop:CI_multi_ST`,
`Combine.tex:822, 2094-2097`): even in $d = 1$ with $\Sigma_0 = \Sigma_1 = \Sigma = I_1$, $q = 1$,
and $M = 2$, there exists a smooth strictly decreasing shrinkage weight
$h_1^*(r) = \exp(-c_0 (r - 1))$ satisfying $h_1^*(1) = 1$ and $h_1^*([1, \infty)) \subseteq [0, 1]$,
a bias bound $b > 0$, and an interior bias point $t_0 \in (-b, b)$ whose soft-thresholding coverage
probability is strictly smaller than at both vertices $\pm b$. -/
theorem multiST_vertex_attainment_counterexample (τ : EuclideanSpace ℝ (Fin 1)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      let hStar : ℝ → ℝ := fun r ↦ Real.exp (-c₀ * (r - 1))
      hStar 1 = 1 ∧ StrictAntiOn hStar (Ici 1) ∧
      (∀ r : ℝ, 1 ≤ r → 0 ≤ hStar r ∧ hStar r ≤ 1) ∧
      ∃ b : ℝ, 0 < b ∧ ∃ t₀ : EuclideanSpace ℝ (Fin 1),
        |t₀ 0| ≤ b ∧ inBiasBox (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 fun _ ↦ b) t₀ ∧
        ∀ s : Fin 1 → ℝ, (∀ j, s j = 1 ∨ s j = -1) →
          multiSTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 hStar 2 t₀ <
            multiSTCoverageProb 1 1 1 1 hStar 2 (WithLp.toLp 2 fun j ↦ b * s j) ∧
          (multiBivariateLaw τ t₀ 1 1).real
              {x | quadForm (precisionSum 1 1)
                (multiSTEstimator x.1 x.2 1 1 1 hStar - τ) ≤ 2} <
            (multiBivariateLaw τ (WithLp.toLp 2 fun j ↦ b * s j) 1 1).real
              {x | quadForm (precisionSum 1 1)
                (multiSTEstimator x.1 x.2 1 1 1 hStar - τ) ≤ 2} := by
  let t₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ √2 * (√2 + 2)
  have hpt_lt := multiPTCoverageProb_dim1_lt_limit two_pos
  set mid : ℝ :=
    (multiPTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 2 t₀ +
      foldedNormalProb (√(2 / 2)) 0) / 2
  have hc_ev := ((tendsto_order.mp (tendsto_multiSTCoverageProb_exp_atTop
      (by norm_num : (0 : ℝ) ≤ 2) (√2 * (√2 + 2)))).2 mid (by dsimp only [mid]; linarith)).and
    (eventually_gt_atTop (0 : ℝ))
  rcases hc_ev.exists with ⟨c₀, hc₀_lt, hc₀_pos⟩
  let hStar : ℝ → ℝ := fun r ↦ Real.exp (-c₀ * (r - 1))
  have hh_meas : Measurable hStar := by unfold hStar; fun_prop
  have hb_ev := ((tendsto_order.mp (tendsto_multiSTCoverageProb_exp_bias_atTop hc₀_pos
      (by norm_num : (0 : ℝ) ≤ 2))).1 mid (by dsimp only [mid]; linarith)).and
    (eventually_gt_atTop (max |t₀ 0| 0))
  rcases hb_ev.exists with ⟨b, hb_gt, hb_big⟩
  have hb_pos : 0 < b := lt_of_le_of_lt (le_max_right _ _) hb_big
  have ht₀_le : |t₀ 0| ≤ b := (le_max_left _ _).trans hb_big.le
  refine ⟨c₀, hc₀_pos, by simp, fun r₁ _ r₂ _ hlt ↦ Real.exp_lt_exp.mpr (by nlinarith),
    fun r hr ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩,
    b, hb_pos, t₀, ht₀_le, ?_, ?_⟩
  · rw [inBiasBox_def]; intro j; fin_cases j; simpa [inv_sqrt_one_apply] using ht₀_le
  · intro s hs
    have hvertex_eq : multiSTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 hStar 2
        (WithLp.toLp 2 fun j ↦ b * s j) =
        multiSTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 hStar 2
          (WithLp.toLp 2 fun _ : Fin 1 ↦ b) := by
      rcases hs 0 with h1 | hm1
      · congr 1; ext j; fin_cases j; simp [h1]
      · rw [show (WithLp.toLp 2 fun j : Fin 1 ↦ b * s j) = -(WithLp.toLp 2 fun _ : Fin 1 ↦ b) by
          ext j; fin_cases j; simp [hm1], multiSTCoverageProb_neg]
    have hprob_lt : multiSTCoverageProb (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 hStar 2 t₀ <
        multiSTCoverageProb 1 1 1 1 hStar 2 (WithLp.toLp 2 fun j ↦ b * s j) :=
      hvertex_eq ▸ hc₀_lt.trans hb_gt
    refine ⟨hprob_lt, ?_⟩
    rw [measureReal_multiSTEstimator_eq Matrix.PosDef.one Matrix.PosDef.one Matrix.PosDef.one
        1 hh_meas 2,
      measureReal_multiSTEstimator_eq Matrix.PosDef.one Matrix.PosDef.one Matrix.PosDef.one
        1 hh_meas 2,
      inv_sqrt_one_apply, inv_sqrt_one_apply]
    exact hprob_lt

/-! ### Erratum #1 Counterexample 1B: Failure of Sign-Flip Invariance & Monotonicity ($d = 2$) -/

private def asymSqrtMat (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + ε, 1; 1, 1 + ε]

private theorem posDef_asymSqrtMat {ε : ℝ} (hε : 0 < ε) : (asymSqrtMat ε).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [asymSqrtMat], fun {x} hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (asymSqrtMat ε *ᵥ x) = (x 0 + x 1) ^ 2 + ε * (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, asymSqrtMat, Fin.sum_univ_two, star_trivial,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hnz : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle; push Not at hle
    exact hx (funext (Fin.forall_fin_two.mpr
      ⟨by change x 0 = 0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
       by change x 1 = 0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩))
  rw [hquad]; nlinarith [sq_nonneg (x 0 + x 1)]

private theorem posDef_asymSqrtMat_sq {ε : ℝ} (hε : 0 < ε) :
    (asymSqrtMat ε * asymSqrtMat ε).PosDef := by
  have hA := posDef_asymSqrtMat hε
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.isHermitian.eq],
    fun {x} hx ↦ ?_⟩
  have hAt : (asymSqrtMat ε)ᵀ = asymSqrtMat ε := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hquad : star x ⬝ᵥ ((asymSqrtMat ε * asymSqrtMat ε) *ᵥ x) =
      (asymSqrtMat ε *ᵥ x) 0 ^ 2 + (asymSqrtMat ε *ᵥ x) 1 ^ 2 := by
    rw [← Matrix.mulVec_mulVec, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hAt]
    simp only [dotProduct, Fin.sum_univ_two]; ring
  have hAx_ne : asymSqrtMat ε *ᵥ x ≠ 0 := fun h0 ↦ by
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx
    rw [h0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  rw [hquad]
  by_contra hle; push Not at hle
  set y := asymSqrtMat ε *ᵥ x
  exact hAx_ne (funext (Fin.forall_fin_two.mpr
    ⟨by change y 0 = 0; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)],
     by change y 1 = 0; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]⟩))

private theorem sqrt_asymSqrtMat_sq {ε : ℝ} (hε : 0 < ε) :
    CFC.sqrt (asymSqrtMat ε * asymSqrtMat ε) = asymSqrtMat ε :=
  CFC.sqrt_unique (b := asymSqrtMat ε) rfl
    (Matrix.nonneg_iff_posSemidef.mpr (posDef_asymSqrtMat hε).posSemidef)

private theorem norm_sq_asymSqrtMat (ε x y : ℝ) :
    ‖(asymSqrtMat ε).toEuclideanLin !₂[x, y]‖ ^ 2 =
      ((1 + ε) * x + y) ^ 2 + (x + (1 + ε) * y) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, asymSqrtMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, WithLp.ofLp_toLp]
  ring

private theorem multiSTCoverageProb_bounds (S : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ)
    {hStar : ℝ → ℝ} (hh : Measurable hStar) (M : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    let lam := ‖(CFC.sqrt (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin
      ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2
    noncentralChiSqCdf 2 M lam * noncentralChiSqCdf 2 q lam ≤
      multiSTCoverageProb (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 S q hStar M t ∧
    multiSTCoverageProb (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 S q hStar M t ≤
      noncentralChiSqCdf 2 M lam * noncentralChiSqCdf 2 q lam +
        (1 - noncentralChiSqCdf 2 q lam) := by
  set I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  dsimp only; unfold multiSTCoverageProb
  set E : Set (EuclideanSpace ℝ (Fin 2)) := {u | q < ‖u‖ ^ 2}
  set mU : EuclideanSpace ℝ (Fin 2) :=
    (CFC.sqrt (I₂ + I₂))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    noncentralChiSqCdf 2 M
      (‖(CFC.sqrt (precisionSum I₂ I₂))⁻¹.toEuclideanLin
        (I₂⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t -
          (1 - hStar (‖u‖ ^ 2)) • (CFC.sqrt (I₂ + I₂)).toEuclideanLin u))‖ ^ 2) *
    TauCeti.Probability.multivariateGaussianPDFReal mU 1 u
  have hE : MeasurableSet E := measurableSet_lt (f := fun _ : EuclideanSpace ℝ (Fin 2) ↦ q)
    (g := fun u ↦ ‖u‖ ^ 2) measurable_const (by fun_prop)
  have hlow : 0 ≤ ∫ u in E, F u :=
    setIntegral_nonneg hE fun u _ ↦ mul_nonneg (noncentralChiSqCdf_nonneg _ _ _)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
  have htail_eq : ∫ u in E, TauCeti.Probability.multivariateGaussianPDFReal mU 1 u =
      1 - noncentralChiSqCdf 2 q (‖mU‖ ^ 2) := by
    have h1 : (multivariateGaussian mU I₂).real E =
        ∫ u in E, TauCeti.Probability.multivariateGaussianPDFReal mU 1 u := by
      rw [show (multivariateGaussian mU I₂).real E = ∫ u in E, (1 : ℝ) ∂(multivariateGaussian mU I₂)
          by simp,
        TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one mU,
        setIntegral_withDensity_eq_setIntegral_toReal_smul
          (TauCeti.Probability.measurable_multivariateGaussianPDF mU 1)
          (ae_of_all _ fun u ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top mU 1 u) _ hE]
      exact setIntegral_congr_fun hE fun u _ ↦ by
        simp [TauCeti.Probability.toReal_multivariateGaussianPDF]
    rw [← h1, show E = {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 ≤ q}ᶜ by ext u; simp [E],
      measureReal_compl (measurableSet_le (by fun_prop) measurable_const),
      probReal_univ, measureReal_stdGaussian_norm_sq_le]
  have hup : ∫ u in E, F u ≤ 1 - noncentralChiSqCdf 2 q (‖mU‖ ^ 2) := by
    rw [← htail_eq]
    refine setIntegral_mono_on (integrableOn_multiSTIntegrand (by norm_num) I₂ I₂ S q hh M t)
      (integrable_multivariateGaussianPDFReal mU Matrix.PosDef.one).integrableOn hE fun u _ ↦ ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (noncentralChiSqCdf_le_one _ _ _)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg mU 1 u)
  have hterm_eq : ‖(CFC.sqrt (precisionSum I₂ I₂))⁻¹.toEuclideanLin
      (I₂⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t))‖ ^ 2 = ‖mU‖ ^ 2 := by
    rw [precisionSum_one_one, matrix_inv_one, toEuclideanLin_one_apply]
  rw [hterm_eq]
  exact ⟨le_add_of_nonneg_right hlow, add_le_add le_rfl hup⟩

private theorem tendsto_multiSTCoverageProb_canonical_atTop (S : Matrix (Fin 2) (Fin 2) ℝ)
    (M : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun q : ℝ ↦ multiSTCoverageProb (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 S q
        (fun r ↦ √(q / r)) M t)
      atTop
      (𝓝 (noncentralChiSqCdf 2 M
        (‖(CFC.sqrt (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin
          ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2))) := by
  set lam := ‖(CFC.sqrt (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin
    ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2
  have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure (2 : ℕ)
      lam.toNNReal) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) _
  have hcdf_top : Tendsto (fun q : ℝ ↦ noncentralChiSqCdf 2 q lam) atTop (𝓝 1) := by
    simp only [noncentralChiSqCdf_def]
    exact tendsto_cdf_atTop (TauCeti.Probability.noncentralChiSquaredMeasure (2 : ℕ) lam.toNNReal)
  have hlow : Tendsto (fun q : ℝ ↦ noncentralChiSqCdf 2 M lam * noncentralChiSqCdf 2 q lam)
      atTop (𝓝 (noncentralChiSqCdf 2 M lam)) := by
    simpa using tendsto_const_nhds.mul hcdf_top
  have hup : Tendsto (fun q : ℝ ↦
      noncentralChiSqCdf 2 M lam * noncentralChiSqCdf 2 q lam +
        (1 - noncentralChiSqCdf 2 q lam))
      atTop (𝓝 (noncentralChiSqCdf 2 M lam)) := by
    simpa using hlow.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hcdf_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
    (fun q ↦ (multiSTCoverageProb_bounds S q (by fun_prop) M t).1)
    (fun q ↦ (multiSTCoverageProb_bounds S q (by fun_prop) M t).2)

private theorem exists_noncentralChiSqCdf_two_lt :
    ∃ R : ℝ, 0 < R ∧ noncentralChiSqCdf 2 1 (R ^ 2) < noncentralChiSqCdf 2 1 0 / 4 := by
  have hc0 : 0 < noncentralChiSqCdf 2 1 0 := by
    simpa [noncentralChiSqCdf_zero_left (by norm_num : 0 < 2)] using
      strictMonoOn_noncentralChiSqCdf_left (by norm_num : 0 < 2) 0
        (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show (1 : ℝ) ∈ Ici 0 from zero_le_one) zero_lt_one
  have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure (2 : ℕ) 0) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) 0
  have hrad_top : Tendsto (fun r : ℝ ↦ (r - 1) ^ 2 / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos (by
      have h1 : Tendsto (fun r : ℝ ↦ r - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) tendsto_id
      simpa [sq] using h1.atTop_mul_atTop₀ h1)
  have hub_top : Tendsto (fun r : ℝ ↦ 1 - noncentralChiSqCdf 2 ((r - 1) ^ 2 / 2) 0)
      atTop (𝓝 0) := by
    have hcdf : Tendsto (fun r : ℝ ↦ noncentralChiSqCdf 2 ((r - 1) ^ 2 / 2) 0) atTop (𝓝 1) := by
      simp only [noncentralChiSqCdf_def, Real.toNNReal_zero]
      exact (tendsto_cdf_atTop
        (TauCeti.Probability.noncentralChiSquaredMeasure (2 : ℕ) 0)).comp hrad_top
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf
  rcases (((tendsto_order.mp hub_top).2 (noncentralChiSqCdf 2 1 0 / 4) (by linarith)).and
    (eventually_ge_atTop (2 : ℝ))).exists with ⟨R, hR_ub, hR_ge⟩
  refine ⟨R, by linarith, lt_of_le_of_lt ?_ hR_ub⟩
  let m : EuclideanSpace ℝ (Fin 2) := !₂[R, 0]
  have hm_norm : ‖m‖ = R := by
    have hsq : ‖m‖ ^ 2 = R ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [m, Fin.sum_univ_two]
    nlinarith [norm_nonneg m]
  rw [← show ‖(0 : EuclideanSpace ℝ (Fin 2)) - (-m)‖ ^ 2 = R ^ 2 by
      rw [zero_sub, neg_neg, hm_norm],
    ← measureReal_stdGaussian_sub_norm_sq_le 0 (-m) 1]
  have hsub : {w : EuclideanSpace ℝ (Fin 2) | ‖w - (-m)‖ ^ 2 ≤ 1} ⊆
      {w : EuclideanSpace ℝ (Fin 2) | ‖w‖ ^ 2 ≤ (R - 1) ^ 2 / 2}ᶜ := by
    intro w hw hle
    simp only [mem_ofPred_eq, sub_neg_eq_add] at hw hle
    have hw_le1 : ‖w + m‖ ≤ 1 := by nlinarith [norm_nonneg (w + m)]
    have htri : ‖m‖ ≤ ‖w + m‖ + ‖w‖ := by simpa using norm_sub_le (w + m) w
    have hw_ge : R - 1 ≤ ‖w‖ := by linarith [hm_norm]
    have hsq_ge : (R - 1) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
    nlinarith
  calc
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).real {w | ‖w - (-m)‖ ^ 2 ≤ 1}
      ≤ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).real
          {w | ‖w‖ ^ 2 ≤ (R - 1) ^ 2 / 2}ᶜ := measureReal_mono hsub
    _ = 1 - (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).real
          {w | ‖w‖ ^ 2 ≤ (R - 1) ^ 2 / 2} := by
        rw [measureReal_compl (measurableSet_le (by fun_prop) measurable_const), probReal_univ]
    _ = 1 - noncentralChiSqCdf 2 ((R - 1) ^ 2 / 2) 0 := by
        rw [measureReal_stdGaussian_norm_sq_le]; simp

/-- Erratum #1 Counterexample 1B (failure of coordinatewise sign-flip invariance `Combine.tex:2089`
and coordinatewise $|u|$-monotonicity `Combine.tex:2091` even for the canonical shrinkage weight
$h_q^*(r) = \sqrt{q / r}$ in $d = 2$): there exist a positive-definite scaling matrix
$\Sigma \in \mathbb{R}^{2 \times 2}$, $q > 0$, and $R > 0$ such that
$p(R, 0) < p(R, -R)$ (violating coordinatewise $|u|$-monotonicity) and $p(R, R) < p(R, -R)$
(violating coordinatewise sign-flip invariance). -/
theorem multiST_canonical_signflip_and_monotonicity_counterexample
    (τ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (q R : ℝ),
      S.PosDef ∧ 0 < q ∧ 0 < R ∧
      let hStar : ℝ → ℝ := fun r ↦ √(q / r)
      hStar q = 1 ∧ StrictAntiOn hStar (Ici q) ∧
      (∀ r : ℝ, q ≤ r → 0 ≤ hStar r ∧ hStar r ≤ 1) ∧
      multiSTCoverageProb (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 S q hStar 1 !₂[R, 0] <
        multiSTCoverageProb 1 1 S q hStar 1 !₂[R, -R] ∧
      multiSTCoverageProb 1 1 S q hStar 1 !₂[R, R] <
        multiSTCoverageProb 1 1 S q hStar 1 !₂[R, -R] ∧
      (multiBivariateLaw τ ((CFC.sqrt S).toEuclideanLin !₂[R, 0]) 1 1).real
          {x | quadForm (precisionSum 1 1)
            (multiSTEstimator x.1 x.2 1 1 q hStar - τ) ≤ 1} <
        (multiBivariateLaw τ ((CFC.sqrt S).toEuclideanLin !₂[R, -R]) 1 1).real
          {x | quadForm (precisionSum 1 1)
            (multiSTEstimator x.1 x.2 1 1 q hStar - τ) ≤ 1} ∧
      (multiBivariateLaw τ ((CFC.sqrt S).toEuclideanLin !₂[R, R]) 1 1).real
          {x | quadForm (precisionSum 1 1)
            (multiSTEstimator x.1 x.2 1 1 q hStar - τ) ≤ 1} <
        (multiBivariateLaw τ ((CFC.sqrt S).toEuclideanLin !₂[R, -R]) 1 1).real
          {x | quadForm (precisionSum 1 1)
            (multiSTEstimator x.1 x.2 1 1 q hStar - τ) ≤ 1} := by
  rcases exists_noncentralChiSqCdf_two_lt with ⟨R, hR_pos, hR_lt⟩
  set c := noncentralChiSqCdf 2 1 0
  have hc_pos : 0 < c := by
    simpa [c, noncentralChiSqCdf_zero_left (by norm_num : 0 < 2)] using
      strictMonoOn_noncentralChiSqCdf_left (by norm_num : 0 < 2) 0
        (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show (1 : ℝ) ∈ Ici 0 from zero_le_one) zero_lt_one
  have hcont_eps : Continuous (fun ε : ℝ ↦ noncentralChiSqCdf 2 1 (R ^ 2 * ε ^ 2)) :=
    (continuous_noncentralChiSqCdf (by norm_num : 0 < 2)).comp
      (continuous_const.prodMk (by fun_prop))
  have hlim0 : Tendsto (fun ε : ℝ ↦ noncentralChiSqCdf 2 1 (R ^ 2 * ε ^ 2)) (𝓝 0) (𝓝 c) := by
    simpa [c] using hcont_eps.tendsto 0
  rcases Metric.mem_nhds_iff.mp ((tendsto_order.mp hlim0).1 (3 * c / 4) (by linarith)) with
    ⟨δ, hδ_pos, hδ_sub⟩
  set ε := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hlam1_gt : 3 * c / 4 < noncentralChiSqCdf 2 1 (R ^ 2 * ε ^ 2) :=
    hδ_sub (by simp [Metric.mem_ball, ε, abs_of_pos hδ_pos]; linarith)
  let S : Matrix (Fin 2) (Fin 2) ℝ := asymSqrtMat ε * asymSqrtMat ε
  have hS : S.PosDef := posDef_asymSqrtMat_sq hε_pos
  have hsqrtS : CFC.sqrt S = asymSqrtMat ε := sqrt_asymSqrtMat_sq hε_pos
  let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦
    ‖(CFC.sqrt (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin
      ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2
  have hc_pm : 3 * c / 4 < noncentralChiSqCdf 2 1 (L !₂[R, -R]) := by
    have : L !₂[R, -R] = R ^ 2 * ε ^ 2 := by
      dsimp only [L]; rw [norm_sq_inv_sqrt_two_one, hsqrtS, norm_sq_asymSqrtMat]; ring
    exact this ▸ hlam1_gt
  have hc_z : noncentralChiSqCdf 2 1 (L !₂[R, 0]) < c / 4 :=
    (noncentralChiSqCdf_anti_right 2 1 (by
      dsimp only [L]; rw [norm_sq_inv_sqrt_two_one, hsqrtS, norm_sq_asymSqrtMat]
      nlinarith [sq_nonneg (R * ε)])).trans_lt hR_lt
  have hc_pp : noncentralChiSqCdf 2 1 (L !₂[R, R]) < c / 4 :=
    (noncentralChiSqCdf_anti_right 2 1 (by
      dsimp only [L]; rw [norm_sq_inv_sqrt_two_one, hsqrtS, norm_sq_asymSqrtMat]
      nlinarith [sq_nonneg (R * ε)])).trans_lt hR_lt
  dsimp only [L] at hc_pm hc_z hc_pp
  have hev1 := (tendsto_order.mp (tendsto_multiSTCoverageProb_canonical_atTop S 1 !₂[R, -R])).1
    (c / 2) (by linarith)
  have hev2 := (tendsto_order.mp (tendsto_multiSTCoverageProb_canonical_atTop S 1 !₂[R, 0])).2
    (c / 2) (by linarith)
  have hev3 := (tendsto_order.mp (tendsto_multiSTCoverageProb_canonical_atTop S 1 !₂[R, R])).2
    (c / 2) (by linarith)
  rcases ((hev1.and hev2).and (hev3.and (eventually_gt_atTop (0 : ℝ)))).exists with
    ⟨q, ⟨hq_pm, hq_z⟩, ⟨hq_pp, hq_pos⟩⟩
  let hStar : ℝ → ℝ := fun r ↦ √(q / r)
  have hh_meas : Measurable hStar := by unfold hStar; fun_prop
  have hmeas_eq : ∀ v : EuclideanSpace ℝ (Fin 2),
      (multiBivariateLaw τ ((CFC.sqrt S).toEuclideanLin v) 1 1).real
        {x | quadForm (precisionSum 1 1) (multiSTEstimator x.1 x.2 1 1 q hStar - τ) ≤ 1} =
      multiSTCoverageProb (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 S q hStar 1 v := fun v ↦ by
    rw [measureReal_multiSTEstimator_eq Matrix.PosDef.one Matrix.PosDef.one hS q hh_meas 1,
      inv_sqrt_toEuclideanLin_sqrt hS]
  refine ⟨S, q, R, hS, hq_pos, hR_pos, by simp [div_self hq_pos.ne'],
    fun r₁ hr₁ r₂ _ hlt ↦ Real.sqrt_lt_sqrt
      (div_nonneg hq_pos.le ((lt_of_lt_of_le hq_pos hr₁).trans hlt).le)
      (div_lt_div_of_pos_left hq_pos (lt_of_lt_of_le hq_pos hr₁) hlt),
    fun r hr ↦ ⟨Real.sqrt_nonneg _,
      by simpa using Real.sqrt_le_sqrt ((div_le_one (lt_of_lt_of_le hq_pos hr)).mpr hr)⟩,
    hq_z.trans hq_pm, hq_pp.trans hq_pm,
    by rw [hmeas_eq, hmeas_eq]; exact hq_z.trans hq_pm,
    by rw [hmeas_eq, hmeas_eq]; exact hq_pp.trans hq_pm⟩

end Papers.arxiv_2602_16310
