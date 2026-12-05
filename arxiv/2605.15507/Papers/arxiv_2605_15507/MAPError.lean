module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bumsu Park, Chanho Park, Youngmok Park,
   Namyoon Lee, "PrismQuant: Rate-Distortion-Optimal Vector Quantization for Gaussian-Mixture
   Sources", arXiv:2605.15507 (v1), https://arxiv.org/abs/2605.15507v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15507.Defs
public import PaperLib.InformationTheory.Divergence.AlphaDivergence.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# MAP Label Estimation and Gaussian Bhattacharyya Error Decay

Formalizes MAP label estimation and Gaussian Bhattacharyya error bounds for `arXiv:2605.15507v1`
(Sec. 4 Step (1), Sec. 5, App. E `\label{app:map}`): the deterministic measurable `mapClassifier`
and Bayes optimality on `augmentedSourceMeasure`, closed-form real Bhattacharyya overlap and
distance, the exact factor-$1$ union bound `prob_mapClassifier_ne_le_bhattacharyya` over $c < j$,
exponential decay as $n \to \infty$, and proper-complex CSI Bhattacharyya (`(1/4, 1)`).

## Main declarations

All public declarations below live in `Papers.arxiv_2605_15507`:
- MAP estimation: `mapPosteriorScore_nonneg`, `mapPosteriorScore_pos`,
  `measurable_mapPosteriorScore`, `exists_isMAPComponent`,
  `mapPosteriorScore_le_iff_mahalanobis_log_det`, `mapPosteriorScore_le_of_isMAPComponent`,
  `sum_setIntegral_mapPosteriorScore_le_of_isMAPComponent`, `mapClassifier`,
  `isMAPComponent_mapClassifier`, `mapClassifier_eq_iff`, `measurableSet_mapClassifier_eq`,
  `measurable_mapClassifier`, `augmentedSourceMeasure_map_err_eq`,
  `augmentedSourceMeasure_mapClassifier_err_le`
- Real Bhattacharyya: `gaussianBhattacharyyaDist`,
  `gaussianBhattacharyyaOverlap`, `gaussianOverlapCoeff_half_eq_exp_neg_gaussianBhattacharyyaDist`,
  `gaussianBhattacharyyaOverlap_eq_exp_neg_gaussianBhattacharyyaDist`,
  `gaussianBhattacharyyaDist_self`, `gaussianBhattacharyyaDist_symm`,
  `gaussianBhattacharyyaDist_nonneg`, `gaussianBhattacharyyaDist_same_mean`,
  `gaussianBhattacharyyaDist_same_cov`, `mapPosteriorScore_le_sqrt_mul_of_le`,
  `setIntegral_mapPosteriorScore_le_bhattacharyya`, `prob_mapClassifier_ne_le_bhattacharyya`,
  `sum_sqrt_prior_weights_mul_le`, `sum_bhattacharyya_error_le_exp_neg`,
  `prob_mapClassifier_ne_le_exp_neg`, `tendsto_bhattacharyya_upper_bound_zero`
- Proper-complex CSI (`\label{app:map}`, eq. (25)): `complexGaussianBhattacharyyaOverlap`,
  `complexGaussianBhattacharyyaDist`, `complexGaussianBhattacharyyaDist_eq_real`,
  `complexGaussianBhattacharyyaOverlap_eq_exp_neg`, `complexGaussianBhattacharyyaDist_zero_mean`

## Source correspondence

- `arXiv:2605.15507v1`, Section 4 Step (1), Section 5,
  and Appendix E (`\label{app:map}`, eqs. (25)–(26)).

## Formalization notes

- In `arXiv:2605.15507v1`, Appendix E (`\label{app:map}`, eq. (25)) writes the Bhattacharyya
  distance using $(\mu_c - \mu_j)^{\mathrm{H}}$ alongside the real-Gaussian coefficients
  $(1/8, 1/2)$. For proper complex Gaussians $\mathcal{CN}(\mu_c, C_c)$ matching
  $\int \sqrt{f_c(z) f_j(z)}\,dz = \exp(-B_{c,j}^{(n)})$, the exact coefficients are $(1/4, 1)$
  (see `complexGaussianBhattacharyyaDist` and `complexGaussianBhattacharyyaOverlap_eq_exp_neg`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_15507

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set
open PaperLib.InformationTheory
open TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Section 4 Step (1): MAP Component Label Estimation and Measurable Classifier -/

section MAPEstimation

variable {κ ι : Type*}

/-- Every unnormalized MAP posterior score $\pi_c\,\mathcal{N}(x; \mu_c, R_c)$ is nonnegative. -/
theorem mapPosteriorScore_nonneg [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) (c : κ) (x : EuclideanSpace ℝ ι) :
    0 ≤ mapPosteriorScore p μ R c x := by
  rw [mapPosteriorScore_apply]
  exact mul_nonneg (NNReal.coe_nonneg _) (multivariateGaussianPDFReal_nonneg (μ c) (R c) x)

/-- Strict positivity of `mapPosteriorScore` when component $c$ has positive prior weight and
positive-definite covariance. -/
theorem mapPosteriorScore_pos [Fintype ι] [DecidableEq ι] {p : StdSimplex ℝ≥0 κ}
    (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ} {c : κ}
    (hpc : 0 < p.weights c) (hRc : (R c).PosDef) (x : EuclideanSpace ℝ ι) :
    0 < mapPosteriorScore p μ R c x := by
  rw [mapPosteriorScore_apply]
  exact mul_pos (by exact_mod_cast hpc) (multivariateGaussianPDFReal_pos hRc.det_pos (μ c) x)

/-- Measurability of the unnormalized MAP posterior score `mapPosteriorScore p μ R c` in $x$. -/
@[fun_prop]
theorem measurable_mapPosteriorScore [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) (c : κ) :
    Measurable (mapPosteriorScore p μ R c) := by
  rw [show mapPosteriorScore p μ R c = _ from funext fun x ↦ mapPosteriorScore_apply p μ R c x]
  exact (measurable_multivariateGaussianPDFReal (μ c) (R c)).const_mul _

/-- **Existence of a MAP component label** (`\label{sec:prismquant}`, Step (1)): for every
observation $x$ on a finite nonempty component alphabet $\kappa$, there exists a component label
$\hat{c} \in \kappa$ maximizing $\pi_c\,\mathcal{N}(x; \mu_c, R_c)$. -/
theorem exists_isMAPComponent [Finite κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ∃ c : κ, IsMAPComponent p μ R x c := by
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c : κ ↦ mapPosteriorScore p μ R c x) Finset.univ_nonempty
  exact ⟨c, (isMAPComponent_iff p μ R x c).mpr fun d ↦ hc d (Finset.mem_univ d)⟩

private lemma mapPosteriorScore_eq_const_mul_exp [Fintype ι] [DecidableEq ι]
    {p : StdSimplex ℝ≥0 κ} (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ} {c : κ}
    (hRc : (R c).PosDef) (hpc : 0 < p.weights c) (x : EuclideanSpace ℝ ι) :
    mapPosteriorScore p μ R c x = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-((1 / 2 : ℝ) * ⟪x - μ c, (R c)⁻¹.toEuclideanLin (x - μ c)⟫ +
        (1 / 2 : ℝ) * Real.log (R c).det - Real.log (p.weights c : ℝ))) := by
  conv_lhs =>
    rw [mapPosteriorScore_apply,
      ← Real.exp_log (by exact_mod_cast hpc : (0 : ℝ) < (p.weights c : ℝ)),
      multivariateGaussianPDFReal_def]
  dsimp only; rw [Real.rpow_def_of_pos hRc.det_pos]
  rw [show Real.exp (Real.log (p.weights c : ℝ)) * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (Real.log (R c).det * (-(1 : ℝ) / 2)) *
      Real.exp (-⟪x - μ c, (R c)⁻¹.toEuclideanLin (x - μ c)⟫ / 2)) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Real.exp (Real.log (p.weights c : ℝ)) *
        Real.exp (Real.log (R c).det * (-(1 : ℝ) / 2)) *
        Real.exp (-⟪x - μ c, (R c)⁻¹.toEuclideanLin (x - μ c)⟫ / 2)) by ring,
    ← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- **Equivalence of MAP score comparison with the Mahalanobis plus log-determinant criterion**:
for positive-weight, positive-definite components $c, d \in \kappa$,
$\pi_d \mathcal{N}(x; \mu_d, R_d) \le \pi_c \mathcal{N}(x; \mu_c, R_c)$ holds iff
$\frac{1}{2}(x - \mu_c)^\top R_c^{-1}(x - \mu_c) + \frac{1}{2}\ln\det R_c - \ln\pi_c \le
\frac{1}{2}(x - \mu_d)^\top R_d^{-1}(x - \mu_d) + \frac{1}{2}\ln\det R_d - \ln\pi_d$. -/
theorem mapPosteriorScore_le_iff_mahalanobis_log_det [Fintype ι] [DecidableEq ι]
    {p : StdSimplex ℝ≥0 κ} {μ : κ → EuclideanSpace ℝ ι} {R : κ → Matrix ι ι ℝ}
    {c d : κ} (hRc : (R c).PosDef) (hRd : (R d).PosDef)
    (hpc : 0 < p.weights c) (hpd : 0 < p.weights d) (x : EuclideanSpace ℝ ι) :
    mapPosteriorScore p μ R d x ≤ mapPosteriorScore p μ R c x ↔
      (1 / 2 : ℝ) * ⟪x - μ c, (R c)⁻¹.toEuclideanLin (x - μ c)⟫ +
          (1 / 2 : ℝ) * Real.log (R c).det - Real.log (p.weights c : ℝ) ≤
        (1 / 2 : ℝ) * ⟪x - μ d, (R d)⁻¹.toEuclideanLin (x - μ d)⟫ +
          (1 / 2 : ℝ) * Real.log (R d).det - Real.log (p.weights d : ℝ) := by
  rw [mapPosteriorScore_eq_const_mul_exp μ hRc hpc x,
    mapPosteriorScore_eq_const_mul_exp μ hRd hpd x,
    mul_le_mul_iff_right₀ (by positivity), Real.exp_le_exp, neg_le_neg_iff]

/-- **Pointwise Bayes optimality of MAP classification**: any MAP decision rule $c^\star(x)$
pointwise dominates any deterministic decision rule $\hat{c}(x)$ in posterior score. -/
theorem mapPosteriorScore_le_of_isMAPComponent [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (hatC : EuclideanSpace ℝ ι → κ) {cStar : EuclideanSpace ℝ ι → κ}
    (hcStar : ∀ x, IsMAPComponent p μ R x (cStar x)) (x : EuclideanSpace ℝ ι) :
    mapPosteriorScore p μ R (hatC x) x ≤ mapPosteriorScore p μ R (cStar x) x :=
  (isMAPComponent_iff p μ R x (cStar x)).mp (hcStar x) (hatC x)

private lemma integrable_multivariateGaussianPDFReal [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S) volume := by
  refine (Measure.integrable_toReal_rnDeriv (μ := multivariateGaussian m S)).congr ?_
  filter_upwards [rnDeriv_multivariateGaussian hS m] with x hx
  rw [hx, toReal_multivariateGaussianPDF]

private lemma integrable_mapPosteriorScore [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    {c : κ} (hRc : (R c).PosDef) : Integrable (mapPosteriorScore p μ R c) volume := by
  rw [show mapPosteriorScore p μ R c = _ from funext fun x ↦ mapPosteriorScore_apply p μ R c x]
  exact (integrable_multivariateGaussianPDFReal (μ c) hRc).const_mul (p.weights c : ℝ)

private lemma integrable_and_integral_finset_sum [Fintype ι] (s : Finset κ)
    {f : κ → EuclideanSpace ℝ ι → ℝ} (hf : ∀ c ∈ s, Integrable (f c) volume) :
    Integrable (fun x ↦ ∑ c ∈ s, f c x) volume ∧ ∫ x, (∑ c ∈ s, f c x) = ∑ c ∈ s, ∫ x, f c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs, heq⟩ := ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]; exact ⟨ha_int.add hs, by rw [integral_add ha_int hs, heq]⟩

/-- **Integral Bayes optimality of MAP component classification**: for any measurable
deterministic classifier
$\hat{c} : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota \to \kappa$ and any measurable MAP classifier
$c^\star$, $\sum_{c \in \kappa} \int_{\{\hat{c}(x) = c\}} \pi_c \mathcal{N}(x; \mu_c, R_c)\,dx$
is maximized by $c^\star$. -/
theorem sum_setIntegral_mapPosteriorScore_le_of_isMAPComponent [Fintype κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    {R : κ → Matrix ι ι ℝ} (hR : ∀ c : κ, (R c).PosDef)
    {hatC cStar : EuclideanSpace ℝ ι → κ}
    (hhatC : ∀ c : κ, MeasurableSet {x | hatC x = c})
    (hcStar_meas : ∀ c : κ, MeasurableSet {x | cStar x = c})
    (hcStar : ∀ x, IsMAPComponent p μ R x (cStar x)) :
    ∑ c : κ, ∫ x in {x | hatC x = c}, mapPosteriorScore p μ R c x ≤
      ∑ c : κ, ∫ x in {x | cStar x = c}, mapPosteriorScore p μ R c x := by
  classical
  have hint (g : EuclideanSpace ℝ ι → κ) (hg : ∀ c : κ, MeasurableSet {x | g x = c}) (c : κ) :=
    (integrable_mapPosteriorScore p μ (hR c)).indicator (hg c)
  have hsum (g : EuclideanSpace ℝ ι → κ) (hg : ∀ c : κ, MeasurableSet {x | g x = c}) :
      ∑ c : κ, ∫ x in {x | g x = c}, mapPosteriorScore p μ R c x =
        ∫ x, ∑ c : κ, Set.indicator {x | g x = c} (mapPosteriorScore p μ R c) x := by
    simp_rw [← integral_indicator (hg _)]
    exact (integrable_and_integral_finset_sum Finset.univ fun c _ ↦ hint g hg c).2.symm
  have hpt (g : EuclideanSpace ℝ ι → κ) (x : EuclideanSpace ℝ ι) :
      ∑ c : κ, Set.indicator {x | g x = c} (mapPosteriorScore p μ R c) x =
        mapPosteriorScore p μ R (g x) x := by
    rw [Finset.sum_eq_single (g x)] <;> simp (config := { contextual := true }) [eq_comm]
  rw [hsum hatC hhatC, hsum cStar hcStar_meas]
  refine integral_mono (integrable_and_integral_finset_sum Finset.univ fun c _ ↦ hint _ hhatC c).1
    (integrable_and_integral_finset_sum Finset.univ fun c _ ↦ hint _ hcStar_meas c).1 fun x ↦ ?_
  rw [hpt hatC x, hpt cStar x]; exact mapPosteriorScore_le_of_isMAPComponent p μ R hatC hcStar x

/-- Canonical deterministic MAP classifier $\hat{c}_{\mathrm{MAP}}(x)$ (`\label{sec:prismquant}`,
Step (1)), selecting the least index in `Fintype.equivFin κ` maximizing `mapPosteriorScore`. -/
def mapClassifier [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : κ :=
  let e := Fintype.equivFin κ
  e.symm (@Fin.find _ (fun k ↦ IsMAPComponent p μ R x (e.symm k)) (Classical.decPred _)
    (let ⟨c, hc⟩ := exists_isMAPComponent p μ R x; ⟨e c, by simpa using hc⟩))

/-- Definitional unfolding of `mapClassifier`. -/
theorem mapClassifier_def [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    mapClassifier p μ R x = (Fintype.equivFin κ).symm (@Fin.find (Fintype.card κ)
      (fun k ↦ IsMAPComponent p μ R x ((Fintype.equivFin κ).symm k)) (Classical.decPred _)
      (let ⟨c, hc⟩ := exists_isMAPComponent p μ R x; ⟨Fintype.equivFin κ c, by simpa using hc⟩)) :=
  by rfl

/-- `mapClassifier p μ R x` is always a MAP component label for observation $x$. -/
theorem isMAPComponent_mapClassifier [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : IsMAPComponent p μ R x (mapClassifier p μ R x) := by
  classical
  rw [mapClassifier_def]
  exact @Fin.find_spec _ (fun k ↦ IsMAPComponent p μ R x ((Fintype.equivFin κ).symm k))
    (Classical.decPred _) _

/-- Equivalence characterizing `mapClassifier p μ R x = c` as MAP optimality at $c$ with no
earlier maximizing index under `Fintype.equivFin κ`. -/
theorem mapClassifier_eq_iff [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (c : κ) :
    mapClassifier p μ R x = c ↔ IsMAPComponent p μ R x c ∧ ∀ j : Fin (Fintype.card κ),
      j < Fintype.equivFin κ c → ¬ IsMAPComponent p μ R x ((Fintype.equivFin κ).symm j) := by
  classical
  rw [mapClassifier_def, (Fintype.equivFin κ).symm_apply_eq, @Fin.find_eq_iff _
    (fun k ↦ IsMAPComponent p μ R x ((Fintype.equivFin κ).symm k)) (Classical.decPred _) _ _]
  simp

/-- Each fiber `{x | mapClassifier p μ R x = c}` is Borel measurable. -/
theorem measurableSet_mapClassifier_eq [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) (c : κ) :
    MeasurableSet {x | mapClassifier p μ R x = c} := by
  have hmap (d : κ) : MeasurableSet {x | IsMAPComponent p μ R x d} := by
    rw [show {x | IsMAPComponent p μ R x d} = ⋂ d' : κ,
        {x | mapPosteriorScore p μ R d' x ≤ mapPosteriorScore p μ R d x} from
      Set.ext fun x ↦ by simp [isMAPComponent_iff]]
    exact MeasurableSet.iInter fun d' ↦ measurableSet_le
      (measurable_mapPosteriorScore p μ R d') (measurable_mapPosteriorScore p μ R d)
  rw [show {x | mapClassifier p μ R x = c} = {x | IsMAPComponent p μ R x c} ∩
      ⋂ (j : Fin (Fintype.card κ)) (_ : j < Fintype.equivFin κ c),
        ({x | IsMAPComponent p μ R x ((Fintype.equivFin κ).symm j)})ᶜ from
    Set.ext fun x ↦ by simp [mapClassifier_eq_iff]]
  exact (hmap c).inter (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ (hmap _).compl)

/-- Measurability of the deterministic MAP classifier `mapClassifier p μ R`. -/
@[fun_prop]
theorem measurable_mapClassifier [Fintype κ] [Nonempty κ] [MeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) :
    Measurable (mapClassifier p μ R) :=
  measurable_to_countable' fun c ↦ measurableSet_mapClassifier_eq p μ R c

/-- **Exact error probability formula under `augmentedSourceMeasure`** (`\label{sec:prismquant}`,
Step (1)): $\Pr(\hat{c}(X) \ne C) = \sum_{c} \int_{\{\hat{c}(x) \ne c\}} \pi_c \mathcal{N}(x;
\mu_c, R_c)\,dx$. -/
theorem augmentedSourceMeasure_map_err_eq [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c : κ, (R c).PosDef) {hatC : EuclideanSpace ℝ ι → κ} (hhatC : Measurable hatC) :
    (augmentedSourceMeasure p μ R).real {z | hatC z.2 ≠ z.1} =
      ∑ c : κ, ∫ x in {x | hatC x ≠ c}, mapPosteriorScore p μ R c x := by
  have hne (c : κ) : MeasurableSet {x | hatC x ≠ c} :=
    ((measurableSet_singleton c).preimage hhatC).compl
  have hs : MeasurableSet {z : κ × EuclideanSpace ℝ ι | hatC z.2 ≠ z.1} := by
    rw [show {z : κ × EuclideanSpace ℝ ι | hatC z.2 ≠ z.1} =
        ⋃ c : κ, ({c} : Set κ) ×ˢ {x | hatC x ≠ c} by ext ⟨c, x⟩; simp [eq_comm]]
    exact MeasurableSet.iUnion fun c ↦ (measurableSet_singleton c).prod (hne c)
  rw [Measure.real_def, augmentedSourceMeasure_apply p μ R hs, ENNReal.toReal_sum
    fun c _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hofReal : ENNReal.ofReal (∫ x in {x | hatC x ≠ c}, mapPosteriorScore p μ R c x) =
      (p.weights c : ℝ≥0∞) * multivariateGaussian (μ c) (R c) {x | hatC x ≠ c} := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_mapPosteriorScore p μ (hR c)).integrableOn
        (Filter.Eventually.of_forall fun x ↦ mapPosteriorScore_nonneg p μ R c x),
      multivariateGaussian_eq_withDensity (hR c) (μ c), withDensity_apply _ (hne c),
      ← lintegral_const_mul _ (measurable_multivariateGaussianPDF (μ c) (R c))]
    refine setLIntegral_congr_fun (hne c) fun x _ ↦ ?_
    rw [multivariateGaussianPDF_def, mapPosteriorScore_apply,
      ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [show {x | (c, x) ∈ {z | hatC z.2 ≠ z.1}} = {x | hatC x ≠ c} from rfl, ← hofReal,
    ENNReal.toReal_ofReal (setIntegral_nonneg (hne c) fun x _ ↦ mapPosteriorScore_nonneg p μ R c x)]

/-- **Bayes optimality of `mapClassifier` on `augmentedSourceMeasure`**: among all measurable
classifiers $\hat{c}$, `mapClassifier` minimizes
$\Pr(\hat{c}(X) \ne C)$. -/
theorem augmentedSourceMeasure_mapClassifier_err_le [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c : κ, (R c).PosDef) {hatC : EuclideanSpace ℝ ι → κ} (hhatC : Measurable hatC) :
    (augmentedSourceMeasure p μ R).real {z | mapClassifier p μ R z.2 ≠ z.1} ≤
      (augmentedSourceMeasure p μ R).real {z | hatC z.2 ≠ z.1} := by
  rw [augmentedSourceMeasure_map_err_eq p μ hR (measurable_mapClassifier p μ R),
    augmentedSourceMeasure_map_err_eq p μ hR hhatC]
  have hsplit (g : EuclideanSpace ℝ ι → κ) (hg : ∀ c : κ, MeasurableSet {x | g x = c}) :
      (∑ c : κ, ∫ x in {x | g x = c}, mapPosteriorScore p μ R c x) +
          (∑ c : κ, ∫ x in {x | g x ≠ c}, mapPosteriorScore p μ R c x) =
        ∑ c : κ, ∫ x, mapPosteriorScore p μ R c x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦
      integral_add_compl (hg c) (integrable_mapPosteriorScore p μ (hR c))
  linarith [sum_setIntegral_mapPosteriorScore_le_of_isMAPComponent p μ hR
    (fun c ↦ (measurableSet_singleton c).preimage hhatC)
    (measurableSet_mapClassifier_eq p μ R) (isMAPComponent_mapClassifier p μ R),
    hsplit hatC fun c ↦ (measurableSet_singleton c).preimage hhatC,
    hsplit (mapClassifier p μ R) (measurableSet_mapClassifier_eq p μ R)]

end MAPEstimation

/-! ### 2. Section 5 & Appendix E: Bhattacharyya Distance and MAP Error Decay -/

section BhattacharyyaBound

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form pairwise Gaussian Bhattacharyya distance
$B_{c,j}^{(n)} = \frac{1}{8}(\mu_c - \mu_j)^\top \bigl(\frac{R_c + R_j}{2}\bigr)^{-1}(\mu_c - \mu_j)
+ \frac{1}{2}\ln\frac{\det((R_c + R_j)/2)}{\sqrt{\det R_c \det R_j}}$
(`\label{app:map}`, eq. (25)). -/
def gaussianBhattacharyyaDist (μ₁ μ₂ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ) : ℝ :=
  (1 / 8 : ℝ) * ⟪μ₁ - μ₂, (gaussianMixtureCov (1 / 2) R₁ R₂)⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ +
    (1 / 2 : ℝ) * Real.log ((gaussianMixtureCov (1 / 2) R₁ R₂).det / Real.sqrt (R₁.det * R₂.det))

/-- Definitional unfolding of `gaussianBhattacharyyaDist`. -/
theorem gaussianBhattacharyyaDist_def (μ₁ μ₂ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ) :
    gaussianBhattacharyyaDist μ₁ μ₂ R₁ R₂ =
      (1 / 8 : ℝ) * ⟪μ₁ - μ₂, (gaussianMixtureCov (1 / 2) R₁ R₂)⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ +
        (1 / 2 : ℝ) *
          Real.log ((gaussianMixtureCov (1 / 2) R₁ R₂).det / Real.sqrt (R₁.det * R₂.det)) := by rfl

/-- Pairwise Bhattacharyya overlap integral
$\rho_{c,j}^{(n)} = \int \sqrt{f_c(x) f_j(x)}\,dx$ on `EuclideanSpace ℝ ι`. -/
def gaussianBhattacharyyaOverlap (μ₁ μ₂ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ ι,
    Real.sqrt (multivariateGaussianPDFReal μ₁ R₁ x * multivariateGaussianPDFReal μ₂ R₂ x)

/-- Definitional unfolding of `gaussianBhattacharyyaOverlap`. -/
theorem gaussianBhattacharyyaOverlap_def (μ₁ μ₂ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ) :
    gaussianBhattacharyyaOverlap μ₁ μ₂ R₁ R₂ = ∫ x : EuclideanSpace ℝ ι, Real.sqrt
      (multivariateGaussianPDFReal μ₁ R₁ x * multivariateGaussianPDFReal μ₂ R₂ x) := by rfl

/-- **Closed-form identity `gaussianOverlapCoeff (1/2) = exp (-gaussianBhattacharyyaDist)`**
(`\label{app:map}`, eq. (25)): for positive-definite covariances $R_1, R_2$, the order-$1/2$
Gaussian overlap coefficient equals $\exp(-B_{1,2}^{(n)})$. -/
theorem gaussianOverlapCoeff_half_eq_exp_neg_gaussianBhattacharyyaDist
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {R₁ R₂ : Matrix ι ι ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    gaussianOverlapCoeff (1 / 2) μ₁ μ₂ R₁ R₂ =
      Real.exp (-gaussianBhattacharyyaDist μ₁ μ₂ R₁ R₂) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmix : 0 < (gaussianMixtureCov (1 / 2) R₁ R₂).det :=
    (posDef_gaussianMixtureCov hR₁ hR₂ h12).det_pos
  have hprod : 0 < R₁.det * R₂.det := mul_pos hR₁.det_pos hR₂.det_pos
  have hdet : (R₁.det ^ ((1 - (1 / 2 : ℝ)) / 2) * R₂.det ^ ((1 / 2 : ℝ) / 2)) /
      Real.sqrt (gaussianMixtureCov (1 / 2) R₁ R₂).det = Real.exp (-(1 / 2 : ℝ) *
        Real.log ((gaussianMixtureCov (1 / 2) R₁ R₂).det / Real.sqrt (R₁.det * R₂.det))) := by
    rw [show (1 - (1 / 2 : ℝ)) / 2 = 1 / 4 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
      ← Real.mul_rpow hR₁.det_pos.le hR₂.det_pos.le, Real.rpow_def_of_pos hprod, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hmix, ← Real.exp_sub,
      Real.log_div hmix.ne' (Real.sqrt_pos.mpr hprod).ne', Real.log_sqrt hprod.le]
    congr 1; ring
  rw [gaussianOverlapCoeff_def, hdet, ← Real.exp_add, gaussianBhattacharyyaDist_def]; congr 1; ring

/-- **Closed-form Gaussian Bhattacharyya overlap integral** (`\label{sec:rd}`,
eq. (25)): for positive-definite $R_1, R_2$,
$\rho_{1,2}^{(n)} = \int \sqrt{f_1(x) f_2(x)}\,dx = \exp(-B_{1,2}^{(n)})$. -/
theorem gaussianBhattacharyyaOverlap_eq_exp_neg_gaussianBhattacharyyaDist
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {R₁ R₂ : Matrix ι ι ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    gaussianBhattacharyyaOverlap μ₁ μ₂ R₁ R₂ =
      Real.exp (-gaussianBhattacharyyaDist μ₁ μ₂ R₁ R₂) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [gaussianBhattacharyyaOverlap_def,
    ← gaussianOverlapCoeff_half_eq_exp_neg_gaussianBhattacharyyaDist μ₁ μ₂ hR₁ hR₂,
    ← integral_multivariateGaussianPDFReal_rpow_mul h12 μ₁ μ₂ hR₁ hR₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Real.sqrt_eq_rpow, Real.mul_rpow (multivariateGaussianPDFReal_nonneg μ₁ R₁ x)
    (multivariateGaussianPDFReal_nonneg μ₂ R₂ x), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

/-- Self-evaluation of `gaussianBhattacharyyaDist` vanishes for positive-definite $R_1$. -/
@[simp, grind =]
theorem gaussianBhattacharyyaDist_self (μ₁ : EuclideanSpace ℝ ι) {R₁ : Matrix ι ι ℝ}
    (hR₁ : R₁.PosDef) : gaussianBhattacharyyaDist μ₁ μ₁ R₁ R₁ = 0 := by
  have hexp := (gaussianOverlapCoeff_half_eq_exp_neg_gaussianBhattacharyyaDist μ₁ μ₁ hR₁ hR₁).symm
  rw [gaussianOverlapCoeff_self (1 / 2) μ₁ hR₁, ← Real.exp_zero] at hexp
  linarith [Real.exp_injective hexp]

/-- Symmetry of `gaussianBhattacharyyaDist`: $B_{1,2}^{(n)} = B_{2,1}^{(n)}$. -/
theorem gaussianBhattacharyyaDist_symm (μ₁ μ₂ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ) :
    gaussianBhattacharyyaDist μ₁ μ₂ R₁ R₂ = gaussianBhattacharyyaDist μ₂ μ₁ R₂ R₁ := by
  have hmix : gaussianMixtureCov (1 / 2) R₁ R₂ = gaussianMixtureCov (1 / 2) R₂ R₁ := by
    have h := gaussianMixtureCov_one_sub (1 / 2) R₁ R₂
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  rw [gaussianBhattacharyyaDist_def, gaussianBhattacharyyaDist_def, hmix,
    mul_comm R₁.det R₂.det, ← neg_sub μ₂ μ₁, map_neg, inner_neg_neg]

/-- Nonnegativity of `gaussianBhattacharyyaDist`: $0 \le B_{1,2}^{(n)}$ for positive-definite
$R_1, R_2$. -/
theorem gaussianBhattacharyyaDist_nonneg (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {R₁ R₂ : Matrix ι ι ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    0 ≤ gaussianBhattacharyyaDist μ₁ μ₂ R₁ R₂ := by
  have hle := gaussianOverlapCoeff_le_one
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) μ₁ μ₂ hR₁ hR₂
  rw [gaussianOverlapCoeff_half_eq_exp_neg_gaussianBhattacharyyaDist μ₁ μ₂ hR₁ hR₂,
    Real.exp_le_one_iff] at hle; linarith

/-- **Equal-mean determinant specialization of `gaussianBhattacharyyaDist`** (`\label{app:map}`,
lines 718–720): when $\mu_1 = \mu_2$, only the log-determinant term remains. -/
theorem gaussianBhattacharyyaDist_same_mean (μ₁ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ) :
    gaussianBhattacharyyaDist μ₁ μ₁ R₁ R₂ = (1 / 2 : ℝ) *
      Real.log ((gaussianMixtureCov (1 / 2) R₁ R₂).det / Real.sqrt (R₁.det * R₂.det)) := by
  rw [gaussianBhattacharyyaDist_def, sub_self, map_zero, inner_zero_left, mul_zero, zero_add]

/-- **Equal-covariance Mahalanobis specialization of `gaussianBhattacharyyaDist`**: when
$R_1 = R_2$ is positive definite, only the Mahalanobis term remains. -/
theorem gaussianBhattacharyyaDist_same_cov (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {R₁ : Matrix ι ι ℝ} (hR₁ : R₁.PosDef) :
    gaussianBhattacharyyaDist μ₁ μ₂ R₁ R₁ =
      (1 / 8 : ℝ) * ⟪μ₁ - μ₂, R₁⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ := by
  rw [gaussianBhattacharyyaDist_def, gaussianMixtureCov_self, Real.sqrt_mul_self hR₁.det_pos.le,
    div_self hR₁.det_pos.ne', Real.log_one, mul_zero, add_zero]

/-- **Pointwise geometric-mean upper bound on MAP misclassification score**: wherever component $j$
outscores component $c$ ($\pi_c f_c(x) \le \pi_j f_j(x)$),
$\pi_c f_c(x) \le \sqrt{\pi_c \pi_j}\sqrt{f_c(x) f_j(x)}$. -/
theorem mapPosteriorScore_le_sqrt_mul_of_le (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) (c j : κ) {x : EuclideanSpace ℝ ι}
    (h : mapPosteriorScore p μ R c x ≤ mapPosteriorScore p μ R j x) :
    mapPosteriorScore p μ R c x ≤
      Real.sqrt ((p.weights c : ℝ) * (p.weights j : ℝ)) *
        Real.sqrt (multivariateGaussianPDFReal (μ c) (R c) x *
          multivariateGaussianPDFReal (μ j) (R j) x) := by
  have hc_nn := mapPosteriorScore_nonneg p μ R c x
  refine (Real.sqrt_mul_self hc_nn).symm.trans_le
    ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hc_nn)).trans_eq ?_)
  simp only [mapPosteriorScore_apply]
  rw [← Real.sqrt_mul (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]; congr 1; ring

private lemma integrable_sqrt_mul_multivariateGaussianPDFReal
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {R₁ R₂ : Matrix ι ι ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    Integrable (fun x ↦ Real.sqrt (multivariateGaussianPDFReal μ₁ R₁ x *
      multivariateGaussianPDFReal μ₂ R₂ x)) volume := by
  refine ((integrable_multivariateGaussianPDFReal μ₁ hR₁).add
    (integrable_multivariateGaussianPDFReal μ₂ hR₂)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hf₁ := multivariateGaussianPDFReal_nonneg μ₁ R₁ x
  have hf₂ := multivariateGaussianPDFReal_nonneg μ₂ R₂ x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (multivariateGaussianPDFReal μ₁ R₁ x +
    multivariateGaussianPDFReal μ₂ R₂ x) ^ 2)).trans_eq (Real.sqrt_sq (add_nonneg hf₁ hf₂))

/-- **Pairwise Bhattacharyya MAP error integral bound** (`\label{sec:rd}`,
eq. (26)): for positive-definite components $c, j \in \kappa$,
$\int_{\{\pi_c f_c(x) \le \pi_j f_j(x)\}} \pi_c f_c(x)\,dx \le
\sqrt{\pi_c \pi_j}\exp(-B_{c,j}^{(n)})$. -/
theorem setIntegral_mapPosteriorScore_le_bhattacharyya (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ} {c j : κ}
    (hRc : (R c).PosDef) (hRj : (R j).PosDef) :
    ∫ x in {x | mapPosteriorScore p μ R c x ≤ mapPosteriorScore p μ R j x},
        mapPosteriorScore p μ R c x ≤
      Real.sqrt ((p.weights c : ℝ) * (p.weights j : ℝ)) *
        Real.exp (-gaussianBhattacharyyaDist (μ c) (μ j) (R c) (R j)) := by
  have hg := integrable_sqrt_mul_multivariateGaussianPDFReal (μ c) (μ j) hRc hRj
  refine (setIntegral_mono_on (integrable_mapPosteriorScore p μ hRc).integrableOn
    (hg.const_mul _).integrableOn
    (measurableSet_le (measurable_mapPosteriorScore p μ R c) (measurable_mapPosteriorScore p μ R j))
    fun x hx ↦ mapPosteriorScore_le_sqrt_mul_of_le p μ R c j hx).trans
    ((setIntegral_le_integral (hg.const_mul _)
        (Filter.Eventually.of_forall fun x ↦ by positivity)).trans_eq
      (by rw [integral_const_mul, ← gaussianBhattacharyyaOverlap_def,
        gaussianBhattacharyyaOverlap_eq_exp_neg_gaussianBhattacharyyaDist _ _ hRc hRj]))

/-- **Full Bhattacharyya union bound on MAP error probability** (`\label{sec:rd}`, eq. (26)):
for a $K$-component Gaussian mixture with positive-definite
covariances, $\Pr(\hat{c}_{\mathrm{MAP}}(X) \ne C) \le \sum_{c < j} \sqrt{\pi_c \pi_j}
e^{-B_{c,j}^{(n)}}$ with exact factor $1$ (without losing a factor of $2$). -/
theorem prob_mapClassifier_ne_le_bhattacharyya {K : ℕ} [Nonempty (Fin K)]
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ ι)
    {R : Fin K → Matrix ι ι ℝ} (hR : ∀ c : Fin K, (R c).PosDef) :
    (augmentedSourceMeasure p μ R).real {z | mapClassifier p μ R z.2 ≠ z.1} ≤
      ∑ c : Fin K, ∑ j ∈ Finset.univ.filter (c < ·),
        Real.sqrt ((p.weights c : ℝ) * (p.weights j : ℝ)) *
          Real.exp (-gaussianBhattacharyyaDist (μ c) (μ j) (R c) (R j)) := by
  let pairFn (a b : Fin K) (x : EuclideanSpace ℝ ι) : ℝ :=
    Real.sqrt ((p.weights a : ℝ) * (p.weights b : ℝ)) *
      Real.sqrt (multivariateGaussianPDFReal (μ a) (R a) x *
        multivariateGaussianPDFReal (μ b) (R b) x)
  have hne (c : Fin K) : MeasurableSet {x | mapClassifier p μ R x ≠ c} :=
    (measurableSet_mapClassifier_eq p μ R c).compl
  have hint_ind (c : Fin K) := (integrable_mapPosteriorScore p μ (hR c)).indicator (hne c)
  have hpair_int (a b : Fin K) : Integrable (pairFn a b) volume :=
    (integrable_sqrt_mul_multivariateGaussianPDFReal (μ a) (μ b) (hR a) (hR b)).const_mul _
  have hrow_int (a : Fin K) := (integrable_and_integral_finset_sum (Finset.univ.filter (a < ·))
    fun b _ ↦ hpair_int a b).1
  have hpt (x : EuclideanSpace ℝ ι) :
      ∑ c : Fin K, Set.indicator {y | mapClassifier p μ R y ≠ c} (mapPosteriorScore p μ R c) x ≤
        ∑ a : Fin K, ∑ b ∈ Finset.univ.filter (a < ·), pairFn a b x := by
    let jx := mapClassifier p μ R x
    have hnn (a b : Fin K) : 0 ≤ pairFn a b x := by dsimp [pairFn]; positivity
    have hc_le (c : Fin K) :
        Set.indicator {y | mapClassifier p μ R y ≠ c} (mapPosteriorScore p μ R c) x ≤
          (if c < jx then pairFn c jx x else 0) + (if jx < c then pairFn jx c x else 0) := by
      by_cases he : jx = c
      · simp only [jx] at he ⊢; rw [Set.indicator_of_notMem (by simp [he])]; positivity
      · have hs := mapPosteriorScore_le_sqrt_mul_of_le p μ R c jx
          ((isMAPComponent_iff p μ R x jx).mp (isMAPComponent_mapClassifier p μ R x) c)
        rw [Set.indicator_of_mem (by simpa [jx] using he)]
        rcases lt_or_gt_of_ne he with hlt | hgt
        · simp only [hlt, not_lt.mpr hlt.le, ite_false, ite_true, zero_add]
          exact hs.trans_eq (by dsimp [pairFn]; rw [mul_comm (p.weights c : ℝ),
            mul_comm (multivariateGaussianPDFReal _ _ x)])
        · simp only [hgt, not_lt.mpr hgt.le, ite_true, ite_false, add_zero]; exact hs
    have hfirst (a : Fin K) : (if a < jx then pairFn a jx x else 0) ≤
        if a = jx then 0 else ∑ b : Fin K, if a < b then pairFn a b x else 0 := by
      split_ifs with h1 h2 h2
      · exact absurd h1 h2.not_lt
      · simpa [h1] using Finset.single_le_sum (f := fun b ↦ if a < b then pairFn a b x else 0)
          (fun b _ ↦ by split_ifs <;> [exact hnn a b; exact le_rfl]) (Finset.mem_univ jx)
      · exact le_rfl
      · exact Finset.sum_nonneg fun b _ ↦ by split_ifs <;> [exact hnn a b; exact le_rfl]
    refine (Finset.sum_le_sum fun c _ ↦ hc_le c).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add (Finset.sum_le_sum fun a _ ↦ hfirst a) le_rfl).trans_eq ?_
    rw [show (∑ b : Fin K, if jx < b then pairFn jx b x else 0) =
        ∑ a : Fin K, if a = jx then ∑ b : Fin K, if a < b then pairFn a b x else 0 else 0
        by simp, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (g := fun a ↦ ∑ b : Fin K, if a < b then pairFn a b x else 0)
        fun a _ ↦ by split_ifs <;> simp]
    simp_rw [Finset.sum_filter]
  rw [augmentedSourceMeasure_map_err_eq p μ hR (measurable_mapClassifier p μ R)]
  simp_rw [← integral_indicator (hne _)]
  rw [(integrable_and_integral_finset_sum Finset.univ fun c _ ↦ hint_ind c).2.symm]
  refine (integral_mono (integrable_and_integral_finset_sum Finset.univ fun c _ ↦ hint_ind c).1
    (integrable_and_integral_finset_sum Finset.univ fun a _ ↦ hrow_int a).1 hpt).trans_eq ?_
  rw [(integrable_and_integral_finset_sum Finset.univ fun a _ ↦ hrow_int a).2]
  refine Finset.sum_congr rfl fun a _ ↦
    (integrable_and_integral_finset_sum (Finset.univ.filter (a < ·))
      fun b _ ↦ hpair_int a b).2.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [integral_const_mul, ← gaussianBhattacharyyaOverlap_def,
    gaussianBhattacharyyaOverlap_eq_exp_neg_gaussianBhattacharyyaDist _ _ (hR a) (hR b)]

/-- **Cauchy–Schwarz prior square-root sum inequality** (`\label{app:map}`, eq. (26), line 725):
for any mixture prior $p \in \mathrm{StdSimplex}\,\mathbb{R}_{\ge 0}\,(\mathrm{Fin}\,K)$,
$\sum_{c < j} \sqrt{\pi_c \pi_j} \le \frac{K - 1}{2}$. -/
theorem sum_sqrt_prior_weights_mul_le {K : ℕ} (p : StdSimplex ℝ≥0 (Fin K)) :
    ∑ c : Fin K, ∑ j ∈ Finset.univ.filter (c < ·),
        Real.sqrt ((p.weights c : ℝ) * (p.weights j : ℝ)) ≤ ((K : ℝ) - 1) / 2 := by
  let f (c j : Fin K) : ℝ := Real.sqrt ((p.weights c : ℝ) * (p.weights j : ℝ))
  let g (c j : Fin K) : ℝ := ((p.weights c : ℝ) + (p.weights j : ℝ)) / 2
  have hfg (c j : Fin K) : f c j ≤ g c j := by
    dsimp [f, g]; refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [Real.sq_sqrt (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    nlinarith [sq_nonneg ((p.weights c : ℝ) - (p.weights j : ℝ))]
  have hsymm : (∑ c : Fin K, ∑ j : Fin K, if j < c then f c j else 0) =
      ∑ c : Fin K, ∑ j : Fin K, if c < j then f c j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by dsimp [f]; rw [mul_comm]
  have hdiag : (∑ c : Fin K, ∑ j : Fin K, if j = c then (p.weights c : ℝ) else 0) = 1 := by
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, p.sum_coe_weights]
  have hgcj : ∑ c : Fin K, ∑ j : Fin K, g c j = (K : ℝ) := by
    have hinner (c : Fin K) : ∑ j : Fin K, g c j = ((K : ℝ) * (p.weights c : ℝ) + 1) / 2 := by
      dsimp [g]; rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, p.sum_coe_weights]
    simp_rw [hinner, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      p.sum_coe_weights, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_le : ∑ c : Fin K, ∑ j : Fin K, ((if c < j then f c j else 0) +
      (if j < c then f c j else 0) + (if j = c then (p.weights c : ℝ) else 0)) ≤
      ∑ c : Fin K, ∑ j : Fin K, g c j :=
    Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun j _ ↦ by
      rcases lt_trichotomy c j with hlt | rfl | hgt
      · simp only [hlt, not_lt.mpr hlt.le, hlt.ne', ite_true, ite_false, add_zero]; exact hfg c j
      · simp only [lt_irrefl, ite_false, ite_true, zero_add, g]; linarith
      · simp only [not_lt.mpr hgt.le, hgt, hgt.ne, ite_false, ite_true, zero_add, add_zero]
        exact hfg c j
  simp_rw [Finset.sum_add_distrib, hsymm, hdiag, hgcj] at hsum_le
  simp_rw [Finset.sum_filter]; linarith

/-- **Exponential decay upper bound on the Bhattacharyya MAP error sum** (`\label{app:map}`,
eq. (26)): whenever $B_{c,j}^{(n)} / n \ge \beta$ for all $c < j$ (with $n > 0$),
$\sum_{c < j} \sqrt{\pi_c \pi_j} e^{-B_{c,j}^{(n)}} \le \frac{K - 1}{2} e^{-\beta n}$. -/
theorem sum_bhattacharyya_error_le_exp_neg {K n : ℕ} (hn : 0 < n)
    (p : StdSimplex ℝ≥0 (Fin K)) (B : Fin K → Fin K → ℝ) {β : ℝ}
    (hB : ∀ c j : Fin K, c < j → β ≤ B c j / (n : ℝ)) :
    ∑ c : Fin K, ∑ j ∈ Finset.univ.filter (c < ·),
        Real.sqrt ((p.weights c : ℝ) * (p.weights j : ℝ)) * Real.exp (-B c j) ≤
      ((K : ℝ) - 1) / 2 * Real.exp (-β * (n : ℝ)) := by
  have hle : ∑ c : Fin K, ∑ j ∈ Finset.univ.filter (c < ·),
      Real.sqrt ((p.weights c : ℝ) * (p.weights j : ℝ)) * Real.exp (-B c j) ≤
      ∑ c : Fin K, ∑ j ∈ Finset.univ.filter (c < ·),
        Real.sqrt ((p.weights c : ℝ) * (p.weights j : ℝ)) * Real.exp (-β * (n : ℝ)) := by
    refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hmul := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (hB c j (Finset.mem_filter.mp hj).2)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
  refine hle.trans ?_; simp_rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_sqrt_prior_weights_mul_le p) (Real.exp_nonneg _)

/-- **Exponential decay upper bound on MAP error probability** (`\label{sec:rd}`,
eq. (26)): whenever $B_{c,j}^{(n)} / n \ge \beta$ for all $c < j$ (with $n > 0$),
$\Pr(\hat{c}_{\mathrm{MAP}}(X) \ne C) \le \frac{K - 1}{2} e^{-\beta n}$. -/
theorem prob_mapClassifier_ne_le_exp_neg {K n : ℕ} [Nonempty (Fin K)] (hn : 0 < n)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ ι)
    {R : Fin K → Matrix ι ι ℝ} (hR : ∀ c : Fin K, (R c).PosDef) {β : ℝ}
    (hB : ∀ c j : Fin K, c < j →
      β ≤ gaussianBhattacharyyaDist (μ c) (μ j) (R c) (R j) / (n : ℝ)) :
    (augmentedSourceMeasure p μ R).real {z | mapClassifier p μ R z.2 ≠ z.1} ≤
      ((K : ℝ) - 1) / 2 * Real.exp (-β * (n : ℝ)) :=
  (prob_mapClassifier_ne_le_bhattacharyya p μ hR).trans
    (sum_bhattacharyya_error_le_exp_neg hn p
      (fun c j ↦ gaussianBhattacharyyaDist (μ c) (μ j) (R c) (R j)) hB)

/-- **Exponential convergence of the Bhattacharyya MAP error bound to zero as $n \to \infty$**
(`\label{sec:rd}`, lines 726–727): for fixed mixture order $K$ and positive
per-dimension separation $\beta > 0$, $\frac{K - 1}{2} e^{-\beta n} \to 0$ as $n \to \infty$. -/
theorem tendsto_bhattacharyya_upper_bound_zero (K : ℕ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ ((K : ℝ) - 1) / 2 * Real.exp (-β * (n : ℝ))) atTop (nhds 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.Tendsto.const_mul_atTop hβ tendsto_natCast_atTop_atTop)).const_mul (((K : ℝ) - 1) / 2)
  rw [mul_zero] at h; exact h.congr fun n ↦ by simp only [Function.comp_apply, neg_mul]

end BhattacharyyaBound

/-! ### 3. Proper-Complex CSI Bhattacharyya Overlap and Distance (`\label{app:map}`, eq. (25)) -/

section ComplexBhattacharyya

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pairwise Bhattacharyya overlap integral
$\rho_{c,j}^{(n)} = \int_{\mathbb{C}^n} \sqrt{f_c(z) f_j(z)}\,dz$ for proper complex Gaussian
densities $\mathcal{CN}(\mu_c, C_c)$. -/
def complexGaussianBhattacharyyaOverlap (μ₁ μ₂ : ι → ℂ) (C₁ C₂ : Matrix ι ι ℂ) : ℝ :=
  ∫ z : ι → ℂ,
    Real.sqrt (properComplexGaussianPDFReal μ₁ C₁ z * properComplexGaussianPDFReal μ₂ C₂ z)

/-- Definitional unfolding of `complexGaussianBhattacharyyaOverlap`. -/
theorem complexGaussianBhattacharyyaOverlap_def (μ₁ μ₂ : ι → ℂ) (C₁ C₂ : Matrix ι ι ℂ) :
    complexGaussianBhattacharyyaOverlap μ₁ μ₂ C₁ C₂ =
      ∫ z : ι → ℂ, Real.sqrt
        (properComplexGaussianPDFReal μ₁ C₁ z * properComplexGaussianPDFReal μ₂ C₂ z) := by rfl

/-- Closed-form pairwise Bhattacharyya distance for proper complex Gaussians
$\mathcal{CN}(\mu_1, C_1)$ and $\mathcal{CN}(\mu_2, C_2)$ (`\label{app:map}`, eq. (25) with exact
proper-complex normalization $(1/4, 1)$):
$B_{1,2}^{(n)} = \frac{1}{4}\mathrm{Re}\bigl((\mu_1 - \mu_2)^{\mathrm{H}}
\bigl(\frac{C_1 + C_2}{2}\bigr)^{-1}(\mu_1 - \mu_2)\bigr) +
\ln\frac{\det((C_1 + C_2)/2)}{\sqrt{\det C_1 \det C_2}}$. -/
def complexGaussianBhattacharyyaDist (μ₁ μ₂ : ι → ℂ) (C₁ C₂ : Matrix ι ι ℂ) : ℝ :=
  (1 / 4 : ℝ) * (star (μ₁ - μ₂) ⬝ᵥ ((2⁻¹ : ℂ) • (C₁ + C₂))⁻¹ *ᵥ (μ₁ - μ₂)).re +
    Real.log (((2⁻¹ : ℂ) • (C₁ + C₂)).det.re / Real.sqrt (C₁.det.re * C₂.det.re))

/-- Definitional unfolding of `complexGaussianBhattacharyyaDist`. -/
theorem complexGaussianBhattacharyyaDist_def (μ₁ μ₂ : ι → ℂ) (C₁ C₂ : Matrix ι ι ℂ) :
    complexGaussianBhattacharyyaDist μ₁ μ₂ C₁ C₂ =
      (1 / 4 : ℝ) * (star (μ₁ - μ₂) ⬝ᵥ ((2⁻¹ : ℂ) • (C₁ + C₂))⁻¹ *ᵥ (μ₁ - μ₂)).re +
        Real.log (((2⁻¹ : ℂ) • (C₁ + C₂)).det.re / Real.sqrt (C₁.det.re * C₂.det.re)) := by rfl

private lemma det_complexGaussianRealCovariance_of_posDef {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    (complexGaussianRealCovariance C).det = ((2⁻¹ : ℝ) ^ Fintype.card ι * C.det.re) ^ 2 := by
  rw [complexGaussianRealCovariance_def, Matrix.det_smul, Matrix.det_realify]
  simp only [Fintype.card_sum, RCLike.normSq_to_complex, Complex.normSq_apply,
    (Complex.pos_iff.mp hC.det_pos).2.symm, mul_zero, add_zero, pow_add]; ring

/-- **Identification of `complexGaussianBhattacharyyaDist` with real split-coordinate
`gaussianBhattacharyyaDist`** (`\label{app:map}`, eq. (25)): for positive-definite Hermitian
covariances $C_1, C_2$, the proper-complex Bhattacharyya distance equals the $2n$-dimensional real
Gaussian Bhattacharyya distance of
`(complexToRealEuclidean ι μ_c, complexGaussianRealCovariance C_c)`. -/
theorem complexGaussianBhattacharyyaDist_eq_real (μ₁ μ₂ : ι → ℂ)
    {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    complexGaussianBhattacharyyaDist μ₁ μ₂ C₁ C₂ =
      gaussianBhattacharyyaDist (complexToRealEuclidean ι μ₁) (complexToRealEuclidean ι μ₂)
        (complexGaussianRealCovariance C₁) (complexGaussianRealCovariance C₂) := by
  let Cmix : Matrix ι ι ℂ := (2⁻¹ : ℂ) • (C₁ + C₂)
  have hcov : gaussianMixtureCov (1 / 2) (complexGaussianRealCovariance C₁)
      (complexGaussianRealCovariance C₂) = complexGaussianRealCovariance Cmix := by
    rw [gaussianMixtureCov_def, complexGaussianRealCovariance_def,
      complexGaussianRealCovariance_def, complexGaussianRealCovariance_def,
      show Cmix = (2⁻¹ : ℝ) • (C₁ + C₂) by ext i j; simp [Cmix, Complex.real_smul],
      Matrix.realify_smul, Matrix.realify_add, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) = (2⁻¹ : ℝ) by norm_num]
    simp only [smul_add, smul_smul]; abel
  have hCmix := (posDef_complexGaussianRealCovariance_iff Cmix).mp
    (hcov ▸ posDef_gaussianMixtureCov ((posDef_complexGaussianRealCovariance_iff C₁).mpr hC₁)
      ((posDef_complexGaussianRealCovariance_iff C₂).mpr hC₂) ⟨by norm_num, by norm_num⟩)
  have hinv : (complexGaussianRealCovariance Cmix)⁻¹ = (2 : ℝ) • (Cmix⁻¹).realify :=
    Matrix.inv_eq_left_inv <| by
      rw [complexGaussianRealCovariance_def, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← Matrix.realify_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCmix.det_pos.ne')]
      norm_num
  have hquad : ⟪complexToRealEuclidean ι μ₁ - complexToRealEuclidean ι μ₂,
      (complexGaussianRealCovariance Cmix)⁻¹.toEuclideanLin
        (complexToRealEuclidean ι μ₁ - complexToRealEuclidean ι μ₂)⟫ =
      2 * (star (μ₁ - μ₂) ⬝ᵥ Cmix⁻¹ *ᵥ (μ₁ - μ₂)).re := by
    rw [← map_sub, hinv, EuclideanSpace.inner_eq_star_dotProduct]
    have hz : ((complexToRealEuclidean ι) (μ₁ - μ₂)).ofLp =
        Sum.elim (fun i ↦ ((μ₁ - μ₂) i).re) (fun i ↦ ((μ₁ - μ₂) i).im) := by
      ext j; cases j <;> simp
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial, hz]
    rw [dotProduct_comm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact congrArg (2 * ·) (Matrix.dotProduct_realify_mulVec Cmix⁻¹ (μ₁ - μ₂))
  have hd₁ : 0 < C₁.det.re := (Complex.pos_iff.mp hC₁.det_pos).1
  have hd₂ : 0 < C₂.det.re := (Complex.pos_iff.mp hC₂.det_pos).1
  set c : ℝ := (2⁻¹ : ℝ) ^ Fintype.card ι
  have hdet_ratio : (complexGaussianRealCovariance Cmix).det /
      Real.sqrt ((complexGaussianRealCovariance C₁).det *
        (complexGaussianRealCovariance C₂).det) =
      (Cmix.det.re / Real.sqrt (C₁.det.re * C₂.det.re)) ^ 2 := by
    rw [det_complexGaussianRealCovariance_of_posDef hCmix,
      det_complexGaussianRealCovariance_of_posDef hC₁,
      det_complexGaussianRealCovariance_of_posDef hC₂]
    change (c * Cmix.det.re) ^ 2 / Real.sqrt ((c * C₁.det.re) ^ 2 * (c * C₂.det.re) ^ 2) = _
    rw [show (c * C₁.det.re) ^ 2 * (c * C₂.det.re) ^ 2 = (c ^ 2 * (C₁.det.re * C₂.det.re)) ^ 2
        by ring, Real.sqrt_sq (mul_nonneg (sq_nonneg c) (mul_nonneg hd₁.le hd₂.le)),
      div_pow, Real.sq_sqrt (mul_pos hd₁ hd₂).le]; field_simp [(by positivity : 0 < c).ne']
  rw [complexGaussianBhattacharyyaDist_def, gaussianBhattacharyyaDist_def, hcov, hquad,
    hdet_ratio, Real.log_pow]; dsimp only [Cmix]; push_cast; ring

/-- **Closed-form proper-complex Gaussian Bhattacharyya overlap integral** (`\label{sec:rd}`,
eq. (25)): for positive-definite Hermitian covariances $C_1, C_2$,
$\int_{\mathbb{C}^n} \sqrt{f_1(z) f_2(z)}\,dz = \exp(-B_{1,2}^{(n)})$. -/
theorem complexGaussianBhattacharyyaOverlap_eq_exp_neg (μ₁ μ₂ : ι → ℂ)
    {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    complexGaussianBhattacharyyaOverlap μ₁ μ₂ C₁ C₂ =
      Real.exp (-complexGaussianBhattacharyyaDist μ₁ μ₂ C₁ C₂) := by
  let e := (complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv
  let g : EuclideanSpace ℝ (ι ⊕ ι) → ℝ := fun x ↦ Real.sqrt
    (multivariateGaussianPDFReal (complexToRealEuclidean ι μ₁) (complexGaussianRealCovariance C₁) x
      * multivariateGaussianPDFReal (complexToRealEuclidean ι μ₂)
        (complexGaussianRealCovariance C₂) x)
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_complexToRealEuclidean.congr (by fun_prop)
      (Filter.Eventually.of_forall fun z ↦ by simp [e])
  have hint_eq : (∫ z : ι → ℂ, Real.sqrt (properComplexGaussianPDFReal μ₁ C₁ z *
      properComplexGaussianPDFReal μ₂ C₂ z)) = ∫ x : EuclideanSpace ℝ (ι ⊕ ι), g x := by
    rw [← hmp.integral_comp' g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [g, e, Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
    rw [properComplexGaussianPDFReal_eq_multivariateGaussianPDFReal μ₁ z hC₁,
      properComplexGaussianPDFReal_eq_multivariateGaussianPDFReal μ₂ z hC₂]
  rw [complexGaussianBhattacharyyaOverlap_def, hint_eq, ← gaussianBhattacharyyaOverlap_def,
    gaussianBhattacharyyaOverlap_eq_exp_neg_gaussianBhattacharyyaDist _ _
      ((posDef_complexGaussianRealCovariance_iff C₁).mpr hC₁)
      ((posDef_complexGaussianRealCovariance_iff C₂).mpr hC₂),
    ← complexGaussianBhattacharyyaDist_eq_real μ₁ μ₂ hC₁ hC₂]

/-- **Zero-mean CSI specialization of `complexGaussianBhattacharyyaDist`** (`\label{app:map}`,
lines 719–720): for proper-complex CSI with $\mu_1 = \mu_2 = 0$, only the log-determinant term
remains. -/
theorem complexGaussianBhattacharyyaDist_zero_mean (C₁ C₂ : Matrix ι ι ℂ) :
    complexGaussianBhattacharyyaDist (0 : ι → ℂ) (0 : ι → ℂ) C₁ C₂ =
      Real.log (((2⁻¹ : ℂ) • (C₁ + C₂)).det.re / Real.sqrt (C₁.det.re * C₂.det.re)) := by
  rw [complexGaussianBhattacharyyaDist_def]; simp

end ComplexBhattacharyya

end Papers.arxiv_2605_15507
