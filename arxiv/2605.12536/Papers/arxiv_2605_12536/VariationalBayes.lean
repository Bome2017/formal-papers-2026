module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Variational Bayes, Predictive Coding, and Free Energy Decompositions

Formalization of Sections 3.1, 3.2, and 3.3.1 (`3-bays/3_bays.tex`) of `arXiv:2605.12536v1`
(see `Papers.arxiv_2605_12536.ActiveInference` for Section 3.3.2):

1. **Variational Inference, Taylor Expansions, and ELBO (Section 3.1)**:
   marginal evidence `obsMarginal`, Bayes posterior `bayesPosterior` as the $\beta = 1$ Gibbs
   distribution, 1D/multivariate second-order Taylor expansions (`taylor_second_order_1d`,
   `taylor_second_order_fderiv`, `taylor_second_order_joint`), `elbo`, exact gap
   $\log p(o) - \mathrm{ELBO}(q) = \mathcal{D}(q \parallel p(\cdot \mid o)) \ge 0$, and expected
   ELBO inequality.
2. **Predictive Coding and Hierarchical Gaussian Models (Section 3.2)**:
   observation model `predictiveCodingObsModel`, linear-Gaussian MAP mode `predictiveCodingMapMode`
   (`predictiveCodingMapMode_unique_min`), Fréchet Jacobian `predictiveCodingJacobian`,
   positive-definite Laplace precision/covariance (`laplacePosteriorPrec`, `laplacePosteriorCov`),
   `multivariateGaussianPDF` backed by `TauCeti.Probability.multivariateGaussianPDFReal` and
   diagonal factorization into `gaussianPDFReal`, hierarchical prior `hierarchicalPriorProd`,
   `gaussianLayerNLL`, `hierarchicalGaussianElbo`, and isotropic log-determinant reduction
   $2 n_l \log \sigma_l$.
3. **Variational Free Energy Decompositions (Section 3.3.1)**: Helmholtz energy–entropy and
complexity–accuracy decompositions,
   posterior KL plus sensory surprisal decomposition, and $-\log p(o) \ge 0$.

## Main declarations

- `obsMarginal`, `bayesPosterior`, `bayesGibbsEnergy`, `bayesGibbsDist`, `taylor_second_order_1d`,
  `taylor_second_order_fderiv`, `elbo`, `log_obsMarginal_sub_elbo_eq_discreteKLDiv`,
  `elbo_le_log_obsMarginal`, `expectedElbo_le`.
- `predictiveCodingObsModel`, `predictiveCodingMapMode`, `predictiveCodingMapMode_unique_min`,
  `predictiveCodingJacobian`, `laplacePosteriorPrec`, `laplacePosteriorCov`,
  `multivariateGaussianPDF`, `multivariateGaussianPDF_diagonal`, `hierarchicalPriorProd`,
  `gaussianLayerNLL`, `hierarchicalGaussianElbo`.
- `variationalFreeEnergy`, `variationalFreeEnergy_eq_helmholtz`,
  `variationalFreeEnergy_eq_complexity_sub_accuracy`,
  `variationalFreeEnergy_eq_posteriorKL_sub_logEvidence`, `sensorySurprisal_nonneg`
  (all under `Papers.arxiv_2605_12536`).

## Source correspondence

Corresponds to Sections 3.1–3.3.1 (`3-bays/3_bays.tex:1-354`) of `arXiv:2605.12536v1`. See
`Papers/arxiv_2605_12536/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2605_12536/Errata.lean` for verified discrepancies (`3_bays.tex:194-213`, `:345`).
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

/-! ### 1. Section 3.1: Variational Inference, Gibbs Posterior, and ELBO -/

section VariationalInference

variable {O X : Type*}

/-- Marginal observation probability (model evidence)
$p(o) = \sum_{\hat{x} \in \Omega_X} p(o \mid \hat{x}) p(\hat{x})$ (Section 3.1). -/
def obsMarginal [Fintype X] (pX : X → ℝ) (pO : X → O → ℝ) (o : O) : ℝ :=
  ∑ x : X, pO x o * pX x

/-- Unfolding lemma for `obsMarginal`. -/
lemma obsMarginal_def [Fintype X] (pX : X → ℝ) (pO : X → O → ℝ) (o : O) :
    obsMarginal pX pO o = ∑ x : X, pO x o * pX x := by rfl

@[grind =]
lemma obsMarginal_apply [Fintype X] (pX : X → ℝ) (pO : X → O → ℝ) (o : O) :
    obsMarginal pX pO o = ∑ x : X, pO x o * pX x := by rfl

/-- If `pX` is a probability distribution and `pO x` is a probability distribution for each `x`,
then `obsMarginal pX pO` is a probability distribution over `O`. -/
theorem isProbDist_obsMarginal [Fintype O] [Fintype X] {pX : X → ℝ} {pO : X → O → ℝ}
    (hpX : IsProbDist pX) (hpO : ∀ x, IsProbDist (pO x)) :
    IsProbDist (obsMarginal pX pO) := by
  rw [isProbDist_iff]
  refine ⟨fun o ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg ((hpO x).nonneg o) (hpX.nonneg x), ?_⟩
  simp_rw [obsMarginal_apply]
  rw [Finset.sum_comm]
  have hrow : ∀ x : X, (∑ o : O, pO x o * pX x) = pX x := fun x ↦ by
    rw [← Finset.sum_mul, (hpO x).sum_eq_one, one_mul]
  simp_rw [hrow, hpX.sum_eq_one]

/-- Exact Bayes posterior
$p(x \mid o) = \frac{p(o \mid x) p(x)}{\sum_{\hat{x}} p(o \mid \hat{x}) p(\hat{x})}$
(Section 3.1). -/
def bayesPosterior [Fintype X] (pX : X → ℝ) (pO : X → O → ℝ) (o : O) (x : X) : ℝ :=
  (pO x o * pX x) / obsMarginal pX pO o

/-- Unfolding lemma for `bayesPosterior`. -/
lemma bayesPosterior_def [Fintype X] (pX : X → ℝ) (pO : X → O → ℝ) (o : O) (x : X) :
    bayesPosterior pX pO o x = (pO x o * pX x) / obsMarginal pX pO o := by rfl

@[grind =]
lemma bayesPosterior_apply [Fintype X] (pX : X → ℝ) (pO : X → O → ℝ) (o : O) (x : X) :
    bayesPosterior pX pO o x = (pO x o * pX x) / obsMarginal pX pO o := by rfl

/-- Whenever `0 < obsMarginal pX pO o` and the prior and likelihood are nonnegative,
`bayesPosterior pX pO o` is a probability distribution on `X`. -/
theorem isProbDist_bayesPosterior [Fintype X] {pX : X → ℝ} {pO : X → O → ℝ} {o : O}
    (hpX : ∀ x, 0 ≤ pX x) (hpO : ∀ x, 0 ≤ pO x o) (hpos : 0 < obsMarginal pX pO o) :
    IsProbDist (bayesPosterior pX pO o) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ div_nonneg (mul_nonneg (hpO x) (hpX x)) hpos.le, ?_⟩
  simp_rw [bayesPosterior_apply, ← Finset.sum_div, ← obsMarginal_def]
  exact div_self hpos.ne'

/-- Bayesian inference energy functional $\bm{E}(x \mid o) = -\log p(o \mid x) - \log p(x)$
(Section 3.1). -/
def bayesGibbsEnergy (pX : X → ℝ) (pO : X → O → ℝ) (o : O) (x : X) : ℝ :=
  -Real.log (pO x o) - Real.log (pX x)

/-- Unfolding lemma for `bayesGibbsEnergy`. -/
lemma bayesGibbsEnergy_def (pX : X → ℝ) (pO : X → O → ℝ) (o : O) (x : X) :
    bayesGibbsEnergy pX pO o x = -Real.log (pO x o) - Real.log (pX x) := by rfl

/-- The $\beta = 1$ Gibbs distribution induced by `bayesGibbsEnergy` (Section 3.1). -/
def bayesGibbsDist [Fintype X] (pX : X → ℝ) (pO : X → O → ℝ) (o : O) (x : X) : ℝ :=
  Real.exp (-bayesGibbsEnergy pX pO o x) / ∑ x' : X, Real.exp (-bayesGibbsEnergy pX pO o x')

/-- Unfolding lemma for `bayesGibbsDist`. -/
lemma bayesGibbsDist_def [Fintype X] (pX : X → ℝ) (pO : X → O → ℝ) (o : O) (x : X) :
    bayesGibbsDist pX pO o x =
      Real.exp (-bayesGibbsEnergy pX pO o x) /
        ∑ x' : X, Real.exp (-bayesGibbsEnergy pX pO o x') := by rfl

/-- **Equivalence between Bayes' theorem and the $\beta = 1$ Gibbs distribution** (Section 3.1):
for positive prior $p(x) > 0$ and likelihood $p(o \mid x) > 0$, `bayesGibbsDist` coincides
pointwise with `bayesPosterior`. -/
theorem bayesGibbsDist_eq_bayesPosterior [Fintype X] {pX : X → ℝ} {pO : X → O → ℝ} {o : O}
    (hpX : ∀ x, 0 < pX x) (hpO : ∀ x, 0 < pO x o) (x : X) :
    bayesGibbsDist pX pO o x = bayesPosterior pX pO o x := by
  have hterm : ∀ x' : X, Real.exp (-bayesGibbsEnergy pX pO o x') = pO x' o * pX x' := fun x' ↦ by
    rw [bayesGibbsEnergy_def]
    have heq : -(-Real.log (pO x' o) - Real.log (pX x')) =
        Real.log (pO x' o) + Real.log (pX x') := by ring
    rw [heq, Real.exp_add, Real.exp_log (hpO x'), Real.exp_log (hpX x')]
  rw [bayesGibbsDist_def, bayesPosterior_def, obsMarginal_def]
  simp_rw [hterm]

/-- The Evidence Lower Bound
$\mathrm{ELBO}(q) = \mathbb{E}_q[\log p(o, x)] - \mathbb{E}_q[\log q(x)]$
for an approximate posterior $q$ and joint model $p_{\mathrm{joint}}$ on $X$
(Eq. 3.3, Section 3.1). -/
def elbo [Fintype X] (q p_joint : X → ℝ) : ℝ :=
  (∑ x : X, q x * Real.log (p_joint x)) - ∑ x : X, q x * Real.log (q x)

/-- Unfolding lemma for `elbo`. -/
lemma elbo_def [Fintype X] (q p_joint : X → ℝ) :
    elbo q p_joint =
      (∑ x : X, q x * Real.log (p_joint x)) - ∑ x : X, q x * Real.log (q x) := by rfl

/-- ELBO rewritten in terms of Shannon entropy and discrete cross-entropy:
$\mathrm{ELBO}(q) = \mathcal{H}(q) - \mathcal{H}(q, p_{\mathrm{joint}})$. -/
theorem elbo_eq_finiteShannonEntropy_sub_finiteCrossEntropy [Fintype X] (q p_joint : X → ℝ) :
    elbo q p_joint = finiteShannonEntropy q - finiteCrossEntropy q p_joint := by
  rw [elbo_def, finiteShannonEntropy_def, finiteCrossEntropy_def]
  ring

/-- **Exact ELBO identity (Blei et al. 2017, Section 3.1)**:
for any approximate posterior distribution $q$, nonnegative prior $p(x) \ge 0$, and likelihood
$p(o \mid x) \ge 0$ with $p(o) > 0$ such that $q$ is absolutely continuous with respect to
$x \mapsto p(o \mid x) p(x)$,
$$\log p(o) - \mathrm{ELBO}(q) = \mathcal{D}(q \parallel p(\cdot \mid o)).$$ -/
theorem log_obsMarginal_sub_elbo_eq_discreteKLDiv [Fintype X] {q pX : X → ℝ} {pO : X → O → ℝ}
    {o : O} (hq : IsProbDist q) (hpX : ∀ x, 0 ≤ pX x) (hpO : ∀ x, 0 ≤ pO x o)
    (hpos : 0 < obsMarginal pX pO o) (hsupp : ∀ x, pO x o * pX x = 0 → q x = 0) :
    Real.log (obsMarginal pX pO o) - elbo q (fun x ↦ pO x o * pX x) =
      discreteKLDiv q (bayesPosterior pX pO o) := by
  rw [elbo_def, discreteKLDiv_eq_sum]
  have hlogZ : Real.log (obsMarginal pX pO o) =
      ∑ x : X, q x * Real.log (obsMarginal pX pO o) := by
    rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
  rw [hlogZ, show (∑ x : X, q x * Real.log (obsMarginal pX pO o)) -
        ((∑ x : X, q x * Real.log (pO x o * pX x)) - ∑ x : X, q x * Real.log (q x)) =
      ∑ x : X, (q x * Real.log (obsMarginal pX pO o) -
        q x * Real.log (pO x o * pX x) + q x * Real.log (q x)) from by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hqx : q x = 0
  · simp [hqx]
  · have hqx_pos : 0 < q x := lt_of_le_of_ne (hq.nonneg x) (Ne.symm hqx)
    have hpx : pO x o * pX x ≠ 0 := mt (hsupp x) hqx
    have hpx_pos : 0 < pO x o * pX x :=
      lt_of_le_of_ne (mul_nonneg (hpO x) (hpX x)) hpx.symm
    have hpost_pos : 0 < bayesPosterior pX pO o x := div_pos hpx_pos hpos
    rw [Real.log_div hqx_pos.ne' hpost_pos.ne', bayesPosterior_apply,
      Real.log_div hpx_pos.ne' hpos.ne']
    ring

/-- **Evidence Lower Bound inequality (Section 3.1)**:
$\mathrm{ELBO}(q) \le \log p(o)$. -/
theorem elbo_le_log_obsMarginal [Fintype X] {q pX : X → ℝ} {pO : X → O → ℝ} {o : O}
    (hq : IsProbDist q) (hpX : ∀ x, 0 ≤ pX x) (hpO : ∀ x, 0 ≤ pO x o)
    (hpos : 0 < obsMarginal pX pO o) (hsupp : ∀ x, pO x o * pX x = 0 → q x = 0) :
    elbo q (fun x ↦ pO x o * pX x) ≤ Real.log (obsMarginal pX pO o) := by
  have hpost := isProbDist_bayesPosterior hpX hpO hpos
  have hkl : 0 ≤ discreteKLDiv q (bayesPosterior pX pO o) :=
    discreteKLDiv_nonneg hq.nonneg hpost.nonneg hq.sum_eq_one hpost.sum_eq_one fun x hx ↦ by
      rw [bayesPosterior_apply, div_eq_zero_iff] at hx
      exact hsupp x (hx.resolve_right hpos.ne')
  linarith [log_obsMarginal_sub_elbo_eq_discreteKLDiv hq hpX hpO hpos hsupp]

/-- Discrete KL divergence $\mathcal{D}(p \parallel q)$ between probability distributions $p, q$
with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$ vanishes if and only if $p = q$. -/
theorem discreteKLDiv_eq_zero_iff_of_supp [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ x, q x = 0 → p x = 0) :
    discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact discreteKLDiv_self p⟩
  have hterm_nn : ∀ x : X, 0 ≤ p x * Real.log (p x / q x) - (p x - q x) := fun x ↦ by
    by_cases hpx : p x = 0
    · simp [hpx, hq.nonneg x]
    · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
      have hqx : q x ≠ 0 := mt (hsupp x) hpx
      have hq_pos : 0 < q x := lt_of_le_of_ne (hq.nonneg x) (Ne.symm hqx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]]
        at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [hp_pos.ne']
      linarith
  have hsum_zero : ∑ x : X, (p x * Real.log (p x / q x) - (p x - q x)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, h0,
      hp.sum_eq_one, hq.sum_eq_one, sub_self, sub_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nn x).mp hsum_zero
  ext x
  have hx := hall x (Finset.mem_univ x)
  by_cases hpx : p x = 0
  · simp [hpx] at hx
    linarith
  · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
    have hqx : q x ≠ 0 := mt (hsupp x) hpx
    have hq_pos : 0 < q x := lt_of_le_of_ne (hq.nonneg x) (Ne.symm hqx)
    have hlog_eq : Real.log (q x / p x) = q x / p x - 1 := by
      rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]]
      have hdiv : p x * (q x / p x - 1) = q x - p x := by field_simp [hp_pos.ne']
      nlinarith
    have hrat : q x / p x = 1 := by
      by_contra hne
      have hsub_ne : q x / p x - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hlt := Real.add_one_lt_exp hsub_ne
      have hexp : Real.exp (q x / p x - 1) = q x / p x := by
        rw [← hlog_eq, Real.exp_log (div_pos hq_pos hp_pos)]
      linarith
    exact ((div_eq_one_iff_eq hp_pos.ne').mp hrat).symm

/-- **ELBO tightness characterization**: $\mathrm{ELBO}(q) = \log p(o)$ if and only if
$q = p(\cdot \mid o)$. -/
theorem elbo_eq_log_obsMarginal_iff [Fintype X] {q pX : X → ℝ} {pO : X → O → ℝ} {o : O}
    (hq : IsProbDist q) (hpX : ∀ x, 0 ≤ pX x) (hpO : ∀ x, 0 ≤ pO x o)
    (hpos : 0 < obsMarginal pX pO o) (hsupp : ∀ x, pO x o * pX x = 0 → q x = 0) :
    elbo q (fun x ↦ pO x o * pX x) = Real.log (obsMarginal pX pO o) ↔
      q = bayesPosterior pX pO o := by
  have hpost := isProbDist_bayesPosterior hpX hpO hpos
  have hsupp_post : ∀ x, bayesPosterior pX pO o x = 0 → q x = 0 := fun x hx ↦ by
    rw [bayesPosterior_apply, div_eq_zero_iff] at hx
    exact hsupp x (hx.resolve_right hpos.ne')
  rw [eq_comm, ← sub_eq_zero, log_obsMarginal_sub_elbo_eq_discreteKLDiv hq hpX hpO hpos hsupp,
    discreteKLDiv_eq_zero_iff_of_supp hq hpost hsupp_post]

/-- **Expected ELBO inequality across observations** (Section 3.1, `\cite{blei17}`):
for any data distribution `pObs` on `O` and parameterized variational family `q : O → X → ℝ`,
the expected ELBO lower-bounds expected model evidence $\mathbb{E}[\log p(O)]$ with gap equal to
expected KL divergence $\mathbb{E}[\mathcal{D}(q(\cdot; O) \parallel p(\cdot \mid O))]$. -/
theorem expectedElbo_eq_expectedLogEvidence_sub_expectedKL [Fintype O] [Fintype X]
    {q : O → X → ℝ} {pObs : O → ℝ} {pX : X → ℝ} {pO : X → O → ℝ}
    (hq : ∀ o, IsProbDist (q o)) (hpX : ∀ x, 0 ≤ pX x) (hpO : ∀ x o, 0 ≤ pO x o)
    (hpos : ∀ o, 0 < obsMarginal pX pO o)
    (hsupp : ∀ o x, pO x o * pX x = 0 → q o x = 0) :
    (∑ o : O, pObs o * elbo (q o) (fun x ↦ pO x o * pX x)) =
      (∑ o : O, pObs o * Real.log (obsMarginal pX pO o)) -
        ∑ o : O, pObs o * discreteKLDiv (q o) (bayesPosterior pX pO o) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [← log_obsMarginal_sub_elbo_eq_discreteKLDiv (hq o) hpX (fun x ↦ hpO x o)
    (hpos o) (hsupp o)]
  ring

/-- Expected ELBO lower bound $\mathbb{E}[\mathrm{ELBO}(q)] \le \mathbb{E}[\log p(O)]$. -/
theorem expectedElbo_le [Fintype O] [Fintype X]
    {q : O → X → ℝ} {pObs : O → ℝ} {pX : X → ℝ} {pO : X → O → ℝ}
    (hpObs : ∀ o, 0 ≤ pObs o) (hq : ∀ o, IsProbDist (q o)) (hpX : ∀ x, 0 ≤ pX x)
    (hpO : ∀ x o, 0 ≤ pO x o) (hpos : ∀ o, 0 < obsMarginal pX pO o)
    (hsupp : ∀ o x, pO x o * pX x = 0 → q o x = 0) :
    (∑ o : O, pObs o * elbo (q o) (fun x ↦ pO x o * pX x)) ≤
      ∑ o : O, pObs o * Real.log (obsMarginal pX pO o) := by
  refine Finset.sum_le_sum fun o _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (elbo_le_log_obsMarginal (hq o) hpX (fun x ↦ hpO x o) (hpos o) (hsupp o)) (hpObs o)

open Asymptotics Filter ContinuousLinearMap in
/-- **1D second-order Taylor expansion** (`3_bays.tex:52-63`): for any $C^2$ log-posterior
$\ell : \mathbb{R} \to \mathbb{R}$ around $\hat{x}$,
$\ell(x) = \ell(\hat{x}) + \ell'(\hat{x})(x - \hat{x}) +
\frac{1}{2}\ell''(\hat{x})(x - \hat{x})^2 + o((x - \hat{x})^2)$. -/
theorem taylor_second_order_1d {ℓ : ℝ → ℝ} {x₀ : ℝ} (hℓ : ContDiff ℝ 2 ℓ) :
    (fun x ↦ ℓ x - (ℓ x₀ + deriv ℓ x₀ * (x - x₀) +
      (1 / 2) * deriv (deriv ℓ) x₀ * (x - x₀) ^ 2)) =o[nhds x₀]
      fun x ↦ (x - x₀) ^ 2 := by
  have h := taylor_isLittleO_univ hℓ (x₀ := x₀)
  have heq : ∀ x, taylorWithinEval ℓ 2 Set.univ x₀ x =
      ℓ x₀ + deriv ℓ x₀ * (x - x₀) + (1 / 2) * deriv (deriv ℓ) x₀ * (x - x₀) ^ 2 := fun x ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [iteratedDerivWithin_univ, iteratedDeriv_succ', iteratedDeriv_zero]
    ring
  simpa only [heq] using h

open Asymptotics Filter ContinuousLinearMap in
/-- **Multivariable second-order Fréchet Taylor expansion** (`3_bays.tex:65-76`): for any $C^2$
function $\ell : E \to \mathbb{R}$ on a real normed vector space,
$\ell(z) = \ell(z_0) + D\ell(z_0)(z - z_0) + \frac{1}{2} D^2\ell(z_0)(z - z_0, z - z_0) +
o(\|z - z_0\|^2)$. -/
theorem taylor_second_order_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ : E → ℝ} {z₀ : E} (hℓ : ContDiff ℝ 2 ℓ) :
    (fun z ↦ ℓ z - (ℓ z₀ + fderiv ℝ ℓ z₀ (z - z₀) +
      (1 / 2) * fderiv ℝ (fderiv ℝ ℓ) z₀ (z - z₀) (z - z₀))) =o[nhds z₀]
      fun z ↦ ‖z - z₀‖ ^ 2 := by
  rw [isLittleO_iff]
  intro c hc
  have hf1 : ContDiff ℝ 1 (fderiv ℝ ℓ) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl] at hℓ
    exact hℓ.fderiv_right (le_refl _)
  have hcont : Continuous (fderiv ℝ (fderiv ℝ ℓ)) := hf1.continuous_fderiv (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont z₀ c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  set h := z - z₀
  have hline : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(z₀ + t • h) - z₀‖ < δ := fun t ht ↦ by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have hle : t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    have hzd : ‖h‖ < δ := by simpa [h, dist_eq_norm] using hz
    linarith
  have hd_path : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z₀ + s • h) h t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const h).const_add z₀
  have hdiff_f : Differentiable ℝ ℓ := hℓ.differentiable (by simp)
  have hdiff_df : Differentiable ℝ (fderiv ℝ ℓ) := hf1.differentiable (by simp)
  let R : ℝ → ℝ := fun t ↦
    ℓ (z₀ + t • h) - ℓ z₀ - t * fderiv ℝ ℓ z₀ h -
      (1 / 2) * t ^ 2 * fderiv ℝ (fderiv ℝ ℓ) z₀ h h
  let R' : ℝ → ℝ := fun t ↦
    fderiv ℝ ℓ (z₀ + t • h) h - fderiv ℝ ℓ z₀ h - t * fderiv ℝ (fderiv ℝ ℓ) z₀ h h
  have hR_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt R (R' t) (Set.Icc 0 1) t :=
      fun t _ ↦ by
    have h1 := (hdiff_f (z₀ + t • h)).hasFDerivAt.comp_hasDerivAt t (hd_path t)
    have h2 := (hasDerivAt_id t).mul_const (fderiv ℝ ℓ z₀ h)
    have h3 :=
      ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (fderiv ℝ (fderiv ℝ ℓ) z₀ h h)
    convert (((h1.sub_const (ℓ z₀)).sub h2).sub h3).hasDerivWithinAt (s := Set.Icc 0 1) using 1
    · ext s; simp [R]
    · simp [R']
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ ℓ (z₀ + t • h) h - t * fderiv ℝ (fderiv ℝ ℓ) z₀ h h
  have hR'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖R' t‖ ≤ c * ‖h‖ ^ 2 := fun t ht ↦ by
    have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt ψ
          (fderiv ℝ (fderiv ℝ ℓ) (z₀ + s • h) h h - fderiv ℝ (fderiv ℝ ℓ) z₀ h h)
          (Set.Icc 0 1) s := fun s _ ↦ by
      have ha : HasDerivAt (fun u ↦ fderiv ℝ ℓ (z₀ + u • h))
          (fderiv ℝ (fderiv ℝ ℓ) (z₀ + s • h) h) s :=
        (hdiff_df (z₀ + s • h)).hasFDerivAt.comp_hasDerivAt s (hd_path s)
      have ha' := (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt s ha
      have hb := (hasDerivAt_id s).mul_const (fderiv ℝ (fderiv ℝ ℓ) z₀ h h)
      convert (ha'.sub hb).hasDerivWithinAt (s := Set.Icc 0 1) using 1
      · ext u; simp [ψ]
      · simp
    have hψ_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fderiv ℝ ℓ) (z₀ + s • h) h h - fderiv ℝ (fderiv ℝ ℓ) z₀ h h‖ ≤
          c * ‖h‖ ^ 2 := fun s hs ↦ by
      have hsδ : dist (z₀ + s • h) z₀ < δ := by simpa [dist_eq_norm] using hline s hs
      have hsub : ‖fderiv ℝ (fderiv ℝ ℓ) (z₀ + s • h) - fderiv ℝ (fderiv ℝ ℓ) z₀‖ ≤ c := by
        simpa [dist_eq_norm] using (hball (z₀ + s • h) hsδ).le
      have h_eq : fderiv ℝ (fderiv ℝ ℓ) (z₀ + s • h) h h - fderiv ℝ (fderiv ℝ ℓ) z₀ h h =
          (fderiv ℝ (fderiv ℝ ℓ) (z₀ + s • h) - fderiv ℝ (fderiv ℝ ℓ) z₀) h h := rfl
      rw [h_eq]
      calc
        ‖(fderiv ℝ (fderiv ℝ ℓ) (z₀ + s • h) - fderiv ℝ (fderiv ℝ ℓ) z₀) h h‖
            ≤ ‖(fderiv ℝ (fderiv ℝ ℓ) (z₀ + s • h) - fderiv ℝ (fderiv ℝ ℓ) z₀) h‖ * ‖h‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ ℓ) (z₀ + s • h) - fderiv ℝ (fderiv ℝ ℓ) z₀‖ * ‖h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (c * ‖h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub (norm_nonneg _))
              (norm_nonneg _)
        _ = c * ‖h‖ ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hψ_deriv hψ_norm (Set.left_mem_Icc.mpr zero_le_one) ht
    have hψ_diff : ψ t - ψ 0 = R' t := by simp [ψ, R']; ring
    rw [hψ_diff] at hmvt
    have htn : ‖t - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_of_nonneg ht.1]; exact ht.2
    calc
      ‖R' t‖ ≤ (c * ‖h‖ ^ 2) * ‖t - 0‖ := hmvt
      _ ≤ (c * ‖h‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left htn (by positivity)
      _ = c * ‖h‖ ^ 2 := mul_one _
  have hmvt2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hR_deriv hR'_bound (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hR1 : R 1 - R 0 = ℓ z - (ℓ z₀ + fderiv ℝ ℓ z₀ (z - z₀) +
      (1 / 2) * fderiv ℝ (fderiv ℝ ℓ) z₀ (z - z₀) (z - z₀)) := by
    simp [R, h]; ring
  rw [hR1] at hmvt2
  simpa [norm_one, mul_one, Real.norm_of_nonneg (sq_nonneg ‖z - z₀‖), h] using hmvt2

open Asymptotics Filter in
/-- **Joint latent-observation second-order Taylor expansion** (`3_bays.tex:65-76`) on product
space $E_X \times E_O$. -/
theorem taylor_second_order_joint {E_X E_O : Type*}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [NormedAddCommGroup E_O] [NormedSpace ℝ E_O]
    {ℓ : E_X × E_O → ℝ} {x₀ : E_X} {o₀ : E_O} (hℓ : ContDiff ℝ 2 ℓ) :
    (fun z : E_X × E_O ↦ ℓ z - (ℓ (x₀, o₀) + fderiv ℝ ℓ (x₀, o₀) (z - (x₀, o₀)) +
      (1 / 2) * fderiv ℝ (fderiv ℝ ℓ) (x₀, o₀) (z - (x₀, o₀)) (z - (x₀, o₀)))) =o[
        nhds (x₀, o₀)] fun z ↦ ‖z - (x₀, o₀)‖ ^ 2 :=
  taylor_second_order_fderiv hℓ

end VariationalInference

/-! ### 2. Section 3.2: Predictive Coding and Hierarchical Gaussian Models -/

section PredictiveCoding

variable {n m : Type*}

/-- Predictive coding generative observation model $\bm{O} = f(U^{(0)} \bm{x}^{(0)}) + \bm{n}_0$
(`3_bays.tex:105-107`, `\cite{rao99}`). -/
def predictiveCodingObsModel [Fintype n] (f : (m → ℝ) → (m → ℝ)) (U₀ : Matrix m n ℝ)
    (x₀ : n → ℝ) (n₀ : m → ℝ) : m → ℝ :=
  f (U₀.mulVec x₀) + n₀

/-- Predictive coding sensory likelihood quadratic objective
$(o - f(U^{(0)} \hat{x}^{(0)}))^\top \Sigma_0^{-1} (o - f(U^{(0)} \hat{x}^{(0)}))$
minimized by $m_q$ (`3_bays.tex:125-138`). -/
def predictiveCodingLikelihoodObj [Fintype n] [Fintype m] [DecidableEq m]
    (o : m → ℝ) (f : (m → ℝ) → (m → ℝ)) (U₀ : Matrix m n ℝ) (S₀ : Matrix m m ℝ)
    (x : n → ℝ) : ℝ :=
  dotProduct (o - f (U₀.mulVec x)) (S₀⁻¹.mulVec (o - f (U₀.mulVec x)))

/-- Laplace / predictive coding posterior precision matrix
$J^\top \Sigma_0^{-1} J + \Sigma_1^{-1}$ (`3_bays.tex:140-148`, `\cite{friston03}`). -/
def laplacePosteriorPrec [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (J : Matrix m n ℝ) (S₀ : Matrix m m ℝ) (S₁ : Matrix n n ℝ) : Matrix n n ℝ :=
  Jᵀ * S₀⁻¹ * J + S₁⁻¹

/-- Unfolding lemma for `laplacePosteriorPrec`. -/
lemma laplacePosteriorPrec_def [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (J : Matrix m n ℝ) (S₀ : Matrix m m ℝ) (S₁ : Matrix n n ℝ) :
    laplacePosteriorPrec J S₀ S₁ = Jᵀ * S₀⁻¹ * J + S₁⁻¹ := by rfl

/-- Laplace / predictive coding posterior covariance matrix
$\Sigma_q = (J^\top \Sigma_0^{-1} J + \Sigma_1^{-1})^{-1}$ (`3_bays.tex:140-148`). -/
def laplacePosteriorCov [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (J : Matrix m n ℝ) (S₀ : Matrix m m ℝ) (S₁ : Matrix n n ℝ) : Matrix n n ℝ :=
  (laplacePosteriorPrec J S₀ S₁)⁻¹

/-- Unfolding lemma for `laplacePosteriorCov`. -/
lemma laplacePosteriorCov_def [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (J : Matrix m n ℝ) (S₀ : Matrix m m ℝ) (S₁ : Matrix n n ℝ) :
    laplacePosteriorCov J S₀ S₁ = (laplacePosteriorPrec J S₀ S₁)⁻¹ := by rfl

/-- Whenever the sensory noise covariance $\Sigma_0$ and prior covariance $\Sigma_1$ are positive
definite, the Laplace precision matrix $J^\top \Sigma_0^{-1} J + \Sigma_1^{-1}$ is positive
definite. -/
theorem laplacePosteriorPrec_posDef [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (J : Matrix m n ℝ) {S₀ : Matrix m m ℝ} {S₁ : Matrix n n ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (laplacePosteriorPrec J S₀ S₁).PosDef := by
  have hS₀_inv : S₀⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS₀
  have hS₁_inv : S₁⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS₁
  have hquad : (Jᵀ * S₀⁻¹ * J).PosSemidef := by
    have h := hS₀_inv.posSemidef.mul_mul_conjTranspose_same Jᵀ
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h
  rw [laplacePosteriorPrec_def]
  exact Matrix.PosDef.posSemidef_add hquad hS₁_inv

/-- Whenever $\Sigma_0$ and $\Sigma_1$ are positive definite, the Laplace posterior covariance
$\Sigma_q = (J^\top \Sigma_0^{-1} J + \Sigma_1^{-1})^{-1}$ is positive definite. -/
theorem laplacePosteriorCov_posDef [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (J : Matrix m n ℝ) {S₀ : Matrix m m ℝ} {S₁ : Matrix n n ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (laplacePosteriorCov J S₀ S₁).PosDef :=
  Matrix.posDef_inv_iff.mpr (laplacePosteriorPrec_posDef J hS₀ hS₁)

/-- For positive-definite $\Sigma_0$ and $\Sigma_1$, $\Sigma_q$ is the true two-sided inverse of the
Laplace precision matrix $J^\top \Sigma_0^{-1} J + \Sigma_1^{-1}$. -/
theorem laplacePosteriorCov_mul_prec [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (J : Matrix m n ℝ) {S₀ : Matrix m m ℝ} {S₁ : Matrix n n ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    laplacePosteriorCov J S₀ S₁ * laplacePosteriorPrec J S₀ S₁ = 1 :=
  Matrix.nonsing_inv_mul _ (laplacePosteriorPrec_posDef J hS₀ hS₁).det_pos.ne'.isUnit

private lemma posDef_dotProduct_symm [Fintype n] {M : Matrix n n ℝ} (hM : M.PosDef)
    (u v : n → ℝ) :
    dotProduct u (M.mulVec v) = dotProduct v (M.mulVec u) := by
  have hsym : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  calc
    dotProduct u (M.mulVec v) = dotProduct (u ᵥ* M) v := Matrix.dotProduct_mulVec u M v
    _ = dotProduct (u ᵥ* Mᵀᵀ) v := by rw [Matrix.transpose_transpose]
    _ = dotProduct (Mᵀ.mulVec u) v := by rw [Matrix.vecMul_transpose]
    _ = dotProduct (M.mulVec u) v := by rw [hsym]
    _ = dotProduct v (M.mulVec u) := dotProduct_comm _ _

private lemma dotProduct_mulVec_left [Fintype n] [Fintype m]
    (U : Matrix m n ℝ) (d : n → ℝ) (y : m → ℝ) :
    dotProduct (U.mulVec d) y = dotProduct d (Uᵀ.mulVec y) :=
  ((Matrix.dotProduct_mulVec d Uᵀ y).trans
    (congrArg (dotProduct · y) (Matrix.vecMul_transpose U d))).symm

private lemma quad_sub_eq [Fintype m] {S : Matrix m m ℝ} (hS : S.PosDef) (a b : m → ℝ) :
    dotProduct (a - b) (S.mulVec (a - b)) =
      dotProduct a (S.mulVec a) - 2 * dotProduct b (S.mulVec a) + dotProduct b (S.mulVec b) := by
  rw [Matrix.mulVec_sub S a b, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    posDef_dotProduct_symm hS b a]
  ring

private lemma quad_add_eq [Fintype n] {S : Matrix n n ℝ} (hS : S.PosDef) (a b : n → ℝ) :
    dotProduct (a + b) (S.mulVec (a + b)) =
      dotProduct a (S.mulVec a) + 2 * dotProduct b (S.mulVec a) + dotProduct b (S.mulVec b) := by
  rw [Matrix.mulVec_add S a b, dotProduct_add, add_dotProduct, add_dotProduct,
    posDef_dotProduct_symm hS b a]
  ring

/-- **Predictive coding linear-likelihood optimality** (`3_bays.tex:125-138`): for linear
observation map $f = \mathrm{id}$ and positive-definite noise covariance $\Sigma_0$, any $m_q$
solving the normal equation $(U_0^\top \Sigma_0^{-1} U_0) m_q = U_0^\top \Sigma_0^{-1} o$ globally
minimizes `predictiveCodingLikelihoodObj o id U₀ S₀`. -/
theorem predictiveCodingLikelihoodObj_normalEq_min [Fintype n] [Fintype m]
    [DecidableEq m] {o : m → ℝ} {U₀ : Matrix m n ℝ} {S₀ : Matrix m m ℝ}
    (hS₀ : S₀.PosDef) {m_q : n → ℝ}
    (hnorm : (U₀ᵀ * S₀⁻¹ * U₀).mulVec m_q = U₀ᵀ.mulVec (S₀⁻¹.mulVec o)) (x : n → ℝ) :
    predictiveCodingLikelihoodObj o id U₀ S₀ m_q ≤
      predictiveCodingLikelihoodObj o id U₀ S₀ x := by
  have hS₀_inv : S₀⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS₀
  have hquad : (U₀ᵀ * S₀⁻¹ * U₀).PosSemidef := by
    have h := hS₀_inv.posSemidef.mul_mul_conjTranspose_same U₀ᵀ
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h
  let d := x - m_q
  let r := o - U₀.mulVec m_q
  have hdiff : o - U₀.mulVec x = r - U₀.mulVec d := by
    dsimp [d, r]; rw [Matrix.mulVec_sub]; abel
  have hquad_nn : 0 ≤ dotProduct d ((U₀ᵀ * S₀⁻¹ * U₀).mulVec d) := by
    simpa using hquad.dotProduct_mulVec_nonneg d
  have hcross : dotProduct d (U₀ᵀ.mulVec (S₀⁻¹.mulVec r)) = 0 := by
    have hr_eq : U₀ᵀ.mulVec (S₀⁻¹.mulVec r) =
        U₀ᵀ.mulVec (S₀⁻¹.mulVec o) - (U₀ᵀ * S₀⁻¹ * U₀).mulVec m_q := by
      dsimp [r]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hr_eq, hnorm, sub_self, dotProduct_zero]
  have hexp : predictiveCodingLikelihoodObj o id U₀ S₀ x =
      predictiveCodingLikelihoodObj o id U₀ S₀ m_q +
        dotProduct d ((U₀ᵀ * S₀⁻¹ * U₀).mulVec d) := by
    have hud : dotProduct d (U₀ᵀ.mulVec (S₀⁻¹.mulVec (U₀.mulVec d))) =
        dotProduct d ((U₀ᵀ * S₀⁻¹ * U₀).mulVec d) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [predictiveCodingLikelihoodObj, predictiveCodingLikelihoodObj, id_eq, id_eq, hdiff,
      quad_sub_eq hS₀_inv r (U₀.mulVec d), dotProduct_mulVec_left U₀ d (S₀⁻¹.mulVec r),
      dotProduct_mulVec_left U₀ d (S₀⁻¹.mulVec (U₀.mulVec d)), hcross, hud]
    dsimp [r]
    ring
  linarith

/-- Full Gaussian predictive-coding MAP negative log-joint objective
$\frac{1}{2}(o - U_0 x)^\top \Sigma_0^{-1}(o - U_0 x) +
\frac{1}{2}(x - \mu_1)^\top \Sigma_1^{-1}(x - \mu_1)$. -/
def predictiveCodingMapObj [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (o : m → ℝ) (U₀ : Matrix m n ℝ) (S₀ : Matrix m m ℝ) (μ₁ : n → ℝ) (S₁ : Matrix n n ℝ)
    (x : n → ℝ) : ℝ :=
  (1 / 2) * dotProduct (o - U₀.mulVec x) (S₀⁻¹.mulVec (o - U₀.mulVec x)) +
    (1 / 2) * dotProduct (x - μ₁) (S₁⁻¹.mulVec (x - μ₁))

/-- Closed-form Laplace/MAP recognition mode
$m_q = \Sigma_q (U_0^\top \Sigma_0^{-1} o + \Sigma_1^{-1} \mu_1)$ for linear-Gaussian predictive
coding (`3_bays.tex:120-149`). -/
def predictiveCodingMapMode [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (o : m → ℝ) (U₀ : Matrix m n ℝ) (S₀ : Matrix m m ℝ) (μ₁ : n → ℝ) (S₁ : Matrix n n ℝ) :
    n → ℝ :=
  (laplacePosteriorCov U₀ S₀ S₁).mulVec (U₀ᵀ.mulVec (S₀⁻¹.mulVec o) + S₁⁻¹.mulVec μ₁)

/-- Exact quadratic completion of `predictiveCodingMapObj` around `predictiveCodingMapMode`. -/
theorem predictiveCodingMapObj_eq_add_quad [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (o : m → ℝ) (U₀ : Matrix m n ℝ) {S₀ : Matrix m m ℝ}
    (μ₁ : n → ℝ) {S₁ : Matrix n n ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (x : n → ℝ) :
    let m_q := predictiveCodingMapMode o U₀ S₀ μ₁ S₁
    predictiveCodingMapObj o U₀ S₀ μ₁ S₁ x =
      predictiveCodingMapObj o U₀ S₀ μ₁ S₁ m_q +
        (1 / 2) * dotProduct (x - m_q) ((laplacePosteriorPrec U₀ S₀ S₁).mulVec (x - m_q)) := by
  intro m_q
  have hS₀_inv : S₀⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS₀
  have hS₁_inv : S₁⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS₁
  have hPrec_mul_m :
      (laplacePosteriorPrec U₀ S₀ S₁).mulVec m_q =
        U₀ᵀ.mulVec (S₀⁻¹.mulVec o) + S₁⁻¹.mulVec μ₁ := by
    dsimp [m_q, predictiveCodingMapMode]
    rw [Matrix.mulVec_mulVec]
    have hinv : laplacePosteriorPrec U₀ S₀ S₁ * laplacePosteriorCov U₀ S₀ S₁ = 1 :=
      Matrix.mul_nonsing_inv _ (laplacePosteriorPrec_posDef U₀ hS₀ hS₁).det_pos.ne'.isUnit
    rw [hinv, Matrix.one_mulVec]
  let d := x - m_q
  let r₀ := o - U₀.mulVec m_q
  let r₁ := m_q - μ₁
  have hdiff₀ : o - U₀.mulVec x = r₀ - U₀.mulVec d := by
    dsimp [d, r₀]; rw [Matrix.mulVec_sub]; abel
  have hdiff₁ : x - μ₁ = r₁ + d := by dsimp [d, r₁]; abel
  have hlin : dotProduct d (S₁⁻¹.mulVec r₁) - dotProduct d (U₀ᵀ.mulVec (S₀⁻¹.mulVec r₀)) = 0 := by
    rw [← dotProduct_sub]
    have heq : S₁⁻¹.mulVec r₁ - U₀ᵀ.mulVec (S₀⁻¹.mulVec r₀) =
        (laplacePosteriorPrec U₀ S₀ S₁).mulVec m_q -
          (U₀ᵀ.mulVec (S₀⁻¹.mulVec o) + S₁⁻¹.mulVec μ₁) := by
      dsimp [r₀, r₁]
      rw [laplacePosteriorPrec_def, Matrix.add_mulVec]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    rw [heq, hPrec_mul_m, sub_self, dotProduct_zero]
  have hq₀ : dotProduct (o - U₀.mulVec x) (S₀⁻¹.mulVec (o - U₀.mulVec x)) =
      dotProduct r₀ (S₀⁻¹.mulVec r₀) - 2 * dotProduct d (U₀ᵀ.mulVec (S₀⁻¹.mulVec r₀)) +
        dotProduct d ((U₀ᵀ * S₀⁻¹ * U₀).mulVec d) := by
    have hud : dotProduct d (U₀ᵀ.mulVec (S₀⁻¹.mulVec (U₀.mulVec d))) =
        dotProduct d ((U₀ᵀ * S₀⁻¹ * U₀).mulVec d) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hdiff₀, quad_sub_eq hS₀_inv r₀ (U₀.mulVec d),
      dotProduct_mulVec_left U₀ d (S₀⁻¹.mulVec r₀),
      dotProduct_mulVec_left U₀ d (S₀⁻¹.mulVec (U₀.mulVec d)), hud]
  have hq₁ : dotProduct (x - μ₁) (S₁⁻¹.mulVec (x - μ₁)) =
      dotProduct r₁ (S₁⁻¹.mulVec r₁) + 2 * dotProduct d (S₁⁻¹.mulVec r₁) +
        dotProduct d (S₁⁻¹.mulVec d) := by
    rw [hdiff₁, quad_add_eq hS₁_inv r₁ d]
  rw [predictiveCodingMapObj, predictiveCodingMapObj, hq₀, hq₁, laplacePosteriorPrec_def,
    Matrix.add_mulVec, dotProduct_add]
  change (1 / 2) * (dotProduct r₀ (S₀⁻¹.mulVec r₀) -
        2 * dotProduct d (U₀ᵀ.mulVec (S₀⁻¹.mulVec r₀)) +
        dotProduct d ((U₀ᵀ * S₀⁻¹ * U₀).mulVec d)) +
      (1 / 2) * (dotProduct r₁ (S₁⁻¹.mulVec r₁) + 2 * dotProduct d (S₁⁻¹.mulVec r₁) +
        dotProduct d (S₁⁻¹.mulVec d)) =
    (1 / 2) * dotProduct r₀ (S₀⁻¹.mulVec r₀) + (1 / 2) * dotProduct r₁ (S₁⁻¹.mulVec r₁) +
      (1 / 2) * (dotProduct d ((U₀ᵀ * S₀⁻¹ * U₀).mulVec d) + dotProduct d (S₁⁻¹.mulVec d))
  linarith

/-- **Uniqueness and global optimality of `predictiveCodingMapMode`**: under positive-definite
$\Sigma_0, \Sigma_1$, $m_q$ uniquely minimizes `predictiveCodingMapObj`. -/
theorem predictiveCodingMapMode_unique_min [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (o : m → ℝ) (U₀ : Matrix m n ℝ) {S₀ : Matrix m m ℝ}
    (μ₁ : n → ℝ) {S₁ : Matrix n n ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (x : n → ℝ) :
    let m_q := predictiveCodingMapMode o U₀ S₀ μ₁ S₁
    predictiveCodingMapObj o U₀ S₀ μ₁ S₁ m_q ≤ predictiveCodingMapObj o U₀ S₀ μ₁ S₁ x ∧
      (predictiveCodingMapObj o U₀ S₀ μ₁ S₁ x = predictiveCodingMapObj o U₀ S₀ μ₁ S₁ m_q ↔
        x = m_q) := by
  intro m_q
  have hpd := laplacePosteriorPrec_posDef U₀ hS₀ hS₁
  rw [predictiveCodingMapObj_eq_add_quad o U₀ μ₁ hS₀ hS₁ x]
  have hnn : 0 ≤ dotProduct (x - m_q) ((laplacePosteriorPrec U₀ S₀ S₁).mulVec (x - m_q)) := by
    simpa using hpd.posSemidef.dotProduct_mulVec_nonneg (x - m_q)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp [m_q]⟩⟩
  by_contra hne
  have hpos : 0 < dotProduct (x - m_q) ((laplacePosteriorPrec U₀ S₀ S₁).mulVec (x - m_q)) := by
    simpa using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Fréchet Jacobian matrix $J_g(x)$ of a nonlinear vector map $g : \mathbb{R}^n \to \mathbb{R}^m$
at $x$ (`3_bays.tex:151`). -/
def predictiveCodingJacobian [Fintype n] [DecidableEq n] (g : (n → ℝ) → (m → ℝ))
    (x : n → ℝ) : Matrix m n ℝ :=
  LinearMap.toMatrix' (fderiv ℝ g x : (n → ℝ) →ₗ[ℝ] m → ℝ)

/-- Multiplication by `predictiveCodingJacobian g x` applies `fderiv ℝ g x`. -/
lemma predictiveCodingJacobian_mulVec [Fintype n] [DecidableEq n] (g : (n → ℝ) → (m → ℝ))
    (x v : n → ℝ) :
    (predictiveCodingJacobian g x).mulVec v = fderiv ℝ g x v :=
  LinearMap.toMatrix'_mulVec _ v

/-- Chain-rule factorization of `predictiveCodingJacobian` for $x \mapsto f(U_0 x)$. -/
theorem predictiveCodingJacobian_comp_linear [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {f : (m → ℝ) → (m → ℝ)} (U₀ : Matrix m n ℝ) {x : n → ℝ}
    (hf : DifferentiableAt ℝ f (U₀.mulVec x)) :
    predictiveCodingJacobian (fun y ↦ f (U₀.mulVec y)) x =
      predictiveCodingJacobian f (U₀.mulVec x) * U₀ := by
  have hlin : HasFDerivAt (fun y : n → ℝ ↦ U₀.mulVec y)
      U₀.mulVecLin.toContinuousLinearMap x :=
    U₀.mulVecLin.toContinuousLinearMap.hasFDerivAt
  have hcomp : fderiv ℝ (fun y ↦ f (U₀.mulVec y)) x =
      (fderiv ℝ f (U₀.mulVec x)).comp U₀.mulVecLin.toContinuousLinearMap :=
    (hf.hasFDerivAt.comp x hlin).fderiv
  ext i j
  calc
    predictiveCodingJacobian (fun y ↦ f (U₀.mulVec y)) x i j
        = ((predictiveCodingJacobian (fun y ↦ f (U₀.mulVec y)) x).mulVec (Pi.single j 1)) i := by
          simp [Matrix.mulVec_single]
    _ = fderiv ℝ (fun y ↦ f (U₀.mulVec y)) x (Pi.single j 1) i := by
          rw [predictiveCodingJacobian_mulVec]
    _ = fderiv ℝ f (U₀.mulVec x) (U₀.mulVec (Pi.single j 1)) i := by
          rw [hcomp]; rfl
    _ = ((predictiveCodingJacobian f (U₀.mulVec x)).mulVec (U₀.mulVec (Pi.single j 1))) i := by
          rw [← predictiveCodingJacobian_mulVec]
    _ = ((predictiveCodingJacobian f (U₀.mulVec x) * U₀).mulVec (Pi.single j 1)) i := by
          rw [Matrix.mulVec_mulVec]
    _ = (predictiveCodingJacobian f (U₀.mulVec x) * U₀) i j := by
          simp [Matrix.mulVec_single]

/-- Nonlinear predictive coding Laplace posterior precision matrix built from the Fréchet
Jacobian `predictiveCodingJacobian g x` is positive definite whenever $\Sigma_0, \Sigma_1$ are
positive definite (`3_bays.tex:140-151`). -/
theorem laplacePosteriorPrec_jacobian_posDef [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (g : (n → ℝ) → (m → ℝ)) (x : n → ℝ)
    {S₀ : Matrix m m ℝ} {S₁ : Matrix n n ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (laplacePosteriorPrec (predictiveCodingJacobian g x) S₀ S₁).PosDef :=
  laplacePosteriorPrec_posDef _ hS₀ hS₁

/-- Nonlinear predictive coding Laplace posterior covariance matrix built from
`predictiveCodingJacobian g x` is positive definite whenever $\Sigma_0, \Sigma_1$ are positive
definite (`3_bays.tex:140-151`). -/
theorem laplacePosteriorCov_jacobian_posDef [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (g : (n → ℝ) → (m → ℝ)) (x : n → ℝ)
    {S₀ : Matrix m m ℝ} {S₁ : Matrix n n ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (laplacePosteriorCov (predictiveCodingJacobian g x) S₀ S₁).PosDef :=
  laplacePosteriorCov_posDef _ hS₀ hS₁

/-- **Hierarchical generative prior factorization** (`3_bays.tex:172-178`):
$p(x_{0:L}) = p(x_L) \prod_{l=0}^{L-1} p(x_l \mid x_{l+1})$. -/
def hierarchicalPriorProd {L : ℕ} {Ω : Fin (L + 1) → Type*}
    (pTop : Ω (Fin.last L) → ℝ) (pCond : ∀ l : Fin L, Ω l.succ → Ω l.castSucc → ℝ)
    (x : ∀ k : Fin (L + 1), Ω k) : ℝ :=
  pTop (x (Fin.last L)) * ∏ l : Fin L, pCond l (x l.succ) (x l.castSucc)

/-- Unfolding lemma for `hierarchicalPriorProd`. -/
lemma hierarchicalPriorProd_def {L : ℕ} {Ω : Fin (L + 1) → Type*}
    (pTop : Ω (Fin.last L) → ℝ) (pCond : ∀ l : Fin L, Ω l.succ → Ω l.castSucc → ℝ)
    (x : ∀ k : Fin (L + 1), Ω k) :
    hierarchicalPriorProd pTop pCond x =
      pTop (x (Fin.last L)) * ∏ l : Fin L, pCond l (x l.succ) (x l.castSucc) := by rfl

private def finHeadSplitEquiv (L : ℕ) (Ω : Fin (L + 2) → Type*) :
    (∀ k : Fin (L + 2), Ω k) ≃ Ω 0 × (∀ k : Fin (L + 1), Ω k.succ) where
  toFun x := (x 0, fun k ↦ x k.succ)
  invFun p k := Fin.cases p.1 p.2 k
  left_inv x := by
    ext k
    refine Fin.cases rfl (fun _ ↦ rfl) k
  right_inv p := by
    ext
    · rfl
    · simp

/-- Whenever the top-layer prior `pTop` is a probability distribution and every layerwise
conditional kernel `pCond l` is row-stochastic, `hierarchicalPriorProd pTop pCond` is a
probability distribution on $\prod_{l=0}^L \Omega_l$. -/
theorem isProbDist_hierarchicalPriorProd (L : ℕ) {Ω : Fin (L + 1) → Type*}
    [∀ k, Fintype (Ω k)] {pTop : Ω (Fin.last L) → ℝ}
    {pCond : ∀ l : Fin L, Ω l.succ → Ω l.castSucc → ℝ}
    (hpTop : IsProbDist pTop)
    (hpCond : ∀ (l : Fin L) (x_hi : Ω l.succ), IsProbDist (pCond l x_hi)) :
    IsProbDist (hierarchicalPriorProd pTop pCond) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ mul_nonneg (hpTop.nonneg _)
    (Finset.prod_nonneg fun l _ ↦ (hpCond l _).nonneg _), ?_⟩
  induction L with
  | zero =>
    simp_rw [hierarchicalPriorProd_def, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    let e : (∀ k : Fin 1, Ω k) ≃ Ω (Fin.last 0) :=
      { toFun := fun x ↦ x (Fin.last 0)
        invFun := fun a k ↦ Fin.eq_zero k ▸ a
        left_inv := fun x ↦ by
          ext k; obtain rfl : k = 0 := Fin.eq_zero k; rfl
        right_inv := fun _ ↦ rfl }
    change (∑ x : ∀ k : Fin 1, Ω k, pTop (e x)) = 1
    rw [Equiv.sum_comp e pTop, hpTop.sum_eq_one]
  | succ L ih =>
    rw [← Equiv.sum_comp (finHeadSplitEquiv L Ω).symm (hierarchicalPriorProd pTop pCond),
      Fintype.sum_prod_type]
    have hstep : ∀ (x₀ : Ω 0) (x_rest : ∀ k : Fin (L + 1), Ω k.succ),
        hierarchicalPriorProd pTop pCond ((finHeadSplitEquiv L Ω).symm (x₀, x_rest)) =
          pCond 0 (x_rest 0) x₀ *
            hierarchicalPriorProd (Ω := fun k ↦ Ω k.succ)
              (fun a ↦ pTop a) (fun l a b ↦ pCond l.succ a b) x_rest := fun x₀ x_rest ↦ by
      rw [hierarchicalPriorProd_def, hierarchicalPriorProd_def, Fin.prod_univ_succ]
      change pTop (x_rest (Fin.last L)) *
          (pCond 0 (x_rest 0) x₀ *
            ∏ i : Fin L, pCond i.succ (x_rest i.succ) (x_rest i.castSucc)) =
        pCond 0 (x_rest 0) x₀ *
          (pTop (x_rest (Fin.last L)) *
            ∏ l : Fin L, pCond l.succ (x_rest l.succ) (x_rest l.castSucc))
      ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hcol : ∀ x_rest : ∀ k : Fin (L + 1), Ω k.succ,
        (∑ x₀ : Ω 0, pCond 0 (x_rest 0) x₀ *
          hierarchicalPriorProd (Ω := fun k ↦ Ω k.succ)
            (fun a ↦ pTop a) (fun l a b ↦ pCond l.succ a b) x_rest) =
        hierarchicalPriorProd (Ω := fun k ↦ Ω k.succ)
          (fun a ↦ pTop a) (fun l a b ↦ pCond l.succ a b) x_rest := fun x_rest ↦ by
      calc
        (∑ x₀ : Ω 0, pCond 0 (x_rest 0) x₀ *
            hierarchicalPriorProd (Ω := fun k ↦ Ω k.succ)
              (fun a ↦ pTop a) (fun l a b ↦ pCond l.succ a b) x_rest)
            = (∑ x₀ : Ω (Fin.castSucc (0 : Fin (L + 1))), pCond 0 (x_rest 0) x₀) *
                hierarchicalPriorProd (Ω := fun k ↦ Ω k.succ)
                  (fun a ↦ pTop a) (fun l a b ↦ pCond l.succ a b) x_rest := by
          exact (Finset.sum_mul Finset.univ (fun x₀ : Ω 0 ↦ pCond 0 (x_rest 0) x₀) _).symm
        _ = 1 * hierarchicalPriorProd (Ω := fun k ↦ Ω k.succ)
              (fun a ↦ pTop a) (fun l a b ↦ pCond l.succ a b) x_rest := by
          rw [(hpCond 0 (x_rest 0)).sum_eq_one]
        _ = hierarchicalPriorProd (Ω := fun k ↦ Ω k.succ)
              (fun a ↦ pTop a) (fun l a b ↦ pCond l.succ a b) x_rest := one_mul _
    simp_rw [hcol]
    exact ih (Ω := fun k ↦ Ω k.succ) hpTop (fun l ↦ hpCond l.succ)

/-- Multivariate Gaussian probability density function on $\mathbb{R}^n$, defined via the
canonical `TauCeti.Probability.multivariateGaussianPDFReal` density on `EuclideanSpace ℝ n`
(`3_bays.tex:121, 180-191`). -/
def multivariateGaussianPDF [Fintype n] [DecidableEq n]
    (μ : n → ℝ) (S : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) S (WithLp.toLp 2 x)

/-- Unfolding lemma for `multivariateGaussianPDF`. -/
lemma multivariateGaussianPDF_def [Fintype n] [DecidableEq n]
    (μ : n → ℝ) (S : Matrix n n ℝ) (x : n → ℝ) :
    multivariateGaussianPDF μ S x =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) S (WithLp.toLp 2 x) := by
  rfl

/-- Explicit closed-form density formula for `multivariateGaussianPDF` whenever `0 < S.det`:
$$\mathcal{N}(x \mid \mu, \Sigma) =
\frac{\exp\!\left(-\frac{1}{2}(x - \mu)^\top \Sigma^{-1}(x - \mu)\right)}
{(2\pi)^{n/2}\sqrt{|\Sigma|}}.$$ -/
theorem multivariateGaussianPDF_eq_formula [Fintype n] [DecidableEq n]
    (μ : n → ℝ) {S : Matrix n n ℝ} (hdet : 0 < S.det) (x : n → ℝ) :
    multivariateGaussianPDF μ S x =
      Real.exp (-(1 / 2) * dotProduct (x - μ) (S⁻¹.mulVec (x - μ))) /
        ((2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) * Real.sqrt S.det) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinner :
      inner ℝ (WithLp.toLp 2 x - WithLp.toLp 2 μ)
          (S⁻¹.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 μ)) =
        dotProduct (x - μ) (S⁻¹.mulVec (x - μ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    have hdiff : WithLp.toLp 2 x - WithLp.toLp 2 μ = WithLp.toLp 2 (x - μ) := rfl
    rw [hdiff]
    exact dotProduct_comm (S⁻¹.mulVec (x - μ)) (x - μ)
  have hpi_pow :
      (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) =
        ((2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg h2pi.le]
  have hdet_pow : S.det ^ (-(1 : ℝ) / 2) = (Real.sqrt S.det)⁻¹ := by
    rw [neg_div, Real.rpow_neg hdet.le, Real.sqrt_eq_rpow]
  rw [multivariateGaussianPDF_def,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def (WithLp.toLp 2 μ) S)
      (WithLp.toLp 2 x),
    hinner, hpi_pow, hdet_pow]
  have hexp :
      -dotProduct (x - μ) (S⁻¹.mulVec (x - μ)) / 2 =
        -(1 / 2) * dotProduct (x - μ) (S⁻¹.mulVec (x - μ)) := by ring
  rw [hexp, div_eq_mul_inv (Real.exp _), mul_inv]
  ring

/-- Whenever `S` is positive definite, `multivariateGaussianPDF μ S x` is strictly positive. -/
theorem multivariateGaussianPDF_pos [Fintype n] [DecidableEq n]
    (μ : n → ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) (x : n → ℝ) :
    0 < multivariateGaussianPDF μ S x :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos (WithLp.toLp 2 μ)
    (WithLp.toLp 2 x)

/-- Negative log-density of a positive-definite multivariate Gaussian:
$$-\log \mathcal{N}(x \mid \mu, \Sigma) =
\frac{n}{2}\log(2\pi) + \frac{1}{2}\log|\Sigma| +
\frac{1}{2}(x - \mu)^\top \Sigma^{-1} (x - \mu).$$ -/
theorem neg_log_multivariateGaussianPDF [Fintype n] [DecidableEq n]
    (μ : n → ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) (x : n → ℝ) :
    -Real.log (multivariateGaussianPDF μ S x) =
      ((Fintype.card n : ℝ) / 2) * Real.log (2 * Real.pi) +
        (1 / 2) * Real.log S.det +
        (1 / 2) * dotProduct (x - μ) (S⁻¹.mulVec (x - μ)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpow : (0 : ℝ) < (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) :=
    Real.rpow_pos_of_pos h2pi _
  have hsqrt : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  rw [multivariateGaussianPDF_eq_formula μ hS.det_pos x,
    Real.log_div (Real.exp_pos _).ne' (mul_pos hpow hsqrt).ne', Real.log_exp,
    Real.log_mul hpow.ne' hsqrt.ne', Real.log_rpow h2pi, Real.log_sqrt hS.det_pos.le]
  ring

/-- For a diagonal covariance matrix $\Sigma = \mathrm{diag}(\sigma_i^2)$ with $\sigma_i > 0$,
`multivariateGaussianPDF` factors as the product of coordinate `ProbabilityTheory.gaussianPDFReal`
densities (`3_bays.tex:213`). -/
theorem multivariateGaussianPDF_diagonal [Fintype n] [DecidableEq n]
    (μ : n → ℝ) {σ : n → ℝ} (hσ : ∀ i, 0 < σ i) (x : n → ℝ) :
    multivariateGaussianPDF μ (Matrix.diagonal (fun i ↦ σ i ^ 2)) x =
      ∏ i : n, gaussianPDFReal (μ i) (Real.toNNReal (σ i ^ 2)) (x i) := by
  have hdet : (Matrix.diagonal (fun i ↦ σ i ^ 2)).det = (∏ i : n, σ i) ^ 2 := by
    rw [Matrix.det_diagonal, Finset.prod_pow]
  have hprod_pos : 0 < ∏ i : n, σ i := Finset.prod_pos fun i _ ↦ hσ i
  have hdet_pos : 0 < (Matrix.diagonal (fun i ↦ σ i ^ 2)).det := by
    rw [hdet]; exact pow_pos hprod_pos 2
  have hsqrt_det : Real.sqrt (Matrix.diagonal (fun i ↦ σ i ^ 2)).det = ∏ i : n, σ i := by
    rw [hdet, Real.sqrt_sq hprod_pos.le]
  have hinv : (Matrix.diagonal (fun i ↦ σ i ^ 2))⁻¹ =
      Matrix.diagonal (fun i ↦ (σ i ^ 2)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (pow_ne_zero 2 (hσ i).ne')]
    · simp [hij]
  have hexp :
      -(1 / 2) * dotProduct (x - μ)
          ((Matrix.diagonal (fun i ↦ σ i ^ 2))⁻¹.mulVec (x - μ)) =
        ∑ i : n, -(x i - μ i) ^ 2 / (2 * σ i ^ 2) := by
    rw [hinv, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec_diagonal, Pi.sub_apply]
    ring
  have hsqrt_coord : ∀ i : n, Real.sqrt (2 * Real.pi * σ i ^ 2) =
      Real.sqrt (2 * Real.pi) * σ i := fun i ↦ by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hσ i).le]
  have hrpow' : (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) =
      ∏ _ : n, Real.sqrt (2 * Real.pi) := by
    rw [Finset.prod_const, Finset.card_univ, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    exact congrArg ((2 * Real.pi) ^ ·) (by ring)
  rw [multivariateGaussianPDF_eq_formula μ hdet_pos x, hsqrt_det, hexp, Real.exp_sum, hrpow']
  simp_rw [gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg _)]
  rw [Finset.prod_mul_distrib]
  have hpre : (∏ i : n, (Real.sqrt (2 * Real.pi * σ i ^ 2))⁻¹) =
      ((∏ _ : n, Real.sqrt (2 * Real.pi)) * ∏ i : n, σ i)⁻¹ := by
    simp_rw [hsqrt_coord, mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [hpre, div_eq_mul_inv, mul_comm]

/-- Single-layer multivariate Gaussian negative log-density
$-\log \mathcal{N}(\epsilon \mid 0, \Sigma)$ (`3_bays.tex:193-213`). -/
def gaussianLayerNLL [Fintype n] [DecidableEq n] (S_cov : Matrix n n ℝ) (ε : n → ℝ) : ℝ :=
  -Real.log (multivariateGaussianPDF 0 S_cov ε)

/-- Unfolding lemma for `gaussianLayerNLL`. -/
lemma gaussianLayerNLL_def [Fintype n] [DecidableEq n] (S_cov : Matrix n n ℝ) (ε : n → ℝ) :
    gaussianLayerNLL S_cov ε = -Real.log (multivariateGaussianPDF 0 S_cov ε) := by rfl

/-- Explicit quadratic and log-determinant formula for `gaussianLayerNLL` when $\Sigma$ is
positive definite:
$$\frac{n}{2}\log(2\pi) + \frac{1}{2}\log|\Sigma| +
\frac{1}{2}\epsilon^\top \Sigma^{-1}\epsilon.$$ -/
theorem gaussianLayerNLL_eq [Fintype n] [DecidableEq n] {S_cov : Matrix n n ℝ}
    (hS : S_cov.PosDef) (ε : n → ℝ) :
    gaussianLayerNLL S_cov ε =
      ((Fintype.card n : ℝ) / 2) * Real.log (2 * Real.pi) +
        (1 / 2) * Real.log S_cov.det + (1 / 2) * dotProduct ε (S_cov⁻¹.mulVec ε) := by
  rw [gaussianLayerNLL_def, neg_log_multivariateGaussianPDF 0 hS ε, sub_zero]

/-- Exact multi-layer Dirac-posterior Gaussian ELBO across layer index set `L_idx`
(Section 3.2.1, Eq. 3.6):
$$\mathrm{ELBO}(q) = -\frac{1}{2}\left(\sum_l n_l\right)\log(2\pi) -
\frac{1}{2}\sum_l \left(\epsilon_l^\top \Sigma_l^{-1}\epsilon_l + \log|\Sigma_l|\right).$$ -/
def hierarchicalGaussianElbo {L_idx : Type*} [Fintype L_idx] (nLayer : L_idx → Type*)
    [∀ l, Fintype (nLayer l)] [∀ l, DecidableEq (nLayer l)]
    (S_cov : ∀ l, Matrix (nLayer l) (nLayer l) ℝ) (ε : ∀ l, nLayer l → ℝ) : ℝ :=
  -∑ l : L_idx, gaussianLayerNLL (S_cov l) (ε l)

/-- Expanded form of `hierarchicalGaussianElbo` under positive-definite layer covariances,
separating the total dimension normalization term $-\frac{1}{2}(\sum_l n_l)\log(2\pi)$ from the
quadratic prediction errors and log-determinants. -/
theorem hierarchicalGaussianElbo_eq {L_idx : Type*} [Fintype L_idx] (nLayer : L_idx → Type*)
    [∀ l, Fintype (nLayer l)] [∀ l, DecidableEq (nLayer l)]
    {S_cov : ∀ l, Matrix (nLayer l) (nLayer l) ℝ} (hS : ∀ l, (S_cov l).PosDef)
    (ε : ∀ l, nLayer l → ℝ) :
    hierarchicalGaussianElbo nLayer S_cov ε =
      -(1 / 2) * (∑ l : L_idx, (Fintype.card (nLayer l) : ℝ)) * Real.log (2 * Real.pi) -
        (1 / 2) * ∑ l : L_idx,
          (dotProduct (ε l) ((S_cov l)⁻¹.mulVec (ε l)) + Real.log (S_cov l).det) := by
  rw [hierarchicalGaussianElbo]
  have hterm : ∀ l : L_idx, gaussianLayerNLL (S_cov l) (ε l) =
      ((Fintype.card (nLayer l) : ℝ) / 2) * Real.log (2 * Real.pi) +
        (1 / 2) * Real.log (S_cov l).det +
        (1 / 2) * dotProduct (ε l) ((S_cov l)⁻¹.mulVec (ε l)) :=
    fun l ↦ gaussianLayerNLL_eq (hS l) (ε l)
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **Isotropic diagonal covariance log-determinant reduction** (`3_bays.tex:213`):
for $\Sigma_l = \sigma_l^2 I_{n_l}$ with $\sigma_l > 0$, $|\Sigma_l| > 0$ and
$\log |\Sigma_l| = 2 n_l \log \sigma_l$. -/
theorem log_det_diagonal_sq [Fintype n] [DecidableEq n] {σ : ℝ} (hσ : 0 < σ) :
    0 < (Matrix.diagonal (fun _ : n ↦ σ ^ 2)).det ∧
      Real.log (Matrix.diagonal (fun _ : n ↦ σ ^ 2)).det =
        2 * (Fintype.card n : ℝ) * Real.log σ := by
  rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, ← pow_mul]
  exact ⟨pow_pos hσ _, by rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]⟩

end PredictiveCoding


/-! ### 3. Section 3.3.1: Variational Free Energy Decompositions and Surprisal -/

section FreeEnergyDecompositions

variable {O X : Type*}

/-- Variational Free Energy $\mathcal{F}[q] = \mathbb{E}_q[\log q(x)] - \mathbb{E}_q[\log p(o, x)]
= -\mathrm{ELBO}(q)$ (Section 3.3.1). -/
def variationalFreeEnergy [Fintype X] (q p_joint : X → ℝ) : ℝ :=
  -elbo q p_joint

/-- Unfolding lemma for `variationalFreeEnergy`. -/
lemma variationalFreeEnergy_def [Fintype X] (q p_joint : X → ℝ) :
    variationalFreeEnergy q p_joint = -elbo q p_joint := by rfl

/-- **Helmholtz energy–entropy decomposition**:
$\mathcal{F}[q] = \mathbb{E}_q[-\log p(o, X)] - \mathcal{H}(q)$. -/
theorem variationalFreeEnergy_eq_helmholtz [Fintype X] (q p_joint : X → ℝ) :
    variationalFreeEnergy q p_joint =
      (∑ x : X, q x * (-Real.log (p_joint x))) - finiteShannonEntropy q := by
  rw [variationalFreeEnergy_def, elbo_eq_finiteShannonEntropy_sub_finiteCrossEntropy,
    finiteCrossEntropy_def]
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  ring

/-- **Complexity–accuracy decomposition**:
$$\mathcal{F}[q] = \mathcal{D}(q \parallel p) - \mathbb{E}_q[\log p(o \mid X)].$$ -/
theorem variationalFreeEnergy_eq_complexity_sub_accuracy [Fintype X] {q pX : X → ℝ}
    {pO : X → O → ℝ} {o : O} (hq : ∀ x, 0 ≤ q x) (hpX : ∀ x, 0 ≤ pX x)
    (hpO : ∀ x, 0 ≤ pO x o) (hsupp : ∀ x, pO x o * pX x = 0 → q x = 0) :
    variationalFreeEnergy q (fun x ↦ pO x o * pX x) =
      discreteKLDiv q pX - ∑ x : X, q x * Real.log (pO x o) := by
  rw [variationalFreeEnergy_def, elbo_def, discreteKLDiv_eq_sum, neg_sub]
  rw [show (∑ x : X, q x * Real.log (q x)) - ∑ x : X, q x * Real.log (pO x o * pX x) =
      ∑ x : X, (q x * Real.log (q x) - q x * Real.log (pO x o * pX x)) from
    (Finset.sum_sub_distrib _ _).symm]
  rw [show (∑ x : X, q x * Real.log (q x / pX x)) - ∑ x : X, q x * Real.log (pO x o) =
      ∑ x : X, (q x * Real.log (q x / pX x) - q x * Real.log (pO x o)) from
    (Finset.sum_sub_distrib _ _).symm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hqx : q x = 0
  · simp [hqx]
  · have hqx_pos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx)
    have hpx : pO x o * pX x ≠ 0 := mt (hsupp x) hqx
    have hO_pos : 0 < pO x o := lt_of_le_of_ne (hpO x) (left_ne_zero_of_mul hpx).symm
    have hX_pos : 0 < pX x := lt_of_le_of_ne (hpX x) (right_ne_zero_of_mul hpx).symm
    rw [Real.log_mul hO_pos.ne' hX_pos.ne', Real.log_div hqx_pos.ne' hX_pos.ne']
    ring

/-- **Posterior KL and sensory surprisal decomposition** (`3_bays.tex:333-343`):
$$\mathcal{F}[q] = \mathcal{D}(q \parallel p(\cdot \mid o)) - \log p(o).$$ -/
theorem variationalFreeEnergy_eq_posteriorKL_sub_logEvidence [Fintype X] {q pX : X → ℝ}
    {pO : X → O → ℝ} {o : O} (hq : IsProbDist q) (hpX : ∀ x, 0 ≤ pX x)
    (hpO : ∀ x, 0 ≤ pO x o) (hpos : 0 < obsMarginal pX pO o)
    (hsupp : ∀ x, pO x o * pX x = 0 → q x = 0) :
    variationalFreeEnergy q (fun x ↦ pO x o * pX x) =
      discreteKLDiv q (bayesPosterior pX pO o) - Real.log (obsMarginal pX pO o) := by
  have h := log_obsMarginal_sub_elbo_eq_discreteKLDiv hq hpX hpO hpos hsupp
  rw [variationalFreeEnergy_def]
  linarith

/-- Variational free energy upper-bounds sensory surprisal: $-\log p(o) \le \mathcal{F}[q]$, with
equality if and only if $q = p(\cdot \mid o)$. -/
theorem neg_log_obsMarginal_le_variationalFreeEnergy [Fintype X] {q pX : X → ℝ}
    {pO : X → O → ℝ} {o : O} (hq : IsProbDist q) (hpX : ∀ x, 0 ≤ pX x)
    (hpO : ∀ x, 0 ≤ pO x o) (hpos : 0 < obsMarginal pX pO o)
    (hsupp : ∀ x, pO x o * pX x = 0 → q x = 0) :
    -Real.log (obsMarginal pX pO o) ≤ variationalFreeEnergy q (fun x ↦ pO x o * pX x) := by
  rw [variationalFreeEnergy_def]
  linarith [elbo_le_log_obsMarginal hq hpX hpO hpos hsupp]

/-- For any discrete probability distribution `p` and observation `o` with `0 < p o`,
$p(o) \le 1$ and hence sensory surprisal $-\log p(o) \ge 0$ (`3_bays.tex:345` corrected). -/
theorem sensorySurprisal_nonneg [Fintype O] {p : O → ℝ} (hp : IsProbDist p)
    {o : O} (hpo : 0 < p o) :
    p o ≤ 1 ∧ 0 ≤ -Real.log (p o) := by
  have hle : p o ≤ 1 := by
    calc
      p o ≤ ∑ o' : O, p o' :=
        Finset.single_le_sum (fun o' _ ↦ hp.nonneg o') (Finset.mem_univ o)
      _ = 1 := hp.sum_eq_one
  exact ⟨hle, neg_nonneg.mpr (Real.log_nonpos hpo.le hle)⟩

/-- **Expected Variational Free Energy decomposition** (`3_bays.tex:348-349`):
$$\mathbb{E}_{p}[\mathcal{F}[q(\cdot; O)]] =
\mathbb{E}_{p}[\mathcal{D}(q(\cdot; O) \parallel p(\cdot \mid O))] + \mathcal{H}(p).$$ -/
theorem expectedVariationalFreeEnergy_eq [Fintype O] [Fintype X]
    {q : O → X → ℝ} {pX : X → ℝ} {pO : X → O → ℝ}
    (hq : ∀ o, IsProbDist (q o)) (hpX : ∀ x, 0 ≤ pX x) (hpO : ∀ x o, 0 ≤ pO x o)
    (hpos : ∀ o, 0 < obsMarginal pX pO o)
    (hsupp : ∀ o x, pO x o * pX x = 0 → q o x = 0) :
    (∑ o : O, obsMarginal pX pO o *
        variationalFreeEnergy (q o) (fun x ↦ pO x o * pX x)) =
      (∑ o : O, obsMarginal pX pO o * discreteKLDiv (q o) (bayesPosterior pX pO o)) +
        finiteShannonEntropy (obsMarginal pX pO) := by
  rw [finiteShannonEntropy_def]
  have heq : (∑ o : O, obsMarginal pX pO o *
      variationalFreeEnergy (q o) (fun x ↦ pO x o * pX x)) =
      (∑ o : O, obsMarginal pX pO o *
        (discreteKLDiv (q o) (bayesPosterior pX pO o) -
          Real.log (obsMarginal pX pO o))) := by
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [variationalFreeEnergy_eq_posteriorKL_sub_logEvidence (hq o) hpX (fun x ↦ hpO x o)
      (hpos o) (hsupp o)]
  rw [heq]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

end FreeEnergyDecompositions

end Papers.arxiv_2605_12536

end

