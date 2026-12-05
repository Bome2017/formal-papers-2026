module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.CDF
public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Statistics.Asymptotic.JackknifeUStatistic
public import PaperLib.Statistics.Asymptotic.EmpiricalLikelihood

/-!
# Definitions for the $L_1$ Categorical Covariance and Correlation Measures

Core population measures, $U$-statistic estimators, jackknife empirical likelihood functionals, and
independence test statistics from Suresh, Kattumannil, and Ghosh (`arXiv:2610.34932v1`).

## Main declarations

- `catWeight`, `cmUnivariateWithProbs`, `cmUnivariate`, `cmUnivariateRV`:
  categorical dissimilarity kernel $D(Y_1, Y_2)$ and univariate dependence measure $\mathrm{CM}$
  (Definition 1, Eq. `(2)`).
- `l1Dist`, `cmMultivariateWithProbs`, `cmMultivariate`, `cmMultivariateRV`: multivariate $L_1$
  dependence measure $\mathrm{CM}(\mathbf{X}, Y)$ (Section 2.2, Eq. `(3)`).
- `cmCorUnivariate`, `cmCorUnivariateRV`, `cmCorMultivariate`, `cmCorMultivariateRV`: normalized
  correlation measure $\mathrm{CMCor}$ (Definition 2, Eqs. `(4)` and `(5)`).
- `absDiffKernel`, `cmKernelOracle`, `uHat`, `uSubHat`, `pHat`, `cmHatOracle`,
  `cmHat`, `dHat`, `cmCorHat`: $U$-statistic estimators (Section 3, Eqs. `(6)`–`(10)`).
- `jelEstEqOracle`, `jelEstEq`, `jelPseudoValueOracle`, `jelPseudoValue`,
  `jelPseudoValueFixedProbs`, `jelLogRatioOracle`, `jelLogRatio`, `jelLogRatioFixedProbs`,
  `jelWilksStatOracle`, `jelWilksStat`, `jelWilksStatFixedProbs`: jackknife empirical likelihood
  estimating equations, pseudo-values, and Wilks statistics (Section 4, Eqs. `(11)`–`(13)`).
- `cmTestStatOracle`, `cmTestStat`: scaled independence test statistics (Section 5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_34932

/-! ### 1. Categorical Weight and Univariate Covariance Measure (Section 2.1) -/

/-- The categorical dissimilarity weight
$D(y_1, y_2) = 1 - \sum_{k=1}^R \frac{\mathbf{1}\{y_1 = k, y_2 = k\}}{p_k}$
for category probabilities $p : \mathrm{Fin}\,R \to \mathbb{R}$ (Definition 2, Eq. `(4)`). -/
noncomputable def catWeight {R : ℕ} (p : Fin R → ℝ) (y₁ y₂ : Fin R) : ℝ :=
  1 - ∑ k : Fin R, if y₁ = k ∧ y₂ = k then (p k)⁻¹ else 0

/-- Defining formula for `catWeight`. -/
lemma catWeight_def {R : ℕ} (p : Fin R → ℝ) (y₁ y₂ : Fin R) :
    catWeight p y₁ y₂ = 1 - ∑ k : Fin R, if y₁ = k ∧ y₂ = k then (p k)⁻¹ else 0 := rfl

@[simp]
lemma catWeight_eq_one_sub_inv {R : ℕ} (p : Fin R → ℝ) (y : Fin R) :
    catWeight p y y = 1 - (p y)⁻¹ := by
  simp [catWeight_def]

@[simp]
lemma catWeight_eq_one_of_ne {R : ℕ} (p : Fin R → ℝ) {y₁ y₂ : Fin R} (h : y₁ ≠ y₂) :
    catWeight p y₁ y₂ = 1 := by
  have hsum : (∑ k : Fin R, if y₁ = k ∧ y₂ = k then (p k)⁻¹ else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    refine ite_eq_right_iff.mpr fun hk ↦ ?_
    exact absurd (hk.1.trans hk.2.symm) h
  simp [catWeight_def, hsum]

/-- Symmetric kernel $h_X(x_1, x_2) = |x_1 - x_2|$ on $\mathbb{R}$. -/
noncomputable def absDiffKernel (x₁ x₂ : ℝ) : ℝ := |x₁ - x₂|

/-- Defining formula for `absDiffKernel`. -/
lemma absDiffKernel_def (x₁ x₂ : ℝ) : absDiffKernel x₁ x₂ = |x₁ - x₂| := rfl

/-- Univariate covariance measure $\mathrm{CM}$ with explicit category weight vector $p$:
$\int |x_1 - x_2|\, D_p(y_1, y_2)\, \mathrm{d}(\mu \otimes \mu)((x_1, y_1), (x_2, y_2))$. -/
noncomputable def cmUnivariateWithProbs {R : ℕ} (p : Fin R → ℝ) (μ : Measure (ℝ × Fin R)) : ℝ :=
  ∫ z : (ℝ × Fin R) × (ℝ × Fin R), |z.1.1 - z.2.1| * catWeight p z.1.2 z.2.2 ∂(μ.prod μ)

/-- Defining formula for `cmUnivariateWithProbs`. -/
lemma cmUnivariateWithProbs_def {R : ℕ} (p : Fin R → ℝ) (μ : Measure (ℝ × Fin R)) :
    cmUnivariateWithProbs p μ =
      ∫ z : (ℝ × Fin R) × (ℝ × Fin R), |z.1.1 - z.2.1| * catWeight p z.1.2 z.2.2 ∂(μ.prod μ) := rfl

/-- Marginal probability mass function $p_k = \mu(\mathbb{R} \times \{k\})$ of a joint law $\mu$
on $\alpha \times \mathrm{Fin}\,R$. -/
noncomputable def catProb {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) (k : Fin R) : ℝ :=
  μ.real {w : α × Fin R | w.2 = k}

/-- Defining formula for `catProb`. -/
lemma catProb_def {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) (k : Fin R) :
    catProb μ k = μ.real {w : α × Fin R | w.2 = k} := rfl

/-- Univariate generalized covariance measure $\mathrm{CM}$ of a joint probability measure
$\mu$ on $\mathbb{R} \times \mathrm{Fin}\,R$ (Definition 1, Eq. `(2)`). -/
noncomputable def cmUnivariate {R : ℕ} (μ : Measure (ℝ × Fin R)) : ℝ :=
  cmUnivariateWithProbs (catProb μ) μ

/-- Defining formula for `cmUnivariate`. -/
lemma cmUnivariate_def {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    cmUnivariate μ = cmUnivariateWithProbs (catProb μ) μ := rfl

/-- Univariate generalized covariance measure $\mathrm{CM}(X, Y)$ for random variables
$X : \Omega \to \mathbb{R}$ and $Y : \Omega \to \mathrm{Fin}\,R$ under probability measure $P$. -/
noncomputable def cmUnivariateRV {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) (X : Ω → ℝ) (Y : Ω → Fin R) : ℝ :=
  cmUnivariate (P.map fun ω ↦ (X ω, Y ω))

/-- Defining formula for `cmUnivariateRV`. -/
lemma cmUnivariateRV_def {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) (X : Ω → ℝ) (Y : Ω → Fin R) :
    cmUnivariateRV P X Y = cmUnivariate (P.map fun ω ↦ (X ω, Y ω)) := rfl

/-! ### 2. Multivariate Covariance Measure and Correlation Measure (Section 2.2) -/

/-- Manhattan ($L_1$) distance $\|\mathbf{x}_1 - \mathbf{x}_2\|_1 = \sum_{j=1}^p |x_{1j} - x_{2j}|$
on $\mathrm{Fin}\,p \to \mathbb{R}$. -/
noncomputable def l1Dist {p : ℕ} (x₁ x₂ : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, |x₁ j - x₂ j|

/-- Defining formula for `l1Dist`. -/
lemma l1Dist_def {p : ℕ} (x₁ x₂ : Fin p → ℝ) :
    l1Dist x₁ x₂ = ∑ j : Fin p, |x₁ j - x₂ j| := rfl

/-- Multivariate covariance measure with explicit category weights $p$. -/
noncomputable def cmMultivariateWithProbs {p R : ℕ} (p_cat : Fin R → ℝ)
    (μ : Measure ((Fin p → ℝ) × Fin R)) : ℝ :=
  ∫ z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R),
    l1Dist z.1.1 z.2.1 * catWeight p_cat z.1.2 z.2.2 ∂(μ.prod μ)

/-- Defining formula for `cmMultivariateWithProbs`. -/
lemma cmMultivariateWithProbs_def {p R : ℕ} (p_cat : Fin R → ℝ)
    (μ : Measure ((Fin p → ℝ) × Fin R)) :
    cmMultivariateWithProbs p_cat μ =
      ∫ z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R),
        l1Dist z.1.1 z.2.1 * catWeight p_cat z.1.2 z.2.2 ∂(μ.prod μ) := rfl

/-- Multivariate generalized covariance measure $\mathrm{CM}(\mathbf{X}, Y)$ on
$(\mathrm{Fin}\,p \to \mathbb{R}) \times \mathrm{Fin}\,R$ (Section 2.2, Eq. `(3)`). -/
noncomputable def cmMultivariate {p R : ℕ} (μ : Measure ((Fin p → ℝ) × Fin R)) : ℝ :=
  cmMultivariateWithProbs (catProb μ) μ

/-- Defining formula for `cmMultivariate`. -/
lemma cmMultivariate_def {p R : ℕ} (μ : Measure ((Fin p → ℝ) × Fin R)) :
    cmMultivariate μ = cmMultivariateWithProbs (catProb μ) μ := rfl

/-- Multivariate generalized covariance measure $\mathrm{CM}(\mathbf{X}, Y)$ for random vector
$\mathbf{X} : \Omega \to (\mathrm{Fin}\,p \to \mathbb{R})$ and $Y : \Omega \to \mathrm{Fin}\,R$. -/
noncomputable def cmMultivariateRV {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) (X : Ω → Fin p → ℝ) (Y : Ω → Fin R) : ℝ :=
  cmMultivariate (P.map fun ω ↦ (X ω, Y ω))

/-- Defining formula for `cmMultivariateRV`. -/
lemma cmMultivariateRV_def {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) (X : Ω → Fin p → ℝ) (Y : Ω → Fin R) :
    cmMultivariateRV P X Y = cmMultivariate (P.map fun ω ↦ (X ω, Y ω)) := rfl

/-- Univariate generalized correlation measure $\mathrm{CMCor}$ (Definition 2, Eq. `(4)`):
$\mathrm{CMCor} = \frac{\mathrm{CM}}{\sqrt{\mathrm{Var}(|X_1 - X_2|)}\sqrt{R - 1}}$. -/
noncomputable def cmCorUnivariate {R : ℕ} (μ : Measure (ℝ × Fin R)) : ℝ :=
  cmUnivariate μ /
    (√(Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; μ.prod μ]) *
      √((R : ℝ) - 1))

/-- Defining formula for `cmCorUnivariate`. -/
lemma cmCorUnivariate_def {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    cmCorUnivariate μ =
      cmUnivariate μ /
        (√(Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; μ.prod μ]) *
          √((R : ℝ) - 1)) := rfl

/-- Univariate generalized correlation measure $\mathrm{CMCor}(X, Y)$ for random variables
$X : \Omega \to \mathbb{R}$ and $Y : \Omega \to \mathrm{Fin}\,R$. -/
noncomputable def cmCorUnivariateRV {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) (X : Ω → ℝ) (Y : Ω → Fin R) : ℝ :=
  cmCorUnivariate (P.map fun ω ↦ (X ω, Y ω))

/-- Defining formula for `cmCorUnivariateRV`. -/
lemma cmCorUnivariateRV_def {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) (X : Ω → ℝ) (Y : Ω → Fin R) :
    cmCorUnivariateRV P X Y = cmCorUnivariate (P.map fun ω ↦ (X ω, Y ω)) := rfl

/-- Multivariate generalized correlation measure $\mathrm{CMCor}(\mathbf{X}, Y)$ (Eq. `(5)`):
$\mathrm{CMCor} =
\frac{\mathrm{CM}}{\sqrt{\mathrm{Var}(\|\mathbf{X}_1 - \mathbf{X}_2\|_1)}\sqrt{R - 1}}$. -/
noncomputable def cmCorMultivariate {p R : ℕ} (μ : Measure ((Fin p → ℝ) × Fin R)) : ℝ :=
  cmMultivariate μ /
    (√(Var[fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ l1Dist z.1.1 z.2.1;
      μ.prod μ]) * √((R : ℝ) - 1))

/-- Defining formula for `cmCorMultivariate`. -/
lemma cmCorMultivariate_def {p R : ℕ} (μ : Measure ((Fin p → ℝ) × Fin R)) :
    cmCorMultivariate μ =
      cmMultivariate μ /
        (√(Var[fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ l1Dist z.1.1 z.2.1;
          μ.prod μ]) * √((R : ℝ) - 1)) := rfl

/-- Multivariate generalized correlation measure $\mathrm{CMCor}(\mathbf{X}, Y)$ for random
variables $\mathbf{X}$ and $Y$. -/
noncomputable def cmCorMultivariateRV {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) (X : Ω → Fin p → ℝ) (Y : Ω → Fin R) : ℝ :=
  cmCorMultivariate (P.map fun ω ↦ (X ω, Y ω))

/-- Defining formula for `cmCorMultivariateRV`. -/
lemma cmCorMultivariateRV_def {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) (X : Ω → Fin p → ℝ) (Y : Ω → Fin R) :
    cmCorMultivariateRV P X Y = cmCorMultivariate (P.map fun ω ↦ (X ω, Y ω)) := rfl

/-! ### 3. Non-Parametric $U$-Statistic Estimators (Section 3) -/

/-- Symmetric degree-$2$ kernel $h_0(z_0, z_1) = |x_0 - x_1|$ on $\mathbb{R} \times \mathrm{Fin}\,R$
for estimating the Gini mean difference $U = \mathbb{E}|X_1 - X_2|$. -/
noncomputable def uKernel {R : ℕ} (z : Fin 2 → ℝ × Fin R) : ℝ :=
  |(z 0).1 - (z 1).1|

/-- Defining formula for `uKernel`. -/
lemma uKernel_def {R : ℕ} (z : Fin 2 → ℝ × Fin R) :
    uKernel z = |(z 0).1 - (z 1).1| := rfl

/-- Symmetric degree-$2$ kernel $h_k(z_0, z_1) = |x_0 - x_1|\mathbf{1}\{y_0 = k, y_1 = k\}$ on
$\mathbb{R} \times \mathrm{Fin}\,R$ for estimating $U_k$ (Section 3, Eq. `(8)`). -/
noncomputable def uSubKernel {R : ℕ} (k : Fin R) (z : Fin 2 → ℝ × Fin R) : ℝ :=
  |(z 0).1 - (z 1).1| * if (z 0).2 = k ∧ (z 1).2 = k then 1 else 0

/-- Defining formula for `uSubKernel`. -/
lemma uSubKernel_def {R : ℕ} (k : Fin R) (z : Fin 2 → ℝ × Fin R) :
    uSubKernel k z = |(z 0).1 - (z 1).1| * if (z 0).2 = k ∧ (z 1).2 = k then 1 else 0 := rfl

/-- Symmetric degree-$2$ oracle kernel
$h(z_0, z_1) = |x_0 - x_1| D_p(y_0, y_1)$ on $\mathbb{R} \times \mathrm{Fin}\,R$. -/
noncomputable def cmKernelOracle {R : ℕ} (p : Fin R → ℝ) (z : Fin 2 → ℝ × Fin R) : ℝ :=
  |(z 0).1 - (z 1).1| * catWeight p (z 0).2 (z 1).2

/-- Defining formula for `cmKernelOracle`. -/
lemma cmKernelOracle_def {R : ℕ} (p : Fin R → ℝ) (z : Fin 2 → ℝ × Fin R) :
    cmKernelOracle p z = |(z 0).1 - (z 1).1| * catWeight p (z 0).2 (z 1).2 := rfl

/-- Complete degree-$2$ $U$-statistic estimator
$\widehat{U} = \frac{2}{n(n-1)}\sum_{i < j} |X_i - X_j|$ (Section 3, Eq. `(7)`). -/
noncomputable def uHat {n R : ℕ} (z : Fin n → ℝ × Fin R) : ℝ :=
  orderedUStatistic uKernel z

/-- Defining formula for `uHat`. -/
lemma uHat_def {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    uHat z = orderedUStatistic uKernel z := rfl

/-- Complete degree-$2$ $U$-statistic estimator
$\widehat{U}_k = \frac{2}{n(n-1)}\sum_{i < j} |X_i - X_j|\mathbf{1}\{Y_i = k, Y_j = k\}$
(Section 3, Eq. `(8)`). -/
noncomputable def uSubHat {n R : ℕ} (k : Fin R) (z : Fin n → ℝ × Fin R) : ℝ :=
  orderedUStatistic (uSubKernel k) z

/-- Defining formula for `uSubHat`. -/
lemma uSubHat_def {n R : ℕ} (k : Fin R) (z : Fin n → ℝ × Fin R) :
    uSubHat k z = orderedUStatistic (uSubKernel k) z := rfl

/-- Empirical category proportion $\widehat{p}_k = \frac{1}{n}\sum_{i=1}^n \mathbf{1}\{Y_i = k\}$
(Section 3, Eq. `(9)`). -/
noncomputable def pHat {n R : ℕ} (k : Fin R) (z : Fin n → ℝ × Fin R) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if (z i).2 = k then (1 : ℝ) else 0

/-- Defining formula for `pHat`. -/
lemma pHat_def {n R : ℕ} (k : Fin R) (z : Fin n → ℝ × Fin R) :
    pHat k z = (n : ℝ)⁻¹ * ∑ i : Fin n, if (z i).2 = k then (1 : ℝ) else 0 := rfl

/-- Oracle $U$-statistic estimator $\widehat{\mathrm{CM}}^* = \widehat{U} - \sum_{k=1}^R
\frac{\widehat{U}_k}{p_k}$ using true category probabilities $p_k$ (Theorem 1 proof). -/
noncomputable def cmHatOracle {n R : ℕ} (p : Fin R → ℝ) (z : Fin n → ℝ × Fin R) : ℝ :=
  uHat z - ∑ k : Fin R, uSubHat k z / p k

/-- Defining formula for `cmHatOracle`. -/
lemma cmHatOracle_def {n R : ℕ} (p : Fin R → ℝ) (z : Fin n → ℝ × Fin R) :
    cmHatOracle p z = uHat z - ∑ k : Fin R, uSubHat k z / p k := rfl

/-- Plug-in $U$-statistic estimator $\widehat{\mathrm{CM}} = \widehat{U} - \sum_{k=1}^R
\frac{\widehat{U}_k}{\widehat{p}_k}$ (Section 3, Eq. `(10)`). -/
noncomputable def cmHat {n R : ℕ} (z : Fin n → ℝ × Fin R) : ℝ :=
  uHat z - ∑ k : Fin R, uSubHat k z / pHat k z

/-- Defining formula for `cmHat`. -/
lemma cmHat_def {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    cmHat z = uHat z - ∑ k : Fin R, uSubHat k z / pHat k z := rfl

/-- Asymmetric degree-$4$ kernel $h^*(x_1, x_2, x_3, x_4)$ for estimating
$\mathrm{Var}(|X_1 - X_2|)$ (Section 3, p. 10). -/
noncomputable def varAbsDiffAsymKernel (x : Fin 4 → ℝ) : ℝ :=
  8 * max (x 0) (x 1) * x 2 + (x 0 - x 1) ^ 2 -
    4 * max (x 0) (x 1) * max (x 2) (x 3) -
    4 * x 0 * x 1 * if x 0 < x 1 then 1 else 0

/-- Defining formula for `varAbsDiffAsymKernel`. -/
lemma varAbsDiffAsymKernel_def (x : Fin 4 → ℝ) :
    varAbsDiffAsymKernel x =
      8 * max (x 0) (x 1) * x 2 + (x 0 - x 1) ^ 2 -
        4 * max (x 0) (x 1) * max (x 2) (x 3) -
        4 * x 0 * x 1 * if x 0 < x 1 then 1 else 0 := rfl

/-- Symmetrized degree-$4$ kernel $h(x_1, x_2, x_3, x_4)$ obtained by averaging
`varAbsDiffAsymKernel` over all $4! = 24$ permutations of `Fin 4`. -/
noncomputable def varAbsDiffSymKernel (x : Fin 4 → ℝ) : ℝ :=
  (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), varAbsDiffAsymKernel (x ∘ σ)

/-- Defining formula for `varAbsDiffSymKernel`. -/
lemma varAbsDiffSymKernel_def (x : Fin 4 → ℝ) :
    varAbsDiffSymKernel x =
      (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), varAbsDiffAsymKernel (x ∘ σ) := rfl

/-- Degree-$4$ $U$-statistic estimator $\widehat{D}$ of $\mathrm{Var}(|X_1 - X_2|)$
(Section 3, p. 10). -/
noncomputable def dHat {n R : ℕ} (z : Fin n → ℝ × Fin R) : ℝ :=
  orderedUStatistic (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernel fun j ↦ (w j).1) z

/-- Defining formula for `dHat`. -/
lemma dHat_def {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    dHat z =
      orderedUStatistic (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernel fun j ↦ (w j).1) z := rfl

/-- Non-parametric estimator $\widehat{\mathrm{CMCor}} = \frac{\widehat{\mathrm{CM}}}
{\sqrt{\widehat{D}(R - 1)}}$ (Section 3, p. 10). -/
noncomputable def cmCorHat {n R : ℕ} (z : Fin n → ℝ × Fin R) : ℝ :=
  cmHat z / √(dHat z * ((R : ℝ) - 1))

/-- Defining formula for `cmCorHat`. -/
lemma cmCorHat_def {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    cmCorHat z = cmHat z / √(dHat z * ((R : ℝ) - 1)) := rfl

/-! ### 4. Jackknife Empirical Likelihood Functionals (Section 4) -/

/-- Oracle estimating equation $S_n^*(\theta) = \widehat{\mathrm{CM}}^* - \theta$
(Section 4, Eq. `(14)`). -/
noncomputable def jelEstEqOracle {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ) (z : Fin n → ℝ × Fin R) : ℝ :=
  cmHatOracle p z - θ

/-- Defining formula for `jelEstEqOracle`. -/
lemma jelEstEqOracle_def {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ) (z : Fin n → ℝ × Fin R) :
    jelEstEqOracle p θ z = cmHatOracle p z - θ := rfl

/-- Plug-in estimating equation $S_n(\theta) = \widehat{\mathrm{CM}} - \theta$
(Section 4, Eq. `(11)`). -/
noncomputable def jelEstEq {n R : ℕ} (θ : ℝ) (z : Fin n → ℝ × Fin R) : ℝ :=
  cmHat z - θ

/-- Defining formula for `jelEstEq`. -/
lemma jelEstEq_def {n R : ℕ} (θ : ℝ) (z : Fin n → ℝ × Fin R) :
    jelEstEq θ z = cmHat z - θ := rfl

/-- Oracle delete-one jackknife pseudo-values
$\widehat{V}_i^*(\theta) = (n + 1) S_{n+1}^*(\theta) - n S_n^{*,-i}(\theta)$ for sample size
$n + 1$. -/
noncomputable def jelPseudoValueOracle {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) : ℝ :=
  jackknifePseudoValue (jelEstEqOracle p θ) (jelEstEqOracle p θ) z i

/-- Defining formula for `jelPseudoValueOracle`. -/
lemma jelPseudoValueOracle_def {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    jelPseudoValueOracle p θ z i =
      jackknifePseudoValue (jelEstEqOracle p θ) (jelEstEqOracle p θ) z i := rfl

/-- Plug-in delete-one jackknife pseudo-values
$\widehat{V}_i(\theta) = (n + 1) S_{n+1}(\theta) - n S_n^{-i}(\theta)$ for sample size $n + 1$
(Section 4, Eq. `(12)`). -/
noncomputable def jelPseudoValue {n R : ℕ} (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) : ℝ :=
  jackknifePseudoValue (jelEstEq θ) (jelEstEq θ) z i

/-- Defining formula for `jelPseudoValue`. -/
lemma jelPseudoValue_def {n R : ℕ} (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    jelPseudoValue θ z i = jackknifePseudoValue (jelEstEq θ) (jelEstEq θ) z i := rfl

/-- Fixed-$\widehat{p}$ jackknife pseudo-values
$\widehat{V}_i^{\mathrm{fix}}(\theta) = (n + 1) S_{n+1}(\theta) - n S_n^{\mathrm{fix},-i}(\theta)$
holding $\widehat{p}_k$ fixed at the full-sample estimate (Section 4, Eq. `(13)`). -/
noncomputable def jelPseudoValueFixedProbs {n R : ℕ} (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) : ℝ :=
  jackknifePseudoValue (jelEstEq θ) (jelEstEqOracle (fun k ↦ pHat k z) θ) z i

/-- Defining formula for `jelPseudoValueFixedProbs`. -/
lemma jelPseudoValueFixedProbs_def {n R : ℕ} (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    jelPseudoValueFixedProbs θ z i =
      jackknifePseudoValue (jelEstEq θ) (jelEstEqOracle (fun k ↦ pHat k z) θ) z i := rfl

/-- Oracle jackknife empirical log-likelihood ratio $\log R^*(\theta)$ (Section 4). -/
noncomputable def jelLogRatioOracle {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  empLikLogRatio (jelPseudoValueOracle p θ z)

/-- Defining formula for `jelLogRatioOracle`. -/
lemma jelLogRatioOracle_def {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) :
    jelLogRatioOracle p θ z = empLikLogRatio (jelPseudoValueOracle p θ z) := rfl

/-- Plug-in jackknife empirical log-likelihood ratio $\log R(\theta)$ (Section 4). -/
noncomputable def jelLogRatio {n R : ℕ} (θ : ℝ) (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  empLikLogRatio (jelPseudoValue θ z)

/-- Defining formula for `jelLogRatio`. -/
lemma jelLogRatio_def {n R : ℕ} (θ : ℝ) (z : Fin (n + 1) → ℝ × Fin R) :
    jelLogRatio θ z = empLikLogRatio (jelPseudoValue θ z) := rfl

/-- Fixed-$\widehat{p}$ jackknife empirical log-likelihood ratio $\log R^{\mathrm{fix}}(\theta)$
(Section 4, Eq. `(13)`). -/
noncomputable def jelLogRatioFixedProbs {n R : ℕ} (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  empLikLogRatio (jelPseudoValueFixedProbs θ z)

/-- Defining formula for `jelLogRatioFixedProbs`. -/
lemma jelLogRatioFixedProbs_def {n R : ℕ} (θ : ℝ) (z : Fin (n + 1) → ℝ × Fin R) :
    jelLogRatioFixedProbs θ z = empLikLogRatio (jelPseudoValueFixedProbs θ z) := rfl

/-- Oracle JEL Wilks statistic $-2 \log R^*(\theta)$ (Theorem 2). -/
noncomputable def jelWilksStatOracle {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  empLikWilksStat (jelPseudoValueOracle p θ z)

/-- Defining formula for `jelWilksStatOracle`. -/
lemma jelWilksStatOracle_def {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) :
    jelWilksStatOracle p θ z = empLikWilksStat (jelPseudoValueOracle p θ z) := rfl

/-- Plug-in JEL Wilks statistic $-2 \log R(\theta)$ (Theorem 2). -/
noncomputable def jelWilksStat {n R : ℕ} (θ : ℝ) (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  empLikWilksStat (jelPseudoValue θ z)

/-- Defining formula for `jelWilksStat`. -/
lemma jelWilksStat_def {n R : ℕ} (θ : ℝ) (z : Fin (n + 1) → ℝ × Fin R) :
    jelWilksStat θ z = empLikWilksStat (jelPseudoValue θ z) := rfl

/-- Fixed-$\widehat{p}$ JEL Wilks statistic $-2 \log R^{\mathrm{fix}}(\theta)$ (Section 4,
Eq. `(13)`). -/
noncomputable def jelWilksStatFixedProbs {n R : ℕ} (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  empLikWilksStat (jelPseudoValueFixedProbs θ z)

/-- Defining formula for `jelWilksStatFixedProbs`. -/
lemma jelWilksStatFixedProbs_def {n R : ℕ} (θ : ℝ) (z : Fin (n + 1) → ℝ × Fin R) :
    jelWilksStatFixedProbs θ z = empLikWilksStat (jelPseudoValueFixedProbs θ z) := rfl

/-! ### 5. Independence Test Statistics (Section 5) -/

/-- Oracle independence test statistic $n \widehat{\mathrm{CM}}^*$ (Section 5, Theorem 3). -/
noncomputable def cmTestStatOracle {n R : ℕ} (p : Fin R → ℝ) (z : Fin n → ℝ × Fin R) : ℝ :=
  (n : ℝ) * cmHatOracle p z

/-- Defining formula for `cmTestStatOracle`. -/
lemma cmTestStatOracle_def {n R : ℕ} (p : Fin R → ℝ) (z : Fin n → ℝ × Fin R) :
    cmTestStatOracle p z = (n : ℝ) * cmHatOracle p z := rfl

/-- Plug-in independence test statistic $n \widehat{\mathrm{CM}}$ (Section 5, Corollary 1). -/
noncomputable def cmTestStat {n R : ℕ} (z : Fin n → ℝ × Fin R) : ℝ :=
  (n : ℝ) * cmHat z

/-- Defining formula for `cmTestStat`. -/
lemma cmTestStat_def {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    cmTestStat z = (n : ℝ) * cmHat z := rfl

end Papers.arxiv_2610_34932
